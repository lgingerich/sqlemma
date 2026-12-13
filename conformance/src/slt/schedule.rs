//! Runs many test files on several engines at once.
//!
//! A worker that takes up a file runs its statements ([`run_statements`]) on its own engine,
//! then queues the file's query jobs in units of a few, ahead of every file not yet read, so a
//! file's queries are spread over every idle worker. A worker runs a unit through its
//! [`Cursor`], which replays the file's log on its engine as far as the unit needs, and prefers
//! units of the file its engine already holds. Each worker evaluates one query at a time, so the
//! number of queries in flight, and the memory they hold, is bounded by the number of workers.
//! What a worker does with a query job, compare its result or falsify rules on it, is the run's
//! [`QueryMode`], and every job is run at its own point of its file's log by [`run_job`].
//!
//! The results do not depend on the schedule: a file's statuses come from one statement pass
//! and from queries that each see the tables of their own point of the log, and the counts and
//! the line-ordered fails of [`FileResult`] are the same in any order of arrival (as is what
//! each mode finds, by the mode's own tally).
//!
//! **Stopping and resuming.** The run's [`Observer`] is told of each file's result when it is
//! complete, and of how far each unfinished file got ([`FileState`], partial) at every progress
//! tick and when the run ends; `falsify --results` keeps both (`super::checkpoint`). Once the
//! observer says to stop, no unit and no query job starts, and the files not finished are left
//! unfinished. A later run is given each unfinished file's [`Partial`] and runs only the jobs it
//! does not count, after checking that the file's statement pass left the same jobs. Since a
//! job's answer depends only on the job, a file resumed this way ends with the result one
//! uninterrupted run gives.

use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use md5::{Digest, Md5};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use super::config::Exclusions;
use super::cursor::{Cursor, CursorError};
use super::file::{FilePass, QueryJob, run_statements};
use super::report::{FileResult, FileRun};
use super::suite::{Record, SuiteError};
use crate::frontend::PARSER_STACK;
use crate::protocol::Change;
use crate::runner::{Engine, EngineError};

/// A run's mode: the request it makes for each query job, and how it counts the answer.
pub trait QueryMode: Sync {
    /// What the mode finds in a file's queries beside their statuses, counted per file.
    type Found: Default + Send;
    /// What the mode keeps of the answer to one job's request until it is counted.
    type Answer;
    /// Makes the mode's request for `job` of `engine`, which is at the job's point of its file's
    /// log, and reduces the answer to what [`QueryMode::tally`] counts.
    fn ask<E: Engine>(&self, engine: &mut E, job: &QueryJob) -> Result<Self::Answer, EngineError>;
    /// Counts the answer to `job`'s request, or why there is none, into its file's statuses and
    /// findings.
    fn tally(
        &self,
        result: &mut FileResult,
        found: &mut Self::Found,
        job: &QueryJob,
        answer: Result<Self::Answer, CursorError>,
    );
}

/// Makes `mode`'s request for `job`, a query job of `file` whose log is `log`, at the job's own
/// point of that log: the query sees the tables as they were when its record was reached.
pub fn run_job<M: QueryMode, E: Engine>(
    mode: &M,
    cursor: &mut Cursor<E>,
    file: usize,
    log: &[Change],
    job: &QueryJob,
) -> Result<M::Answer, CursorError> {
    cursor.request(file, job.log(log), |engine| mode.ask(engine, job))
}

#[derive(Debug, Error)]
pub enum ScheduleError {
    #[error("a worker thread panicked")]
    Panicked,
    #[error("cannot start a worker thread: {0}")]
    Spawn(std::io::Error),
    #[error("{missing} of {total} files have no result")]
    Missing { missing: usize, total: usize },
    #[error("cannot record a result: {0}")]
    Record(String),
}

/// How far a file's queries got: the query jobs its statement pass left, which of them are
/// counted in its result, and the worker time spent on it so far.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Progressed {
    /// The number of query jobs the statement pass left.
    pub jobs: usize,
    /// What identifies those jobs ([`signature`]), so a resumed file is checked to have the same.
    pub signature: String,
    /// The counted jobs, as half-open ranges of job indices in increasing order.
    pub done: Vec<(usize, usize)>,
    /// Worker seconds spent on the file, over every run that worked on it. Used for estimates
    /// only; it is not a result.
    pub seconds: f64,
}

impl Progressed {
    /// The number of counted jobs.
    pub fn counted(&self) -> usize {
        self.done.iter().map(|(a, b)| b.saturating_sub(*a)).sum()
    }

    /// Whether every job is counted.
    pub fn complete(&self) -> bool {
        self.counted() == self.jobs
    }

    /// The counted jobs as a flag per job; `None` if a range is out of order or out of bounds.
    fn flags(&self) -> Option<Vec<bool>> {
        let mut flags = vec![false; self.jobs];
        let mut last = 0;
        for &(a, b) in &self.done {
            if a < last || b < a || b > self.jobs {
                return None;
            }
            for f in flags.get_mut(a..b)? {
                *f = true;
            }
            last = b;
        }
        Some(flags)
    }
}

/// The ranges of the set flags, in increasing order.
fn ranges(flags: &[bool]) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = Vec::new();
    for (i, _) in flags.iter().enumerate().filter(|(_, f)| **f) {
        match out.last_mut() {
            Some((_, end)) if *end == i => *end = i + 1,
            Some(_) | None => out.push((i, i + 1)),
        }
    }
    out
}

/// What identifies the query jobs a statement pass left: each job's record line and point of the
/// log. Two passes of the same file that agree on it left the same jobs.
pub fn signature(jobs: &[QueryJob]) -> String {
    let mut md5 = Md5::new();
    for job in jobs {
        md5.update(format!("{}:{}\n", job.line, job.log_len).as_bytes());
    }
    format!("{:x}", md5.finalize())
}

/// What an earlier run counted of a file it did not finish.
#[derive(Clone, Debug, PartialEq)]
pub struct Partial<F> {
    /// The statuses of the statement pass and of the counted jobs.
    pub result: FileResult,
    /// What the mode found in the counted jobs.
    pub found: F,
    pub progress: Progressed,
}

/// A file's state as an [`Observer`] is told of it: complete when every job is counted.
pub struct FileState<'r, F> {
    pub file: &'r str,
    pub result: &'r FileResult,
    pub found: &'r F,
    pub progress: Progressed,
}

/// Where a file is in the run, as a progress report shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Not taken up yet.
    Waiting,
    /// Its statements are running.
    Reading,
    /// Its query jobs are queued or running.
    Querying,
    /// Its result is complete.
    Done,
}

/// One file in a progress report.
#[derive(Clone, Debug, PartialEq)]
pub struct FileProgress {
    pub phase: Phase,
    /// Jobs counted, including those of an earlier run.
    pub counted: usize,
    /// The jobs the statement pass left, once it has run.
    pub jobs: Option<usize>,
    /// Worker seconds spent on the file, including earlier runs.
    pub seconds: f64,
    /// How long ago this run took the file up, if it did.
    pub running_for: Option<Duration>,
}

/// The run's progress: every file, in the order of the run's files.
#[derive(Clone, Debug, PartialEq)]
pub struct Progress {
    pub elapsed: Duration,
    pub files: Vec<FileProgress>,
}

/// What a run tells, and asks, its caller as it goes. Every method is called under the
/// schedule's lock, so calls never overlap.
pub trait Observer<F>: Sync {
    /// Whether to stop: once true, no unit or query job starts.
    fn stop(&self) -> bool {
        false
    }
    /// A file's state: complete once, when its result is complete, and partial for an
    /// unfinished file at each progress tick where it moved and when the run ends. An error
    /// ends the run.
    fn record(&self, _state: &FileState<'_, F>) -> Result<(), String> {
        Ok(())
    }
    /// Something the caller should know, such as a resumed file run again from the start.
    fn note(&self, _message: &str) {}
    /// The run's progress, every [`Options::every`].
    fn tick(&self, _progress: &Progress) {}
}

/// An observer that never stops a run and keeps nothing.
#[cfg(test)]
pub struct Quiet;

#[cfg(test)]
impl<F> Observer<F> for Quiet {}

/// What is left of a file once its statements ran: its log, and the queries to run against it.
struct Work {
    log: Vec<Change>,
    jobs: Vec<QueryJob>,
}

/// A unit of work.
enum Unit {
    /// Read file `.0` and run its statements.
    Read(usize),
    /// Run some query jobs of a file, by index.
    Queries {
        file: usize,
        work: Arc<Work>,
        jobs: Vec<usize>,
    },
}

/// A file whose queries are still running, and what its mode has found in those that ran.
struct Pending<F> {
    result: FileResult,
    found: F,
    signature: String,
    counted: Vec<bool>,
    remaining: usize,
    /// Whether jobs were counted since the observer last heard of the file.
    dirty: bool,
}

impl<F> Pending<F> {
    fn progress(&self, seconds: f64) -> Progressed {
        Progressed {
            jobs: self.counted.len(),
            signature: self.signature.clone(),
            done: ranges(&self.counted),
            seconds,
        }
    }
}

/// A file's place in the run.
enum Slot<F> {
    Waiting(Option<Partial<F>>),
    Reading(Option<Partial<F>>),
    Querying(Box<Pending<F>>),
    Done(FileRun<F>),
}

struct State<F> {
    units: VecDeque<Unit>,
    /// Units taken and not yet finished. A worker that finds no unit waits while any is
    /// running, since a `Read` adds units.
    running: usize,
    slots: Vec<Slot<F>>,
    /// Worker seconds per file, including earlier runs.
    seconds: Vec<f64>,
    /// When this run took each file up.
    started: Vec<Option<Instant>>,
    /// Whether the observer said to stop.
    stopped: bool,
    /// The first error the observer returned.
    failed: Option<String>,
}

struct Shared<'a, F, O: ?Sized> {
    state: Mutex<State<F>>,
    wake: Condvar,
    files: &'a [String],
    observer: &'a O,
    began: Instant,
}

/// Marks a taken unit finished when dropped, also when its worker panics, so that no other
/// worker waits for it forever.
struct Running<'s, 'a, F, O: ?Sized>(&'s Shared<'a, F, O>);

impl<F, O: ?Sized> Drop for Running<'_, '_, F, O> {
    fn drop(&mut self) {
        // The count must go down even if another worker poisoned the lock by panicking; the
        // others then see the poison on their next lock and stop with an error.
        let mut state = self.0.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.running -= 1;
        drop(state);
        self.0.wake.notify_all();
    }
}

/// How long a waiting worker sleeps before it asks the observer again whether to stop.
const POLL: Duration = Duration::from_millis(500);

impl<F: Default, O: Observer<F> + ?Sized> Shared<'_, F, O> {
    fn lock(&self) -> Result<MutexGuard<'_, State<F>>, ScheduleError> {
        self.state.lock().map_err(|_| ScheduleError::Panicked)
    }

    fn name(&self, file: usize) -> &str {
        self.files.get(file).map_or("", String::as_str)
    }

    /// Whether to stop, asking the observer; once stopped, always.
    fn should_stop(&self, state: &mut State<F>) -> bool {
        if !state.stopped && (state.failed.is_some() || self.observer.stop()) {
            state.stopped = true;
        }
        state.stopped
    }

    /// Whether a worker running a unit should stop before its next job.
    fn stopping(&self) -> Result<bool, ScheduleError> {
        let mut state = self.lock()?;
        Ok(self.should_stop(&mut state))
    }

    /// The next unit, preferring one of `prefer`, the file the worker's engine holds; `None`
    /// once every unit is done or the run stops.
    fn take(&self, prefer: Option<usize>) -> Result<Option<Unit>, ScheduleError> {
        let mut state = self.lock()?;
        loop {
            if let Some(error) = &state.failed {
                return Err(ScheduleError::Record(error.clone()));
            }
            if self.should_stop(&mut state) {
                return Ok(None);
            }
            let preferred = prefer.and_then(|f| {
                state
                    .units
                    .iter()
                    .position(|u| matches!(u, Unit::Queries { file, .. } if *file == f))
            });
            let unit = match preferred {
                Some(at) => state.units.remove(at),
                None => state.units.pop_front(),
            };
            if let Some(unit) = unit {
                state.running += 1;
                if let Unit::Read(file) = &unit {
                    if let Some(slot) = state.slots.get_mut(*file)
                        && let Slot::Waiting(resume) = slot
                    {
                        *slot = Slot::Reading(resume.take());
                    }
                    if let Some(at) = state.started.get_mut(*file) {
                        *at = Some(Instant::now());
                    }
                }
                return Ok(Some(unit));
            }
            if state.running == 0 {
                return Ok(None);
            }
            state = self
                .wake
                .wait_timeout(state, POLL)
                .map_err(|_| ScheduleError::Panicked)?
                .0;
        }
    }

    /// Adds worker time to a file.
    fn spend(state: &mut State<F>, file: usize, spent: Duration) {
        if let Some(s) = state.seconds.get_mut(file) {
            *s += spent.as_secs_f64();
        }
    }

    /// Records a file's final result and tells the observer.
    fn finish(
        &self,
        state: &mut State<F>,
        file: usize,
        result: FileResult,
        found: F,
        progress: Progressed,
    ) {
        let run = FileRun {
            file: self.name(file).to_owned(),
            result,
            found,
        };
        let told = self.observer.record(&FileState {
            file: &run.file,
            result: &run.result,
            found: &run.found,
            progress,
        });
        if let Err(e) = told
            && state.failed.is_none()
        {
            state.failed = Some(e);
        }
        if let Some(slot) = state.slots.get_mut(file) {
            *slot = Slot::Done(run);
        }
    }

    /// Records a file that could not be read.
    fn unreadable(&self, file: usize, error: String, spent: Duration) -> Result<(), ScheduleError> {
        let mut state = self.lock()?;
        Self::spend(&mut state, file, spent);
        let seconds = state.seconds.get(file).copied().unwrap_or_default();
        let progress = Progressed {
            jobs: 0,
            signature: signature(&[]),
            done: Vec::new(),
            seconds,
        };
        self.finish(
            &mut state,
            file,
            FileResult::failed(error),
            F::default(),
            progress,
        );
        Ok(())
    }

    /// Records a file whose statements ran: done if it has no query left to run, else its
    /// query units go ahead of every other unit, in log order. An earlier run's partial result
    /// for the file is taken up if the pass left the same jobs, and dropped, with a note,
    /// otherwise.
    fn statements_done(
        &self,
        file: usize,
        pass: FilePass,
        per_unit: usize,
        spent: Duration,
    ) -> Result<(), ScheduleError> {
        let FilePass { result, log, jobs } = pass;
        let signature = signature(&jobs);
        let mut state = self.lock()?;
        Self::spend(&mut state, file, spent);
        let resume = match state.slots.get_mut(file) {
            Some(Slot::Reading(resume)) => resume.take(),
            Some(Slot::Waiting(_) | Slot::Querying(_) | Slot::Done(_)) | None => None,
        };
        let resumed = resume.and_then(|partial| {
            let flags = partial.progress.flags();
            match flags {
                Some(counted)
                    if partial.progress.jobs == jobs.len()
                        && partial.progress.signature == signature =>
                {
                    Some((partial.result, partial.found, counted))
                }
                Some(_) | None => {
                    self.observer.note(&format!(
                        "{}: the recorded partial result does not match this run's statement \
                         pass ({} jobs, signature {}; now {} jobs, signature {signature}); the \
                         file is run again from the start",
                        self.name(file),
                        partial.progress.jobs,
                        partial.progress.signature,
                        jobs.len()
                    ));
                    None
                }
            }
        });
        let (result, found, counted) =
            resumed.unwrap_or_else(|| (result, F::default(), vec![false; jobs.len()]));
        let todo: Vec<usize> = (0..jobs.len())
            .filter(|&i| !counted.get(i).copied().unwrap_or(false))
            .collect();
        let pending = Pending {
            result,
            found,
            signature,
            counted,
            remaining: todo.len(),
            dirty: false,
        };
        if todo.is_empty() {
            let seconds = state.seconds.get(file).copied().unwrap_or_default();
            let progress = pending.progress(seconds);
            self.finish(&mut state, file, pending.result, pending.found, progress);
            return Ok(());
        }
        let work = Arc::new(Work { log, jobs });
        let chunks: Vec<Vec<usize>> = todo
            .chunks(per_unit.max(1))
            .map(<[usize]>::to_vec)
            .collect();
        for jobs in chunks.into_iter().rev() {
            state.units.push_front(Unit::Queries {
                file,
                work: Arc::clone(&work),
                jobs,
            });
        }
        if let Some(slot) = state.slots.get_mut(file) {
            *slot = Slot::Querying(Box::new(pending));
        }
        drop(state);
        self.wake.notify_all();
        Ok(())
    }

    /// Counts the answer to query job `index` of a file, and finishes the file once its last
    /// job is in.
    fn job_done<M: QueryMode<Found = F>>(
        &self,
        mode: &M,
        file: usize,
        index: usize,
        job: &QueryJob,
        answer: Result<M::Answer, CursorError>,
        spent: Duration,
    ) -> Result<(), ScheduleError> {
        let mut state = self.lock()?;
        Self::spend(&mut state, file, spent);
        let Some(Slot::Querying(pending)) = state.slots.get_mut(file) else {
            return Ok(());
        };
        match pending.counted.get_mut(index) {
            Some(flag) if !*flag => *flag = true,
            Some(_) | None => return Ok(()),
        }
        mode.tally(&mut pending.result, &mut pending.found, job, answer);
        pending.remaining = pending.remaining.saturating_sub(1);
        pending.dirty = true;
        if pending.remaining == 0 {
            let seconds = state.seconds.get(file).copied().unwrap_or_default();
            if let Some(slot) = state.slots.get_mut(file)
                && let Slot::Querying(pending) = std::mem::replace(slot, Slot::Waiting(None))
            {
                let progress = pending.progress(seconds);
                self.finish(&mut state, file, pending.result, pending.found, progress);
            }
        }
        Ok(())
    }

    /// Tells the observer how far every unfinished file that moved got.
    fn record_partials(&self, state: &mut State<F>) {
        let mut failed = None;
        for (file, slot) in state.slots.iter_mut().enumerate() {
            let Slot::Querying(pending) = slot else {
                continue;
            };
            if !pending.dirty {
                continue;
            }
            let seconds = state.seconds.get(file).copied().unwrap_or_default();
            let told = self.observer.record(&FileState {
                file: self.name(file),
                result: &pending.result,
                found: &pending.found,
                progress: pending.progress(seconds),
            });
            match told {
                Ok(()) => pending.dirty = false,
                Err(e) => {
                    failed.get_or_insert(e);
                }
            }
        }
        if let Some(e) = failed
            && state.failed.is_none()
        {
            state.failed = Some(e);
        }
    }

    /// Reads a file and runs its statements on `cursor`'s engine.
    fn read_file<E: Engine>(
        &self,
        file: usize,
        read: &(impl Fn(&str) -> Result<Vec<Record>, SuiteError> + Sync),
        exclusions: &Exclusions,
        cursor: &mut Cursor<E>,
        per_unit: usize,
    ) -> Result<(), ScheduleError> {
        let began = Instant::now();
        let name = self.name(file);
        match read(name) {
            Ok(records) => {
                let none = BTreeMap::new();
                let excluded = exclusions.get(name).unwrap_or(&none);
                let pass = run_statements(records, cursor, file, excluded);
                self.statements_done(file, pass, per_unit, began.elapsed())
            }
            Err(e) => self.unreadable(file, e.to_string(), began.elapsed()),
        }
    }

    /// Runs query jobs `jobs` of `file` on `cursor`'s engine, one at a time, until the run
    /// stops.
    fn run_jobs<M: QueryMode<Found = F>, E: Engine>(
        &self,
        mode: &M,
        cursor: &mut Cursor<E>,
        file: usize,
        work: &Work,
        jobs: &[usize],
    ) -> Result<(), ScheduleError> {
        for &index in jobs {
            if self.stopping()? {
                break;
            }
            let Some(job) = work.jobs.get(index) else {
                continue;
            };
            let began = Instant::now();
            let answer = run_job(mode, cursor, file, &work.log, job);
            self.job_done(mode, file, index, job, answer, began.elapsed())?;
        }
        Ok(())
    }

    /// Ticks every `every` until `finished` holds `true`; never if `every` is `None`.
    fn tick_until(
        &self,
        every: Option<Duration>,
        finished: &(Mutex<bool>, Condvar),
    ) -> Result<(), ScheduleError> {
        let Some(every) = every else {
            return Ok(());
        };
        let (lock, wake) = finished;
        let mut done = lock.lock().map_err(|_| ScheduleError::Panicked)?;
        loop {
            done = wake
                .wait_timeout_while(done, every, |d| !*d)
                .map_err(|_| ScheduleError::Panicked)?
                .0;
            if *done {
                return Ok(());
            }
            // Ticking while `finished` is held cannot deadlock: no worker takes it, only the
            // thread that joins the workers, after they stopped.
            self.tick()?;
        }
    }

    /// Records the unfinished files and reports progress.
    fn tick(&self) -> Result<(), ScheduleError> {
        let mut state = self.lock()?;
        self.record_partials(&mut state);
        let now = Instant::now();
        let files = state
            .slots
            .iter()
            .enumerate()
            .map(|(file, slot)| {
                let (phase, counted, jobs) = match slot {
                    Slot::Waiting(resume) | Slot::Reading(resume) => {
                        let phase = if matches!(slot, Slot::Reading(_)) {
                            Phase::Reading
                        } else {
                            Phase::Waiting
                        };
                        let counted = resume.as_ref().map(|p| p.progress.counted());
                        let jobs = resume.as_ref().map(|p| p.progress.jobs);
                        (phase, counted.unwrap_or(0), jobs)
                    }
                    Slot::Querying(p) => (
                        Phase::Querying,
                        p.counted.len() - p.remaining,
                        Some(p.counted.len()),
                    ),
                    Slot::Done(_) => (Phase::Done, 0, None),
                };
                FileProgress {
                    phase,
                    counted,
                    jobs,
                    seconds: state.seconds.get(file).copied().unwrap_or_default(),
                    running_for: match phase {
                        Phase::Reading | Phase::Querying => state
                            .started
                            .get(file)
                            .copied()
                            .flatten()
                            .map(|t| now.saturating_duration_since(t)),
                        Phase::Waiting | Phase::Done => None,
                    },
                }
            })
            .collect();
        self.observer.tick(&Progress {
            elapsed: now.saturating_duration_since(self.began),
            files,
        });
        Ok(())
    }
}

/// How to run a set of files.
pub struct Options {
    /// Worker threads, one engine each.
    pub jobs: usize,
    /// Query jobs per unit of work.
    pub queries_per_unit: usize,
    /// How often to report progress to the observer (and record unfinished files); never if
    /// `None`.
    pub every: Option<Duration>,
}

/// What a run produced.
#[derive(Debug)]
pub struct Ran<F> {
    /// The files whose result is complete, in the order of the run's files.
    pub runs: Vec<FileRun<F>>,
    /// The files left unfinished because the observer said to stop, in the same order.
    pub unfinished: Vec<String>,
}

/// Runs `files`, read by `read`, each worker on an engine from `engine`, doing what `mode` says
/// with each query job. `resume` holds, per file, what an earlier run counted of it, if
/// anything. The complete results come back in the order of `files`; a file is unfinished only
/// if the observer said to stop.
#[expect(
    clippy::too_many_arguments,
    reason = "each argument is a distinct input of the run"
)]
pub fn run_files<E, R, G, M, O>(
    files: &[String],
    resume: Vec<Option<Partial<M::Found>>>,
    exclusions: &Exclusions,
    read: R,
    engine: G,
    mode: &M,
    options: &Options,
    observer: &O,
) -> Result<Ran<M::Found>, ScheduleError>
where
    E: Engine,
    R: Fn(&str) -> Result<Vec<Record>, SuiteError> + Sync,
    G: Fn() -> E + Sync,
    M: QueryMode,
    O: Observer<M::Found> + ?Sized,
{
    let mut resume = resume.into_iter();
    let resume: Vec<Option<Partial<M::Found>>> =
        files.iter().map(|_| resume.next().flatten()).collect();
    let seconds = resume
        .iter()
        .map(|p| p.as_ref().map_or(0.0, |p| p.progress.seconds))
        .collect();
    let shared = Shared {
        state: Mutex::new(State {
            units: (0..files.len()).map(Unit::Read).collect(),
            running: 0,
            slots: resume.into_iter().map(Slot::Waiting).collect(),
            seconds,
            started: files.iter().map(|_| None).collect(),
            stopped: false,
            failed: None,
        }),
        wake: Condvar::new(),
        files,
        observer,
        began: Instant::now(),
    };
    let worker = || -> Result<(), ScheduleError> {
        let mut cursor = Cursor::new(engine());
        while let Some(unit) = shared.take(cursor.file())? {
            let _running = Running(&shared);
            match unit {
                Unit::Read(file) => {
                    shared.read_file(
                        file,
                        &read,
                        exclusions,
                        &mut cursor,
                        options.queries_per_unit,
                    )?;
                }
                Unit::Queries { file, work, jobs } => {
                    shared.run_jobs(mode, &mut cursor, file, &work, &jobs)?;
                }
            }
        }
        Ok(())
    };
    let finished = (Mutex::new(false), Condvar::new());
    let ticker = || shared.tick_until(options.every, &finished);
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..options.jobs.max(1) {
            let handle = thread::Builder::new()
                .stack_size(PARSER_STACK)
                .spawn_scoped(scope, worker)
                .map_err(ScheduleError::Spawn)?;
            handles.push(handle);
        }
        let ticking = thread::Builder::new()
            .spawn_scoped(scope, ticker)
            .map_err(ScheduleError::Spawn)?;
        // Joining every handle here keeps a panic from propagating out of the scope; it is
        // reported as an error once all workers have stopped.
        let mut outcome = Ok(());
        for handle in handles {
            let joined = handle.join().unwrap_or(Err(ScheduleError::Panicked));
            if outcome.is_ok() {
                outcome = joined;
            }
        }
        {
            let (lock, wake) = &finished;
            *lock.lock().unwrap_or_else(PoisonError::into_inner) = true;
            wake.notify_all();
        }
        let reported = ticking.join().unwrap_or(Err(ScheduleError::Panicked));
        outcome.and(reported)
    })?;
    // What the unfinished files got is recorded before the run ends, so a stopped run loses only
    // the jobs that were running.
    {
        let mut state = shared.lock()?;
        shared.record_partials(&mut state);
    }
    let state = shared
        .state
        .into_inner()
        .map_err(|_| ScheduleError::Panicked)?;
    if let Some(error) = state.failed {
        return Err(ScheduleError::Record(error));
    }
    let mut runs = Vec::new();
    let mut unfinished = Vec::new();
    for (file, slot) in files.iter().zip(state.slots) {
        match slot {
            Slot::Done(run) => runs.push(run),
            Slot::Waiting(_) | Slot::Reading(_) | Slot::Querying(_) => {
                unfinished.push(file.clone());
            }
        }
    }
    if !unfinished.is_empty() && !state.stopped {
        return Err(ScheduleError::Missing {
            missing: unfinished.len(),
            total: files.len(),
        });
    }
    Ok(Ran { runs, unfinished })
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::super::check::Check;
    use super::super::suite::parse;
    use super::super::testing::{Counting, Fake, check_file};
    use super::*;
    use crate::protocol::{FalsifyReport, ResultSet};
    use crate::raw::RawQuery;

    /// Small files exercising statements between queries, poison, a failing statement, a
    /// timeout and an engine-specific record.
    fn corpus() -> Vec<(String, String)> {
        let mut files = Vec::new();
        for i in 0..12 {
            let mut text = String::from(
                "statement ok\nCREATE TABLE t(a INTEGER)\n\nstatement ok\nCREATE TABLE bad(a INTEGER)\n\n\
                 statement ok\nCREATE TABLE slow(a INTEGER)\n\n",
            );
            for j in 0..i + 3 {
                let values: Vec<String> = (0..=j).map(|v| v.to_string()).collect();
                text.push_str("statement ok\nINSERT INTO t VALUES (");
                text.push_str(&j.to_string());
                text.push_str(")\n\nquery I rowsort\nSELECT a FROM t\n----\n");
                text.push_str(&values.join("\n"));
                text.push_str("\n\nskipif x\nquery I\nSELECT 1\n----\n2\n\n");
                if j % 4 == 1 {
                    text.push_str("query I\nSELECT a FROM slow\n----\n\n");
                }
                if j % 5 == 2 {
                    text.push_str(
                        "statement ok\nUPDATE t SET a = 1\n\nquery I\nSELECT a FROM t\n----\n\n",
                    );
                }
            }
            files.push((format!("f{i}.test"), text));
        }
        files
    }

    fn names(corpus: &[(String, String)]) -> Vec<String> {
        corpus.iter().map(|(n, _)| n.clone()).collect()
    }

    fn reader(corpus: &[(String, String)]) -> impl Fn(&str) -> Result<Vec<Record>, SuiteError> {
        |name: &str| {
            let text = corpus
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.as_str());
            parse(text.unwrap_or_default())
        }
    }

    fn options(jobs: usize, queries_per_unit: usize) -> Options {
        Options {
            jobs,
            queries_per_unit,
            every: None,
        }
    }

    fn sequential(corpus: &[(String, String)]) -> Vec<FileResult> {
        corpus
            .iter()
            .enumerate()
            .map(|(i, (_, text))| {
                let mut cursor = Cursor::new(Fake::default());
                check_file(parse(text).unwrap(), &mut cursor, i, &BTreeMap::new())
            })
            .collect()
    }

    fn parallel(corpus: &[(String, String)], jobs: usize) -> Vec<FileResult> {
        let names = names(corpus);
        let ran = run_files(
            &names,
            Vec::new(),
            &Exclusions::new(),
            reader(corpus),
            Fake::default,
            &Check,
            &options(jobs, 2),
            &Quiet,
        )
        .unwrap();
        assert_eq!(ran.unfinished, Vec::<String>::new());
        assert!(ran.runs.iter().map(|r| &r.file).eq(&names), "in file order");
        ran.runs.into_iter().map(|r| r.result).collect()
    }

    #[test]
    fn the_parallel_result_equals_the_sequential_one() {
        let corpus = corpus();
        let expected = sequential(&corpus);
        assert!(expected.iter().all(|r| r.pass > 0 && !r.fails.is_empty()));
        for jobs in [1, 3, 8] {
            assert_eq!(parallel(&corpus, jobs), expected, "{jobs} workers");
        }
    }

    #[test]
    fn every_statement_failure_is_reported() {
        let corpus = corpus();
        for result in parallel(&corpus, 8) {
            let bad: Vec<_> = result
                .fails
                .iter()
                .filter(|f| f.reason == "the fake fails bad")
                .map(|f| f.line)
                .collect();
            assert_eq!(bad, [4], "{result:?}");
            assert!(result.unsupported.contains_key("statement Update"));
        }
    }

    #[test]
    fn an_unreadable_file_is_an_error_of_that_file() {
        let names = vec!["a.test".to_owned(), "b.test".to_owned()];
        let read = |name: &str| {
            parse(if name == "a.test" {
                "bogus\n"
            } else {
                "halt\n"
            })
        };
        let ran = run_files(
            &names,
            Vec::new(),
            &Exclusions::new(),
            read,
            Fake::default,
            &Check,
            &options(2, 1),
            &Quiet,
        )
        .unwrap();
        assert_eq!(
            ran.runs
                .iter()
                .map(|r| r.result.error.as_deref())
                .collect::<Vec<_>>(),
            [Some("line 1: unknown record type 'bogus'"), None]
        );
    }

    /// Panics on its first query.
    struct Panicking;

    impl Engine for Panicking {
        fn reset(&mut self) -> Result<(), EngineError> {
            Ok(())
        }
        fn apply(&mut self, _: &Change) -> Result<(), EngineError> {
            Ok(())
        }
        fn query(&mut self, _: &RawQuery) -> Result<ResultSet, EngineError> {
            panic!("a bug in an engine")
        }
        fn falsify(
            &mut self,
            _: &RawQuery,
            _: u64,
            _: Option<&[String]>,
        ) -> Result<FalsifyReport, EngineError> {
            panic!("a bug in an engine")
        }
    }

    #[test]
    fn a_panicking_worker_ends_the_run_with_an_error_instead_of_hanging() {
        let corpus = corpus();
        let outcome = run_files(
            &names(&corpus),
            Vec::new(),
            &Exclusions::new(),
            reader(&corpus),
            || Panicking,
            &Check,
            &options(4, 2),
            &Quiet,
        );
        assert!(
            matches!(outcome, Err(ScheduleError::Panicked)),
            "{outcome:?}"
        );
    }

    /// Stops once `after` queries were answered, and keeps the last state recorded of each file
    /// and every note.
    struct Recorder<'c> {
        answered: &'c AtomicUsize,
        after: usize,
        last: Mutex<BTreeMap<String, Partial<()>>>,
        notes: Mutex<Vec<String>>,
    }

    impl Observer<()> for Recorder<'_> {
        fn stop(&self) -> bool {
            self.answered.load(Ordering::SeqCst) >= self.after
        }
        fn record(&self, state: &FileState<'_, ()>) -> Result<(), String> {
            let partial = Partial {
                result: state.result.clone(),
                found: (),
                progress: state.progress.clone(),
            };
            self.last
                .lock()
                .unwrap()
                .insert(state.file.to_owned(), partial);
            Ok(())
        }
        fn note(&self, message: &str) {
            self.notes.lock().unwrap().push(message.to_owned());
        }
    }

    /// Runs `corpus` until `after` queries were answered, resuming each file from `resume`.
    fn slice(
        corpus: &[(String, String)],
        resume: &BTreeMap<String, Partial<()>>,
        after: usize,
        jobs: usize,
    ) -> (Ran<()>, BTreeMap<String, Partial<()>>, Vec<String>) {
        // As `falsify --results` does, a file recorded complete is not run again.
        let names: Vec<String> = names(corpus)
            .into_iter()
            .filter(|n| !resume.get(n).is_some_and(|p| p.progress.complete()))
            .collect();
        let answered = AtomicUsize::new(0);
        let recorder = Recorder {
            answered: &answered,
            after,
            last: Mutex::new(BTreeMap::new()),
            notes: Mutex::new(Vec::new()),
        };
        let resume = names.iter().map(|n| resume.get(n).cloned()).collect();
        let ran = run_files(
            &names,
            resume,
            &Exclusions::new(),
            reader(corpus),
            || Counting(Fake::default(), &answered),
            &Check,
            &options(jobs, 3),
            &recorder,
        )
        .unwrap();
        let last = recorder.last.into_inner().unwrap();
        let notes = recorder.notes.into_inner().unwrap();
        (ran, last, notes)
    }

    /// A run stopped part-way and resumed from what it recorded, slice after slice, ends with
    /// the results of one uninterrupted run: the files finished in each slice, and the files
    /// finished from a partial record of an earlier one.
    #[test]
    fn a_stopped_run_resumed_from_its_records_gives_the_uninterrupted_results() {
        let corpus = corpus();
        let expected = sequential(&corpus);
        for jobs in [1, 3] {
            let mut recorded: BTreeMap<String, Partial<()>> = BTreeMap::new();
            let mut slices = 0;
            loop {
                slices += 1;
                assert!(slices < 100, "no progress");
                let (ran, last, notes) = slice(&corpus, &recorded, 7, jobs);
                assert_eq!(notes, Vec::<String>::new());
                for (file, partial) in last {
                    let old = recorded.get(&file).map_or(0, |p| p.progress.counted());
                    assert!(partial.progress.counted() >= old, "{file} went back");
                    recorded.insert(file, partial);
                }
                if ran.unfinished.is_empty() {
                    break;
                }
            }
            assert!(slices > 3, "the run was cut into slices: {slices}");
            let results: Vec<FileResult> = names(&corpus)
                .iter()
                .map(|n| {
                    let p = &recorded[n];
                    assert!(p.progress.complete(), "{n}: {:?}", p.progress);
                    p.result.clone()
                })
                .collect();
            assert_eq!(results, expected, "{jobs} workers");
        }
    }

    /// A partial record whose jobs are not the ones the statement pass leaves now is dropped,
    /// with a note, and the file is run from the start.
    #[test]
    fn a_partial_record_of_other_jobs_is_dropped_with_a_note() {
        let corpus: Vec<(String, String)> = corpus().into_iter().take(1).collect();
        let (_, mut recorded, _) = slice(&corpus, &BTreeMap::new(), 2, 1);
        let partial = recorded.get_mut("f0.test").unwrap();
        assert!(!partial.progress.complete());
        partial.progress.signature = "other".into();
        partial.result.pass += 100;
        let (ran, last, notes) = slice(&corpus, &recorded, usize::MAX, 1);
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(
            notes[0].contains("is run again from the start"),
            "{notes:?}"
        );
        assert_eq!(ran.runs.len(), 1);
        assert_eq!(last["f0.test"].result, sequential(&corpus)[0]);
    }

    #[test]
    fn ranges_round_trip_through_flags() {
        let flags = [true, true, false, true, false, false, true];
        let progress = Progressed {
            jobs: flags.len(),
            signature: String::new(),
            done: ranges(&flags),
            seconds: 0.0,
        };
        assert_eq!(progress.done, [(0, 2), (3, 4), (6, 7)]);
        assert_eq!(progress.flags().unwrap(), flags);
        assert_eq!(progress.counted(), 4);
        let bad = Progressed {
            done: vec![(3, 4), (0, 2)],
            ..progress
        };
        assert_eq!(bad.flags(), None);
    }
}
