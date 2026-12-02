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

use std::collections::{BTreeMap, VecDeque};
use std::ops::Range;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;

use thiserror::Error;

use crate::cursor::{Cursor, CursorError};
use crate::exclusions::Exclusions;
use crate::file::{FilePass, QueryJob, run_statements};
use crate::frontend::PARSER_STACK;
use crate::mode::{QueryMode, run_job};
use crate::protocol::Change;
use crate::result::{FileResult, FileRun};
use crate::runner::Engine;
use crate::suite::{Record, SuiteError};

#[derive(Debug, Error)]
pub enum ScheduleError {
    #[error("a worker thread panicked")]
    Panicked,
    #[error("cannot start a worker thread: {0}")]
    Spawn(std::io::Error),
    #[error("{missing} of {total} files have no result")]
    Missing { missing: usize, total: usize },
}

/// What is left of a file once its statements ran: its log, and the queries to run against it.
struct Work {
    log: Vec<Change>,
    jobs: Vec<QueryJob>,
}

/// A unit of work.
enum Unit {
    /// Read file `.0` and run its statements.
    Read(usize),
    /// Run some query jobs of a file.
    Queries {
        file: usize,
        work: Arc<Work>,
        jobs: Range<usize>,
    },
}

/// A file whose queries are still running, and what its mode has found in those that ran.
struct Pending<F> {
    result: FileResult,
    found: F,
    remaining: usize,
}

struct State<F> {
    units: VecDeque<Unit>,
    /// Units taken and not yet finished. A worker that finds no unit waits while any is
    /// running, since a `Read` adds units.
    running: usize,
    pending: Vec<Option<Pending<F>>>,
    done: Vec<Option<(FileResult, F)>>,
}

struct Shared<'a, F> {
    state: Mutex<State<F>>,
    wake: Condvar,
    files: &'a [String],
    progress: &'a (dyn Fn(&str) + Sync),
}

/// Marks a taken unit finished when dropped, also when its worker panics, so that no other
/// worker waits for it forever.
struct Running<'s, 'a, F>(&'s Shared<'a, F>);

impl<F> Drop for Running<'_, '_, F> {
    fn drop(&mut self) {
        // The count must go down even if another worker poisoned the lock by panicking; the
        // others then see the poison on their next lock and stop with an error.
        let mut state = self.0.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.running -= 1;
        drop(state);
        self.0.wake.notify_all();
    }
}

impl<F: Default> Shared<'_, F> {
    fn lock(&self) -> Result<MutexGuard<'_, State<F>>, ScheduleError> {
        self.state.lock().map_err(|_| ScheduleError::Panicked)
    }

    /// The next unit, preferring one of `prefer`, the file the worker's engine holds; `None`
    /// once every unit is done.
    fn take(&self, prefer: Option<usize>) -> Result<Option<Unit>, ScheduleError> {
        let mut state = self.lock()?;
        loop {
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
                return Ok(Some(unit));
            }
            if state.running == 0 {
                return Ok(None);
            }
            state = self.wake.wait(state).map_err(|_| ScheduleError::Panicked)?;
        }
    }

    /// Records a file's final result.
    fn finish(&self, state: &mut State<F>, file: usize, result: FileResult, found: F) {
        if let Some(slot) = state.done.get_mut(file) {
            *slot = Some((result, found));
        }
        (self.progress)(self.files.get(file).map_or("", String::as_str));
    }

    /// Records a file whose statements ran: done if it has no query to run, else its query
    /// units go ahead of every other unit, in log order.
    fn statements_done(
        &self,
        file: usize,
        pass: FilePass,
        per_unit: usize,
    ) -> Result<(), ScheduleError> {
        let FilePass { result, log, jobs } = pass;
        let mut state = self.lock()?;
        if jobs.is_empty() {
            self.finish(&mut state, file, result, F::default());
            return Ok(());
        }
        let count = jobs.len();
        let work = Arc::new(Work { log, jobs });
        let starts: Vec<usize> = (0..count).step_by(per_unit.max(1)).collect();
        for &start in starts.iter().rev() {
            state.units.push_front(Unit::Queries {
                file,
                work: Arc::clone(&work),
                jobs: start..(start + per_unit.max(1)).min(count),
            });
        }
        if let Some(slot) = state.pending.get_mut(file) {
            *slot = Some(Pending {
                result,
                found: F::default(),
                remaining: count,
            });
        }
        drop(state);
        self.wake.notify_all();
        Ok(())
    }

    /// Records the answers to some query jobs of a file, and the file's result once its last
    /// job is in.
    fn queries_done<M: QueryMode<Found = F>>(
        &self,
        mode: &M,
        file: usize,
        jobs: &[QueryJob],
        answers: Vec<Result<M::Answer, CursorError>>,
    ) -> Result<(), ScheduleError> {
        let mut state = self.lock()?;
        let Some(Some(pending)) = state.pending.get_mut(file) else {
            return Ok(());
        };
        for (job, answer) in jobs.iter().zip(answers) {
            mode.tally(&mut pending.result, &mut pending.found, job, answer);
        }
        pending.remaining = pending.remaining.saturating_sub(jobs.len());
        if pending.remaining == 0
            && let Some(Some(Pending { result, found, .. })) =
                state.pending.get_mut(file).map(Option::take)
        {
            self.finish(&mut state, file, result, found);
        }
        Ok(())
    }
}

/// How to run a set of files.
pub struct Options<'a> {
    /// Worker threads, one engine each.
    pub jobs: usize,
    /// Query jobs per unit of work.
    pub queries_per_unit: usize,
    /// Called with a file's name when its result is complete.
    pub progress: &'a (dyn Fn(&str) + Sync),
}

/// Runs `files`, read by `read`, each worker on an engine from `engine`, doing what `mode` says
/// with each query job. The results come back in the order of `files`.
pub fn run_files<E, R, G, M>(
    files: &[String],
    exclusions: &Exclusions,
    read: R,
    engine: G,
    mode: &M,
    options: &Options<'_>,
) -> Result<Vec<FileRun<M::Found>>, ScheduleError>
where
    E: Engine,
    R: Fn(&str) -> Result<Vec<Record>, SuiteError> + Sync,
    G: Fn() -> E + Sync,
    M: QueryMode,
{
    let shared = Shared {
        state: Mutex::new(State {
            units: (0..files.len()).map(Unit::Read).collect(),
            running: 0,
            pending: files.iter().map(|_| None).collect(),
            done: files.iter().map(|_| None).collect(),
        }),
        wake: Condvar::new(),
        files,
        progress: options.progress,
    };
    let none = BTreeMap::new();
    let worker = || -> Result<(), ScheduleError> {
        let mut cursor = Cursor::new(engine());
        while let Some(unit) = shared.take(cursor.file())? {
            let _running = Running(&shared);
            match unit {
                Unit::Read(file) => {
                    let name = files.get(file).map_or("", String::as_str);
                    match read(name) {
                        Ok(records) => {
                            let excluded = exclusions.get(name).unwrap_or(&none);
                            let pass = run_statements(records, &mut cursor, file, excluded);
                            shared.statements_done(file, pass, options.queries_per_unit)?;
                        }
                        Err(e) => {
                            let mut state = shared.lock()?;
                            let result = FileResult::failed(e.to_string());
                            shared.finish(&mut state, file, result, M::Found::default());
                        }
                    }
                }
                Unit::Queries { file, work, jobs } => {
                    let jobs = work.jobs.get(jobs).unwrap_or_default();
                    let answers = jobs
                        .iter()
                        .map(|job| run_job(mode, &mut cursor, file, &work.log, job))
                        .collect();
                    shared.queries_done(mode, file, jobs, answers)?;
                }
            }
        }
        Ok(())
    };
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..options.jobs.max(1) {
            let handle = thread::Builder::new()
                .stack_size(PARSER_STACK)
                .spawn_scoped(scope, worker)
                .map_err(ScheduleError::Spawn)?;
            handles.push(handle);
        }
        // Joining every handle here keeps a panic from propagating out of the scope; it is
        // reported as an error once all workers have stopped.
        let mut outcome = Ok(());
        for handle in handles {
            let joined = handle.join().unwrap_or(Err(ScheduleError::Panicked));
            if outcome.is_ok() {
                outcome = joined;
            }
        }
        outcome
    })?;
    let state = shared
        .state
        .into_inner()
        .map_err(|_| ScheduleError::Panicked)?;
    let missing = state.done.iter().filter(|r| r.is_none()).count();
    if missing > 0 {
        return Err(ScheduleError::Missing {
            missing,
            total: files.len(),
        });
    }
    Ok(files
        .iter()
        .zip(state.done.into_iter().flatten())
        .map(|(file, (result, found))| FileRun {
            file: file.clone(),
            result,
            found,
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::Check;
    use crate::protocol::{FalsifyReport, ResultSet};
    use crate::raw::RawQuery;
    use crate::runner::EngineError;
    use crate::suite::parse;
    use crate::testing::{Fake, check_file};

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
        let names: Vec<String> = corpus.iter().map(|(n, _)| n.clone()).collect();
        let read = |name: &str| {
            let text = corpus
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.as_str());
            parse(text.unwrap_or_default())
        };
        let options = Options {
            jobs,
            queries_per_unit: 2,
            progress: &|_| {},
        };
        let runs = run_files(
            &names,
            &Exclusions::new(),
            read,
            Fake::default,
            &Check,
            &options,
        )
        .unwrap();
        assert!(runs.iter().map(|r| &r.file).eq(&names), "in file order");
        runs.into_iter().map(|r| r.result).collect()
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
        let options = Options {
            jobs: 2,
            queries_per_unit: 1,
            progress: &|_| {},
        };
        let results = run_files(
            &names,
            &Exclusions::new(),
            read,
            Fake::default,
            &Check,
            &options,
        )
        .unwrap();
        assert_eq!(
            results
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
        fn falsify(&mut self, _: &RawQuery, _: u64) -> Result<FalsifyReport, EngineError> {
            panic!("a bug in an engine")
        }
    }

    #[test]
    fn a_panicking_worker_ends_the_run_with_an_error_instead_of_hanging() {
        let corpus = corpus();
        let names: Vec<String> = corpus.iter().map(|(n, _)| n.clone()).collect();
        let read = |name: &str| {
            let text = corpus
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.as_str());
            parse(text.unwrap_or_default())
        };
        let options = Options {
            jobs: 4,
            queries_per_unit: 2,
            progress: &|_| {},
        };
        let outcome = run_files(
            &names,
            &Exclusions::new(),
            read,
            || Panicking,
            &Check,
            &options,
        );
        assert!(
            matches!(outcome, Err(ScheduleError::Panicked)),
            "{outcome:?}"
        );
    }
}
