//! Orchestration for `conformance check` and `conformance falsify`: file selection, progress
//! watching, checkpointing, report printing, and fuzz-falsification.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use thiserror::Error;

use crate::diff::DiffCase;
use crate::diff::postgres;
use crate::frontend::{Action, Catalog, Reject, parse_statement, plan_statement, query_of};
use crate::protocol::PROTOCOL_VERSION;
use crate::runner::{EngineError, Runner, start_runner};
use crate::slt::check::{self, Check};
use crate::slt::checkpoint::{
    CheckpointError, FORMAT, Fingerprint, Results, md5_hex, md5_of_names,
};
use crate::slt::config::{
    Baseline, BaselineError, Exclusions, ExclusionsError, SelectionError, corpus_files, list_file,
    load_exclusions, normalize,
};
pub use crate::slt::falsify::DEFAULT_FALSIFY_ROWS;
use crate::slt::falsify::{self, Falsified, Falsify, ProbeFilterError, select_probes};
use crate::slt::progress::{Earlier, Estimator, Planned, show_duration};
use crate::slt::schedule::{
    FileState, Observer, Options, Partial, Progress, ScheduleError, run_files,
};
use crate::slt::{FileRun, Work, read_file};

/// The crate's directory, where the baseline, exclusions and smoke list live.
const CRATE_DIR: &str = env!("CARGO_MANIFEST_DIR");

/// The suite root: test file paths are relative to it.
const SUITE_ROOT: &str = "../testdata/sqllogictest";

/// Query records per unit of work under `check`. A unit costs at most one replay of its file's
/// statements, which for the corpus's largest files is about a thousand inserts, so units are
/// kept large enough for that to be small beside the queries.
const QUERIES_PER_UNIT: usize = 64;

/// Query records per unit of work under `falsify`, where a query costs far more than under
/// `check`, so that the last units of a file spread over the workers.
const FALSIFY_QUERIES_PER_UNIT: usize = 8;

/// How often a run prints its progress (and records its unfinished files).
const PROGRESS_EVERY: Duration = Duration::from_secs(60);

/// Errors returned by the `check` / `falsify` drivers.
#[derive(Debug, Error)]
pub enum DriverError {
    #[error(transparent)]
    Engine(#[from] EngineError),
    #[error(transparent)]
    Selection(#[from] SelectionError),
    #[error(transparent)]
    Exclusions(#[from] ExclusionsError),
    #[error(transparent)]
    Baseline(#[from] BaselineError),
    #[error(transparent)]
    Checkpoint(#[from] CheckpointError),
    #[error(transparent)]
    ProbeFilter(#[from] ProbeFilterError),
    #[error(transparent)]
    Schedule(#[from] ScheduleError),
    #[error("{0}")]
    Invalid(String),
    #[error("cannot read {path}: {source}")]
    ReadFile {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("cannot find the harness binary: {0}")]
    CurrentExe(#[source] std::io::Error),
}

/// Shared runner and file-selection parameters for `check` and `falsify`.
pub struct RunConfig<'a> {
    pub full: bool,
    pub runner: &'a Path,
    pub jobs: usize,
    pub timeout: u64,
    pub max_rows: Option<u64>,
    pub files: &'a [String],
}

impl RunConfig<'_> {
    fn engine(&self) -> Runner {
        Runner::new(
            self.runner.to_owned(),
            Duration::from_secs(self.timeout),
            self.max_rows,
        )
    }
}

/// Outcome of a `falsify` run, mapped to exit codes by the CLI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FalsifyOutcome {
    Passed,
    Failed,
    Unfinished,
}

/// Whether `conformance check` only verifies `baseline.toml` or also ratchets it upward.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaselineMode {
    CheckOnly,
    Update { allow_reason_shift: bool },
}

/// Run `conformance check` and return whether all checks and baseline ratchets passed.
pub fn run_check(run: &RunConfig<'_>, baseline_mode: BaselineMode) -> Result<bool, DriverError> {
    let started = Instant::now();
    start_runner(run.runner, run.timeout, run.max_rows)?;
    let selection = Selection::of(run, false)?;
    let exclusions = selection.exclusions()?;
    let suite = suite_root();
    // Larger files first, so the run does not end waiting for one.
    let mut order = selection.files.clone();
    order.sort_by_cached_key(|f| {
        std::cmp::Reverse(std::fs::metadata(suite.join(f)).map_or(0, |m| m.len()))
    });
    let planned = plan(&order);
    let watch = Watch::<()> {
        started,
        deadline: None,
        results: None,
        recorded: Mutex::new(BTreeMap::new()),
        estimator: Estimator {
            run: planned.iter().map(|(p, _)| p.clone()).collect(),
            earlier: Vec::new(),
            jobs: run.jobs.max(1),
        },
    };
    let ran = run_files(
        &order,
        Vec::new(),
        &exclusions,
        |file: &str| read_file(&suite.join(file)),
        || run.engine(),
        &Check,
        &Options {
            jobs: run.jobs.max(1),
            queries_per_unit: QUERIES_PER_UNIT,
            every: Some(PROGRESS_EVERY),
        },
        &watch,
    )?;
    let mut runs = ran.runs;
    runs.sort_by(|a, b| a.file.cmp(&b.file));
    let baseline_path = Path::new(CRATE_DIR).join("baseline.toml");
    let baseline = Baseline::load(&baseline_path)?;
    let allow_reason_shift = match baseline_mode {
        BaselineMode::CheckOnly => false,
        BaselineMode::Update { allow_reason_shift } => allow_reason_shift,
    };
    let is_full = selection.is_full();
    let regressions = baseline.regressions_with(&runs, is_full, allow_reason_shift);
    print!("{}", check::render(&runs, &regressions));
    print_wall_time(started);
    // A fail does not stop the update: the baseline is a ratchet whatever else fails, and the run
    // still exits nonzero below.
    if matches!(baseline_mode, BaselineMode::Update { .. }) {
        baseline
            .raised(&runs, is_full, allow_reason_shift)?
            .save(&baseline_path)?;
        println!("baseline updated");
    }
    Ok(check::passed(&runs, &regressions))
}

/// Whether a hand-written `boundary_cases()` entry is a valid query for `falsify --fuzz`
/// (excluding negative front-end tests like ambiguous `ORDER BY` that intentionally return
/// `Reject::Fail` in `diff-pg`).
fn is_falsifiable_boundary_case(case: &DiffCase) -> bool {
    if !case.params.is_empty() {
        return false;
    }
    let mut cat = Catalog::default();
    for stmt_sql in &case.setup {
        let Ok(stmt) = parse_statement(stmt_sql) else {
            return false;
        };
        if let Action::Apply { edit, .. } = plan_statement(&cat, &stmt).action {
            cat.apply(edit);
        }
    }
    !matches!(
        parse_statement(&case.query).and_then(|s| query_of(&cat, &s)),
        Err(Reject::Fail(_))
    )
}

/// Run `conformance falsify --fuzz` and return whether zero violations/failures occurred.
pub fn run_falsify_fuzz(
    run: &RunConfig<'_>,
    seed: u64,
    count: usize,
    falsify_rows: u64,
    probes: Option<&str>,
) -> Result<bool, DriverError> {
    let started = Instant::now();
    let registry = start_runner(run.runner, run.timeout, run.max_rows)?.probe_names()?;
    let filter = probes.map(|p| select_probes(p, &registry)).transpose()?;
    let scope = filter
        .as_ref()
        .map(|selected| falsify::scope_line(selected, registry.len()));
    let mut cases: Vec<DiffCase> = postgres::boundary_cases()
        .into_iter()
        .filter(is_falsifiable_boundary_case)
        .collect();
    cases.extend(
        postgres::error_free_cases()
            .into_iter()
            .filter(is_falsifiable_boundary_case),
    );
    cases.extend(postgres::falsify_chaos_cases(seed, count));
    eprint!("{}", scope.as_deref().unwrap_or_default());
    let report = falsify::run_fuzz_cases(
        &cases,
        run.jobs.max(1),
        falsify_rows,
        filter.as_deref(),
        || run.engine(),
    );
    if let Some(scope) = scope.as_deref() {
        print!("{scope}");
    }
    print!("{}", falsify::render_fuzz(&report));
    println!("seed                 {seed}");
    println!("chaos count          {count}");
    println!("row limit            {falsify_rows}");
    if let Some(scope) = scope.as_deref() {
        print!("{scope}");
    }
    print_wall_time(started);
    Ok(falsify::fuzz_passed(&report))
}

/// Run `conformance falsify` over corpus files, with optional checkpointing and time budget.
pub fn run_falsify(
    run: &RunConfig<'_>,
    stratified: bool,
    falsify_rows: u64,
    results: Option<PathBuf>,
    time_budget: Option<Duration>,
    probes: Option<&str>,
) -> Result<FalsifyOutcome, DriverError> {
    let started = Instant::now();
    let deadline = time_budget.map(|b| started + b);
    let registry = start_runner(run.runner, run.timeout, run.max_rows)?.probe_names()?;
    let filter = probes.map(|p| select_probes(p, &registry)).transpose()?;
    let selection = Selection::of(run, stratified)?;
    let exclusions = selection.exclusions()?;
    let suite = suite_root();
    let path = results
        .or_else(|| time_budget.map(|_| default_results_path(&selection, filter.as_deref())));
    let opened = match &path {
        Some(path) => {
            let fingerprint =
                fingerprint(run, falsify_rows, &registry, filter.as_ref(), &selection)?;
            Some(open_results(path, &fingerprint)?)
        }
        None => None,
    };
    let recorded = selected_records(opened.as_ref(), &selection.files);
    // A file recorded complete is not run again.
    let to_run: Vec<String> = selection
        .files
        .iter()
        .filter(|f| !recorded.get(*f).is_some_and(|p| p.progress.complete()))
        .cloned()
        .collect();
    let planned = cheap_first(&to_run);
    let order: Vec<String> = planned.iter().map(|p| p.name.clone()).collect();
    let earlier = earlier_files(&recorded);
    let jobs = run.jobs.max(1);
    let scope = filter
        .as_ref()
        .map(|selected| falsify::scope_line(selected, registry.len()));
    if let Some(path) = &path {
        let done = earlier.len();
        let (selected, part) = (selection.files.len(), recorded.len() - done);
        let path = path.display();
        eprintln!(
            "results file {path}: {done} of {selected} files recorded complete, {part} in part"
        );
    }
    eprint!("{}", scope.as_deref().unwrap_or_default());
    let watch = Watch {
        started,
        deadline,
        results: opened.as_ref(),
        recorded: Mutex::new(recorded.clone()),
        estimator: Estimator {
            run: planned,
            earlier,
            jobs,
        },
    };
    let mode = Falsify {
        max_rows: falsify_rows,
        probes: filter.clone(),
    };
    let resume = order.iter().map(|f| recorded.get(f).cloned()).collect();
    let ran = run_files(
        &order,
        resume,
        &exclusions,
        |file: &str| read_file(&suite.join(file)),
        || run.engine(),
        &mode,
        &Options {
            jobs,
            queries_per_unit: FALSIFY_QUERIES_PER_UNIT,
            every: Some(PROGRESS_EVERY),
        },
        &watch,
    )?;
    let (complete_runs, partial_runs) = if opened.is_some() {
        let now = watch.recorded.into_inner();
        split_recorded(
            &selection.files,
            &now.unwrap_or_else(PoisonError::into_inner),
        )
    } else {
        let mut runs = ran.runs;
        runs.sort_by(|a, b| a.file.cmp(&b.file));
        (runs, Vec::new())
    };
    let report = Report {
        started,
        falsify_rows,
        scope: scope.as_deref(),
    };
    Ok(report.finish(
        &complete_runs,
        &partial_runs,
        ran.unfinished.is_empty(),
        selection.files.len(),
        time_budget,
        path.as_deref(),
    ))
}

/// The files ordered cheap first, so that a run stopped early has covered most of the corpus,
/// and its progress shows the cost of every directory soon: by `Work::cost`, then by name, so
/// the order is deterministic. The order changes no result.
fn cheap_first(files: &[String]) -> Vec<Planned> {
    let counting = Instant::now();
    let mut planned = plan(files);
    planned.sort_by(|(a, wa), (b, wb)| wa.cost().cmp(&wb.cost()).then(a.name.cmp(&b.name)));
    eprintln!(
        "{} files to run, {} query records, counted in {:.1} s",
        planned.len(),
        planned.iter().map(|(p, _)| p.weight).sum::<u64>(),
        counting.elapsed().as_secs_f64()
    );
    planned.into_iter().map(|(p, _)| p).collect()
}

/// The files recorded complete before this run, for the estimate.
fn earlier_files(recorded: &BTreeMap<String, Partial<Falsified>>) -> Vec<Earlier> {
    recorded
        .iter()
        .filter(|(_, p)| p.progress.complete())
        .map(|(f, p)| Earlier {
            name: f.clone(),
            weight: read_work(f).queries,
            seconds: p.progress.seconds,
        })
        .collect()
}

/// Opens a results file, printing what opening it found worth saying.
fn open_results(
    path: &Path,
    fingerprint: &Fingerprint,
) -> Result<Results<Falsified>, CheckpointError> {
    let opened = Results::<Falsified>::open(path, fingerprint)?;
    for note in &opened.notes {
        eprintln!("note: {note}");
    }
    Ok(opened)
}

/// The records of the selected files in a results file, if any.
fn selected_records(
    opened: Option<&Results<Falsified>>,
    files: &[String],
) -> BTreeMap<String, Partial<Falsified>> {
    opened.map_or_else(BTreeMap::new, |r| {
        r.recorded
            .iter()
            .filter(|(f, _)| files.contains(f))
            .map(|(f, p)| (f.clone(), p.clone()))
            .collect()
    })
}

/// A file recorded part of: its result so far, the jobs counted, and its jobs.
type PartRun = (FileRun<Falsified>, usize, usize);

/// The selected files' recorded results, complete and partial, in file order.
fn split_recorded(
    files: &[String],
    recorded: &BTreeMap<String, Partial<Falsified>>,
) -> (Vec<FileRun<Falsified>>, Vec<PartRun>) {
    let mut complete = Vec::new();
    let mut partial = Vec::new();
    for file in files {
        if let Some(p) = recorded.get(file) {
            let run = FileRun {
                file: file.clone(),
                result: p.result.clone(),
                found: p.found.clone(),
            };
            if p.progress.complete() {
                complete.push(run);
            } else {
                partial.push((run, p.progress.counted(), p.progress.jobs));
            }
        }
    }
    (complete, partial)
}

/// How a falsification run's report is printed.
struct Report<'a> {
    started: Instant,
    falsify_rows: u64,
    /// What a filtered run covers (`falsify::scope_line`), printed first and last.
    scope: Option<&'a str>,
}

impl Report<'_> {
    /// Print either the finished or unfinished report and return the corresponding outcome.
    fn finish(
        &self,
        complete_runs: &[FileRun<Falsified>],
        partial_runs: &[PartRun],
        no_unfinished: bool,
        selected: usize,
        time_budget: Option<Duration>,
        path: Option<&Path>,
    ) -> FalsifyOutcome {
        if no_unfinished && partial_runs.is_empty() && complete_runs.len() == selected {
            self.finished(complete_runs);
            if falsify::passed(complete_runs) {
                FalsifyOutcome::Passed
            } else {
                FalsifyOutcome::Failed
            }
        } else {
            self.unfinished(complete_runs, partial_runs, selected, time_budget, path)
        }
    }

    /// The report of a run where every selected file is done.
    fn finished(&self, runs: &[FileRun<Falsified>]) {
        if let Some(scope) = self.scope {
            print!("{scope}");
        }
        print!("{}", falsify::render(runs));
        println!("row limit            {}", self.falsify_rows);
        if let Some(scope) = self.scope {
            print!("{scope}");
        }
        print_wall_time(self.started);
    }

    /// The report of a run whose time budget ran out: what is known so far, never as a pass,
    /// and how to continue. Returns `Failed` if something was found, else `Unfinished`.
    fn unfinished(
        &self,
        complete_runs: &[FileRun<Falsified>],
        partial_runs: &[PartRun],
        selected: usize,
        time_budget: Option<Duration>,
        path: Option<&Path>,
    ) -> FalsifyOutcome {
        let falsify_rows = self.falsify_rows;
        let scope = self.scope;
        let started = self.started;
        let mut so_far = complete_runs.to_vec();
        so_far.extend(partial_runs.iter().map(|(r, _, _)| r.clone()));
        so_far.sort_by(|a, b| a.file.cmp(&b.file));
        println!(
            "falsify NOT FINISHED: the time budget ({}) ran out with {} of {} selected files done; \
         this is not a verdict",
            time_budget.map_or_else(|| "none".to_owned(), show_duration),
            complete_runs.len(),
            selected
        );
        if let Some(scope) = scope {
            print!("{scope}");
        }
        println!("\nwhat the done and partly done files found so far:");
        print!("{}", falsify::render(&so_far));
        println!("row limit            {falsify_rows}");
        if !partial_runs.is_empty() {
            let shown: Vec<String> = partial_runs
                .iter()
                .map(|(r, counted, jobs)| format!("{} ({counted}/{jobs} queries)", r.file))
                .collect();
            println!("partly done (kept, resumed next run): {}", shown.join(", "));
        }
        let not_started = selected - complete_runs.len() - partial_runs.len();
        println!("not started: {not_started} files");
        if let Some(path) = path {
            println!("results kept in {}", path.display());
        }
        let args: Vec<String> = std::env::args().skip(1).collect();
        println!(
            "to continue, run the same command again: cargo run --release -- {}",
            args.join(" ")
        );
        print_wall_time(started);
        if falsify::passed(&so_far) {
            FalsifyOutcome::Unfinished
        } else {
            FalsifyOutcome::Failed
        }
    }
}

/// What a run tells its caller: it stops at the deadline, keeps every file's state in the
/// results file (and in memory), prints a line per finished file and the progress report.
struct Watch<'a, F> {
    started: Instant,
    deadline: Option<Instant>,
    results: Option<&'a Results<F>>,
    /// The last state of every file, recorded before this run or by it.
    recorded: Mutex<BTreeMap<String, Partial<F>>>,
    estimator: Estimator,
}

impl<F> Observer<F> for Watch<'_, F>
where
    F: serde::Serialize + serde::de::DeserializeOwned + Clone + PartialEq + Send + Sync,
{
    fn stop(&self) -> bool {
        self.deadline.is_some_and(|d| Instant::now() >= d)
    }

    fn record(&self, state: &FileState<'_, F>) -> Result<(), String> {
        if let Some(results) = self.results {
            results.append(state).map_err(|e| e.to_string())?;
            self.recorded
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(
                    state.file.to_owned(),
                    Partial {
                        result: state.result.clone(),
                        found: state.found.clone(),
                        progress: state.progress.clone(),
                    },
                );
        }
        if state.progress.complete() {
            eprintln!(
                "[{:>6.1} s] {}",
                self.started.elapsed().as_secs_f64(),
                state.file
            );
        }
        Ok(())
    }

    fn note(&self, message: &str) {
        eprintln!("note: {message}");
    }

    fn tick(&self, progress: &Progress) {
        eprint!(
            "{}",
            self.estimator.render(progress.elapsed, &progress.files)
        );
    }
}

/// The files a run selected: named on the command line, the smoke set, the stratified
/// falsification corpus, or the whole corpus.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SelectionKind {
    Smoke,
    Full,
    Stratified,
    Explicit,
}

impl SelectionKind {
    const fn label(self) -> &'static str {
        match self {
            Self::Smoke => "smoke",
            Self::Full => "full",
            Self::Stratified => "stratified",
            Self::Explicit => "files",
        }
    }
}

struct Selection {
    files: Vec<String>,
    kind: SelectionKind,
}

impl Selection {
    fn is_full(&self) -> bool {
        self.kind == SelectionKind::Full
    }

    fn of(run: &RunConfig<'_>, stratified: bool) -> Result<Selection, DriverError> {
        let crate_dir = Path::new(CRATE_DIR);
        let (files, kind) = if !run.files.is_empty() {
            let files = run
                .files
                .iter()
                .map(|f| normalize(f))
                .collect::<Result<Vec<_>, _>>()?;
            (files, SelectionKind::Explicit)
        } else if run.full {
            (corpus_files(&suite_root())?, SelectionKind::Full)
        } else if stratified {
            (
                list_file(&crate_dir.join("falsify.txt"))?,
                SelectionKind::Stratified,
            )
        } else {
            (
                list_file(&crate_dir.join("smoke.txt"))?,
                SelectionKind::Smoke,
            )
        };
        if files.is_empty() {
            return Err(DriverError::Invalid("no test files to run".to_owned()));
        }
        Ok(Selection { files, kind })
    }

    /// `exclusions.toml`, checked against the corpus on a full run.
    fn exclusions(&self) -> Result<Exclusions, DriverError> {
        let exclusions = load_exclusions(&exclusions_path())?;
        if self.is_full()
            && let Some(file) = exclusions.keys().find(|f| !self.files.contains(f))
        {
            return Err(DriverError::Invalid(format!(
                "exclusions.toml names {file}, which is not in the corpus"
            )));
        }
        Ok(exclusions)
    }
}

fn suite_root() -> PathBuf {
    Path::new(CRATE_DIR).join(SUITE_ROOT)
}

fn exclusions_path() -> PathBuf {
    Path::new(CRATE_DIR).join("exclusions.toml")
}

/// The work of a file, counted before the run (`Work::of`); none if it cannot be read, which
/// the run itself then reports.
fn read_work(file: &str) -> Work {
    read_file(&suite_root().join(file)).map_or_else(|_| Work::default(), |r| Work::of(&r))
}

/// The files, each with its weight for the progress estimate and its work.
fn plan(files: &[String]) -> Vec<(Planned, Work)> {
    files
        .iter()
        .map(|f| {
            let work = read_work(f);
            let planned = Planned {
                name: f.clone(),
                weight: work.queries,
            };
            (planned, work)
        })
        .collect()
}

/// Where `--time-budget` keeps results when `--results` names no file: one file per selection
/// and probe filter, under the workspace's `target/`.
fn default_results_path(selection: &Selection, filter: Option<&[String]>) -> PathBuf {
    let short = |hash: String| hash.chars().take(8).collect::<String>();
    let mut name = selection.kind.label().to_owned();
    if selection.kind == SelectionKind::Explicit {
        name.push('-');
        name.push_str(&short(md5_of_names(&selection.files)));
    }
    if let Some(filter) = filter {
        name.push_str("-probes-");
        name.push_str(&short(md5_of_names(filter)));
    }
    Path::new(CRATE_DIR)
        .join("../target/falsify")
        .join(format!("{name}.jsonl"))
}

/// The fingerprint of a falsification run (`conformance::slt::checkpoint`).
fn fingerprint(
    run: &RunConfig<'_>,
    falsify_rows: u64,
    registry: &[String],
    filter: Option<&Vec<String>>,
    selection: &Selection,
) -> Result<Fingerprint, DriverError> {
    let hash_file = |path: &Path| -> Result<String, DriverError> {
        let bytes = std::fs::read(path).map_err(|source| DriverError::ReadFile {
            path: path.display().to_string(),
            source,
        })?;
        Ok(md5_hex(&bytes))
    };
    let harness = std::env::current_exe().map_err(DriverError::CurrentExe)?;
    Ok(Fingerprint {
        format: FORMAT,
        protocol: PROTOCOL_VERSION,
        runner: hash_file(run.runner)?,
        harness: hash_file(&harness)?,
        registry: md5_of_names(registry),
        registry_size: registry.len(),
        probes: filter.cloned(),
        falsify_rows,
        max_rows: run.max_rows,
        timeout: run.timeout,
        exclusions: hash_file(&exclusions_path())?,
        selection: md5_of_names(&selection.files),
        files: selection.files.len(),
    })
}

fn print_wall_time(started: Instant) {
    println!(
        "wall time            {:.1} s",
        started.elapsed().as_secs_f64()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stratified_falsify_list_is_valid_unique_and_covers_smoke() {
        let crate_dir = Path::new(CRATE_DIR);
        let smoke = list_file(&crate_dir.join("smoke.txt")).unwrap();
        let stratified = list_file(&crate_dir.join("falsify.txt")).unwrap();
        let unique: std::collections::BTreeSet<&str> =
            stratified.iter().map(String::as_str).collect();
        assert_eq!(
            unique.len(),
            stratified.len(),
            "falsify.txt has duplicate entries"
        );
        for file in &smoke {
            assert!(
                unique.contains(file.as_str()),
                "falsify.txt is missing smoke file {file}"
            );
        }
        let suite = suite_root();
        for file in &stratified {
            assert!(
                suite.join(file).is_file(),
                "falsify.txt names missing file {file}"
            );
        }
    }
}
