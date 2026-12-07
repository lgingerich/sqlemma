//! `conformance check`: runs test files of the corpus through `sqlemma-run` and holds the
//! results against `baseline.toml`. `conformance falsify`: runs the same files and sends every
//! query `check` would evaluate as a `falsify` request instead (`SPEC.md` §9.4).
//! `conformance sqltest`: runs the pinned SQL:2016 `sqltest` suite and prints a per-feature
//! front-end coverage report (`SPEC.md` §9.1). `conformance tpc`: runs the pinned TPC-H and
//! TPC-DS queries over their empty tables and prints how many each front end represents (§9.1).

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Result, bail};
use clap::{Args, Parser, Subcommand};
use conformance::baseline::Baseline;
use conformance::check::{self, Check};
use conformance::exclusions;
use conformance::falsify::{self, DEFAULT_FALSIFY_ROWS, Falsify};
use conformance::mode::QueryMode;
use conformance::result::FileRun;
use conformance::runner::{Runner, default_program};
use conformance::schedule::{Options, run_files};
use conformance::selection::{corpus_files, normalize, smoke_files};
use conformance::sqltest;
use conformance::suite::read_file;
use conformance::tpc;

/// The crate's directory, where the baseline, exclusions and smoke list live.
const CRATE_DIR: &str = env!("CARGO_MANIFEST_DIR");

/// The suite root: test file paths are relative to it.
const SUITE_ROOT: &str = "../testdata/sqllogictest";

/// The SQL:2016 `sqltest` suite root, relative to `CRATE_DIR`.
const SQLTEST_ROOT: &str = "../testdata/sqltest";

/// The TPC-H and TPC-DS source root (`lingo-db`), relative to `CRATE_DIR`.
const TPC_ROOT: &str = "../testdata/lingo-db";

/// Query records per unit of work. A unit costs at most one replay of its file's statements,
/// which for the corpus's largest files is about a thousand inserts, so units are kept large
/// enough for that to be small beside the queries.
const QUERIES_PER_UNIT: usize = 64;

#[derive(Parser)]
#[command(about = "Conformance harness of sqlemma (SPEC.md §9)")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

/// What files to run and how: shared by `check` and `falsify`.
#[derive(Args)]
struct RunArgs {
    /// Run the whole corpus instead of the smoke set.
    #[arg(long, conflicts_with = "files")]
    full: bool,
    /// The runner executable.
    #[arg(long, default_value_os_t = default_program())]
    runner: PathBuf,
    /// Worker threads, one runner process each; also the most queries evaluated at once.
    /// The default is half the available parallelism: a runner evaluating one of the
    /// corpus's large joins holds several GB, and with one per core the machine the
    /// harness was measured on (14 cores, 36 GB) spent most of its time paging.
    #[arg(long, default_value_t = default_jobs())]
    jobs: usize,
    /// Seconds a request may take before the runner is restarted.
    #[arg(long, default_value_t = 20)]
    timeout: u64,
    /// The runner's bound on intermediate row counts (`sqlemma-run --max-rows`); the
    /// runner's default if not given.
    #[arg(long)]
    max_rows: Option<u64>,
    /// Test files to run, relative to the suite root (testdata/sqllogictest).
    files: Vec<String>,
}

#[derive(Subcommand)]
enum Command {
    /// Run test files and compare with the baseline: the smoke set by default.
    Check {
        #[command(flatten)]
        run: RunArgs,
        /// Update `baseline.toml` to this run's counts; refuses any regression.
        #[arg(long)]
        update_baseline: bool,
        /// Allow `unsupported` counts to shift between reasons within a file without growing the
        /// file's total `unsupported` count (for intentional reclassifications).
        #[arg(long, requires = "update_baseline")]
        allow_reason_shift: bool,
    },
    /// Falsify every registered rule and law probe over the queries of test files: the smoke
    /// set by default. Never reads or writes `baseline.toml`.
    Falsify {
        #[command(flatten)]
        run: RunArgs,
        /// The bound on the intermediate row count of either side of a comparison; a
        /// comparison over it is skipped and counted as skipped.
        #[arg(long, default_value_t = DEFAULT_FALSIFY_ROWS)]
        falsify_rows: u64,
    },
    /// Run the pinned SQL:2016 `sqltest` suite and print a per-feature coverage report.
    /// Never reads or writes `baseline.toml`.
    Sqltest {
        #[command(flatten)]
        engine: EngineArgs,
    },
    /// Run the pinned TPC-H and TPC-DS queries over their empty tables and print how many are
    /// representable, with the `unsupported` reasons of the rest. Loads no data, compares no
    /// answers, never reads or writes `baseline.toml`; exits nonzero on a fail.
    Tpc {
        #[command(flatten)]
        engine: EngineArgs,
    },
}

/// The runner of a coverage report (`sqltest`, `tpc`).
#[derive(Args)]
struct EngineArgs {
    /// The runner executable.
    #[arg(long, default_value_os_t = default_program())]
    runner: PathBuf,
    /// Seconds a request may take before the runner is restarted.
    #[arg(long, default_value_t = 20)]
    timeout: u64,
    /// The runner's bound on intermediate row counts (`sqlemma-run --max-rows`).
    #[arg(long)]
    max_rows: Option<u64>,
}

impl EngineArgs {
    /// The runner, started, so that a missing or stale runner is one error before the report.
    fn start(&self) -> Result<Runner> {
        if !self.runner.is_file() {
            bail!(
                "no runner at {}: build it with `lake build sqlemma-run`",
                self.runner.display()
            );
        }
        let mut engine = Runner::new(
            self.runner.clone(),
            Duration::from_secs(self.timeout),
            self.max_rows,
        );
        engine.start()?;
        Ok(engine)
    }
}

fn main() -> Result<ExitCode> {
    match Cli::parse().command {
        Command::Check {
            run,
            update_baseline,
            allow_reason_shift,
        } => run_check(&run, update_baseline, allow_reason_shift),
        Command::Falsify { run, falsify_rows } => {
            let started = Instant::now();
            let runs = run_mode(
                &run,
                &Falsify {
                    max_rows: falsify_rows,
                },
                started,
            )?;
            print!("{}", falsify::render(&runs));
            println!("row limit            {falsify_rows}");
            print_wall_time(started);
            Ok(exit_code(falsify::passed(&runs)))
        }
        Command::Sqltest { engine } => run_sqltest(&engine),
        Command::Tpc { engine } => run_tpc(&engine),
    }
}

/// `sqltest`: loads the pinned SQL:2016 standard suite and prints a per-feature coverage report.
fn run_sqltest(args: &EngineArgs) -> Result<ExitCode> {
    let started = Instant::now();
    let suite_root = Path::new(CRATE_DIR).join(SQLTEST_ROOT);
    let (descriptions, cases) = sqltest::load_suite(&suite_root)?;
    let mut engine = args.start()?;
    let report = sqltest::run_suite(descriptions, &cases, &mut engine);
    print!("{}", sqltest::render(&report));
    print_wall_time(started);
    Ok(ExitCode::SUCCESS)
}

/// `tpc`: loads each pinned TPC benchmark and prints its front-end coverage report.
fn run_tpc(args: &EngineArgs) -> Result<ExitCode> {
    let started = Instant::now();
    let root = Path::new(CRATE_DIR).join(TPC_ROOT);
    let workloads = tpc::BENCHMARKS
        .iter()
        .map(|(name, dir)| tpc::load(name, &root.join(dir)))
        .collect::<Result<Vec<_>, _>>()?;
    let mut engine = args.start()?;
    let reports: Vec<_> = workloads
        .iter()
        .map(|w| tpc::run_benchmark(w, &mut engine))
        .collect();
    print!("{}", tpc::render(&reports, "testdata/lingo-db"));
    print_wall_time(started);
    Ok(exit_code(reports.iter().all(|r| r.fails() == 0)))
}

/// `check`: the run, its report, and the baseline ratchet.
fn run_check(run: &RunArgs, update_baseline: bool, allow_reason_shift: bool) -> Result<ExitCode> {
    let started = Instant::now();
    let runs = run_mode(run, &Check, started)?;
    let baseline_path = Path::new(CRATE_DIR).join("baseline.toml");
    let baseline = Baseline::load(&baseline_path)?;
    let regressions = baseline.regressions_with(&runs, run.full, allow_reason_shift);
    print!("{}", check::render(&runs, &regressions));
    print_wall_time(started);
    // A fail does not stop the update: the baseline is a ratchet whatever else fails, and the run
    // still exits nonzero below.
    if update_baseline {
        baseline
            .raised(&runs, run.full, allow_reason_shift)?
            .save(&baseline_path)?;
        println!("baseline updated");
    }
    Ok(exit_code(check::passed(&runs, &regressions)))
}

fn exit_code(passed: bool) -> ExitCode {
    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn print_wall_time(started: Instant) {
    println!(
        "wall time            {:.1} s",
        started.elapsed().as_secs_f64()
    );
}

/// Runs the selected files in `mode`: their results, sorted by file name. The runner is started
/// once first, so that a missing, stale or mismatched runner is one error before the run, not a
/// fail of every record.
fn run_mode<M: QueryMode>(
    run: &RunArgs,
    mode: &M,
    started: Instant,
) -> Result<Vec<FileRun<M::Found>>> {
    let crate_dir = Path::new(CRATE_DIR);
    let suite = crate_dir.join(SUITE_ROOT);
    if !run.runner.is_file() {
        bail!(
            "no runner at {}: build it with `lake build sqlemma-run`",
            run.runner.display()
        );
    }
    let engine = || {
        Runner::new(
            run.runner.clone(),
            Duration::from_secs(run.timeout),
            run.max_rows,
        )
    };
    engine().start()?;
    let files = if !run.files.is_empty() {
        run.files
            .iter()
            .map(|f| normalize(f))
            .collect::<Result<Vec<_>, _>>()?
    } else if run.full {
        corpus_files(&suite)?
    } else {
        smoke_files(&crate_dir.join("smoke.txt"))?
    };
    if files.is_empty() {
        bail!("no test files to run");
    }
    let exclusions = exclusions::load(&crate_dir.join("exclusions.toml"))?;
    if run.full
        && let Some(file) = exclusions.keys().find(|f| !files.contains(f))
    {
        bail!("exclusions.toml names {file}, which is not in the corpus");
    }

    // Larger files first, so the run does not end waiting for one.
    let mut order = files;
    order.sort_by_cached_key(|f| {
        std::cmp::Reverse(std::fs::metadata(suite.join(f)).map_or(0, |m| m.len()))
    });
    let progress = |file: &str| eprintln!("[{:>6.1} s] {file}", started.elapsed().as_secs_f64());
    let options = Options {
        jobs: run.jobs.max(1),
        queries_per_unit: QUERIES_PER_UNIT,
        progress: &progress,
    };
    let read = |file: &str| read_file(&suite.join(file));
    let mut runs = run_files(&order, &exclusions, read, engine, mode, &options)?;
    runs.sort_by(|a, b| a.file.cmp(&b.file));
    Ok(runs)
}

/// Half the available parallelism, at least one.
fn default_jobs() -> usize {
    thread::available_parallelism().map_or(1, |n| (usize::from(n) / 2).max(1))
}
