//! `conformance check`: runs test files of the corpus through `sqlemma-run` and holds the
//! results against `baseline.toml`. `conformance falsify`: runs the same files and sends every
//! query `check` would evaluate as a `falsify` request instead (`SPEC.md` §9.4).

use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use clap::{Args, Parser, Subcommand};
use conformance::baseline::Baseline;
use conformance::exclusions;
use conformance::falsify::{self, DEFAULT_FALSIFY_ROWS, Falsify};
use conformance::file::{Check, FileResult, QueryMode};
use conformance::report::render;
use conformance::runner::Runner;
use conformance::schedule::{Options, run_files};
use conformance::suite::read_file;

/// The crate's directory, where the baseline, exclusions and smoke list live.
const CRATE_DIR: &str = env!("CARGO_MANIFEST_DIR");

/// The suite root: test file paths are relative to it.
const SUITE_ROOT: &str = "../testdata/sqllogictest";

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
    #[arg(long, default_value_os_t = Path::new(CRATE_DIR).join("../.lake/build/bin/sqlemma-run"))]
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
        /// Raise `baseline.toml` to this run's pass counts; refuses to lower any.
        #[arg(long)]
        update_baseline: bool,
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
}

fn main() -> Result<ExitCode> {
    match Cli::parse().command {
        Command::Check {
            run,
            update_baseline,
        } => check(&run, update_baseline),
        Command::Falsify { run, falsify_rows } => {
            let (results, started) = run_mode(
                &run,
                &Falsify {
                    max_rows: falsify_rows,
                },
            )?;
            print!("{}", falsify::render(&results));
            println!("row limit            {falsify_rows}");
            println!(
                "wall time            {:.1} s",
                started.elapsed().as_secs_f64()
            );
            Ok(if falsify::passed(&results) {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            })
        }
    }
}

/// `check`: the run, its report, and the baseline ratchet.
fn check(run: &RunArgs, update_baseline: bool) -> Result<ExitCode> {
    let (results, started) = run_mode(run, &Check)?;
    print!("{}", render(&results));
    println!(
        "wall time            {:.1} s",
        started.elapsed().as_secs_f64()
    );

    let crate_dir = Path::new(CRATE_DIR);
    let baseline_path = crate_dir.join("baseline.toml");
    let baseline = Baseline::load(&baseline_path)?;
    let regressions = baseline.regressions(&results, run.full);
    for regression in &regressions {
        println!("below baseline: {regression}");
    }
    let failed = results
        .iter()
        .any(|(_, r)| !r.fails.is_empty() || r.error.is_some());
    // A fail does not stop the update: pass counts are a floor whatever else fails, and the run
    // still exits nonzero below.
    if update_baseline {
        baseline.raised(&results, run.full)?.save(&baseline_path)?;
        println!("baseline updated");
    }
    Ok(if failed || !regressions.is_empty() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

/// Runs the selected files in `mode`: their results, by file name, and when the run started.
fn run_mode<M: QueryMode>(run: &RunArgs, mode: &M) -> Result<(Vec<(String, FileResult)>, Instant)> {
    let crate_dir = Path::new(CRATE_DIR);
    let suite = crate_dir.join(SUITE_ROOT);
    if !run.runner.is_file() {
        bail!(
            "no runner at {}: build it with `lake build sqlemma-run`",
            run.runner.display()
        );
    }
    let files = if !run.files.is_empty() {
        run.files
            .iter()
            .map(|f| normalize(f))
            .collect::<Result<Vec<_>>>()?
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
    let mut order = files.clone();
    order.sort_by_cached_key(|f| {
        std::cmp::Reverse(std::fs::metadata(suite.join(f)).map_or(0, |m| m.len()))
    });
    let started = Instant::now();
    let progress = |file: &str| eprintln!("[{:>6.1} s] {file}", started.elapsed().as_secs_f64());
    let options = Options {
        jobs: run.jobs.max(1),
        queries_per_unit: QUERIES_PER_UNIT,
        progress: &progress,
    };
    let engine = || {
        Runner::new(
            run.runner.clone(),
            Duration::from_secs(run.timeout),
            run.max_rows,
        )
    };
    let read = |file: &str| read_file(&suite.join(file));
    let results = run_files(&order, &exclusions, read, engine, mode, &options)?;
    let mut results: Vec<(String, _)> = order.into_iter().zip(results).collect();
    results.sort_by(|a, b| a.0.cmp(&b.0));
    Ok((results, started))
}

/// Half the available parallelism, at least one.
fn default_jobs() -> usize {
    thread::available_parallelism().map_or(1, |n| (usize::from(n) / 2).max(1))
}

/// A test file path as the baseline keys it: relative to the suite root, `/`-separated, without
/// `.` components.
fn normalize(file: &str) -> Result<String> {
    let mut parts = Vec::new();
    for component in Path::new(file).components() {
        match component {
            Component::Normal(part) => parts.push(part.to_string_lossy().into_owned()),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                bail!("{file}: test files are named relative to the suite root, without `..`")
            }
        }
    }
    Ok(parts.join("/"))
}

/// The smoke set: one path per line; blank lines and `#` comments are skipped.
fn smoke_files(path: &Path) -> Result<Vec<String>> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(normalize)
        .collect()
}

/// Every `*.test` file under the suite's `test` directory, sorted.
fn corpus_files(suite: &Path) -> Result<Vec<String>> {
    let mut files = Vec::new();
    let mut dirs = vec![suite.join("test")];
    while let Some(dir) = dirs.pop() {
        for entry in
            std::fs::read_dir(&dir).with_context(|| format!("reading {}", dir.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "test") {
                let relative = path.strip_prefix(suite)?;
                files.push(normalize(&relative.to_string_lossy())?);
            }
        }
    }
    files.sort();
    Ok(files)
}
