//! `conformance` CLI entrypoint: parses arguments and dispatches to the `slt`, `coverage`,
//! and `diff` drivers.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::thread;
use std::time::{Duration, Instant};

#[cfg(feature = "datafusion")]
use anyhow::Context as _;
use anyhow::{Result, bail};
use clap::{Args, Parser, Subcommand};
use conformance::coverage::{sqltest, tpc};
#[cfg(feature = "datafusion")]
use conformance::diff::datafusion::DataFusionEngine;
use conformance::diff::pg_regress;
use conformance::diff::postgres::{self, DiffSuite, PsqlOracle};
#[cfg(feature = "datafusion")]
use conformance::diff::runner::{SuiteConfig, SuiteKind, execute_suite};
#[cfg(feature = "datafusion")]
use conformance::runner::default_api_bin;
use conformance::runner::{Runner, default_program, start_runner};
use conformance::slt::driver::{
    DEFAULT_FALSIFY_ROWS, FalsifyOutcome, RunConfig, run_check, run_falsify, run_falsify_fuzz,
};

/// The crate's directory, where the baseline, exclusions and smoke list live.
const CRATE_DIR: &str = env!("CARGO_MANIFEST_DIR");

/// The suite root: test file paths are relative to it.
#[cfg(feature = "datafusion")]
const SUITE_ROOT: &str = "../testdata/sqllogictest";

/// The SQL:2016 `sqltest` suite root, relative to `CRATE_DIR`.
const SQLTEST_ROOT: &str = "../testdata/sqltest";

/// The TPC-H and TPC-DS source root (`lingo-db`), relative to `CRATE_DIR`.
const TPC_ROOT: &str = "../testdata/lingo-db";

/// The exit status of a `falsify` run that stopped before every selected file was done (its
/// time budget was spent) and found nothing wrong so far: neither a pass (0) nor a finding (1).
const EXIT_UNFINISHED: u8 = 3;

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

impl RunArgs {
    fn as_config(&self) -> RunConfig<'_> {
        RunConfig {
            full: self.full,
            runner: &self.runner,
            jobs: self.jobs,
            timeout: self.timeout,
            max_rows: self.max_rows,
            files: &self.files,
        }
    }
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
    /// set by default. Never reads or writes `baseline.toml`. Exits 0 when every selected file
    /// is done and nothing was found, 1 on a violation, a fail other than a timeout or a file
    /// error (also one recorded by an earlier, resumed run, and also when the run is not
    /// finished), and 3 when the time budget ran out before every file was done and nothing
    /// was found so far.
    Falsify {
        #[command(flatten)]
        run: RunArgs,
        /// Run the stratified falsification corpus (`falsify.txt`, covering every query family
        /// without the redundant `/100`, `/1000` and `/10000` index-stress duplicates) instead of
        /// the smoke set.
        #[arg(long, conflicts_with_all = ["full", "files"])]
        stratified: bool,
        /// Run boundary, error-free, and seeded chaos-fuzzed queries through `falsify` instead of
        /// sqllogictest corpus files.
        #[arg(long, conflicts_with_all = ["full", "stratified", "files", "results", "time_budget"])]
        fuzz: bool,
        /// PRNG seed for `--fuzz`.
        #[arg(long, default_value_t = 1, requires = "fuzz")]
        seed: u64,
        /// Number of chaos queries to generate for `--fuzz`.
        #[arg(long, default_value_t = 200, requires = "fuzz")]
        count: usize,
        /// The bound on the intermediate row count of either side of a comparison; a
        /// comparison over it is skipped and counted as skipped.
        #[arg(long, default_value_t = DEFAULT_FALSIFY_ROWS)]
        falsify_rows: u64,
        /// Keep each file's result in this results file as the run goes, and continue a run
        /// it already holds: files it records complete are not run again, and a file it records
        /// part of runs only its other queries. A results file of other binaries, flags,
        /// probes or files is refused. Implied by --time-budget, at
        /// target/falsify/<selection>.jsonl.
        #[arg(long)]
        results: Option<PathBuf>,
        /// Start no query once this much time has passed (`90s`, `30m`, `2h`, `1h30m`): the
        /// files not done are kept in the results file as far as they got, and the run exits 3
        /// (or 1 if it found something). Run the same command again to continue.
        #[arg(long, value_parser = parse_duration)]
        time_budget: Option<Duration>,
        /// Run only these probes: comma-separated names or globs (`*`, `?`) of the
        /// registry's probes, such as `decorrelate*,depJoin*`. The report says it covers only
        /// them, and its results file can never be combined with an unfiltered run's.
        #[arg(long)]
        probes: Option<String>,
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
    /// Opt-in differential test against a live PostgreSQL instance (`--pg-url` or `DATABASE_URL`).
    /// Runs boundary tests, `opErrorFree`/`aggErrorFree` soundness checks, and/or seeded grammar
    /// fuzzing through both `sqlemma-run` and `psql`, exiting nonzero on any discrepancy.
    DiffPg {
        #[command(flatten)]
        engine: EngineArgs,
        /// PostgreSQL connection URL (falls back to `DATABASE_URL`).
        #[arg(long)]
        pg_url: Option<String>,
        /// Which suite to run: `all`, `boundary`, `error-free`, `fuzz`, `error-free-fuzz`, or `regress`.
        #[arg(long, default_value = "all")]
        suite: DiffSuite,
        /// PRNG seed for the `fuzz` suite.
        #[arg(long, default_value_t = 1)]
        seed: u64,
        /// Number of random queries to generate for the `fuzz` suite.
        #[arg(long, default_value_t = 100)]
        count: usize,
        /// Path to the `psql` executable.
        #[arg(long, default_value_os_t = postgres::default_psql())]
        psql: PathBuf,
        /// Path to PostgreSQL's `src/test/regress` directory (for `--suite regress`).
        #[arg(
            long,
            default_value = "/tmp/sqlemma-scratch/pg-regress/src/test/regress"
        )]
        regress_dir: PathBuf,
        /// Comma-separated list of `.sql` files under `<regress-dir>/sql/` (for `--suite regress`).
        #[arg(long, conflicts_with = "all_regress")]
        regress_files: Option<String>,
        /// Replay every `.sql` file under `<regress-dir>/sql/` (for `--suite regress`).
        #[arg(long)]
        all_regress: bool,
        /// Also evaluate each query after `.equiv` normalization (`normalize: true`) and check
        /// `exec(P)`, `exec(normalize(P))`, and `PG(P)` together.
        #[arg(long)]
        rewrite: bool,
    },
    /// Unified multi-engine differential, fuzzing, optimizer-bisection, per-rule falsification,
    /// translation validation, TPC-H, and `sqllogictest` runner.
    Diff(DiffArgs),
}

/// Target SQL engine for `conformance diff`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
enum EngineChoice {
    Postgres,
    Datafusion,
}

/// Suite selector for `conformance diff`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
enum UnifiedSuite {
    Boundary,
    Fuzz,
    Chaos,
    ErrorFree,
    OptDiff,
    Probes,
    Falsify,
    Validate,
    Tpch,
    Slt,
    All,
}

#[cfg(feature = "datafusion")]
impl From<UnifiedSuite> for SuiteKind {
    fn from(s: UnifiedSuite) -> Self {
        match s {
            UnifiedSuite::Boundary => Self::Boundary,
            UnifiedSuite::Fuzz => Self::Fuzz,
            UnifiedSuite::Chaos => Self::Chaos,
            UnifiedSuite::ErrorFree => Self::ErrorFree,
            UnifiedSuite::OptDiff => Self::OptDiff,
            UnifiedSuite::Probes => Self::Probes,
            UnifiedSuite::Falsify => Self::Falsify,
            UnifiedSuite::Validate => Self::Validate,
            UnifiedSuite::Tpch => Self::Tpch,
            UnifiedSuite::Slt => Self::Slt,
            UnifiedSuite::All => Self::All,
        }
    }
}

/// CLI arguments for `conformance diff`.
#[derive(Args)]
#[cfg_attr(
    not(feature = "datafusion"),
    allow(dead_code, reason = "fields used by --features datafusion")
)]
struct DiffArgs {
    /// Primary SQL engine under test (`postgres` or `datafusion`).
    #[arg(long, value_enum)]
    engine: EngineChoice,
    /// Suite to execute.
    #[arg(long, value_enum, default_value_t = UnifiedSuite::Boundary)]
    suite: UnifiedSuite,
    /// PRNG seed for fuzz/chaos/error-free generators.
    #[arg(long, default_value_t = 42)]
    seed: u64,
    /// Number of generated queries for fuzz/chaos/error-free suites.
    #[arg(long, default_value_t = 200)]
    count: usize,
    /// Optional per-file query cap for `--suite slt`.
    #[arg(long)]
    slt_max_per_file: Option<usize>,
    /// Path to `sqlemma-api` binary (defaults to `../.lake/build/bin/sqlemma-api`).
    #[arg(long)]
    api_bin: Option<PathBuf>,
    /// Normalization fuel passed to `sqlemma-api`.
    #[arg(long, default_value_t = 60)]
    fuel: u64,
}

/// The runner of a coverage report (`sqltest`, `tpc`, `diff-pg`).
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
        Ok(start_runner(&self.runner, self.timeout, self.max_rows)?)
    }
}

/// A duration such as `90s`, `30m`, `2h` or `1h30m`.
fn parse_duration(text: &str) -> Result<Duration, String> {
    let mut seconds: u64 = 0;
    let mut number = String::new();
    let mut any = false;
    for c in text.trim().chars() {
        if c.is_ascii_digit() {
            number.push(c);
            continue;
        }
        let unit = match c {
            'h' => 3600,
            'm' => 60,
            's' => 1,
            _ => {
                return Err(format!(
                    "`{text}`: expected a duration such as 90s, 30m or 1h30m"
                ));
            }
        };
        let n: u64 = number
            .parse()
            .map_err(|_| format!("`{text}`: a number must come before `{c}`"))?;
        seconds = n
            .checked_mul(unit)
            .and_then(|s| seconds.checked_add(s))
            .ok_or_else(|| format!("`{text}` is too long"))?;
        number.clear();
        any = true;
    }
    if !number.is_empty() || !any {
        return Err(format!("`{text}`: give a unit, as in 90s, 30m or 1h30m"));
    }
    Ok(Duration::from_secs(seconds))
}

fn main() -> Result<ExitCode> {
    match Cli::parse().command {
        Command::Check {
            run,
            update_baseline,
            allow_reason_shift,
        } => Ok(exit_code(run_check(
            &run.as_config(),
            update_baseline,
            allow_reason_shift,
        )?)),
        Command::Falsify {
            run,
            stratified,
            fuzz,
            seed,
            count,
            falsify_rows,
            results,
            time_budget,
            probes,
        } => {
            let cfg = run.as_config();
            if fuzz {
                Ok(exit_code(run_falsify_fuzz(
                    &cfg,
                    seed,
                    count,
                    falsify_rows,
                    probes.as_deref(),
                )?))
            } else {
                Ok(
                    match run_falsify(
                        &cfg,
                        stratified,
                        falsify_rows,
                        results,
                        time_budget,
                        probes.as_deref(),
                    )? {
                        FalsifyOutcome::Passed => ExitCode::SUCCESS,
                        FalsifyOutcome::Failed => ExitCode::FAILURE,
                        FalsifyOutcome::Unfinished => ExitCode::from(EXIT_UNFINISHED),
                    },
                )
            }
        }
        Command::Sqltest { engine } => run_sqltest(&engine),
        Command::Tpc { engine } => run_tpc(&engine),
        Command::DiffPg {
            engine,
            pg_url,
            suite,
            seed,
            count,
            psql,
            regress_dir,
            regress_files,
            all_regress,
            rewrite,
        } => run_diff_pg(
            &engine,
            pg_url,
            suite,
            seed,
            count,
            &psql,
            &regress_dir,
            regress_files.as_deref(),
            all_regress,
            rewrite,
        ),
        Command::Diff(args) => run_unified_diff(&args),
    }
}

/// `diff-pg`: runs differential checks against a live PostgreSQL instance via `psql`.
#[expect(clippy::too_many_arguments, reason = "CLI subcommand dispatch")]
fn run_diff_pg(
    args: &EngineArgs,
    pg_url: Option<String>,
    suite: DiffSuite,
    seed: u64,
    count: usize,
    psql: &Path,
    regress_dir: &Path,
    regress_files: Option<&str>,
    all_regress: bool,
    rewrite: bool,
) -> Result<ExitCode> {
    let pg_url = pg_url.or_else(|| std::env::var("DATABASE_URL").ok());
    let Some(url) = pg_url.filter(|u| !u.trim().is_empty()) else {
        bail!("diff-pg requires --pg-url <URL> or DATABASE_URL (opt-in live PostgreSQL oracle)");
    };
    let started = Instant::now();
    let mut engine = args.start()?;
    let mut oracle = PsqlOracle::new(psql.to_path_buf(), url.clone());
    oracle.warn_if_non_c_locale();
    if suite == DiffSuite::Regress {
        let files = pg_regress::resolve_regress_files(regress_dir, regress_files, all_regress)?;
        let report = pg_regress::run_regress_files(&mut engine, psql, &url, &files, rewrite)?;
        print!("{}", pg_regress::format_report(suite, &report, rewrite));
        print_wall_time(started);
        return Ok(exit_code(report.findings.is_empty()));
    }
    let cases = postgres::collect_cases(suite, seed, count);
    let report = postgres::run_cases(&mut engine, &mut oracle, &cases, rewrite)?;
    print!(
        "{}",
        postgres::format_report(suite, cases.len(), &report, rewrite)
    );
    print_wall_time(started);
    Ok(exit_code(
        report.mismatches.is_empty() && report.unexpected_not_error_free.is_empty(),
    ))
}

#[cfg(feature = "datafusion")]
fn build_datafusion_engine(args: &DiffArgs, needs_api: bool) -> Result<DataFusionEngine> {
    if needs_api {
        let bin = args.api_bin.clone().unwrap_or_else(default_api_bin);
        if !bin.is_file() {
            bail!(
                "no sqlemma-api binary at {}: build it with `lake build sqlemma-api` or pass --api-bin <path>",
                bin.display()
            );
        }
        DataFusionEngine::with_sqlemma_api(&bin).context("failed to initialize DataFusionEngine")
    } else {
        DataFusionEngine::new().context("failed to initialize DataFusionEngine")
    }
}

/// `diff`: unified multi-engine differential, fuzzing, bisection, falsification, validation,
/// TPC-H, and `sqllogictest` runner.
fn run_unified_diff(args: &DiffArgs) -> Result<ExitCode> {
    match args.engine {
        EngineChoice::Postgres => {
            bail!(
                "live PostgreSQL differential testing uses `conformance diff-pg` \
                 (e.g. `cargo run --release -- diff-pg --pg-url \"$DATABASE_URL\" --suite all --rewrite`)"
            );
        }
        #[cfg(feature = "datafusion")]
        EngineChoice::Datafusion => {
            let started = Instant::now();
            let suite: SuiteKind = args.suite.into();
            let mut engine = build_datafusion_engine(args, suite.needs_sqlemma_api())?;
            let crate_dir = Path::new(CRATE_DIR);
            let tpc_root = crate_dir.join(TPC_ROOT);
            let slt_root = crate_dir.join(SUITE_ROOT);
            let cfg = SuiteConfig {
                seed: args.seed,
                count: args.count,
                slt_max_per_file: args.slt_max_per_file,
                fuel: args.fuel,
                crate_dir,
                tpc_root: &tpc_root,
                slt_root: &slt_root,
            };
            let passed = execute_suite(&mut engine, suite, &cfg)?;
            print_wall_time(started);
            Ok(exit_code(passed))
        }
        #[cfg(not(feature = "datafusion"))]
        EngineChoice::Datafusion => bail!(
            "engine `datafusion` requires building conformance with `--features datafusion` \
             (e.g. `cargo run --release --features datafusion -- diff --engine datafusion ...`)"
        ),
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

/// Half the available parallelism, at least one.
fn default_jobs() -> usize {
    thread::available_parallelism().map_or(1, |n| (usize::from(n) / 2).max(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn durations_need_a_unit() {
        assert_eq!(parse_duration("90s"), Ok(Duration::from_secs(90)));
        assert_eq!(parse_duration("5m"), Ok(Duration::from_secs(300)));
        assert_eq!(parse_duration("1h30m"), Ok(Duration::from_mins(90)));
        assert!(parse_duration("90").is_err());
        assert!(parse_duration("m").is_err());
        assert!(parse_duration("5x").is_err());
        assert!(parse_duration("").is_err());
    }
}
