//! `conformance check`: runs test files of the corpus through `sqlemma-run` and holds the
//! results against `baseline.toml`. `conformance falsify`: runs the same files and sends every
//! query `check` would evaluate as a `falsify` request instead (`SPEC.md` §9.4), optionally
//! keeping each file's result in a results file so that a run can be stopped and resumed.
//! `conformance sqltest`: runs the pinned SQL:2016 `sqltest` suite and prints a per-feature
//! front-end coverage report (`SPEC.md` §9.1). `conformance tpc`: runs the pinned TPC-H and
//! TPC-DS queries over their empty tables and prints how many each front end represents (§9.1).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail};
use clap::{Args, Parser, Subcommand};
use conformance::baseline::Baseline;
use conformance::check::{self, Check};
use conformance::checkpoint::{FORMAT, Fingerprint, Results, md5_hex, md5_of_names};
use conformance::diff::{
    self, format_cross_engine_report, format_opt_diff_report, format_rule_falsify_report,
    format_slt_report, format_three_way_report, format_tpch_report, format_validator_report,
};
use conformance::diff_gen::{
    UnifiedDiffCase, boundary_cases, generate_chaos_cases, generate_error_free_cases,
    generate_fuzz_cases, targeted_optimizer_bug_probes,
};
use conformance::diff_pg::{self, DiffCase, DiffSuite, PsqlOracle};
use conformance::diff_pg_regress::{self, RegressFindingKind};
use conformance::engine::{DialectCapabilities, FloatDivByZero, SqlEngine};
#[cfg(feature = "datafusion")]
use conformance::engine_df::DataFusionEngine;
use conformance::engine_pg::PostgresEngine;
use conformance::exclusions::{self, Exclusions};
use conformance::falsify::{self, DEFAULT_FALSIFY_ROWS, Falsified, Falsify, select_probes};
use conformance::file::Work;
use conformance::frontend::{Action, Catalog, Reject, parse_statement, plan_statement, query_of};
use conformance::progress::{Earlier, Estimator, Planned, show_duration};
use conformance::protocol::PROTOCOL_VERSION;
use conformance::result::FileRun;
use conformance::runner::{Runner, default_program};
use conformance::schedule::{FileState, Observer, Options, Partial, Progress, run_files};
use conformance::selection::{corpus_files, list_file, normalize, smoke_files};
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

/// Query records per unit of work under `check`. A unit costs at most one replay of its file's
/// statements, which for the corpus's largest files is about a thousand inserts, so units are
/// kept large enough for that to be small beside the queries.
const QUERIES_PER_UNIT: usize = 64;

/// Query records per unit of work under `falsify`, where a query costs far more than under
/// `check`, so that the last units of a file spread over the workers.
const FALSIFY_QUERIES_PER_UNIT: usize = 8;

/// How often a run prints its progress (and records its unfinished files).
const PROGRESS_EVERY: Duration = Duration::from_secs(60);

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
        #[arg(long, default_value = "all", value_parser = parse_diff_suite)]
        suite: DiffSuite,
        /// PRNG seed for the `fuzz` suite.
        #[arg(long, default_value_t = 1)]
        seed: u64,
        /// Number of random queries to generate for the `fuzz` suite.
        #[arg(long, default_value_t = 100)]
        count: usize,
        /// Path to the `psql` executable.
        #[arg(long, default_value_os_t = diff_pg::default_psql())]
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

/// CLI arguments for `conformance diff`.
#[derive(Args)]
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
    /// PostgreSQL connection URL (falls back to `DATABASE_URL`).
    #[arg(long)]
    pg_url: Option<String>,
    /// Path to the `psql` executable (for `--engine postgres` or `--cross-engine postgres`).
    #[arg(long, default_value_os_t = diff_pg::default_psql())]
    psql: PathBuf,
    /// Optional second engine for cross-engine differential comparison.
    #[arg(long, value_enum)]
    cross_engine: Option<EngineChoice>,
    /// Normalization fuel passed to `sqlemma-api`.
    #[arg(long, default_value_t = 60)]
    fuel: u64,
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

impl RunArgs {
    /// A worker's runner, started on its first request.
    fn engine(&self) -> Runner {
        Runner::new(
            self.runner.clone(),
            Duration::from_secs(self.timeout),
            self.max_rows,
        )
    }
}

impl EngineArgs {
    /// The runner, started, so that a missing or stale runner is one error before the report.
    fn start(&self) -> Result<Runner> {
        start_runner(&self.runner, self.timeout, self.max_rows)
    }
}

/// A runner of `program`, started, so that a missing, stale or mismatched runner is one error
/// before a run, not a fail of every record.
fn start_runner(program: &Path, timeout: u64, max_rows: Option<u64>) -> Result<Runner> {
    if !program.is_file() {
        bail!(
            "no runner at {}: build it with `lake build sqlemma-run`",
            program.display()
        );
    }
    let mut engine = Runner::new(program.to_owned(), Duration::from_secs(timeout), max_rows);
    engine.start()?;
    Ok(engine)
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
        } => run_check(&run, update_baseline, allow_reason_shift),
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
            if fuzz {
                run_falsify_fuzz(&run, seed, count, falsify_rows, probes.as_deref())
            } else {
                run_falsify(
                    &run,
                    stratified,
                    falsify_rows,
                    results,
                    time_budget,
                    probes.as_deref(),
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

fn parse_diff_suite(s: &str) -> Result<DiffSuite, String> {
    match s {
        "all" => Ok(DiffSuite::All),
        "boundary" => Ok(DiffSuite::Boundary),
        "error-free" => Ok(DiffSuite::ErrorFree),
        "fuzz" => Ok(DiffSuite::Fuzz),
        "error-free-fuzz" => Ok(DiffSuite::ErrorFreeFuzz),
        "regress" => Ok(DiffSuite::Regress),
        other => Err(format!(
            "unknown suite `{other}`: expected all, boundary, error-free, fuzz, error-free-fuzz, or regress"
        )),
    }
}

fn print_regress_report(suite: DiffSuite, report: &diff_pg_regress::RegressReport, rewrite: bool) {
    println!("suite                {suite:?}");
    println!("files                {}", report.files);
    if report.skipped_non_utf8 > 0 {
        println!("skipped_non_utf8     {}", report.skipped_non_utf8);
    }
    println!("pass                 {}", report.pass);
    println!("errorFree=true       {}", report.error_free_count);
    if rewrite {
        println!("rewritten            {}", report.rewrite.rewritten_count);
        println!("rewrite errorFree    {}", report.rewrite.error_free_count);
        println!("rewrite tooLarge     {}", report.rewrite.too_large);
        println!(
            "rewrite_divergence   {}",
            report.count_kind(RegressFindingKind::RewriteDivergence)
        );
    }
    println!("unsupported          {}", report.unsupported);
    println!(
        "error_free_violation {}",
        report.count_kind(RegressFindingKind::ErrorFreeViolation)
    );
    println!(
        "row_mismatch         {}",
        report.count_kind(RegressFindingKind::RowMismatch)
    );
    println!(
        "order_mismatch       {}",
        report.count_kind(RegressFindingKind::OrderMismatch)
    );
    println!(
        "sqlemma_err_pg_ok    {}",
        report.count_kind(RegressFindingKind::SqlemmaErrPgOk)
    );
    println!(
        "sqlemma_ok_pg_err    {}",
        report.count_kind(RegressFindingKind::SqlemmaOkPgErr)
    );
    if !report.unsupported_by_reason.is_empty() {
        let mut reasons: Vec<(&String, &usize)> = report.unsupported_by_reason.iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        println!("top unsupported reasons:");
        for (reason, cnt) in reasons.into_iter().take(25) {
            println!("  {cnt:>6}  {reason}");
        }
    }
    for f in report
        .findings
        .iter()
        .filter(|f| f.kind != RegressFindingKind::OrderMismatch)
    {
        println!("\n[{}] {} #{}", f.kind, f.file, f.index);
        println!("  sql:      {}", f.sql);
        println!("  sqlemma:  {}", f.sqlemma);
        println!("  postgres: {}", f.postgres);
    }
    let order_mismatches: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.kind == RegressFindingKind::OrderMismatch)
        .collect();
    if !order_mismatches.is_empty() {
        println!(
            "\n--- order mismatches ({}, bag-equal) ---",
            order_mismatches.len()
        );
        for f in order_mismatches {
            println!("\n[{}] {} #{}", f.kind, f.file, f.index);
            println!("  sql:      {}", f.sql);
            println!("  sqlemma:  {}", f.sqlemma);
            println!("  postgres: {}", f.postgres);
        }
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
        let files =
            diff_pg_regress::resolve_regress_files(regress_dir, regress_files, all_regress)?;
        let report = diff_pg_regress::run_regress_files(&mut engine, psql, &url, &files, rewrite)?;
        print_regress_report(suite, &report, rewrite);
        print_wall_time(started);
        return Ok(exit_code(report.findings.is_empty()));
    }
    let cases = diff_pg::collect_cases(suite, seed, count);
    let report = diff_pg::run_cases(&mut engine, &mut oracle, &cases, rewrite)?;
    println!("suite                {suite:?}");
    println!("cases                {}", cases.len());
    println!("passed               {}", report.passed);
    println!("errorFree=true       {}", report.error_free_count);
    if rewrite {
        println!("rewritten            {}", report.rewrite.rewritten_count);
        println!("rewrite errorFree    {}", report.rewrite.error_free_count);
        println!("rewrite tooLarge     {}", report.rewrite.too_large);
        println!(
            "rewrite_divergence   {}",
            report.count_kind(diff_pg::MismatchKind::RewriteDivergence)
        );
    }
    if !report.unexpected_not_error_free.is_empty() {
        println!(
            "unexpected !errorFree {} ({})",
            report.unexpected_not_error_free.len(),
            report.unexpected_not_error_free.join(", ")
        );
    }
    println!("skipped unsupported  {}", report.skipped_unsupported);
    if !report.skipped_by_reason.is_empty() {
        println!("skipped by reason:");
        for (reason, count) in &report.skipped_by_reason {
            println!("  {count:>6}  {reason}");
        }
    }
    println!("mismatches           {}", report.mismatches.len());
    for m in &report.mismatches {
        println!("\n[{}] {}", m.kind, m.case.name);
        for s in &m.case.setup {
            println!("  setup:    {s}");
        }
        println!("  query:    {}", m.case.query);
        println!("  sqlemma:  {}", m.sqlemma);
        println!("  postgres: {}", m.postgres);
    }
    print_wall_time(started);
    Ok(exit_code(report.mismatches.is_empty()))
}

#[cfg(feature = "datafusion")]
fn default_api_bin() -> PathBuf {
    Path::new(CRATE_DIR).join("../.lake/build/bin/sqlemma-api")
}

#[cfg(feature = "datafusion")]
fn suite_needs_sqlemma_api(suite: UnifiedSuite) -> bool {
    matches!(
        suite,
        UnifiedSuite::Boundary
            | UnifiedSuite::Fuzz
            | UnifiedSuite::Chaos
            | UnifiedSuite::ErrorFree
            | UnifiedSuite::Falsify
            | UnifiedSuite::Validate
            | UnifiedSuite::Tpch
            | UnifiedSuite::Slt
            | UnifiedSuite::All
    )
}

fn build_postgres_engine(args: &DiffArgs) -> Result<PostgresEngine> {
    let pg_url = args
        .pg_url
        .clone()
        .or_else(|| std::env::var("DATABASE_URL").ok());
    let Some(url) = pg_url.filter(|u| !u.trim().is_empty()) else {
        bail!("--engine postgres requires --pg-url <URL> or DATABASE_URL");
    };
    let engine = PostgresEngine::new(args.psql.clone(), url);
    engine.warn_if_non_c_locale();
    Ok(engine)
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

#[cfg(not(feature = "datafusion"))]
fn datafusion_feature_error() -> anyhow::Error {
    anyhow::anyhow!(
        "engine `datafusion` requires building conformance with `--features datafusion` \
         (e.g. `cargo run --release --features datafusion -- diff --engine datafusion ...`)"
    )
}

fn intersect_caps(a: DialectCapabilities, b: DialectCapabilities) -> DialectCapabilities {
    DialectCapabilities {
        supports_unsigned_ints: a.supports_unsigned_ints && b.supports_unsigned_ints,
        supports_tinyint: a.supports_tinyint && b.supports_tinyint,
        supports_opaque_udf: a.supports_opaque_udf && b.supports_opaque_udf,
        float_div_by_zero: if a.float_div_by_zero_non_trapping()
            && b.float_div_by_zero_non_trapping()
        {
            FloatDivByZero::IeeeNonTrapping
        } else {
            FloatDivByZero::Trap
        },
        slt_engine_tag: a.slt_engine_tag,
    }
}

fn collect_cross_engine_cases(args: &DiffArgs, caps: DialectCapabilities) -> Vec<UnifiedDiffCase> {
    match args.suite {
        UnifiedSuite::Boundary => boundary_cases(caps),
        UnifiedSuite::Fuzz => generate_fuzz_cases(caps, args.seed, args.count),
        UnifiedSuite::Chaos => generate_chaos_cases(caps, args.seed, args.count),
        UnifiedSuite::ErrorFree => generate_error_free_cases(caps, args.seed, args.count),
        UnifiedSuite::Probes | UnifiedSuite::OptDiff => targeted_optimizer_bug_probes(caps),
        UnifiedSuite::Falsify
        | UnifiedSuite::Validate
        | UnifiedSuite::Tpch
        | UnifiedSuite::Slt
        | UnifiedSuite::All => {
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, args.seed, args.count));
            cases
        }
    }
}

fn execute_cross_engine<A: SqlEngine, B: SqlEngine>(
    a: &mut A,
    b: &mut B,
    args: &DiffArgs,
) -> Result<bool> {
    if a.name() != b.name() {
        bail!(
            "cross-engine diff between `{}` and `{}` is not supported yet: \
             their cell-encoding formats differ (canonical cross-engine cell normalization is required)",
            a.name(),
            b.name()
        );
    }
    let feat_a = a.features();
    let feat_b = b.features();
    if feat_a.supports_standard_fixture() != feat_b.supports_standard_fixture() {
        bail!(
            "cross-engine diff requires matching standard fixture support: \
             `{}` (standard_fixture={}) vs `{}` (standard_fixture={})",
            a.name(),
            feat_a.supports_standard_fixture(),
            b.name(),
            feat_b.supports_standard_fixture()
        );
    }
    let caps = intersect_caps(a.capabilities(), b.capabilities());
    if feat_a.supports_standard_fixture() {
        a.load_standard_fixture()?;
    }
    if feat_b.supports_standard_fixture() {
        b.load_standard_fixture()?;
    }
    let cases = collect_cross_engine_cases(args, caps);
    let report = diff::run_cross_engine_diff(a, b, &cases)?;
    print!("{}", format_cross_engine_report("cross-engine", &report));
    Ok(report.findings.is_empty())
}

#[allow(clippy::too_many_lines)]
fn execute_single_suite<E: SqlEngine>(
    engine: &mut E,
    suite: UnifiedSuite,
    args: &DiffArgs,
) -> Result<bool> {
    let caps = engine.capabilities();
    let features = engine.features();
    match suite {
        UnifiedSuite::Boundary => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let cases = boundary_cases(caps);
            let report = diff::run_three_way_suite(engine, &cases, args.fuel)?;
            print!("{}", format_three_way_report("boundary", &report));
            Ok(report.failures.is_empty())
        }
        UnifiedSuite::Fuzz => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let cases = generate_fuzz_cases(caps, args.seed, args.count);
            let report = diff::run_three_way_suite(engine, &cases, args.fuel)?;
            let label = format!("fuzz(seed={},n={})", args.seed, args.count);
            print!("{}", format_three_way_report(&label, &report));
            Ok(report.failures.is_empty())
        }
        UnifiedSuite::Chaos => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let cases = generate_chaos_cases(caps, args.seed, args.count);
            let report = diff::run_three_way_suite(engine, &cases, args.fuel)?;
            let label = format!("chaos(seed={},n={})", args.seed, args.count);
            print!("{}", format_three_way_report(&label, &report));
            Ok(report.failures.is_empty())
        }
        UnifiedSuite::ErrorFree => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let cases = generate_error_free_cases(caps, args.seed, args.count);
            let report = diff::run_three_way_suite(engine, &cases, args.fuel)?;
            let label = format!("error-free(seed={},n={})", args.seed, args.count);
            print!("{}", format_three_way_report(&label, &report));
            Ok(report.failures.is_empty())
        }
        UnifiedSuite::OptDiff => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, args.seed, args.count));
            cases.extend(generate_chaos_cases(caps, args.seed, args.count / 2));
            let report = diff::run_opt_diff_suite(engine, &cases)?;
            print!("{}", format_opt_diff_report("opt-diff", &report));
            Ok(report.findings.is_empty())
        }
        UnifiedSuite::Probes => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let cases = targeted_optimizer_bug_probes(caps);
            let report = diff::run_opt_diff_suite(engine, &cases)?;
            print!("{}", format_opt_diff_report("probes", &report));
            Ok(report.findings.is_empty())
        }
        UnifiedSuite::Falsify => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, args.seed, args.count));
            let report = diff::run_rule_falsify_suite(engine, &cases)?;
            print!("{}", format_rule_falsify_report("falsify", &report));
            Ok(report.failures.is_empty())
        }
        UnifiedSuite::Validate => {
            if features.supports_standard_fixture() {
                engine.load_standard_fixture()?;
            }
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, args.seed, args.count));
            let report = diff::run_validate_suite(engine, &cases, args.fuel)?;
            print!("{}", format_validator_report("validate", &report));
            Ok(report.errors.is_empty())
        }
        UnifiedSuite::Tpch => {
            let tpc_root = Path::new(CRATE_DIR).join(TPC_ROOT);
            let report = diff::run_tpch_suite(engine, &tpc_root, false, args.fuel)?;
            print!("{}", format_tpch_report("tpch-22", &report));
            Ok(report.sqlemma_failures.is_empty() && report.opt_diff.findings.is_empty())
        }
        UnifiedSuite::Slt => {
            let crate_dir = Path::new(CRATE_DIR);
            let files = smoke_files(&crate_dir.join("smoke.txt"))?;
            let suite_root = suite_root();
            let report = diff::run_slt_suite(
                engine,
                &suite_root,
                &files,
                args.slt_max_per_file,
                args.fuel,
            )?;
            print!("{}", format_slt_report(&report));
            Ok(report.sqlemma_failures.is_empty() && report.opt_diff_findings.is_empty())
        }
        UnifiedSuite::All => {
            let mut ok = true;
            if features.supports_sqlemma_exec() || features.supports_rewrite() {
                for sub in [
                    UnifiedSuite::Boundary,
                    UnifiedSuite::Fuzz,
                    UnifiedSuite::Chaos,
                    UnifiedSuite::ErrorFree,
                ] {
                    ok &= execute_single_suite(engine, sub, args)?;
                }
            }
            if features.supports_unoptimized() {
                ok &= execute_single_suite(engine, UnifiedSuite::OptDiff, args)?;
                ok &= execute_single_suite(engine, UnifiedSuite::Probes, args)?;
            }
            if features.supports_rule_falsify() {
                ok &= execute_single_suite(engine, UnifiedSuite::Falsify, args)?;
            }
            if features.supports_validate_builtin() {
                ok &= execute_single_suite(engine, UnifiedSuite::Validate, args)?;
            }
            if features.supports_tpch_fixture() {
                ok &= execute_single_suite(engine, UnifiedSuite::Tpch, args)?;
            }
            if features.supports_unoptimized() || features.supports_rewrite() {
                ok &= execute_single_suite(engine, UnifiedSuite::Slt, args)?;
            }
            Ok(ok)
        }
    }
}

/// `diff`: unified multi-engine differential, fuzzing, bisection, falsification, validation,
/// TPC-H, and `sqllogictest` runner.
fn run_unified_diff(args: &DiffArgs) -> Result<ExitCode> {
    let started = Instant::now();
    let passed = if let Some(cross) = args.cross_engine {
        match (args.engine, cross) {
            (EngineChoice::Postgres, EngineChoice::Postgres) => {
                let mut a = build_postgres_engine(args)?;
                let mut b = build_postgres_engine(args)?;
                execute_cross_engine(&mut a, &mut b, args)?
            }
            #[cfg(feature = "datafusion")]
            (EngineChoice::Datafusion, EngineChoice::Datafusion) => {
                let mut a = build_datafusion_engine(args, false)?;
                let mut b = build_datafusion_engine(args, false)?;
                execute_cross_engine(&mut a, &mut b, args)?
            }
            #[cfg(feature = "datafusion")]
            (EngineChoice::Postgres, EngineChoice::Datafusion) => {
                let mut a = build_postgres_engine(args)?;
                let mut b = build_datafusion_engine(args, false)?;
                execute_cross_engine(&mut a, &mut b, args)?
            }
            #[cfg(feature = "datafusion")]
            (EngineChoice::Datafusion, EngineChoice::Postgres) => {
                let mut a = build_datafusion_engine(args, false)?;
                let mut b = build_postgres_engine(args)?;
                execute_cross_engine(&mut a, &mut b, args)?
            }
            #[cfg(not(feature = "datafusion"))]
            (EngineChoice::Datafusion, _) | (_, EngineChoice::Datafusion) => {
                return Err(datafusion_feature_error());
            }
        }
    } else {
        match args.engine {
            EngineChoice::Postgres => {
                let mut engine = build_postgres_engine(args)?;
                execute_single_suite(&mut engine, args.suite, args)?
            }
            #[cfg(feature = "datafusion")]
            EngineChoice::Datafusion => {
                let needs_api = suite_needs_sqlemma_api(args.suite);
                let mut engine = build_datafusion_engine(args, needs_api)?;
                execute_single_suite(&mut engine, args.suite, args)?
            }
            #[cfg(not(feature = "datafusion"))]
            EngineChoice::Datafusion => return Err(datafusion_feature_error()),
        }
    };
    print_wall_time(started);
    Ok(exit_code(passed))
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
    start_runner(&run.runner, run.timeout, run.max_rows)?;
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

/// `falsify --fuzz`: runs boundary, error-free, and chaos-fuzzed queries through `falsify`.
fn run_falsify_fuzz(
    run: &RunArgs,
    seed: u64,
    count: usize,
    falsify_rows: u64,
    probes: Option<&str>,
) -> Result<ExitCode> {
    let started = Instant::now();
    let registry = start_runner(&run.runner, run.timeout, run.max_rows)?.probe_names()?;
    let filter = probes.map(|p| select_probes(p, &registry)).transpose()?;
    let scope = filter
        .as_ref()
        .map(|selected| falsify::scope_line(selected, registry.len()));
    let mut cases: Vec<DiffCase> = diff_pg::boundary_cases()
        .into_iter()
        .filter(is_falsifiable_boundary_case)
        .collect();
    cases.extend(
        diff_pg::error_free_cases()
            .into_iter()
            .filter(is_falsifiable_boundary_case),
    );
    cases.extend(diff_pg::falsify_chaos_cases(seed, count));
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
    Ok(exit_code(falsify::fuzz_passed(&report)))
}

/// `falsify`: the run, resumed from and kept in a results file if asked, and its verdict.
fn run_falsify(
    run: &RunArgs,
    stratified: bool,
    falsify_rows: u64,
    results: Option<PathBuf>,
    time_budget: Option<Duration>,
    probes: Option<&str>,
) -> Result<ExitCode> {
    let started = Instant::now();
    let deadline = time_budget.map(|b| started + b);
    let registry = start_runner(&run.runner, run.timeout, run.max_rows)?.probe_names()?;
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
    // Without a results file, the run's own results; with one, every selected file's last
    // record, this run's and earlier runs', which is what one uninterrupted run would give.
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
    if ran.unfinished.is_empty()
        && partial_runs.is_empty()
        && complete_runs.len() == selection.files.len()
    {
        report.finished(&complete_runs);
        return Ok(exit_code(falsify::passed(&complete_runs)));
    }
    Ok(report.unfinished(
        &complete_runs,
        &partial_runs,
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
fn open_results(path: &Path, fingerprint: &Fingerprint) -> Result<Results<Falsified>> {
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
    /// and how to continue. Exits 1 if something was found, else [`EXIT_UNFINISHED`].
    fn unfinished(
        &self,
        complete_runs: &[FileRun<Falsified>],
        partial_runs: &[PartRun],
        selected: usize,
        time_budget: Option<Duration>,
        path: Option<&Path>,
    ) -> ExitCode {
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
            ExitCode::from(EXIT_UNFINISHED)
        } else {
            ExitCode::FAILURE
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
struct Selection {
    files: Vec<String>,
    /// `full`, `stratified`, `smoke` or `files`, for the default results file's name.
    kind: &'static str,
    full: bool,
}

impl Selection {
    fn of(run: &RunArgs, stratified: bool) -> Result<Selection> {
        let crate_dir = Path::new(CRATE_DIR);
        let (files, kind) = if !run.files.is_empty() {
            let files = run
                .files
                .iter()
                .map(|f| normalize(f))
                .collect::<Result<Vec<_>, _>>()?;
            (files, "files")
        } else if run.full {
            (corpus_files(&suite_root())?, "full")
        } else if stratified {
            (list_file(&crate_dir.join("falsify.txt"))?, "stratified")
        } else {
            (smoke_files(&crate_dir.join("smoke.txt"))?, "smoke")
        };
        if files.is_empty() {
            bail!("no test files to run");
        }
        Ok(Selection {
            files,
            kind,
            full: run.full,
        })
    }

    /// `exclusions.toml`, checked against the corpus on a full run.
    fn exclusions(&self) -> Result<Exclusions> {
        let exclusions = exclusions::load(&exclusions_path())?;
        if self.full
            && let Some(file) = exclusions.keys().find(|f| !self.files.contains(f))
        {
            bail!("exclusions.toml names {file}, which is not in the corpus");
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
/// and probe filter, under the crate's `target/`.
fn default_results_path(selection: &Selection, filter: Option<&[String]>) -> PathBuf {
    let short = |hash: String| hash.chars().take(8).collect::<String>();
    let mut name = selection.kind.to_owned();
    if selection.kind == "files" {
        name.push('-');
        name.push_str(&short(md5_of_names(&selection.files)));
    }
    if let Some(filter) = filter {
        name.push_str("-probes-");
        name.push_str(&short(md5_of_names(filter)));
    }
    Path::new(CRATE_DIR)
        .join("target/falsify")
        .join(format!("{name}.jsonl"))
}

/// The fingerprint of a falsification run (`crate::checkpoint`).
fn fingerprint(
    run: &RunArgs,
    falsify_rows: u64,
    registry: &[String],
    filter: Option<&Vec<String>>,
    selection: &Selection,
) -> Result<Fingerprint> {
    let hash_file = |path: &Path| -> Result<String> {
        let bytes =
            std::fs::read(path).with_context(|| format!("cannot read {}", path.display()))?;
        Ok(md5_hex(&bytes))
    };
    let harness = std::env::current_exe().context("cannot find the harness binary")?;
    Ok(Fingerprint {
        format: FORMAT,
        protocol: PROTOCOL_VERSION,
        runner: hash_file(&run.runner)?,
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

    #[test]
    fn stratified_falsify_list_is_valid_unique_and_covers_smoke() {
        let crate_dir = Path::new(CRATE_DIR);
        let smoke = smoke_files(&crate_dir.join("smoke.txt")).unwrap();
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
