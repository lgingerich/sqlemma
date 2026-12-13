//! CLI runner for `sqlemma-datafusion` differential, rewrite, translation-validator,
//! optimizer-bisection (`opt-diff`), adversarial (`chaos`, `error-free`), per-rule `falsify`,
//! TPC-H (full 22 queries), `sqllogictest`, and fuzz suites.

use std::path::PathBuf;
use std::process::ExitCode;

use sqlemma_datafusion::fuzz::{
    boundary_cases, format_opt_diff_report, format_rule_falsify_report, format_slt_report,
    format_three_way_report, format_tpch_full_report, generate_chaos_cases,
    generate_error_free_cases, generate_fuzz_cases, run_builtin_validator_suite,
    run_opt_diff_suite, run_rule_falsify_suite, run_slt_smoke_suite, run_three_way_suite,
    run_tpch_full_suite, targeted_optimizer_bug_probes,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Suite {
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

struct CliArgs {
    seed: u64,
    count: usize,
    suite: Suite,
    slt_max_per_file: Option<usize>,
    api_bin: PathBuf,
}

fn default_api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

fn parse_args() -> Result<CliArgs, String> {
    let mut seed = 42_u64;
    let mut count = 200_usize;
    let mut suite = Suite::All;
    let mut slt_max_per_file: Option<usize> = None;
    let mut api_bin = default_api_bin();

    let mut iter = std::env::args().skip(1);
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--seed" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "--seed requires a u64 argument".to_owned())?;
                seed = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --seed `{val}`: {e}"))?;
            }
            "--count" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "--count requires a usize argument".to_owned())?;
                count = val
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --count `{val}`: {e}"))?;
            }
            "--slt-max-per-file" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "--slt-max-per-file requires a usize argument".to_owned())?;
                let parsed = val
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --slt-max-per-file `{val}`: {e}"))?;
                slt_max_per_file = if parsed == 0 { None } else { Some(parsed) };
            }
            "--suite" => {
                let val = iter.next().ok_or_else(|| {
                    "--suite requires boundary|fuzz|chaos|error-free|opt-diff|probes|falsify|validate|tpch|slt|all"
                        .to_owned()
                })?;
                suite = match val.as_str() {
                    "boundary" => Suite::Boundary,
                    "fuzz" => Suite::Fuzz,
                    "chaos" => Suite::Chaos,
                    "error-free" => Suite::ErrorFree,
                    "opt-diff" => Suite::OptDiff,
                    "probes" => Suite::Probes,
                    "falsify" => Suite::Falsify,
                    "validate" => Suite::Validate,
                    "tpch" => Suite::Tpch,
                    "slt" => Suite::Slt,
                    "all" => Suite::All,
                    other => {
                        return Err(format!(
                            "unknown --suite `{other}` (expected boundary|fuzz|chaos|error-free|opt-diff|probes|falsify|validate|tpch|slt|all)"
                        ));
                    }
                };
            }
            "--api-bin" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "--api-bin requires a path argument".to_owned())?;
                api_bin = PathBuf::from(val);
            }
            "--help" | "-h" => {
                println!(
                    "Usage: df_fuzz [--seed <u64>] [--count <usize>] [--slt-max-per-file <usize>] [--suite boundary|fuzz|chaos|error-free|opt-diff|probes|falsify|validate|tpch|slt|all] [--api-bin <path>]"
                );
                return Err(String::new());
            }
            other => {
                return Err(format!("unknown argument `{other}`"));
            }
        }
    }

    Ok(CliArgs {
        seed,
        count,
        suite,
        slt_max_per_file,
        api_bin,
    })
}

#[allow(clippy::too_many_lines)]
#[tokio::main]
async fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(a) => a,
        Err(msg) if msg.is_empty() => return ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };

    let fuel = 60_u64;
    let mut had_failure = false;

    if matches!(args.suite, Suite::Boundary | Suite::All) {
        let cases = boundary_cases();
        match run_three_way_suite(&args.api_bin, &cases, fuel).await {
            Ok(report) => {
                print!("{}", format_three_way_report("boundary", &report));
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[boundary] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Fuzz | Suite::All) {
        let cases = generate_fuzz_cases(args.seed, args.count);
        let label = format!("fuzz(seed={},n={})", args.seed, args.count);
        match run_three_way_suite(&args.api_bin, &cases, fuel).await {
            Ok(report) => {
                print!("{}", format_three_way_report(&label, &report));
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[{label}] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Chaos | Suite::All) {
        let cases = generate_chaos_cases(args.seed, args.count);
        let label = format!("chaos(seed={},n={})", args.seed, args.count);
        match run_three_way_suite(&args.api_bin, &cases, fuel).await {
            Ok(report) => {
                print!("{}", format_three_way_report(&label, &report));
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[{label}] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::ErrorFree | Suite::All) {
        let cases = generate_error_free_cases(args.seed, args.count);
        let label = format!("error-free(seed={},n={})", args.seed, args.count);
        match run_three_way_suite(&args.api_bin, &cases, fuel).await {
            Ok(report) => {
                print!("{}", format_three_way_report(&label, &report));
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[{label}] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::OptDiff | Suite::All) {
        let mut cases = boundary_cases();
        cases.extend(generate_fuzz_cases(args.seed, args.count));
        cases.extend(generate_chaos_cases(args.seed, args.count));
        match run_opt_diff_suite(&cases).await {
            Ok(report) => {
                print!("{}", format_opt_diff_report("opt-diff", &report));
                if !report.findings.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[opt-diff] error: {err}");
                had_failure = true;
            }
        }
    }

    if args.suite == Suite::Probes {
        let cases = targeted_optimizer_bug_probes();
        match run_opt_diff_suite(&cases).await {
            Ok(report) => {
                print!("{}", format_opt_diff_report("probes", &report));
                if !report.findings.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[probes] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Falsify | Suite::All) {
        let mut cases = boundary_cases();
        cases.extend(generate_fuzz_cases(args.seed, args.count.min(100)));
        cases.extend(generate_error_free_cases(args.seed, args.count.min(50)));
        match run_rule_falsify_suite(&args.api_bin, &cases).await {
            Ok(report) => {
                print!("{}", format_rule_falsify_report("falsify", &report));
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[falsify] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Validate | Suite::All) {
        let mut cases = boundary_cases();
        cases.extend(generate_fuzz_cases(args.seed, args.count.min(50)));
        match run_builtin_validator_suite(&args.api_bin, &cases, fuel).await {
            Ok(report) => {
                println!(
                    "[validate] total={} planned={} plan_skipped={} validated={} unsupported_skipped={} equal={} unknown={} errors={}",
                    report.total,
                    report.planned,
                    report.plan_skipped,
                    report.validated,
                    report.unsupported_skipped,
                    report.equal,
                    report.unknown,
                    report.errors.len()
                );
                for err in &report.errors {
                    eprintln!("  ERR {err}");
                }
                if !report.errors.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[validate] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Tpch | Suite::All) {
        match run_tpch_full_suite(&args.api_bin, fuel).await {
            Ok(report) => {
                print!("{}", format_tpch_full_report(&report));
                if !report.sqlemma_failures.is_empty() || !report.opt_diff_findings.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[tpch] error: {err}");
                had_failure = true;
            }
        }
    }

    if matches!(args.suite, Suite::Slt | Suite::All) {
        match run_slt_smoke_suite(&args.api_bin, fuel, args.slt_max_per_file).await {
            Ok(report) => {
                print!("{}", format_slt_report(&report));
                if !report.sqlemma_failures.is_empty() || !report.opt_diff_findings.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[slt] error: {err}");
                had_failure = true;
            }
        }
    }

    if had_failure {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
