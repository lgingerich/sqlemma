//! CLI runner for `sqlemma-datafusion` differential, rewrite, translation-validator, TPC-H,
//! and fuzz suites.

use std::path::PathBuf;
use std::process::ExitCode;

use sqlemma_datafusion::fuzz::{
    boundary_cases, format_three_way_report, generate_fuzz_cases, run_builtin_validator_suite,
    run_three_way_suite, run_tpch_smoke_suite,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Suite {
    Boundary,
    Fuzz,
    Validate,
    Tpch,
    All,
}

struct CliArgs {
    seed: u64,
    count: usize,
    suite: Suite,
    api_bin: PathBuf,
}

fn default_api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

fn parse_args() -> Result<CliArgs, String> {
    let mut seed = 42_u64;
    let mut count = 200_usize;
    let mut suite = Suite::All;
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
            "--suite" => {
                let val = iter
                    .next()
                    .ok_or_else(|| "--suite requires boundary|fuzz|validate|tpch|all".to_owned())?;
                suite = match val.as_str() {
                    "boundary" => Suite::Boundary,
                    "fuzz" => Suite::Fuzz,
                    "validate" => Suite::Validate,
                    "tpch" => Suite::Tpch,
                    "all" => Suite::All,
                    other => {
                        return Err(format!(
                            "unknown --suite `{other}` (expected boundary|fuzz|validate|tpch|all)"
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
                    "Usage: df_fuzz [--seed <u64>] [--count <usize>] [--suite boundary|fuzz|validate|tpch|all] [--api-bin <path>]"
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
        api_bin,
    })
}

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
        match run_tpch_smoke_suite(&args.api_bin, fuel).await {
            Ok(report) => {
                println!(
                    "[tpch] queries={} failures={}",
                    report.queries.len(),
                    report.failures.len()
                );
                for q in &report.queries {
                    println!("  {} rows={} trace_len={}", q.name, q.rows, q.trace_len);
                }
                for f in &report.failures {
                    eprintln!("  FAIL [{}] {} | {}", f.check, f.case_name, f.detail);
                }
                if !report.failures.is_empty() {
                    had_failure = true;
                }
            }
            Err(err) => {
                eprintln!("[tpch] error: {err}");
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
