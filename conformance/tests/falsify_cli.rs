//! `conformance falsify` end to end, on two small files of the corpus with the built runner:
//! the exit statuses of a finished and an unfinished run, a resumed run's report, and the
//! refusals of a results file of another configuration and of an unknown probe.
//!
//! The runner must be built first (`lake build`); without it these tests fail.

#![cfg(test)]

use std::path::PathBuf;
use std::process::{Command, Output};

const FILES: [&str; 2] = [
    "test/evidence/slt_lang_droptable.test",
    "test/evidence/in1.test",
];

fn falsify(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_conformance"))
        .arg("falsify")
        .args(["--jobs", "2"])
        .args(args)
        .args(FILES)
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// The report without its wall time, which is all that may differ between two runs.
fn report(output: &Output) -> String {
    stdout(output)
        .lines()
        .filter(|l| !l.starts_with("wall time"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn results_path(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "sqlemma-conformance-cli-{}-{name}.jsonl",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&path);
    path
}

/// A run whose budget is spent before it starts exits 3 and says it is not a verdict; the same
/// command without the budget continues it, exits 0 and prints the report of a run with no
/// results file at all; run again, it runs nothing and prints the same.
#[test]
fn an_unfinished_run_exits_3_and_its_continuation_reports_as_one_run() {
    let path = results_path("resume");
    let results = path.to_str().unwrap();
    let plain = falsify(&[]);
    assert_eq!(plain.status.code(), Some(0), "{}", stderr(&plain));
    let stopped = falsify(&["--time-budget", "0s", "--results", results]);
    assert_eq!(stopped.status.code(), Some(3), "{}", stderr(&stopped));
    assert!(
        stdout(&stopped).contains("falsify NOT FINISHED")
            && stdout(&stopped).contains("not a verdict"),
        "{}",
        stdout(&stopped)
    );
    let resumed = falsify(&["--results", results]);
    assert_eq!(resumed.status.code(), Some(0), "{}", stderr(&resumed));
    assert_eq!(report(&resumed), report(&plain));
    let again = falsify(&["--results", results]);
    assert_eq!(again.status.code(), Some(0));
    assert!(
        stderr(&again).contains("2 of 2 files recorded complete"),
        "{}",
        stderr(&again)
    );
    assert_eq!(report(&again), report(&plain));
    let _ = std::fs::remove_file(&path);
}

/// A results file is refused, with the difference named, by a run of other flags or another
/// probe filter, in either direction; an unknown probe is refused with the valid names.
#[test]
fn a_results_file_of_another_configuration_or_an_unknown_probe_is_refused() {
    let path = results_path("mismatch");
    let results = path.to_str().unwrap();
    let first = falsify(&["--results", results]);
    assert_eq!(first.status.code(), Some(0), "{}", stderr(&first));
    let rows = falsify(&["--results", results, "--falsify-rows", "5"]);
    assert_eq!(rows.status.code(), Some(1));
    assert!(
        stderr(&rows).contains("falsifyRows: recorded 100000, this run 5"),
        "{}",
        stderr(&rows)
    );
    let filtered = falsify(&["--results", results, "--probes", "joinComm"]);
    assert_eq!(filtered.status.code(), Some(1));
    assert!(
        stderr(&filtered).contains("probes: recorded null, this run [\"joinComm\"]"),
        "{}",
        stderr(&filtered)
    );
    let unknown = falsify(&["--probes", "joinComm,decorelate"]);
    assert_eq!(unknown.status.code(), Some(1));
    let text = stderr(&unknown);
    assert!(
        text.contains("pattern `decorelate` matches no probe; the probes are: filterSplit,")
            && text.contains("decorrelate@lhs"),
        "{text}"
    );
    let _ = std::fs::remove_file(&path);
}

/// A filtered run reports only its probes and says, first and last, that it covers only them.
#[test]
fn a_filtered_run_says_it_covers_only_its_probes() {
    let output = falsify(&["--probes", "joinComm,decorrelate*"]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    let text = stdout(&output);
    let scope = "probes               ONLY 3 of ";
    assert!(text.starts_with(scope), "{text}");
    assert_eq!(text.matches(scope).count(), 2, "{text}");
    assert!(
        text.contains("selected by --probes: joinComm, decorrelate, decorrelate@lhs"),
        "{text}"
    );
    let table: Vec<&str> = text
        .lines()
        .skip_while(|l| !l.starts_with("probe "))
        .skip(1)
        .take_while(|l| !l.starts_with("total"))
        .map(|l| l.split_whitespace().next().unwrap_or_default())
        .collect();
    assert_eq!(
        table,
        ["joinComm", "decorrelate", "decorrelate@lhs"],
        "{text}"
    );
}
