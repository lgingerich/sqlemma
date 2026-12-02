//! `conformance check` (`SPEC.md` §9.3): every query is evaluated and its rows compared with its
//! record ([`Check`]), and the run is held against `baseline.toml`.

use crate::compare::compare;
use crate::cursor::CursorError;
use crate::file::QueryJob;
use crate::mode::QueryMode;
use crate::report::Summary;
use crate::result::{FileResult, FileRun};
use crate::runner::{Engine, EngineError};
use crate::status::Status;

/// `check`: evaluate each query and compare it with its record.
pub struct Check;

impl QueryMode for Check {
    type Found = ();
    type Answer = Status;

    fn ask<E: Engine>(&self, engine: &mut E, job: &QueryJob) -> Result<Status, EngineError> {
        let rows = engine.query(&job.query)?;
        Ok(compare(&job.record, job.threshold, &rows))
    }

    /// A request that did not succeed takes the status of its error: `unsupported`, resource
    /// limit, or a fail.
    fn tally(
        &self,
        result: &mut FileResult,
        (): &mut (),
        job: &QueryJob,
        answer: Result<Status, CursorError>,
    ) {
        let status = answer.unwrap_or_else(Status::from);
        result.tally(job.line, &job.record.sql, &job.record.expected, status);
    }
}

/// The report of a check run: totals, the `unsupported` histogram, every excluded record with
/// its reason, every file error, every fail, and every file below its baseline
/// (`regressions`).
pub fn render(runs: &[FileRun<()>], regressions: &[String]) -> String {
    let summary = Summary::of(runs);
    let mut out = String::new();
    summary.write_totals(&mut out, &[("pass", summary.pass)]);
    summary.write_unsupported(&mut out);
    summary.write_excluded(&mut out);
    summary.write_file_errors(&mut out);
    summary.write_fails(&mut out, true);
    if !regressions.is_empty() {
        out.push('\n');
    }
    for regression in regressions {
        out.push_str("below baseline: ");
        out.push_str(regression);
        out.push('\n');
    }
    out
}

/// Whether a check run passed: no fail, no file error, and no file below its baseline.
pub fn passed(runs: &[FileRun<()>], regressions: &[String]) -> bool {
    let summary = Summary::of(runs);
    summary.fails.is_empty() && summary.errors.is_empty() && regressions.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::result::Failure;
    use crate::status::FailKind;

    fn run(result: FileResult) -> Vec<FileRun<()>> {
        vec![FileRun {
            file: "a.test".into(),
            result,
            found: (),
        }]
    }

    #[test]
    fn a_fail_a_file_error_or_a_regression_fails_the_run() {
        let clean = run(FileResult {
            pass: 2,
            ..FileResult::default()
        });
        assert!(passed(&clean, &[]));
        assert!(!passed(&clean, &["a.test: 2 pass, baseline 3".into()]));
        assert!(!passed(&run(FileResult::failed("bad".into())), &[]));
        let failed = run(FileResult {
            fails: vec![Failure {
                line: 3,
                sql: "SELECT 1".into(),
                expected: vec!["1".into()],
                actual: vec!["2".into()],
                kind: FailKind::Timeout,
                reason: "timeout".into(),
            }],
            ..FileResult::default()
        });
        assert!(!passed(&failed, &[]), "a timeout fails a check run");
        let report = render(&failed, &["a.test: 0 pass, baseline 1".into()]);
        for line in [
            "fail                 1 (timeout: 1, other: 0)\n",
            "a.test:3: timeout\n  sql:      SELECT 1\n  expected: 1\n  actual:   2\n",
            "below baseline: a.test: 0 pass, baseline 1\n",
        ] {
            assert!(report.contains(line), "{line:?} in {report}");
        }
    }
}
