//! `conformance falsify` (`SPEC.md` §9.4): every query record `check` would evaluate is sent to
//! the runner as a `falsify` request instead, which checks every registered rule and law probe
//! at every node of the query's plan (`Runner/Falsify.lean`). The statement pass, the replay
//! and the schedule are `check`'s; only what is done with each query job differs ([`Falsify`]).
//!
//! The run fails on any violation, any fail other than a timeout, and any file error. A timeout
//! and a comparison skipped by the row limit are counted and reported, not failures: neither is
//! evidence against a rule.

use std::fmt::Write as _;

use crate::cursor::{Cursor, CursorError};
use crate::file::{FileResult, QueryJob, QueryMode};
use crate::raw::{Change, FalsifyReport, Outcome, ProbeTally, Value, Violation};
use crate::runner::Engine;
use crate::status::{FailKind, Status};

/// The default bound on the intermediate row count of either side of a comparison. Chosen so
/// that the smoke set falsifies in a few minutes (`SPEC.md` §9.4); `falsify --falsify-rows`
/// changes it.
pub const DEFAULT_FALSIFY_ROWS: u64 = 100_000;

/// A violation found on a query record of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub line: u32,
    pub sql: String,
    pub violation: Violation,
}

/// What falsification found over some query records.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Falsified {
    /// Query records the runner falsified.
    pub queries: u64,
    /// Per probe, in the runner's registry order.
    pub probes: Vec<ProbeTally>,
    /// The violations the runner listed, by record line. The runner lists a few per query and
    /// counts every one in `probes`.
    pub violations: Vec<Found>,
}

/// Adds `tally` into the tally of the same probe in `into`, or appends it.
fn merge_tally(into: &mut Vec<ProbeTally>, tally: &ProbeTally) {
    match into.iter_mut().find(|t| t.name == tally.name) {
        Some(t) => {
            t.checked += tally.checked;
            t.skipped += tally.skipped;
            t.violated += tally.violated;
        }
        None => into.push(tally.clone()),
    }
}

impl Falsified {
    /// Counts the report of the query record at `line`.
    pub fn add(&mut self, line: u32, sql: &str, report: FalsifyReport) {
        self.queries += 1;
        for tally in &report.probes {
            merge_tally(&mut self.probes, tally);
        }
        // Kept in line order, whatever order the records finish in.
        let at = self.violations.partition_point(|f| f.line <= line);
        let found = report.violations.into_iter().map(|violation| Found {
            line,
            sql: sql.to_owned(),
            violation,
        });
        self.violations.splice(at..at, found);
    }
}

/// `falsify`: send each query as a `falsify` request, with `max_rows` as the bound on either
/// side of a comparison.
pub struct Falsify {
    pub max_rows: u64,
}

impl QueryMode for Falsify {
    type Outcome = Result<FalsifyReport, CursorError>;

    fn run<E: Engine>(
        &self,
        cursor: &mut Cursor<E>,
        file: usize,
        log: &[Change],
        job: &QueryJob,
    ) -> Self::Outcome {
        cursor.falsify(file, job.log(log), &job.query, self.max_rows)
    }

    /// A report is counted into the file's falsification; a request that did not succeed takes
    /// the status `check` would give it (`unsupported`, or a fail).
    fn tally(&self, result: &mut FileResult, job: &QueryJob, outcome: Self::Outcome) {
        let record = &job.record;
        match outcome {
            Ok(report) => result.falsified.add(job.line, &record.sql, report),
            Err(e) => result.tally(job.line, &record.sql, &record.expected, Status::from(e)),
        }
    }
}

/// Whether a falsification run passed: no violation, no fail but timeouts, no file error.
pub fn passed(results: &[(String, FileResult)]) -> bool {
    results.iter().all(|(_, r)| {
        r.error.is_none()
            && r.fails.iter().all(|f| f.kind == FailKind::Timeout)
            && r.falsified.probes.iter().all(|t| t.violated == 0)
    })
}

/// A value as the report shows it.
fn show_value(value: &Value) -> String {
    match value {
        Value::Null => "NULL".to_owned(),
        Value::Bool(b) => b.to_string(),
        Value::Int(n) => n.to_string(),
        Value::Text(s) => format!("'{s}'"),
    }
}

/// One side of a violation as the report shows it.
fn show_outcome(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Error(()) => "error".to_owned(),
        Outcome::Rows { count, sample } => {
            let rows: Vec<String> = sample
                .iter()
                .map(|row| {
                    let values: Vec<String> = row.iter().map(show_value).collect();
                    format!("({})", values.join(", "))
                })
                .collect();
            if rows.is_empty() {
                format!("{count} rows")
            } else {
                format!(
                    "{count} rows; rows the other side lacks: {}",
                    rows.join(" ")
                )
            }
        }
    }
}

/// The table of every probe, with totals. A probe that never fired stays visible with zero
/// counts, since that means these files did not falsify it.
fn render_table(out: &mut String, probes: &[ProbeTally]) {
    let width = probes
        .iter()
        .map(|t| t.name.len())
        .chain([5])
        .max()
        .unwrap_or(5);
    let _ = writeln!(
        out,
        "\n{:<width$}  {:<16}  {:>10}  {:>10}  {:>10}",
        "probe", "relation", "checked", "skipped", "violations"
    );
    let (mut checked, mut skipped, mut violated) = (0, 0, 0);
    for t in probes {
        let _ = writeln!(
            out,
            "{:<width$}  {:<16}  {:>10}  {:>10}  {:>10}",
            t.name,
            t.relation.to_string(),
            t.checked,
            t.skipped,
            t.violated
        );
        checked += t.checked;
        skipped += t.skipped;
        violated += t.violated;
    }
    let _ = writeln!(
        out,
        "{:<width$}  {:<16}  {checked:>10}  {skipped:>10}  {violated:>10}",
        "total", ""
    );
    if probes.iter().any(|t| t.checked == 0) {
        let _ = writeln!(
            out,
            "a probe with 0 checked is not falsified by these files; its evidence is the \
             hand-written tests"
        );
    }
}

/// The report of a falsification run: totals, a table of every probe, every violation listed,
/// every fail and every file error.
pub fn render(results: &[(String, FileResult)]) -> String {
    let mut queries = 0;
    let mut probes: Vec<ProbeTally> = Vec::new();
    let mut unsupported = 0;
    let mut resource_limit = 0;
    let mut violations = Vec::new();
    let mut fails = Vec::new();
    let mut errors = Vec::new();
    for (file, result) in results {
        queries += result.falsified.queries;
        for tally in &result.falsified.probes {
            merge_tally(&mut probes, tally);
        }
        unsupported += result.unsupported.values().sum::<u64>();
        resource_limit += result.resource_limit;
        violations.extend(result.falsified.violations.iter().map(|v| (file, v)));
        fails.extend(result.fails.iter().map(|f| (file, f)));
        errors.extend(result.error.iter().map(|e| (file, e)));
    }
    let timeouts = fails
        .iter()
        .filter(|(_, f)| f.kind == FailKind::Timeout)
        .count();
    let mut out = String::new();
    let _ = writeln!(out, "files                {}", results.len());
    let _ = writeln!(out, "queries falsified    {queries}");
    let _ = writeln!(out, "unsupported          {unsupported}");
    let _ = writeln!(out, "resource limit       {resource_limit}");
    let _ = writeln!(
        out,
        "fail                 {} (timeout: {timeouts}, other: {})",
        fails.len(),
        fails.len() - timeouts
    );
    let _ = writeln!(out, "file errors          {}", errors.len());
    render_table(&mut out, &probes);
    if !errors.is_empty() {
        let _ = writeln!(out, "\nfile errors:");
    }
    for (file, error) in errors {
        let _ = writeln!(out, "{file}: {error}");
    }
    if !violations.is_empty() {
        let _ = writeln!(out, "\nviolations (at most a few per query are listed):");
    }
    for (file, found) in violations {
        let v = &found.violation;
        let _ = writeln!(
            out,
            "{file}:{}: {} ({}) at node {}",
            found.line, v.probe, v.relation, v.node
        );
        let _ = writeln!(
            out,
            "  sql:       {}",
            found.sql.replace('\n', "\n             ")
        );
        let _ = writeln!(out, "  original:  {}", show_outcome(&v.original));
        let _ = writeln!(out, "  rewritten: {}", show_outcome(&v.rewritten));
    }
    if !fails.is_empty() {
        let _ = writeln!(out, "\nfails:");
    }
    for (file, f) in fails {
        let _ = writeln!(out, "{file}:{}: {}", f.line, f.reason);
        let _ = writeln!(out, "  sql:      {}", f.sql.replace('\n', "\n            "));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exclusions::Exclusions;
    use crate::schedule::{Options, run_files};
    use crate::suite::parse;
    use crate::testing::Fake;

    fn falsify(files: &[(&str, &str)]) -> Vec<(String, FileResult)> {
        let names: Vec<String> = files.iter().map(|(n, _)| (*n).to_owned()).collect();
        let read = |name: &str| {
            let text = files.iter().find(|(n, _)| *n == name).map(|(_, t)| *t);
            parse(text.unwrap_or_default())
        };
        let options = Options {
            jobs: 3,
            queries_per_unit: 1,
            progress: &|_| {},
        };
        let mode = Falsify { max_rows: 10 };
        let results = run_files(
            &names,
            &Exclusions::new(),
            read,
            Fake::default,
            &mode,
            &options,
        );
        names.into_iter().zip(results.unwrap()).collect()
    }

    const TABLES: &str = "statement ok\nCREATE TABLE t(a INTEGER)\n\n\
                          statement ok\nCREATE TABLE wrong(a INTEGER)\n\n\
                          statement ok\nCREATE TABLE slow(a INTEGER)\n\n";

    #[test]
    fn every_query_check_would_run_is_falsified_and_counted() {
        let text = format!(
            "{TABLES}query I nosort\nSELECT a FROM t\n----\n\n\
             query I nosort\nSELECT a FROM wrong\n----\n\n\
             query I nosort\nSELECT a FROM slow\n----\n\n\
             query I nosort\nSELECT a FROM nope\n----\n\n\
             skipif postgresql\nquery I nosort\nSELECT a FROM wrong\n----\n"
        );
        let results = falsify(&[("a.test", &text)]);
        let [(_, result)] = results.as_slice() else {
            panic!("one file")
        };
        assert_eq!(result.falsified.queries, 2, "{result:?}");
        assert_eq!(
            result
                .falsified
                .probes
                .iter()
                .map(|t| (t.name.as_str(), t.checked, t.skipped, t.violated))
                .collect::<Vec<_>>(),
            [("never", 0, 0, 0), ("fires", 2, 0, 1)]
        );
        let found: Vec<_> = result
            .falsified
            .violations
            .iter()
            .map(|f| (f.line, f.sql.as_str(), f.violation.node))
            .collect();
        assert_eq!(found, [(14, "SELECT a FROM wrong", 1)]);
        // The query on `nope` fails in the front end, before the runner, as under `check`; the
        // timeout is a fail of its own kind, and does not fail the run.
        let fails: Vec<_> = result.fails.iter().map(|f| (f.line, f.kind)).collect();
        assert_eq!(
            fails,
            [(18, FailKind::Timeout), (22, FailKind::Other)],
            "{result:?}"
        );
        assert!(!passed(&results));
    }

    #[test]
    fn a_clean_run_passes_and_shows_every_probe_even_unexercised_ones() {
        let text = format!("{TABLES}query I nosort\nSELECT a FROM t\n----\n\n");
        let results = falsify(&[("a.test", &text), ("b.test", &text)]);
        assert!(passed(&results));
        let report = render(&results);
        assert!(report.contains("queries falsified    2\n"), "{report}");
        assert!(
            report.contains("never  equiv                      0           0           0\n"),
            "{report}"
        );
        assert!(
            report.contains("fires  refinesRemoveErr           2           0           0\n"),
            "{report}"
        );
        assert!(report.contains("a probe with 0 checked"), "{report}");
    }

    #[test]
    fn violations_are_reported_with_their_record_and_both_outcomes() {
        let text = format!("{TABLES}query I nosort\nSELECT a\n  FROM wrong\n----\n\n");
        let results = falsify(&[("a.test", &text)]);
        let report = render(&results);
        assert!(
            report.contains(
                "a.test:10: fires (refinesRemoveErr) at node 1\n  sql:       SELECT a\n               FROM wrong\n  original:  1 rows; rows the other side lacks: (1)\n  rewritten: error\n"
            ),
            "{report}"
        );
        assert!(!passed(&results));
    }

    #[test]
    fn a_timeout_alone_does_not_fail_the_run() {
        let text = format!("{TABLES}query I nosort\nSELECT a FROM slow\n----\n\n");
        let results = falsify(&[("a.test", &text)]);
        assert!(passed(&results));
        assert!(
            render(&results).contains("fail                 1 (timeout: 1, other: 0)\n"),
            "{}",
            render(&results)
        );
    }
}
