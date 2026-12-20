//! `conformance falsify` (`SPEC.md` §9.4): every query record `check` would evaluate is sent to
//! the runner as a `falsify` request instead, which checks every registered rule and law probe
//! at every node of the query's plan (`Runner/Falsify/`). The statement pass, the replay and
//! the schedule are `check`'s; only what is done with each query job differs ([`Falsify`]).
//!
//! The run fails on any violation, any fail other than a timeout, and any file error. A timeout
//! and a comparison skipped by the row limit are counted and reported, not failures: neither is
//! evidence against a rule.

use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use serde::{Deserialize, Serialize};
use thiserror::Error;

use super::cursor::CursorError;
use super::file::QueryJob;
use super::report::{FailKind, FileResult, FileRun, Status, Summary};
use super::schedule::QueryMode;
use crate::diff::postgres::{DiffCase, PreparedCase, prepare_case};
use crate::protocol::{FalsifyReport, Outcome, ProbeTally, Value, Violation};
use crate::runner::{Engine, EngineError};

/// The default bound on the intermediate row count of either side of a comparison. Chosen so
/// that the smoke set falsifies in a few minutes (`SPEC.md` §9.4); `falsify --falsify-rows`
/// changes it.
pub const DEFAULT_FALSIFY_ROWS: u64 = 100_000;

/// A violation found on a query record of a file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Found {
    pub line: u32,
    pub sql: String,
    pub violation: Violation,
}

/// What falsification found over some query records.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Falsified {
    /// Query records the runner falsified.
    pub queries: u64,
    /// Per `(probe, relation)` pair, in the runner's registry order.
    pub probes: Vec<ProbeTally>,
    /// The violations the runner listed, by record line. The runner lists a few per query and
    /// counts every one in `probes`.
    pub violations: Vec<Found>,
}

/// Adds `tally` into the tally of the same `(probe, relation)` pair in `into`, or appends it.
fn merge_tally(into: &mut Vec<ProbeTally>, tally: &ProbeTally) {
    match into
        .iter_mut()
        .find(|t| t.name == tally.name && t.relation == tally.relation)
    {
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
/// side of a comparison, running every probe or, if `probes` names some, only those.
pub struct Falsify {
    pub max_rows: u64,
    pub probes: Option<Vec<String>>,
}

impl QueryMode for Falsify {
    type Found = Falsified;
    type Answer = FalsifyReport;

    fn ask<E: Engine>(&self, engine: &mut E, job: &QueryJob) -> Result<FalsifyReport, EngineError> {
        engine.falsify(&job.query, self.max_rows, self.probes.as_deref())
    }

    /// A report is counted into the file's falsification; a request that did not succeed takes
    /// the status `check` would give it (`unsupported`, or a fail).
    fn tally(
        &self,
        result: &mut FileResult,
        found: &mut Falsified,
        job: &QueryJob,
        answer: Result<FalsifyReport, CursorError>,
    ) {
        let record = &job.record;
        match answer {
            Ok(report) => found.add(job.line, &record.sql, report),
            Err(e) => result.tally(job.line, &record.sql, &record.expected, Status::from(e)),
        }
    }
}

/// Why `--probes` was refused.
#[derive(Debug, Error, PartialEq, Eq)]
pub enum ProbeFilterError {
    #[error("--probes names no pattern; the probes are: {}", .valid.join(", "))]
    Empty { valid: Vec<String> },
    #[error("--probes pattern `{pattern}` matches no probe; the probes are: {}", .valid.join(", "))]
    NoMatch { pattern: String, valid: Vec<String> },
}

/// Whether `name` matches `pattern`, where `*` matches any run of characters and `?` any one
/// character; every other character matches itself.
fn glob_matches(pattern: &[char], name: &[char]) -> bool {
    match pattern {
        [] => name.is_empty(),
        ['*', rest @ ..] => {
            (0..=name.len()).any(|k| name.get(k..).is_some_and(|n| glob_matches(rest, n)))
        }
        ['?', rest @ ..] => matches!(name, [_, n @ ..] if glob_matches(rest, n)),
        [c, rest @ ..] => matches!(name, [d, n @ ..] if c == d && glob_matches(rest, n)),
    }
}

/// The probes `patterns` selects from `names`, the runner's registry (`--probes`): a
/// comma-separated list of names or globs (`*`, `?`), each of which must match some probe. A
/// pattern is matched against the whole name, so `decorrelate` selects only that probe, and
/// `decorrelate*` also `decorrelate@lhs`. The result keeps registry order.
pub fn select_probes(patterns: &str, names: &[String]) -> Result<Vec<String>, ProbeFilterError> {
    let valid = || names.to_vec();
    let patterns: Vec<Vec<char>> = patterns
        .split(',')
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(|p| p.chars().collect())
        .collect();
    if patterns.is_empty() {
        return Err(ProbeFilterError::Empty { valid: valid() });
    }
    let names_chars: Vec<Vec<char>> = names.iter().map(|n| n.chars().collect()).collect();
    if let Some(pattern) = patterns
        .iter()
        .find(|p| !names_chars.iter().any(|n| glob_matches(p, n)))
    {
        return Err(ProbeFilterError::NoMatch {
            pattern: pattern.iter().collect(),
            valid: valid(),
        });
    }
    Ok(names
        .iter()
        .zip(&names_chars)
        .filter(|(_, n)| patterns.iter().any(|p| glob_matches(p, n)))
        .map(|(name, _)| name.clone())
        .collect())
}

/// Whether a falsification run passed: no violation, no fail other than timeouts, no file error,
/// and not a vacuous all-timeout run (if any query timed out, at least one query must have been
/// falsified).
pub fn passed(runs: &[FileRun<Falsified>]) -> bool {
    let summary = Summary::of(runs);
    let queries: u64 = runs.iter().map(|r| r.found.queries).sum();
    let timeouts = summary.fails_of(FailKind::Timeout);
    summary.errors.is_empty()
        && summary.fails_of(FailKind::Other) == 0
        && !(timeouts > 0 && queries == 0)
        && runs
            .iter()
            .all(|r| r.found.probes.iter().all(|t| t.violated == 0))
}

/// A value as the report shows it.
fn show_value(value: &Value) -> String {
    match value {
        Value::Null => "NULL".to_owned(),
        Value::Bool(b) => b.to_string(),
        Value::Int(n) => n.to_string(),
        Value::Text(s) => format!("'{s}'"),
        Value::Float4(bits) => format!("{}", f32::from_bits(bits.float4)),
        Value::Real(bits) => format!("{}", f64::from_bits(bits.real)),
        Value::Numeric(n) => n.numeric.clone(),
        Value::Date(d) => format!("DATE '{}'", d.date),
        Value::Time(t) => format!("TIME '{}'", t.time),
        Value::Timestamp(ts) => format!("TIMESTAMP '{}'", ts.timestamp),
        Value::Timestamptz(tz) => format!("TIMESTAMPTZ '{}'", tz.timestamptz),
        Value::Interval(iv) => format!(
            "INTERVAL '{}m {}d {}us'",
            iv.interval.months, iv.interval.days, iv.interval.usec
        ),
    }
}

/// One side of a violation as the report shows it.
fn show_outcome(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Error(()) => "error".to_owned(),
        Outcome::OutOfFuel(()) => "outOfFuel".to_owned(),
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

/// What a filtered run (`--probes`) covers, as its report states it: `selected` of the
/// registry's `of` probes.
pub fn scope_line(selected: &[String], of: usize) -> String {
    format!(
        "probes               ONLY {} of {of}, selected by --probes: {}\n\
         this run is not a full falsification: the other probes were not evaluated\n",
        selected.len(),
        selected.join(", ")
    )
}

/// The report of a falsification run: totals, a table of every probe, every file error, every
/// violation listed, and every fail.
pub fn render(runs: &[FileRun<Falsified>]) -> String {
    let mut queries = 0;
    let mut probes: Vec<ProbeTally> = Vec::new();
    let mut violations = Vec::new();
    for FileRun { file, found, .. } in runs {
        queries += found.queries;
        for tally in &found.probes {
            merge_tally(&mut probes, tally);
        }
        violations.extend(found.violations.iter().map(|v| (file, v)));
    }
    let summary = Summary::of(runs);
    let mut out = String::new();
    summary.write_totals(&mut out, &[("queries falsified", queries)]);
    render_table(&mut out, &probes);
    summary.write_file_errors(&mut out);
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
    // A fail here is a request the runner did not answer; the record's expected rows say
    // nothing about it.
    summary.write_fails(&mut out, false);
    if queries == 0 && summary.fails_of(FailKind::Timeout) > 0 {
        let _ = writeln!(
            out,
            "\nall attempted queries timed out; no queries were falsified"
        );
    }
    out
}

/// A violation found on a fuzz [`DiffCase`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuzzViolation {
    pub case_name: String,
    pub sql: String,
    pub violation: Violation,
}

/// A non-timeout failure on a fuzz [`DiffCase`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuzzFailure {
    pub case_name: String,
    pub sql: String,
    pub reason: String,
}

/// Aggregate result of running `conformance falsify --fuzz`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuzzReport {
    /// Total cases scheduled.
    pub cases: usize,
    /// Cases whose query was falsified by the runner.
    pub falsified: u64,
    /// Cases skipped (`unsupported`, resource limit, or setup runtime error).
    pub skipped: u64,
    /// Cases that timed out in the runner (counted, not a failure).
    pub timeouts: u64,
    /// Per `(probe, relation)` pair, in the runner's registry order.
    pub probes: Vec<ProbeTally>,
    /// Violations reported by the runner.
    pub violations: Vec<FuzzViolation>,
    /// Non-timeout failures (parse/plan `Fail`, runner `Fail`, transport error).
    pub failures: Vec<FuzzFailure>,
}

enum FuzzCaseOutcome {
    Falsified(FalsifyReport),
    Skipped,
    Timeout,
    Failed(String),
}

fn classify_setup_error(err: &EngineError) -> FuzzCaseOutcome {
    match err {
        EngineError::Timeout => FuzzCaseOutcome::Timeout,
        EngineError::Unsupported(_) | EngineError::TooLarge | EngineError::RuntimeError => {
            FuzzCaseOutcome::Skipped
        }
        EngineError::Fail(_)
        | EngineError::Crashed(_)
        | EngineError::Malformed(_)
        | EngineError::Spawn(_) => FuzzCaseOutcome::Failed(err.to_string()),
    }
}

fn run_one_fuzz_case<E: Engine>(
    engine: &mut E,
    case: &DiffCase,
    max_rows: u64,
    probes: Option<&[String]>,
) -> FuzzCaseOutcome {
    let query = match prepare_case(engine, case) {
        PreparedCase::Ready { query, .. } => query,
        PreparedCase::Unsupported(_) | PreparedCase::SetupRuntimeError(_) => {
            return FuzzCaseOutcome::Skipped;
        }
        PreparedCase::Error(msg) => return FuzzCaseOutcome::Failed(msg),
        PreparedCase::EngineErr(err) => return classify_setup_error(&err),
    };
    match engine.falsify(&query, max_rows, probes) {
        Ok(report) => FuzzCaseOutcome::Falsified(report),
        Err(EngineError::Timeout) => FuzzCaseOutcome::Timeout,
        Err(EngineError::Unsupported(_) | EngineError::TooLarge) => FuzzCaseOutcome::Skipped,
        Err(
            err @ (EngineError::RuntimeError
            | EngineError::Fail(_)
            | EngineError::Crashed(_)
            | EngineError::Malformed(_)
            | EngineError::Spawn(_)),
        ) => FuzzCaseOutcome::Failed(err.to_string()),
    }
}

/// Falsify `cases` across `jobs` parallel worker threads, returning a deterministic [`FuzzReport`].
pub fn run_fuzz_cases<E, F>(
    cases: &[DiffCase],
    jobs: usize,
    max_rows: u64,
    probes: Option<&[String]>,
    make_engine: F,
) -> FuzzReport
where
    E: Engine,
    F: Fn() -> E + Sync,
{
    let workers = jobs.max(1).min(cases.len().max(1));
    let next = AtomicUsize::new(0);
    let mut indexed: Vec<(usize, FuzzCaseOutcome)> = Vec::with_capacity(cases.len());
    let mut worker_panics = 0usize;

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let next_ref = &next;
            let make_ref = &make_engine;
            handles.push(scope.spawn(move || {
                let mut engine = make_ref();
                let mut local = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    let Some(case) = cases.get(idx) else {
                        break;
                    };
                    let outcome = run_one_fuzz_case(&mut engine, case, max_rows, probes);
                    local.push((idx, outcome));
                }
                local
            }));
        }
        for handle in handles {
            match handle.join() {
                Ok(local) => indexed.extend(local),
                Err(_) => worker_panics += 1,
            }
        }
    });

    indexed.sort_by_key(|(idx, _)| *idx);
    let mut report = FuzzReport {
        cases: cases.len(),
        ..FuzzReport::default()
    };
    for _ in 0..worker_panics {
        report.failures.push(FuzzFailure {
            case_name: "<worker panic>".to_owned(),
            sql: String::new(),
            reason: "worker thread panicked".to_owned(),
        });
    }
    for (idx, outcome) in indexed {
        let Some(case) = cases.get(idx) else {
            continue;
        };
        match outcome {
            FuzzCaseOutcome::Falsified(r) => {
                report.falsified += 1;
                for tally in &r.probes {
                    merge_tally(&mut report.probes, tally);
                }
                for violation in r.violations {
                    report.violations.push(FuzzViolation {
                        case_name: case.name.clone(),
                        sql: case.query.clone(),
                        violation,
                    });
                }
            }
            FuzzCaseOutcome::Skipped => report.skipped += 1,
            FuzzCaseOutcome::Timeout => report.timeouts += 1,
            FuzzCaseOutcome::Failed(reason) => report.failures.push(FuzzFailure {
                case_name: case.name.clone(),
                sql: case.query.clone(),
                reason,
            }),
        }
    }
    report
}

/// Whether a fuzz falsification run passed: no violation, no non-timeout failure, and not a
/// vacuous all-timeout run (if any case timed out, at least one query must have been falsified).
pub fn fuzz_passed(report: &FuzzReport) -> bool {
    report.failures.is_empty()
        && report.violations.is_empty()
        && !(report.timeouts > 0 && report.falsified == 0)
        && report.probes.iter().all(|t| t.violated == 0)
}

/// Render a [`FuzzReport`]: summary counts, per-probe table, zero-coverage probes, violations,
/// and non-timeout failures.
pub fn render_fuzz(report: &FuzzReport) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "cases                {}", report.cases);
    let _ = writeln!(out, "queries falsified    {}", report.falsified);
    let _ = writeln!(out, "skipped              {}", report.skipped);
    let _ = writeln!(out, "timeouts             {}", report.timeouts);
    let _ = writeln!(out, "failures             {}", report.failures.len());
    let _ = writeln!(out, "violations           {}", report.violations.len());
    render_table(&mut out, &report.probes);

    let zero_probes: Vec<String> = report
        .probes
        .iter()
        .filter(|t| t.checked == 0)
        .map(|t| format!("{} ({})", t.name, t.relation))
        .collect();
    let _ = writeln!(out, "\nzero-coverage probes {}", zero_probes.len());
    if !zero_probes.is_empty() {
        let _ = writeln!(out, "  {}", zero_probes.join(", "));
    }

    if !report.violations.is_empty() {
        let _ = writeln!(out, "\nviolations:");
        for found in &report.violations {
            let v = &found.violation;
            let _ = writeln!(
                out,
                "{}: {} ({}) at node {}",
                found.case_name, v.probe, v.relation, v.node
            );
            let _ = writeln!(
                out,
                "  sql:       {}",
                found.sql.replace('\n', "\n             ")
            );
            let _ = writeln!(out, "  original:  {}", show_outcome(&v.original));
            let _ = writeln!(out, "  rewritten: {}", show_outcome(&v.rewritten));
        }
    }

    if !report.failures.is_empty() {
        let _ = writeln!(out, "\nfailures:");
        for fail in &report.failures {
            let _ = writeln!(out, "{}: {}", fail.case_name, fail.reason);
            let _ = writeln!(
                out,
                "  sql:       {}",
                fail.sql.replace('\n', "\n             ")
            );
        }
    }
    if report.falsified == 0 && report.timeouts > 0 {
        let _ = writeln!(
            out,
            "\nall attempted queries timed out; no queries were falsified"
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::super::checkpoint::{FORMAT, Fingerprint, Results};
    use super::super::config::Exclusions;
    use super::super::schedule::{FileState, Observer, Options, Quiet, run_files};
    use super::super::suite::parse;
    use super::super::testing::{Counting, FAKE_PROBES, Fake};
    use super::*;
    use crate::protocol::Relation;

    fn falsify_with(
        files: &[(&str, &str)],
        probes: Option<Vec<String>>,
    ) -> Vec<FileRun<Falsified>> {
        let names: Vec<String> = files.iter().map(|(n, _)| (*n).to_owned()).collect();
        let read = |name: &str| {
            let text = files.iter().find(|(n, _)| *n == name).map(|(_, t)| *t);
            parse(text.unwrap_or_default())
        };
        let options = Options {
            jobs: 3,
            queries_per_unit: 1,
            every: None,
        };
        let mode = Falsify {
            max_rows: 10,
            probes,
        };
        run_files(
            &names,
            Vec::new(),
            &Exclusions::new(),
            read,
            Fake::default,
            &mode,
            &options,
            &Quiet,
        )
        .unwrap()
        .runs
    }

    fn falsify(files: &[(&str, &str)]) -> Vec<FileRun<Falsified>> {
        falsify_with(files, None)
    }

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| (*n).to_owned()).collect()
    }

    #[test]
    fn probe_patterns_select_by_name_or_glob_and_reject_what_matches_nothing() {
        let registry = names(&[
            "joinComm",
            "decorrelate",
            "decorrelate@lhs",
            "depJoinFilter@lhs",
        ]);
        assert_eq!(
            select_probes("decorrelate", &registry).unwrap(),
            ["decorrelate"]
        );
        assert_eq!(
            select_probes(" depJoin*, decorrelate* ", &registry).unwrap(),
            ["decorrelate", "decorrelate@lhs", "depJoinFilter@lhs"],
            "registry order, whatever the order of the patterns"
        );
        assert_eq!(
            select_probes("join?omm,joinComm", &registry).unwrap(),
            ["joinComm"]
        );
        assert_eq!(select_probes("*", &registry).unwrap(), registry);
        let error = select_probes("joinComm,decorelate", &registry).unwrap_err();
        assert_eq!(
            error,
            ProbeFilterError::NoMatch {
                pattern: "decorelate".into(),
                valid: registry.clone()
            }
        );
        assert!(
            error.to_string().ends_with(
                "the probes are: joinComm, decorrelate, decorrelate@lhs, depJoinFilter@lhs"
            ),
            "{error}"
        );
        assert!(matches!(
            select_probes(" , ", &registry),
            Err(ProbeFilterError::Empty { .. })
        ));
        assert!(
            select_probes("joincomm", &registry).is_err(),
            "names are case-sensitive"
        );
    }

    /// The filter reaches the engine: only the selected probe is reported, and its violation
    /// with it; unselected, the violation is not found at all.
    #[test]
    fn a_filtered_run_reports_only_the_selected_probes() {
        let text = format!("{TABLES}query I nosort\nSELECT a FROM wrong\n----\n\n");
        let all = falsify(&[("a.test", &text)]);
        let tallies = |runs: &[FileRun<Falsified>]| -> Vec<String> {
            runs.iter()
                .flat_map(|r| r.found.probes.iter().map(|t| t.name.clone()))
                .collect()
        };
        assert_eq!(tallies(&all), FAKE_PROBES);
        let fires = falsify_with(&[("a.test", &text)], Some(names(&["fires"])));
        assert_eq!(tallies(&fires), ["fires"]);
        assert!(!passed(&fires));
        let never = falsify_with(&[("a.test", &text)], Some(names(&["never"])));
        assert_eq!(tallies(&never), ["never"]);
        assert!(never.iter().all(|r| r.found.violations.is_empty()));
        assert!(passed(&never));
        let unknown = falsify_with(&[("a.test", &text)], Some(names(&["nope"])));
        let fails: Vec<_> = unknown
            .iter()
            .flat_map(|r| r.result.fails.clone())
            .collect();
        assert_eq!(fails.len(), 1);
        assert_eq!(fails[0].reason, "unknown probe nope");
    }

    const TABLES: &str = "statement ok\nCREATE TABLE t(a INTEGER)\n\n\
                          statement ok\nCREATE TABLE wrong(a INTEGER)\n\n\
                          statement ok\nCREATE TABLE slow(a INTEGER)\n\n";

    #[test]
    fn merge_tally_keeps_distinct_relations_for_the_same_probe_separate() {
        let mut tallies = Vec::new();
        let mk = |relation, checked| ProbeTally {
            name: "filterSplit".into(),
            relation,
            checked,
            skipped: 0,
            violated: 0,
        };
        merge_tally(&mut tallies, &mk(Relation::Equiv, 2));
        merge_tally(&mut tallies, &mk(Relation::RefinesRemoveErr, 3));
        merge_tally(&mut tallies, &mk(Relation::Equiv, 5));
        assert_eq!(
            tallies,
            [mk(Relation::Equiv, 7), mk(Relation::RefinesRemoveErr, 3)]
        );
    }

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
        let [FileRun { result, found, .. }] = results.as_slice() else {
            panic!("one file")
        };
        assert_eq!(found.queries, 2, "{found:?}");
        assert_eq!(
            found
                .probes
                .iter()
                .map(|t| (t.name.as_str(), t.checked, t.skipped, t.violated))
                .collect::<Vec<_>>(),
            [("never", 0, 0, 0), ("fires", 2, 0, 1)]
        );
        let violations: Vec<_> = found
            .violations
            .iter()
            .map(|f| (f.line, f.sql.as_str(), f.violation.node))
            .collect();
        assert_eq!(violations, [(14, "SELECT a FROM wrong", 1)]);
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
    fn run_fuzz_cases_aggregates_probes_violations_timeouts_skips_and_failures() {
        let mk = |name: &str, setup: &[&str], query: &str| DiffCase {
            name: name.to_owned(),
            setup: setup.iter().map(|s| (*s).to_owned()).collect(),
            query: query.to_owned(),
            ordered: false,
            expect_error_free: false,
            params: Vec::new(),
        };
        let cases = vec![
            mk(
                "ok_case",
                &["CREATE TABLE t(a INTEGER)", "INSERT INTO t VALUES (1)"],
                "SELECT a FROM t",
            ),
            mk(
                "violation_case",
                &["CREATE TABLE wrong(a INTEGER)"],
                "SELECT a FROM wrong",
            ),
            mk(
                "timeout_case",
                &["CREATE TABLE slow(a INTEGER)"],
                "SELECT a FROM slow",
            ),
            mk(
                "skip_case",
                &["CREATE TABLE real_t(a INTEGER)"],
                "SELECT a FROM real_t",
            ),
            mk(
                "fail_case",
                &["CREATE TABLE t(a INTEGER)"],
                "SELECT a FROM nope",
            ),
        ];
        let report = run_fuzz_cases(&cases, 2, 100, None, Fake::default);
        assert_eq!(report.cases, 5);
        assert_eq!(report.falsified, 2);
        assert_eq!(report.skipped, 1);
        assert_eq!(report.timeouts, 1);
        assert_eq!(report.failures.len(), 1);
        assert_eq!(report.failures[0].case_name, "fail_case");
        assert_eq!(report.violations.len(), 1);
        assert_eq!(report.violations[0].case_name, "violation_case");
        assert!(!fuzz_passed(&report));
        let rendered = render_fuzz(&report);
        assert!(rendered.contains("queries falsified    2\n"), "{rendered}");
        assert!(rendered.contains("zero-coverage probes 1\n"), "{rendered}");
        assert!(rendered.contains("never (equiv)"), "{rendered}");
        assert!(rendered.contains("violation_case: fires"), "{rendered}");
        assert!(rendered.contains("fail_case:"), "{rendered}");

        // Clean run and partial-timeout run pass; an all-timeout vacuous run fails.
        let clean = run_fuzz_cases(&cases[..1], 2, 100, None, Fake::default);
        assert!(fuzz_passed(&clean));
        let partial_timeout = run_fuzz_cases(
            &[cases[0].clone(), cases[2].clone()],
            2,
            100,
            None,
            Fake::default,
        );
        assert!(fuzz_passed(&partial_timeout));
        let timeout_only = run_fuzz_cases(&cases[2..3], 1, 100, None, Fake::default);
        assert!(!fuzz_passed(&timeout_only));
        assert!(render_fuzz(&timeout_only).contains("all attempted queries timed out"));
    }

    #[test]
    fn run_fuzz_cases_records_worker_panic_as_failure() {
        let cases = vec![DiffCase {
            name: "panic_case".to_owned(),
            setup: vec![],
            query: "SELECT 1".to_owned(),
            ordered: false,
            expect_error_free: false,
            params: Vec::new(),
        }];
        let report = run_fuzz_cases(&cases, 1, 100, None, || -> Fake {
            panic!("simulated worker panic")
        });
        assert!(!fuzz_passed(&report));
        assert_eq!(report.failures.len(), 1);
        assert_eq!(report.failures[0].case_name, "<worker panic>");
        assert_eq!(report.failures[0].reason, "worker thread panicked");
    }

    #[test]
    fn partial_timeout_passes_but_all_timeout_vacuous_run_fails() {
        let partial = format!(
            "{TABLES}query I nosort\nSELECT a FROM t\n----\n\n\
             query I nosort\nSELECT a FROM slow\n----\n\n"
        );
        let partial_results = falsify(&[("a.test", &partial)]);
        assert!(passed(&partial_results));
        assert!(
            render(&partial_results).contains("fail                 1 (timeout: 1, other: 0)\n"),
            "{}",
            render(&partial_results)
        );

        let all_timeout = format!("{TABLES}query I nosort\nSELECT a FROM slow\n----\n\n");
        let timeout_results = falsify(&[("a.test", &all_timeout)]);
        assert!(!passed(&timeout_results));
        assert!(
            render(&timeout_results).contains("all attempted queries timed out"),
            "{}",
            render(&timeout_results)
        );
    }

    /// Appends every state to a results file, and stops once `after` queries were falsified.
    struct Sliced<'r> {
        results: &'r Results<Falsified>,
        answered: &'r AtomicUsize,
        after: usize,
    }

    impl Observer<Falsified> for Sliced<'_> {
        fn stop(&self) -> bool {
            self.answered.load(Ordering::SeqCst) >= self.after
        }
        fn record(&self, state: &FileState<'_, Falsified>) -> Result<(), String> {
            self.results.append(state).map_err(|e| e.to_string())
        }
    }

    /// Files with violations, fails, timeouts, skipped comparisons and an unreadable file.
    fn mixed_corpus() -> Vec<(String, String)> {
        (0..6)
            .map(|i| {
                let mut text = TABLES.to_owned();
                text.push_str("statement ok\nCREATE TABLE huge(a INTEGER)\n\n");
                for j in 0..(i * 3 + 2) {
                    let table = ["t", "wrong", "slow", "huge", "nope", "t", "t"][(i + j) % 7];
                    let _ = write!(text, "query I nosort\nSELECT a FROM {table}\n----\n\n");
                }
                if i == 4 {
                    text = "bogus\n".to_owned();
                }
                (format!("f{i}.test"), text)
            })
            .collect()
    }

    /// A falsification stopped again and again and resumed from its results file each time,
    /// with a truncated line left by a kill on the way, prints the report one uninterrupted
    /// run prints, from the results file alone.
    #[test]
    fn a_resumed_run_reports_what_one_uninterrupted_run_reports() {
        let corpus = mixed_corpus();
        let files: Vec<(&str, &str)> = corpus
            .iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
            .collect();
        let expected = falsify(&files);
        assert!(!passed(&expected));
        let path = std::env::temp_dir().join(format!(
            "sqlemma-conformance-falsify-resume-{}.jsonl",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&path);
        let fingerprint = Fingerprint {
            format: FORMAT,
            protocol: crate::protocol::PROTOCOL_VERSION,
            runner: "r".into(),
            harness: "h".into(),
            registry: "g".into(),
            registry_size: 2,
            probes: None,
            falsify_rows: 10,
            max_rows: None,
            timeout: 20,
            exclusions: "e".into(),
            selection: "s".into(),
            files: corpus.len(),
        };
        let names: Vec<String> = corpus.iter().map(|(n, _)| n.clone()).collect();
        let read = |name: &str| {
            let text = corpus
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t.as_str());
            parse(text.unwrap_or_default())
        };
        let mode = Falsify {
            max_rows: 10,
            probes: None,
        };
        let mut slices = 0;
        let recorded = loop {
            slices += 1;
            assert!(slices < 100, "no progress");
            let results = Results::<Falsified>::open(&path, &fingerprint).unwrap();
            let complete = |n: &String| {
                results
                    .recorded
                    .get(n)
                    .is_some_and(|p| p.progress.complete())
            };
            let todo: Vec<String> = names.iter().filter(|n| !complete(n)).cloned().collect();
            if todo.is_empty() {
                break results.recorded;
            }
            let resume = todo
                .iter()
                .map(|n| results.recorded.get(n).cloned())
                .collect();
            let answered = AtomicUsize::new(0);
            let observer = Sliced {
                results: &results,
                answered: &answered,
                after: 2,
            };
            let options = Options {
                jobs: 2,
                queries_per_unit: 2,
                every: None,
            };
            run_files(
                &todo,
                resume,
                &Exclusions::new(),
                read,
                || Counting(Fake::default(), &answered),
                &mode,
                &options,
                &observer,
            )
            .unwrap();
            drop(results);
            if slices == 2 {
                // A kill while a line was being written.
                let mut text = std::fs::read_to_string(&path).unwrap();
                text.push_str("{\"file\":\"f5.te");
                std::fs::write(&path, text).unwrap();
            }
        };
        assert!(slices > 3, "the run was cut into slices: {slices}");
        let resumed: Vec<FileRun<Falsified>> = recorded
            .into_iter()
            .map(|(file, p)| FileRun {
                file,
                result: p.result,
                found: p.found,
            })
            .collect();
        assert_eq!(resumed, expected);
        assert_eq!(render(&resumed), render(&expected));
        assert_eq!(passed(&resumed), passed(&expected));
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn fuzz_skips_cases_with_setup_runtime_error() {
        struct SetupRuntimeErrEngine;

        impl Engine for SetupRuntimeErrEngine {
            fn reset(&mut self) -> Result<(), EngineError> {
                Ok(())
            }
            fn apply(&mut self, _change: &crate::protocol::Change) -> Result<(), EngineError> {
                Err(EngineError::RuntimeError)
            }
            fn query(
                &mut self,
                _query: &crate::raw::RawQuery,
            ) -> Result<crate::protocol::ResultSet, EngineError> {
                Err(EngineError::Fail(
                    "query should not run when setup raises RuntimeError".into(),
                ))
            }
            fn falsify(
                &mut self,
                _query: &crate::raw::RawQuery,
                _max_rows: u64,
                _probes: Option<&[String]>,
            ) -> Result<FalsifyReport, EngineError> {
                Err(EngineError::Fail(
                    "falsify should not run when setup raises RuntimeError".into(),
                ))
            }
        }

        let mut case = DiffCase::new("setup_err", "SELECT a FROM t");
        case.setup = vec![
            "CREATE TABLE t(a INT)".to_owned(),
            "INSERT INTO t VALUES (1 / 0)".to_owned(),
        ];
        let report = run_fuzz_cases(&[case], 1, 64, None, || SetupRuntimeErrEngine);
        assert_eq!(report.cases, 1);
        assert_eq!(report.skipped, 1);
        assert_eq!(report.falsified, 0);
        assert_eq!(report.failures, Vec::new());
        assert_eq!(report.violations, Vec::new());
    }
}
