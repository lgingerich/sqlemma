//! Record statuses, per-file results, and common run reporting (`SPEC.md` §9.3).
//!
//! Each record ends in a [`Status`]; per-file statuses are accumulated in [`FileResult`] (which
//! serializes so `falsify --results` can checkpoint it in `super::checkpoint`); [`Summary`]
//! aggregates [`FileRun`]s across files and formats the sections shared by `check` and `falsify`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use super::cursor::CursorError;
use crate::frontend::Reject;
use crate::runner::EngineError;

// ---------------------------------------------------------------------------
// Record status
// ---------------------------------------------------------------------------

/// Why a record failed, as far as the report counts fails apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum FailKind {
    /// A request outlived the timeout.
    Timeout,
    Other,
}

/// The status of one record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    Pass,
    Unsupported(String),
    /// The runner's deterministic bound on intermediate row counts (`SPEC.md` §9.3, resource
    /// guard). Counted apart from `fail`, and guarded against regressions by `baseline.toml`.
    ResourceLimit,
    /// `actual` is what the harness would have written as the expected lines, if anything.
    Fail {
        kind: FailKind,
        reason: String,
        actual: Vec<String>,
    },
}

impl Status {
    /// A fail of kind [`FailKind::Other`] with nothing to show as the actual result.
    pub fn fail(reason: impl Into<String>) -> Status {
        Status::Fail {
            kind: FailKind::Other,
            reason: reason.into(),
            actual: Vec::new(),
        }
    }

    /// The status of a record of several statements: the first fail, else resource limit, else
    /// the first `unsupported`, else pass. A fail is never hidden behind another status.
    #[must_use]
    pub fn worse(self, other: Status) -> Status {
        match (self, other) {
            (fail @ Status::Fail { .. }, _) | (_, fail @ Status::Fail { .. }) => fail,
            (Status::ResourceLimit, _) | (_, Status::ResourceLimit) => Status::ResourceLimit,
            (unsupported @ Status::Unsupported(_), _)
            | (_, unsupported @ Status::Unsupported(_)) => unsupported,
            (Status::Pass, Status::Pass) => Status::Pass,
        }
    }
}

impl From<Reject> for Status {
    fn from(reject: Reject) -> Status {
        match reject {
            Reject::Unsupported(reason) => Status::Unsupported(reason),
            Reject::Fail(reason) => Status::fail(reason),
        }
    }
}

/// The kind of fail an engine error is.
fn fail_kind(error: &EngineError) -> FailKind {
    match error {
        EngineError::Timeout => FailKind::Timeout,
        EngineError::TooLarge
        | EngineError::Unsupported(_)
        | EngineError::RuntimeError
        | EngineError::Fail(_)
        | EngineError::Crashed(_)
        | EngineError::Malformed(_)
        | EngineError::Spawn(_) => FailKind::Other,
    }
}

impl From<CursorError> for Status {
    /// A request the runner answered `unsupported` or `tooLarge` takes that status. Anything
    /// else is a fail, including a replayed change that the runner accepted once and does not
    /// now.
    fn from(error: CursorError) -> Status {
        match error {
            CursorError::Request(EngineError::Unsupported(reason)) => Status::Unsupported(reason),
            CursorError::Request(EngineError::TooLarge) => Status::ResourceLimit,
            other @ (CursorError::Replay(_) | CursorError::Request(_)) => Status::Fail {
                kind: fail_kind(other.engine_error()),
                reason: other.to_string(),
                actual: Vec::new(),
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Per-file results
// ---------------------------------------------------------------------------

/// A record that failed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Failure {
    pub line: u32,
    pub sql: String,
    pub expected: Vec<String>,
    pub actual: Vec<String>,
    pub kind: FailKind,
    pub reason: String,
}

/// A record listed in `exclusions.toml`, with the reason given there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Excluded {
    pub line: u32,
    pub reason: String,
}

/// The statuses of one file's records.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileResult {
    pub pass: u64,
    /// `unsupported` counts by reason.
    pub unsupported: BTreeMap<String, u64>,
    /// Records stopped by the runner's deterministic intermediate-row guard.
    pub resource_limit: u64,
    /// The excluded records, by line.
    pub excluded: Vec<Excluded>,
    /// The failed records, by line.
    pub fails: Vec<Failure>,
    /// Records skipped for PostgreSQL by `skipif`/`onlyif`.
    pub other_engine: u64,
    /// Why the file could not be run, or not as written; such a file fails the run.
    pub error: Option<String>,
}

impl FileResult {
    /// The result of a file that could not be run.
    pub fn failed(error: String) -> FileResult {
        FileResult {
            error: Some(error),
            ..FileResult::default()
        }
    }

    /// Counts the status of the record at `line`.
    pub fn tally(&mut self, line: u32, sql: &str, expected: &[String], status: Status) {
        match status {
            Status::Pass => self.pass += 1,
            Status::Unsupported(reason) => *self.unsupported.entry(reason).or_default() += 1,
            Status::ResourceLimit => self.resource_limit += 1,
            Status::Fail {
                kind,
                reason,
                actual,
            } => {
                let failure = Failure {
                    line,
                    sql: sql.to_owned(),
                    expected: expected.to_vec(),
                    actual,
                    kind,
                    reason,
                };
                // Kept in line order, whatever order the records finish in.
                let at = self.fails.partition_point(|f| f.line <= line);
                self.fails.insert(at, failure);
            }
        }
    }
}

/// A run's results for one test file: the statuses of its records, and what the run's mode
/// found in its queries beside them (`super::schedule::QueryMode::Found`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileRun<F> {
    /// The file's path relative to the suite root, as `baseline.toml` keys it.
    pub file: String,
    pub result: FileResult,
    pub found: F,
}

// ---------------------------------------------------------------------------
// Run summary & formatting
// ---------------------------------------------------------------------------

/// The statuses of a run's records, totalled over its files, with every exclusion, fail and
/// file error kept with its file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Summary<'a> {
    pub files: usize,
    pub pass: u64,
    /// `unsupported` counts by reason.
    pub unsupported: BTreeMap<&'a str, u64>,
    pub resource_limit: u64,
    pub excluded: Vec<(&'a str, &'a Excluded)>,
    pub other_engine: u64,
    pub fails: Vec<(&'a str, &'a Failure)>,
    pub errors: Vec<(&'a str, &'a str)>,
}

/// The width of a total's label, so that the counts line up.
const LABEL: usize = 21;

impl<'a> Summary<'a> {
    /// The summary of the results of a run's files.
    pub fn of<F>(runs: &'a [FileRun<F>]) -> Summary<'a> {
        let mut summary = Summary {
            files: runs.len(),
            ..Summary::default()
        };
        for FileRun { file, result, .. } in runs {
            let file = file.as_str();
            summary.pass += result.pass;
            for (reason, count) in &result.unsupported {
                *summary.unsupported.entry(reason).or_default() += count;
            }
            summary.resource_limit += result.resource_limit;
            summary
                .excluded
                .extend(result.excluded.iter().map(|e| (file, e)));
            summary.other_engine += result.other_engine;
            summary.fails.extend(result.fails.iter().map(|f| (file, f)));
            summary
                .errors
                .extend(result.error.iter().map(|e| (file, e.as_str())));
        }
        summary
    }

    /// The fails of kind `kind`.
    pub fn fails_of(&self, kind: FailKind) -> usize {
        self.fails.iter().filter(|(_, f)| f.kind == kind).count()
    }

    /// The file count, then `lines`, a mode's own totals, then the totals of every status.
    pub fn write_totals(&self, out: &mut String, lines: &[(&str, u64)]) {
        let _ = writeln!(out, "{:<LABEL$}{}", "files", self.files);
        for (label, count) in lines {
            let _ = writeln!(out, "{label:<LABEL$}{count}");
        }
        let unsupported: u64 = self.unsupported.values().sum();
        let _ = writeln!(out, "{:<LABEL$}{unsupported}", "unsupported");
        let _ = writeln!(out, "{:<LABEL$}{}", "resource limit", self.resource_limit);
        let _ = writeln!(out, "{:<LABEL$}{}", "excluded", self.excluded.len());
        let _ = writeln!(
            out,
            "{:<LABEL$}{} (timeout: {}, other: {})",
            "fail",
            self.fails.len(),
            self.fails_of(FailKind::Timeout),
            self.fails_of(FailKind::Other)
        );
        let _ = writeln!(out, "other engine, skipped: {}", self.other_engine);
        let _ = writeln!(out, "{:<LABEL$}{}", "file errors", self.errors.len());
    }

    /// The `unsupported` histogram, most frequent reason first: the backlog (`SPEC.md` §2).
    pub fn write_unsupported(&self, out: &mut String) {
        let mut by_count: Vec<(&str, u64)> =
            self.unsupported.iter().map(|(r, n)| (*r, *n)).collect();
        by_count.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        let _ = writeln!(out, "\nunsupported by reason:");
        for (reason, n) in by_count {
            let _ = writeln!(out, "{n:>10}  {reason}");
        }
    }

    /// Every excluded record with the reason `exclusions.toml` gives, if any.
    pub fn write_excluded(&self, out: &mut String) {
        if !self.excluded.is_empty() {
            let _ = writeln!(out, "\nexcluded records:");
        }
        for (file, Excluded { line, reason }) in &self.excluded {
            let _ = writeln!(out, "{file}:{line}: {reason}");
        }
    }

    /// Every file that could not be run as written, if any.
    pub fn write_file_errors(&self, out: &mut String) {
        if !self.errors.is_empty() {
            let _ = writeln!(out, "\nfile errors:");
        }
        for (file, error) in &self.errors {
            let _ = writeln!(out, "{file}: {error}");
        }
    }

    /// Every fail, if any, with its SQL and, if `with_results`, the record's expected lines and
    /// the lines the harness would have written.
    pub fn write_fails(&self, out: &mut String, with_results: bool) {
        if !self.fails.is_empty() {
            let _ = writeln!(out, "\nfails:");
        }
        for (file, f) in &self.fails {
            let _ = writeln!(out, "{file}:{}: {}", f.line, f.reason);
            let _ = writeln!(out, "  sql:      {}", f.sql.replace('\n', "\n            "));
            if with_results {
                let _ = writeln!(out, "  expected: {}", f.expected.join("\n            "));
                let _ = writeln!(out, "  actual:   {}", f.actual.join("\n            "));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn engine_errors_keep_their_kind_and_a_failed_replay_is_never_downgraded() {
        let status = |e: CursorError| Status::from(e);
        assert_eq!(
            status(CursorError::Request(EngineError::Unsupported("x".into()))),
            Status::Unsupported("x".into())
        );
        assert_eq!(
            status(CursorError::Request(EngineError::TooLarge)),
            Status::ResourceLimit
        );
        assert_eq!(
            status(CursorError::Replay(EngineError::TooLarge)),
            Status::Fail {
                kind: FailKind::Other,
                reason: "replaying the file's statements: resource limit".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Replay(EngineError::Timeout)),
            Status::Fail {
                kind: FailKind::Timeout,
                reason: "replaying the file's statements: timeout".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Replay(EngineError::Unsupported("x".into()))),
            Status::Fail {
                kind: FailKind::Other,
                reason: "replaying the file's statements: unsupported: x".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Request(EngineError::RuntimeError)),
            Status::fail("runtime error")
        );
    }

    fn run(file: &str, result: FileResult) -> FileRun<()> {
        FileRun {
            file: file.into(),
            result,
            found: (),
        }
    }

    #[test]
    fn totals_add_up_over_files_and_keep_each_file_with_its_records() {
        let a = FileResult {
            pass: 1,
            resource_limit: 2,
            unsupported: BTreeMap::from([("x".to_owned(), 1), ("y".to_owned(), 3)]),
            excluded: vec![Excluded {
                line: 4,
                reason: "why".into(),
            }],
            ..FileResult::default()
        };
        let b = FileResult {
            unsupported: BTreeMap::from([("x".to_owned(), 1)]),
            error: Some("line 1: unknown record type 'z'".into()),
            ..FileResult::default()
        };
        let runs = [run("a", a), run("b", b)];
        let summary = Summary::of(&runs);
        let mut text = String::new();
        summary.write_totals(&mut text, &[("pass", summary.pass)]);
        summary.write_unsupported(&mut text);
        summary.write_excluded(&mut text);
        summary.write_file_errors(&mut text);
        let y = text.find("3  y").unwrap();
        let x = text.find("2  x").unwrap();
        assert!(y < x, "the histogram is sorted by count: {text}");
        for line in [
            "files                2\n",
            "pass                 1\n",
            "unsupported          5\n",
            "resource limit       2\n",
            "excluded             1\n",
            "fail                 0 (timeout: 0, other: 0)\n",
            "file errors          1\n",
            "a:4: why\n",
            "b: line 1: unknown record type 'z'\n",
        ] {
            assert!(text.contains(line), "{line:?} in {text}");
        }
    }
}
