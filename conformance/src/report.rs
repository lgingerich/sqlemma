//! What every run reports, whatever its mode (`SPEC.md` §9.3): totals per status, every file
//! that could not be run as written, and every fail. Each mode's report (`crate::check`,
//! `crate::falsify`) is these sections and its own, and each mode decides whether its run
//! passed.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::result::{Excluded, Failure, FileRun};
use crate::status::FailKind;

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
    use crate::result::FileResult;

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
