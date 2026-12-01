//! The report of a run: totals per status, the `unsupported` histogram, every fail and every
//! file error (`SPEC.md` §9.3).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::file::FileResult;
use crate::status::FailKind;

/// The report of a run: totals per status, the `unsupported` histogram (most frequent first),
/// every file that could not be run as written, and every fail.
pub fn render(results: &[(String, FileResult)]) -> String {
    let mut pass = 0;
    let mut resource_limit = 0;
    let mut excluded = 0;
    let mut other_engine = 0;
    let mut histogram: BTreeMap<&str, u64> = BTreeMap::new();
    let mut fails = Vec::new();
    let mut errors = Vec::new();
    for (file, result) in results {
        pass += result.pass;
        resource_limit += result.resource_limit;
        excluded += result.excluded;
        other_engine += result.other_engine;
        for (reason, count) in &result.unsupported {
            *histogram.entry(reason).or_default() += count;
        }
        fails.extend(result.fails.iter().map(|f| (file, f)));
        errors.extend(result.error.iter().map(|e| (file, e)));
    }
    let unsupported: u64 = histogram.values().sum();
    let count = |kind: FailKind| fails.iter().filter(|(_, f)| f.kind == kind).count();
    let mut out = String::new();
    let _ = writeln!(out, "files                {}", results.len());
    let _ = writeln!(out, "pass                 {pass}");
    let _ = writeln!(out, "unsupported          {unsupported}");
    let _ = writeln!(out, "resource limit       {resource_limit}");
    let _ = writeln!(out, "excluded             {excluded}");
    let _ = writeln!(
        out,
        "fail                 {} (timeout: {}, other: {})",
        fails.len(),
        count(FailKind::Timeout),
        count(FailKind::Other)
    );
    let _ = writeln!(out, "other engine, skipped: {other_engine}");
    let _ = writeln!(out, "file errors          {}", errors.len());
    let mut by_count: Vec<(&str, u64)> = histogram.into_iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    let _ = writeln!(out, "\nunsupported by reason:");
    for (reason, n) in by_count {
        let _ = writeln!(out, "{n:>10}  {reason}");
    }
    if !errors.is_empty() {
        let _ = writeln!(out, "\nfile errors:");
    }
    for (file, error) in errors {
        let _ = writeln!(out, "{file}: {error}");
    }
    if !fails.is_empty() {
        let _ = writeln!(out, "\nfails:");
    }
    for (file, f) in fails {
        let _ = writeln!(out, "{file}:{}: {}", f.line, f.reason);
        let _ = writeln!(out, "  sql:      {}", f.sql.replace('\n', "\n            "));
        let _ = writeln!(out, "  expected: {}", f.expected.join("\n            "));
        let _ = writeln!(out, "  actual:   {}", f.actual.join("\n            "));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn histogram_is_sorted_by_count_and_errors_are_listed() {
        let a = FileResult {
            pass: 1,
            resource_limit: 2,
            unsupported: BTreeMap::from([("x".to_owned(), 1), ("y".to_owned(), 3)]),
            ..FileResult::default()
        };
        let b = FileResult {
            unsupported: BTreeMap::from([("x".to_owned(), 1)]),
            error: Some("line 1: unknown record type 'z'".into()),
            ..FileResult::default()
        };
        let text = render(&[("a".to_owned(), a), ("b".to_owned(), b)]);
        let y = text.find("3  y").unwrap();
        let x = text.find("2  x").unwrap();
        assert!(y < x, "{text}");
        assert!(text.contains("resource limit       2\n"), "{text}");
        assert!(text.contains("file errors          1\n"), "{text}");
        assert!(
            text.contains("b: line 1: unknown record type 'z'\n"),
            "{text}"
        );
    }
}
