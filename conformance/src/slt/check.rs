//! `conformance check` (`SPEC.md` §9.3): every query is evaluated and its rows compared with its
//! record ([`Check`]), and the run is held against `baseline.toml`.
//!
//! Result comparison follows the rules of SQLite's `sqllogictest.c` and `slt_sqlite.c` (in the
//! corpus under `src/`): values are rendered one per line, sorted by the record's sort mode, and
//! compared line by line, or as an MD5 hash above the hash threshold.
//!
//! One rendering differs: an integer is rendered in full, where `slt_sqlite.c` reads it with
//! `sqlite3_column_int` and so prints its low 32 bits. The two agree on every value in the
//! 32-bit range; outside it this harness shows the value the query computed.
//!
//! A column's type must match its letter's (`int` or `int4` under `I`, `text` under `T`, `real`
//! under `R`), with one exception: an integer column (`int` or `int4`) under `T` is rendered as
//! its decimal text. The reference drivers read a `T` column as the engine's text of the value
//! (`sqlite3_column_text` in `slt_sqlite.c`, `SQL_C_CHAR` in `slt_odbc3.c`), and PostgreSQL's
//! text of an integer is its decimal digits, so that is the line the record expects; nothing is
//! cast. Every other mismatch is `unsupported`.

use md5::{Digest, Md5};

use super::cursor::CursorError;
use super::file::QueryJob;
use super::report::{FailKind, FileResult, FileRun, Status, Summary};
use super::schedule::QueryMode;
use super::suite::{QueryRecord, SortMode, TypeLetter};
use crate::protocol::{
    DateText, Float4Bits, IntervalValue, NumericText, RealBits, ResultSet, TimeText, TimestampText,
    TimestamptzText, Value,
};
use crate::raw::TypeName;
use crate::runner::{Engine, EngineError};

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

// ---------------------------------------------------------------------------
// Result comparison
// ---------------------------------------------------------------------------

fn wrong(actual: Vec<String>) -> Status {
    Status::Fail {
        kind: FailKind::Other,
        reason: "wrong result".to_owned(),
        actual,
    }
}

/// The canonical type a type letter stands for.
fn letter_type(letter: TypeLetter) -> TypeName {
    match letter {
        TypeLetter::Integer => TypeName::Int,
        TypeLetter::Text => TypeName::Text,
        TypeLetter::Real => TypeName::Real,
    }
}

/// Whether a column of type `ty` is compared under `letter`: its letter's type (`int` or `int4`
/// for `I`, `text` or `bpchar` for `T`, `real` or `numeric` for `R`), or an integer (`int`,
/// `int4`) or `numeric` under `T`, whose rendering is the same decimal text.
fn rendered_under(ty: TypeName, letter: TypeLetter) -> bool {
    match letter {
        TypeLetter::Integer => matches!(ty, TypeName::Int | TypeName::Int2 | TypeName::Int4),
        TypeLetter::Text => matches!(
            ty,
            TypeName::Text
                | TypeName::Bpchar
                | TypeName::Int
                | TypeName::Int2
                | TypeName::Int4
                | TypeName::Numeric
                | TypeName::Date
                | TypeName::Time
                | TypeName::Timestamp
                | TypeName::Timestamptz
                | TypeName::Interval
        ),
        TypeLetter::Real => matches!(ty, TypeName::Real | TypeName::Float4 | TypeName::Numeric),
    }
}

/// Whether a column of type `ty` failing `rendered_under(ty, letter)` is a known SQLite-typeless
/// coercion mismatch in `sqllogictest` (e.g. a `real`/`numeric`/`text`/`bool` column under
/// `query I`) rather than an unexpected internal type inference error (e.g. a temporal or interval
/// column under `query I`/`R`).
fn is_known_slt_type_mismatch(ty: TypeName, letter: TypeLetter) -> bool {
    match letter {
        TypeLetter::Integer => matches!(
            ty,
            TypeName::Real
                | TypeName::Float4
                | TypeName::Numeric
                | TypeName::Text
                | TypeName::Bpchar
                | TypeName::Bool
        ),
        TypeLetter::Real => matches!(
            ty,
            TypeName::Int
                | TypeName::Int2
                | TypeName::Int4
                | TypeName::Text
                | TypeName::Bpchar
                | TypeName::Bool
        ),
        TypeLetter::Text => matches!(ty, TypeName::Real | TypeName::Float4 | TypeName::Bool),
    }
}

/// Compares `result` with a query record, under the file's hash threshold.
pub fn compare(record: &QueryRecord, hash_threshold: u64, result: &ResultSet) -> Status {
    let letters = &record.types;
    if result.types.len() != letters.len() {
        return Status::fail(format!(
            "{} result columns, {} expected",
            result.types.len(),
            letters.len()
        ));
    }
    // A value is never converted to its column's letter type: that would be an implicit cast.
    for (&ty, &letter) in result.types.iter().zip(letters) {
        if !rendered_under(ty, letter) {
            if is_known_slt_type_mismatch(ty, letter) {
                return Status::Unsupported(format!(
                    "implicit cast {ty} to {}",
                    letter_type(letter)
                ));
            }
            return Status::fail(format!(
                "unexpected result type {ty} under query {}",
                letter_type(letter)
            ));
        }
    }
    let mut rows = Vec::with_capacity(result.rows.len());
    for row in &result.rows {
        if row.len() != result.types.len() {
            return Status::fail("malformed result: row width");
        }
        let mut rendered = Vec::with_capacity(row.len());
        for ((value, &ty), &letter) in row.iter().zip(&result.types).zip(letters) {
            match render_value(value, ty, letter) {
                Some(text) => rendered.push(text),
                None => return Status::fail("malformed result: value does not match its type"),
            }
        }
        rows.push(rendered);
    }
    let values = order(rows, record.sort);
    let n = values.len();
    let over_threshold = hash_threshold > 0 && u64::try_from(n).is_ok_and(|n| n > hash_threshold);
    let labeled_hash = record.hash_label.is_some()
        && record.expected.len() == 1
        && record
            .expected
            .first()
            .is_some_and(|line| is_hash_line(line));
    if over_threshold || labeled_hash {
        let line = format!("{n} values hashing to {}", hash(&values));
        if record.expected == [line.as_str()] {
            Status::Pass
        } else {
            wrong(vec![line])
        }
    } else if values == record.expected {
        Status::Pass
    } else {
        wrong(values)
    }
}

/// Returns `true` when `line` has the `sqllogictest` hash format `<N> values hashing to <32-hex>`.
fn is_hash_line(line: &str) -> bool {
    let Some((count, digest)) = line.split_once(" values hashing to ") else {
        return false;
    };
    !count.is_empty()
        && count.bytes().all(|b| b.is_ascii_digit())
        && digest.len() == 32
        && digest.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Exact decimal rounding to 3 fractional places (round-half-to-even, matching `%.3f` without
/// `f64` precision loss or overflow to `inf`).
fn format_numeric_fixed3(s: &str) -> Option<String> {
    match s {
        "NaN" => return Some("NaN".to_owned()),
        "Infinity" => return Some("inf".to_owned()),
        "-Infinity" => return Some("-inf".to_owned()),
        _ => {}
    }
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let (int_part, frac_part) = match rest.split_once('.') {
        Some((i, f)) => (i, f),
        None => (rest, ""),
    };
    if int_part.is_empty()
        || !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let frac_bytes = frac_part.as_bytes();
    let mut digits: Vec<u8> = Vec::with_capacity(int_part.len() + 3);
    digits.extend(int_part.bytes().map(|b| b - b'0'));
    for idx in 0..3 {
        digits.push(frac_bytes.get(idx).map_or(0, |b| b - b'0'));
    }
    let round_up = match frac_bytes.get(3) {
        None => false,
        Some(&b) if b < b'5' => false,
        Some(&b) if b > b'5' => true,
        Some(_) => {
            if frac_bytes
                .get(4..)
                .is_some_and(|tail| tail.iter().any(|&b| b != b'0'))
            {
                true
            } else {
                // Exact half: round to even.
                digits.last().is_some_and(|&d| d % 2 == 1)
            }
        }
    };
    if round_up {
        let mut carry = 1u8;
        for d in digits.iter_mut().rev() {
            let sum = *d + carry;
            if sum >= 10 {
                *d = sum - 10;
                carry = 1;
            } else {
                *d = sum;
                carry = 0;
                break;
            }
        }
        if carry > 0 {
            digits.insert(0, 1);
        }
    }
    let int_len = digits.len().checked_sub(3)?;
    let int_digits = digits.get(..int_len)?;
    let frac_digits = digits.get(int_len..)?;
    let first_nonzero = int_digits
        .iter()
        .position(|&d| d != 0)
        .unwrap_or(int_len - 1);
    let shown_int = int_digits.get(first_nonzero..)?;
    let is_zero = shown_int.iter().all(|&d| d == 0) && frac_digits.iter().all(|&d| d == 0);
    let mut out = String::with_capacity(digits.len() + 2);
    if neg && !is_zero {
        out.push('-');
    }
    for &d in shown_int {
        out.push(char::from(b'0' + d));
    }
    out.push('.');
    for &d in frac_digits {
        out.push(char::from(b'0' + d));
    }
    Some(out)
}

/// Format an `IntervalParts` in PostgreSQL's default `intervalstyle = 'postgres'` text format
/// (`EncodeInterval` in `src/backend/utils/adt/datetime.c`), including explicit `+` before a
/// positive component that follows a negative component.
fn format_postgres_interval(months: i64, days: i64, usec: i64) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut saw_neg = false;
    let years = months / 12;
    let rem_months = months % 12;
    if years != 0 {
        let unit = if years.unsigned_abs() == 1 {
            "year"
        } else {
            "years"
        };
        parts.push(format!("{years} {unit}"));
        if years < 0 {
            saw_neg = true;
        }
    }
    if rem_months != 0 {
        let sign = if rem_months > 0 && saw_neg { "+" } else { "" };
        let unit = if rem_months.unsigned_abs() == 1 {
            "mon"
        } else {
            "mons"
        };
        parts.push(format!("{sign}{rem_months} {unit}"));
        if rem_months < 0 {
            saw_neg = true;
        }
    }
    if days != 0 {
        let sign = if days > 0 && saw_neg { "+" } else { "" };
        let unit = if days.unsigned_abs() == 1 {
            "day"
        } else {
            "days"
        };
        parts.push(format!("{sign}{days} {unit}"));
        if days < 0 {
            saw_neg = true;
        }
    }
    if usec != 0 || parts.is_empty() {
        let sign = if usec < 0 {
            "-"
        } else if usec > 0 && saw_neg {
            "+"
        } else {
            ""
        };
        let abs_us = usec.unsigned_abs();
        let total_secs = abs_us / 1_000_000;
        let rem_us = abs_us % 1_000_000;
        let hours = total_secs / 3600;
        let mins = (total_secs % 3600) / 60;
        let secs = total_secs % 60;
        if rem_us == 0 {
            parts.push(format!("{sign}{hours:02}:{mins:02}:{secs:02}"));
        } else {
            let frac = format!("{rem_us:06}");
            let trimmed = frac.trim_end_matches('0');
            parts.push(format!("{sign}{hours:02}:{mins:02}:{secs:02}.{trimmed}"));
        }
    }
    parts.join(" ")
}

/// Renders a value of type `ty` under `letter`, or `None` if it is not one. `NULL` is `NULL`;
/// the empty string is `(empty)`; in other strings every byte outside printable ASCII becomes
/// `@`; reals (and `numeric` under `R`) are formatted to three decimal places (`%.3f`, matching
/// `slt_odbc3.c` / `slt_sqlite.c`), while `numeric` under `T` keeps its exact decimal text.
fn render_value(value: &Value, ty: TypeName, letter: TypeLetter) -> Option<String> {
    match (value, ty) {
        (Value::Null, _) => Some("NULL".to_owned()),
        (Value::Int(n), TypeName::Int) => Some(n.to_string()),
        (Value::Int(n), TypeName::Int2) => i16::try_from(*n).ok().map(|v| v.to_string()),
        (Value::Int(n), TypeName::Int4) => i32::try_from(*n).ok().map(|v| v.to_string()),
        (Value::Float4(Float4Bits { float4 }), TypeName::Float4) => {
            Some(format!("{:.3}", f32::from_bits(*float4)))
        }
        (Value::Real(RealBits { real }), TypeName::Real) => {
            Some(format!("{:.3}", f64::from_bits(*real)))
        }
        (Value::Numeric(NumericText { numeric }), TypeName::Numeric) => match letter {
            TypeLetter::Real => format_numeric_fixed3(numeric),
            TypeLetter::Text => Some(numeric.clone()),
            TypeLetter::Integer => None,
        },
        (Value::Text(s), TypeName::Text | TypeName::Bpchar) if s.is_empty() => {
            Some("(empty)".to_owned())
        }
        (Value::Text(s), TypeName::Text | TypeName::Bpchar) => Some(
            s.bytes()
                .map(|b| {
                    if (b' '..=b'~').contains(&b) {
                        char::from(b)
                    } else {
                        '@'
                    }
                })
                .collect(),
        ),
        (Value::Bool(b), TypeName::Bool) => Some(b.to_string()),
        (Value::Date(DateText { date }), TypeName::Date) => Some(date.clone()),
        (Value::Time(TimeText { time }), TypeName::Time) => Some(time.clone()),
        (Value::Timestamp(TimestampText { timestamp }), TypeName::Timestamp) => {
            Some(timestamp.clone())
        }
        (Value::Timestamptz(TimestamptzText { timestamptz }), TypeName::Timestamptz) => {
            Some(timestamptz.clone())
        }
        (Value::Interval(IntervalValue { interval }), TypeName::Interval) => Some(
            format_postgres_interval(interval.months, interval.days, interval.usec),
        ),
        (
            Value::Int(_)
            | Value::Text(_)
            | Value::Bool(_)
            | Value::Float4(_)
            | Value::Real(_)
            | Value::Numeric(_)
            | Value::Date(_)
            | Value::Time(_)
            | Value::Timestamp(_)
            | Value::Timestamptz(_)
            | Value::Interval(_),
            _,
        ) => None,
    }
}

/// The values one per line after sorting: by rows for `rowsort`, each value on its own for
/// `valuesort`. Comparison is by bytes, as `strcmp` does.
fn order(mut rows: Vec<Vec<String>>, sort: SortMode) -> Vec<String> {
    match sort {
        SortMode::NoSort => rows.into_iter().flatten().collect(),
        SortMode::RowSort => {
            rows.sort();
            rows.into_iter().flatten().collect()
        }
        SortMode::ValueSort => {
            let mut values: Vec<String> = rows.into_iter().flatten().collect();
            values.sort();
            values
        }
    }
}

/// The MD5 of the values, each followed by a newline, in lower-case hex.
fn hash(values: &[String]) -> String {
    let mut md5 = Md5::new();
    for value in values {
        md5.update(value.as_bytes());
        md5.update(b"\n");
    }
    format!("{:x}", md5.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slt::report::Failure;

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

    fn result(types: Vec<TypeName>, rows: Vec<Vec<Value>>) -> ResultSet {
        ResultSet {
            types,
            rows,
            error_free: true,
            rewritten: false,
        }
    }

    fn record(types: &[TypeLetter], sort: SortMode, expected: &str) -> QueryRecord {
        QueryRecord {
            sql: String::new(),
            types: types.to_vec(),
            sort,
            hash_label: None,
            expected: expected.lines().map(str::to_owned).collect(),
        }
    }

    fn int(n: i64) -> Value {
        Value::Int(n)
    }

    #[test]
    fn rowsort_sorts_rows_by_rendered_text() {
        let r = result(
            vec![TypeName::Int, TypeName::Text],
            vec![
                vec![int(9), Value::Text("b".into())],
                vec![int(10), Value::Text("a".into())],
                vec![Value::Null, Value::Text(String::new())],
            ],
        );
        let letters = [TypeLetter::Integer, TypeLetter::Text];
        let check = |sort, expected| compare(&record(&letters, sort, expected), 0, &r);
        assert_eq!(
            check(SortMode::RowSort, "10\na\n9\nb\nNULL\n(empty)"),
            Status::Pass
        );
        assert_eq!(
            check(SortMode::NoSort, "9\nb\n10\na\nNULL\n(empty)"),
            Status::Pass
        );
        assert_eq!(
            check(SortMode::NoSort, "10\na\n9\nb\nNULL\n(empty)"),
            wrong(
                ["9", "b", "10", "a", "NULL", "(empty)"]
                    .map(str::to_owned)
                    .to_vec()
            )
        );
    }

    #[test]
    fn valuesort_sorts_each_value() {
        let r = result(
            vec![TypeName::Int, TypeName::Int],
            vec![vec![int(3), int(1)], vec![int(2), Value::Null]],
        );
        let letters = [TypeLetter::Integer, TypeLetter::Integer];
        assert_eq!(
            compare(
                &record(&letters, SortMode::ValueSort, "1\n2\n3\nNULL"),
                0,
                &r
            ),
            Status::Pass
        );
    }

    #[test]
    fn renders_unprintable_bytes_as_at_signs() {
        assert_eq!(
            render_value(
                &Value::Text("a\tb\u{e9}".into()),
                TypeName::Text,
                TypeLetter::Text
            ),
            Some("a@b@@".into())
        );
        assert_eq!(
            render_value(&Value::Int(-7), TypeName::Int, TypeLetter::Integer),
            Some("-7".into())
        );
        assert_eq!(
            render_value(&Value::Int(-7), TypeName::Int4, TypeLetter::Integer),
            Some("-7".into())
        );
        assert_eq!(
            render_value(
                &Value::Int(i64::from(i32::MAX) + 1),
                TypeName::Int4,
                TypeLetter::Integer
            ),
            None
        );
        assert_eq!(
            render_value(&Value::real(1.5), TypeName::Real, TypeLetter::Real),
            Some("1.500".into())
        );
        assert_eq!(
            render_value(&Value::numeric("1.50"), TypeName::Numeric, TypeLetter::Real),
            Some("1.500".into())
        );
        assert_eq!(
            render_value(&Value::numeric("1.50"), TypeName::Numeric, TypeLetter::Text),
            Some("1.50".into())
        );
        assert_eq!(
            render_value(&Value::Int(1), TypeName::Text, TypeLetter::Text),
            None
        );
    }

    /// `testdata/sqllogictest/test/select1.test` line 94: `SELECT CASE WHEN c>(SELECT avg(c)
    /// FROM t1) THEN a*2 ELSE b*10 END FROM t1 ORDER BY 1`, `nosort`, 30 values under the
    /// default threshold of 8. The values are the query's result on the file's preceding
    /// `INSERT`s, computed with the `sqlite3` shell.
    #[test]
    fn hashes_like_the_corpus() {
        let values: [i64; 30] = [
            358, 364, 376, 382, 398, 402, 410, 426, 432, 440, 458, 468, 478, 486, 490, 1000, 1050,
            1120, 1180, 1240, 1290, 1300, 1390, 1430, 1450, 1510, 1580, 1600, 1670, 1700,
        ];
        let r = result(
            vec![TypeName::Int],
            values.into_iter().map(|v| vec![int(v)]).collect(),
        );
        let expected = record(
            &[TypeLetter::Integer],
            SortMode::NoSort,
            "30 values hashing to 3c13dee48d9356ae19af2515e05e6b54",
        );
        assert_eq!(compare(&expected, 8, &r), Status::Pass);
    }

    #[test]
    fn threshold_zero_never_hashes() {
        let r = result(vec![TypeName::Int], (0..20).map(|v| vec![int(v)]).collect());
        let expected: Vec<String> = (0..20).map(|v: i64| v.to_string()).collect();
        let expected = record(
            &[TypeLetter::Integer],
            SortMode::NoSort,
            &expected.join("\n"),
        );
        assert_eq!(compare(&expected, 0, &r), Status::Pass);
        assert!(matches!(compare(&expected, 8, &r), Status::Fail { .. }));
    }

    #[test]
    fn hash_label_hashes_expected_hash_line_even_below_threshold() {
        let r = result(vec![TypeName::Int], vec![vec![int(1)], vec![int(2)]]);
        let digest = hash(&["1".to_owned(), "2".to_owned()]);
        let hashed_expected = format!("2 values hashing to {digest}");
        let mut labeled = record(&[TypeLetter::Integer], SortMode::NoSort, &hashed_expected);
        labeled.hash_label = Some("lbl".to_owned());

        // Below threshold (and even with threshold 0), a labeled query with a hash line is hashed.
        assert_eq!(compare(&labeled, 0, &r), Status::Pass);
        assert_eq!(compare(&labeled, 8, &r), Status::Pass);

        // Wrong hash fails cleanly.
        let mut bad = record(
            &[TypeLetter::Integer],
            SortMode::NoSort,
            "2 values hashing to 00000000000000000000000000000000",
        );
        bad.hash_label = Some("lbl".to_owned());
        assert!(matches!(compare(&bad, 8, &r), Status::Fail { .. }));

        // Labeled query with literal expected lines below threshold still compares literally.
        let mut literal = record(&[TypeLetter::Integer], SortMode::NoSort, "1\n2");
        literal.hash_label = Some("lbl".to_owned());
        assert_eq!(compare(&literal, 8, &r), Status::Pass);
    }

    #[test]
    fn empty_result_matches_no_lines() {
        let r = result(vec![TypeName::Text], vec![]);
        assert_eq!(
            compare(&record(&[TypeLetter::Text], SortMode::RowSort, ""), 8, &r),
            Status::Pass
        );
    }

    #[test]
    fn type_letter_mismatch_is_unsupported() {
        let r = result(vec![TypeName::Bool], vec![vec![Value::Bool(true)]]);
        assert_eq!(
            compare(
                &record(&[TypeLetter::Integer], SortMode::NoSort, "1"),
                8,
                &r
            ),
            Status::Unsupported("implicit cast bool to int".into())
        );
        let r = result(vec![TypeName::Int], vec![]);
        assert_eq!(
            compare(&record(&[TypeLetter::Real], SortMode::NoSort, ""), 8, &r),
            Status::Unsupported("implicit cast int to real".into())
        );
        let r = result(vec![TypeName::Text], vec![vec![Value::Text("1".into())]]);
        assert_eq!(
            compare(
                &record(&[TypeLetter::Integer], SortMode::NoSort, "1"),
                8,
                &r
            ),
            Status::Unsupported("implicit cast text to int".into()),
            "only an integer under T is compared"
        );
        let r = result(vec![TypeName::Date], vec![]);
        assert!(
            matches!(
                compare(&record(&[TypeLetter::Integer], SortMode::NoSort, ""), 8, &r),
                Status::Fail { .. }
            ),
            "unexpected temporal type under query I must fail, not downgrade to unsupported"
        );
    }

    /// `testdata/sqllogictest/test/select4.test` line 4360: a `UNION ALL` of integer columns in a
    /// `query T valuesort` record, whose expected lines are the integers' decimal text.
    #[test]
    fn an_integer_column_under_t_is_its_decimal_text() {
        let r = result(
            vec![TypeName::Int4],
            [417, 14, 102, 634, 511]
                .into_iter()
                .map(|v| vec![int(v)])
                .collect(),
        );
        let under_t = |expected| record(&[TypeLetter::Text], SortMode::ValueSort, expected);
        assert_eq!(
            compare(&under_t("102\n14\n417\n511\n634"), 8, &r),
            Status::Pass
        );
        assert_eq!(
            compare(&under_t("102\n14\n417\n511\n635"), 8, &r),
            wrong(
                ["102", "14", "417", "511", "634"]
                    .map(str::to_owned)
                    .to_vec()
            )
        );
        let r = result(vec![TypeName::Int], vec![vec![Value::Null], vec![int(-7)]]);
        assert_eq!(compare(&under_t("-7\nNULL"), 8, &r), Status::Pass);
    }

    #[test]
    fn column_count_mismatch_fails() {
        let r = result(vec![TypeName::Int], vec![]);
        let letters = [TypeLetter::Integer, TypeLetter::Integer];
        assert_eq!(
            compare(&record(&letters, SortMode::NoSort, ""), 8, &r),
            Status::fail("1 result columns, 2 expected")
        );
    }

    #[test]
    fn numeric_under_real_rounds_exactly_without_f64_loss() {
        // 25-digit decimal beyond f64's 53-bit significand and 10^400 beyond f64::MAX.
        assert_eq!(
            format_numeric_fixed3("1000000000000000000000001.1234"),
            Some("1000000000000000000000001.123".to_owned())
        );
        let huge = format!("1{}", "0".repeat(400));
        assert_eq!(format_numeric_fixed3(&huge), Some(format!("{huge}.000")));
        // Round half to even and carry across integer boundary.
        assert_eq!(format_numeric_fixed3("0.0005"), Some("0.000".to_owned()));
        assert_eq!(format_numeric_fixed3("0.0015"), Some("0.002".to_owned()));
        assert_eq!(format_numeric_fixed3("0.00051"), Some("0.001".to_owned()));
        assert_eq!(format_numeric_fixed3("9.9996"), Some("10.000".to_owned()));
        assert_eq!(format_numeric_fixed3("-0.0001"), Some("0.000".to_owned()));
        assert_eq!(format_numeric_fixed3("-1.2345"), Some("-1.234".to_owned()));
        assert_eq!(format_numeric_fixed3("NaN"), Some("NaN".to_owned()));
        assert_eq!(format_numeric_fixed3("Infinity"), Some("inf".to_owned()));
        assert_eq!(format_numeric_fixed3("-Infinity"), Some("-inf".to_owned()));
    }

    #[test]
    fn interval_formats_in_postgres_style() {
        assert_eq!(format_postgres_interval(0, 0, 0), "00:00:00");
        assert_eq!(
            format_postgres_interval(14, 3, 4 * 3_600_000_000 + 5 * 60_000_000 + 6_500_000),
            "1 year 2 mons 3 days 04:05:06.5"
        );
        assert_eq!(
            format_postgres_interval(-1, -2, -1_000_000),
            "-1 mon -2 days -00:00:01"
        );
        // Mixed-sign components print an explicit `+` on positive fields after a negative one.
        assert_eq!(
            format_postgres_interval(0, -1, 3_600_000_000),
            "-1 day +01:00:00"
        );
        assert_eq!(format_postgres_interval(-12, 2, 0), "-1 year +2 days");
        assert_eq!(
            format_postgres_interval(0, 0, i64::MIN),
            "-2562047788:00:54.775808"
        );
    }
}
