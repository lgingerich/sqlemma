//! Reads SQLite `sqllogictest` files into records, following the reference reader
//! (`src/sqllogictest.c` in the corpus) rule for rule:
//!
//! - A line is read without its trailing `\r`; a line of only white space is blank; a line
//!   starting with `#` is a comment and is skipped wherever it is.
//! - Records are separated by blank lines. A record's first line is tokenized on white space,
//!   and only its first few tokens are looked at, so a header may carry a trailing comment.
//! - `skipif <engine>` and `onlyif <engine>` lines prefix the record that follows them, whatever
//!   its kind.
//! - `statement ok|error`: the SQL is every following line of the record.
//! - `query <types> [<sort>] [<label>]`: the types are letters of `TIR`; the sort mode is
//!   `nosort` (the default), `rowsort` or `valuesort`; the optional label is preserved as
//!   `hash_label`. The SQL runs up to a `----` line, and the expected lines are the rest of the
//!   record.
//! - `hash-threshold <n>` and `halt` are records of their own.
//! - Whatever follows what a record's kind reads, up to the next blank line, is skipped.
//!
//! The reference reader reports an unknown record kind, type letter or sort mode, and a query
//! with no `----` line (it then compares the SQL with the result), as errors of the file; so
//! does this reader.

use std::path::Path;

use thiserror::Error;

/// A result column's type letter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeLetter {
    /// `I`: integer.
    Integer,
    /// `T`: text.
    Text,
    /// `R`: floating point.
    Real,
}

/// How a query's values are put in order before comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::enum_variant_names,
    reason = "matches sqllogictest keywords: nosort, rowsort, valuesort"
)]
pub enum SortMode {
    NoSort,
    RowSort,
    ValueSort,
}

/// A `skipif` or `onlyif` prefix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition {
    /// `true` for `onlyif`, `false` for `skipif`.
    pub only: bool,
    pub engine: String,
}

/// One record of a test file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    /// The 1-based line of the record's header in the file (after its conditions).
    pub line: u32,
    /// The `skipif`/`onlyif` prefixes. A record with any is engine-specific.
    pub conditions: Vec<Condition>,
    pub kind: RecordKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordKind {
    Statement {
        sql: String,
        /// `statement ok` rather than `statement error`.
        expect_ok: bool,
    },
    Query(QueryRecord),
    HashThreshold(u64),
    Halt,
}

/// A `query` record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRecord {
    pub sql: String,
    pub types: Vec<TypeLetter>,
    pub sort: SortMode,
    /// Optional 4th header token (`query <types> <sort> <label>`).
    pub hash_label: Option<String>,
    /// The expected lines: one value per line, or a single `N values hashing to H` line.
    pub expected: Vec<String>,
}

#[derive(Debug, Error)]
pub enum SuiteError {
    #[error("cannot read {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
    #[error("line {line}: {what}")]
    Format { line: u32, what: String },
}

/// Reads and parses a test file.
pub fn read_file(path: &Path) -> Result<Vec<Record>, SuiteError> {
    let text = std::fs::read_to_string(path).map_err(|source| SuiteError::Io {
        path: path.display().to_string(),
        source,
    })?;
    parse(&text)
}

/// The lines of a file as the reference reader sees them: numbered from 1, without a trailing
/// `\r`, blank if only white space, and without comment lines.
fn lines(text: &str) -> Vec<(u32, &str)> {
    let mut out = Vec::new();
    let mut number: u32 = 0;
    for raw in text.split('\n') {
        number = number.saturating_add(1);
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        if line.starts_with('#') {
            continue;
        }
        let line = if line.trim().is_empty() { "" } else { line };
        out.push((number, line));
    }
    // `split` yields an empty last piece after a final newline; it is not a line.
    if text.ends_with('\n') {
        out.pop();
    }
    out
}

/// A cursor over the lines of a file.
struct Lines<'a> {
    lines: Vec<(u32, &'a str)>,
    next: usize,
}

impl<'a> Lines<'a> {
    /// The next line, without consuming it.
    fn peek(&self) -> Option<(u32, &'a str)> {
        self.lines.get(self.next).copied()
    }

    /// The next line, unless the record has ended (at a blank line or the end of the file).
    fn in_record(&mut self) -> Option<&'a str> {
        match self.peek() {
            Some((_, line)) if !line.is_empty() => {
                self.next += 1;
                Some(line)
            }
            Some(_) | None => None,
        }
    }

    /// Skips blank lines.
    fn skip_blank(&mut self) {
        while matches!(self.peek(), Some((_, ""))) {
            self.next += 1;
        }
    }

    /// Skips the rest of the record, then the blank lines before the next.
    fn next_record(&mut self) {
        while self.in_record().is_some() {}
        self.skip_blank();
    }
}

fn format_error(line: u32, what: impl Into<String>) -> SuiteError {
    SuiteError::Format {
        line,
        what: what.into(),
    }
}

/// Parses the text of a test file.
pub fn parse(text: &str) -> Result<Vec<Record>, SuiteError> {
    let mut lines = Lines {
        lines: lines(text),
        next: 0,
    };
    let mut records = Vec::new();
    lines.skip_blank();
    while let Some((mut line, mut header)) = lines.peek() {
        lines.next += 1;
        let mut conditions = Vec::new();
        let mut tokens: Vec<&str> = header.split_whitespace().collect();
        while let Some(&keyword @ ("skipif" | "onlyif")) = tokens.first() {
            conditions.push(Condition {
                only: keyword == "onlyif",
                engine: tokens.get(1).copied().unwrap_or_default().to_owned(),
            });
            // A condition is followed by its record's header, even across a blank line.
            (line, header) = lines.peek().unwrap_or((line, ""));
            lines.next += 1;
            tokens = header.split_whitespace().collect();
        }
        let token = |i: usize| tokens.get(i).copied().unwrap_or_default();
        let kind = match token(0) {
            "statement" => {
                let expect_ok = match token(1) {
                    "ok" => true,
                    "error" => false,
                    other => {
                        return Err(format_error(
                            line,
                            format!("statement argument should be 'ok' or 'error', not '{other}'"),
                        ));
                    }
                };
                let mut sql = Vec::new();
                while let Some(l) = lines.in_record() {
                    sql.push(l);
                }
                RecordKind::Statement {
                    sql: sql.join("\n"),
                    expect_ok,
                }
            }
            "query" => RecordKind::Query(query(&mut lines, line, token(1), token(2), token(3))?),
            "hash-threshold" => {
                let threshold = token(1)
                    .parse()
                    .map_err(|_| format_error(line, format!("hash threshold '{}'", token(1))))?;
                RecordKind::HashThreshold(threshold)
            }
            "halt" => RecordKind::Halt,
            other => return Err(format_error(line, format!("unknown record type '{other}'"))),
        };
        records.push(Record {
            line,
            conditions,
            kind,
        });
        lines.next_record();
    }
    Ok(records)
}

/// The rest of a `query` record whose header is at `line`.
fn query(
    lines: &mut Lines<'_>,
    line: u32,
    types: &str,
    sort: &str,
    label: &str,
) -> Result<QueryRecord, SuiteError> {
    if types.is_empty() {
        return Err(format_error(line, "missing type string"));
    }
    let types = types
        .chars()
        .map(|c| match c {
            'I' => Ok(TypeLetter::Integer),
            'T' => Ok(TypeLetter::Text),
            'R' => Ok(TypeLetter::Real),
            other => Err(format_error(
                line,
                format!("unknown type character '{other}' in type string"),
            )),
        })
        .collect::<Result<_, _>>()?;
    let sort = match sort {
        "" | "nosort" => SortMode::NoSort,
        "rowsort" => SortMode::RowSort,
        "valuesort" => SortMode::ValueSort,
        other => return Err(format_error(line, format!("unknown sort method '{other}'"))),
    };
    let mut sql = Vec::new();
    let mut separated = false;
    while let Some(l) = lines.in_record() {
        if l == "----" {
            separated = true;
            break;
        }
        sql.push(l);
    }
    if !separated {
        return Err(format_error(line, "query without a ---- line"));
    }
    let mut expected = Vec::new();
    while let Some(l) = lines.in_record() {
        expected.push(l.to_owned());
    }
    let hash_label = (!label.is_empty()).then(|| label.to_owned());
    Ok(QueryRecord {
        sql: sql.join("\n"),
        types,
        sort,
        hash_label,
        expected,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn records(text: &str) -> Vec<Record> {
        parse(text).unwrap()
    }

    fn error(text: &str) -> String {
        parse(text).unwrap_err().to_string()
    }

    #[test]
    fn reads_statements_queries_and_controls() {
        let text = "hash-threshold 8\n\nstatement ok\nCREATE TABLE t1(a INTEGER)\n\n\
                    statement error\nCREATE TABLE t1(a INTEGER)\n\n\
                    query IT rowsort label-1\nSELECT a,\n 'x' FROM t1\n----\n1\nx\nNULL\n(empty)\n\n\
                    query I valuesort\nSELECT 1\n----\n30 values hashing to 3c13dee48d9356ae19af2515e05e6b54\n\n\
                    query R\nSELECT 1.0\n----\n\nhalt\n";
        let got = records(text);
        let kinds: Vec<_> = got.iter().map(|r| (r.line, r.kind.clone())).collect();
        assert_eq!(
            kinds,
            vec![
                (1, RecordKind::HashThreshold(8)),
                (
                    3,
                    RecordKind::Statement {
                        sql: "CREATE TABLE t1(a INTEGER)".into(),
                        expect_ok: true
                    }
                ),
                (
                    6,
                    RecordKind::Statement {
                        sql: "CREATE TABLE t1(a INTEGER)".into(),
                        expect_ok: false
                    }
                ),
                (
                    9,
                    RecordKind::Query(QueryRecord {
                        sql: "SELECT a,\n 'x' FROM t1".into(),
                        types: vec![TypeLetter::Integer, TypeLetter::Text],
                        sort: SortMode::RowSort,
                        hash_label: Some("label-1".into()),
                        expected: vec!["1".into(), "x".into(), "NULL".into(), "(empty)".into()],
                    })
                ),
                (
                    18,
                    RecordKind::Query(QueryRecord {
                        sql: "SELECT 1".into(),
                        types: vec![TypeLetter::Integer],
                        sort: SortMode::ValueSort,
                        hash_label: None,
                        expected: vec![
                            "30 values hashing to 3c13dee48d9356ae19af2515e05e6b54".into()
                        ],
                    })
                ),
                (
                    23,
                    RecordKind::Query(QueryRecord {
                        sql: "SELECT 1.0".into(),
                        types: vec![TypeLetter::Real],
                        sort: SortMode::NoSort,
                        hash_label: None,
                        expected: vec![],
                    })
                ),
                (27, RecordKind::Halt),
            ]
        );
        assert!(got.iter().all(|r| r.conditions.is_empty()));
    }

    #[test]
    fn conditions_with_trailing_comments_attach_to_the_next_record() {
        let text = "onlyif mssql # comment here\nhalt\n\n\
                    skipif mysql # not compatible\nskipif postgresql\nquery I rowsort\nSELECT 1\n----\n1\n\n\
                    statement ok\nSELECT 1\r\n\r\n";
        let got = records(text);
        assert_eq!(
            got.iter()
                .map(|r| (r.line, r.conditions.clone()))
                .collect::<Vec<_>>(),
            vec![
                (
                    2,
                    vec![Condition {
                        only: true,
                        engine: "mssql".into()
                    }]
                ),
                (
                    6,
                    vec![
                        Condition {
                            only: false,
                            engine: "mysql".into()
                        },
                        Condition {
                            only: false,
                            engine: "postgresql".into()
                        }
                    ]
                ),
                (11, vec![]),
            ]
        );
        assert_eq!(got.first().map(|r| &r.kind), Some(&RecordKind::Halt));
        assert_eq!(
            got.get(2).map(|r| &r.kind),
            Some(&RecordKind::Statement {
                sql: "SELECT 1".into(),
                expect_ok: true
            }),
            "a trailing \\r is not part of the line"
        );
    }

    #[test]
    fn headers_ignore_extra_tokens_but_sql_and_results_keep_their_text() {
        let got = records(
            "statement ok   extra\nskipif   not a header\n\nquery T nosort label-x more\nSELECT 'a  b'\n----\nskipif  x\n",
        );
        assert_eq!(
            got.iter().map(|r| r.kind.clone()).collect::<Vec<_>>(),
            vec![
                RecordKind::Statement {
                    sql: "skipif   not a header".into(),
                    expect_ok: true
                },
                RecordKind::Query(QueryRecord {
                    sql: "SELECT 'a  b'".into(),
                    types: vec![TypeLetter::Text],
                    sort: SortMode::NoSort,
                    hash_label: Some("label-x".into()),
                    expected: vec!["skipif  x".into()],
                }),
            ]
        );
    }

    #[test]
    fn comments_are_skipped_and_white_space_lines_are_blank() {
        let got = records(
            "# a comment\nstatement ok\n# inside\nINSERT INTO t VALUES (1)\n   \t\nquery I\nSELECT 1\n----\n#not a value\n1\n",
        );
        assert_eq!(
            got.iter()
                .map(|r| (r.line, r.kind.clone()))
                .collect::<Vec<_>>(),
            vec![
                (
                    2,
                    RecordKind::Statement {
                        sql: "INSERT INTO t VALUES (1)".into(),
                        expect_ok: true
                    }
                ),
                (
                    6,
                    RecordKind::Query(QueryRecord {
                        sql: "SELECT 1".into(),
                        types: vec![TypeLetter::Integer],
                        sort: SortMode::NoSort,
                        hash_label: None,
                        expected: vec!["1".into()],
                    })
                ),
            ]
        );
    }

    #[test]
    fn the_rest_of_a_control_record_is_skipped() {
        let got = records("hash-threshold 0\nignored line\n\nhalt\nalso ignored\n");
        assert_eq!(
            got.iter().map(|r| r.kind.clone()).collect::<Vec<_>>(),
            vec![RecordKind::HashThreshold(0), RecordKind::Halt]
        );
    }

    #[test]
    fn what_the_reference_reader_rejects_is_an_error() {
        assert_eq!(
            error("statement count 1\nINSERT INTO t VALUES (1)\n"),
            "line 1: statement argument should be 'ok' or 'error', not 'count'"
        );
        assert_eq!(
            error("\n\nquery error\nSELECT x\n"),
            "line 3: unknown type character 'e' in type string"
        );
        assert_eq!(
            error("query\nSELECT 1\n----\n"),
            "line 1: missing type string"
        );
        assert_eq!(
            error("query I sorted\nSELECT 1\n----\n"),
            "line 1: unknown sort method 'sorted'"
        );
        assert_eq!(
            error("query I\nSELECT 1\n\n"),
            "line 1: query without a ---- line"
        );
        assert_eq!(
            error("control sortmode rowsort\n"),
            "line 1: unknown record type 'control'"
        );
        assert_eq!(
            error("skipif mysql\n\nstatement ok\nSELECT 1\n"),
            "line 2: unknown record type ''"
        );
        assert_eq!(error("hash-threshold x\n"), "line 1: hash threshold 'x'");
    }
}
