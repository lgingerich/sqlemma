//! Replay PostgreSQL regression SQL scripts (`src/test/regress/sql/*.sql`) through both
//! `sqlemma-run` and a live PostgreSQL instance (`conformance diff-pg --suite regress`).
//!
//! Each `.sql` file runs in an isolated `sqlemma-run` state and a single persistent `psql`
//! transaction (`BEGIN; ... ROLLBACK;`) initialized with the 7 exact-type PostgreSQL regression
//! fixture tables (`char_tbl`, `float8_tbl`, `int2_tbl`, `int4_tbl`, `int8_tbl`, `text_tbl`,
//! `varchar_tbl`).

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};
use std::io::{BufRead as _, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use sqlparser::ast::Statement;

use super::postgres::{
    DiffPgError, DiffSuite, PSQL_FIELD_SEP, PSQL_NULL_SENTINEL, PSQL_RECORD_SEP, PgOutcome,
    PsqlOracle, RewriteStats, result_sets_match, rows_bag_equal,
};
use crate::frontend::{
    Action, Catalog, CatalogEntry, Changes, Column, Edit, Reject, parse_statement, plan_statement,
};
use crate::protocol::Change;
use crate::raw::TypeName;
use crate::runner::{Engine as _, EngineError, Runner};

/// Line sentinels framing each statement executed in the persistent `psql` session.
const PSQL_OK_SENTINEL: &str = "__SQLEMMA_PG_OK_9b4e2a__";
const PSQL_ERR_SENTINEL: &str = "__SQLEMMA_PG_ERR_9b4e2a__";
const PSQL_END_SENTINEL: &str = "__SQLEMMA_PG_END_9b4e2a__";

/// Default curated set of PostgreSQL 18.6 regression SQL files exercising core `SELECT` queries.
const DEFAULT_REGRESS_FILES: &[&str] = &[
    "select.sql",
    "select_distinct.sql",
    "select_having.sql",
    "select_implicit.sql",
    "join.sql",
    "with.sql",
    "subselect.sql",
    "union.sql",
    "limit.sql",
    "case.sql",
    "expressions.sql",
    "aggregates.sql",
    "groupingsets.sql",
    "window.sql",
    "boolean.sql",
    "int2.sql",
    "int4.sql",
    "int8.sql",
    "float4.sql",
    "float8.sql",
    "numeric.sql",
    "numeric_big.sql",
    "text.sql",
    "char.sql",
    "varchar.sql",
    "strings.sql",
    "date.sql",
    "time.sql",
    "timestamp.sql",
    "timestamptz.sql",
    "interval.sql",
];

/// Base fixture DDL/DML loaded into every regression file's `sqlemma-run`, `Catalog`, and `psql`
/// session (matching `src/test/regress/sql/test_setup.sql` for the 7 exact-type tables).
///
/// Numeric literals are used for `float8_tbl`, `int2_tbl`, `int4_tbl`, and `int8_tbl` so `sqlemma`
/// accepts them identically to PostgreSQL, and `'abcd'` is used for the 4th row of `varchar_tbl`.
const BASE_FIXTURE_STMTS: &[&str] = &[
    "CREATE TABLE CHAR_TBL(f1 char(4))",
    "INSERT INTO CHAR_TBL (f1) VALUES ('a'), ('ab'), ('abcd'), ('abcd    ')",
    "CREATE TABLE FLOAT8_TBL(f1 float8)",
    "INSERT INTO FLOAT8_TBL(f1) VALUES (0.0), (-34.84), (-1004.30), (-1.2345678901234e+200), (-1.2345678901234e-200)",
    "CREATE TABLE INT2_TBL(f1 int2)",
    "INSERT INTO INT2_TBL(f1) VALUES (0), (1234), (-1234), (32767), (-32767)",
    "CREATE TABLE INT4_TBL(f1 int4)",
    "INSERT INTO INT4_TBL(f1) VALUES (0), (123456), (-123456), (2147483647), (-2147483647)",
    "CREATE TABLE INT8_TBL(q1 int8, q2 int8)",
    "INSERT INTO INT8_TBL VALUES (123, 456), (123, 4567890123456789), (4567890123456789, 123), (4567890123456789, 4567890123456789), (4567890123456789, -4567890123456789)",
    "CREATE TABLE TEXT_TBL (f1 text)",
    "INSERT INTO TEXT_TBL VALUES ('doh!'), ('hi de ho neighbor')",
    "CREATE TABLE VARCHAR_TBL(f1 varchar(4))",
    "INSERT INTO VARCHAR_TBL (f1) VALUES ('a'), ('ab'), ('abcd'), ('abcd')",
];

/// One top-level item extracted from a PostgreSQL regression `.sql` script.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PgScriptItem {
    /// A line-level `psql` meta-command (e.g. `\set`, `\d`, `\if`, `\echo`).
    Meta(String),
    /// A `COPY ... FROM stdin` statement followed by its raw tab-separated data lines up to `\.`.
    CopyStdin { sql: String, rows_tsv: Vec<String> },
    /// A single top-level SQL statement (trimmed, without trailing `;`).
    Sql(String),
}

/// Classification of a discrepancy in regression replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RegressFindingKind {
    /// `sqlemma` returned `Rows { error_free: true, .. }` while PostgreSQL returned an error.
    ErrorFreeViolation,
    /// `exec(normalize(P))` diverged from `exec(P)` (bag inequality or error mismatch).
    RewriteDivergence,
    /// `sqlemma-run` returned an internal protocol/elaborator failure rather than a SQL error.
    SqlemmaInternalFail,
    /// Both returned rows, but the values or row counts differed.
    RowMismatch,
    /// Both returned the same multiset of rows on an `ORDER BY` query, but in a different order
    /// (e.g. non-deterministic tie-breaking or locale collation difference).
    OrderMismatch,
    /// `sqlemma` errored while PostgreSQL succeeded.
    SqlemmaErrPgOk,
    /// `sqlemma` returned `Rows { error_free: false, .. }` while PostgreSQL errored.
    SqlemmaOkPgErr,
}

impl fmt::Display for RegressFindingKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ErrorFreeViolation => write!(f, "ERROR-FREE VIOLATION"),
            Self::RewriteDivergence => write!(f, "REWRITE DIVERGENCE"),
            Self::SqlemmaInternalFail => write!(f, "SQLEMMA INTERNAL FAIL"),
            Self::RowMismatch => write!(f, "ROW MISMATCH"),
            Self::OrderMismatch => write!(f, "ORDER MISMATCH"),
            Self::SqlemmaErrPgOk => write!(f, "SQLEMMA ERR / PG OK"),
            Self::SqlemmaOkPgErr => write!(f, "SQLEMMA OK / PG ERR"),
        }
    }
}

/// One recorded finding from replaying a PostgreSQL regression file.
#[derive(Clone, Debug)]
pub struct RegressFinding {
    pub file: String,
    pub index: usize,
    pub kind: RegressFindingKind,
    pub sql: String,
    pub sqlemma: String,
    pub postgres: String,
}

/// Aggregate summary of a PostgreSQL regression replay run.
#[derive(Clone, Debug, Default)]
pub struct RegressReport {
    pub files: usize,
    pub skipped_non_utf8: usize,
    pub pass: usize,
    pub error_free_count: usize,
    pub rewrite: RewriteStats,
    pub unsupported: usize,
    pub unsupported_by_reason: BTreeMap<String, usize>,
    pub findings: Vec<RegressFinding>,
}

impl RegressReport {
    #[must_use]
    fn count_kind(&self, kind: RegressFindingKind) -> usize {
        self.findings.iter().filter(|f| f.kind == kind).count()
    }
}

/// Lexer state for [`split_pg_script`].
enum LexMode {
    Normal,
    LineComment,
    BlockComment(usize),
    SingleQuote { escape: bool },
    DoubleQuote,
    DollarQuote(String),
}

/// Split a PostgreSQL regression script into meta-commands, `COPY ... FROM stdin` blocks,
/// and top-level SQL statements.
///
/// Handles `--` line comments, nested `/* ... */` block comments, `'...'` and `E'...'` strings,
/// `"..."` quoted identifiers, and `$tag$...$tag$` dollar-quoted strings.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass lexer state machine for PostgreSQL script syntax"
)]
fn split_pg_script(input: &str) -> Vec<PgScriptItem> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i: usize = 0;
    let mut items = Vec::new();
    let mut buf = String::new();
    let mut has_code = false;
    let mut at_line_start = true;
    let mut mode = LexMode::Normal;

    while i < len {
        let Some(&b) = bytes.get(i) else {
            break;
        };

        match &mut mode {
            LexMode::LineComment => {
                let ch = next_char(input, &mut i);
                buf.push(ch);
                if ch == '\n' {
                    mode = LexMode::Normal;
                    at_line_start = true;
                }
            }
            LexMode::BlockComment(depth) => {
                if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    *depth += 1;
                    buf.push_str("/*");
                    i += 2;
                    at_line_start = false;
                } else if b == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    *depth -= 1;
                    buf.push_str("*/");
                    i += 2;
                    at_line_start = false;
                    if *depth == 0 {
                        mode = LexMode::Normal;
                    }
                } else {
                    let ch = next_char(input, &mut i);
                    buf.push(ch);
                    if ch == '\n' {
                        at_line_start = true;
                    }
                }
            }
            LexMode::SingleQuote { escape } => {
                if *escape && b == b'\\' && i + 1 < len {
                    buf.push('\\');
                    i += 1;
                    let escaped = next_char(input, &mut i);
                    buf.push(escaped);
                    at_line_start = escaped == '\n';
                } else if b == b'\'' {
                    buf.push('\'');
                    i += 1;
                    if bytes.get(i) == Some(&b'\'') {
                        buf.push('\'');
                        i += 1;
                    } else {
                        mode = LexMode::Normal;
                    }
                    at_line_start = false;
                } else {
                    let ch = next_char(input, &mut i);
                    buf.push(ch);
                    at_line_start = ch == '\n';
                }
            }
            LexMode::DoubleQuote => {
                if b == b'"' {
                    buf.push('"');
                    i += 1;
                    if bytes.get(i) == Some(&b'"') {
                        buf.push('"');
                        i += 1;
                    } else {
                        mode = LexMode::Normal;
                    }
                    at_line_start = false;
                } else {
                    let ch = next_char(input, &mut i);
                    buf.push(ch);
                    at_line_start = ch == '\n';
                }
            }
            LexMode::DollarQuote(tag) => {
                if b == b'$'
                    && input
                        .get(i..)
                        .is_some_and(|rest| rest.starts_with(tag.as_str()))
                {
                    buf.push_str(tag);
                    i += tag.len();
                    mode = LexMode::Normal;
                    at_line_start = false;
                } else {
                    let ch = next_char(input, &mut i);
                    buf.push(ch);
                    at_line_start = ch == '\n';
                }
            }
            LexMode::Normal => {
                // Top-level state: check for leading psql meta-command (`\...`) at start of a line.
                if at_line_start {
                    let ws_end = skip_horiz_ws(bytes, i);
                    if bytes.get(ws_end) == Some(&b'\\') {
                        // Flush any pending SQL statement before the meta-command.
                        if has_code {
                            let trimmed = buf.trim().to_owned();
                            if !trimmed.is_empty() {
                                items.push(PgScriptItem::Sql(trimmed));
                            }
                            buf.clear();
                            has_code = false;
                        } else {
                            buf.clear();
                        }
                        let line_end = find_line_end(bytes, ws_end);
                        let meta_line = input
                            .get(ws_end..line_end)
                            .unwrap_or("")
                            .trim_end_matches('\r')
                            .to_owned();
                        items.push(PgScriptItem::Meta(meta_line));
                        i = if bytes.get(line_end) == Some(&b'\n') {
                            line_end + 1
                        } else {
                            line_end
                        };
                        at_line_start = true;
                        continue;
                    }
                }

                // Start of line comment `--`.
                if b == b'-' && bytes.get(i + 1) == Some(&b'-') {
                    mode = LexMode::LineComment;
                    buf.push_str("--");
                    i += 2;
                    at_line_start = false;
                    continue;
                }

                // Start of nested block comment `/*`.
                if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    mode = LexMode::BlockComment(1);
                    buf.push_str("/*");
                    i += 2;
                    at_line_start = false;
                    continue;
                }

                // Start of single-quoted string (`'...'` or `E'...'` / `e'...'`).
                if b == b'\'' {
                    let escape = is_escape_string_prefix(&buf);
                    mode = LexMode::SingleQuote { escape };
                    buf.push('\'');
                    i += 1;
                    has_code = true;
                    at_line_start = false;
                    continue;
                }

                // Start of double-quoted identifier.
                if b == b'"' {
                    mode = LexMode::DoubleQuote;
                    buf.push('"');
                    i += 1;
                    has_code = true;
                    at_line_start = false;
                    continue;
                }

                // Start of dollar-quoted string (`$tag$`).
                if b == b'$'
                    && let Some(tag) = match_dollar_tag(input, i)
                {
                    buf.push_str(&tag);
                    i += tag.len();
                    mode = LexMode::DollarQuote(tag);
                    has_code = true;
                    at_line_start = false;
                    continue;
                }

                // Statement terminator `;`.
                if b == b';' {
                    i += 1;
                    if has_code {
                        let sql = buf.trim().to_owned();
                        buf.clear();
                        has_code = false;
                        if is_copy_from_stdin(&sql) {
                            // Advance past any trailing whitespace/comment on the same line as `;`.
                            let line_end = find_line_end(bytes, i);
                            i = if bytes.get(line_end) == Some(&b'\n') {
                                line_end + 1
                            } else {
                                line_end
                            };
                            let rows_tsv = consume_copy_stdin_rows(input, &mut i);
                            items.push(PgScriptItem::CopyStdin { sql, rows_tsv });
                            at_line_start = true;
                            continue;
                        }
                        if !sql.is_empty() {
                            items.push(PgScriptItem::Sql(sql));
                        }
                    } else {
                        buf.clear();
                    }
                    at_line_start = false;
                    continue;
                }

                let ch = next_char(input, &mut i);
                buf.push(ch);
                if ch == '\n' {
                    at_line_start = true;
                } else if !ch.is_ascii_whitespace() {
                    has_code = true;
                    at_line_start = false;
                }
            }
        }
    }

    if has_code {
        let trimmed = buf.trim().to_owned();
        if !trimmed.is_empty() {
            items.push(PgScriptItem::Sql(trimmed));
        }
    }

    items
}

fn next_char(input: &str, idx: &mut usize) -> char {
    if let Some(ch) = input.get(*idx..).and_then(|s| s.chars().next()) {
        *idx += ch.len_utf8();
        ch
    } else {
        *idx = input.len();
        '\0'
    }
}

fn skip_horiz_ws(bytes: &[u8], mut i: usize) -> usize {
    while let Some(&b) = bytes.get(i) {
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
        } else {
            break;
        }
    }
    i
}

fn find_line_end(bytes: &[u8], mut i: usize) -> usize {
    while let Some(&b) = bytes.get(i) {
        if b == b'\n' {
            return i;
        }
        i += 1;
    }
    bytes.len()
}

/// Returns `true` if `buf` ends with a standalone `E` or `e` (not part of a longer identifier),
/// indicating a PostgreSQL `E'...'` escape string literal.
fn is_escape_string_prefix(buf: &str) -> bool {
    let bytes = buf.as_bytes();
    let Some(&last) = bytes.last() else {
        return false;
    };
    if last != b'E' && last != b'e' {
        return false;
    }
    match bytes.len().checked_sub(2).and_then(|idx| bytes.get(idx)) {
        None => true,
        Some(&prev) => !(prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'$'),
    }
}

/// If `input[start..]` begins with a valid PostgreSQL dollar-quote delimiter (`$$` or `$tag$`),
/// returns that delimiter string. Positional parameters like `$1` are rejected.
fn match_dollar_tag(input: &str, start: usize) -> Option<String> {
    let rest = input.get(start..)?;
    let mut chars = rest.char_indices();
    if chars.next()?.1 != '$' {
        return None;
    }
    let mut first_in_tag = true;
    for (rel_idx, ch) in chars {
        if ch == '$' {
            return rest.get(..=rel_idx).map(str::to_owned);
        }
        if first_in_tag {
            if !(ch.is_ascii_alphabetic() || ch == '_' || !ch.is_ascii()) {
                return None;
            }
            first_in_tag = false;
        } else if !(ch.is_ascii_alphanumeric() || ch == '_' || !ch.is_ascii()) {
            return None;
        }
    }
    None
}

/// Consume lines of `COPY ... FROM stdin` data until a line equal to `\.` (or EOF).
fn consume_copy_stdin_rows(input: &str, idx: &mut usize) -> Vec<String> {
    let bytes = input.as_bytes();
    let mut rows = Vec::new();
    while *idx < bytes.len() {
        let line_end = find_line_end(bytes, *idx);
        let line = input
            .get(*idx..line_end)
            .unwrap_or("")
            .trim_end_matches('\r');
        *idx = if bytes.get(line_end) == Some(&b'\n') {
            line_end + 1
        } else {
            line_end
        };
        if line == "\\." {
            break;
        }
        rows.push(line.to_owned());
    }
    rows
}

/// Tokenize the leading/top-level words of a SQL statement, skipping `--` and `/* ... */`
/// comments. Used for lightweight classification (e.g. `COPY ... FROM stdin` and benign PG
/// control statements) without needing a full AST parse.
fn sql_words(sql: &str) -> Vec<String> {
    let bytes = sql.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut words = Vec::new();
    while i < len {
        let Some(&b) = bytes.get(i) else {
            break;
        };
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'-' && bytes.get(i + 1) == Some(&b'-') {
            i = find_line_end(bytes, i + 2);
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut depth: usize = 1;
            while i < len && depth > 0 {
                if bytes.get(i) == Some(&b'/') && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes.get(i) == Some(&b'*') && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b == b'\'' {
            let start = i;
            i += 1;
            while i < len {
                if bytes.get(i) == Some(&b'\'') {
                    i += 1;
                    if bytes.get(i) == Some(&b'\'') {
                        i += 1;
                    } else {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            if let Some(tok) = sql.get(start..i) {
                words.push(tok.to_owned());
            }
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes.get(i) == Some(&b'"') {
                    i += 1;
                    if bytes.get(i) == Some(&b'"') {
                        i += 1;
                    } else {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            if let Some(tok) = sql.get(start..i) {
                words.push(tok.to_owned());
            }
            continue;
        }
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'$' {
            let start = i;
            i += 1;
            while let Some(&c) = bytes.get(i) {
                if c.is_ascii_alphanumeric() || c == b'_' || c == b'$' {
                    i += 1;
                } else {
                    break;
                }
            }
            if let Some(tok) = sql.get(start..i) {
                words.push(tok.to_owned());
            }
            continue;
        }
        if let Some(tok) = sql.get(i..=i) {
            words.push(tok.to_owned());
        }
        i += 1;
    }
    words
}

/// Returns `true` if `sql` is a `COPY ... FROM stdin` statement.
#[must_use]
fn is_copy_from_stdin(sql: &str) -> bool {
    let words = sql_words(sql);
    if !words
        .first()
        .is_some_and(|w| w.eq_ignore_ascii_case("copy"))
    {
        return false;
    }
    words.windows(2).any(|pair| {
        pair.first().is_some_and(|a| a.eq_ignore_ascii_case("from"))
            && pair.get(1).is_some_and(|b| b.eq_ignore_ascii_case("stdin"))
    })
}

fn is_dml_keyword(w: &str) -> bool {
    w.eq_ignore_ascii_case("insert")
        || w.eq_ignore_ascii_case("update")
        || w.eq_ignore_ascii_case("delete")
        || w.eq_ignore_ascii_case("merge")
}

/// Returns `true` when a `WITH ...` statement is a read-only query (neither a data-modifying
/// CTE body nor a `WITH ... INSERT/UPDATE/DELETE/MERGE` main statement).
fn is_readonly_with_query(words: &[String]) -> bool {
    let mut depth: usize = 0;
    let mut i = 1;
    if words
        .get(i)
        .is_some_and(|w| w.eq_ignore_ascii_case("recursive"))
    {
        i += 1;
    }
    let mut saw_cte_body = false;
    while let Some(w) = words.get(i) {
        if w == "(" {
            depth += 1;
            if words.get(i + 1).is_some_and(|next| is_dml_keyword(next)) {
                return false;
            }
        } else if w == ")" {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                saw_cte_body = true;
            }
        } else if depth == 0 && saw_cte_body {
            if w == "," {
                saw_cte_body = false;
            } else if is_dml_keyword(w) {
                return false;
            } else if w.eq_ignore_ascii_case("select")
                || w.eq_ignore_ascii_case("values")
                || w.eq_ignore_ascii_case("table")
            {
                return true;
            }
        }
        i += 1;
    }
    true
}

/// Returns `true` if `sql` looks like a read-only top-level query (`SELECT`, read-only `WITH`,
/// `VALUES`, `TABLE`, or parenthesized query). Data-modifying CTEs (`WITH ... INSERT/UPDATE/DELETE`)
/// return `false`.
fn is_query_sql(sql: &str) -> bool {
    let words = sql_words(sql);
    let Some(first) = words.first().map(String::as_str) else {
        return false;
    };
    if first.eq_ignore_ascii_case("with") {
        return is_readonly_with_query(&words);
    }
    first.eq_ignore_ascii_case("select")
        || first.eq_ignore_ascii_case("values")
        || first.eq_ignore_ascii_case("table")
        || first == "("
}

/// Returns `true` if `sql` is a benign PostgreSQL control/utility statement that must NOT
/// globally poison `Catalog` when skipped.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "declarative table of benign PostgreSQL control/utility keywords"
)]
fn is_benign_pg_sql(sql: &str) -> bool {
    let words = sql_words(sql);
    let Some(w0) = words.first().map(|s| s.to_ascii_lowercase()) else {
        return true;
    };
    let w1 = words.get(1).map(|s| s.to_ascii_lowercase());
    let w2 = words.get(2).map(|s| s.to_ascii_lowercase());
    let w3 = words.get(3).map(|s| s.to_ascii_lowercase());

    match w0.as_str() {
        "set" | "reset" | "vacuum" | "analyze" | "analyse" | "explain" | "begin" | "start"
        | "commit" | "end" | "rollback" | "abort" | "savepoint" | "release" | "comment"
        | "grant" | "revoke" | "do" | "show" | "discard" | "deallocate" | "prepare" | "listen"
        | "unlisten" | "notify" | "checkpoint" | "cluster" | "reindex" | "lock" | "declare"
        | "fetch" | "move" | "close" | "security" => true,
        "create" => {
            let kind = match (w1.as_deref(), w2.as_deref(), w3.as_deref()) {
                (Some("or"), Some("replace"), Some(k))
                | (Some("unique"), Some(k), _)
                | (Some(k), _, _) => Some(k),
                (None, _, _) => None,
            };
            matches!(
                kind,
                Some(
                    "index"
                        | "function"
                        | "procedure"
                        | "aggregate"
                        | "operator"
                        | "type"
                        | "domain"
                        | "cast"
                        | "collation"
                        | "sequence"
                        | "schema"
                        | "extension"
                        | "role"
                        | "user"
                        | "group"
                        | "policy"
                        | "rule"
                        | "trigger"
                        | "text"
                        | "conversion"
                        | "tablespace"
                        | "access"
                        | "statistics"
                        | "publication"
                        | "subscription"
                        | "event"
                        | "foreign"
                        | "server"
                        | "transform"
                )
            )
        }
        "drop" => matches!(
            w1.as_deref(),
            Some(
                "index"
                    | "function"
                    | "procedure"
                    | "aggregate"
                    | "operator"
                    | "type"
                    | "domain"
                    | "cast"
                    | "collation"
                    | "sequence"
                    | "schema"
                    | "extension"
                    | "role"
                    | "user"
                    | "group"
                    | "policy"
                    | "rule"
                    | "trigger"
                    | "statistics"
                    | "tablespace"
                    | "owned"
                    | "publication"
                    | "subscription"
                    | "event"
                    | "foreign"
                    | "server"
                    | "transform"
            )
        ),
        "alter" => matches!(
            w1.as_deref(),
            Some(
                "index"
                    | "function"
                    | "procedure"
                    | "aggregate"
                    | "operator"
                    | "type"
                    | "domain"
                    | "collation"
                    | "sequence"
                    | "schema"
                    | "extension"
                    | "role"
                    | "user"
                    | "group"
                    | "policy"
                    | "rule"
                    | "trigger"
                    | "statistics"
                    | "tablespace"
                    | "system"
                    | "database"
                    | "default"
            )
        ),
        _ => false,
    }
}

/// Normalize a SQL identifier token (unquoted -> lowercase, `"quoted"` -> unescaped inner text).
fn normalize_ident_token(tok: &str) -> String {
    if let Some(inner) = tok.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        inner.replace("\"\"", "\"")
    } else {
        tok.to_ascii_lowercase()
    }
}

/// Parse a possibly schema-qualified table name starting at `words[idx]`, returning
/// `(normalized_table_name, next_index)`.
fn parse_qualified_table_at(words: &[String], mut idx: usize) -> Option<(String, usize)> {
    let mut tok = words.get(idx)?;
    if matches!(tok.as_str(), "(" | ";" | "," | ".") {
        return None;
    }
    idx += 1;
    while words.get(idx).map(String::as_str) == Some(".") {
        let next_tok = words.get(idx + 1)?;
        if matches!(next_tok.as_str(), "(" | ";" | "," | ".") {
            return None;
        }
        tok = next_tok;
        idx += 2;
    }
    Some((normalize_ident_token(tok), idx))
}

fn target_table_start_index(words: &[String], w0: &str) -> Option<usize> {
    match w0 {
        "insert" => Some(
            if words.get(1).is_some_and(|w| w.eq_ignore_ascii_case("into")) {
                2
            } else {
                1
            },
        ),
        "update" => Some(
            if words.get(1).is_some_and(|w| w.eq_ignore_ascii_case("only")) {
                2
            } else {
                1
            },
        ),
        "delete" => {
            let mut k = 1;
            if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("from")) {
                k += 1;
            }
            if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("only")) {
                k += 1;
            }
            Some(k)
        }
        "alter" | "truncate" | "drop" => {
            let mut k = 1;
            if words
                .get(k)
                .is_some_and(|w| w.eq_ignore_ascii_case("table"))
            {
                k += 1;
            }
            if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("if"))
                && words
                    .get(k + 1)
                    .is_some_and(|w| w.eq_ignore_ascii_case("exists"))
            {
                k += 2;
            }
            if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("only")) {
                k += 1;
            }
            Some(k)
        }
        "create" => {
            let mut k = 1;
            while let Some(w) = words.get(k) {
                if w.eq_ignore_ascii_case("temp")
                    || w.eq_ignore_ascii_case("temporary")
                    || w.eq_ignore_ascii_case("unlogged")
                    || w.eq_ignore_ascii_case("or")
                    || w.eq_ignore_ascii_case("replace")
                {
                    k += 1;
                } else {
                    break;
                }
            }
            if !words
                .get(k)
                .is_some_and(|w| w.eq_ignore_ascii_case("table") || w.eq_ignore_ascii_case("view"))
            {
                return None;
            }
            k += 1;
            if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("if"))
                && words
                    .get(k + 1)
                    .is_some_and(|w| w.eq_ignore_ascii_case("not"))
                && words
                    .get(k + 2)
                    .is_some_and(|w| w.eq_ignore_ascii_case("exists"))
            {
                k += 3;
            }
            Some(k)
        }
        "copy" => Some(1),
        _ => None,
    }
}

/// Best-effort extraction of target table names from a DDL/DML SQL statement that failed to
/// parse or returned `Changes::Unknown`, so poisoning stays scoped to those tables.
///
/// Handles schema-qualified names (`public.t` -> `"t"`) and multi-table `DROP TABLE t1, t2` /
/// `TRUNCATE t1, t2` lists.
fn extract_target_tables(sql: &str) -> Vec<String> {
    let words = sql_words(sql);
    let Some(first) = words.first() else {
        return Vec::new();
    };
    let w0 = first.to_ascii_lowercase();
    if w0 == "with" {
        let mut tables = Vec::new();
        for (i, word) in words.iter().enumerate().skip(1) {
            let kw = word.to_ascii_lowercase();
            let offset = match kw.as_str() {
                "insert" | "merge" => words
                    .get(i + 1)
                    .is_some_and(|w| w.eq_ignore_ascii_case("into"))
                    .then(|| {
                        let mut k = i + 2;
                        if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("only")) {
                            k += 1;
                        }
                        k
                    }),
                "update" => Some(
                    if words
                        .get(i + 1)
                        .is_some_and(|w| w.eq_ignore_ascii_case("only"))
                    {
                        i + 2
                    } else {
                        i + 1
                    },
                ),
                "delete" => {
                    let mut k = i + 1;
                    if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("from")) {
                        k += 1;
                    }
                    if words.get(k).is_some_and(|w| w.eq_ignore_ascii_case("only")) {
                        k += 1;
                    }
                    Some(k)
                }
                _ => None,
            };
            if let Some(idx) = offset
                && let Some((tbl, _)) = parse_qualified_table_at(&words, idx)
                && !tables.contains(&tbl)
            {
                tables.push(tbl);
            }
        }
        return tables;
    }
    let multi_table = matches!(w0.as_str(), "drop" | "truncate");
    let Some(idx) = target_table_start_index(&words, &w0) else {
        return Vec::new();
    };
    let Some((first_tbl, mut next)) = parse_qualified_table_at(&words, idx) else {
        return Vec::new();
    };
    let mut tables = vec![first_tbl];
    if multi_table {
        while words.get(next).map(String::as_str) == Some(",") {
            next += 1;
            if words
                .get(next)
                .is_some_and(|w| w.eq_ignore_ascii_case("only"))
            {
                next += 1;
            }
            let Some((tbl, after)) = parse_qualified_table_at(&words, next) else {
                break;
            };
            tables.push(tbl);
            next = after;
        }
    }
    tables
}

/// Strip `temporary = true` from `CREATE TEMP TABLE` so `sqlemma`'s front end accepts it while
/// `psql` still receives the original `CREATE TEMP TABLE` SQL.
#[must_use]
fn normalize_for_sqlemma(stmt: &Statement) -> Statement {
    let mut cloned = stmt.clone();
    if let Statement::CreateTable(ct) = &mut cloned
        && ct.temporary
    {
        ct.temporary = false;
    }
    cloned
}

/// Parsed header of a simple `COPY <table> [(col1, col2, ...)] FROM stdin [NULL '...']`.
struct CopyHeader {
    table: String,
    columns: Vec<String>,
    null_marker: String,
}

fn parse_copy_header(sql: &str) -> Option<CopyHeader> {
    let words = sql_words(sql);
    if !words.first()?.eq_ignore_ascii_case("copy") {
        return None;
    }
    let table_tok = words.get(1)?;
    if table_tok == "(" {
        return None;
    }
    let table = normalize_ident_token(table_tok);
    let mut k = 2;
    let mut columns = Vec::new();
    if words.get(k).map(String::as_str) == Some("(") {
        k += 1;
        while let Some(tok) = words.get(k) {
            if tok == ")" {
                k += 1;
                break;
            }
            if tok != "," {
                columns.push(normalize_ident_token(tok));
            }
            k += 1;
        }
    }
    if !words.get(k)?.eq_ignore_ascii_case("from") {
        return None;
    }
    k += 1;
    if !words.get(k)?.eq_ignore_ascii_case("stdin") {
        return None;
    }
    k += 1;
    let mut null_marker = String::from("\\N");
    while let Some(tok) = words.get(k) {
        if tok.eq_ignore_ascii_case("null")
            && let Some(lit) = words.get(k + 1)
            && let Some(inner) = lit.strip_prefix('\'').and_then(|s| s.strip_suffix('\''))
        {
            null_marker = inner.replace("''", "'");
            k += 2;
        } else {
            return None;
        }
    }
    Some(CopyHeader {
        table,
        columns,
        null_marker,
    })
}

fn is_numeric_type(ty: TypeName) -> bool {
    matches!(
        ty,
        TypeName::Int
            | TypeName::Int2
            | TypeName::Int4
            | TypeName::Float4
            | TypeName::Real
            | TypeName::Numeric
    )
}

/// Convert a simple `COPY tbl [(cols)] FROM stdin` block into an `INSERT INTO tbl [(cols)] VALUES ...`
/// SQL statement using `table_cols` from `Catalog` so only numeric target columns emit bare
/// numeric literals while `TEXT`/`BPCHAR` columns stay single-quoted.
fn copy_stdin_to_insert(
    header: &CopyHeader,
    table_cols: &[Column],
    rows_tsv: &[String],
) -> Option<String> {
    if rows_tsv.is_empty() {
        return None;
    }
    let target_types: Vec<TypeName> = if header.columns.is_empty() {
        table_cols.iter().map(|c| c.ty).collect()
    } else {
        header
            .columns
            .iter()
            .map(|name| table_cols.iter().find(|c| c.name == *name).map(|c| c.ty))
            .collect::<Option<Vec<_>>>()?
    };
    let mut sql = format!("INSERT INTO {}", header.table);
    if !header.columns.is_empty() {
        sql.push_str(" (");
        sql.push_str(&header.columns.join(", "));
        sql.push(')');
    }
    sql.push_str(" VALUES ");
    for (row_idx, row) in rows_tsv.iter().enumerate() {
        if row_idx > 0 {
            sql.push_str(", ");
        }
        sql.push('(');
        for (col_idx, field) in row.split('\t').enumerate() {
            if col_idx > 0 {
                sql.push_str(", ");
            }
            if field == header.null_marker {
                sql.push_str("NULL");
            } else {
                let unescaped = unescape_pg_copy_field(field);
                let is_numeric_col = target_types
                    .get(col_idx)
                    .is_some_and(|&ty| is_numeric_type(ty));
                if is_numeric_col && is_bare_numeric_literal(&unescaped) {
                    sql.push_str(&unescaped);
                } else {
                    sql.push('\'');
                    sql.push_str(&unescaped.replace('\'', "''"));
                    sql.push('\'');
                }
            }
        }
        sql.push(')');
    }
    Some(sql)
}

fn unescape_pg_copy_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('b') => out.push('\x08'),
                Some('f') => out.push('\x0c'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('v') => out.push('\x0b'),
                Some(other) => out.push(other),
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn is_bare_numeric_literal(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    let body = s.strip_prefix('-').unwrap_or(s);
    if body.is_empty() {
        return false;
    }
    let mut seen_dot = false;
    let mut has_digit = false;
    for ch in body.chars() {
        if ch.is_ascii_digit() {
            has_digit = true;
        } else if ch == '.' && !seen_dot {
            seen_dot = true;
        } else {
            return false;
        }
    }
    has_digit
}

/// Persistent `psql` session for a single regression file, running inside one rolled-back
/// transaction with per-statement `SAVEPOINT` isolation.
struct PersistentPsqlSession {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl PersistentPsqlSession {
    /// Start a new persistent `psql` session and initialize its transaction and output styles.
    fn start(psql: &Path, url: &str) -> Result<Self, DiffPgError> {
        let mut child = Command::new(psql)
            .arg("-X")
            .arg("--no-psqlrc")
            .arg("-q")
            .arg("-A")
            .arg("-t")
            .arg("-P")
            .arg(format!("fieldsep={PSQL_FIELD_SEP}"))
            .arg("-P")
            .arg(format!("recordsep={PSQL_RECORD_SEP}"))
            .arg("-P")
            .arg(format!("null={PSQL_NULL_SENTINEL}"))
            .arg("--dbname")
            .arg(url)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|source| DiffPgError::Spawn {
                program: psql.display().to_string(),
                source,
            })?;

        let stdin = child.stdin.take();
        let stdout = child.stdout.take().ok_or_else(|| {
            DiffPgError::Io(std::io::Error::other("psql stdout pipe unavailable"))
        })?;
        let mut session = Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
        };
        session.init_transaction()?;
        Ok(session)
    }

    fn init_transaction(&mut self) -> Result<(), DiffPgError> {
        let Some(stdin) = self.stdin.as_mut() else {
            return Err(DiffPgError::Io(std::io::Error::other(
                "psql stdin closed during init",
            )));
        };
        writeln!(
            stdin,
            "BEGIN;\nSET LOCAL DateStyle = 'ISO, YMD';\nSET LOCAL IntervalStyle = 'iso_8601';\nSET LOCAL TimeZone = 'UTC';\n\\echo {PSQL_END_SENTINEL}"
        )?;
        stdin.flush()?;
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line)?;
            if n == 0 {
                return Err(DiffPgError::Io(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "psql exited during transaction init",
                )));
            }
            if line.trim_end_matches(['\r', '\n']) == PSQL_END_SENTINEL {
                return Ok(());
            }
        }
    }

    /// Execute a DDL/DML statement inside a `SAVEPOINT`. On error, rolls back to the savepoint
    /// and returns `Ok(Err(message))`; on success, releases the savepoint and returns `Ok(Ok(()))`.
    fn exec_dml(&mut self, sql: &str) -> Result<Result<(), String>, DiffPgError> {
        let body = sql.trim_end().trim_end_matches(';');
        let Some(stdin) = self.stdin.as_mut() else {
            return Err(DiffPgError::Io(std::io::Error::other("psql stdin closed")));
        };
        writeln!(
            stdin,
            "SAVEPOINT sp;\n{body}\n;\n\\if :ERROR\n\\echo {PSQL_ERR_SENTINEL}\n\\echo :LAST_ERROR_MESSAGE\nROLLBACK TO SAVEPOINT sp;\nRELEASE SAVEPOINT sp;\n\\else\n\\echo {PSQL_OK_SENTINEL}\nRELEASE SAVEPOINT sp;\n\\endif\n\\echo {PSQL_END_SENTINEL}"
        )?;
        stdin.flush()?;
        match self.read_framed_response()? {
            PgOutcome::Rows(_) => Ok(Ok(())),
            PgOutcome::Error(err) => Ok(Err(err)),
        }
    }

    /// Execute a read-only query inside a `SAVEPOINT` (always rolled back after execution).
    fn exec_query(&mut self, sql: &str) -> Result<PgOutcome, DiffPgError> {
        let body = sql.trim_end().trim_end_matches(';');
        let Some(stdin) = self.stdin.as_mut() else {
            return Err(DiffPgError::Io(std::io::Error::other("psql stdin closed")));
        };
        writeln!(
            stdin,
            "SAVEPOINT sp;\n{body}\n;\n\\if :ERROR\n\\echo {PSQL_ERR_SENTINEL}\n\\echo :LAST_ERROR_MESSAGE\n\\else\n\\echo {PSQL_OK_SENTINEL} :ROW_COUNT\n\\endif\nROLLBACK TO SAVEPOINT sp;\nRELEASE SAVEPOINT sp;\n\\echo {PSQL_END_SENTINEL}"
        )?;
        stdin.flush()?;
        self.read_framed_response()
    }

    fn read_framed_response(&mut self) -> Result<PgOutcome, DiffPgError> {
        enum FrameState {
            ReadingOutput,
            SawOk(Option<usize>),
            SawErr,
        }

        let mut output_buf = String::new();
        let mut err_buf = String::new();
        let mut state = FrameState::ReadingOutput;
        let mut line = String::new();
        loop {
            line.clear();
            let n = self.stdout.read_line(&mut line)?;
            if n == 0 {
                return Err(DiffPgError::Io(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "psql exited unexpectedly while reading response",
                )));
            }
            let trimmed = line.trim_end_matches(['\r', '\n']);
            if trimmed == PSQL_END_SENTINEL {
                break;
            }
            match state {
                FrameState::ReadingOutput => {
                    if let Some(rest) = trimmed.strip_prefix(PSQL_OK_SENTINEL)
                        && (rest.is_empty() || rest.starts_with(' '))
                    {
                        state = FrameState::SawOk(rest.trim().parse::<usize>().ok());
                    } else if trimmed == PSQL_ERR_SENTINEL {
                        state = FrameState::SawErr;
                    } else {
                        output_buf.push_str(&line);
                    }
                }
                FrameState::SawErr => err_buf.push_str(&line),
                FrameState::SawOk(_) => {}
            }
        }
        match state {
            FrameState::SawErr => Ok(PgOutcome::Error(err_buf.trim().to_owned())),
            FrameState::SawOk(row_count) => {
                Ok(PgOutcome::Rows(parse_psql_rows(&output_buf, row_count)))
            }
            FrameState::ReadingOutput => Ok(PgOutcome::Rows(parse_psql_rows(&output_buf, None))),
        }
    }
}

/// Parse `psql -A -t` stdout into rows, preserving 0-column result sets (`SELECT`,
/// `SELECT UNION SELECT`, etc.) where `psql -A -t` emits zero bytes despite `:ROW_COUNT > 0`.
#[must_use]
fn parse_psql_rows(output_buf: &str, row_count: Option<usize>) -> Vec<Vec<Option<String>>> {
    if output_buf.is_empty() {
        return vec![Vec::new(); row_count.unwrap_or(0)];
    }
    PsqlOracle::parse_output(output_buf)
}

/// Classify a row-vs-row comparison between `sqlemma` and PostgreSQL without weakening
/// `result_sets_match`. Returns `None` on match, `Some(OrderMismatch)` when an `ORDER BY` query
/// is bag-equal but ordered differently, and `Some(RowMismatch)` otherwise.
#[must_use]
fn classify_row_comparison(
    sq_rows: &[Vec<crate::protocol::Value>],
    types: &[crate::raw::TypeName],
    pg_rows: &[Vec<Option<String>>],
    ordered: bool,
) -> Option<RegressFindingKind> {
    if result_sets_match(sq_rows, types, pg_rows, ordered) {
        None
    } else if ordered && result_sets_match(sq_rows, types, pg_rows, false) {
        Some(RegressFindingKind::OrderMismatch)
    } else {
        Some(RegressFindingKind::RowMismatch)
    }
}

impl Drop for PersistentPsqlSession {
    fn drop(&mut self) {
        if let Some(mut stdin) = self.stdin.take() {
            let _ = writeln!(stdin, "ROLLBACK;\n\\q");
            let _ = stdin.flush();
        }
        let _ = self.child.wait();
    }
}

/// Discover `.sql` files to replay under `regress_dir/sql/`.
pub fn resolve_regress_files(
    regress_dir: &Path,
    explicit_files: Option<&str>,
    all_regress: bool,
) -> Result<Vec<(String, PathBuf)>, std::io::Error> {
    let sql_dir = regress_dir.join("sql");
    if let Some(list) = explicit_files {
        let mut out = Vec::new();
        for raw in list.split(',') {
            let name = raw.trim();
            if name.is_empty() {
                continue;
            }
            let file_name = if Path::new(name)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("sql"))
            {
                name.to_owned()
            } else {
                format!("{name}.sql")
            };
            out.push((file_name.clone(), sql_dir.join(&file_name)));
        }
        return Ok(out);
    }
    if all_regress {
        let mut out = Vec::new();
        for entry in std::fs::read_dir(&sql_dir)? {
            let entry = entry?;
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) == Some("sql")
                && let Some(name) = path.file_name().and_then(|n| n.to_str())
            {
                out.push((name.to_owned(), path));
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        return Ok(out);
    }
    Ok(DEFAULT_REGRESS_FILES
        .iter()
        .map(|name| ((*name).to_owned(), sql_dir.join(name)))
        .collect())
}

/// Replay a list of PostgreSQL regression `.sql` files against `runner` and live PostgreSQL.
///
/// Non-UTF-8 files (e.g. `collate.windows.win1252.sql`) are skipped and counted in
/// `report.skipped_non_utf8` rather than aborting the run.
pub fn run_regress_files(
    runner: &mut Runner,
    psql: &Path,
    pg_url: &str,
    files: &[(String, PathBuf)],
    rewrite: bool,
) -> Result<RegressReport, DiffPgError> {
    let mut report = RegressReport::default();
    for (name, path) in files {
        let bytes = std::fs::read(path)?;
        let Ok(content) = String::from_utf8(bytes) else {
            report.skipped_non_utf8 += 1;
            continue;
        };
        replay_one_file(runner, psql, pg_url, name, &content, rewrite, &mut report)?;
        report.files += 1;
    }
    Ok(report)
}

fn record_unsupported(report: &mut RegressReport, reason: String) {
    report.unsupported += 1;
    *report.unsupported_by_reason.entry(reason).or_insert(0) += 1;
}

/// Result of applying an already-planned DDL/DML change to both `psql` and `sqlemma-run`.
enum DmlOutcome {
    Applied,
    PgRejected,
    SqlemmaFailed,
}

/// Apply an already-planned `Action::Apply { change, edit }` to `psql`, `sqlemma-run`, and
/// `Catalog`, keeping all three in sync.
///
/// Runs `psql` first so intentionally invalid PG regress `INSERT`s roll back cleanly without
/// mutating either engine.
fn exec_planned_dml(
    runner: &mut Runner,
    session: &mut PersistentPsqlSession,
    cat: &mut Catalog,
    pg_sql: &str,
    change: Option<Change>,
    edit: Edit,
) -> Result<DmlOutcome, DiffPgError> {
    if session.exec_dml(pg_sql)?.is_err() {
        return Ok(DmlOutcome::PgRejected);
    }
    if let Some(ch) = change {
        match runner.apply(&ch) {
            Ok(()) => {
                cat.apply(edit);
                Ok(DmlOutcome::Applied)
            }
            Err(
                EngineError::RuntimeError
                | EngineError::Unsupported(_)
                | EngineError::Fail(_)
                | EngineError::TooLarge,
            ) => Ok(DmlOutcome::SqlemmaFailed),
            Err(other) => Err(DiffPgError::Runner(other)),
        }
    } else {
        cat.apply(edit);
        Ok(DmlOutcome::Applied)
    }
}

/// Poison `changes` in `Catalog` without ever globally poisoning on benign PG control statements.
fn poison_scoped(cat: &mut Catalog, changes: &Changes, sql: &str, cause: &str) {
    match changes {
        Changes::Nothing => {}
        Changes::Tables(names) => cat.poison(&Changes::Tables(names.clone()), cause),
        Changes::Unknown => poison_unparsed_dml(cat, sql, cause),
    }
}

fn poison_unparsed_dml(cat: &mut Catalog, sql: &str, cause: &str) {
    if !is_benign_pg_sql(sql) {
        let tbls = extract_target_tables(sql);
        if !tbls.is_empty() {
            cat.poison(&Changes::Tables(tbls), cause);
        }
    }
}

fn init_base_fixtures(
    runner: &mut Runner,
    session: &mut PersistentPsqlSession,
    cat: &mut Catalog,
) -> Result<(), DiffPgError> {
    for stmt_sql in BASE_FIXTURE_STMTS {
        let Ok(stmt) = parse_statement(stmt_sql) else {
            continue;
        };
        let planned = plan_statement(cat, &stmt);
        if let Action::Apply { change, edit } = planned.action
            && matches!(
                exec_planned_dml(runner, session, cat, stmt_sql, change, edit)?,
                DmlOutcome::SqlemmaFailed
            )
        {
            poison_scoped(cat, &planned.changes, stmt_sql, "sqlemma apply failed");
        }
    }
    Ok(())
}

fn replay_one_file(
    runner: &mut Runner,
    psql: &Path,
    pg_url: &str,
    file_name: &str,
    content: &str,
    rewrite: bool,
    report: &mut RegressReport,
) -> Result<(), DiffPgError> {
    runner.reset()?;
    let mut cat = Catalog::default();
    let mut session = PersistentPsqlSession::start(psql, pg_url)?;
    init_base_fixtures(runner, &mut session, &mut cat)?;

    let items = split_pg_script(content);
    let mut query_idx: usize = 0;

    for item in items {
        match item {
            PgScriptItem::Meta(_) => {}
            PgScriptItem::CopyStdin { sql, rows_tsv } => {
                handle_copy_stdin(runner, &mut session, &mut cat, &sql, &rows_tsv)?;
            }
            PgScriptItem::Sql(sql) => {
                let stmt = match parse_statement(&sql) {
                    Ok(s) => s,
                    Err(Reject::Unsupported(r)) => {
                        if is_query_sql(&sql) {
                            record_unsupported(report, r);
                        } else {
                            poison_unparsed_dml(&mut cat, &sql, "unparsed DDL/DML");
                        }
                        continue;
                    }
                    Err(Reject::Fail(_)) => {
                        if is_query_sql(&sql) {
                            record_unsupported(report, "parse error".to_owned());
                        } else {
                            poison_unparsed_dml(&mut cat, &sql, "unparsed DDL/DML");
                        }
                        continue;
                    }
                };

                let is_query = matches!(stmt, Statement::Query(_));
                let normalized = normalize_for_sqlemma(&stmt);
                let planned = plan_statement(&cat, &normalized);

                match planned.action {
                    Action::Query(raw_query) => {
                        query_idx += 1;
                        eval_and_compare_query(
                            runner,
                            &mut session,
                            file_name,
                            query_idx,
                            &sql,
                            &raw_query,
                            rewrite,
                            report,
                        )?;
                    }
                    Action::Apply { change, edit } => {
                        if matches!(
                            exec_planned_dml(runner, &mut session, &mut cat, &sql, change, edit)?,
                            DmlOutcome::SqlemmaFailed
                        ) {
                            poison_scoped(&mut cat, &planned.changes, &sql, "sqlemma apply failed");
                        }
                    }
                    Action::Skip { reject, edit } => {
                        cat.apply(edit);
                        if is_query {
                            match reject {
                                Reject::Unsupported(r) => record_unsupported(report, r),
                                Reject::Fail(msg) => {
                                    if msg.starts_with("unknown table ") {
                                        record_unsupported(report, "unknown table".to_owned());
                                    } else {
                                        query_idx += 1;
                                        match session.exec_query(&sql)? {
                                            PgOutcome::Error(_) => report.pass += 1,
                                            PgOutcome::Rows(pg_rows) => {
                                                report.findings.push(RegressFinding {
                                                    file: file_name.to_owned(),
                                                    index: query_idx,
                                                    kind: RegressFindingKind::SqlemmaErrPgOk,
                                                    sql: sql.clone(),
                                                    sqlemma: format!("frontend fail: {msg}"),
                                                    postgres: format!("{pg_rows:?}"),
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        } else if !is_benign_pg_sql(&sql) {
                            let cause = match reject {
                                Reject::Unsupported(r) => r,
                                Reject::Fail(m) => m,
                            };
                            poison_scoped(&mut cat, &planned.changes, &sql, &cause);
                        }
                    }
                }
            }
        }
    }

    Ok(())
}

fn handle_copy_stdin(
    runner: &mut Runner,
    session: &mut PersistentPsqlSession,
    cat: &mut Catalog,
    sql: &str,
    rows_tsv: &[String],
) -> Result<(), DiffPgError> {
    let Some(header) = parse_copy_header(sql) else {
        let tbls = extract_target_tables(sql);
        if !tbls.is_empty() {
            cat.poison(&Changes::Tables(tbls), "COPY FROM stdin");
        }
        return Ok(());
    };
    let Some(CatalogEntry::Table(table_cols)) = cat.get(&header.table) else {
        cat.poison(&Changes::Tables(vec![header.table]), "COPY FROM stdin");
        return Ok(());
    };
    if rows_tsv.is_empty() {
        return Ok(());
    }
    let Some(insert_sql) = copy_stdin_to_insert(&header, table_cols, rows_tsv) else {
        cat.poison(&Changes::Tables(vec![header.table]), "COPY FROM stdin");
        return Ok(());
    };
    let Ok(stmt) = parse_statement(&insert_sql) else {
        cat.poison(&Changes::Tables(vec![header.table]), "COPY FROM stdin");
        return Ok(());
    };
    let planned = plan_statement(cat, &stmt);
    match planned.action {
        Action::Apply { change, edit } => {
            if !matches!(
                exec_planned_dml(runner, session, cat, &insert_sql, change, edit)?,
                DmlOutcome::Applied
            ) {
                cat.poison(&Changes::Tables(vec![header.table]), "COPY FROM stdin");
            }
        }
        Action::Skip { .. } | Action::Query(_) => {
            cat.poison(&Changes::Tables(vec![header.table]), "COPY FROM stdin");
        }
    }
    Ok(())
}

/// Outcome of evaluating the original plan on `sqlemma-run` during regression replay.
#[derive(Debug)]
enum SqRegress {
    Rows(crate::protocol::ResultSet),
    SqlErr(String),
    InternalFail(String),
}

/// Outcome of evaluating the normalized plan on `sqlemma-run` during `--rewrite` replay.
enum NormRegress {
    Rows(crate::protocol::ResultSet),
    SqlErr(String),
    InternalFail(String),
    TooLarge,
}

#[expect(
    clippy::too_many_arguments,
    reason = "per-query regression comparison helper"
)]
#[expect(
    clippy::too_many_lines,
    reason = "three-way comparison between original, normalized, and PostgreSQL outcomes"
)]
fn eval_and_compare_query(
    runner: &mut Runner,
    session: &mut PersistentPsqlSession,
    file_name: &str,
    query_idx: usize,
    sql: &str,
    raw_query: &crate::raw::RawQuery,
    rewrite: bool,
    report: &mut RegressReport,
) -> Result<(), DiffPgError> {
    let sq = match runner.query(raw_query) {
        Ok(res) => SqRegress::Rows(res),
        Err(EngineError::Unsupported(reason)) => {
            record_unsupported(report, reason);
            return Ok(());
        }
        Err(EngineError::TooLarge) => {
            record_unsupported(report, "resource limit".to_owned());
            return Ok(());
        }
        Err(EngineError::RuntimeError) => SqRegress::SqlErr("runtime error".to_owned()),
        Err(EngineError::Fail(msg)) => {
            if super::postgres::is_internal_runner_fail(&msg) {
                SqRegress::InternalFail(msg)
            } else {
                SqRegress::SqlErr(msg)
            }
        }
        Err(other) => return Err(DiffPgError::Runner(other)),
    };

    let norm = if rewrite {
        Some(match runner.query_normalized(raw_query) {
            Ok(res) => NormRegress::Rows(res),
            Err(EngineError::TooLarge) => NormRegress::TooLarge,
            Err(EngineError::RuntimeError) => NormRegress::SqlErr("runtime error".to_owned()),
            Err(EngineError::Fail(msg)) => {
                if super::postgres::is_internal_runner_fail(&msg) {
                    NormRegress::InternalFail(msg)
                } else {
                    NormRegress::SqlErr(msg)
                }
            }
            Err(EngineError::Unsupported(r)) => {
                NormRegress::InternalFail(format!("unsupported after normalize: {r}"))
            }
            Err(other) => return Err(DiffPgError::Runner(other)),
        })
    } else {
        None
    };

    let pg = session.exec_query(sql)?;
    let ordered = !raw_query.order.is_empty();

    let mut failed = false;
    let mut orig_ef_violation = false;
    match (&sq, &pg) {
        (SqRegress::InternalFail(msg), _) => {
            failed = true;
            report.findings.push(RegressFinding {
                file: file_name.to_owned(),
                index: query_idx,
                kind: RegressFindingKind::SqlemmaInternalFail,
                sql: sql.to_owned(),
                sqlemma: msg.clone(),
                postgres: format!("{pg:?}"),
            });
        }
        (SqRegress::SqlErr(_), PgOutcome::Error(_)) => {}
        (SqRegress::SqlErr(sq_err), PgOutcome::Rows(pg_rows)) => {
            failed = true;
            report.findings.push(RegressFinding {
                file: file_name.to_owned(),
                index: query_idx,
                kind: RegressFindingKind::SqlemmaErrPgOk,
                sql: sql.to_owned(),
                sqlemma: sq_err.clone(),
                postgres: format!("{pg_rows:?}"),
            });
        }
        (SqRegress::Rows(res), PgOutcome::Error(pg_err)) => {
            failed = true;
            if res.error_free {
                orig_ef_violation = true;
                report.error_free_count += 1;
                report.findings.push(RegressFinding {
                    file: file_name.to_owned(),
                    index: query_idx,
                    kind: RegressFindingKind::ErrorFreeViolation,
                    sql: sql.to_owned(),
                    sqlemma: format!("rows={:?} (error_free=true)", res.rows),
                    postgres: pg_err.clone(),
                });
            } else {
                report.findings.push(RegressFinding {
                    file: file_name.to_owned(),
                    index: query_idx,
                    kind: RegressFindingKind::SqlemmaOkPgErr,
                    sql: sql.to_owned(),
                    sqlemma: format!("rows={:?} (error_free=false)", res.rows),
                    postgres: pg_err.clone(),
                });
            }
        }
        (SqRegress::Rows(res), PgOutcome::Rows(pg_rows)) => {
            if res.error_free {
                report.error_free_count += 1;
            }
            if let Some(kind) = classify_row_comparison(&res.rows, &res.types, pg_rows, ordered) {
                failed = true;
                report.findings.push(RegressFinding {
                    file: file_name.to_owned(),
                    index: query_idx,
                    kind,
                    sql: sql.to_owned(),
                    sqlemma: format!("{:?}", res.rows),
                    postgres: format!("{pg_rows:?}"),
                });
            }
        }
    }

    if let Some(norm_eval) = norm {
        match norm_eval {
            NormRegress::TooLarge => {
                report.rewrite.too_large += 1;
            }
            NormRegress::Rows(res_norm) => {
                if res_norm.rewritten {
                    report.rewrite.rewritten_count += 1;
                }
                if res_norm.error_free {
                    report.rewrite.error_free_count += 1;
                }
                let bag_same = matches!(
                    &sq,
                    SqRegress::Rows(res) if res.types == res_norm.types && rows_bag_equal(&res.rows, &res_norm.rows)
                );
                if bag_same {
                    match &pg {
                        PgOutcome::Error(pg_err) => {
                            if res_norm.error_free && !orig_ef_violation {
                                failed = true;
                                report.findings.push(RegressFinding {
                                    file: file_name.to_owned(),
                                    index: query_idx,
                                    kind: RegressFindingKind::ErrorFreeViolation,
                                    sql: sql.to_owned(),
                                    sqlemma: format!(
                                        "norm rows={:?} (error_free=true)",
                                        res_norm.rows
                                    ),
                                    postgres: pg_err.clone(),
                                });
                            }
                        }
                        PgOutcome::Rows(pg_rows) => {
                            if !failed
                                && let Some(kind) = classify_row_comparison(
                                    &res_norm.rows,
                                    &res_norm.types,
                                    pg_rows,
                                    ordered,
                                )
                            {
                                failed = true;
                                report.findings.push(RegressFinding {
                                    file: file_name.to_owned(),
                                    index: query_idx,
                                    kind,
                                    sql: sql.to_owned(),
                                    sqlemma: format!("norm={:?}", res_norm.rows),
                                    postgres: format!("{pg_rows:?}"),
                                });
                            }
                        }
                    }
                } else {
                    failed = true;
                    report.findings.push(RegressFinding {
                        file: file_name.to_owned(),
                        index: query_idx,
                        kind: RegressFindingKind::RewriteDivergence,
                        sql: sql.to_owned(),
                        sqlemma: format!("orig={sq:?} norm={res_norm:?}"),
                        postgres: format!("{pg:?}"),
                    });
                }
            }
            NormRegress::SqlErr(norm_err) => {
                if !matches!(sq, SqRegress::SqlErr(_)) {
                    failed = true;
                    report.findings.push(RegressFinding {
                        file: file_name.to_owned(),
                        index: query_idx,
                        kind: RegressFindingKind::RewriteDivergence,
                        sql: sql.to_owned(),
                        sqlemma: format!("orig={sq:?} norm_err={norm_err}"),
                        postgres: format!("{pg:?}"),
                    });
                }
            }
            NormRegress::InternalFail(norm_err) => {
                failed = true;
                report.findings.push(RegressFinding {
                    file: file_name.to_owned(),
                    index: query_idx,
                    kind: RegressFindingKind::SqlemmaInternalFail,
                    sql: sql.to_owned(),
                    sqlemma: format!("orig={sq:?} norm_internal_fail={norm_err}"),
                    postgres: format!("{pg:?}"),
                });
            }
        }
    }

    if !failed {
        report.pass += 1;
    }
    Ok(())
}

/// Format a human-readable summary and finding listing for a PostgreSQL regression replay run.
#[must_use]
pub fn format_report(suite: DiffSuite, report: &RegressReport, rewrite: bool) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "suite                {suite:?}");
    let _ = writeln!(out, "files                {}", report.files);
    if report.skipped_non_utf8 > 0 {
        let _ = writeln!(out, "skipped_non_utf8     {}", report.skipped_non_utf8);
    }
    let _ = writeln!(out, "pass                 {}", report.pass);
    let _ = writeln!(out, "errorFree=true       {}", report.error_free_count);
    if rewrite {
        let _ = writeln!(
            out,
            "rewritten            {}",
            report.rewrite.rewritten_count
        );
        let _ = writeln!(
            out,
            "rewrite errorFree    {}",
            report.rewrite.error_free_count
        );
        let _ = writeln!(out, "rewrite tooLarge     {}", report.rewrite.too_large);
        let _ = writeln!(
            out,
            "rewrite_divergence   {}",
            report.count_kind(RegressFindingKind::RewriteDivergence)
        );
    }
    let _ = writeln!(out, "unsupported          {}", report.unsupported);
    let _ = writeln!(
        out,
        "internal_fail        {}",
        report.count_kind(RegressFindingKind::SqlemmaInternalFail)
    );
    let _ = writeln!(
        out,
        "error_free_violation {}",
        report.count_kind(RegressFindingKind::ErrorFreeViolation)
    );
    let _ = writeln!(
        out,
        "row_mismatch         {}",
        report.count_kind(RegressFindingKind::RowMismatch)
    );
    let _ = writeln!(
        out,
        "order_mismatch       {}",
        report.count_kind(RegressFindingKind::OrderMismatch)
    );
    let _ = writeln!(
        out,
        "sqlemma_err_pg_ok    {}",
        report.count_kind(RegressFindingKind::SqlemmaErrPgOk)
    );
    let _ = writeln!(
        out,
        "sqlemma_ok_pg_err    {}",
        report.count_kind(RegressFindingKind::SqlemmaOkPgErr)
    );
    if !report.unsupported_by_reason.is_empty() {
        let mut reasons: Vec<(&String, &usize)> = report.unsupported_by_reason.iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        let _ = writeln!(out, "top unsupported reasons:");
        for (reason, cnt) in reasons.into_iter().take(25) {
            let _ = writeln!(out, "  {cnt:>6}  {reason}");
        }
    }
    for f in report
        .findings
        .iter()
        .filter(|f| f.kind != RegressFindingKind::OrderMismatch)
    {
        let _ = writeln!(out, "\n[{}] {} #{}", f.kind, f.file, f.index);
        let _ = writeln!(out, "  sql:      {}", f.sql);
        let _ = writeln!(out, "  sqlemma:  {}", f.sqlemma);
        let _ = writeln!(out, "  postgres: {}", f.postgres);
    }
    let order_mismatches: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.kind == RegressFindingKind::OrderMismatch)
        .collect();
    if !order_mismatches.is_empty() {
        let _ = writeln!(
            out,
            "\n--- order mismatches ({}, bag-equal) ---",
            order_mismatches.len()
        );
        for f in order_mismatches {
            let _ = writeln!(out, "\n[{}] {} #{}", f.kind, f.file, f.index);
            let _ = writeln!(out, "  sql:      {}", f.sql);
            let _ = writeln!(out, "  sqlemma:  {}", f.sqlemma);
            let _ = writeln!(out, "  postgres: {}", f.postgres);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_handles_nested_block_comments_and_line_comments() {
        let script = "\
-- leading comment
/* outer /* nested ; comment */ still outer */
SELECT 1; -- trailing comment
/* comment-only chunk */ ;
SELECT /* inner ; */ 2;
";
        let items = split_pg_script(script);
        assert_eq!(
            items,
            vec![
                PgScriptItem::Sql(
                    "-- leading comment\n/* outer /* nested ; comment */ still outer */\nSELECT 1"
                        .to_owned()
                ),
                PgScriptItem::Sql("SELECT /* inner ; */ 2".to_owned()),
            ]
        );
    }

    #[test]
    fn split_handles_dollar_quoting_and_escape_strings() {
        let script = "\
CREATE FUNCTION f() RETURNS text AS $body$
BEGIN
  RETURN 'a;b';
END;
$body$ LANGUAGE plpgsql;
SELECT E'it\\'s;here', 'literal\\'; SELECT $1 + 1;
";
        let items = split_pg_script(script);
        assert_eq!(items.len(), 3);
        assert!(matches!(&items[0], PgScriptItem::Sql(s) if s.contains("$body$")));
        assert_eq!(
            items[1],
            PgScriptItem::Sql("SELECT E'it\\'s;here', 'literal\\'".to_owned())
        );
        assert_eq!(items[2], PgScriptItem::Sql("SELECT $1 + 1".to_owned()));
    }

    #[test]
    fn split_handles_meta_commands_and_copy_from_stdin() {
        let script = "\
\\set foo bar
CREATE TEMP TABLE t(a int, b int);
COPY t FROM stdin;
1\t2
3\t\\N
\\.
\\d t
SELECT * FROM t;
";
        let items = split_pg_script(script);
        assert_eq!(
            items,
            vec![
                PgScriptItem::Meta("\\set foo bar".to_owned()),
                PgScriptItem::Sql("CREATE TEMP TABLE t(a int, b int)".to_owned()),
                PgScriptItem::CopyStdin {
                    sql: "COPY t FROM stdin".to_owned(),
                    rows_tsv: vec!["1\t2".to_owned(), "3\t\\N".to_owned()],
                },
                PgScriptItem::Meta("\\d t".to_owned()),
                PgScriptItem::Sql("SELECT * FROM t".to_owned()),
            ]
        );
    }

    #[test]
    fn create_temp_table_normalizes_for_sqlemma_frontend() {
        let stmt = parse_statement("CREATE TEMP TABLE foo (a int, b text)").expect("parse");
        let cat = Catalog::default();
        // Without normalization, `CREATE TEMP TABLE` is unsupported by the frontend.
        let raw_plan = plan_statement(&cat, &stmt);
        assert!(matches!(raw_plan.action, Action::Skip { .. }));
        // After normalization, `temporary = false` is accepted cleanly.
        let norm = normalize_for_sqlemma(&stmt);
        let norm_plan = plan_statement(&cat, &norm);
        assert!(matches!(norm_plan.action, Action::Apply { .. }));
    }

    #[test]
    fn benign_pg_statements_do_not_poison_catalog() {
        let mut cat = Catalog::default();
        let create = parse_statement("CREATE TABLE t (x int)").expect("parse");
        if let Action::Apply { edit, .. } = plan_statement(&cat, &create).action {
            cat.apply(edit);
        }

        for benign in [
            "SET enable_seqscan = off",
            "RESET enable_seqscan",
            "VACUUM t",
            "ANALYZE t",
            "EXPLAIN SELECT * FROM t",
            "BEGIN",
            "COMMIT",
            "ROLLBACK",
            "SAVEPOINT sp1",
            "CREATE INDEX idx_t ON t(x)",
            "COMMENT ON TABLE t IS 'hi'",
            "GRANT SELECT ON t TO public",
            "CREATE FUNCTION f() RETURNS int AS $$ SELECT 1 $$ LANGUAGE sql",
            "DO $$ BEGIN NULL; END $$",
        ] {
            assert!(is_benign_pg_sql(benign), "expected benign: {benign}");
            poison_scoped(&mut cat, &Changes::Unknown, benign, "test");
        }
        // `t` must still be a healthy Table in `Catalog`.
        assert!(matches!(cat.get("t"), Some(CatalogEntry::Table(_))));

        // Targeted DDL/DML poisons ONLY the named table, leaving other tables intact.
        let create_u = parse_statement("CREATE TABLE u (y int)").expect("parse");
        if let Action::Apply { edit, .. } = plan_statement(&cat, &create_u).action {
            cat.apply(edit);
        }
        poison_scoped(&mut cat, &Changes::Unknown, "UPDATE t SET x = 1", "Update");
        assert!(matches!(cat.get("t"), Some(CatalogEntry::Poisoned(_))));
        assert!(matches!(cat.get("u"), Some(CatalogEntry::Table(_))));
    }

    #[test]
    fn parse_psql_rows_preserves_zero_column_queries() {
        // `SELECT UNION SELECT`: 1 row, 0 columns -> psql -A -t emits zero bytes, :ROW_COUNT = 1.
        let one_empty_row = parse_psql_rows("", Some(1));
        assert_eq!(one_empty_row, vec![Vec::<Option<String>>::new()]);
        assert!(result_sets_match(&[vec![]], &[], &one_empty_row, false));

        // `SELECT UNION ALL SELECT`: 2 rows, 0 columns.
        let two_empty_rows = parse_psql_rows("", Some(2));
        assert_eq!(two_empty_rows, vec![vec![], vec![]]);
        assert!(result_sets_match(
            &[vec![], vec![]],
            &[],
            &two_empty_rows,
            false
        ));

        // `SELECT WHERE false`: 0 rows, 0 columns.
        let empty: Vec<Vec<Option<String>>> = Vec::new();
        assert_eq!(parse_psql_rows("", Some(0)), empty);
        assert_eq!(parse_psql_rows("", None), empty);

        // Single-column empty string (`SELECT ''`) emits "\n" (non-empty), NOT 0-column rows.
        assert_eq!(
            parse_psql_rows("\n", Some(1)),
            vec![vec![Some(String::new())]]
        );
    }

    #[test]
    fn classify_row_comparison_separates_order_mismatch_from_row_mismatch() {
        use crate::protocol::Value;
        use crate::raw::TypeName;

        let sq = vec![vec![Value::Int(1)], vec![Value::Int(2)]];
        let pg_same = vec![vec![Some("1".to_owned())], vec![Some("2".to_owned())]];
        let pg_swapped = vec![vec![Some("2".to_owned())], vec![Some("1".to_owned())]];
        let pg_diff = vec![vec![Some("1".to_owned())], vec![Some("3".to_owned())]];

        // Exact ordered match passes.
        assert_eq!(
            classify_row_comparison(&sq, &[TypeName::Int4], &pg_same, true),
            None
        );
        // Unordered bag-equal passes.
        assert_eq!(
            classify_row_comparison(&sq, &[TypeName::Int4], &pg_swapped, false),
            None
        );
        // Ordered query that is bag-equal but differently ordered -> OrderMismatch.
        assert_eq!(
            classify_row_comparison(&sq, &[TypeName::Int4], &pg_swapped, true),
            Some(RegressFindingKind::OrderMismatch)
        );
        // Value mismatch -> RowMismatch regardless of ordered flag.
        assert_eq!(
            classify_row_comparison(&sq, &[TypeName::Int4], &pg_diff, true),
            Some(RegressFindingKind::RowMismatch)
        );
        assert_eq!(
            classify_row_comparison(&sq, &[TypeName::Int4], &pg_diff, false),
            Some(RegressFindingKind::RowMismatch)
        );
    }

    #[test]
    fn base_fixtures_translate_cleanly_in_frontend() {
        let mut cat = Catalog::default();
        for stmt_sql in BASE_FIXTURE_STMTS {
            let stmt = parse_statement(stmt_sql)
                .unwrap_or_else(|e| panic!("parse fixture `{stmt_sql}`: {e:?}"));
            match plan_statement(&cat, &stmt).action {
                Action::Apply { edit, .. } => cat.apply(edit),
                other @ (Action::Query(_) | Action::Skip { .. }) => {
                    panic!("fixture `{stmt_sql}` did not apply: {other:?}")
                }
            }
        }
        for tbl in [
            "char_tbl",
            "float8_tbl",
            "int2_tbl",
            "int4_tbl",
            "int8_tbl",
            "text_tbl",
            "varchar_tbl",
        ] {
            assert!(
                matches!(cat.get(tbl), Some(CatalogEntry::Table(_))),
                "missing base fixture table {tbl}"
            );
        }
    }

    #[test]
    fn parse_copy_header_rejects_non_null_options() {
        let plain = parse_copy_header("COPY t FROM stdin").expect("plain COPY");
        assert_eq!(plain.table, "t");
        assert_eq!(plain.columns, Vec::<String>::new());
        assert_eq!(plain.null_marker, "\\N");

        let with_null =
            parse_copy_header("COPY t (a, b) FROM stdin NULL ''").expect("COPY with NULL");
        assert_eq!(with_null.table, "t");
        assert_eq!(with_null.columns, vec!["a", "b"]);
        assert_eq!(with_null.null_marker, "");

        for unsupported_copy in [
            "COPY t FROM stdin WITH (FORMAT csv)",
            "COPY t FROM stdin CSV",
            "COPY t FROM stdin BINARY",
            "COPY t FROM stdin DELIMITER ','",
            "COPY t FROM stdin HEADER",
            "COPY t FROM stdin QUOTE '\"'",
            "COPY t FROM stdin NULL '' DELIMITER ','",
            "COPY t FROM stdin NULL",
        ] {
            assert!(
                parse_copy_header(unsupported_copy).is_none(),
                "expected None for `{unsupported_copy}`"
            );
        }
    }

    #[test]
    fn copy_stdin_to_insert_quotes_numeric_looking_text_and_bpchar_columns() {
        let mut cat = Catalog::default();
        let create =
            parse_statement("CREATE TABLE mix (id int4, code text, tag char(4), val numeric)")
                .expect("parse");
        if let Action::Apply { edit, .. } = plan_statement(&cat, &create).action {
            cat.apply(edit);
        }
        let Some(CatalogEntry::Table(cols)) = cat.get("mix") else {
            panic!("expected mix table");
        };

        let header = parse_copy_header("COPY mix FROM stdin").expect("header");
        let insert = copy_stdin_to_insert(
            &header,
            cols,
            &[
                "42\t007\t123\t-1.5".to_owned(),
                "\\N\t999\t\\N\t0".to_owned(),
            ],
        )
        .expect("insert");
        assert_eq!(
            insert,
            "INSERT INTO mix VALUES (42, '007', '123', -1.5), (NULL, '999', NULL, 0)"
        );

        // Explicit reordered column list resolves types by column name.
        let header_cols = parse_copy_header("COPY mix (code, id) FROM stdin").expect("header");
        let insert_cols =
            copy_stdin_to_insert(&header_cols, cols, &["123\t456".to_owned()]).expect("insert");
        assert_eq!(
            insert_cols,
            "INSERT INTO mix (code, id) VALUES ('123', 456)"
        );
    }

    #[test]
    fn extract_target_tables_handles_schema_qualified_and_multi_table_ddl() {
        assert_eq!(
            extract_target_tables("INSERT INTO public.t VALUES (1)"),
            vec!["t".to_owned()]
        );
        assert_eq!(
            extract_target_tables("ALTER TABLE \"my_schema\".\"MyTable\" ADD COLUMN x INT"),
            vec!["MyTable".to_owned()]
        );
        assert_eq!(
            extract_target_tables("DROP TABLE IF EXISTS t1, public.t2, t3 CASCADE"),
            vec!["t1".to_owned(), "t2".to_owned(), "t3".to_owned()]
        );
        assert_eq!(
            extract_target_tables("TRUNCATE TABLE ONLY t1, ONLY public.t2 RESTART IDENTITY"),
            vec!["t1".to_owned(), "t2".to_owned()]
        );
        assert_eq!(
            extract_target_tables("WITH c AS (SELECT 1) INSERT INTO public.t SELECT * FROM c"),
            vec!["t".to_owned()]
        );
        assert_eq!(
            extract_target_tables(
                "WITH moved AS (DELETE FROM ONLY t1 RETURNING *) INSERT INTO t2 SELECT * FROM moved"
            ),
            vec!["t1".to_owned(), "t2".to_owned()]
        );
    }

    #[test]
    fn is_query_sql_rejects_data_modifying_ctes() {
        assert!(is_query_sql("WITH c AS (SELECT 1) SELECT * FROM c"));
        assert!(is_query_sql(
            "WITH RECURSIVE c(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM c WHERE n < 3) SELECT * FROM c"
        ));
        assert!(!is_query_sql(
            "WITH c AS (SELECT 1) INSERT INTO t SELECT * FROM c"
        ));
        assert!(!is_query_sql(
            "WITH c AS (SELECT 1) UPDATE t SET x = 2 FROM c"
        ));
        assert!(!is_query_sql("WITH c AS (SELECT 1) DELETE FROM t USING c"));
        assert!(!is_query_sql(
            "WITH moved AS (DELETE FROM t1 RETURNING *) SELECT * FROM moved"
        ));
        assert!(!is_query_sql(
            "WITH ins AS (INSERT INTO t1 VALUES (1) RETURNING *) SELECT * FROM ins"
        ));
    }
}
