//! Opt-in differential testing against a live PostgreSQL instance (`conformance diff-pg`).
//!
//! Runs three layers of SQL cases through both `sqlemma-run` and a real PostgreSQL instance
//! (invoked via `psql` so the crate stays zero-dependency):
//!
//! 1. **Boundary suite (`--suite boundary`):** adversarial inputs for every `Postgres` type,
//!    cast, operator, aggregate, `GROUPING SETS`, and window frame.
//! 2. **Error-free soundness suite (`--suite error-free`):** exercises every operator/aggregate
//!    marked `opErrorFree = true` / `aggErrorFree = true` in `Sqlemma/Dialects/Postgres.lean`
//!    over extreme table values; any runtime error from real PostgreSQL is reported as a
//!    soundness violation.
//! 3. **Seeded grammar fuzzer (`--suite fuzz`):** generates random multi-clause `SELECT` queries
//!    over small tables with `NULL`s and duplicates, skipping `unsupported` queries and comparing
//!    every accepted query against real PostgreSQL.

#[path = "diff_pg_gen.rs"]
mod generator;

use std::collections::BTreeMap;
use std::fmt;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use thiserror::Error;

use crate::frontend::{
    Action, Catalog, Reject, parse_statement, plan_statement, query_of, query_of_params,
};
use crate::protocol::Value;
use crate::raw::TypeName;
use crate::runner::{Engine, EngineError, Runner};

/// Sentinel emitted by `psql` for SQL `NULL` values.
pub(crate) const PSQL_NULL_SENTINEL: &str = "__SQLEMMA_PG_NULL__";

/// ASCII unit separator between columns in `psql` unaligned output.
pub(crate) const PSQL_FIELD_SEP: char = '\x1f';

/// ASCII record separator between rows in `psql` unaligned output.
pub(crate) const PSQL_RECORD_SEP: char = '\x1e';

/// Which differential suite(s) to run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiffSuite {
    All,
    Boundary,
    ErrorFree,
    Fuzz,
    ErrorFreeFuzz,
    Regress,
}

/// One self-contained differential test case: DDL/DML setup followed by a single query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffCase {
    pub name: String,
    pub setup: Vec<String>,
    pub query: String,
    /// Whether the query's top-level row order is deterministic (`ORDER BY`).
    pub ordered: bool,
    /// When `true`, `sqlemma` claims this query's operators/aggregates are error-free, so a
    /// runtime error from real PostgreSQL is a soundness violation.
    pub expect_error_free: bool,
    /// Optional statement parameters: `(type, json_arg_for_sqlemma, sql_literal_for_pg_execute)`.
    pub params: Vec<(TypeName, serde_json::Value, String)>,
}

fn pg_param_type_sql(ty: TypeName) -> &'static str {
    match ty {
        TypeName::Int => "int8",
        TypeName::Int2 => "int2",
        TypeName::Int4 => "int4",
        TypeName::Text => "text",
        TypeName::Bool => "bool",
        TypeName::Float4 => "float4",
        TypeName::Real => "float8",
        TypeName::Bpchar => "bpchar",
        TypeName::Numeric => "numeric",
        TypeName::Date => "date",
        TypeName::Time => "time",
        TypeName::Timestamp => "timestamp",
        TypeName::Timestamptz => "timestamptz",
        TypeName::Interval => "interval",
    }
}

/// Outcome of executing a [`DiffCase`] on real PostgreSQL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PgOutcome {
    Rows(Vec<Vec<Option<String>>>),
    Error(String),
}

/// Infrastructure error running a differential check.
#[derive(Debug, Error)]
pub enum DiffPgError {
    #[error("failed to spawn `{program}`: {source}")]
    Spawn {
        program: String,
        #[source]
        source: std::io::Error,
    },
    #[error("I/O error communicating with psql: {0}")]
    Io(#[from] std::io::Error),
    #[error("sqlemma-run error: {0}")]
    Runner(#[from] EngineError),
}

/// Oracle interface for running a [`DiffCase`] against PostgreSQL (real `psql` or test mock).
pub trait PgOracle {
    fn run_case(&mut self, case: &DiffCase) -> std::result::Result<PgOutcome, DiffPgError>;
}

/// Live PostgreSQL oracle backed by the `psql` CLI (zero extra Rust dependencies).
pub struct PsqlOracle {
    psql: PathBuf,
    url: String,
}

impl PsqlOracle {
    pub fn new(psql: PathBuf, url: String) -> Self {
        Self { psql, url }
    }

    /// Query `datcollate` and `datctype` from the target PostgreSQL database (`pg_database`,
    /// compatible with PostgreSQL 16+ where `SHOW lc_collate` / `SHOW lc_ctype` were removed).
    fn query_locale(&self) -> Option<(String, String)> {
        let mut child = Command::new(&self.psql)
            .arg("-X")
            .arg("--no-psqlrc")
            .arg("-q")
            .arg("-A")
            .arg("-t")
            .arg("-P")
            .arg(format!("fieldsep={PSQL_FIELD_SEP}"))
            .arg("--dbname")
            .arg(&self.url)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(
                b"SELECT datcollate, datctype FROM pg_database WHERE datname = current_database();\n",
            );
        }
        let output = child.wait_with_output().ok()?;
        if !output.status.success() {
            return None;
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        Self::parse_locale_output(&stdout)
    }

    /// Parse the single-row `datcollate<FS>datctype` stdout from `psql -A -t`.
    #[must_use]
    pub fn parse_locale_output(stdout: &str) -> Option<(String, String)> {
        let line = stdout.lines().map(str::trim).find(|l| !l.is_empty())?;
        let (lc_collate, lc_ctype) = line.split_once(PSQL_FIELD_SEP)?;
        let lc_collate = lc_collate.trim();
        let lc_ctype = lc_ctype.trim();
        if lc_collate.is_empty() || lc_ctype.is_empty() {
            return None;
        }
        Some((lc_collate.to_owned(), lc_ctype.to_owned()))
    }

    /// Returns `true` if `locale` is `C` or `POSIX` (case-insensitive).
    #[must_use]
    pub fn is_c_locale(locale: &str) -> bool {
        locale.eq_ignore_ascii_case("c") || locale.eq_ignore_ascii_case("posix")
    }

    /// Check the target PostgreSQL database's `lc_collate` and `lc_ctype` and print a concise
    /// warning to `stderr` if either is not `C` or `POSIX`.
    pub fn warn_if_non_c_locale(&self) {
        if let Some((lc_collate, lc_ctype)) = self.query_locale()
            && (!Self::is_c_locale(&lc_collate) || !Self::is_c_locale(&lc_ctype))
        {
            eprintln!(
                "warning: PostgreSQL locale is lc_collate={lc_collate}, lc_ctype={lc_ctype}; \
                 sqlemma models C/POSIX collation (SPEC.md §5). \
                 Consider a C-locale database: \
                 createdb -T template0 --lc-collate=C --lc-ctype=C sqlemma_diff"
            );
        }
    }

    /// Build the SQL script sent to `psql` on stdin. Everything runs inside a `BEGIN; ... ROLLBACK;`
    /// transaction so each case is isolated and leaves zero tables behind.
    #[must_use]
    pub fn build_script(case: &DiffCase) -> String {
        let mut sql = String::from(
            "BEGIN;\nSET LOCAL DateStyle = 'ISO, YMD';\nSET LOCAL IntervalStyle = 'iso_8601';\nSET LOCAL TimeZone = 'UTC';\n",
        );
        for stmt in &case.setup {
            sql.push_str(stmt);
            if !stmt.trim_end().ends_with(';') {
                sql.push(';');
            }
            sql.push('\n');
        }
        if case.params.is_empty() {
            sql.push_str(&case.query);
            if !case.query.trim_end().ends_with(';') {
                sql.push(';');
            }
        } else {
            let types: Vec<&str> = case
                .params
                .iter()
                .map(|(ty, _, _)| pg_param_type_sql(*ty))
                .collect();
            let args: Vec<&str> = case.params.iter().map(|(_, _, lit)| lit.as_str()).collect();
            sql.push_str("PREPARE sqlemma_p(");
            sql.push_str(&types.join(", "));
            sql.push_str(") AS ");
            sql.push_str(case.query.trim_end_matches(';'));
            sql.push_str(";\nEXECUTE sqlemma_p(");
            sql.push_str(&args.join(", "));
            sql.push_str(");");
        }
        sql.push_str("\nROLLBACK;\n");
        sql
    }

    /// Parse `psql -A -t -P fieldsep=\x1f -P recordsep=\x1e -P null=__SQLEMMA_PG_NULL__` stdout.
    /// `psql` separates rows with `recordsep` (never trailing) and terminates non-empty output
    /// with a single `\n`, so a trailing empty-string row appears as `...<recordsep>\n`.
    #[must_use]
    pub fn parse_output(stdout: &str) -> Vec<Vec<Option<String>>> {
        if stdout.is_empty() {
            return Vec::new();
        }
        let body = stdout.strip_suffix('\n').unwrap_or(stdout);
        body.split(PSQL_RECORD_SEP)
            .map(|row| {
                row.split(PSQL_FIELD_SEP)
                    .map(|cell| {
                        if cell == PSQL_NULL_SENTINEL {
                            None
                        } else {
                            Some(cell.to_owned())
                        }
                    })
                    .collect()
            })
            .collect()
    }
}

impl PgOracle for PsqlOracle {
    fn run_case(&mut self, case: &DiffCase) -> std::result::Result<PgOutcome, DiffPgError> {
        let script = Self::build_script(case);
        let mut child = Command::new(&self.psql)
            .arg("-X")
            .arg("--no-psqlrc")
            .arg("-q")
            .arg("-A")
            .arg("-t")
            .arg("-v")
            .arg("ON_ERROR_STOP=1")
            .arg("-P")
            .arg(format!("fieldsep={PSQL_FIELD_SEP}"))
            .arg("-P")
            .arg(format!("recordsep={PSQL_RECORD_SEP}"))
            .arg("-P")
            .arg(format!("null={PSQL_NULL_SENTINEL}"))
            .arg("--dbname")
            .arg(&self.url)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|source| DiffPgError::Spawn {
                program: self.psql.display().to_string(),
                source,
            })?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(script.as_bytes())?;
        }
        let output = child.wait_with_output()?;
        if output.status.success() {
            let stdout = String::from_utf8_lossy(&output.stdout);
            Ok(PgOutcome::Rows(Self::parse_output(&stdout)))
        } else {
            let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
            Ok(PgOutcome::Error(stderr))
        }
    }
}

/// Outcome of running a [`DiffCase`] through the `sqlemma` frontend and `sqlemma-run`.
#[derive(Clone, Debug, PartialEq)]
pub enum SqlemmaOutcome {
    Rows {
        rows: Vec<Vec<Value>>,
        types: Vec<TypeName>,
        error_free: bool,
        rewritten: bool,
    },
    Error(String),
    Unsupported(String),
}

/// Classification of a discrepancy between `sqlemma` and real PostgreSQL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MismatchKind {
    /// Real PostgreSQL raised an error on an op/agg marked `opErrorFree`/`aggErrorFree = true`.
    ErrorFreeSoundnessViolation,
    /// `exec(normalize(P))` diverged from `exec(P)` (bag inequality or error mismatch).
    RewriteDivergence,
    /// Both returned rows, but the values or row counts differed.
    ValueMismatch,
    /// `sqlemma` raised an error while PostgreSQL succeeded.
    SqlemmaErrorPgOk,
    /// `sqlemma` succeeded while PostgreSQL raised an error.
    SqlemmaOkPgError,
}

impl fmt::Display for MismatchKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ErrorFreeSoundnessViolation => write!(f, "ERROR-FREE SOUNDNESS VIOLATION"),
            Self::RewriteDivergence => write!(f, "REWRITE DIVERGENCE"),
            Self::ValueMismatch => write!(f, "VALUE MISMATCH"),
            Self::SqlemmaErrorPgOk => write!(f, "SQLEMMA ERROR / PG OK"),
            Self::SqlemmaOkPgError => write!(f, "SQLEMMA OK / PG ERROR"),
        }
    }
}

/// One recorded discrepancy from a differential run.
#[derive(Clone, Debug)]
pub struct DiffMismatch {
    pub case: DiffCase,
    pub kind: MismatchKind,
    pub sqlemma: String,
    pub postgres: String,
}

/// Counters for `--rewrite` normalization checks shared by `diff-pg` reports.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RewriteStats {
    pub rewritten_count: usize,
    pub error_free_count: usize,
    pub too_large: usize,
}

/// Aggregate summary of a `diff-pg` run.
#[derive(Clone, Debug, Default)]
pub struct DiffReport {
    pub passed: usize,
    pub error_free_count: usize,
    pub unexpected_not_error_free: Vec<String>,
    pub rewrite: RewriteStats,
    pub skipped_unsupported: usize,
    pub skipped_by_reason: BTreeMap<String, usize>,
    pub mismatches: Vec<DiffMismatch>,
}

impl DiffReport {
    #[must_use]
    pub fn count_kind(&self, kind: MismatchKind) -> usize {
        self.mismatches.iter().filter(|m| m.kind == kind).count()
    }
}

/// Outcome of the normalized query evaluation when `rewrite == true`.
enum NormEval {
    Done(SqlemmaOutcome),
    TooLarge,
}

/// Evaluate one [`DiffCase`] on `sqlemma-run` (resetting the runner first).
pub fn eval_sqlemma(
    runner: &mut Runner,
    case: &DiffCase,
) -> std::result::Result<SqlemmaOutcome, DiffPgError> {
    let (sq, _) = eval_sqlemma_with_norm(runner, case, false)?;
    Ok(sq)
}

/// Result of resetting `engine`, applying `case.setup`, and translating `case.query`.
pub(crate) enum PreparedCase {
    Ready {
        query: crate::raw::RawQuery,
        args: Vec<serde_json::Value>,
    },
    Unsupported(String),
    Error(String),
    EngineErr(EngineError),
}

/// Reset `engine`, replay `case.setup` into a fresh [`Catalog`], and translate `case.query`
/// (with `case.params` when present). Shared by `diff-pg` and `falsify --fuzz`.
pub(crate) fn prepare_case<E: Engine>(engine: &mut E, case: &DiffCase) -> PreparedCase {
    if let Err(err) = engine.reset() {
        return PreparedCase::EngineErr(err);
    }
    let mut cat = Catalog::default();
    for stmt_sql in &case.setup {
        let stmt = match parse_statement(stmt_sql) {
            Ok(s) => s,
            Err(Reject::Unsupported(r)) => return PreparedCase::Unsupported(r),
            Err(Reject::Fail(msg)) => return PreparedCase::Error(msg),
        };
        let planned = plan_statement(&cat, &stmt);
        match planned.action {
            Action::Apply { change, edit } => {
                if let Some(ch) = change
                    && let Err(err) = engine.apply(&ch)
                {
                    return match err {
                        EngineError::RuntimeError => {
                            PreparedCase::Error(format!("runtime error in setup: {stmt_sql}"))
                        }
                        EngineError::Unsupported(r) => PreparedCase::Unsupported(r),
                        EngineError::Fail(msg) => PreparedCase::Error(msg),
                        EngineError::TooLarge => PreparedCase::Unsupported("resource limit".into()),
                        other @ (EngineError::Timeout
                        | EngineError::Crashed(_)
                        | EngineError::Malformed(_)
                        | EngineError::Spawn(_)) => PreparedCase::EngineErr(other),
                    };
                }
                cat.apply(edit);
            }
            Action::Skip {
                reject: Reject::Unsupported(r),
                ..
            } => return PreparedCase::Unsupported(r),
            Action::Skip {
                reject: Reject::Fail(msg),
                ..
            } => return PreparedCase::Error(msg),
            Action::Query(_) => {
                return PreparedCase::Error(format!("unexpected query in setup: {stmt_sql}"));
            }
        }
    }
    let param_types: Vec<TypeName> = case.params.iter().map(|(ty, _, _)| *ty).collect();
    let args: Vec<serde_json::Value> = case.params.iter().map(|(_, v, _)| v.clone()).collect();
    let query = match parse_statement(&case.query).and_then(|s| {
        if param_types.is_empty() {
            query_of(&cat, &s)
        } else {
            query_of_params(&cat, &s, &param_types)
        }
    }) {
        Ok(q) => q,
        Err(Reject::Unsupported(r)) => return PreparedCase::Unsupported(r),
        Err(Reject::Fail(msg)) => return PreparedCase::Error(msg),
    };
    PreparedCase::Ready { query, args }
}

/// Load `case.setup` into `runner`, evaluate `case.query`, and when `rewrite` is `true` also
/// evaluate `case.query` with `normalize: true` on the same loaded setup.
fn eval_sqlemma_with_norm(
    runner: &mut Runner,
    case: &DiffCase,
    rewrite: bool,
) -> std::result::Result<(SqlemmaOutcome, Option<NormEval>), DiffPgError> {
    let (query, json_args) = match prepare_case(runner, case) {
        PreparedCase::Ready { query, args } => (query, args),
        PreparedCase::Unsupported(r) => return Ok((SqlemmaOutcome::Unsupported(r), None)),
        PreparedCase::Error(msg) => return Ok((SqlemmaOutcome::Error(msg), None)),
        PreparedCase::EngineErr(err) => return Err(DiffPgError::Runner(err)),
    };
    let sq = match runner.query_with_args(&query, &json_args, false) {
        Ok(res) => SqlemmaOutcome::Rows {
            rows: res.rows,
            types: res.types,
            error_free: res.error_free,
            rewritten: res.rewritten,
        },
        Err(EngineError::RuntimeError) => SqlemmaOutcome::Error("runtime error".into()),
        Err(EngineError::Unsupported(r)) => SqlemmaOutcome::Unsupported(r),
        Err(EngineError::Fail(msg)) => SqlemmaOutcome::Error(msg),
        Err(EngineError::TooLarge) => SqlemmaOutcome::Unsupported("resource limit".into()),
        Err(other) => return Err(DiffPgError::Runner(other)),
    };
    if !rewrite || matches!(sq, SqlemmaOutcome::Unsupported(_)) {
        return Ok((sq, None));
    }
    let norm = match runner.query_with_args(&query, &json_args, true) {
        Ok(res) => NormEval::Done(SqlemmaOutcome::Rows {
            rows: res.rows,
            types: res.types,
            error_free: res.error_free,
            rewritten: res.rewritten,
        }),
        Err(EngineError::RuntimeError) => {
            NormEval::Done(SqlemmaOutcome::Error("runtime error".into()))
        }
        Err(EngineError::Unsupported(r)) => NormEval::Done(SqlemmaOutcome::Unsupported(r)),
        Err(EngineError::Fail(msg)) => NormEval::Done(SqlemmaOutcome::Error(msg)),
        Err(EngineError::TooLarge) => NormEval::TooLarge,
        Err(other) => return Err(DiffPgError::Runner(other)),
    };
    Ok((sq, Some(norm)))
}

/// Compare one `sqlemma` value against one PostgreSQL text cell.
///
/// For `NUMERIC`, compares exact display text (including scale, e.g. `"1.20"` ≠ `"1.2"`, plus
/// `NaN`/`±Infinity`) so display-scale bugs are caught immediately.
#[must_use]
pub fn values_match(val: &Value, ty: TypeName, pg: Option<&str>) -> bool {
    match (val, pg) {
        (Value::Null, None) => true,
        (Value::Null, Some(_)) | (_, None) => false,
        (Value::Bool(b), Some(s)) => match s {
            "t" | "true" => *b,
            "f" | "false" => !*b,
            _ => false,
        },
        (Value::Int(n), Some(s)) => s.trim().parse::<i64>().is_ok_and(|p| p == *n),
        (Value::Float4(bits), Some(s)) => {
            floats_match(f64::from(f32::from_bits(bits.float4)), 1e-6, s)
        }
        (Value::Real(bits), Some(s)) => floats_match(f64::from_bits(bits.real), 1e-12, s),
        (Value::Numeric(n), Some(s)) => {
            let trimmed = s.trim();
            if n.numeric == "NaN" {
                trimmed.eq_ignore_ascii_case("nan")
            } else if n.numeric == "Infinity" {
                trimmed.eq_ignore_ascii_case("infinity") || trimmed == "inf"
            } else if n.numeric == "-Infinity" {
                trimmed.eq_ignore_ascii_case("-infinity") || trimmed == "-inf"
            } else {
                n.numeric == trimmed
            }
        }
        (Value::Text(t), Some(s)) => {
            let _ = ty;
            t == s
        }
        (Value::Date(d), Some(s)) => d.date == s.trim(),
        (Value::Time(t), Some(s)) => normalize_timestamp(&t.time) == normalize_timestamp(s.trim()),
        (Value::Timestamp(ts), Some(s)) => {
            normalize_timestamp(&ts.timestamp) == normalize_timestamp(s.trim())
        }
        (Value::Timestamptz(tz), Some(s)) => {
            normalize_timestamptz(&tz.timestamptz) == normalize_timestamptz(s.trim())
        }
        (Value::Interval(iv), Some(s)) => {
            parse_iso8601_interval(s.trim()).is_some_and(|(m, d, u)| {
                m == iv.interval.months && d == iv.interval.days && u == iv.interval.usec
            })
        }
    }
}

fn floats_match(val: f64, rel_tol: f64, pg: &str) -> bool {
    let trimmed = pg.trim();
    if val.is_nan() {
        trimmed.eq_ignore_ascii_case("nan")
    } else if val.is_infinite() {
        if val.is_sign_positive() {
            trimmed.eq_ignore_ascii_case("infinity") || trimmed == "inf"
        } else {
            trimmed.eq_ignore_ascii_case("-infinity") || trimmed == "-inf"
        }
    } else if let Ok(p) = trimmed.parse::<f64>() {
        if p.is_nan() || p.is_infinite() {
            false
        } else {
            let tol = rel_tol * val.abs().max(p.abs()).max(1.0);
            (val - p).abs() <= tol
        }
    } else {
        false
    }
}

fn normalize_timestamp(s: &str) -> String {
    let (body, suffix) = match s.strip_suffix(" BC") {
        Some(b) => (b, " BC"),
        None => (s, ""),
    };
    match body.split_once('.') {
        Some((head, frac)) => {
            let trimmed = frac.trim_end_matches('0');
            if trimmed.is_empty() {
                format!("{head}{suffix}")
            } else {
                format!("{head}.{trimmed}{suffix}")
            }
        }
        None => format!("{body}{suffix}"),
    }
}

fn normalize_timestamptz(s: &str) -> String {
    let (body, bc) = match s.strip_suffix(" BC") {
        Some(b) => (b, " BC"),
        None => (s, ""),
    };
    let (ts, tz) = match body.strip_suffix("+00") {
        Some(b) => (b, "+00"),
        None => (body, ""),
    };
    format!("{}{tz}{bc}", normalize_timestamp(ts))
}

/// Parse PostgreSQL `IntervalStyle = 'iso_8601'` output (e.g. `P1Y2M3DT4H5M6.5S`, `PT0S`,
/// `P-1M-2DT-3H`) into `(months, days, usec)`.
fn parse_iso8601_interval(s: &str) -> Option<(i64, i64, i64)> {
    let rest = s.strip_prefix('P')?;
    let (date_part, time_part) = match rest.split_once('T') {
        Some((d, t)) => (d, t),
        None => (rest, ""),
    };
    let mut months: i64 = 0;
    let mut days: i64 = 0;
    let mut usec: i64 = 0;
    let mut num = String::new();
    for ch in date_part.chars() {
        if ch.is_ascii_digit() || ch == '-' || ch == '+' {
            num.push(ch);
        } else {
            let v: i64 = num.parse().ok()?;
            num.clear();
            match ch {
                'Y' => months = months.checked_add(v.checked_mul(12)?)?,
                'M' => months = months.checked_add(v)?,
                'D' => days = days.checked_add(v)?,
                _ => return None,
            }
        }
    }
    if !num.is_empty() {
        return None;
    }
    for ch in time_part.chars() {
        if ch.is_ascii_digit() || ch == '-' || ch == '+' || ch == '.' {
            num.push(ch);
        } else {
            match ch {
                'H' => {
                    let v: i64 = num.parse().ok()?;
                    usec = usec.checked_add(v.checked_mul(3_600_000_000)?)?;
                }
                'M' => {
                    let v: i64 = num.parse().ok()?;
                    usec = usec.checked_add(v.checked_mul(60_000_000)?)?;
                }
                'S' => {
                    let neg = num.starts_with('-');
                    let body = num
                        .strip_prefix('-')
                        .or_else(|| num.strip_prefix('+'))
                        .unwrap_or(&num);
                    let (sec_s, frac_s) = body.split_once('.').unwrap_or((body, ""));
                    let sec: i64 = sec_s.parse().ok()?;
                    let mut frac_padded = frac_s.to_owned();
                    while frac_padded.len() < 6 {
                        frac_padded.push('0');
                    }
                    let frac: i64 = frac_padded.get(..6)?.parse().ok()?;
                    let mag = sec.checked_mul(1_000_000)?.checked_add(frac)?;
                    usec = usec.checked_add(if neg { -mag } else { mag })?;
                }
                _ => return None,
            }
            num.clear();
        }
    }
    if !num.is_empty() {
        return None;
    }
    Some((months, days, usec))
}

fn rows_match_row(sq: &[Value], types: &[TypeName], pg: &[Option<String>]) -> bool {
    if sq.len() != pg.len() || sq.len() != types.len() {
        return false;
    }
    sq.iter()
        .zip(types.iter().copied())
        .zip(pg.iter())
        .all(|((v, ty), p)| values_match(v, ty, p.as_deref()))
}

/// Bag equality between two `sqlemma` row multisets (exact `Value` equality).
#[must_use]
pub fn rows_bag_equal(a: &[Vec<Value>], b: &[Vec<Value>]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut used = vec![false; b.len()];
    for row_a in a {
        let mut matched = false;
        for (row_b, slot) in b.iter().zip(used.iter_mut()) {
            if !*slot && row_a == row_b {
                *slot = true;
                matched = true;
                break;
            }
        }
        if !matched {
            return false;
        }
    }
    true
}

/// Whether two `sqlemma` outcomes agree under bag semantics (both `Rows` with identical types and
/// bag-equal rows, or both `Error`).
#[must_use]
pub fn sqlemma_outcomes_bag_equal(a: &SqlemmaOutcome, b: &SqlemmaOutcome) -> bool {
    match (a, b) {
        (
            SqlemmaOutcome::Rows {
                rows: ra,
                types: ta,
                ..
            },
            SqlemmaOutcome::Rows {
                rows: rb,
                types: tb,
                ..
            },
        ) => ta == tb && rows_bag_equal(ra, rb),
        (SqlemmaOutcome::Error(_), SqlemmaOutcome::Error(_)) => true,
        _ => false,
    }
}

/// Compare two result sets (ordered if `ordered`, bag equality otherwise).
#[must_use]
pub fn result_sets_match(
    sq_rows: &[Vec<Value>],
    types: &[TypeName],
    pg_rows: &[Vec<Option<String>>],
    ordered: bool,
) -> bool {
    if sq_rows.len() != pg_rows.len() {
        return false;
    }
    if ordered {
        return sq_rows
            .iter()
            .zip(pg_rows.iter())
            .all(|(s, p)| rows_match_row(s, types, p));
    }
    let mut used = vec![false; pg_rows.len()];
    for s in sq_rows {
        let mut matched = false;
        for (p, slot) in pg_rows.iter().zip(used.iter_mut()) {
            if !*slot && rows_match_row(s, types, p) {
                *slot = true;
                matched = true;
                break;
            }
        }
        if !matched {
            return false;
        }
    }
    true
}

/// Compare `sqlemma` and PostgreSQL outcomes for a single [`DiffCase`].
#[must_use]
pub fn compare_outcomes(
    case: &DiffCase,
    sq: &SqlemmaOutcome,
    pg: &PgOutcome,
) -> Option<DiffMismatch> {
    match (sq, pg) {
        (SqlemmaOutcome::Unsupported(_), _) => None,
        (SqlemmaOutcome::Error(_), PgOutcome::Error(_)) => {
            if case.expect_error_free {
                Some(DiffMismatch {
                    case: case.clone(),
                    kind: MismatchKind::ErrorFreeSoundnessViolation,
                    sqlemma: format!("{sq:?}"),
                    postgres: format!("{pg:?}"),
                })
            } else {
                None
            }
        }
        (SqlemmaOutcome::Rows { error_free, .. }, PgOutcome::Error(err)) => Some(DiffMismatch {
            case: case.clone(),
            kind: if case.expect_error_free || *error_free {
                MismatchKind::ErrorFreeSoundnessViolation
            } else {
                MismatchKind::SqlemmaOkPgError
            },
            sqlemma: format!("{sq:?}"),
            postgres: err.clone(),
        }),
        (SqlemmaOutcome::Error(err), PgOutcome::Rows(pg_rows)) => Some(DiffMismatch {
            case: case.clone(),
            kind: MismatchKind::SqlemmaErrorPgOk,
            sqlemma: err.clone(),
            postgres: format!("{pg_rows:?}"),
        }),
        (SqlemmaOutcome::Rows { rows, types, .. }, PgOutcome::Rows(pg_rows)) => {
            if result_sets_match(rows, types, pg_rows, case.ordered) {
                None
            } else {
                Some(DiffMismatch {
                    case: case.clone(),
                    kind: MismatchKind::ValueMismatch,
                    sqlemma: format!("{rows:?}"),
                    postgres: format!("{pg_rows:?}"),
                })
            }
        }
    }
}

/// Execute a batch of [`DiffCase`]s against `runner` and `oracle`.
///
/// When `rewrite` is `true`, each accepted query is evaluated both directly and after `.equiv`
/// normalization (`query_normalized`) on the same loaded setup, checking all three of:
/// 1. `exec(P)` vs `PG(P)`,
/// 2. `exec(normalize(P))` vs `exec(P)` (bag equality on `Rows`, or both `Error`),
/// 3. `exec(normalize(P))` vs `PG(P)` (including `ErrorFreeSoundnessViolation`).
pub fn run_cases<O: PgOracle>(
    runner: &mut Runner,
    oracle: &mut O,
    cases: &[DiffCase],
    rewrite: bool,
) -> std::result::Result<DiffReport, DiffPgError> {
    let mut report = DiffReport::default();
    for case in cases {
        let (sq, norm) = eval_sqlemma_with_norm(runner, case, rewrite)?;
        if let SqlemmaOutcome::Unsupported(reason) = sq {
            report.skipped_unsupported += 1;
            *report.skipped_by_reason.entry(reason).or_insert(0) += 1;
            continue;
        }
        match &sq {
            SqlemmaOutcome::Rows {
                error_free: true, ..
            } => {
                report.error_free_count += 1;
            }
            SqlemmaOutcome::Rows {
                error_free: false, ..
            } => {
                if case.expect_error_free {
                    report.unexpected_not_error_free.push(case.name.clone());
                }
            }
            SqlemmaOutcome::Error(_) | SqlemmaOutcome::Unsupported(_) => {}
        }
        let pg = oracle.run_case(case)?;
        let orig_mismatch = compare_outcomes(case, &sq, &pg);
        let orig_is_ef_violation = orig_mismatch
            .as_ref()
            .is_some_and(|m| m.kind == MismatchKind::ErrorFreeSoundnessViolation);
        let mut failed = orig_mismatch.is_some();
        if let Some(m) = orig_mismatch {
            report.mismatches.push(m);
        }
        if let Some(norm_eval) = norm {
            match norm_eval {
                NormEval::TooLarge => {
                    report.rewrite.too_large += 1;
                }
                NormEval::Done(sq_norm) => {
                    if let SqlemmaOutcome::Rows {
                        rewritten,
                        error_free,
                        ..
                    } = &sq_norm
                    {
                        if *rewritten {
                            report.rewrite.rewritten_count += 1;
                        }
                        if *error_free {
                            report.rewrite.error_free_count += 1;
                        }
                    }
                    if !sqlemma_outcomes_bag_equal(&sq, &sq_norm) {
                        report.mismatches.push(DiffMismatch {
                            case: case.clone(),
                            kind: MismatchKind::RewriteDivergence,
                            sqlemma: format!("orig={sq:?} norm={sq_norm:?}"),
                            postgres: format!("{pg:?}"),
                        });
                        failed = true;
                    } else if let Some(m) = compare_outcomes(case, &sq_norm, &pg)
                        && (!failed
                            || (m.kind == MismatchKind::ErrorFreeSoundnessViolation
                                && !orig_is_ef_violation))
                    {
                        report.mismatches.push(m);
                        failed = true;
                    }
                }
            }
        }
        if !failed {
            report.passed += 1;
        }
    }
    Ok(report)
}

fn case(name: &str, setup: &[&str], query: &str, ordered: bool) -> DiffCase {
    DiffCase {
        name: name.to_owned(),
        setup: setup.iter().map(|s| (*s).to_owned()).collect(),
        query: query.to_owned(),
        ordered,
        expect_error_free: false,
        params: Vec::new(),
    }
}

fn param_case(
    name: &str,
    setup: &[&str],
    query: &str,
    ordered: bool,
    params: Vec<(TypeName, serde_json::Value, &str)>,
) -> DiffCase {
    DiffCase {
        name: name.to_owned(),
        setup: setup.iter().map(|s| (*s).to_owned()).collect(),
        query: query.to_owned(),
        ordered,
        expect_error_free: false,
        params: params
            .into_iter()
            .map(|(ty, j, sql)| (ty, j, sql.to_owned()))
            .collect(),
    }
}

fn ef_case(name: &str, setup: &[&str], query: &str) -> DiffCase {
    DiffCase {
        name: name.to_owned(),
        setup: setup.iter().map(|s| (*s).to_owned()).collect(),
        query: query.to_owned(),
        ordered: false,
        expect_error_free: true,
        params: Vec::new(),
    }
}

fn ef_param_case(
    name: &str,
    setup: &[&str],
    query: &str,
    params: Vec<(TypeName, serde_json::Value, &str)>,
) -> DiffCase {
    DiffCase {
        name: name.to_owned(),
        setup: setup.iter().map(|s| (*s).to_owned()).collect(),
        query: query.to_owned(),
        ordered: false,
        expect_error_free: true,
        params: params
            .into_iter()
            .map(|(ty, j, sql)| (ty, j, sql.to_owned()))
            .collect(),
    }
}

/// **Layer 1:** Adversarial boundary cases covering every `Postgres` type, cast, operator,
/// statistical aggregate, `GROUPING SETS`, and window frame. All inputs are fed through tables
/// to avoid PostgreSQL plan-time constant-folding differences (`SPEC.md` §6.3).
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "declarative catalog of boundary test cases"
)]
pub fn boundary_cases() -> Vec<DiffCase> {
    vec![
        // NUMERIC(p, s) rounding, overflow, and float8 conversions
        case(
            "numeric_cast_round_half_away",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (1.2345), (1.235), (-1.235), (NULL)",
            ],
            "SELECT x, CAST(x AS NUMERIC(5, 2)) AS rounded FROM t ORDER BY x",
            true,
        ),
        case(
            "numeric_cast_order_by_ambiguous",
            &["CREATE TABLE t(x NUMERIC)", "INSERT INTO t VALUES (1.2345)"],
            "SELECT x, CAST(x AS NUMERIC(5, 2)) FROM t ORDER BY x",
            false,
        ),
        case(
            "numeric_cast_overflow",
            &["CREATE TABLE t(x NUMERIC)", "INSERT INTO t VALUES (12345)"],
            "SELECT CAST(x AS NUMERIC(3, 0)) FROM t",
            false,
        ),
        case(
            "numeric_insert_round",
            &[
                "CREATE TABLE t(x NUMERIC(5, 2))",
                "INSERT INTO t VALUES (1.2345), (-2.555)",
            ],
            "SELECT x FROM t ORDER BY x",
            true,
        ),
        case(
            "numeric_to_real_overflow",
            &["CREATE TABLE t(x NUMERIC)", "INSERT INTO t VALUES (1e400)"],
            "SELECT CAST(x AS DOUBLE PRECISION) FROM t",
            false,
        ),
        case(
            "numeric_to_real_underflow",
            &["CREATE TABLE t(x NUMERIC)", "INSERT INTO t VALUES (1e-400)"],
            "SELECT CAST(x AS DOUBLE PRECISION) FROM t",
            false,
        ),
        case(
            "numeric_round_2arg",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (123.456), (-123.456), (NULL)",
            ],
            "SELECT round(x, 2), round(x, -1), round(x) FROM t ORDER BY x",
            true,
        ),
        case(
            "numeric_special_values_order_and_ops",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (NUMERIC 'NaN'), (NUMERIC 'Infinity'), (NUMERIC '-Infinity'), (1.5), (0), (NULL)",
            ],
            "SELECT x, -x, abs(x), round(x), round(x, 2), CAST(x AS DOUBLE PRECISION), x = NUMERIC 'NaN' FROM t ORDER BY x",
            true,
        ),
        case(
            "numeric_special_values_arith",
            &[],
            "SELECT NUMERIC 'Infinity' + NUMERIC '-Infinity', NUMERIC 'Infinity' * 0, \
             NUMERIC 'NaN' / 0, NUMERIC 'NaN' % 0, 1.23 % NUMERIC 'Infinity', \
             1.23 / NUMERIC 'Infinity', NUMERIC 'Infinity' / -2, \
             CAST(NUMERIC 'NaN' AS NUMERIC(5, 2))",
            false,
        ),
        case(
            "numeric_inf_div_zero_errors",
            &[],
            "SELECT NUMERIC 'Infinity' / 0",
            false,
        ),
        case(
            "numeric_inf_cast_typmod_errors",
            &[],
            "SELECT CAST(NUMERIC 'Infinity' AS NUMERIC(5, 2))",
            false,
        ),
        case(
            "numeric_nan_cast_int4_errors",
            &[],
            "SELECT CAST(NUMERIC 'NaN' AS INT)",
            false,
        ),
        case(
            "numeric_special_values_aggregates",
            &[
                "CREATE TABLE t(g INT, x NUMERIC)",
                "INSERT INTO t VALUES (1, NUMERIC 'Infinity'), (2, NUMERIC 'Infinity'), (2, NUMERIC '-Infinity'), (3, NUMERIC 'NaN'), (3, 1.5)",
            ],
            "SELECT g, sum(x), avg(x), var_pop(x), var_samp(x), stddev_pop(x), stddev_samp(x) FROM t GROUP BY g ORDER BY g",
            true,
        ),
        // Integer overflow & abs boundaries
        case(
            "int4_abs_min_overflow",
            &[
                "CREATE TABLE t(x INT)",
                "INSERT INTO t VALUES (-2147483648)",
            ],
            "SELECT abs(x) FROM t",
            false,
        ),
        case(
            "int4_div_zero",
            &["CREATE TABLE t(x INT)", "INSERT INTO t VALUES (1)"],
            "SELECT x / 0 FROM t",
            false,
        ),
        // CHAR(n) / bpchar trailing-space semantics
        case(
            "bpchar_trailing_spaces",
            &[
                "CREATE TABLE t(a CHAR(4), b CHAR(6))",
                "INSERT INTO t VALUES ('ab', 'ab  '), ('ab ', 'ab'), (NULL, 'ab')",
            ],
            "SELECT a = b, a || b FROM t ORDER BY a",
            true,
        ),
        // Temporal types & EXTRACT
        case(
            "extract_hour_from_date_errors",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2024-01-01')",
            ],
            "SELECT EXTRACT(HOUR FROM d) FROM t",
            false,
        ),
        case(
            "extract_minute_from_date_errors",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2024-01-01')",
            ],
            "SELECT EXTRACT(MINUTE FROM d) FROM t",
            false,
        ),
        case(
            "extract_second_from_date_errors",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2024-01-01')",
            ],
            "SELECT EXTRACT(SECOND FROM d) FROM t",
            false,
        ),
        case(
            "date_leap_and_month_clamp",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2024-01-31'), (DATE '2023-01-31')",
            ],
            "SELECT d + INTERVAL '1 month', EXTRACT(DOY FROM d), EXTRACT(DOW FROM d) FROM t ORDER BY d",
            true,
        ),
        case(
            "text_to_date_invalid",
            &[
                "CREATE TABLE t(s TEXT)",
                "INSERT INTO t VALUES ('2023-02-29')",
            ],
            "SELECT CAST(s AS DATE) FROM t",
            false,
        ),
        // LIKE & SUBSTRING
        case(
            "like_escape_and_substring",
            &[
                "CREATE TABLE t(s TEXT)",
                "INSERT INTO t VALUES ('100%'), ('1000'), ('abc'), (''), (NULL)",
            ],
            "SELECT s, s LIKE '100!%' ESCAPE '!', substring(s FROM 2 FOR 2) FROM t ORDER BY s",
            true,
        ),
        case(
            "substring_negative_len_errors",
            &["CREATE TABLE t(s TEXT)", "INSERT INTO t VALUES ('abc')"],
            "SELECT substring(s FROM 1 FOR -1) FROM t",
            false,
        ),
        // Statistical aggregates (Welford extreme floats, empty, 1-row, NULLs)
        case(
            "stat_float8_tiny_1row",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (1e-200)",
            ],
            "SELECT stddev_samp(x), var_pop(x) FROM t",
            false,
        ),
        case(
            "stat_float8_huge_constant",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (1e160), (1e160)",
            ],
            "SELECT var_pop(x), var_samp(x), stddev_samp(x) FROM t",
            false,
        ),
        case(
            "stat_empty_and_nulls",
            &[
                "CREATE TABLE t(x INT)",
                "INSERT INTO t VALUES (NULL), (NULL)",
            ],
            "SELECT stddev_samp(x), stddev_pop(x), var_samp(x), var_pop(x) FROM t",
            false,
        ),
        case(
            "stat_numeric_values",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (1.0), (2.0), (3.0), (NULL)",
            ],
            "SELECT var_samp(x), var_pop(x), stddev_samp(x), stddev_pop(x) FROM t",
            false,
        ),
        // GROUP BY ROLLUP / CUBE / GROUPING SETS + GROUPING()
        case(
            "grouping_sets_complementary_nulls",
            &[
                "CREATE TABLE t(a INT, b TEXT, v INT)",
                "INSERT INTO t VALUES (1, 'x', 10), (1, 'y', 20), (NULL, 'x', 5)",
            ],
            "SELECT a, b, GROUPING(a, b), sum(v) FROM t GROUP BY GROUPING SETS ((a), (b), ()) ORDER BY a, b, GROUPING(a, b)",
            true,
        ),
        case(
            "rollup_empty_table",
            &["CREATE TABLE t(a INT, v INT)"],
            "SELECT a, GROUPING(a), count(*) FROM t GROUP BY ROLLUP(a)",
            false,
        ),
        // Window functions + frames
        case(
            "window_ranking_and_frames",
            &[
                "CREATE TABLE t(g INT, v INT)",
                "INSERT INTO t VALUES (1, 10), (1, 10), (1, 20), (2, 5), (NULL, 7), (NULL, NULL)",
            ],
            "SELECT g, v, row_number() OVER (PARTITION BY g ORDER BY v), \
             rank() OVER (PARTITION BY g ORDER BY v), \
             dense_rank() OVER (PARTITION BY g ORDER BY v), \
             sum(v) OVER (PARTITION BY g ORDER BY v ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING) \
             FROM t ORDER BY g, v",
            true,
        ),
        // Extreme edge values & negative/error paths
        case(
            "float8_half_integer_and_subnormal_casts",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (0.5), (-0.5), (1.5), (-1.5), (2.5), (-2.5), (5e-324)",
            ],
            "SELECT x, CAST(x AS INT), CAST(x AS BIGINT), CAST(x AS NUMERIC) FROM t ORDER BY x",
            true,
        ),
        case(
            "substring_int32_extremes",
            &[
                "CREATE TABLE t(s TEXT)",
                "INSERT INTO t VALUES ('abcdef'), ('')",
            ],
            "SELECT substring(s FROM -2147483648), substring(s FROM 2147483647), \
             substring(s FROM -2147483648 FOR 3), substring(s FROM 2 FOR 2147483647) FROM t ORDER BY s",
            true,
        ),
        case(
            "substring_negative_length_errors",
            &[],
            "SELECT substring('abc' FROM 1 FOR -1)",
            false,
        ),
        case(
            "like_trailing_escape_unreached_is_false",
            &[],
            "SELECT 'a' LIKE 'a\\', 'x' LIKE 'a\\', '' LIKE '\\'",
            false,
        ),
        case(
            "like_trailing_escape_reached_errors",
            &[],
            "SELECT 'ab' LIKE 'a\\'",
            false,
        ),
        case(
            "like_multi_char_escape_errors",
            &[],
            "SELECT 'a' LIKE 'a' ESCAPE 'ab'",
            false,
        ),
        case(
            "invalid_date_cast_errors",
            &[],
            "SELECT CAST('2024-02-30' AS DATE)",
            false,
        ),
        case(
            "scalar_subquery_many_rows_errors",
            &["CREATE TABLE t(x INT)", "INSERT INTO t VALUES (1), (2)"],
            "SELECT (SELECT x FROM t)",
            false,
        ),
        case(
            "pre_1900_dates_and_non_ascii_c_collation",
            &[
                "CREATE TABLE t(d DATE, s TEXT)",
                "INSERT INTO t VALUES (DATE '1850-03-01', 'café'), (DATE '1900-02-28', 'αβγ'), (DATE '1900-03-01', '🎉')",
            ],
            "SELECT d, d + 1, EXTRACT(DOW FROM d), EXTRACT(DOY FROM d), s, upper(s), lower(s) FROM t ORDER BY s",
            true,
        ),
        case(
            "bpchar_like_preserves_trailing_spaces",
            &[
                "CREATE TABLE t(c CHAR(4))",
                "INSERT INTO t VALUES ('ab'), ('ab  '), ('a%  ')",
            ],
            "SELECT c, c LIKE 'ab', c LIKE 'ab  ', c LIKE 'a!%' ESCAPE '!' FROM t ORDER BY c",
            true,
        ),
        case(
            "bpchar_unknown_literal_comparison",
            &[
                "CREATE TABLE t(c CHAR(4))",
                "INSERT INTO t VALUES ('a '), ('ab'), ('ab  ')",
            ],
            "SELECT c, c = 'ab  ', 'ab  ' > c FROM t ORDER BY c",
            true,
        ),
        case(
            "stat_zero_variance_scale_zero",
            &[
                "CREATE TABLE t(x INT, y NUMERIC)",
                "INSERT INTO t VALUES (2, 1.50), (2, 1.50)",
            ],
            "SELECT var_samp(x), stddev_samp(x), var_pop(x), stddev_pop(x), var_samp(y), stddev_samp(y) FROM t",
            false,
        ),
        // Correlated & nested multi-stage plan boundaries
        case(
            "two_level_correlated_subquery",
            &[
                "CREATE TABLE t1(a INT, b BIGINT, s TEXT)",
                "CREATE TABLE t2(a INT, s TEXT)",
                "INSERT INTO t1 VALUES (1, 10, 'x'), (2, 20, 'y'), (NULL, 5, 'x')",
                "INSERT INTO t2 VALUES (1, 'x'), (2, 'z'), (NULL, 'x')",
            ],
            "SELECT t1.a, t1.s FROM t1 WHERE EXISTS \
             (SELECT 1 FROM t2 WHERE t2.a = t1.a AND EXISTS \
              (SELECT 1 FROM t1 AS t3 WHERE t3.s = t2.s AND t3.b >= t1.b)) ORDER BY t1.a",
            true,
        ),
        case(
            "correlated_subquery_in_having_and_case",
            &[
                "CREATE TABLE t1(a INT, s TEXT)",
                "CREATE TABLE t2(a INT, s TEXT)",
                "INSERT INTO t1 VALUES (1, 'x'), (2, 'x'), (3, 'y'), (4, NULL)",
                "INSERT INTO t2 VALUES (10, 'x'), (20, 'z')",
            ],
            "SELECT t1.s, \
             CASE WHEN EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s) \
                  THEN (SELECT max(t2.a) FROM t2 WHERE t2.s = t1.s) \
                  ELSE max(t1.a) END \
             FROM t1 GROUP BY t1.s \
             HAVING count(*) >= (SELECT count(*) FROM t2 WHERE t2.s = t1.s) \
             ORDER BY t1.s",
            true,
        ),
        case(
            "cte_rollup_into_window",
            &[
                "CREATE TABLE t(s TEXT, n NUMERIC)",
                "INSERT INTO t VALUES ('a', 1.50), ('a', 2.50), ('b', 3.00), (NULL, 4.00)",
            ],
            "WITH grp AS (SELECT s, GROUPING(s) AS g, sum(n) AS sn, count(*) AS cnt FROM t GROUP BY ROLLUP(s)) \
             SELECT s, g, sn, cnt, \
             sum(sn) OVER (PARTITION BY g ORDER BY s ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), \
             rank() OVER (ORDER BY cnt DESC, s ASC NULLS LAST) \
             FROM grp ORDER BY g, s",
            true,
        ),
        case(
            "window_over_group_by_aggregate",
            &[
                "CREATE TABLE t(s TEXT, n NUMERIC)",
                "INSERT INTO t VALUES ('a', 1.50), ('a', 2.50), ('b', 3.00), ('c', NULL)",
            ],
            "SELECT s, sum(n), \
             sum(sum(n)) OVER (ORDER BY s ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), \
             dense_rank() OVER (ORDER BY count(*) DESC) \
             FROM t GROUP BY s ORDER BY s",
            true,
        ),
        case(
            "order_by_unprojected_expression",
            &[
                "CREATE TABLE t(a INT, s TEXT)",
                "INSERT INTO t VALUES (2, 'b'), (1, 'A'), (3, 'a'), (NULL, 'c')",
            ],
            "SELECT sub.s FROM (SELECT DISTINCT a, s FROM t) AS sub \
             ORDER BY a DESC NULLS LAST, upper(sub.s) ASC, sub.s ASC LIMIT 3 OFFSET 1",
            true,
        ),
        case(
            "numeric_exact_arith_and_round",
            &[
                "CREATE TABLE t(x NUMERIC, y NUMERIC)",
                "INSERT INTO t VALUES (1e50, -1e50), (0.0000001, 999999999999.9999), (NULL, 1)",
            ],
            "SELECT +x, -x, abs(x), x + y, x - y, x * y, round(x) FROM t",
            false,
        ),
        case(
            "numeric_agg_sum_avg",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (1e50), (-1e50), (NULL)",
            ],
            "SELECT sum(x), avg(x), var_pop(x), stddev_samp(x) FROM t",
            false,
        ),
        case(
            "bc_dates_timestamps_and_extract_year",
            &[
                "CREATE TABLE t(d DATE, ts TIMESTAMP)",
                "INSERT INTO t VALUES (DATE '0001-01-01', TIMESTAMP '0001-12-22 12:30:00.5 BC')",
            ],
            "SELECT d + (-10), EXTRACT(YEAR FROM (d + (-10))), ts, EXTRACT(YEAR FROM ts) FROM t",
            false,
        ),
        case(
            "lateral_inner_and_comma_with_nulls_and_empty",
            &[
                "CREATE TABLE a(k INT, v TEXT)",
                "CREATE TABLE b(k INT, w INT)",
                "INSERT INTO a VALUES (1, 'x'), (2, 'y'), (NULL, 'z'), (1, 'x2')",
                "INSERT INTO b VALUES (1, 10), (1, 20), (3, 30), (NULL, 40)",
            ],
            "SELECT a.k, a.v, l.w FROM a, LATERAL (SELECT b.w FROM b WHERE b.k = a.k) AS l \
             ORDER BY a.k, a.v, l.w",
            true,
        ),
        case(
            "lateral_left_join_with_on_and_empty_matches",
            &[
                "CREATE TABLE a(k INT, v TEXT)",
                "CREATE TABLE b(k INT, w INT)",
                "INSERT INTO a VALUES (1, 'x'), (2, 'y'), (NULL, 'z')",
                "INSERT INTO b VALUES (1, 10), (1, 5), (3, 30)",
            ],
            "SELECT a.k, a.v, l.w FROM a LEFT JOIN LATERAL (SELECT b.w FROM b WHERE b.k = a.k) AS l \
             ON l.w > 7 ORDER BY a.k NULLS LAST, l.w NULLS LAST",
            true,
        ),
        case(
            "lateral_cross_join_with_limit_and_order",
            &[
                "CREATE TABLE a(k INT)",
                "CREATE TABLE b(k INT, w INT)",
                "INSERT INTO a VALUES (1), (2), (NULL)",
                "INSERT INTO b VALUES (1, 30), (1, 10), (1, 20), (2, 5)",
            ],
            "SELECT a.k, l.w FROM a CROSS JOIN LATERAL \
             (SELECT b.w FROM b WHERE b.k = a.k ORDER BY b.w ASC LIMIT 2) AS l \
             ORDER BY a.k, l.w",
            true,
        ),
        case(
            "lateral_nested_and_aggregate",
            &[
                "CREATE TABLE a(k INT)",
                "CREATE TABLE b(k INT, w INT)",
                "INSERT INTO a VALUES (1), (2), (NULL)",
                "INSERT INTO b VALUES (1, 10), (1, 20), (3, 30)",
            ],
            "SELECT a.k, l.cnt, l.tot FROM a LEFT JOIN LATERAL \
             (SELECT count(*) AS cnt, sum(b.w) AS tot FROM b WHERE b.k = a.k) AS l ON true \
             ORDER BY a.k NULLS LAST",
            true,
        ),
        case(
            "int2_arithmetic_and_promotion",
            &[
                "CREATE TABLE t(x SMALLINT, y SMALLINT)",
                "INSERT INTO t VALUES (0, 1), (1234, -1234), (32767, 0), (-32768, 1), (NULL, 5)",
            ],
            "SELECT x, +x, x + 1, x * 2, x = 32768, CAST(x AS INT), CAST(x AS BIGINT), \
             CAST(x AS NUMERIC), CAST(x AS DOUBLE PRECISION) FROM t ORDER BY x NULLS LAST",
            true,
        ),
        case(
            "int2_add_overflow",
            &[
                "CREATE TABLE t(x SMALLINT, y SMALLINT)",
                "INSERT INTO t VALUES (32767, 1)",
            ],
            "SELECT x + y FROM t",
            false,
        ),
        case(
            "int2_neg_min_overflow",
            &[
                "CREATE TABLE t(x SMALLINT)",
                "INSERT INTO t VALUES (-32768)",
            ],
            "SELECT -x FROM t",
            false,
        ),
        case(
            "int2_abs_min_overflow",
            &[
                "CREATE TABLE t(x SMALLINT)",
                "INSERT INTO t VALUES (-32768)",
            ],
            "SELECT abs(x) FROM t",
            false,
        ),
        case(
            "int2_div_min_by_neg1_overflow",
            &[
                "CREATE TABLE t(x SMALLINT, y SMALLINT)",
                "INSERT INTO t VALUES (-32768, -1)",
            ],
            "SELECT x / y FROM t",
            false,
        ),
        case(
            "int2_mod_min_by_neg1_is_zero",
            &[
                "CREATE TABLE t(x SMALLINT, y SMALLINT)",
                "INSERT INTO t VALUES (-32768, -1), (7, 3), (-7, 3), (NULL, 2)",
            ],
            "SELECT x, y, x % y FROM t ORDER BY x NULLS LAST",
            true,
        ),
        case(
            "int2_narrowing_casts_and_rounding",
            &[
                "CREATE TABLE t(n NUMERIC, r DOUBLE PRECISION)",
                "INSERT INTO t VALUES (2.5, 2.5), (3.5, 3.5), (-2.5, -2.5), (32767.4, 32767.0), (-32768.4, -32768.0), (NULL, NULL)",
            ],
            "SELECT CAST(n AS SMALLINT), CAST(r AS SMALLINT) FROM t ORDER BY n NULLS LAST",
            true,
        ),
        case(
            "int2_aggregates_and_date_arith",
            &[
                "CREATE TABLE t(x SMALLINT, d DATE)",
                "INSERT INTO t VALUES (10, DATE '2024-01-01'), (20, DATE '2024-01-10'), (-30, DATE '2024-02-01'), (NULL, NULL)",
            ],
            "SELECT sum(x), avg(x), stddev_samp(x), var_pop(x), min(x), max(x), count(x) FROM t",
            false,
        ),
        case(
            "int2_date_round_substring",
            &[
                "CREATE TABLE t(x SMALLINT, d DATE, n NUMERIC, s TEXT)",
                "INSERT INTO t VALUES (2, DATE '2024-01-01', 12.3456, 'abcdef')",
            ],
            "SELECT d + x, d - x, round(n, x), substring(s FROM x FOR x) FROM t",
            false,
        ),
        case(
            "float4_arithmetic_casts_and_specials",
            &[
                "CREATE TABLE t(x FLOAT4, y FLOAT4)",
                "INSERT INTO t VALUES (0.0, 1.5), (-0.0, 2.5), (1.5, -2.5), (1e-45, 2.0), (3e38, 1.0), (NULL, 1.0)",
            ],
            "SELECT x, +x, -x, abs(x), round(x), x + y, x - y, x * y, x / y, \
             CAST(x AS DOUBLE PRECISION), CAST(x AS NUMERIC), \
             CAST(4567890123456789 AS FLOAT4) FROM t ORDER BY x NULLS LAST",
            true,
        ),
        case(
            "float4_add_overflow",
            &[
                "CREATE TABLE t(x FLOAT4, y FLOAT4)",
                "INSERT INTO t VALUES (3e38, 3e38)",
            ],
            "SELECT x + y FROM t",
            false,
        ),
        case(
            "float4_mul_underflow",
            &[
                "CREATE TABLE t(x FLOAT4, y FLOAT4)",
                "INSERT INTO t VALUES (1e-30, 1e-30)",
            ],
            "SELECT x * y FROM t",
            false,
        ),
        case(
            "float4_real_cast_overflow_and_underflow",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (1e40)",
            ],
            "SELECT CAST(x AS FLOAT4) FROM t",
            false,
        ),
        case(
            "float4_real_cast_underflow",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (1e-46)",
            ],
            "SELECT CAST(x AS FLOAT4) FROM t",
            false,
        ),
        case(
            "float4_mixed_numeric_promotion_and_comparison",
            &[
                "CREATE TABLE t(f FLOAT4, i INT, b BIGINT)",
                "INSERT INTO t VALUES (16777217, 16777217, 4567890123456789)",
            ],
            "SELECT f = i, f < i, f + i, CAST(b AS FLOAT4) = b, COALESCE(f, i) FROM t",
            false,
        ),
        case(
            "float4_aggregates",
            &[
                "CREATE TABLE t(x FLOAT4)",
                "INSERT INTO t VALUES (1.5), (2.5), (3.5), (NULL)",
            ],
            "SELECT sum(x), avg(x), var_pop(x), var_samp(x), stddev_pop(x), stddev_samp(x), min(x), max(x), count(x) FROM t",
            false,
        ),
        // TIME (time without time zone)
        case(
            "time_ordering_24h_and_arith",
            &[
                "CREATE TABLE t(x TIME, d DATE)",
                "INSERT INTO t VALUES (TIME '00:00:00', DATE '2024-01-01'), (TIME '12:34:56.789', DATE '2024-01-01'), (TIME '23:00:00', DATE '2024-01-01'), (TIME '24:00:00', DATE '2024-01-01'), (NULL, DATE '2024-01-01')",
            ],
            "SELECT x, x > TIME '00:00:00', x + INTERVAL '2 hours', x - INTERVAL '1 second', \
             x + INTERVAL '0 seconds', INTERVAL '1 hour' + x, x - TIME '14:00:00', \
             d + x, x + d, CAST(x AS INTERVAL), \
             EXTRACT(HOUR FROM x), EXTRACT(MINUTE FROM x), EXTRACT(SECOND FROM x) \
             FROM t ORDER BY x NULLS LAST",
            true,
        ),
        case(
            "time_timestamp_and_interval_casts",
            &[
                "CREATE TABLE t(ts TIMESTAMP, iv INTERVAL)",
                "INSERT INTO t VALUES (TIMESTAMP '2024-01-01 12:34:56.789', INTERVAL '25 hours'), (TIMESTAMP '1999-12-31 23:59:59.5', INTERVAL '-1 hour'), (TIMESTAMP '0001-01-01 00:00:00 BC', INTERVAL '24 hours'), (NULL, NULL)",
            ],
            "SELECT CAST(ts AS TIME), CAST(iv AS TIME) FROM t ORDER BY ts NULLS LAST",
            true,
        ),
        case(
            "time_date_add_overflow",
            &[
                "CREATE TABLE t(d DATE, x TIME)",
                "INSERT INTO t VALUES (DATE '294276-12-31', TIME '24:00:00')",
            ],
            "SELECT d + x FROM t",
            false,
        ),
        case(
            "time_extract_year_errors",
            &[
                "CREATE TABLE t(x TIME)",
                "INSERT INTO t VALUES (TIME '12:34:56')",
            ],
            "SELECT EXTRACT(YEAR FROM x) FROM t",
            false,
        ),
        case(
            "time_extract_day_errors",
            &[
                "CREATE TABLE t(x TIME)",
                "INSERT INTO t VALUES (TIME '12:34:56')",
            ],
            "SELECT EXTRACT(DAY FROM x) FROM t",
            false,
        ),
        case(
            "time_unknown_literal_and_aggregates",
            &[
                "CREATE TABLE t(x TIME)",
                "INSERT INTO t VALUES (TIME '00:00:00'), (TIME '12:30:00.5'), (TIME '24:00:00'), (NULL)",
            ],
            "SELECT min(x), max(x), count(x), count(*) FROM t WHERE x >= '00:00:00'",
            false,
        ),
        // TIMESTAMPTZ (timestamp with time zone)
        case(
            "timestamptz_offsets_z_24h_and_bc",
            &[
                "CREATE TABLE t(id INT, tz TIMESTAMPTZ)",
                "INSERT INTO t VALUES \
                 (1, TIMESTAMPTZ '2024-01-01 00:00:00+02'), \
                 (2, TIMESTAMPTZ '2024-01-01 00:00:00-05:30'), \
                 (3, TIMESTAMPTZ '2024-01-01T00:00:00Z'), \
                 (4, TIMESTAMPTZ '1999-12-31 24:00:00+00'), \
                 (5, TIMESTAMPTZ '4714-11-24 00:00:00+00 BC'), \
                 (6, TIMESTAMPTZ '0001-12-22 12:30:00.500+00 BC'), \
                 (7, TIMESTAMPTZ 'epoch'), \
                 (8, NULL)",
            ],
            "SELECT id, tz FROM t ORDER BY id",
            true,
        ),
        case(
            "timestamptz_casts_and_mixed_comparisons",
            &[
                "CREATE TABLE t(d DATE, ts TIMESTAMP, tz TIMESTAMPTZ)",
                "INSERT INTO t VALUES \
                 (DATE '2024-01-01', TIMESTAMP '2024-01-01 12:34:56.789', TIMESTAMPTZ '2024-01-01 12:34:56.789+00'), \
                 (DATE '1999-12-31', TIMESTAMP '1999-12-31 23:59:59.5', TIMESTAMPTZ '1999-12-31 23:59:59.5+00'), \
                 (NULL, NULL, NULL)",
            ],
            "SELECT CAST(d AS TIMESTAMPTZ), CAST(ts AS TIMESTAMPTZ), CAST(tz AS TIMESTAMP), \
             CAST(tz AS DATE), CAST(tz AS TIME), d = tz, ts = tz, tz = '2024-01-01 14:34:56.789+02' \
             FROM t ORDER BY d NULLS LAST",
            true,
        ),
        case(
            "timestamptz_arith_and_extract",
            &[
                "CREATE TABLE t(tz TIMESTAMPTZ, iv INTERVAL)",
                "INSERT INTO t VALUES \
                 (TIMESTAMPTZ '2024-01-31 12:34:56.789+00', INTERVAL '1 month'), \
                 (TIMESTAMPTZ '2000-01-01 00:00:00+00', INTERVAL '-1 day'), \
                 (TIMESTAMPTZ '0001-12-22 12:30:00+00 BC', INTERVAL '10 days'), \
                 (NULL, INTERVAL '1 day')",
            ],
            "SELECT tz + iv, iv + tz, tz - iv, tz - TIMESTAMPTZ '2024-01-01 06:00:00+00', \
             EXTRACT(YEAR FROM tz), EXTRACT(MONTH FROM tz), EXTRACT(DAY FROM tz), \
             EXTRACT(QUARTER FROM tz), EXTRACT(DOW FROM tz), EXTRACT(DOY FROM tz), \
             EXTRACT(HOUR FROM tz), EXTRACT(MINUTE FROM tz), EXTRACT(SECOND FROM tz) \
             FROM t ORDER BY tz NULLS LAST",
            true,
        ),
        case(
            "timestamptz_sub_overflow",
            &[
                "CREATE TABLE t(a TIMESTAMPTZ, b TIMESTAMPTZ)",
                "INSERT INTO t VALUES (TIMESTAMPTZ '294276-12-31 23:59:59.999999+00', TIMESTAMPTZ '4714-11-24 00:00:00+00 BC')",
            ],
            "SELECT a - b FROM t",
            false,
        ),
        case(
            "timestamptz_date_cast_overflow",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '300000-01-01')",
            ],
            "SELECT CAST(d AS TIMESTAMPTZ) FROM t",
            false,
        ),
        // Statement parameters (`$1`, `$2`, ...) — M5.15
        param_case(
            "params_select_filter_and_null",
            &[
                "CREATE TABLE t(a INT, b TEXT)",
                "INSERT INTO t VALUES (1, 'x'), (2, 'y'), (NULL, 'z')",
            ],
            "SELECT a, b, $1, $2 FROM t WHERE (a = $1 OR b = $2) AND TRUE ORDER BY a NULLS LAST",
            true,
            vec![
                (TypeName::Int4, serde_json::json!(1), "1"),
                (TypeName::Text, serde_json::json!("z"), "'z'"),
            ],
        ),
        param_case(
            "params_null_arg",
            &[
                "CREATE TABLE t(a INT, b TEXT)",
                "INSERT INTO t VALUES (1, 'x'), (NULL, 'y')",
            ],
            "SELECT a, b FROM t WHERE a IS NOT DISTINCT FROM $1 ORDER BY b",
            true,
            vec![(TypeName::Int4, serde_json::Value::Null, "NULL")],
        ),
        param_case(
            "params_correlated_subquery",
            &[
                "CREATE TABLE t1(a INT)",
                "CREATE TABLE t2(a INT, v INT)",
                "INSERT INTO t1 VALUES (1), (2), (3)",
                "INSERT INTO t2 VALUES (1, 10), (2, 20), (3, 5)",
            ],
            "SELECT t1.a FROM t1 WHERE EXISTS \
             (SELECT 1 FROM t2 WHERE t2.a = t1.a AND t2.v >= $1) ORDER BY t1.a",
            true,
            vec![(TypeName::Int4, serde_json::json!(10), "10")],
        ),
        param_case(
            "params_lateral_and_with",
            &[
                "CREATE TABLE t(a INT)",
                "INSERT INTO t VALUES (1), (2), (3)",
            ],
            "WITH c AS (SELECT a FROM t WHERE a >= $1) \
             SELECT c.a, l.s FROM c, LATERAL (SELECT c.a + $2 AS s) AS l ORDER BY c.a",
            true,
            vec![
                (TypeName::Int4, serde_json::json!(2), "2"),
                (TypeName::Int4, serde_json::json!(100), "100"),
            ],
        ),
        param_case(
            "params_values_root_and_scalar",
            &[],
            "VALUES ($1, $2, (SELECT $1 + 1))",
            false,
            vec![
                (TypeName::Int4, serde_json::json!(7), "7"),
                (TypeName::Text, serde_json::json!("ok"), "'ok'"),
            ],
        ),
        // Recursive CTEs (`WITH RECURSIVE`) — M5.16
        case(
            "with_recursive_union_all_1_to_5",
            &[],
            "WITH RECURSIVE cnt(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM cnt WHERE n < 5) \
             SELECT n FROM cnt ORDER BY n",
            true,
        ),
        case(
            "with_recursive_graph_cycle_union_distinct",
            &[
                "CREATE TABLE edge(src INT, dst INT)",
                "INSERT INTO edge VALUES (1, 2), (2, 3), (3, 1), (3, 4), (4, 2)",
            ],
            "WITH RECURSIVE reach(node) AS ( \
                SELECT 1 \
                UNION \
                SELECT e.dst FROM reach r JOIN edge e ON r.node = e.src \
             ) SELECT node FROM reach ORDER BY node",
            true,
        ),
        case(
            "with_recursive_non_recursive_cte",
            &[
                "CREATE TABLE t(a INT)",
                "INSERT INTO t VALUES (10), (20), (30)",
            ],
            "WITH RECURSIVE c AS (SELECT a FROM t WHERE a >= 20) SELECT a FROM c ORDER BY a",
            true,
        ),
        case(
            "with_recursive_where_join_order_limit",
            &[
                "CREATE TABLE label(id INT, name TEXT)",
                "INSERT INTO label VALUES (1, 'one'), (2, 'two'), (3, 'three'), (4, 'four'), (5, 'five')",
            ],
            "WITH RECURSIVE cnt(n) AS ( \
                SELECT 1 \
                UNION ALL \
                SELECT n + 1 FROM cnt WHERE n < 5 AND TRUE \
             ) SELECT cnt.n, label.name \
               FROM cnt JOIN label ON cnt.n = label.id \
               WHERE cnt.n >= 2 AND TRUE \
               ORDER BY cnt.n DESC LIMIT 3",
            true,
        ),
    ]
}

/// **Layer 2:** Dedicated `opErrorFree` / `aggErrorFree` soundness falsifier.
/// Every case exercises an op or aggregate that `Sqlemma/Dialects/Postgres.lean` claims never
/// fails (`opErrorFree = true` / `aggErrorFree = true`) over adversarial table rows. Any runtime
/// error from real PostgreSQL is reported as [`MismatchKind::ErrorFreeSoundnessViolation`].
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "declarative list of error-free differential test cases"
)]
pub fn error_free_cases() -> Vec<DiffCase> {
    vec![
        ef_case(
            "ef_unary_plus_int4_min",
            &[
                "CREATE TABLE t(x INT)",
                "INSERT INTO t VALUES (-2147483648), (2147483647), (0), (NULL)",
            ],
            "SELECT +x FROM t",
        ),
        ef_case(
            "ef_int4_widening_casts",
            &[
                "CREATE TABLE t(x INT)",
                "INSERT INTO t VALUES (-2147483648), (2147483647), (0), (NULL)",
            ],
            "SELECT CAST(x AS BIGINT), CAST(x AS DOUBLE PRECISION), CAST(x AS NUMERIC) FROM t",
        ),
        ef_case(
            "ef_int8_widening_casts",
            &[
                "CREATE TABLE t(x BIGINT)",
                "INSERT INTO t VALUES (-9223372036854775808), (9223372036854775807), (0), (NULL)",
            ],
            "SELECT CAST(x AS DOUBLE PRECISION), CAST(x AS NUMERIC) FROM t",
        ),
        ef_case(
            "ef_real_neg_abs_round",
            &[
                "CREATE TABLE t(x DOUBLE PRECISION)",
                "INSERT INTO t VALUES (-0.0), (0.0), (1e-308), (1e308), (-1e308), (NULL)",
            ],
            "SELECT -x, abs(x), round(x), CAST(x AS NUMERIC) FROM t",
        ),
        ef_case(
            "ef_numeric_unary_ops",
            &[
                "CREATE TABLE t(x NUMERIC)",
                "INSERT INTO t VALUES (1e50), (-1e50), (0.0000001), (NUMERIC 'NaN'), (NUMERIC 'Infinity'), (NULL)",
            ],
            "SELECT +x, -x, abs(x) FROM t",
        ),
        ef_case(
            "ef_timestamp_to_date",
            &[
                "CREATE TABLE t(ts TIMESTAMP)",
                "INSERT INTO t VALUES (TIMESTAMP '294276-12-31 23:59:59.999999'), (TIMESTAMP '4713-01-01 00:00:00 BC'), (NULL)",
            ],
            "SELECT CAST(ts AS DATE) FROM t",
        ),
        ef_case(
            "ef_extract_date_valid_parts",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2000-01-01'), (DATE '2024-02-29'), (DATE '1970-01-01'), (DATE '4713-01-01 BC'), (DATE '5874897-12-31'), (NULL)",
            ],
            "SELECT EXTRACT(YEAR FROM d), EXTRACT(MONTH FROM d), EXTRACT(DAY FROM d), \
             EXTRACT(QUARTER FROM d), EXTRACT(DOW FROM d), EXTRACT(DOY FROM d) FROM t",
        ),
        ef_case(
            "ef_extract_timestamp_all_parts",
            &[
                "CREATE TABLE t(ts TIMESTAMP)",
                "INSERT INTO t VALUES (TIMESTAMP '2024-02-29 23:59:59.123456'), (TIMESTAMP '2000-01-01 00:00:00'), (TIMESTAMP '4713-01-01 00:00:00 BC'), (NULL)",
            ],
            "SELECT EXTRACT(YEAR FROM ts), EXTRACT(MONTH FROM ts), EXTRACT(DAY FROM ts), \
             EXTRACT(QUARTER FROM ts), EXTRACT(DOW FROM ts), EXTRACT(DOY FROM ts), \
             EXTRACT(HOUR FROM ts), EXTRACT(MINUTE FROM ts), EXTRACT(SECOND FROM ts) FROM t",
        ),
        ef_case(
            "ef_text_upper_lower_substring2_concat",
            &[
                "CREATE TABLE t(s TEXT, n INT)",
                "INSERT INTO t VALUES ('AbC', -5), ('', 0), ('xyz', 100), (NULL, 1)",
            ],
            "SELECT upper(s), lower(s), substring(s FROM n), s || s FROM t",
        ),
        ef_case(
            "ef_agg_error_free",
            &[
                "CREATE TABLE t(a INT, b BIGINT, x NUMERIC, s TEXT)",
                "INSERT INTO t VALUES (2147483647, 9223372036854775807, 1e50, 'a'), (-2147483648, -9223372036854775808, -1e50, 'b'), (NULL, NULL, NULL, NULL)",
            ],
            "SELECT count(*), count(x), sum(b), avg(a), avg(b), stddev_samp(a), var_pop(b), min(x), max(x), min(s), max(s) FROM t",
        ),
        ef_case(
            "ef_lateral_inner_and_left",
            &[
                "CREATE TABLE a(k INT, s TEXT)",
                "CREATE TABLE b(k INT, w INT)",
                "INSERT INTO a VALUES (1, 'a'), (2, 'b'), (NULL, NULL)",
                "INSERT INTO b VALUES (1, 10), (1, 20), (3, 30)",
            ],
            "SELECT a.k, upper(a.s), l.w FROM a LEFT JOIN LATERAL \
             (SELECT b.w FROM b WHERE b.k = a.k) AS l ON l.w > 15",
        ),
        ef_case(
            "ef_int2_widening_unary_plus_and_aggs",
            &[
                "CREATE TABLE t(x SMALLINT)",
                "INSERT INTO t VALUES (-32768), (32767), (0), (NULL)",
            ],
            "SELECT +x, CAST(x AS INT), CAST(x AS BIGINT), CAST(x AS NUMERIC), CAST(x AS DOUBLE PRECISION) FROM t",
        ),
        ef_case(
            "ef_int2_agg_error_free",
            &[
                "CREATE TABLE t(x SMALLINT)",
                "INSERT INTO t VALUES (-32768), (32767), (0), (NULL)",
            ],
            "SELECT count(x), avg(x), stddev_samp(x), stddev_pop(x), var_samp(x), var_pop(x), min(x), max(x) FROM t",
        ),
        ef_case(
            "ef_float4_unary_widening_and_int_casts",
            &[
                "CREATE TABLE t(x FLOAT4, i2 SMALLINT, i4 INT, i8 BIGINT)",
                "INSERT INTO t VALUES (-0.0, -32768, -2147483648, -9223372036854775808), (3.4e38, 32767, 2147483647, 9223372036854775807), (1e-45, 0, 0, 0), (NULL, NULL, NULL, NULL)",
            ],
            "SELECT +x, -x, abs(x), round(x), CAST(x AS DOUBLE PRECISION), CAST(x AS NUMERIC), \
             CAST(i2 AS FLOAT4), CAST(i4 AS FLOAT4), CAST(i8 AS FLOAT4) FROM t",
        ),
        ef_case(
            "ef_time_casts_arith_and_extract",
            &[
                "CREATE TABLE t(x TIME, ts TIMESTAMP, iv INTERVAL)",
                "INSERT INTO t VALUES (TIME '00:00:00', TIMESTAMP '294276-12-31 23:59:59.999999', INTERVAL '2562047788 hours'), (TIME '24:00:00', TIMESTAMP '4713-01-01 00:00:00 BC', INTERVAL '-2562047788 hours'), (TIME '12:34:56.789', TIMESTAMP '1999-12-31 23:59:59.5', INTERVAL '0 seconds'), (NULL, NULL, NULL)",
            ],
            "SELECT CAST(ts AS TIME), CAST(x AS INTERVAL), CAST(iv AS TIME), \
             x - TIME '24:00:00', x + iv, iv + x, x - iv, \
             EXTRACT(HOUR FROM x), EXTRACT(MINUTE FROM x), EXTRACT(SECOND FROM x) FROM t",
        ),
        ef_case(
            "ef_timestamptz_to_time_and_extract",
            &[
                "CREATE TABLE t(tz TIMESTAMPTZ)",
                "INSERT INTO t VALUES \
                 (TIMESTAMPTZ '294276-12-31 23:59:59.999999+00'), \
                 (TIMESTAMPTZ '4714-11-24 00:00:00+00 BC'), \
                 (TIMESTAMPTZ '1999-12-31 23:59:59.5+00'), \
                 (NULL)",
            ],
            "SELECT CAST(tz AS TIME), \
             EXTRACT(YEAR FROM tz), EXTRACT(MONTH FROM tz), EXTRACT(DAY FROM tz), \
             EXTRACT(QUARTER FROM tz), EXTRACT(DOW FROM tz), EXTRACT(DOY FROM tz), \
             EXTRACT(HOUR FROM tz), EXTRACT(MINUTE FROM tz), EXTRACT(SECOND FROM tz) FROM t",
        ),
        ef_param_case(
            "ef_params_coalesce_and_eq",
            &[
                "CREATE TABLE t(a INT, b TEXT)",
                "INSERT INTO t VALUES (-2147483648, 'a'), (2147483647, NULL), (NULL, 'b')",
            ],
            "SELECT COALESCE(a, $1), a = $1, b IS NOT DISTINCT FROM $2 FROM t",
            vec![
                (TypeName::Int4, serde_json::json!(0), "0"),
                (TypeName::Text, serde_json::Value::Null, "NULL"),
            ],
        ),
    ]
}

/// **Layer 3:** Deterministic seeded recursive SQL expression and multi-stage plan generator over
/// small 13-type tables (`SMALLINT`, `INT`, `BIGINT`, `NUMERIC`, `FLOAT4`, `DOUBLE PRECISION`,
/// `TEXT`, `CHAR(4)`, `BOOLEAN`, `DATE`, `TIME`, `TIMESTAMP`, `INTERVAL`) with `NULL`s, duplicates,
/// `LATERAL` joins, and extreme boundary values (`NaN`, `±Infinity`, `5e-324`, `3.4028235e38`,
/// `1.1754944e-38`, `24:00:00`, half-integers, pre-1900 dates, non-ASCII UTF-8).
#[must_use]
pub fn fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    generator::generate_fuzz_cases(seed, count)
}

/// **Layer 4:** Adversarial seeded recursive SQL generator restricted exclusively to constructs
/// where Lean's `Plan.errorFree` / `Expr.errorFree` / `opErrorFree` / `aggErrorFree` return `true`,
/// populated with extreme PostgreSQL boundary values to hunt for `ErrorFreeSoundnessViolation`s.
#[must_use]
pub fn error_free_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    generator::generate_error_free_fuzz_cases(seed, count)
}

/// Chaos falsification generator: mixes ~50% standard recursive `GenMode::All` queries with ~50%
/// targeted low/zero-coverage LHS shapes (self-set-ops, right-nested inner joins, stacked filters,
/// and idempotent/tautological/erroring expressions) for `conformance falsify --fuzz`.
#[must_use]
pub fn falsify_chaos_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    generator::generate_falsify_chaos_cases(seed, count)
}

/// Collect all [`DiffCase`]s for `suite`.
#[must_use]
pub fn collect_cases(suite: DiffSuite, seed: u64, fuzz_count: usize) -> Vec<DiffCase> {
    match suite {
        DiffSuite::Boundary => boundary_cases(),
        DiffSuite::ErrorFree => error_free_cases(),
        DiffSuite::Fuzz => fuzz_cases(seed, fuzz_count),
        DiffSuite::ErrorFreeFuzz => error_free_fuzz_cases(seed, fuzz_count),
        DiffSuite::Regress => Vec::new(),
        DiffSuite::All => {
            let mut all = boundary_cases();
            all.extend(error_free_cases());
            all.extend(fuzz_cases(seed, fuzz_count));
            all
        }
    }
}

/// Resolve the `psql` executable path (defaults to `"psql"` on `PATH`).
#[must_use]
pub fn default_psql() -> PathBuf {
    Path::new("psql").to_path_buf()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{DateText, NumericText, TimestampText, TimestamptzText};

    struct MockOracle(Vec<PgOutcome>);

    impl PgOracle for MockOracle {
        fn run_case(&mut self, _case: &DiffCase) -> std::result::Result<PgOutcome, DiffPgError> {
            Ok(self.0.remove(0))
        }
    }

    #[test]
    fn psql_output_parser_distinguishes_empty_null_and_blank_string() {
        assert_eq!(
            PsqlOracle::parse_output(""),
            Vec::<Vec<Option<String>>>::new()
        );
        assert_eq!(
            PsqlOracle::parse_output(&format!("{PSQL_NULL_SENTINEL}\n")),
            vec![vec![None]]
        );
        assert_eq!(
            PsqlOracle::parse_output("\n"),
            vec![vec![Some(String::new())]]
        );
        assert_eq!(
            PsqlOracle::parse_output(&format!("café{PSQL_RECORD_SEP}\n")),
            vec![vec![Some("café".into())], vec![Some(String::new())]]
        );
        assert_eq!(
            PsqlOracle::parse_output(&format!("{PSQL_RECORD_SEP}\n")),
            vec![vec![Some(String::new())], vec![Some(String::new())]]
        );
        assert_eq!(
            PsqlOracle::parse_output(&format!(
                "1{PSQL_FIELD_SEP}abc{PSQL_RECORD_SEP}{PSQL_NULL_SENTINEL}{PSQL_FIELD_SEP}t\n"
            )),
            vec![
                vec![Some("1".into()), Some("abc".into())],
                vec![None, Some("t".into())],
            ]
        );
    }

    #[test]
    fn values_match_handles_numeric_real_bool_date_timestamp_and_null() {
        assert!(values_match(&Value::Null, TypeName::Int4, None));
        assert!(!values_match(&Value::Null, TypeName::Int4, Some("0")));
        assert!(values_match(&Value::Bool(true), TypeName::Bool, Some("t")));
        assert!(values_match(&Value::Bool(false), TypeName::Bool, Some("f")));
        assert!(values_match(
            &Value::Numeric(NumericText {
                numeric: "1.20".into()
            }),
            TypeName::Numeric,
            Some("1.20")
        ));
        assert!(!values_match(
            &Value::Numeric(NumericText {
                numeric: "1.20".into()
            }),
            TypeName::Numeric,
            Some("1.2")
        ));
        assert!(values_match(
            &Value::Numeric(NumericText {
                numeric: "NaN".into()
            }),
            TypeName::Numeric,
            Some("NaN")
        ));
        assert!(values_match(
            &Value::Numeric(NumericText {
                numeric: "Infinity".into()
            }),
            TypeName::Numeric,
            Some("Infinity")
        ));
        assert!(values_match(
            &Value::Numeric(NumericText {
                numeric: "-Infinity".into()
            }),
            TypeName::Numeric,
            Some("-Infinity")
        ));
        assert!(values_match(
            &Value::real(f64::NAN),
            TypeName::Real,
            Some("NaN")
        ));
        assert!(values_match(
            &Value::Date(DateText {
                date: "2024-02-29".into()
            }),
            TypeName::Date,
            Some("2024-02-29")
        ));
        assert!(values_match(
            &Value::Timestamp(TimestampText {
                timestamp: "2024-02-29 12:00:00.5".into()
            }),
            TypeName::Timestamp,
            Some("2024-02-29 12:00:00.500000")
        ));
        assert!(values_match(
            &Value::Timestamp(TimestampText {
                timestamp: "0001-12-22 12:30:00.5 BC".into()
            }),
            TypeName::Timestamp,
            Some("0001-12-22 12:30:00.500000 BC")
        ));
        assert!(values_match(
            &Value::Timestamp(TimestampText {
                timestamp: "0001-12-22 12:30:00 BC".into()
            }),
            TypeName::Timestamp,
            Some("0001-12-22 12:30:00.000000 BC")
        ));
        assert!(values_match(
            &Value::Timestamptz(TimestamptzText {
                timestamptz: "2024-02-29 12:00:00.5+00".into()
            }),
            TypeName::Timestamptz,
            Some("2024-02-29 12:00:00.500000+00")
        ));
        assert!(values_match(
            &Value::Timestamptz(TimestamptzText {
                timestamptz: "0001-12-22 12:30:00+00 BC".into()
            }),
            TypeName::Timestamptz,
            Some("0001-12-22 12:30:00.000000+00 BC")
        ));
    }

    #[test]
    fn compare_outcomes_flags_error_free_soundness_violation() {
        let c = ef_case("ef_test", &["CREATE TABLE t(x INT)"], "SELECT +x FROM t");
        let sq = SqlemmaOutcome::Rows {
            rows: vec![vec![Value::Int(1)]],
            types: vec![TypeName::Int4],
            error_free: false,
            rewritten: false,
        };
        let pg = PgOutcome::Error("ERROR: boom".into());
        let m = compare_outcomes(&c, &sq, &pg).expect("must report violation");
        assert_eq!(m.kind, MismatchKind::ErrorFreeSoundnessViolation);

        // Even when `case.expect_error_free` is false, `sq.error_free == true` promotes
        // `SqlemmaOkPgError` to `ErrorFreeSoundnessViolation`.
        let c2 = case(
            "fuzz_test",
            &["CREATE TABLE t(x INT)"],
            "SELECT +x FROM t",
            false,
        );
        let sq2 = SqlemmaOutcome::Rows {
            rows: vec![vec![Value::Int(1)]],
            types: vec![TypeName::Int4],
            error_free: true,
            rewritten: false,
        };
        let m2 = compare_outcomes(&c2, &sq2, &pg).expect("must report violation");
        assert_eq!(m2.kind, MismatchKind::ErrorFreeSoundnessViolation);
    }

    #[test]
    fn boundary_and_error_free_cases_translate_cleanly_in_frontend() {
        for c in boundary_cases().into_iter().chain(error_free_cases()) {
            let mut cat = Catalog::default();
            for stmt_sql in &c.setup {
                let stmt = parse_statement(stmt_sql)
                    .unwrap_or_else(|rej| panic!("{}: parse `{stmt_sql}`: {rej:?}", c.name));
                let planned = plan_statement(&cat, &stmt);
                match planned.action {
                    Action::Apply { edit, .. } => cat.apply(edit),
                    Action::Skip { reject, .. } => {
                        panic!("{}: setup `{stmt_sql}` rejected: {reject:?}", c.name);
                    }
                    Action::Query(_) => {
                        panic!("{}: unexpected query in setup `{stmt_sql}`", c.name);
                    }
                }
            }
            let stmt = parse_statement(&c.query)
                .unwrap_or_else(|rej| panic!("{}: parse `{}`: {rej:?}", c.name, c.query));
            let param_types: Vec<TypeName> = c.params.iter().map(|(ty, _, _)| *ty).collect();
            let res = if param_types.is_empty() {
                query_of(&cat, &stmt)
            } else {
                query_of_params(&cat, &stmt, &param_types)
            };
            match res {
                Ok(_) => {}
                Err(Reject::Fail(_)) if !c.expect_error_free => {}
                Err(rej) => panic!("{}: query `{}` rejected: {rej:?}", c.name, c.query),
            }
        }
    }

    #[test]
    fn fuzz_cases_are_deterministic_and_parseable() {
        let a = fuzz_cases(42, 30);
        let b = fuzz_cases(42, 30);
        assert_eq!(a, b);
        assert_eq!(a.len(), 30);
        for c in &a {
            let mut cat = Catalog::default();
            for stmt_sql in &c.setup {
                let stmt = parse_statement(stmt_sql)
                    .unwrap_or_else(|rej| panic!("{}: parse `{stmt_sql}`: {rej:?}", c.name));
                let planned = plan_statement(&cat, &stmt);
                if let Action::Apply { edit, .. } = planned.action {
                    cat.apply(edit);
                }
            }
            // Every generated query must at least parse cleanly (Ok or Reject::Unsupported,
            // never a syntax/semantic Fail).
            if let Err(Reject::Fail(msg)) =
                parse_statement(&c.query).and_then(|s| query_of(&cat, &s))
            {
                panic!("{}: generated invalid SQL `{}`: {msg}", c.name, c.query);
            }
        }
    }

    #[test]
    fn error_free_fuzz_cases_are_deterministic_and_parseable() {
        let a = error_free_fuzz_cases(42, 30);
        let b = error_free_fuzz_cases(42, 30);
        assert_eq!(a, b);
        assert_eq!(a.len(), 30);
        for c in &a {
            assert!(c.expect_error_free, "{}: must expect_error_free", c.name);
            let mut cat = Catalog::default();
            for stmt_sql in &c.setup {
                let stmt = parse_statement(stmt_sql)
                    .unwrap_or_else(|rej| panic!("{}: parse `{stmt_sql}`: {rej:?}", c.name));
                let planned = plan_statement(&cat, &stmt);
                if let Action::Apply { edit, .. } = planned.action {
                    cat.apply(edit);
                }
            }
            if let Err(Reject::Fail(msg)) =
                parse_statement(&c.query).and_then(|s| query_of(&cat, &s))
            {
                panic!("{}: generated invalid SQL `{}`: {msg}", c.name, c.query);
            }
        }
    }

    #[test]
    fn falsify_chaos_cases_are_deterministic_and_parseable() {
        let a = falsify_chaos_cases(42, 60);
        let b = falsify_chaos_cases(42, 60);
        assert_eq!(a, b);
        assert_eq!(a.len(), 60);
        for c in &a {
            let mut cat = Catalog::default();
            for stmt_sql in &c.setup {
                let stmt = parse_statement(stmt_sql)
                    .unwrap_or_else(|rej| panic!("{}: parse `{stmt_sql}`: {rej:?}", c.name));
                let planned = plan_statement(&cat, &stmt);
                if let Action::Apply { edit, .. } = planned.action {
                    cat.apply(edit);
                }
            }
            if let Err(Reject::Fail(msg)) =
                parse_statement(&c.query).and_then(|s| query_of(&cat, &s))
            {
                panic!("{}: generated invalid SQL `{}`: {msg}", c.name, c.query);
            }
        }
    }

    #[test]
    fn parse_locale_output_and_c_locale_check() {
        assert_eq!(
            PsqlOracle::parse_locale_output(&format!("C{PSQL_FIELD_SEP}POSIX\n")),
            Some(("C".to_owned(), "POSIX".to_owned()))
        );
        assert_eq!(
            PsqlOracle::parse_locale_output(&format!("\nen_US.UTF-8{PSQL_FIELD_SEP}en_US.UTF-8\n")),
            Some(("en_US.UTF-8".to_owned(), "en_US.UTF-8".to_owned()))
        );
        assert_eq!(PsqlOracle::parse_locale_output("C\n"), None);
        assert_eq!(
            PsqlOracle::parse_locale_output(&format!("C{PSQL_FIELD_SEP}\n")),
            None
        );
        assert!(PsqlOracle::is_c_locale("C"));
        assert!(PsqlOracle::is_c_locale("c"));
        assert!(PsqlOracle::is_c_locale("POSIX"));
        assert!(PsqlOracle::is_c_locale("posix"));
        assert!(!PsqlOracle::is_c_locale("en_US.UTF-8"));
        assert!(!PsqlOracle::is_c_locale("C.UTF-8"));
    }

    #[test]
    fn mock_oracle_bag_comparison_works() {
        let c = case("bag", &[], "SELECT 1", false);
        let sq = SqlemmaOutcome::Rows {
            rows: vec![vec![Value::Int(2)], vec![Value::Int(1)]],
            types: vec![TypeName::Int4],
            error_free: true,
            rewritten: false,
        };
        let mut oracle = MockOracle(vec![PgOutcome::Rows(vec![
            vec![Some("1".into())],
            vec![Some("2".into())],
        ])]);
        let pg = oracle.run_case(&c).expect("mock");
        assert!(compare_outcomes(&c, &sq, &pg).is_none());
    }
}
