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

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use thiserror::Error;

pub use super::DiffCase;
pub use super::pg_gen::{boundary_cases, error_free_cases};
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

impl std::str::FromStr for DiffSuite {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "all" => Ok(Self::All),
            "boundary" => Ok(Self::Boundary),
            "error-free" => Ok(Self::ErrorFree),
            "fuzz" => Ok(Self::Fuzz),
            "error-free-fuzz" => Ok(Self::ErrorFreeFuzz),
            "regress" => Ok(Self::Regress),
            other => Err(format!(
                "unknown suite `{other}`: expected all, boundary, error-free, fuzz, error-free-fuzz, or regress"
            )),
        }
    }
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
    fn parse_locale_output(stdout: &str) -> Option<(String, String)> {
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
    fn is_c_locale(locale: &str) -> bool {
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
    fn build_script(case: &DiffCase) -> String {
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
    pub(super) fn parse_output(stdout: &str) -> Vec<Vec<Option<String>>> {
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
    /// An internal frontend/runner/protocol failure (never equivalent to a SQL runtime error).
    InternalFail(String),
    Unsupported(String),
}

/// Classification of a discrepancy between `sqlemma` and real PostgreSQL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MismatchKind {
    /// Real PostgreSQL raised an error on an op/agg marked `opErrorFree`/`aggErrorFree = true`.
    ErrorFreeSoundnessViolation,
    /// `exec(normalize(P))` diverged from `exec(P)` (bag inequality or error mismatch).
    RewriteDivergence,
    /// `sqlemma-run` returned an internal protocol/elaborator failure rather than a SQL error.
    SqlemmaInternalFail,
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
            Self::SqlemmaInternalFail => write!(f, "SQLEMMA INTERNAL FAIL"),
            Self::ValueMismatch => write!(f, "VALUE MISMATCH"),
            Self::SqlemmaErrorPgOk => write!(f, "SQLEMMA ERROR / PG OK"),
            Self::SqlemmaOkPgError => write!(f, "SQLEMMA OK / PG ERROR"),
        }
    }
}

/// Whether an `EngineError::Fail(msg)` from `sqlemma-run` indicates an internal protocol,
/// schema, or elaborator invariant failure (rather than a SQL literal/type/arity rejection
/// that PostgreSQL also raises).
#[must_use]
pub(super) fn is_internal_runner_fail(msg: &str) -> bool {
    msg.starts_with("malformed request:")
        || msg.starts_with("internal:")
        || msg.starts_with("unknown type name ")
        || msg.starts_with("unknown operator ")
        || msg.starts_with("unknown aggregate ")
        || msg.starts_with("unknown table ")
        || msg.starts_with("schema length mismatch")
        || msg.starts_with("row count mismatch in VALUES")
        || msg.starts_with("simpleCase ")
        || msg.contains(" is out of range")
        || msg.starts_with("expected ")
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
    fn count_kind(&self, kind: MismatchKind) -> usize {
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
    SetupRuntimeError(String),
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
                        EngineError::RuntimeError => PreparedCase::SetupRuntimeError(format!(
                            "runtime error in setup: {stmt_sql}"
                        )),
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
        PreparedCase::Error(msg) | PreparedCase::SetupRuntimeError(msg) => {
            return Ok((SqlemmaOutcome::Error(msg), None));
        }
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
        Err(EngineError::Fail(msg)) => {
            if is_internal_runner_fail(&msg) {
                SqlemmaOutcome::InternalFail(msg)
            } else {
                SqlemmaOutcome::Error(msg)
            }
        }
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
        Err(EngineError::Fail(msg)) => NormEval::Done(if is_internal_runner_fail(&msg) {
            SqlemmaOutcome::InternalFail(msg)
        } else {
            SqlemmaOutcome::Error(msg)
        }),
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
fn values_match(val: &Value, ty: TypeName, pg: Option<&str>) -> bool {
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
            let tol = rel_tol * val.abs().max(p.abs());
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
    let (ts, tz) = if let Some(b) = body
        .strip_suffix("+00:00")
        .or_else(|| body.strip_suffix("+00"))
        .or_else(|| body.strip_suffix("-00:00"))
        .or_else(|| body.strip_suffix("-00"))
        .or_else(|| body.strip_suffix('Z'))
        .or_else(|| body.strip_suffix('z'))
    {
        (b, "+00")
    } else {
        (body, "")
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

/// Canonical key for exact (non-floating-point) columns so unordered bag comparison runs in
/// `O(N log N)` instead of `O(N^2)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ExactKey {
    Null,
    Bool(bool),
    Int(i64),
    Numeric(String),
    Text(String),
    Date(String),
    Time(String),
    Timestamp(String),
    Timestamptz(String),
    Interval(i64, i64, i64),
}

fn is_exact_type(ty: TypeName) -> bool {
    !matches!(ty, TypeName::Float4 | TypeName::Real)
}

fn canonical_numeric(s: &str) -> String {
    let trimmed = s.trim();
    if trimmed.eq_ignore_ascii_case("nan") {
        "NaN".to_owned()
    } else if trimmed.eq_ignore_ascii_case("infinity") || trimmed == "inf" {
        "Infinity".to_owned()
    } else if trimmed.eq_ignore_ascii_case("-infinity") || trimmed == "-inf" {
        "-Infinity".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn exact_key_sq(val: &Value, ty: TypeName) -> Option<ExactKey> {
    match (val, ty) {
        (Value::Null, _) => Some(ExactKey::Null),
        (Value::Bool(b), TypeName::Bool) => Some(ExactKey::Bool(*b)),
        (Value::Int(n), TypeName::Int | TypeName::Int2 | TypeName::Int4) => Some(ExactKey::Int(*n)),
        (Value::Numeric(n), TypeName::Numeric) => {
            Some(ExactKey::Numeric(canonical_numeric(&n.numeric)))
        }
        (Value::Text(t), TypeName::Text | TypeName::Bpchar) => Some(ExactKey::Text(t.clone())),
        (Value::Date(d), TypeName::Date) => Some(ExactKey::Date(d.date.clone())),
        (Value::Time(t), TypeName::Time) => Some(ExactKey::Time(normalize_timestamp(&t.time))),
        (Value::Timestamp(ts), TypeName::Timestamp) => {
            Some(ExactKey::Timestamp(normalize_timestamp(&ts.timestamp)))
        }
        (Value::Timestamptz(tz), TypeName::Timestamptz) => Some(ExactKey::Timestamptz(
            normalize_timestamptz(&tz.timestamptz),
        )),
        (Value::Interval(iv), TypeName::Interval) => Some(ExactKey::Interval(
            iv.interval.months,
            iv.interval.days,
            iv.interval.usec,
        )),
        _ => None,
    }
}

fn exact_key_pg(pg: Option<&str>, ty: TypeName) -> Option<ExactKey> {
    let Some(s) = pg else {
        return Some(ExactKey::Null);
    };
    match ty {
        TypeName::Bool => match s {
            "t" | "true" => Some(ExactKey::Bool(true)),
            "f" | "false" => Some(ExactKey::Bool(false)),
            _ => None,
        },
        TypeName::Int | TypeName::Int2 | TypeName::Int4 => {
            s.trim().parse::<i64>().ok().map(ExactKey::Int)
        }
        TypeName::Numeric => Some(ExactKey::Numeric(canonical_numeric(s))),
        TypeName::Text | TypeName::Bpchar => Some(ExactKey::Text(s.to_owned())),
        TypeName::Date => Some(ExactKey::Date(s.trim().to_owned())),
        TypeName::Time => Some(ExactKey::Time(normalize_timestamp(s.trim()))),
        TypeName::Timestamp => Some(ExactKey::Timestamp(normalize_timestamp(s.trim()))),
        TypeName::Timestamptz => Some(ExactKey::Timestamptz(normalize_timestamptz(s.trim()))),
        TypeName::Interval => {
            parse_iso8601_interval(s.trim()).map(|(m, d, u)| ExactKey::Interval(m, d, u))
        }
        TypeName::Float4 | TypeName::Real => None,
    }
}

/// Bag equality between two `sqlemma` row multisets (exact `Value` equality, `O(N log N)`).
#[must_use]
pub(super) fn rows_bag_equal(a: &[Vec<Value>], b: &[Vec<Value>]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut sa: Vec<&[Value]> = a.iter().map(Vec::as_slice).collect();
    let mut sb: Vec<&[Value]> = b.iter().map(Vec::as_slice).collect();
    sa.sort_unstable();
    sb.sort_unstable();
    sa == sb
}

/// Whether two `sqlemma` outcomes agree under bag semantics (both `Rows` with identical types and
/// bag-equal rows, or both `Error`).
#[must_use]
fn sqlemma_outcomes_bag_equal(a: &SqlemmaOutcome, b: &SqlemmaOutcome) -> bool {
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

/// Pairwise matching of rows inside a single exact-key bucket (used when float columns require
/// tolerance comparison).
fn match_bucket(
    sq_rows: &[Vec<Value>],
    sq_indices: &[usize],
    types: &[TypeName],
    pg_rows: &[Vec<Option<String>>],
    pg_indices: &[usize],
) -> bool {
    if sq_indices.len() != pg_indices.len() {
        return false;
    }
    let mut used = vec![false; pg_indices.len()];
    for &si in sq_indices {
        let Some(s) = sq_rows.get(si) else {
            return false;
        };
        let mut matched = false;
        for (&pi, slot) in pg_indices.iter().zip(used.iter_mut()) {
            if !*slot && pg_rows.get(pi).is_some_and(|p| rows_match_row(s, types, p)) {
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

/// Compare two result sets (ordered if `ordered`, bag equality otherwise).
#[must_use]
pub(super) fn result_sets_match(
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
    if !sq_rows.iter().all(|r| r.len() == types.len())
        || !pg_rows.iter().all(|r| r.len() == types.len())
    {
        return false;
    }

    let exact_cols: Vec<(usize, TypeName)> = types
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, ty)| is_exact_type(*ty))
        .collect();
    let has_float = exact_cols.len() < types.len();

    let mut sq_buckets: BTreeMap<Vec<ExactKey>, Vec<usize>> = BTreeMap::new();
    for (idx, row) in sq_rows.iter().enumerate() {
        let mut key = Vec::with_capacity(exact_cols.len());
        for &(col, ty) in &exact_cols {
            let Some(val) = row.get(col) else {
                return false;
            };
            let Some(k) = exact_key_sq(val, ty) else {
                // Unexpected value/type mismatch in a synthetic test: fall back to direct scan.
                let all_sq: Vec<usize> = (0..sq_rows.len()).collect();
                let all_pg: Vec<usize> = (0..pg_rows.len()).collect();
                return match_bucket(sq_rows, &all_sq, types, pg_rows, &all_pg);
            };
            key.push(k);
        }
        sq_buckets.entry(key).or_default().push(idx);
    }

    let mut pg_buckets: BTreeMap<Vec<ExactKey>, Vec<usize>> = BTreeMap::new();
    for (idx, row) in pg_rows.iter().enumerate() {
        let mut key = Vec::with_capacity(exact_cols.len());
        for &(col, ty) in &exact_cols {
            let Some(cell) = row.get(col) else {
                return false;
            };
            let Some(k) = exact_key_pg(cell.as_deref(), ty) else {
                return false;
            };
            key.push(k);
        }
        pg_buckets.entry(key).or_default().push(idx);
    }

    if sq_buckets.len() != pg_buckets.len() {
        return false;
    }
    for ((sq_key, sq_idxs), (pg_key, pg_idxs)) in sq_buckets.iter().zip(pg_buckets.iter()) {
        if sq_key != pg_key || sq_idxs.len() != pg_idxs.len() {
            return false;
        }
        if has_float && !match_bucket(sq_rows, sq_idxs, types, pg_rows, pg_idxs) {
            return false;
        }
    }
    true
}

/// Compare `sqlemma` and PostgreSQL outcomes for a single [`DiffCase`].
#[must_use]
fn compare_outcomes(case: &DiffCase, sq: &SqlemmaOutcome, pg: &PgOutcome) -> Option<DiffMismatch> {
    match (sq, pg) {
        (SqlemmaOutcome::Unsupported(_), _) => None,
        (SqlemmaOutcome::InternalFail(err), _) => Some(DiffMismatch {
            case: case.clone(),
            kind: MismatchKind::SqlemmaInternalFail,
            sqlemma: err.clone(),
            postgres: format!("{pg:?}"),
        }),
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
            SqlemmaOutcome::Error(_)
            | SqlemmaOutcome::InternalFail(_)
            | SqlemmaOutcome::Unsupported(_) => {}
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

/// **Layer 3:** Deterministic seeded recursive SQL expression and multi-stage plan generator over
/// small 13-type tables (`SMALLINT`, `INT`, `BIGINT`, `NUMERIC`, `FLOAT4`, `DOUBLE PRECISION`,
/// `TEXT`, `CHAR(4)`, `BOOLEAN`, `DATE`, `TIME`, `TIMESTAMP`, `INTERVAL`) with `NULL`s, duplicates,
/// `LATERAL` joins, and extreme boundary values (`NaN`, `±Infinity`, `5e-324`, `3.4028235e38`,
/// `1.1754944e-38`, `24:00:00`, half-integers, pre-1900 dates, non-ASCII UTF-8).
#[must_use]
fn fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    super::pg_gen::generate_fuzz_cases(seed, count)
}

/// **Layer 4:** Adversarial seeded recursive SQL generator restricted exclusively to constructs
/// where Lean's `Plan.errorFree` / `Expr.errorFree` / `opErrorFree` / `aggErrorFree` return `true`,
/// populated with extreme PostgreSQL boundary values to hunt for `ErrorFreeSoundnessViolation`s.
#[must_use]
fn error_free_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    super::pg_gen::generate_error_free_fuzz_cases(seed, count)
}

/// Chaos falsification generator: mixes ~50% standard recursive `GenMode::All` queries with ~50%
/// targeted low/zero-coverage LHS shapes (self-set-ops, right-nested inner joins, stacked filters,
/// and idempotent/tautological/erroring expressions) for `conformance falsify --fuzz`.
#[must_use]
pub(crate) fn falsify_chaos_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    super::pg_gen::generate_falsify_chaos_cases(seed, count)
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

/// Format a human-readable summary and mismatch listing for a live PostgreSQL differential run.
#[must_use]
pub fn format_report(
    suite: DiffSuite,
    total_cases: usize,
    report: &DiffReport,
    rewrite: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "suite                {suite:?}");
    let _ = writeln!(out, "cases                {total_cases}");
    let _ = writeln!(out, "passed               {}", report.passed);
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
            report.count_kind(MismatchKind::RewriteDivergence)
        );
    }
    if !report.unexpected_not_error_free.is_empty() {
        let _ = writeln!(
            out,
            "unexpected !errorFree {} ({})",
            report.unexpected_not_error_free.len(),
            report.unexpected_not_error_free.join(", ")
        );
    }
    let _ = writeln!(out, "skipped unsupported  {}", report.skipped_unsupported);
    if !report.skipped_by_reason.is_empty() {
        let _ = writeln!(out, "skipped by reason:");
        for (reason, count) in &report.skipped_by_reason {
            let _ = writeln!(out, "  {count:>6}  {reason}");
        }
    }
    let _ = writeln!(out, "mismatches           {}", report.mismatches.len());
    for m in &report.mismatches {
        let _ = writeln!(out, "\n[{}] {}", m.kind, m.case.name);
        for s in &m.case.setup {
            let _ = writeln!(out, "  setup:    {s}");
        }
        let _ = writeln!(out, "  query:    {}", m.case.query);
        let _ = writeln!(out, "  sqlemma:  {}", m.sqlemma);
        let _ = writeln!(out, "  postgres: {}", m.postgres);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::super::pg_gen::{case, ef_case};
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

    #[test]
    fn floats_match_rejects_subnormal_flush_to_zero_and_opposite_signs() {
        assert!(!floats_match(0.0, 1e-6, "1.1754944e-38"));
        assert!(!floats_match(1.175_494_4e-38, 1e-6, "0.0"));
        assert!(!floats_match(-5e-7, 1e-6, "5e-7"));
        assert!(!floats_match(5e-7, 1e-6, "-5e-7"));
        assert!(floats_match(0.0, 1e-6, "0.0"));
        assert!(floats_match(-0.0, 1e-6, "0.0"));
        assert!(floats_match(1.0e-20, 1e-6, "1.0000001e-20"));
        assert!(floats_match(100.0, 1e-6, "100.00001"));
    }

    #[test]
    fn internal_fail_is_never_counted_as_pass_against_pg_error() {
        let c = case("internal_fail", &[], "SELECT 1 / 0", false);
        let sq = SqlemmaOutcome::InternalFail("column 0.9 is out of range".into());
        let pg = PgOutcome::Error("ERROR: division by zero".into());
        let m = compare_outcomes(&c, &sq, &pg).expect("internal fail must not match PG error");
        assert_eq!(m.kind, MismatchKind::SqlemmaInternalFail);

        assert!(is_internal_runner_fail("malformed request: unexpected key"));
        assert!(is_internal_runner_fail("column 0.3 is out of range"));
        assert!(is_internal_runner_fail("unknown operator foo/2"));
        assert!(!is_internal_runner_fail(
            "invalid date literal '2020-02-30'"
        ));
        assert!(!is_internal_runner_fail(
            "a scalar subquery returns 2 columns"
        ));
    }

    #[test]
    fn normalize_timestamptz_handles_utc_offset_variants() {
        assert_eq!(
            normalize_timestamptz("2024-01-01 00:00:00.500000+00:00"),
            "2024-01-01 00:00:00.5+00"
        );
        assert_eq!(
            normalize_timestamptz("2024-01-01 00:00:00.000Z"),
            "2024-01-01 00:00:00+00"
        );
        assert_eq!(
            normalize_timestamptz("2024-01-01 00:00:00-00:00"),
            "2024-01-01 00:00:00+00"
        );
        assert_eq!(
            normalize_timestamptz("0001-12-22 12:30:00.500+00:00 BC"),
            "0001-12-22 12:30:00.5+00 BC"
        );
        // Non-UTC offsets stay distinct so timezone discrepancies are caught.
        assert_ne!(
            normalize_timestamptz("2024-01-01 00:00:00+02"),
            normalize_timestamptz("2024-01-01 00:00:00+00")
        );
    }

    #[test]
    fn rows_bag_equal_handles_duplicates_permutations_and_mismatches() {
        let a = vec![
            vec![Value::Int(1), Value::Null],
            vec![Value::Int(2), Value::Text("x".into())],
            vec![Value::Int(1), Value::Null],
        ];
        let b = vec![
            vec![Value::Int(1), Value::Null],
            vec![Value::Int(1), Value::Null],
            vec![Value::Int(2), Value::Text("x".into())],
        ];
        let c = vec![
            vec![Value::Int(1), Value::Null],
            vec![Value::Int(2), Value::Text("x".into())],
            vec![Value::Int(2), Value::Text("x".into())],
        ];
        assert!(rows_bag_equal(&a, &b));
        assert!(!rows_bag_equal(&a, &c));
        assert!(!rows_bag_equal(&a, &b[..2]));
    }

    #[test]
    fn result_sets_match_unordered_exact_and_float_bucketing() {
        let types = vec![TypeName::Int4, TypeName::Real, TypeName::Timestamptz];
        let sq = vec![
            vec![
                Value::Int(1),
                Value::real(1.0),
                Value::timestamptz("2024-01-01 00:00:00+00"),
            ],
            vec![
                Value::Int(1),
                Value::real(2.0),
                Value::timestamptz("2024-01-01 00:00:00+00"),
            ],
            vec![Value::Int(2), Value::Null, Value::Null],
        ];
        let pg = vec![
            vec![Some("2".into()), None, None],
            vec![
                Some("1".into()),
                Some("2.0000000000001".into()),
                Some("2024-01-01 00:00:00.000+00:00".into()),
            ],
            vec![
                Some("1".into()),
                Some("1.0".into()),
                Some("2024-01-01 00:00:00Z".into()),
            ],
        ];
        assert!(result_sets_match(&sq, &types, &pg, false));
        assert!(!result_sets_match(&sq, &types, &pg, true));

        // Perturb float outside tolerance inside the same exact-key bucket.
        let mut pg_bad = pg.clone();
        pg_bad[1][1] = Some("2.5".into());
        assert!(!result_sets_match(&sq, &types, &pg_bad, false));
    }
}
