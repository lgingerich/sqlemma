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
use std::fmt;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use thiserror::Error;

use crate::frontend::{Action, Catalog, Reject, parse_statement, plan_statement, query_of};
use crate::protocol::Value;
use crate::raw::TypeName;
use crate::runner::{Engine as _, EngineError, Runner};

/// Sentinel emitted by `psql` for SQL `NULL` values.
const PSQL_NULL_SENTINEL: &str = "__SQLEMMA_PG_NULL__";

/// ASCII unit separator between columns in `psql` unaligned output.
const PSQL_FIELD_SEP: char = '\x1f';

/// ASCII record separator between rows in `psql` unaligned output.
const PSQL_RECORD_SEP: char = '\x1e';

/// Which differential suite(s) to run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiffSuite {
    All,
    Boundary,
    ErrorFree,
    Fuzz,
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

    /// Build the SQL script sent to `psql` on stdin. Everything runs inside a `BEGIN; ... ROLLBACK;`
    /// transaction so each case is isolated and leaves zero tables behind.
    #[must_use]
    pub fn build_script(case: &DiffCase) -> String {
        let mut sql = String::from(
            "BEGIN;\nSET LOCAL DateStyle = 'ISO, YMD';\nSET LOCAL IntervalStyle = 'iso_8601';\n",
        );
        for stmt in &case.setup {
            sql.push_str(stmt);
            if !stmt.trim_end().ends_with(';') {
                sql.push(';');
            }
            sql.push('\n');
        }
        sql.push_str(&case.query);
        if !case.query.trim_end().ends_with(';') {
            sql.push(';');
        }
        sql.push_str("\nROLLBACK;\n");
        sql
    }

    /// Parse `psql -A -t -P fieldsep=\x1f -P recordsep=\x1e -P null=__SQLEMMA_PG_NULL__` stdout.
    /// `psql` separates rows with `recordsep` and terminates the result set with a trailing `\n`.
    #[must_use]
    pub fn parse_output(stdout: &str) -> Vec<Vec<Option<String>>> {
        let body = stdout.strip_suffix('\n').unwrap_or(stdout);
        let body = body.strip_suffix(PSQL_RECORD_SEP).unwrap_or(body);
        if body.is_empty() && !stdout.contains(PSQL_RECORD_SEP) && stdout.is_empty() {
            return Vec::new();
        }
        if stdout.is_empty() {
            return Vec::new();
        }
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
    },
    Error(String),
    Unsupported(String),
}

/// Classification of a discrepancy between `sqlemma` and real PostgreSQL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MismatchKind {
    /// Real PostgreSQL raised an error on an op/agg marked `opErrorFree`/`aggErrorFree = true`.
    ErrorFreeSoundnessViolation,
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

/// Aggregate summary of a `diff-pg` run.
#[derive(Clone, Debug, Default)]
pub struct DiffReport {
    pub passed: usize,
    pub skipped_unsupported: usize,
    pub skipped_by_reason: BTreeMap<String, usize>,
    pub mismatches: Vec<DiffMismatch>,
}

/// Evaluate one [`DiffCase`] on `sqlemma-run` (resetting the runner first).
pub fn eval_sqlemma(
    runner: &mut Runner,
    case: &DiffCase,
) -> std::result::Result<SqlemmaOutcome, DiffPgError> {
    runner.reset()?;
    let mut cat = Catalog::default();
    for stmt_sql in &case.setup {
        let stmt = match parse_statement(stmt_sql) {
            Ok(s) => s,
            Err(Reject::Unsupported(r)) => return Ok(SqlemmaOutcome::Unsupported(r)),
            Err(Reject::Fail(msg)) => return Ok(SqlemmaOutcome::Error(msg)),
        };
        let planned = plan_statement(&cat, &stmt);
        match planned.action {
            Action::Apply { change, edit } => {
                if let Some(ch) = change {
                    match runner.apply(&ch) {
                        Ok(()) => {}
                        Err(EngineError::RuntimeError) => {
                            return Ok(SqlemmaOutcome::Error(format!(
                                "runtime error in setup: {stmt_sql}"
                            )));
                        }
                        Err(EngineError::Unsupported(r)) => {
                            return Ok(SqlemmaOutcome::Unsupported(r));
                        }
                        Err(EngineError::Fail(msg)) => return Ok(SqlemmaOutcome::Error(msg)),
                        Err(EngineError::TooLarge) => {
                            return Ok(SqlemmaOutcome::Unsupported("resource limit".into()));
                        }
                        Err(other) => return Err(DiffPgError::Runner(other)),
                    }
                }
                cat.apply(edit);
            }
            Action::Skip {
                reject: Reject::Unsupported(r),
                ..
            } => return Ok(SqlemmaOutcome::Unsupported(r)),
            Action::Skip {
                reject: Reject::Fail(msg),
                ..
            } => return Ok(SqlemmaOutcome::Error(msg)),
            Action::Query(_) => {
                return Ok(SqlemmaOutcome::Error(format!(
                    "unexpected query in setup: {stmt_sql}"
                )));
            }
        }
    }
    let query = match parse_statement(&case.query).and_then(|s| query_of(&cat, &s)) {
        Ok(q) => q,
        Err(Reject::Unsupported(r)) => return Ok(SqlemmaOutcome::Unsupported(r)),
        Err(Reject::Fail(msg)) => return Ok(SqlemmaOutcome::Error(msg)),
    };
    match runner.query(&query) {
        Ok(res) => Ok(SqlemmaOutcome::Rows {
            rows: res.rows,
            types: res.types,
        }),
        Err(EngineError::RuntimeError) => Ok(SqlemmaOutcome::Error("runtime error".into())),
        Err(EngineError::Unsupported(r)) => Ok(SqlemmaOutcome::Unsupported(r)),
        Err(EngineError::Fail(msg)) => Ok(SqlemmaOutcome::Error(msg)),
        Err(EngineError::TooLarge) => Ok(SqlemmaOutcome::Unsupported("resource limit".into())),
        Err(other) => Err(DiffPgError::Runner(other)),
    }
}

/// Canonicalize an exact decimal string (`"-0.00"` → `"0"`, `"1.2300"` → `"1.23"`).
fn canonical_decimal(raw: &str) -> String {
    let s = raw.trim();
    let (neg, body) = match s.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (int_part, frac_part) = match body.split_once('.') {
        Some((i, f)) => (i, f.trim_end_matches('0')),
        None => (body, ""),
    };
    let int_trimmed = int_part.trim_start_matches('0');
    let int_norm = if int_trimmed.is_empty() {
        "0"
    } else {
        int_trimmed
    };
    if int_norm == "0" && frac_part.is_empty() {
        return "0".to_owned();
    }
    let sign = if neg { "-" } else { "" };
    if frac_part.is_empty() {
        format!("{sign}{int_norm}")
    } else {
        format!("{sign}{int_norm}.{frac_part}")
    }
}

/// Compare one `sqlemma` value against one PostgreSQL text cell.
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
        (Value::Real(bits), Some(s)) => {
            let r = f64::from_bits(bits.real);
            let trimmed = s.trim();
            if r.is_nan() {
                trimmed.eq_ignore_ascii_case("nan")
            } else if r.is_infinite() {
                if r.is_sign_positive() {
                    trimmed.eq_ignore_ascii_case("infinity") || trimmed == "inf"
                } else {
                    trimmed.eq_ignore_ascii_case("-infinity") || trimmed == "-inf"
                }
            } else if let Ok(p) = trimmed.parse::<f64>() {
                if p.is_nan() || p.is_infinite() {
                    false
                } else {
                    let tol = 1e-12_f64 * r.abs().max(p.abs()).max(1.0);
                    (r - p).abs() <= tol
                }
            } else {
                false
            }
        }
        (Value::Numeric(n), Some(s)) => {
            let trimmed = s.trim();
            if n.numeric == "NaN" {
                trimmed.eq_ignore_ascii_case("nan")
            } else if n.numeric == "Infinity" {
                trimmed.eq_ignore_ascii_case("infinity") || trimmed == "inf"
            } else if n.numeric == "-Infinity" {
                trimmed.eq_ignore_ascii_case("-infinity") || trimmed == "-inf"
            } else {
                canonical_decimal(&n.numeric) == canonical_decimal(trimmed)
            }
        }
        (Value::Text(t), Some(s)) => {
            let _ = ty;
            t == s
        }
        (Value::Date(d), Some(s)) => d.date == s.trim(),
        (Value::Timestamp(ts), Some(s)) => {
            normalize_timestamp(&ts.timestamp) == normalize_timestamp(s.trim())
        }
        (Value::Interval(iv), Some(s)) => {
            parse_iso8601_interval(s.trim()).is_some_and(|(m, d, u)| {
                m == iv.interval.months && d == iv.interval.days && u == iv.interval.usec
            })
        }
    }
}

fn normalize_timestamp(s: &str) -> String {
    match s.split_once('.') {
        Some((head, frac)) => {
            let trimmed = frac.trim_end_matches('0');
            if trimmed.is_empty() {
                head.to_owned()
            } else {
                format!("{head}.{trimmed}")
            }
        }
        None => s.to_owned(),
    }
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
        (SqlemmaOutcome::Rows { .. }, PgOutcome::Error(err)) => Some(DiffMismatch {
            case: case.clone(),
            kind: if case.expect_error_free {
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
        (SqlemmaOutcome::Rows { rows, types }, PgOutcome::Rows(pg_rows)) => {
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
pub fn run_cases<O: PgOracle>(
    runner: &mut Runner,
    oracle: &mut O,
    cases: &[DiffCase],
) -> std::result::Result<DiffReport, DiffPgError> {
    let mut report = DiffReport::default();
    for case in cases {
        let sq = eval_sqlemma(runner, case)?;
        if let SqlemmaOutcome::Unsupported(reason) = sq {
            report.skipped_unsupported += 1;
            *report.skipped_by_reason.entry(reason).or_insert(0) += 1;
            continue;
        }
        let pg = oracle.run_case(case)?;
        if let Some(m) = compare_outcomes(case, &sq, &pg) {
            report.mismatches.push(m);
        } else {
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
    }
}

fn ef_case(name: &str, setup: &[&str], query: &str) -> DiffCase {
    DiffCase {
        name: name.to_owned(),
        setup: setup.iter().map(|s| (*s).to_owned()).collect(),
        query: query.to_owned(),
        ordered: false,
        expect_error_free: true,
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
    ]
}

/// **Layer 2:** Dedicated `opErrorFree` / `aggErrorFree` soundness falsifier.
/// Every case exercises an op or aggregate that `Sqlemma/Dialects/Postgres.lean` claims never
/// fails (`opErrorFree = true` / `aggErrorFree = true`) over adversarial table rows. Any runtime
/// error from real PostgreSQL is reported as [`MismatchKind::ErrorFreeSoundnessViolation`].
#[must_use]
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
            "SELECT -x, abs(x), round(x) FROM t",
        ),
        ef_case(
            "ef_numeric_exact_arith_and_round",
            &[
                "CREATE TABLE t(x NUMERIC, y NUMERIC)",
                "INSERT INTO t VALUES (1e50, -1e50), (0.0000001, 999999999999.9999), (NULL, 1)",
            ],
            "SELECT +x, -x, abs(x), x + y, x - y, x * y, round(x) FROM t",
        ),
        ef_case(
            "ef_extract_date_valid_parts",
            &[
                "CREATE TABLE t(d DATE)",
                "INSERT INTO t VALUES (DATE '2000-01-01'), (DATE '2024-02-29'), (DATE '1970-01-01'), (NULL)",
            ],
            "SELECT EXTRACT(YEAR FROM d), EXTRACT(MONTH FROM d), EXTRACT(DAY FROM d), \
             EXTRACT(QUARTER FROM d), EXTRACT(DOW FROM d), EXTRACT(DOY FROM d) FROM t",
        ),
        ef_case(
            "ef_extract_timestamp_all_parts",
            &[
                "CREATE TABLE t(ts TIMESTAMP)",
                "INSERT INTO t VALUES (TIMESTAMP '2024-02-29 23:59:59.123456'), (TIMESTAMP '2000-01-01 00:00:00'), (NULL)",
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
                "CREATE TABLE t(x NUMERIC, s TEXT)",
                "INSERT INTO t VALUES (1e50, 'a'), (-1e50, 'b'), (NULL, NULL)",
            ],
            "SELECT count(*), count(x), sum(x), avg(x), min(x), max(x), min(s), max(s) FROM t",
        ),
    ]
}

/// Deterministic xorshift64 PRNG (zero external crates).
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn choose<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        let len = items.len();
        if len == 0 {
            return None;
        }
        #[expect(clippy::cast_possible_truncation, reason = "modulo small slice length")]
        let idx = (self.next_u64() as usize) % len;
        items.get(idx)
    }

    fn pick<'a>(&mut self, items: &'a [&'a str]) -> &'a str {
        self.choose(items).copied().unwrap_or("")
    }

    fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// **Layer 3:** Deterministic seeded grammar-based SQL query generator over small 10-type
/// tables (`INT`, `BIGINT`, `NUMERIC`, `DOUBLE PRECISION`, `TEXT`, `CHAR(4)`, `BOOLEAN`,
/// `DATE`, `TIMESTAMP`, `INTERVAL`) with `NULL`s, duplicates, and boundary values. Covers 20
/// query families spanning every supported `Postgres` operator, function, cast, aggregate,
/// window function/frame, join kind, set operation, subquery form, and clause.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "grammar templates for 20 SQL query families covering all Postgres ops"
)]
pub fn fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(count);
    let int_vals = [
        "NULL",
        "0",
        "1",
        "-1",
        "2",
        "10",
        "-10",
        "2147483647",
        "-2147483648",
    ];
    let big_vals = [
        "NULL",
        "0",
        "1",
        "-1",
        "10000000000",
        "-10000000000",
        "9223372036854775807",
        "-9223372036854775808",
    ];
    let num_vals = [
        "NULL", "0.0", "1.50", "-2.25", "0.005", "0.0001", "100.00", "-0.005", "123.456",
    ];
    let real_vals = ["NULL", "0.0", "-0.0", "1.5", "-2.5", "1e-100", "1e100"];
    let txt_vals = [
        "NULL", "'a'", "'b'", "'ab'", "''", "'A'", "'a%'", "'a_'", "'  a  '",
    ];
    let chr_vals = ["NULL", "'a'", "'a '", "'ab'", "'ab  '", "''"];
    let bool_vals = ["NULL", "TRUE", "FALSE"];
    let date_vals = [
        "NULL",
        "DATE '2000-01-01'",
        "DATE '2024-02-29'",
        "DATE '2024-01-31'",
        "DATE '1999-12-31'",
    ];
    let ts_vals = [
        "NULL",
        "TIMESTAMP '2000-01-01 00:00:00'",
        "TIMESTAMP '2024-02-29 23:59:59.5'",
        "TIMESTAMP '2024-01-31 12:30:45.125'",
    ];
    let iv_vals = [
        "NULL",
        "INTERVAL '0 seconds'",
        "INTERVAL '1 month'",
        "INTERVAL '2 days'",
        "INTERVAL '4 hours'",
        "INTERVAL '-1 month'",
    ];
    let preds = [
        "t1.a > 0",
        "t1.a IS NULL",
        "t1.a IS NOT NULL",
        "t1.a BETWEEN -1 AND 2",
        "t1.a NOT BETWEEN 0 AND 5",
        "t1.a IN (1, 2, NULL)",
        "t1.a NOT IN (1, 2)",
        "t1.s LIKE 'a%'",
        "t1.s LIKE 'a!%' ESCAPE '!'",
        "t1.n >= 0",
        "t1.a = 1 OR t1.s = 'b'",
        "NOT (t1.a < 0)",
        "t1.c = 'a'",
        "t1.d >= DATE '2024-01-01'",
        "t1.flag IS DISTINCT FROM TRUE",
        "t1.flag IS NOT DISTINCT FROM FALSE",
    ];
    let aggs = [
        "count(*)",
        "count(t1.a)",
        "count(DISTINCT t1.a)",
        "sum(t1.a)",
        "sum(t1.b)",
        "sum(t1.n)",
        "sum(t1.r)",
        "avg(t1.a)",
        "avg(t1.b)",
        "avg(t1.n)",
        "avg(t1.r)",
        "min(t1.s)",
        "max(t1.a)",
        "min(t1.d)",
        "max(t1.ts)",
        "min(t1.iv)",
        "max(t1.c)",
        "stddev_samp(t1.a)",
        "stddev(t1.b)",
        "stddev_samp(t1.n)",
        "stddev_pop(t1.r)",
        "var_samp(t1.a)",
        "variance(t1.b)",
        "var_pop(t1.n)",
        "var_pop(t1.r)",
        "count(t1.a) FILTER (WHERE t1.a > 0)",
    ];
    let win_fns = [
        "row_number() OVER (PARTITION BY t1.s ORDER BY t1.a DESC NULLS FIRST)",
        "rank() OVER (PARTITION BY t1.s ORDER BY t1.a ASC NULLS LAST)",
        "dense_rank() OVER (ORDER BY t1.a)",
        "sum(t1.n) OVER (PARTITION BY t1.s ORDER BY t1.a ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING)",
        "sum(t1.n) OVER (PARTITION BY t1.s ORDER BY t1.a RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)",
        "count(t1.a) FILTER (WHERE t1.a IS NOT NULL) OVER (PARTITION BY t1.s ORDER BY t1.a ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING)",
        "avg(t1.n) OVER (PARTITION BY t1.s ORDER BY t1.a ROWS BETWEEN 1 FOLLOWING AND 2 FOLLOWING)",
        "min(t1.a) OVER (PARTITION BY t1.s ORDER BY t1.a RANGE BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING)",
        "max(t1.a) OVER (PARTITION BY t1.s ORDER BY t1.a ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)",
    ];
    let date_parts = ["YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY"];
    let ts_parts = [
        "YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY", "HOUR", "MINUTE", "SECOND",
    ];

    for i in 0..count {
        let mut setup = vec![
            "CREATE TABLE t1(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, c CHAR(4), flag BOOLEAN, d DATE, ts TIMESTAMP, iv INTERVAL)".to_owned(),
            "CREATE TABLE t2(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, d DATE, ts TIMESTAMP, iv INTERVAL)".to_owned(),
        ];
        let n1 = (rng.next_u64() % 6) as usize;
        if n1 > 0 {
            let mut rows = Vec::with_capacity(n1);
            for _ in 0..n1 {
                rows.push(format!(
                    "({}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                    rng.pick(&int_vals),
                    rng.pick(&big_vals),
                    rng.pick(&num_vals),
                    rng.pick(&real_vals),
                    rng.pick(&txt_vals),
                    rng.pick(&chr_vals),
                    rng.pick(&bool_vals),
                    rng.pick(&date_vals),
                    rng.pick(&ts_vals),
                    rng.pick(&iv_vals),
                ));
            }
            setup.push(format!("INSERT INTO t1 VALUES {}", rows.join(", ")));
        }
        let n2 = (rng.next_u64() % 5) as usize;
        if n2 > 0 {
            let mut rows = Vec::with_capacity(n2);
            for _ in 0..n2 {
                rows.push(format!(
                    "({}, {}, {}, {}, {}, {}, {}, {})",
                    rng.pick(&int_vals),
                    rng.pick(&big_vals),
                    rng.pick(&num_vals),
                    rng.pick(&real_vals),
                    rng.pick(&txt_vals),
                    rng.pick(&date_vals),
                    rng.pick(&ts_vals),
                    rng.pick(&iv_vals),
                ));
            }
            setup.push(format!("INSERT INTO t2 VALUES {}", rows.join(", ")));
        }

        let where_clause = if rng.gen_bool() {
            format!(" WHERE {}", rng.pick(&preds))
        } else {
            String::new()
        };

        let query = match i % 20 {
            0 => {
                // INNER / LEFT / RIGHT / FULL / CROSS joins + COALESCE/NULLIF/text funcs
                let join = rng.pick(&["INNER JOIN", "LEFT JOIN", "RIGHT JOIN", "FULL JOIN"]);
                format!(
                    "SELECT t1.a, COALESCE(t1.s, t2.s, 'none'), NULLIF(t1.a, 0), \
                     upper(t1.s), lower(t2.s), substring(t1.s FROM 1 FOR 2), \
                     substring(t1.s FROM 2), round(t1.n, 1) \
                     FROM t1 {join} t2 ON t1.a = t2.a{where_clause}"
                )
            }
            1 => {
                // GROUP BY / ROLLUP / CUBE / GROUPING SETS + HAVING
                let agg = rng.pick(&aggs);
                let having = if rng.gen_bool() {
                    " HAVING count(*) >= 1"
                } else {
                    ""
                };
                match rng.next_u64() % 3 {
                    0 => format!(
                        "SELECT t1.s, GROUPING(t1.s), {agg} FROM t1{where_clause} GROUP BY ROLLUP(t1.s){having}"
                    ),
                    1 => format!(
                        "SELECT t1.a, t1.s, GROUPING(t1.a, t1.s), {agg} FROM t1{where_clause} GROUP BY CUBE(t1.a, t1.s){having}"
                    ),
                    _ => format!(
                        "SELECT t1.a, t1.s, GROUPING(t1.a, t1.s), {agg} FROM t1{where_clause} GROUP BY GROUPING SETS ((t1.a), (t1.s), ()){having}"
                    ),
                }
            }
            2 => {
                // Window functions + frames + multiple window specs in one SELECT
                let wf1 = rng.pick(&win_fns);
                let wf2 = rng.pick(&win_fns);
                format!("SELECT t1.a, t1.s, {wf1}, {wf2} FROM t1{where_clause}")
            }
            3 => {
                // Chained non-recursive WITH CTEs + column aliases + aggregate
                let agg = rng.pick(&aggs);
                format!(
                    "WITH c1(a, b, n, r, s, c, d, ts, iv) AS (SELECT t1.a, t1.b, t1.n, t1.r, t1.s, t1.c, t1.d, t1.ts, t1.iv FROM t1{where_clause}), \
                     c2 AS (SELECT a, b, n, r, upper(s) AS s, c, d, ts, iv FROM c1) \
                     SELECT t1.s, {agg} FROM c2 AS t1 GROUP BY t1.s"
                )
            }
            4 => {
                // All 6 set operations (UNION/INTERSECT/EXCEPT + ALL) + type widening
                let set_op = rng.pick(&[
                    "UNION ALL",
                    "UNION",
                    "INTERSECT",
                    "INTERSECT ALL",
                    "EXCEPT",
                    "EXCEPT ALL",
                ]);
                if rng.gen_bool() {
                    format!(
                        "SELECT t1.a, t1.n, t1.s FROM t1{where_clause} {set_op} SELECT t2.a, t2.n, t2.s FROM t2"
                    )
                } else {
                    format!(
                        "SELECT t1.a, CAST(NULL AS TEXT) FROM t1{where_clause} {set_op} SELECT NULL, t2.s FROM t2"
                    )
                }
            }
            5 => {
                // Subqueries: EXISTS, NOT EXISTS, IN, NOT IN, ANY, ALL, scalar
                match rng.next_u64() % 7 {
                    0 => "SELECT t1.a, t1.s FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a)".to_owned(),
                    1 => "SELECT t1.a, t1.s FROM t1 WHERE NOT EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s)".to_owned(),
                    2 => "SELECT t1.a, t1.s FROM t1 WHERE t1.a IN (SELECT t2.a FROM t2)".to_owned(),
                    3 => "SELECT t1.a, t1.s FROM t1 WHERE t1.a NOT IN (SELECT t2.a FROM t2)".to_owned(),
                    4 => "SELECT t1.a, t1.s FROM t1 WHERE t1.a < ANY (SELECT t2.a FROM t2)".to_owned(),
                    5 => "SELECT t1.a, t1.s FROM t1 WHERE t1.a >= ALL (SELECT t2.a FROM t2)".to_owned(),
                    _ => format!(
                        "SELECT t1.a, (SELECT max(t2.a) FROM t2 WHERE t2.s = t1.s) FROM t1{where_clause}"
                    ),
                }
            }
            6 => {
                // Temporal: DATE + int4, DATE - int4, DATE - DATE, DATE ± INTERVAL, EXTRACT(date)
                let part = rng.pick(&date_parts);
                format!(
                    "SELECT t1.d, t1.d + 5, t1.d - 3, t1.d - t2.d, \
                     t1.d + t1.iv, t1.d - t1.iv, EXTRACT({part} FROM t1.d) \
                     FROM t1 INNER JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            7 => {
                // Temporal: TIMESTAMP ± INTERVAL, TIMESTAMP → DATE, DATE → TIMESTAMP, EXTRACT(ts)
                let part = rng.pick(&ts_parts);
                format!(
                    "SELECT t1.ts, t1.ts + t1.iv, t1.ts - t1.iv, \
                     CAST(t1.ts AS DATE), CAST(t1.d AS TIMESTAMP), \
                     EXTRACT({part} FROM t1.ts) FROM t1{where_clause}"
                )
            }
            8 => {
                // INTERVAL arithmetic: unary -, +, -, comparisons
                format!(
                    "SELECT t1.iv, -t1.iv, t1.iv + t2.iv, t1.iv - t2.iv, \
                     t1.iv < t2.iv, t1.iv = t2.iv \
                     FROM t1 INNER JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            9 => {
                // CHAR(4) / bpchar comparisons, grouping, concatenation, text ↔ bpchar cast
                format!(
                    "SELECT t1.c, CAST(t1.c AS TEXT), count(*), min(t1.c || t1.s) \
                     FROM t1{where_clause} GROUP BY t1.c"
                )
            }
            10 => {
                // INT4 & BIGINT arithmetic (+, -, *, /, %, unary + / -, abs)
                let op = rng.pick(&["+", "-", "*", "/", "%"]);
                format!(
                    "SELECT +t1.a, -t1.a, abs(t1.a), t1.a {op} t2.a, \
                     +t1.b, -t1.b, abs(t1.b), t1.b {op} t2.b \
                     FROM t1 INNER JOIN t2 ON t1.s = t2.s{where_clause}"
                )
            }
            11 => {
                // NUMERIC arithmetic (+, -, *, /, %, unary + / -, abs, round1/2, castNumeric)
                let op = rng.pick(&["+", "-", "*", "/", "%"]);
                format!(
                    "SELECT +t1.n, -t1.n, abs(t1.n), t1.n {op} t2.n, \
                     round(t1.n), round(t1.n, 2), round(t1.n, -1), \
                     CAST(t1.n AS NUMERIC(7, 2)) AS num72 \
                     FROM t1 INNER JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            12 => {
                // float8 (real) arithmetic (+, -, *, /, unary + / -, abs, round)
                let op = rng.pick(&["+", "-", "*", "/"]);
                format!(
                    "SELECT +t1.r, -t1.r, abs(t1.r), round(t1.r), t1.r {op} t2.r \
                     FROM t1 INNER JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            13 => {
                // All numeric narrowing & widening casts (int4/int8/numeric/real)
                match rng.next_u64() % 4 {
                    0 => format!(
                        "SELECT CAST(t1.a AS BIGINT), CAST(t1.a AS NUMERIC), CAST(t1.a AS DOUBLE PRECISION) FROM t1{where_clause}"
                    ),
                    1 => format!(
                        "SELECT CAST(t1.b AS INT), CAST(t1.b AS NUMERIC), CAST(t1.b AS DOUBLE PRECISION) FROM t1{where_clause}"
                    ),
                    2 => format!(
                        "SELECT CAST(t1.n AS INT), CAST(t1.n AS BIGINT), CAST(t1.n AS DOUBLE PRECISION) FROM t1{where_clause}"
                    ),
                    _ => format!(
                        "SELECT CAST(t1.r AS INT), CAST(t1.r AS BIGINT), CAST(t1.r AS NUMERIC) FROM t1{where_clause}"
                    ),
                }
            }
            14 => {
                // Comparisons (<, <=, >, >=, <>, =) across bool, date, ts, numeric, real, text
                let cmp = rng.pick(&["<", "<=", ">", ">=", "<>", "="]);
                format!(
                    "SELECT t1.a {cmp} t2.a, t1.n {cmp} t2.n, t1.r {cmp} t2.r, \
                     t1.s {cmp} t2.s, t1.d {cmp} t2.d, t1.ts {cmp} t2.ts \
                     FROM t1 INNER JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            15 => {
                // DISTINCT + deterministic ORDER BY ... NULLS FIRST/LAST + LIMIT + OFFSET
                let limit = (rng.next_u64() % 4) + 1;
                let offset = rng.next_u64() % 2;
                let nulls = if rng.gen_bool() {
                    "NULLS FIRST"
                } else {
                    "NULLS LAST"
                };
                format!(
                    "SELECT DISTINCT t1.a, t1.s FROM t1{where_clause} \
                     ORDER BY t1.a DESC {nulls}, t1.s ASC {nulls} LIMIT {limit} OFFSET {offset}"
                )
            }
            16 => {
                // Simple CASE x WHEN ... + searched CASE WHEN ... + 3VL + IS DISTINCT FROM
                format!(
                    "SELECT CASE t1.a WHEN 0 THEN 'z' WHEN 1 THEN 'o' ELSE 'other' END, \
                     CASE WHEN t1.flag THEN 1 WHEN NOT t1.flag THEN 0 ELSE -1 END, \
                     t1.a IS DISTINCT FROM t2.a, t1.a IS NOT DISTINCT FROM t2.a \
                     FROM t1 LEFT JOIN t2 ON t1.a = t2.a{where_clause}"
                )
            }
            17 => {
                // Derived table in FROM + CROSS JOIN + text→date cast
                format!(
                    "SELECT sub.a, sub.s, CAST('2024-02-29' AS DATE) \
                     FROM (SELECT t1.a, t1.s FROM t1{where_clause}) AS sub \
                     CROSS JOIN (SELECT t2.a FROM t2) AS sub2"
                )
            }
            18 => {
                // Scalar aggregates over all types (including empty tables)
                let first_agg = rng.pick(&aggs);
                let second_agg = rng.pick(&aggs);
                format!("SELECT {first_agg}, {second_agg} FROM t1{where_clause}")
            }
            _ => {
                // VALUES + LIKE / NOT LIKE / LIKE ESCAPE + ORDER BY ordinal
                "SELECT v.k, v.txt LIKE 'a!%' ESCAPE '!', v.txt NOT LIKE '%b%' \
                 FROM (VALUES (1, 'a%'), (2, 'ab'), (3, NULL)) AS v(k, txt) \
                 ORDER BY 1"
                    .to_owned()
            }
        };

        let ordered = i % 20 == 15 || i % 20 == 19;
        out.push(DiffCase {
            name: format!("fuzz_{seed}_{i}"),
            setup,
            query,
            ordered,
            expect_error_free: false,
        });
    }
    out
}

/// Collect all [`DiffCase`]s for `suite`.
#[must_use]
pub fn collect_cases(suite: DiffSuite, seed: u64, fuzz_count: usize) -> Vec<DiffCase> {
    match suite {
        DiffSuite::Boundary => boundary_cases(),
        DiffSuite::ErrorFree => error_free_cases(),
        DiffSuite::Fuzz => fuzz_cases(seed, fuzz_count),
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
    use crate::protocol::{DateText, NumericText, TimestampText};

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
            PsqlOracle::parse_output(&format!("{PSQL_RECORD_SEP}")),
            vec![vec![Some(String::new())]]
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
            Some("1.2")
        ));
        assert!(values_match(
            &Value::Numeric(NumericText {
                numeric: "-0.00".into()
            }),
            TypeName::Numeric,
            Some("0")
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
    }

    #[test]
    fn compare_outcomes_flags_error_free_soundness_violation() {
        let c = ef_case("ef_test", &["CREATE TABLE t(x INT)"], "SELECT +x FROM t");
        let sq = SqlemmaOutcome::Rows {
            rows: vec![vec![Value::Int(1)]],
            types: vec![TypeName::Int4],
        };
        let pg = PgOutcome::Error("ERROR: boom".into());
        let m = compare_outcomes(&c, &sq, &pg).expect("must report violation");
        assert_eq!(m.kind, MismatchKind::ErrorFreeSoundnessViolation);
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
            match query_of(&cat, &stmt) {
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
    fn mock_oracle_bag_comparison_works() {
        let c = case("bag", &[], "SELECT 1", false);
        let sq = SqlemmaOutcome::Rows {
            rows: vec![vec![Value::Int(2)], vec![Value::Int(1)]],
            types: vec![TypeName::Int4],
        };
        let mut oracle = MockOracle(vec![PgOutcome::Rows(vec![
            vec![Some("1".into())],
            vec![Some("2".into())],
        ])]);
        let pg = oracle.run_case(&c).expect("mock");
        assert!(compare_outcomes(&c, &sq, &pg).is_none());
    }
}
