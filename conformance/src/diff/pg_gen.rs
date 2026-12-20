//! Recursive typed SQL expression and relational plan generator for `conformance diff-pg`.
//!
//! Uses a deterministic xorshift64 PRNG (zero external dependencies) to recursively compose
//! arbitrary relational plans (`Scan`, `VALUES`, `Filter`, `Join`, `GroupBy`/`ROLLUP`/`CUBE`/
//! `GROUPING SETS`/`HAVING`, `Window`, `SetOp`, `With`, `Distinct`, `OrderBy`/`Limit`/`Offset`)
//! with true `k`-level correlated scope threading (`outer_scopes`) and unique table aliases
//! (`q0`, `q1`, ...) over 13-type tables with adversarial boundary values.

use super::{DiffCase, Rng};
use crate::raw::TypeName;

/// Generation mode: full grammar (`All`) or strictly `Plan.errorFree == true` (`ErrorFree`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GenMode {
    All,
    ErrorFree,
}

/// Generator state: deterministic PRNG plus monotonic unique alias and CTE counters so nested
/// subqueries and derived tables never shadow outer aliases.
struct GenCtx {
    rng: Rng,
    mode: GenMode,
    next_alias: usize,
    next_cte: usize,
}

impl GenCtx {
    fn new(seed: u64, mode: GenMode) -> Self {
        Self {
            rng: Rng::new(seed),
            mode,
            next_alias: 0,
            next_cte: 0,
        }
    }

    const fn is_error_free(&self) -> bool {
        matches!(self.mode, GenMode::ErrorFree)
    }

    fn fresh_alias(&mut self) -> String {
        let id = self.next_alias;
        self.next_alias += 1;
        format!("q{id}")
    }

    fn fresh_cte(&mut self) -> String {
        let id = self.next_cte;
        self.next_cte += 1;
        format!("c{id}")
    }
}

/// Target SQL type for recursive typed expression and plan generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExprTy {
    Int2,
    Int4,
    Int8,
    Numeric,
    Float4,
    Real,
    Text,
    Bpchar,
    Bool,
    Date,
    Time,
    Timestamp,
    Interval,
}

impl ExprTy {
    const ALL: [Self; 13] = [
        Self::Int2,
        Self::Int4,
        Self::Int8,
        Self::Numeric,
        Self::Float4,
        Self::Real,
        Self::Text,
        Self::Bpchar,
        Self::Bool,
        Self::Date,
        Self::Time,
        Self::Timestamp,
        Self::Interval,
    ];

    const ORDERABLE: [Self; 12] = [
        Self::Int2,
        Self::Int4,
        Self::Int8,
        Self::Numeric,
        Self::Float4,
        Self::Real,
        Self::Text,
        Self::Bpchar,
        Self::Date,
        Self::Time,
        Self::Timestamp,
        Self::Interval,
    ];

    const SUBQ_SCALAR: [Self; 6] = [
        Self::Int2,
        Self::Int4,
        Self::Int8,
        Self::Numeric,
        Self::Text,
        Self::Time,
    ];

    const fn sql_name(self) -> &'static str {
        match self {
            Self::Int2 => "SMALLINT",
            Self::Int4 => "INT",
            Self::Int8 => "BIGINT",
            Self::Numeric => "NUMERIC",
            Self::Float4 => "FLOAT4",
            Self::Real => "DOUBLE PRECISION",
            Self::Text => "TEXT",
            Self::Bpchar => "CHAR(4)",
            Self::Bool => "BOOLEAN",
            Self::Date => "DATE",
            Self::Time => "TIME",
            Self::Timestamp => "TIMESTAMP",
            Self::Interval => "INTERVAL",
        }
    }

    /// True when equal values have a single canonical display representation (excluding `NUMERIC`
    /// `0.0` vs `0.00`, `FLOAT4`/`DOUBLE PRECISION` `-0.0` vs `0.0`, and `CHAR(4)` trailing-space
    /// ties).
    const fn is_canonical_order(self) -> bool {
        !matches!(
            self,
            Self::Numeric | Self::Float4 | Self::Real | Self::Bpchar
        )
    }
}

/// Columns in scope (either qualified `q0.a` for `FROM` scopes, or unqualified `c0` for plan outputs).
#[derive(Clone, Debug)]
struct Scope {
    cols: Vec<(String, ExprTy)>,
}

impl Scope {
    fn t1(alias: &str) -> Self {
        Self {
            cols: vec![
                (format!("{alias}.a"), ExprTy::Int4),
                (format!("{alias}.b"), ExprTy::Int8),
                (format!("{alias}.n"), ExprTy::Numeric),
                (format!("{alias}.r"), ExprTy::Real),
                (format!("{alias}.s"), ExprTy::Text),
                (format!("{alias}.c"), ExprTy::Bpchar),
                (format!("{alias}.flag"), ExprTy::Bool),
                (format!("{alias}.d"), ExprTy::Date),
                (format!("{alias}.ts"), ExprTy::Timestamp),
                (format!("{alias}.iv"), ExprTy::Interval),
                (format!("{alias}.i2"), ExprTy::Int2),
                (format!("{alias}.f4"), ExprTy::Float4),
                (format!("{alias}.tm"), ExprTy::Time),
            ],
        }
    }

    fn t2(alias: &str) -> Self {
        Self {
            cols: vec![
                (format!("{alias}.a"), ExprTy::Int4),
                (format!("{alias}.b"), ExprTy::Int8),
                (format!("{alias}.n"), ExprTy::Numeric),
                (format!("{alias}.r"), ExprTy::Real),
                (format!("{alias}.s"), ExprTy::Text),
                (format!("{alias}.d"), ExprTy::Date),
                (format!("{alias}.ts"), ExprTy::Timestamp),
                (format!("{alias}.iv"), ExprTy::Interval),
                (format!("{alias}.i2"), ExprTy::Int2),
                (format!("{alias}.f4"), ExprTy::Float4),
                (format!("{alias}.tm"), ExprTy::Time),
            ],
        }
    }

    fn qualify(&self, alias: &str) -> Self {
        Self {
            cols: self
                .cols
                .iter()
                .map(|(name, ty)| (format!("{alias}.{name}"), *ty))
                .collect(),
        }
    }

    fn concat(&self, other: &Self) -> Self {
        let mut cols = self.cols.clone();
        cols.extend(other.cols.iter().cloned());
        Self { cols }
    }

    fn pick_col(&self, rng: &mut Rng, ty: ExprTy) -> Option<String> {
        let matches: Vec<&str> = self
            .cols
            .iter()
            .filter_map(|(name, t)| (*t == ty).then_some(name.as_str()))
            .collect();
        if matches.is_empty() {
            None
        } else {
            let idx = rng.gen_range(matches.len());
            matches.get(idx).map(|s| (*s).to_owned())
        }
    }

    fn pick_canonical(&self, rng: &mut Rng) -> Option<(String, ExprTy)> {
        let matches: Vec<(String, ExprTy)> = self
            .cols
            .iter()
            .filter(|(_, ty)| ty.is_canonical_order())
            .cloned()
            .collect();
        if matches.is_empty() {
            None
        } else {
            let idx = rng.gen_range(matches.len());
            matches.get(idx).cloned()
        }
    }

    /// Find an equi-joinable pair `(left_col, right_col)` of the same type between two scopes.
    fn pick_equijoin_pair(&self, other: &Self, rng: &mut Rng) -> Option<(String, String)> {
        let mut pairs = Vec::new();
        for (l_name, l_ty) in &self.cols {
            for (r_name, r_ty) in &other.cols {
                if l_ty == r_ty && *l_ty != ExprTy::Bpchar {
                    pairs.push((l_name.clone(), r_name.clone()));
                }
            }
        }
        if pairs.is_empty() {
            None
        } else {
            let idx = rng.gen_range(pairs.len());
            pairs.get(idx).cloned()
        }
    }
}

/// An in-scope non-recursive CTE definition.
#[derive(Clone, Debug)]
struct CteDef {
    name: String,
    /// Unqualified output columns of the CTE.
    output: Scope,
}

const INT2_VALS: &[&str] = &["NULL", "0", "1", "-1", "2", "10", "-10", "32767", "-32768"];
const INT4_VALS: &[&str] = &[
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
const INT8_VALS: &[&str] = &[
    "NULL",
    "0",
    "1",
    "-1",
    "10000000000",
    "-10000000000",
    "9223372036854775807",
    "-9223372036854775808",
];
const NUMERIC_VALS: &[&str] = &[
    "NULL",
    "0",
    "0.0",
    "0.00",
    "1.50",
    "-2.25",
    "0.005",
    "0.0001",
    "100.00",
    "-0.005",
    "123.456",
    "NUMERIC 'NaN'",
    "NUMERIC 'Infinity'",
    "NUMERIC '-Infinity'",
];
const FLOAT4_TABLE_VALS: &[&str] = &[
    "NULL",
    "0.0",
    "-0.0",
    "0.5",
    "-0.5",
    "1.5",
    "-1.5",
    "1.1754944e-38",
    "3.4028235e38",
    "-3.4028235e38",
    "1e-45",
    "NUMERIC 'NaN'",
    "NUMERIC 'Infinity'",
    "NUMERIC '-Infinity'",
];
const FLOAT4_LIT_VALS: &[&str] = &[
    "NULL",
    "0.0",
    "-0.0",
    "0.5",
    "-0.5",
    "1.5",
    "-1.5",
    "1.1754944e-38",
    "3.4028235e38",
    "-3.4028235e38",
];
const REAL_VALS: &[&str] = &[
    "NULL",
    "0.0",
    "-0.0",
    "0.5",
    "-0.5",
    "1.5",
    "-1.5",
    "2.5",
    "-2.5",
    "5e-324",
    "1e-100",
    "1e100",
    "2147483647.5",
    "-2147483648.5",
];
const TEXT_VALS: &[&str] = &[
    "NULL", "'a'", "'b'", "'ab'", "''", "'A'", "'a%'", "'a_'", "'  a  '", "'café'", "'αβγ'", "'🎉'",
];
const BPCHAR_VALS: &[&str] = &["NULL", "'a'", "'a '", "'ab'", "'ab  '", "''", "'a%'"];
const BOOL_VALS: &[&str] = &["NULL", "TRUE", "FALSE"];
const DATE_VALS: &[&str] = &[
    "NULL",
    "DATE '1850-03-01'",
    "DATE '1900-02-28'",
    "DATE '1999-12-31'",
    "DATE '2000-01-01'",
    "DATE '2024-01-31'",
    "DATE '2024-02-29'",
];
const TIME_VALS: &[&str] = &[
    "NULL",
    "TIME '00:00:00'",
    "TIME '24:00:00'",
    "TIME '12:34:56.789012'",
    "TIME '23:59:59.999999'",
    "TIME '01:02:03.5'",
    "TIME '14:00:00'",
];
const TS_VALS: &[&str] = &[
    "NULL",
    "TIMESTAMP '1850-03-01 01:02:03.000001'",
    "TIMESTAMP '2000-01-01 00:00:00'",
    "TIMESTAMP '2024-02-29 23:59:59.5'",
    "TIMESTAMP '2024-01-31 12:30:45.125'",
];
const IV_VALS: &[&str] = &[
    "NULL",
    "INTERVAL '0 seconds'",
    "INTERVAL '1 month'",
    "INTERVAL '-1 month'",
    "INTERVAL '2 days'",
    "INTERVAL '-3 days'",
    "INTERVAL '4 hours'",
    "INTERVAL '-15 minutes'",
    "INTERVAL '1 seconds'",
];

// Adversarial boundary value pools for `GenMode::ErrorFree`.
// Literal pools for `INT4`/`INT8` avoid small negated literals (e.g. `-1`) because `sqlparser`
// parses them as unary `Neg` (`opErrorFree = false`), while `-2147483648` and
// `-9223372036854775808` fold directly into `Literal::Int4`/`Literal::Int`.
const INT4_EF_LIT_VALS: &[&str] = &["NULL", "0", "1", "2", "10", "2147483647", "-2147483648"];
const INT8_EF_LIT_VALS: &[&str] = &[
    "NULL",
    "0",
    "1",
    "10000000000",
    "9223372036854775807",
    "-9223372036854775808",
];
const NUMERIC_EF_VALS: &[&str] = &[
    "NULL",
    "0",
    "0.0",
    "1.50",
    "-2.25",
    "1e1000",
    "-1e1000",
    "1e-1000",
    "NUMERIC 'NaN'",
    "NUMERIC 'Infinity'",
    "NUMERIC '-Infinity'",
];
const REAL_EF_TABLE_VALS: &[&str] = &[
    "NULL",
    "0.0",
    "-0.0",
    "0.5",
    "-0.5",
    "1.5",
    "-1.5",
    "5e-324",
    "1.7976931348623157e308",
    "-1.7976931348623157e308",
    "NUMERIC 'NaN'",
    "NUMERIC 'Infinity'",
    "NUMERIC '-Infinity'",
];
const REAL_EF_LIT_VALS: &[&str] = &["NULL", "0", "1", "2147483647", "-2147483648"];
const FLOAT4_EF_LIT_VALS: &[&str] = &["NULL", "0", "1", "2147483647", "-2147483648"];
const DATE_EF_VALS: &[&str] = &[
    "NULL",
    "DATE '0001-01-01'",
    "DATE '1850-03-01'",
    "DATE '2000-01-01'",
    "DATE '2024-02-29'",
    "DATE '294276-12-31'",
    "DATE '300000-01-01'",
    "DATE '5874897-12-31'",
];
const TS_EF_VALS: &[&str] = &[
    "NULL",
    "TIMESTAMP '0001-01-01 00:00:00'",
    "TIMESTAMP '2000-01-01 00:00:00'",
    "TIMESTAMP '2024-02-29 23:59:59.999999'",
    "TIMESTAMP '294276-12-31 23:59:59.999999'",
];
const IV_EF_VALS: &[&str] = &[
    "NULL",
    "INTERVAL '0 seconds'",
    "INTERVAL '1 month'",
    "INTERVAL '-1 month'",
    "INTERVAL '178000000 years'",
    "INTERVAL '-178000000 years'",
    "INTERVAL '2147483647 days'",
    "INTERVAL '-2147483647 days'",
    "INTERVAL '2562047788 hours'",
    "INTERVAL '-2562047788 hours'",
];
const DATE_PARTS: &[&str] = &["YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY"];
const TIME_PARTS: &[&str] = &["HOUR", "MINUTE", "SECOND"];
const TS_PARTS: &[&str] = &[
    "YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY", "HOUR", "MINUTE", "SECOND",
];

fn gen_lit(rng: &mut Rng, mode: GenMode, ty: ExprTy) -> String {
    let ef = mode == GenMode::ErrorFree;
    let raw = match ty {
        // In `ErrorFree` mode, `CAST(0 AS SMALLINT)` uses narrowing `int4ToInt2` (`opErrorFree =
        // false`), so only `CAST(NULL AS SMALLINT)` is an error-free standalone `SMALLINT` literal.
        ExprTy::Int2 => {
            if ef {
                "NULL"
            } else {
                rng.pick(INT2_VALS)
            }
        }
        ExprTy::Int4 => rng.pick(if ef { INT4_EF_LIT_VALS } else { INT4_VALS }),
        ExprTy::Int8 => rng.pick(if ef { INT8_EF_LIT_VALS } else { INT8_VALS }),
        ExprTy::Numeric => rng.pick(if ef { NUMERIC_EF_VALS } else { NUMERIC_VALS }),
        ExprTy::Float4 => rng.pick(if ef {
            FLOAT4_EF_LIT_VALS
        } else {
            FLOAT4_LIT_VALS
        }),
        ExprTy::Real => rng.pick(if ef { REAL_EF_LIT_VALS } else { REAL_VALS }),
        ExprTy::Text => rng.pick(TEXT_VALS),
        ExprTy::Bpchar => rng.pick(BPCHAR_VALS),
        ExprTy::Bool => rng.pick(BOOL_VALS),
        ExprTy::Date => rng.pick(if ef { DATE_EF_VALS } else { DATE_VALS }),
        ExprTy::Time => rng.pick(TIME_VALS),
        ExprTy::Timestamp => rng.pick(if ef { TS_EF_VALS } else { TS_VALS }),
        ExprTy::Interval => rng.pick(if ef { IV_EF_VALS } else { IV_VALS }),
    };
    if raw == "NULL" {
        if ty == ExprTy::Bpchar {
            "CAST(NULL AS TEXT)".to_owned()
        } else {
            format!("CAST(NULL AS {})", ty.sql_name())
        }
    } else if ty == ExprTy::Int2 {
        format!("CAST({raw} AS SMALLINT)")
    } else if ty == ExprTy::Float4 {
        format!("CAST({raw} AS FLOAT4)")
    } else if ty == ExprTy::Real {
        format!("CAST({raw} AS DOUBLE PRECISION)")
    } else if ty == ExprTy::Int8 {
        format!("CAST({raw} AS BIGINT)")
    } else if ty == ExprTy::Int4 && raw == "-2147483648" {
        "CAST(-2147483648 AS INT)".to_owned()
    } else if ty == ExprTy::Numeric && raw == "0" {
        "CAST(0 AS NUMERIC)".to_owned()
    } else {
        raw.to_owned()
    }
}

/// Pick a column from any enclosing outer scope `0..k`, from the current scope, or a literal.
fn gen_leaf(ctx: &mut GenCtx, scope: &Scope, outer_scopes: &[Scope], ty: ExprTy) -> String {
    if !outer_scopes.is_empty() && ctx.rng.gen_range(3) == 0 {
        let level = ctx.rng.gen_range(outer_scopes.len());
        if let Some(outer) = outer_scopes.get(level)
            && let Some(col) = outer.pick_col(&mut ctx.rng, ty)
        {
            return col;
        }
    }
    if ctx.rng.gen_range(4) != 0
        && let Some(col) = scope.pick_col(&mut ctx.rng, ty)
    {
        return col;
    }
    gen_lit(&mut ctx.rng, ctx.mode, ty)
}

fn push_scope(outer_scopes: &[Scope], current: &Scope) -> Vec<Scope> {
    let mut next = outer_scopes.to_vec();
    next.push(current.clone());
    next
}

fn gen_expr(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    ty: ExprTy,
    depth: usize,
    subq_depth: usize,
) -> String {
    if depth == 0 || ctx.rng.gen_range(3) == 0 {
        return gen_leaf(ctx, scope, outer_scopes, ty);
    }
    let d = depth - 1;
    match ctx.rng.gen_range(12) {
        0 if ty != ExprTy::Bpchar => {
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            return format!("COALESCE({a}, {b})");
        }
        1 if ty != ExprTy::Bpchar => {
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            return format!("NULLIF({a}, {b})");
        }
        2 if ty != ExprTy::Bpchar => {
            let cond = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, d, subq_depth);
            let t_br = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            let e_br = gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
            return format!("CASE WHEN {cond} THEN {t_br} ELSE {e_br} END");
        }
        _ => {}
    }

    match ty {
        ExprTy::Int2 => gen_int2(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Int4 => gen_int4(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Int8 => gen_int8(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Numeric => gen_numeric(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Float4 => gen_float4(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Real => gen_real(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Text => gen_text(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Bpchar => gen_leaf(ctx, scope, outer_scopes, ExprTy::Bpchar),
        ExprTy::Bool => gen_bool(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Date => gen_date(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Time => gen_time(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Timestamp => gen_timestamp(ctx, scope, outer_scopes, ctes, d, subq_depth),
        ExprTy::Interval => gen_interval(ctx, scope, outer_scopes, ctes, d, subq_depth),
    }
}

fn gen_int2(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return if ctx.rng.gen_bool() {
            format!(
                "(+({}))",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
            )
        } else {
            gen_leaf(ctx, scope, outer_scopes, ExprTy::Int2)
        };
    }
    match ctx.rng.gen_range(7) {
        0 => format!(
            "(+({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
        ),
        1 => format!(
            "(-({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
        ),
        2 => format!(
            "abs({})",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
        ),
        3..=4 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth);
            format!("({a} {op} {b})")
        }
        5 if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Int2, subq_depth - 1)
        }
        _ => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int4,
                1 => ExprTy::Int8,
                2 => ExprTy::Numeric,
                3 => ExprTy::Float4,
                _ => ExprTy::Real,
            };
            let src = gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth);
            format!("CAST({src} AS SMALLINT)")
        }
    }
}

fn gen_int4(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(4) {
            0 => format!(
                "(+({}))",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth)
            ),
            1 => format!(
                "CAST({} AS INT)",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
            ),
            2 => {
                let key = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
                let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
                let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
                format!("CASE {key} WHEN 0 THEN {a} WHEN 1 THEN {b} ELSE 0 END")
            }
            _ => gen_leaf(ctx, scope, outer_scopes, ExprTy::Int4),
        };
    }
    match ctx.rng.gen_range(9) {
        0 => format!(
            "(+({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth)
        ),
        1 => format!(
            "(-({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth)
        ),
        2 => format!(
            "abs({})",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth)
        ),
        3..=4 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            format!("({a} {op} {b})")
        }
        5 => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int2,
                1 => ExprTy::Int8,
                2 => ExprTy::Numeric,
                3 => ExprTy::Float4,
                _ => ExprTy::Real,
            };
            let src = gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth);
            format!("CAST({src} AS INT)")
        }
        6 => {
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            format!("({a} - {b})")
        }
        7 if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Int4, subq_depth - 1)
        }
        _ => {
            let key = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            format!("CASE {key} WHEN 0 THEN {a} WHEN 1 THEN {b} ELSE -1 END")
        }
    }
}

fn gen_int8(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(4) {
            0 => format!(
                "(+({}))",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth)
            ),
            1 => format!(
                "CAST({} AS BIGINT)",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int2, d, subq_depth)
            ),
            2 => format!(
                "CAST({} AS BIGINT)",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth)
            ),
            _ => gen_leaf(ctx, scope, outer_scopes, ExprTy::Int8),
        };
    }
    match ctx.rng.gen_range(7) {
        0 => format!(
            "(+({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth)
        ),
        1 => format!(
            "(-({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth)
        ),
        2 => format!(
            "abs({})",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth)
        ),
        3..=4 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int8, d, subq_depth);
            format!("({a} {op} {b})")
        }
        5 if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Int8, subq_depth - 1)
        }
        _ => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int2,
                1 => ExprTy::Int4,
                2 => ExprTy::Numeric,
                3 => ExprTy::Float4,
                _ => ExprTy::Real,
            };
            let src = gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth);
            format!("CAST({src} AS BIGINT)")
        }
    }
}

fn gen_numeric(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    let rec = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(5) {
            0 => format!("(+({}))", rec(ctx, ExprTy::Numeric)),
            1 => format!("(-({}))", rec(ctx, ExprTy::Numeric)),
            2 => format!("abs({})", rec(ctx, ExprTy::Numeric)),
            3 => {
                let src_ty = match ctx.rng.gen_range(5) {
                    0 => ExprTy::Int2,
                    1 => ExprTy::Int4,
                    2 => ExprTy::Int8,
                    3 => ExprTy::Float4,
                    _ => ExprTy::Real,
                };
                format!("CAST({} AS NUMERIC)", rec(ctx, src_ty))
            }
            _ => match ctx.rng.gen_range(3) {
                0 => {
                    let part = ctx.rng.pick(DATE_PARTS);
                    format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Date))
                }
                1 => {
                    let part = ctx.rng.pick(TIME_PARTS);
                    format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Time))
                }
                _ => {
                    let part = ctx.rng.pick(TS_PARTS);
                    format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Timestamp))
                }
            },
        };
    }
    match ctx.rng.gen_range(11) {
        0 => format!("(+({}))", rec(ctx, ExprTy::Numeric)),
        1 => format!("(-({}))", rec(ctx, ExprTy::Numeric)),
        2 => format!("abs({})", rec(ctx, ExprTy::Numeric)),
        3..=4 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/", "%"]);
            let a = rec(ctx, ExprTy::Numeric);
            let b = rec(ctx, ExprTy::Numeric);
            format!("({a} {op} {b})")
        }
        5 => format!("round({})", rec(ctx, ExprTy::Numeric)),
        6 => {
            let scale = ctx.rng.pick(&["-2", "-1", "0", "1", "2", "3"]);
            format!("round({}, {scale})", rec(ctx, ExprTy::Numeric))
        }
        7 => format!("CAST({} AS NUMERIC(9, 2))", rec(ctx, ExprTy::Numeric)),
        8 => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int2,
                1 => ExprTy::Int4,
                2 => ExprTy::Int8,
                3 => ExprTy::Float4,
                _ => ExprTy::Real,
            };
            format!("CAST({} AS NUMERIC)", rec(ctx, src_ty))
        }
        9 if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Numeric, subq_depth - 1)
        }
        _ => match ctx.rng.gen_range(3) {
            0 => {
                let part = ctx.rng.pick(DATE_PARTS);
                format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Date))
            }
            1 => {
                let part = ctx.rng.pick(TIME_PARTS);
                format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Time))
            }
            _ => {
                let part = ctx.rng.pick(TS_PARTS);
                format!("EXTRACT({part} FROM {})", rec(ctx, ExprTy::Timestamp))
            }
        },
    }
}

fn gen_float4(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    let rec = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(4) {
            0 => format!("(+({}))", rec(ctx, ExprTy::Float4)),
            1 => format!("(-({}))", rec(ctx, ExprTy::Float4)),
            2 => format!("abs({})", rec(ctx, ExprTy::Float4)),
            _ => {
                let src_ty = match ctx.rng.gen_range(3) {
                    0 => ExprTy::Int2,
                    1 => ExprTy::Int4,
                    _ => ExprTy::Int8,
                };
                format!("CAST({} AS FLOAT4)", rec(ctx, src_ty))
            }
        };
    }
    match ctx.rng.gen_range(6) {
        0 => format!("(+({}))", rec(ctx, ExprTy::Float4)),
        1 => format!("(-({}))", rec(ctx, ExprTy::Float4)),
        2 => format!("abs({})", rec(ctx, ExprTy::Float4)),
        3..=4 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/"]);
            let a = rec(ctx, ExprTy::Float4);
            let b = rec(ctx, ExprTy::Float4);
            format!("({a} {op} {b})")
        }
        _ => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int2,
                1 => ExprTy::Int4,
                2 => ExprTy::Int8,
                3 => ExprTy::Numeric,
                _ => ExprTy::Real,
            };
            format!("CAST({} AS FLOAT4)", rec(ctx, src_ty))
        }
    }
}

fn gen_real(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(5) {
            0 => format!(
                "(+({}))",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
            ),
            1 => format!(
                "(-({}))",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
            ),
            2 => format!(
                "abs({})",
                gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
            ),
            3 => {
                let src_ty = if ctx.rng.gen_bool() {
                    ExprTy::Real
                } else {
                    ExprTy::Float4
                };
                format!(
                    "round({})",
                    gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth)
                )
            }
            _ => {
                let src_ty = match ctx.rng.gen_range(4) {
                    0 => ExprTy::Int2,
                    1 => ExprTy::Int4,
                    2 => ExprTy::Int8,
                    _ => ExprTy::Float4,
                };
                let src = gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth);
                format!("CAST({src} AS DOUBLE PRECISION)")
            }
        };
    }
    match ctx.rng.gen_range(7) {
        0 => format!(
            "(+({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
        ),
        1 => format!(
            "(-({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
        ),
        2 => format!(
            "abs({})",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth)
        ),
        3 => {
            let src_ty = if ctx.rng.gen_bool() {
                ExprTy::Real
            } else {
                ExprTy::Float4
            };
            format!(
                "round({})",
                gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth)
            )
        }
        4..=5 => {
            let op = ctx.rng.pick(&["+", "-", "*", "/"]);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Real, d, subq_depth);
            format!("({a} {op} {b})")
        }
        _ => {
            let src_ty = match ctx.rng.gen_range(5) {
                0 => ExprTy::Int2,
                1 => ExprTy::Int4,
                2 => ExprTy::Int8,
                3 => ExprTy::Float4,
                _ => ExprTy::Numeric,
            };
            let src = gen_expr(ctx, scope, outer_scopes, ctes, src_ty, d, subq_depth);
            format!("CAST({src} AS DOUBLE PRECISION)")
        }
    }
}

fn gen_text(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    let rec = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
    let choice = ctx.rng.gen_range(if ctx.is_error_free() { 6 } else { 8 });
    match choice {
        0 => format!("upper({})", rec(ctx, ExprTy::Text)),
        1 => format!("lower({})", rec(ctx, ExprTy::Text)),
        2 => {
            let a = rec(ctx, ExprTy::Text);
            let b = rec(ctx, ExprTy::Text);
            format!("({a} || {b})")
        }
        3 => {
            let s = rec(ctx, ExprTy::Text);
            let start = if ctx.is_error_free() {
                rec(ctx, ExprTy::Int4)
            } else {
                ctx.rng
                    .pick(&["-5", "0", "1", "2", "10", "2147483647", "-2147483648"])
                    .to_owned()
            };
            format!("substring({s} FROM {start})")
        }
        4 => format!("CAST({} AS TEXT)", rec(ctx, ExprTy::Bpchar)),
        5 => {
            let a = rec(ctx, ExprTy::Bpchar);
            let b = rec(ctx, ExprTy::Text);
            format!("({a} || {b})")
        }
        6 => {
            let s = rec(ctx, ExprTy::Text);
            let start = ctx
                .rng
                .pick(&["-2", "0", "1", "2", "2147483647", "-2147483648"]);
            let len = ctx.rng.pick(&["0", "1", "2", "5", "2147483647"]);
            format!("substring({s} FROM {start} FOR {len})")
        }
        _ if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Text, subq_depth - 1)
        }
        _ => format!("upper({})", rec(ctx, ExprTy::Text)),
    }
}

fn gen_date(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return if ctx.rng.gen_bool() {
            format!(
                "CAST({} AS DATE)",
                gen_expr(
                    ctx,
                    scope,
                    outer_scopes,
                    ctes,
                    ExprTy::Timestamp,
                    d,
                    subq_depth
                )
            )
        } else {
            gen_leaf(ctx, scope, outer_scopes, ExprTy::Date)
        };
    }
    match ctx.rng.gen_range(4) {
        0 => {
            let dt = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            let delta = ctx.rng.pick(&["-365", "-1", "0", "1", "31"]);
            format!("({dt} + {delta})")
        }
        1 => {
            let dt = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            let delta = ctx.rng.pick(&["-10", "0", "1", "29"]);
            format!("({dt} - {delta})")
        }
        2 => format!(
            "CAST({} AS DATE)",
            gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Timestamp,
                d,
                subq_depth
            )
        ),
        _ => "CAST('2024-02-29' AS DATE)".to_owned(),
    }
}

fn gen_time(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    let rec = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
    let n_choices = if ctx.is_error_free() { 6 } else { 7 };
    match ctx.rng.gen_range(n_choices) {
        0 => format!("CAST({} AS TIME)", rec(ctx, ExprTy::Timestamp)),
        1 => format!("CAST({} AS TIME)", rec(ctx, ExprTy::Interval)),
        2 => {
            let tm = rec(ctx, ExprTy::Time);
            let iv = rec(ctx, ExprTy::Interval);
            format!("({tm} + {iv})")
        }
        3 => {
            let iv = rec(ctx, ExprTy::Interval);
            let tm = rec(ctx, ExprTy::Time);
            format!("({iv} + {tm})")
        }
        4 => {
            let tm = rec(ctx, ExprTy::Time);
            let iv = rec(ctx, ExprTy::Interval);
            format!("({tm} - {iv})")
        }
        5 => gen_leaf(ctx, scope, outer_scopes, ExprTy::Time),
        _ if subq_depth > 0 => {
            let next_outer = push_scope(outer_scopes, scope);
            gen_scalar_subquery(ctx, &next_outer, ctes, ExprTy::Time, subq_depth - 1)
        }
        _ => gen_leaf(ctx, scope, outer_scopes, ExprTy::Time),
    }
}

fn gen_timestamp(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    if ctx.is_error_free() {
        return gen_leaf(ctx, scope, outer_scopes, ExprTy::Timestamp);
    }
    match ctx.rng.gen_range(5) {
        0 => {
            let ts = gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Timestamp,
                d,
                subq_depth,
            );
            let iv = gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Interval,
                d,
                subq_depth,
            );
            format!("({ts} + {iv})")
        }
        1 => {
            let ts = gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Timestamp,
                d,
                subq_depth,
            );
            let iv = gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Interval,
                d,
                subq_depth,
            );
            format!("({ts} - {iv})")
        }
        2 => {
            let dt = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            let iv = gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Interval,
                d,
                subq_depth,
            );
            let op = if ctx.rng.gen_bool() { "+" } else { "-" };
            format!("({dt} {op} {iv})")
        }
        3 => {
            let dt = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth);
            let tm = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Time, d, subq_depth);
            if ctx.rng.gen_bool() {
                format!("({dt} + {tm})")
            } else {
                format!("({tm} + {dt})")
            }
        }
        _ => format!(
            "CAST({} AS TIMESTAMP)",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Date, d, subq_depth)
        ),
    }
}

fn gen_interval(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    let rec = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, outer_scopes, ctes, ty, d, subq_depth);
    if ctx.is_error_free() {
        return match ctx.rng.gen_range(3) {
            0 => format!("CAST({} AS INTERVAL)", rec(ctx, ExprTy::Time)),
            1 => {
                let a = rec(ctx, ExprTy::Time);
                let b = rec(ctx, ExprTy::Time);
                format!("({a} - {b})")
            }
            _ => gen_leaf(ctx, scope, outer_scopes, ExprTy::Interval),
        };
    }
    match ctx.rng.gen_range(5) {
        0 => format!("(-({}))", rec(ctx, ExprTy::Interval)),
        1 => {
            let a = rec(ctx, ExprTy::Interval);
            let b = rec(ctx, ExprTy::Interval);
            format!("({a} + {b})")
        }
        2 => {
            let a = rec(ctx, ExprTy::Interval);
            let b = rec(ctx, ExprTy::Interval);
            format!("({a} - {b})")
        }
        3 => format!("CAST({} AS INTERVAL)", rec(ctx, ExprTy::Time)),
        _ => {
            let a = rec(ctx, ExprTy::Time);
            let b = rec(ctx, ExprTy::Time);
            format!("({a} - {b})")
        }
    }
}

fn gen_bool(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    d: usize,
    subq_depth: usize,
) -> String {
    match ctx.rng.gen_range(13) {
        0 => format!(
            "(NOT ({}))",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, d, subq_depth)
        ),
        1 => {
            let op = if ctx.rng.gen_bool() { "AND" } else { "OR" };
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, d, subq_depth);
            format!("({a} {op} {b})")
        }
        2..=4 => {
            let idx = ctx.rng.gen_range(ExprTy::ORDERABLE.len());
            let t = ExprTy::ORDERABLE.get(idx).copied().unwrap_or(ExprTy::Int4);
            let cmp = ctx.rng.pick(&["<", "<=", ">", ">=", "=", "<>"]);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, t, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, t, d, subq_depth);
            format!("({a} {cmp} {b})")
        }
        5 => {
            let idx = ctx.rng.gen_range(ExprTy::ALL.len());
            let t = ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Int4);
            let e = gen_expr(ctx, scope, outer_scopes, ctes, t, d, subq_depth);
            let kw = if ctx.rng.gen_bool() {
                "IS NULL"
            } else {
                "IS NOT NULL"
            };
            format!("({e} {kw})")
        }
        6 => {
            let idx = ctx.rng.gen_range(ExprTy::ALL.len());
            let t = ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Int4);
            let a = gen_expr(ctx, scope, outer_scopes, ctes, t, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, t, d, subq_depth);
            let kw = if ctx.rng.gen_bool() {
                "IS DISTINCT FROM"
            } else {
                "IS NOT DISTINCT FROM"
            };
            format!("({a} {kw} {b})")
        }
        7 => {
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let l = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let h = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let kw = if ctx.rng.gen_bool() {
                "BETWEEN"
            } else {
                "NOT BETWEEN"
            };
            format!("({a} {kw} {l} AND {h})")
        }
        8 if !ctx.is_error_free() => {
            let s_ty = if ctx.rng.gen_bool() {
                ExprTy::Text
            } else {
                ExprTy::Bpchar
            };
            let s = gen_expr(ctx, scope, outer_scopes, ctes, s_ty, d, subq_depth);
            let pat = ctx
                .rng
                .pick(&["'a%'", "'%b%'", "'a_'", "'a!%'", "'%'", "'_'"]);
            match ctx.rng.gen_range(3) {
                0 => format!("({s} LIKE {pat})"),
                1 => format!("({s} NOT LIKE {pat})"),
                _ => format!("({s} LIKE {pat} ESCAPE '!')"),
            }
        }
        9 => {
            let a = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let b = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Int4, d, subq_depth);
            let kw = if ctx.rng.gen_bool() { "IN" } else { "NOT IN" };
            format!("({a} {kw} ({b}, 1, NULL))")
        }
        10..=11 if subq_depth > 0 => {
            gen_bool_subquery(ctx, scope, outer_scopes, ctes, subq_depth - 1)
        }
        _ => gen_leaf(ctx, scope, outer_scopes, ExprTy::Bool),
    }
}

/// Generate a correlated boolean predicate (`EXISTS`, `NOT EXISTS`, `IN`, `NOT IN`, `<cmp> ANY`,
/// `<cmp> ALL`) whose subquery body is recursively generated via `gen_plan` / `gen_col_plan`.
fn gen_bool_subquery(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    next_subq_depth: usize,
) -> String {
    let next_outer = push_scope(outer_scopes, scope);
    let plan_depth = usize::from(ctx.rng.gen_range(3) == 0);
    match ctx.rng.gen_range(6) {
        0 => {
            let (body, _) = gen_plan(ctx, &next_outer, ctes, plan_depth, next_subq_depth);
            format!("EXISTS ({body})")
        }
        1 => {
            let (body, _) = gen_plan(ctx, &next_outer, ctes, plan_depth, next_subq_depth);
            format!("NOT EXISTS ({body})")
        }
        2..=3 => {
            let idx = ctx.rng.gen_range(ExprTy::SUBQ_SCALAR.len());
            let ty = ExprTy::SUBQ_SCALAR
                .get(idx)
                .copied()
                .unwrap_or(ExprTy::Int4);
            let lhs = gen_expr(ctx, scope, outer_scopes, ctes, ty, 1, 0);
            let kw = if ctx.rng.gen_bool() { "IN" } else { "NOT IN" };
            let sub = gen_col_plan(ctx, &next_outer, ctes, ty, plan_depth, next_subq_depth);
            format!("({lhs} {kw} ({sub}))")
        }
        _ => {
            let idx = ctx.rng.gen_range(ExprTy::SUBQ_SCALAR.len());
            let ty = ExprTy::SUBQ_SCALAR
                .get(idx)
                .copied()
                .unwrap_or(ExprTy::Int4);
            let lhs = gen_expr(ctx, scope, outer_scopes, ctes, ty, 1, 0);
            let cmp = ctx.rng.pick(&["=", "<>", "<", "<=", ">", ">="]);
            let quant = if ctx.rng.gen_bool() { "ANY" } else { "ALL" };
            let sub = gen_col_plan(ctx, &next_outer, ctes, ty, plan_depth, next_subq_depth);
            format!("({lhs} {cmp} {quant} ({sub}))")
        }
    }
}

/// Generate a correlated 1-row scalar aggregate subquery of type `ty`.
fn gen_scalar_subquery(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    ty: ExprTy,
    next_subq_depth: usize,
) -> String {
    let from_depth = usize::from(ctx.rng.gen_range(4) == 0);
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, from_depth, 0);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, next_subq_depth);
    let agg = match ty {
        ExprTy::Int8 => {
            if ctx.rng.gen_bool() {
                "count(*)".to_owned()
            } else {
                let fn_name = if ctx.rng.gen_bool() { "max" } else { "min" };
                let arg = gen_expr(ctx, &from_scope, &[], ctes, ExprTy::Int8, 1, 0);
                format!("{fn_name}({arg})")
            }
        }
        ExprTy::Numeric => {
            let fn_name = ctx.rng.pick(&["sum", "min", "max"]);
            let arg = gen_expr(ctx, &from_scope, &[], ctes, ExprTy::Numeric, 1, 0);
            format!("{fn_name}({arg})")
        }
        ExprTy::Int2
        | ExprTy::Int4
        | ExprTy::Float4
        | ExprTy::Real
        | ExprTy::Text
        | ExprTy::Bpchar
        | ExprTy::Bool
        | ExprTy::Date
        | ExprTy::Time
        | ExprTy::Timestamp
        | ExprTy::Interval => {
            let fn_name = if ctx.rng.gen_bool() { "max" } else { "min" };
            let arg = gen_expr(ctx, &from_scope, &[], ctes, ty, 1, 0);
            format!("{fn_name}({arg})")
        }
    };
    format!("(SELECT {agg} FROM {from_sql}{wh})")
}

/// Generate a recursive 1-column plan of type `ty` (for `IN` / `ANY` / `ALL` subqueries).
fn gen_col_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    ty: ExprTy,
    depth: usize,
    subq_depth: usize,
) -> String {
    if depth > 0 && ctx.rng.gen_range(3) == 0 {
        let op = ctx.rng.pick(&["UNION", "UNION ALL", "INTERSECT", "EXCEPT"]);
        let left = gen_col_plan(ctx, outer_scopes, ctes, ty, depth - 1, subq_depth);
        let right = gen_col_plan(ctx, outer_scopes, ctes, ty, depth - 1, 0);
        return format!("{left} {op} {right}");
    }
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, depth, 0);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, subq_depth);
    let expr = gen_expr(ctx, &from_scope, outer_scopes, ctes, ty, 1, 0);
    let distinct = if ctx.rng.gen_range(4) == 0 {
        "DISTINCT "
    } else {
        ""
    };
    format!("SELECT {distinct}{expr} FROM {from_sql}{wh}")
}

/// Generate a `WHERE` clause that prefers referencing `outer_scopes` when non-empty.
fn gen_correlated_where(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    subq_depth: usize,
) -> String {
    if outer_scopes.is_empty() {
        return gen_where(ctx, scope, outer_scopes, ctes, 1, subq_depth);
    }
    // Pick an outer level (0..k) and correlate on a shared column type if available.
    let level = ctx.rng.gen_range(outer_scopes.len());
    let corr = outer_scopes.get(level).and_then(|outer| {
        scope
            .pick_equijoin_pair(outer, &mut ctx.rng)
            .map(|(inner_c, outer_c)| {
                let cmp = ctx.rng.pick(&["=", "=", "<=", ">="]);
                format!("({inner_c} {cmp} {outer_c})")
            })
    });
    match (corr, ctx.rng.gen_bool()) {
        (Some(c), true) => {
            let extra = gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, 1, subq_depth);
            format!(" WHERE ({c} AND {extra})")
        }
        (Some(c), false) => format!(" WHERE {c}"),
        (None, _) => format!(
            " WHERE {}",
            gen_expr(ctx, scope, outer_scopes, ctes, ExprTy::Bool, 1, subq_depth)
        ),
    }
}

fn gen_where(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    expr_depth: usize,
    subq_depth: usize,
) -> String {
    if ctx.rng.gen_bool() {
        format!(
            " WHERE {}",
            gen_expr(
                ctx,
                scope,
                outer_scopes,
                ctes,
                ExprTy::Bool,
                expr_depth,
                subq_depth
            )
        )
    } else {
        String::new()
    }
}

/// Generate an aggregate call over `scope` (never referencing outer scopes or subqueries) and its
/// exact PostgreSQL return type.
fn gen_agg(ctx: &mut GenCtx, scope: &Scope, ctes: &[CteDef], depth: usize) -> (String, ExprTy) {
    let distinct = if ctx.rng.gen_range(4) == 0 {
        "DISTINCT "
    } else {
        ""
    };
    let filter = if ctx.rng.gen_range(4) == 0 {
        let pred = gen_expr(ctx, scope, &[], ctes, ExprTy::Bool, 1, 0);
        format!(" FILTER (WHERE {pred})")
    } else {
        String::new()
    };
    let arg = |ctx: &mut GenCtx, ty| gen_expr(ctx, scope, &[], ctes, ty, depth, 0);
    let choice = ctx.rng.gen_range(if ctx.is_error_free() { 12 } else { 20 });
    let (call, ret_ty) = match choice {
        0 => ("count(*)".to_owned(), ExprTy::Int8),
        1 => (
            format!("count({distinct}{})", arg(ctx, ExprTy::Int4)),
            ExprTy::Int8,
        ),
        2 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Int8)),
            ExprTy::Numeric,
        ),
        3 => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Int2)),
            ExprTy::Numeric,
        ),
        4 => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Int4)),
            ExprTy::Numeric,
        ),
        5 => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Int8)),
            ExprTy::Numeric,
        ),
        6 => {
            let idx = ctx.rng.gen_range(ExprTy::ORDERABLE.len());
            let t = ExprTy::ORDERABLE.get(idx).copied().unwrap_or(ExprTy::Int4);
            let fn_name = if ctx.rng.gen_bool() { "min" } else { "max" };
            (format!("{fn_name}({distinct}{})", arg(ctx, t)), t)
        }
        7..=10 => gen_stat_agg(ctx, scope, ctes, depth),
        11 => (
            format!("count({distinct}{})", arg(ctx, ExprTy::Text)),
            ExprTy::Int8,
        ),
        12 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Numeric)),
            ExprTy::Numeric,
        ),
        13 => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Numeric)),
            ExprTy::Numeric,
        ),
        14 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Int2)),
            ExprTy::Int8,
        ),
        15 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Int4)),
            ExprTy::Int8,
        ),
        16 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Float4)),
            ExprTy::Float4,
        ),
        17 => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Float4)),
            ExprTy::Real,
        ),
        18 => (
            format!("sum({distinct}{})", arg(ctx, ExprTy::Real)),
            ExprTy::Real,
        ),
        _ => (
            format!("avg({distinct}{})", arg(ctx, ExprTy::Real)),
            ExprTy::Real,
        ),
    };
    (format!("{call}{filter}"), ret_ty)
}

fn gen_stat_agg(
    ctx: &mut GenCtx,
    scope: &Scope,
    ctes: &[CteDef],
    depth: usize,
) -> (String, ExprTy) {
    let n_choices = if ctx.is_error_free() { 3 } else { 6 };
    let (arg_ty, ret_ty, fns): (ExprTy, ExprTy, &[&str]) = match ctx.rng.gen_range(n_choices) {
        0 => (
            ExprTy::Int2,
            ExprTy::Numeric,
            &["stddev_samp", "stddev_pop", "var_samp", "var_pop"],
        ),
        1 => (
            ExprTy::Int4,
            ExprTy::Numeric,
            &["stddev_samp", "stddev_pop", "var_samp", "var_pop"],
        ),
        2 => (
            ExprTy::Int8,
            ExprTy::Numeric,
            &["stddev", "stddev_pop", "variance", "var_pop"],
        ),
        3 => (
            ExprTy::Numeric,
            ExprTy::Numeric,
            &["stddev_samp", "stddev_pop", "var_samp", "var_pop"],
        ),
        4 => (
            ExprTy::Float4,
            ExprTy::Real,
            &["stddev_samp", "stddev_pop", "var_samp", "var_pop"],
        ),
        _ => (
            ExprTy::Real,
            ExprTy::Real,
            &["stddev_samp", "stddev_pop", "var_samp", "var_pop"],
        ),
    };
    let fn_name = ctx.rng.pick(fns);
    let expr = gen_expr(ctx, scope, &[], ctes, arg_ty, depth, 0);
    (format!("{fn_name}({expr})"), ret_ty)
}

/// Build a deterministic `ORDER BY` list from `order_col` followed by `tie_cols`.
fn build_win_order(order_col: &str, dir: &str, nulls: &str, tie_cols: &[String]) -> String {
    let mut parts = vec![format!("{order_col} {dir} {nulls}")];
    for c in tie_cols {
        if c != order_col {
            parts.push(format!("{c} ASC NULLS LAST"));
        }
    }
    parts.join(", ")
}

/// Generate a deterministic window function expression and its exact PostgreSQL return type.
///
/// `allow_row_dependent` is `true` only when `tie_cols` uniquely distinguish all rows that could
/// differ in any projected column or window argument (preventing nondeterministic tie-breaking on
/// `row_number()` and bounded `ROWS` frames).
fn gen_window_fn(
    ctx: &mut GenCtx,
    scope: &Scope,
    ctes: &[CteDef],
    tie_cols: &[String],
    allow_row_dependent: bool,
) -> (String, ExprTy) {
    let dir = if ctx.rng.gen_bool() { "ASC" } else { "DESC" };
    let nulls = if ctx.rng.gen_bool() {
        "NULLS FIRST"
    } else {
        "NULLS LAST"
    };
    let part = if ctx.rng.gen_bool()
        && let Some((p_col, _)) = scope.pick_canonical(&mut ctx.rng)
    {
        format!("PARTITION BY {p_col} ")
    } else {
        String::new()
    };
    let ord_col = scope
        .pick_canonical(&mut ctx.rng)
        .map_or_else(|| "1".to_owned(), |(c, _)| c);
    let full_order = build_win_order(&ord_col, dir, nulls, tie_cols);
    let kind = if allow_row_dependent {
        ctx.rng.gen_range(7)
    } else {
        1 + ctx.rng.gen_range(5)
    };
    match kind {
        0 => (
            format!("row_number() OVER ({part}ORDER BY {full_order})"),
            ExprTy::Int8,
        ),
        1 => (
            format!("rank() OVER ({part}ORDER BY {ord_col} {dir} {nulls})"),
            ExprTy::Int8,
        ),
        2 => (
            format!("dense_rank() OVER ({part}ORDER BY {ord_col} {dir} {nulls})"),
            ExprTy::Int8,
        ),
        3 => {
            let e = gen_expr(ctx, scope, &[], ctes, ExprTy::Numeric, 1, 0);
            let frame = ctx.rng.pick(&[
                "RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW",
                "RANGE BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING",
                "ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING",
            ]);
            (
                format!("sum({e}) OVER ({part}ORDER BY {ord_col} {dir} {nulls} {frame})"),
                ExprTy::Numeric,
            )
        }
        4 => {
            let f = gen_expr(ctx, scope, &[], ctes, ExprTy::Bool, 1, 0);
            let arg = gen_expr(ctx, scope, &[], ctes, ExprTy::Int4, 1, 0);
            (
                format!(
                    "count({arg}) FILTER (WHERE {f}) OVER ({part}ORDER BY {ord_col} {dir} {nulls} ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)"
                ),
                ExprTy::Int8,
            )
        }
        5 if allow_row_dependent => {
            let frame = ctx.rng.pick(&[
                "ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW",
                "ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING",
                "ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING",
                "ROWS BETWEEN 1 FOLLOWING AND 2 FOLLOWING",
            ]);
            let e = gen_expr(ctx, scope, &[], ctes, ExprTy::Int4, 1, 0);
            (
                format!("avg({e}) OVER ({part}ORDER BY {full_order} {frame})"),
                ExprTy::Numeric,
            )
        }
        _ if allow_row_dependent => {
            let fn_name = if ctx.rng.gen_bool() { "min" } else { "max" };
            let e = gen_expr(ctx, scope, &[], ctes, ExprTy::Int4, 1, 0);
            (
                format!(
                    "{fn_name}({e}) OVER ({part}ORDER BY {full_order} ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
                ),
                ExprTy::Int4,
            )
        }
        _ => {
            let fn_name = if ctx.rng.gen_bool() { "min" } else { "max" };
            let e = gen_expr(ctx, scope, &[], ctes, ExprTy::Int4, 1, 0);
            (
                format!(
                    "{fn_name}({e}) OVER ({part}ORDER BY {ord_col} {dir} {nulls} RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
                ),
                ExprTy::Int4,
            )
        }
    }
}

/// Generate a typed `VALUES (...) AS qk(a, n, s)` table factor and its qualified `Scope`.
fn gen_values_factor(ctx: &mut GenCtx) -> (String, Scope) {
    let alias = ctx.fresh_alias();
    let n_rows = 1 + ctx.rng.gen_range(3);
    let mut rows = Vec::with_capacity(n_rows);
    for row_idx in 0..n_rows {
        let v_int = gen_lit(&mut ctx.rng, ctx.mode, ExprTy::Int4);
        let v_num = gen_lit(&mut ctx.rng, ctx.mode, ExprTy::Numeric);
        let v_txt = gen_lit(&mut ctx.rng, ctx.mode, ExprTy::Text);
        if row_idx == 0 {
            rows.push(format!(
                "(CAST({v_int} AS INT), CAST({v_num} AS NUMERIC), CAST({v_txt} AS TEXT))"
            ));
        } else {
            rows.push(format!("({v_int}, {v_num}, {v_txt})"));
        }
    }
    let scope = Scope {
        cols: vec![
            (format!("{alias}.a"), ExprTy::Int4),
            (format!("{alias}.n"), ExprTy::Numeric),
            (format!("{alias}.s"), ExprTy::Text),
        ],
    };
    (
        format!("(VALUES {}) AS {alias}(a, n, s)", rows.join(", ")),
        scope,
    )
}

/// Generate a single `FROM` table factor: base table (`t1`/`t2`), `VALUES`, in-scope CTE, or
/// recursively generated derived table `(<gen_plan>) AS qk`.
fn gen_from_source(
    ctx: &mut GenCtx,
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    if !ctes.is_empty() && ctx.rng.gen_range(3) == 0 {
        let idx = ctx.rng.gen_range(ctes.len());
        if let Some(cte) = ctes.get(idx) {
            let alias = ctx.fresh_alias();
            return (
                format!("{} AS {alias}", cte.name),
                cte.output.qualify(&alias),
            );
        }
    }
    if depth > 0 && ctx.rng.gen_range(3) != 0 {
        let (sub_sql, sub_out) = gen_plan(ctx, &[], ctes, depth - 1, subq_depth.min(1));
        let alias = ctx.fresh_alias();
        return (format!("({sub_sql}) AS {alias}"), sub_out.qualify(&alias));
    }
    match ctx.rng.gen_range(5) {
        0..=1 => {
            let alias = ctx.fresh_alias();
            (format!("t1 AS {alias}"), Scope::t1(&alias))
        }
        2..=3 => {
            let alias = ctx.fresh_alias();
            (format!("t2 AS {alias}"), Scope::t2(&alias))
        }
        _ => gen_values_factor(ctx),
    }
}

/// Project 3..4 typed expressions from `scope` with unique aliases `c0`, `c1`, ...
fn gen_projection_list(
    ctx: &mut GenCtx,
    scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    expr_depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let n_cols = 3 + ctx.rng.gen_range(2);
    let mut items = Vec::with_capacity(n_cols);
    let mut out_cols = Vec::with_capacity(n_cols);
    for i in 0..n_cols {
        let ty = match i {
            0 => ExprTy::Int4,
            1 => ExprTy::Text,
            _ => {
                let idx = ctx.rng.gen_range(ExprTy::ALL.len());
                ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Numeric)
            }
        };
        let e = gen_expr(ctx, scope, outer_scopes, ctes, ty, expr_depth, subq_depth);
        let col_name = format!("c{i}");
        items.push(format!("{e} AS {col_name}"));
        out_cols.push((col_name, ty));
    }
    (items.join(", "), Scope { cols: out_cols })
}

/// Leaf or single-source `SELECT [DISTINCT] <projs> FROM <source> [WHERE ...]`.
fn gen_filter_project_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, depth, subq_depth);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, subq_depth);
    let distinct = if ctx.rng.gen_range(5) == 0 {
        "DISTINCT "
    } else {
        ""
    };
    let expr_depth = 1 + ctx.rng.gen_range(2);
    let (projs, out_scope) =
        gen_projection_list(ctx, &from_scope, outer_scopes, ctes, expr_depth, subq_depth);
    (
        format!("SELECT {distinct}{projs} FROM {from_sql}{wh}"),
        out_scope,
    )
}

/// Recursive `Join` (`INNER`, `LEFT`, `RIGHT`, `FULL` with equi-join `ON`, or `CROSS`) joining two
/// recursively generated `FROM` sources (derived tables, CTEs, `VALUES`, or base tables).
fn gen_join_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let (left_sql, left_scope) = gen_from_source(ctx, ctes, child_depth, 0);
    let (right_sql, right_scope) = gen_from_source(ctx, ctes, child_depth, 0);
    let combined = left_scope.concat(&right_scope);

    let join_sql = match (
        ctx.rng.gen_range(5),
        left_scope.pick_equijoin_pair(&right_scope, &mut ctx.rng),
    ) {
        (4, _) | (_, None) => format!("{left_sql} CROSS JOIN {right_sql}"),
        (kind_idx, Some((l_col, r_col))) => {
            let kind = match kind_idx {
                0 => "INNER JOIN",
                1 => "LEFT JOIN",
                2 => "RIGHT JOIN",
                _ => "FULL JOIN",
            };
            let on_pred = if kind == "FULL JOIN" || ctx.rng.gen_bool() {
                format!("{l_col} = {r_col}")
            } else {
                let extra = gen_expr(ctx, &combined, &[], ctes, ExprTy::Bool, 1, 0);
                format!("({l_col} = {r_col} AND {extra})")
            };
            format!("{left_sql} {kind} {right_sql} ON {on_pred}")
        }
    };

    let wh = gen_correlated_where(ctx, &combined, outer_scopes, ctes, subq_depth);
    let (projs, out_scope) = gen_projection_list(ctx, &combined, outer_scopes, ctes, 1, subq_depth);
    (format!("SELECT {projs} FROM {join_sql}{wh}"), out_scope)
}

/// Build a `HAVING` clause referencing aggregates, group keys, and enclosing `outer_scopes`.
fn gen_having(
    ctx: &mut GenCtx,
    from_scope: &Scope,
    key_scope: &Scope,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    subq_depth: usize,
) -> String {
    match ctx.rng.gen_range(5) {
        0 => String::new(),
        1 => " HAVING count(*) >= 1".to_owned(),
        2 => {
            let (agg, agg_ty) = gen_agg(ctx, from_scope, ctes, 1);
            let rhs = gen_expr(ctx, key_scope, outer_scopes, ctes, agg_ty, 1, 0);
            let cmp = ctx.rng.pick(&["=", "<>", "<", "<=", ">", ">="]);
            format!(" HAVING ({agg} {cmp} {rhs})")
        }
        3 if subq_depth > 0 => {
            let sub = gen_bool_subquery(ctx, key_scope, outer_scopes, ctes, subq_depth - 1);
            format!(" HAVING {sub}")
        }
        _ => {
            let pred = gen_expr(
                ctx,
                key_scope,
                outer_scopes,
                ctes,
                ExprTy::Bool,
                1,
                subq_depth,
            );
            format!(" HAVING {pred}")
        }
    }
}

struct GroupingParts {
    key_cols: Vec<(String, ExprTy)>,
    group_clause: String,
    select_items: Vec<String>,
    out_cols: Vec<(String, ExprTy)>,
}

fn build_grouping_clause(
    rng: &mut Rng,
    k1: &(String, ExprTy),
    k2: Option<&(String, ExprTy)>,
) -> GroupingParts {
    let mode = if k2.is_some() {
        rng.gen_range(4)
    } else {
        rng.gen_range(2)
    };
    let (k1_col, k1_ty) = k1;
    let (key_cols, group_clause, select_items, out_cols) = match (mode, k2) {
        (1, _) => (
            vec![(k1_col.clone(), *k1_ty)],
            format!("GROUP BY ROLLUP({k1_col})"),
            vec![
                format!("{k1_col} AS c0"),
                format!("GROUPING({k1_col}) AS c1"),
            ],
            vec![("c0".to_owned(), *k1_ty), ("c1".to_owned(), ExprTy::Int4)],
        ),
        (2, Some((k2_col, k2_ty))) => (
            vec![(k1_col.clone(), *k1_ty), (k2_col.clone(), *k2_ty)],
            format!("GROUP BY CUBE({k1_col}, {k2_col})"),
            vec![
                format!("{k1_col} AS c0"),
                format!("{k2_col} AS c1"),
                format!("GROUPING({k1_col}, {k2_col}) AS c2"),
            ],
            vec![
                ("c0".to_owned(), *k1_ty),
                ("c1".to_owned(), *k2_ty),
                ("c2".to_owned(), ExprTy::Int4),
            ],
        ),
        (3, Some((k2_col, k2_ty))) => (
            vec![(k1_col.clone(), *k1_ty), (k2_col.clone(), *k2_ty)],
            format!("GROUP BY GROUPING SETS (({k1_col}), ({k2_col}), ())"),
            vec![
                format!("{k1_col} AS c0"),
                format!("{k2_col} AS c1"),
                format!("GROUPING({k1_col}, {k2_col}) AS c2"),
            ],
            vec![
                ("c0".to_owned(), *k1_ty),
                ("c1".to_owned(), *k2_ty),
                ("c2".to_owned(), ExprTy::Int4),
            ],
        ),
        _ => (
            vec![(k1_col.clone(), *k1_ty)],
            format!("GROUP BY {k1_col}"),
            vec![format!("{k1_col} AS c0")],
            vec![("c0".to_owned(), *k1_ty)],
        ),
    };
    GroupingParts {
        key_cols,
        group_clause,
        select_items,
        out_cols,
    }
}

/// Recursive `GROUP BY` / `ROLLUP` / `CUBE` / `GROUPING SETS` + `HAVING` over a child source.
fn gen_group_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, child_depth, 0);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, subq_depth);
    let (agg1, agg1_ty) = gen_agg(ctx, &from_scope, ctes, 1);
    let (agg2, agg2_ty) = gen_agg(ctx, &from_scope, ctes, 1);

    let k1 = from_scope.pick_canonical(&mut ctx.rng);
    let k2 = k1.as_ref().and_then(|(c1, _)| {
        let others: Vec<(String, ExprTy)> = from_scope
            .cols
            .iter()
            .filter(|(c, ty)| c != c1 && ty.is_canonical_order())
            .cloned()
            .collect();
        let idx = ctx.rng.gen_range(others.len());
        others.get(idx).cloned()
    });

    if k1.is_none() || ctx.rng.gen_range(5) == 0 {
        let empty_keys = Scope { cols: Vec::new() };
        let having = gen_having(
            ctx,
            &from_scope,
            &empty_keys,
            outer_scopes,
            ctes,
            subq_depth,
        );
        let out = Scope {
            cols: vec![("c0".into(), agg1_ty), ("c1".into(), agg2_ty)],
        };
        return (
            format!("SELECT {agg1} AS c0, {agg2} AS c1 FROM {from_sql}{wh}{having}"),
            out,
        );
    }

    let Some(ref k1_pair) = k1 else {
        return (
            format!("SELECT {agg1} AS c0 FROM {from_sql}{wh}"),
            Scope {
                cols: vec![("c0".into(), agg1_ty)],
            },
        );
    };

    let mut parts = build_grouping_clause(&mut ctx.rng, k1_pair, k2.as_ref());

    let idx1 = parts.out_cols.len();
    parts.select_items.push(format!("{agg1} AS c{idx1}"));
    parts.out_cols.push((format!("c{idx1}"), agg1_ty));
    let idx2 = parts.out_cols.len();
    parts.select_items.push(format!("{agg2} AS c{idx2}"));
    parts.out_cols.push((format!("c{idx2}"), agg2_ty));

    let key_scope = Scope {
        cols: parts.key_cols,
    };
    let having = gen_having(ctx, &from_scope, &key_scope, outer_scopes, ctes, subq_depth);
    (
        format!(
            "SELECT {} FROM {from_sql}{wh} {}{having}",
            parts.select_items.join(", "),
            parts.group_clause
        ),
        Scope {
            cols: parts.out_cols,
        },
    )
}

/// Recursive `Window` plan: either over a recursively generated child source or directly over a
/// `GROUP BY` aggregate in the same `SELECT`.
fn gen_window_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, child_depth, 0);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, subq_depth);

    // Flavor B: Window directly over GROUP BY aggregates (unique group key => 100% deterministic).
    if ctx.rng.gen_range(3) == 0
        && let Some((k_col, k_ty)) = from_scope.pick_canonical(&mut ctx.rng)
    {
        let e_num = gen_expr(ctx, &from_scope, &[], ctes, ExprTy::Numeric, 1, 0);
        let sql = format!(
            "SELECT {k_col} AS c0, sum({e_num}) AS c1, \
             sum(sum({e_num})) OVER (ORDER BY {k_col} ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS c2, \
             dense_rank() OVER (ORDER BY count(*) DESC) AS c3 \
             FROM {from_sql}{wh} GROUP BY {k_col}"
        );
        let out = Scope {
            cols: vec![
                ("c0".into(), k_ty),
                ("c1".into(), ExprTy::Numeric),
                ("c2".into(), ExprTy::Numeric),
                ("c3".into(), ExprTy::Int8),
            ],
        };
        return (sql, out);
    }

    // Flavor A: Window over recursive child source. Project up to 2 canonical columns so that
    // putting all projected columns in the window ORDER BY tie-breaker keeps ROWS/row_number()
    // 100% deterministic.
    let canonical_cols: Vec<(String, ExprTy)> = from_scope
        .cols
        .iter()
        .filter(|(_, ty)| ty.is_canonical_order())
        .take(2)
        .cloned()
        .collect();
    let tie_cols: Vec<String> = canonical_cols.iter().map(|(c, _)| c.clone()).collect();
    let canonical_scope = Scope {
        cols: canonical_cols.clone(),
    };
    let allow_row_dep = !tie_cols.is_empty();
    let win_scope = if allow_row_dep {
        &canonical_scope
    } else {
        &from_scope
    };
    let (wf1, wf1_ty) = gen_window_fn(ctx, win_scope, ctes, &tie_cols, allow_row_dep);
    let (wf2, wf2_ty) = gen_window_fn(ctx, win_scope, ctes, &tie_cols, false);

    let mut select_items = Vec::new();
    let mut out_cols = Vec::new();
    for (i, (c, ty)) in canonical_cols.iter().enumerate() {
        select_items.push(format!("{c} AS c{i}"));
        out_cols.push((format!("c{i}"), *ty));
    }
    let w1_idx = out_cols.len();
    select_items.push(format!("{wf1} AS c{w1_idx}"));
    out_cols.push((format!("c{w1_idx}"), wf1_ty));
    let w2_idx = out_cols.len();
    select_items.push(format!("{wf2} AS c{w2_idx}"));
    out_cols.push((format!("c{w2_idx}"), wf2_ty));

    (
        format!("SELECT {} FROM {from_sql}{wh}", select_items.join(", ")),
        Scope { cols: out_cols },
    )
}

/// Generate a recursive plan aligned to the 3-column `(c0: INT, c1: NUMERIC, c2: TEXT)` schema.
///
/// When `canonical_numeric` is `true`, wraps `c1` in `round(..., 2)` so equal `NUMERIC` values
/// share a single display scale (avoiding PostgreSQL `HashSetOp` build-side scale nondeterminism).
fn gen_aligned_triple_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
    canonical_numeric: bool,
) -> String {
    let (from_sql, from_scope) = gen_from_source(ctx, ctes, depth, 0);
    let wh = gen_correlated_where(ctx, &from_scope, outer_scopes, ctes, subq_depth);
    let e0 = gen_expr(ctx, &from_scope, outer_scopes, ctes, ExprTy::Int4, 1, 0);
    let e1 = if canonical_numeric {
        if ctx.is_error_free() {
            let i8_expr = gen_expr(ctx, &from_scope, outer_scopes, ctes, ExprTy::Int8, 1, 0);
            format!("CAST({i8_expr} AS NUMERIC)")
        } else {
            let e1_raw = gen_expr(ctx, &from_scope, outer_scopes, ctes, ExprTy::Numeric, 1, 0);
            format!("round({e1_raw}, 2)")
        }
    } else {
        gen_expr(ctx, &from_scope, outer_scopes, ctes, ExprTy::Numeric, 1, 0)
    };
    let e2 = gen_expr(ctx, &from_scope, outer_scopes, ctes, ExprTy::Text, 1, 0);
    format!("SELECT {e0} AS c0, {e1} AS c1, {e2} AS c2 FROM {from_sql}{wh}")
}

/// Recursive `SetOp` (`UNION`/`INTERSECT`/`EXCEPT` with `ALL` or `DISTINCT`) over 2 or 3 branches.
fn gen_setop_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let op1 = ctx.rng.pick(&[
        "UNION ALL",
        "UNION",
        "INTERSECT",
        "INTERSECT ALL",
        "EXCEPT",
        "EXCEPT ALL",
    ]);
    let has_third = ctx.rng.gen_bool();
    let op2 = if has_third {
        ctx.rng.pick(&["UNION ALL", "UNION", "EXCEPT", "INTERSECT"])
    } else {
        ""
    };
    let canonical_num = op1 != "UNION ALL" || (has_third && op2 != "UNION ALL");
    let left = gen_aligned_triple_plan(
        ctx,
        outer_scopes,
        ctes,
        child_depth,
        subq_depth,
        canonical_num,
    );
    let right = gen_aligned_triple_plan(ctx, outer_scopes, ctes, child_depth, 0, canonical_num);
    let sql = if has_third {
        let third = gen_aligned_triple_plan(ctx, outer_scopes, ctes, 0, 0, canonical_num);
        format!("(({left}) {op1} ({right})) {op2} ({third})")
    } else {
        format!("({left}) {op1} ({right})")
    };
    let out = Scope {
        cols: vec![
            ("c0".into(), ExprTy::Int4),
            ("c1".into(), ExprTy::Numeric),
            ("c2".into(), ExprTy::Text),
        ],
    };
    (sql, out)
}

/// Recursive `WITH` plan defining 1–2 non-recursive CTEs feeding a recursively generated main plan.
fn gen_with_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let mut local_ctes = ctes.to_vec();
    let n_ctes = 1 + ctx.rng.gen_range(2);
    let mut defs = Vec::with_capacity(n_ctes);
    for _ in 0..n_ctes {
        let name = ctx.fresh_cte();
        let (cte_sql, cte_out) = gen_plan(ctx, &[], &local_ctes, child_depth, subq_depth.min(1));
        defs.push(format!("{name} AS ({cte_sql})"));
        local_ctes.push(CteDef {
            name,
            output: cte_out,
        });
    }
    let (body_sql, body_out) = gen_plan_body(
        ctx,
        outer_scopes,
        &local_ctes,
        child_depth,
        subq_depth,
        false,
    );
    (format!("WITH {} {body_sql}", defs.join(", ")), body_out)
}

/// Recursive `LATERAL` dependent join (`INNER JOIN LATERAL` or `LEFT JOIN LATERAL`) where the
/// right-hand derived table correlates with the left-hand `FROM` source (plus any enclosing
/// `outer_scopes`).
fn gen_lateral_join_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    let child_depth = depth.saturating_sub(1);
    let (left_sql, left_scope) = gen_from_source(ctx, ctes, child_depth, 0);
    let lateral_outer = push_scope(outer_scopes, &left_scope);
    let (right_plan_sql, right_out) = gen_plan(
        ctx,
        &lateral_outer,
        ctes,
        child_depth,
        subq_depth.saturating_sub(1),
    );
    let right_alias = ctx.fresh_alias();
    let right_scope = right_out.qualify(&right_alias);
    let combined = left_scope.concat(&right_scope);

    let kind = if ctx.rng.gen_bool() {
        "INNER JOIN LATERAL"
    } else {
        "LEFT JOIN LATERAL"
    };
    let on_pred = if ctx.rng.gen_range(3) == 0 {
        "TRUE".to_owned()
    } else if let Some((l_col, r_col)) = left_scope.pick_equijoin_pair(&right_scope, &mut ctx.rng) {
        if ctx.rng.gen_bool() {
            format!("{l_col} = {r_col}")
        } else {
            let extra = gen_expr(ctx, &combined, &[], ctes, ExprTy::Bool, 1, 0);
            format!("({l_col} = {r_col} AND {extra})")
        }
    } else {
        gen_expr(ctx, &combined, &[], ctes, ExprTy::Bool, 1, 0)
    };

    let wh = gen_correlated_where(ctx, &combined, outer_scopes, ctes, subq_depth);
    let (projs, out_scope) = gen_projection_list(ctx, &combined, outer_scopes, ctes, 1, subq_depth);
    (
        format!(
            "SELECT {projs} FROM {left_sql} {kind} ({right_plan_sql}) AS {right_alias} ON {on_pred}{wh}"
        ),
        out_scope,
    )
}

/// True recursive relational plan generator with `k`-level correlated scope threading.
///
/// Returns `(sql, output_scope)` where `output_scope` lists the unique unqualified output column
/// names and their exact PostgreSQL types.
fn gen_plan(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
) -> (String, Scope) {
    gen_plan_body(ctx, outer_scopes, ctes, depth, subq_depth, true)
}

fn gen_plan_body(
    ctx: &mut GenCtx,
    outer_scopes: &[Scope],
    ctes: &[CteDef],
    depth: usize,
    subq_depth: usize,
    allow_with: bool,
) -> (String, Scope) {
    if depth == 0 {
        return gen_filter_project_plan(ctx, outer_scopes, ctes, 0, subq_depth);
    }
    let choice = ctx.rng.gen_range(if allow_with { 8 } else { 7 });
    match choice {
        0 => gen_filter_project_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        1 => gen_join_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        2 => gen_group_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        3 if !ctx.is_error_free() => gen_window_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        4 => gen_setop_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        5 => gen_lateral_join_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        6 if allow_with => gen_with_plan(ctx, outer_scopes, ctes, depth, subq_depth),
        _ => {
            // Double-nested derived table with outer filter / distinct.
            let (inner_sql, inner_out) =
                gen_plan(ctx, &[], ctes, depth - 1, subq_depth.saturating_sub(1));
            let alias = ctx.fresh_alias();
            let qual = inner_out.qualify(&alias);
            let wh = gen_correlated_where(ctx, &qual, outer_scopes, ctes, subq_depth);
            let distinct = if ctx.rng.gen_bool() { "DISTINCT " } else { "" };
            let (projs, out) = gen_projection_list(ctx, &qual, outer_scopes, ctes, 1, subq_depth);
            (
                format!("SELECT {distinct}{projs} FROM ({inner_sql}) AS {alias}{wh}"),
                out,
            )
        }
    }
}

/// Optionally wrap a generated plan with outer `DISTINCT`, `ORDER BY` (including unprojected
/// expressions), `LIMIT`, and `OFFSET`. Returns `(sql, ordered)` where `ordered = true` only when
/// the outer `ORDER BY` is 100% deterministic across all projected columns.
fn maybe_wrap_order_limit(ctx: &mut GenCtx, plan_sql: String, plan_out: &Scope) -> (String, bool) {
    if ctx.rng.gen_range(4) != 0 {
        return (plan_sql, false);
    }
    let alias = ctx.fresh_alias();
    let qual = plan_out.qualify(&alias);
    let canonical: Vec<(String, ExprTy)> = qual
        .cols
        .iter()
        .filter(|(_, ty)| ty.is_canonical_order())
        .cloned()
        .collect();
    if canonical.is_empty() {
        return (plan_sql, false);
    }

    let dir = if ctx.rng.gen_bool() { "ASC" } else { "DESC" };
    let nulls = if ctx.rng.gen_bool() {
        "NULLS FIRST"
    } else {
        "NULLS LAST"
    };
    let distinct = if ctx.rng.gen_bool() { "DISTINCT " } else { "" };

    // Project a subset of canonical columns; if there's an unprojected canonical column or TEXT
    // column, use an unprojected expression as the primary ORDER BY key!
    let proj_count = 1 + ctx.rng.gen_range(canonical.len().min(3));
    let projected: Vec<(String, ExprTy)> = canonical.iter().take(proj_count).cloned().collect();
    let proj_sql: Vec<String> = projected.iter().map(|(c, _)| c.clone()).collect();

    let mut order_keys = Vec::new();
    if let Some((unproj_col, unproj_ty)) = canonical.get(proj_count) {
        if *unproj_ty == ExprTy::Text {
            order_keys.push(format!("upper({unproj_col}) {dir} {nulls}"));
        } else {
            order_keys.push(format!("{unproj_col} {dir} {nulls}"));
        }
    } else if let Some((first_c, first_ty)) = projected.first()
        && *first_ty == ExprTy::Text
    {
        order_keys.push(format!("upper({first_c}) {dir} {nulls}"));
    }

    // Break all remaining ties using every projected column so LIMIT/OFFSET and ordered comparison
    // are 100% deterministic.
    for (c, _) in &projected {
        order_keys.push(format!("{c} ASC {nulls}"));
    }

    let limit_clause = if ctx.rng.gen_bool() {
        let limit = 1 + ctx.rng.gen_range(5);
        let offset = ctx.rng.gen_range(2);
        format!(" LIMIT {limit} OFFSET {offset}")
    } else {
        String::new()
    };

    // Note: SQL forbids ORDER BY on an unprojected column when DISTINCT is present!
    let (distinct_kw, order_sql) = if distinct.is_empty() {
        ("", order_keys.join(", "))
    } else {
        let mut dist_keys: Vec<String> = projected
            .iter()
            .enumerate()
            .map(|(i, (c, _))| {
                if i == 0 {
                    format!("{c} {dir} {nulls}")
                } else {
                    format!("{c} ASC {nulls}")
                }
            })
            .collect();
        if dist_keys.is_empty() {
            dist_keys.push(format!("1 {dir} {nulls}"));
        }
        (distinct, dist_keys.join(", "))
    };

    (
        format!(
            "SELECT {distinct_kw}{} FROM ({plan_sql}) AS {alias} ORDER BY {order_sql}{limit_clause}",
            proj_sql.join(", ")
        ),
        true,
    )
}

/// Generate a recursive multi-stage relational query and whether its output order is deterministic.
fn gen_query(ctx: &mut GenCtx) -> (String, bool) {
    let plan_depth = 1 + ctx.rng.gen_range(3); // 1..=3
    let subq_depth = if ctx.rng.gen_range(3) == 0 { 3 } else { 2 };
    let (sql, out_scope) = gen_plan(ctx, &[], &[], plan_depth, subq_depth);
    maybe_wrap_order_limit(ctx, sql, &out_scope)
}

/// Generate `count` deterministic recursive differential test cases from `seed`.
pub(super) fn generate_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    generate_cases(seed, count, GenMode::All)
}

/// Generate `count` deterministic adversarial `Plan.errorFree == true` test cases from `seed`.
pub(super) fn generate_error_free_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    generate_cases(seed, count, GenMode::ErrorFree)
}

/// Build an error-prone `INT` expression over alias `a` for chaos falsification.
fn gen_chaos_int_expr(ctx: &mut GenCtx, a: &str) -> String {
    match ctx.rng.gen_range(5) {
        0 => format!("(1 / {a}.a)"),
        1 => format!("({a}.a / 0)"),
        2 => format!("(2147483647 + {a}.a)"),
        3 => format!("COALESCE({a}.a, 0)"),
        _ => format!("{a}.a"),
    }
}

/// Build a `BOOLEAN` predicate over alias `a` mixing safe, tautological, and error-prone forms
/// (including division by zero, `INT4` overflow, and multi-row scalar subqueries).
fn gen_chaos_pred(ctx: &mut GenCtx, a: &str) -> String {
    match ctx.rng.gen_range(8) {
        0 => format!("({a}.a > 0)"),
        1 => format!("({a}.flag IS NOT NULL)"),
        2 => format!("((1 / {a}.a) = 1)"),
        3 => format!("(({a}.a / 0) = 0)"),
        4 => format!("((2147483647 + {a}.a) > 0)"),
        5 => {
            let sub = ctx.fresh_alias();
            format!("((SELECT {sub}.b FROM t2 AS {sub}) > CAST(0 AS BIGINT))")
        }
        6 => format!("({a}.a IS NULL OR {a}.flag)"),
        _ => format!("({a}.s = 'a' AND {a}.a <> 0)"),
    }
}

/// Targeted Family 0: self-set-ops (`UNION`, `INTERSECT`, `EXCEPT`, `EXCEPT ALL`) over
/// deterministic safe, error-bearing, nondeterministic (`LIMIT`), and recursive branches.
fn gen_chaos_self_setop(ctx: &mut GenCtx) -> String {
    let op = ctx
        .rng
        .pick(&["UNION", "INTERSECT", "EXCEPT", "EXCEPT ALL"]);
    let branch = match ctx.rng.gen_range(4) {
        0 => {
            let a = ctx.fresh_alias();
            let p = if ctx.rng.gen_bool() {
                format!("{a}.a IS NOT NULL")
            } else {
                format!("{a}.flag")
            };
            format!("SELECT {a}.a, {a}.s FROM t1 AS {a} WHERE {p}")
        }
        1 => {
            let a = ctx.fresh_alias();
            let e = gen_chaos_int_expr(ctx, &a);
            format!("SELECT {a}.a, {e} AS c1 FROM t1 AS {a} WHERE (2147483647 + {a}.a) <> 0")
        }
        2 => {
            let a = ctx.fresh_alias();
            let lim = 1 + ctx.rng.gen_range(3);
            format!("SELECT {a}.a, {a}.b FROM t1 AS {a} LIMIT {lim}")
        }
        _ => {
            let (q, _) = gen_plan(ctx, &[], &[], 1, 1);
            q
        }
    };
    format!("({branch}) {op} ({branch})")
}

/// Targeted Family 1: right-nested inner joins (`joinAssocLeft`) with safe and error-bearing
/// join conditions and optional outer filter.
fn gen_chaos_right_nested_join(ctx: &mut GenCtx) -> String {
    let a0 = ctx.fresh_alias();
    let a1 = ctx.fresh_alias();
    let a2 = ctx.fresh_alias();
    let c_inner = match ctx.rng.gen_range(4) {
        0 => format!("{a1}.a = {a2}.a"),
        1 => format!("({a1}.a = {a2}.a) AND ((1 / {a2}.a) > 0)"),
        2 => format!("(2147483647 + {a1}.a) > {a2}.a"),
        _ => format!("({a1}.s = {a2}.s) OR {a2}.flag"),
    };
    let c_outer = match ctx.rng.gen_range(4) {
        0 => format!("{a0}.a = {a1}.a"),
        1 => format!("{a0}.a = {a2}.a"),
        2 => format!("({a0}.a = {a1}.a) AND (({a0}.a / 0) = 0)"),
        _ => format!("({a0}.b = {a1}.b) OR ((1 / {a0}.a) = 1)"),
    };
    let wh = if ctx.rng.gen_bool() {
        let p = gen_chaos_pred(ctx, &a0);
        format!(" WHERE {p}")
    } else {
        String::new()
    };
    format!(
        "SELECT {a0}.a, {a1}.b, {a2}.s FROM t1 AS {a0} \
         INNER JOIN (t2 AS {a1} INNER JOIN t1 AS {a2} ON {c_inner}) ON {c_outer}{wh}"
    )
}

/// Targeted Family 2: stacked filters over derived tables (`filterMerge`, `filterComm`,
/// `filterPushProject`) with safe and error-bearing predicates.
fn gen_chaos_stacked_filter(ctx: &mut GenCtx) -> String {
    let a0 = ctx.fresh_alias();
    let a1 = ctx.fresh_alias();
    let p1 = gen_chaos_pred(ctx, &a0);
    let p2 = gen_chaos_pred(ctx, &a1);
    if ctx.rng.gen_bool() {
        format!("SELECT * FROM (SELECT * FROM t1 AS {a0} WHERE {p1}) AS {a1} WHERE {p2}")
    } else {
        format!(
            "SELECT {a1}.a, {a1}.b FROM \
             (SELECT {a0}.a, {a0}.b, {a0}.s, {a0}.flag FROM t1 AS {a0} WHERE {p1}) AS {a1} \
             WHERE {p2}"
        )
    }
}

/// Targeted Family 3: idempotent, tautological, and error-bearing Boolean/conditional/COALESCE
/// expressions (`andSelf`, `orSelf`, `iteSelf`, `coalesceSelf`, `coalesceNotNull`,
/// `isNullNotNull`, `notNot`, `notAnd`) inside `SELECT`, `WHERE`, and `JOIN`.
fn gen_chaos_expr_shapes(ctx: &mut GenCtx) -> String {
    let a = ctx.fresh_alias();
    let p1 = gen_chaos_pred(ctx, &a);
    let p2 = gen_chaos_pred(ctx, &a);
    let e1 = gen_chaos_int_expr(ctx, &a);
    let e2 = gen_chaos_int_expr(ctx, &a);
    let sub = ctx.fresh_alias();
    let sub_expr = format!("(SELECT {sub}.b FROM t2 AS {sub})");

    let proj_items = [
        format!("({p1} AND {p1}) AS c0"),
        format!("({p2} OR {p2}) AS c1"),
        format!("(CASE WHEN {p1} THEN {e1} ELSE {e1} END) AS c2"),
        format!("COALESCE({e1}, {e1}) AS c3"),
        format!("COALESCE(1, {e2}) AS c4"),
        format!("(COALESCE({e1}, 0) IS NULL) AS c5"),
        format!("(NOT (NOT ({p1}))) AS c6"),
        format!("(NOT ({p1} AND {p2})) AS c7"),
        format!("COALESCE(CAST(1 AS BIGINT), {sub_expr}) AS c8"),
    ];
    let wh_pred = match ctx.rng.gen_range(6) {
        0 => format!("({p1} AND {p1})"),
        1 => format!("({p1} OR {p1})"),
        2 => format!("(CASE WHEN {p2} THEN {p1} ELSE {p1} END)"),
        3 => format!("COALESCE(TRUE, {p1})"),
        4 => format!("(NOT (NOT ({p1}))) AND (NOT ({p1} AND {p2}))"),
        _ => format!("((COALESCE({e1}, 1) IS NULL) OR ({p1} AND {p2}))"),
    };
    if ctx.rng.gen_range(3) == 0 {
        let a2 = ctx.fresh_alias();
        let jcond = format!(
            "({a}.a = {a2}.a) AND (CASE WHEN {p2} THEN ({a}.a = {a2}.a) ELSE ({a}.a = {a2}.a) END)"
        );
        format!(
            "SELECT {} FROM t1 AS {a} INNER JOIN t2 AS {a2} ON {jcond} WHERE {wh_pred}",
            proj_items.join(", ")
        )
    } else {
        format!(
            "SELECT {} FROM t1 AS {a} WHERE {wh_pred}",
            proj_items.join(", ")
        )
    }
}

/// Targeted Family 4: `INNER JOIN LATERAL` and `LEFT JOIN LATERAL` mixing uncorrelated
/// (triggers `depJoin_to_join`) and correlated right-hand derived tables, with safe and
/// error-bearing `SMALLINT`, `FLOAT4`, and `TIME` expressions.
fn gen_chaos_lateral(ctx: &mut GenCtx) -> String {
    let a0 = ctx.fresh_alias();
    let a1 = ctx.fresh_alias();
    let lat = ctx.fresh_alias();
    let kind = if ctx.rng.gen_bool() {
        "INNER JOIN LATERAL"
    } else {
        "LEFT JOIN LATERAL"
    };
    let inner_wh = match ctx.rng.gen_range(4) {
        0 => format!(" WHERE {a1}.i2 = {a0}.i2"),
        1 => format!(" WHERE {a1}.tm >= {a0}.tm AND (1 / {a1}.a) <> 0"),
        2 => format!(" WHERE {a1}.f4 IS NOT NULL"),
        _ => format!(" WHERE ({a1}.i2 + CAST(1 AS SMALLINT)) = {a0}.i2"),
    };
    let on_pred = match ctx.rng.gen_range(3) {
        0 => "TRUE".to_owned(),
        1 => format!("{a0}.tm <= {lat}.tm"),
        _ => format!("({a0}.a = {lat}.a) AND ({lat}.f4 IS NOT NULL OR {a0}.flag)"),
    };
    format!(
        "SELECT {a0}.a, {a0}.i2, {a0}.f4, {a0}.tm, {lat}.i2 AS l_i2, {lat}.f4 AS l_f4, {lat}.tm AS l_tm \
         FROM t1 AS {a0} {kind} \
         (SELECT {a1}.a, {a1}.i2, ({a1}.f4 + {a1}.f4) AS f4, ({a1}.tm + {a1}.iv) AS tm \
          FROM t2 AS {a1}{inner_wh}) AS {lat} ON {on_pred}"
    )
}

/// Build the `t1`/`t2` DDL and seeded `INSERT` setup statements for one generated case.
fn build_table_setup(ctx: &mut GenCtx, chaos: bool) -> Vec<String> {
    let ef = ctx.is_error_free();
    let num_pool = if ef { NUMERIC_EF_VALS } else { NUMERIC_VALS };
    let real_pool = if ef { REAL_EF_TABLE_VALS } else { REAL_VALS };
    let date_pool = if ef { DATE_EF_VALS } else { DATE_VALS };
    let ts_pool = if ef { TS_EF_VALS } else { TS_VALS };
    let iv_pool = if ef { IV_EF_VALS } else { IV_VALS };

    let mut setup = vec![
        "CREATE TABLE t1(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, c CHAR(4), flag BOOLEAN, d DATE, ts TIMESTAMP, iv INTERVAL, i2 SMALLINT, f4 FLOAT4, tm TIME)".to_owned(),
        "CREATE TABLE t2(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, d DATE, ts TIMESTAMP, iv INTERVAL, i2 SMALLINT, f4 FLOAT4, tm TIME)".to_owned(),
    ];
    let n1 = if chaos {
        if ctx.rng.gen_range(8) == 0 {
            0
        } else {
            2 + ctx.rng.gen_range(4)
        }
    } else if ef {
        1 + ctx.rng.gen_range(5)
    } else {
        ctx.rng.gen_range(6)
    };
    if n1 > 0 {
        let mut rows = Vec::with_capacity(n1);
        for _ in 0..n1 {
            rows.push(format!(
                "({}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                ctx.rng.pick(INT4_VALS),
                ctx.rng.pick(INT8_VALS),
                ctx.rng.pick(num_pool),
                ctx.rng.pick(real_pool),
                ctx.rng.pick(TEXT_VALS),
                ctx.rng.pick(BPCHAR_VALS),
                ctx.rng.pick(BOOL_VALS),
                ctx.rng.pick(date_pool),
                ctx.rng.pick(ts_pool),
                ctx.rng.pick(iv_pool),
                ctx.rng.pick(INT2_VALS),
                ctx.rng.pick(FLOAT4_TABLE_VALS),
                ctx.rng.pick(TIME_VALS),
            ));
        }
        setup.push(format!("INSERT INTO t1 VALUES {}", rows.join(", ")));
    }
    let n2 = if chaos {
        if ctx.rng.gen_range(8) == 0 {
            0
        } else {
            2 + ctx.rng.gen_range(4)
        }
    } else if ef {
        1 + ctx.rng.gen_range(4)
    } else {
        ctx.rng.gen_range(5)
    };
    if n2 > 0 {
        let mut rows = Vec::with_capacity(n2);
        for _ in 0..n2 {
            rows.push(format!(
                "({}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                ctx.rng.pick(INT4_VALS),
                ctx.rng.pick(INT8_VALS),
                ctx.rng.pick(num_pool),
                ctx.rng.pick(real_pool),
                ctx.rng.pick(TEXT_VALS),
                ctx.rng.pick(date_pool),
                ctx.rng.pick(ts_pool),
                ctx.rng.pick(iv_pool),
                ctx.rng.pick(INT2_VALS),
                ctx.rng.pick(FLOAT4_TABLE_VALS),
                ctx.rng.pick(TIME_VALS),
            ));
        }
        setup.push(format!("INSERT INTO t2 VALUES {}", rows.join(", ")));
    }
    setup
}

/// Generate `count` deterministic chaos falsification cases from `seed`: ~50% standard recursive
/// `GenMode::All` queries and ~50% targeted low/zero-coverage LHS shapes (self-set-ops,
/// right-nested inner joins, stacked filters, idempotent/tautological/erroring expressions, and
/// `LATERAL` dependent joins).
pub(super) fn generate_falsify_chaos_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut ctx = GenCtx::new(seed, GenMode::All);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let setup = build_table_setup(&mut ctx, true);
        let (query, ordered) = if i % 2 == 0 {
            gen_query(&mut ctx)
        } else {
            let q = match (i / 2) % 5 {
                0 => gen_chaos_self_setop(&mut ctx),
                1 => gen_chaos_right_nested_join(&mut ctx),
                2 => gen_chaos_stacked_filter(&mut ctx),
                3 => gen_chaos_expr_shapes(&mut ctx),
                _ => gen_chaos_lateral(&mut ctx),
            };
            (q, false)
        };
        out.push(DiffCase {
            name: format!("chaos_{seed}_{i}"),
            setup,
            query,
            ordered,
            expect_error_free: false,
            params: Vec::new(),
        });
    }
    out
}

fn generate_cases(seed: u64, count: usize, mode: GenMode) -> Vec<DiffCase> {
    let mut ctx = GenCtx::new(seed, mode);
    let ef = mode == GenMode::ErrorFree;
    let prefix = if ef { "ef_fuzz" } else { "fuzz" };

    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let setup = build_table_setup(&mut ctx, false);
        let (query, ordered) = gen_query(&mut ctx);
        out.push(DiffCase {
            name: format!("{prefix}_{seed}_{i}"),
            setup,
            query,
            ordered,
            expect_error_free: ef,
            params: Vec::new(),
        });
    }
    out
}

pub(super) fn case(name: &str, setup: &[&str], query: &str, ordered: bool) -> DiffCase {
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

pub(super) fn ef_case(name: &str, setup: &[&str], query: &str) -> DiffCase {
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
        case(
            "timestamptz_interval_calendar_and_cast_coalesce",
            &[
                "CREATE TABLE t(id INT, d DATE, tz TIMESTAMPTZ, iv INTERVAL)",
                "INSERT INTO t VALUES \
                 (1, DATE '2024-01-10', TIMESTAMPTZ '2024-01-31 12:00:00.5+00', INTERVAL '1 month' - INTERVAL '1 day' + INTERVAL '30 minutes'), \
                 (2, DATE '2020-02-29', TIMESTAMPTZ '2020-02-29 23:30:00+00', INTERVAL '1 year' + INTERVAL '1 hour'), \
                 (3, NULL, TIMESTAMPTZ '2024-03-01 00:00:00+00', INTERVAL '-1 month')",
            ],
            "SELECT id, tz + iv, tz - iv, d - NULL, CAST(COALESCE(NULL, '2024-01-01') AS DATE), \
             CAST('12:30:00.0000005' AS TIME), CAST('12:30:00.0000015' AS TIME) \
             FROM t ORDER BY id",
            true,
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
/// error from real PostgreSQL is reported as
/// [`super::postgres::MismatchKind::ErrorFreeSoundnessViolation`].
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
