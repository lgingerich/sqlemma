//! Recursive typed SQL expression and multi-stage plan generator for `conformance diff-pg`.
//!
//! Uses a deterministic xorshift64 PRNG (zero external dependencies) to generate arbitrary
//! nested expressions (depth 0..3) and composed relational plans (joins, CTEs, derived tables,
//! `GROUP BY`/`ROLLUP`/`CUBE`/`GROUPING SETS`/`HAVING`, window functions/frames, set operations,
//! correlated subqueries, `DISTINCT`, `ORDER BY`/`LIMIT`/`OFFSET`) over 10-type tables with
//! adversarial boundary values.

use super::DiffCase;

/// Deterministic xorshift64 PRNG (zero external crates).
pub(super) struct Rng(u64);

impl Rng {
    pub(super) fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    pub(super) fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    pub(super) fn gen_range(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        #[expect(clippy::cast_possible_truncation, reason = "modulo small slice length")]
        let idx = (self.next_u64() as usize) % n;
        idx
    }

    pub(super) fn pick<'a>(&mut self, items: &'a [&'a str]) -> &'a str {
        let idx = self.gen_range(items.len());
        items.get(idx).copied().unwrap_or("")
    }

    pub(super) fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Target SQL type for recursive typed expression generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExprTy {
    Int4,
    Int8,
    Numeric,
    Real,
    Text,
    Bpchar,
    Bool,
    Date,
    Timestamp,
    Interval,
}

impl ExprTy {
    const ALL: [Self; 10] = [
        Self::Int4,
        Self::Int8,
        Self::Numeric,
        Self::Real,
        Self::Text,
        Self::Bpchar,
        Self::Bool,
        Self::Date,
        Self::Timestamp,
        Self::Interval,
    ];

    const ORDERABLE: [Self; 9] = [
        Self::Int4,
        Self::Int8,
        Self::Numeric,
        Self::Real,
        Self::Text,
        Self::Bpchar,
        Self::Date,
        Self::Timestamp,
        Self::Interval,
    ];

    const fn sql_name(self) -> &'static str {
        match self {
            Self::Int4 => "INT",
            Self::Int8 => "BIGINT",
            Self::Numeric => "NUMERIC",
            Self::Real => "DOUBLE PRECISION",
            Self::Text => "TEXT",
            Self::Bpchar => "CHAR(4)",
            Self::Bool => "BOOLEAN",
            Self::Date => "DATE",
            Self::Timestamp => "TIMESTAMP",
            Self::Interval => "INTERVAL",
        }
    }
}

/// Available columns in the current `FROM` scope.
struct Scope {
    cols: Vec<(String, ExprTy)>,
    allow_subquery: bool,
}

impl Scope {
    fn table_t1(allow_subquery: bool) -> Self {
        Self {
            cols: vec![
                ("t1.a".into(), ExprTy::Int4),
                ("t1.b".into(), ExprTy::Int8),
                ("t1.n".into(), ExprTy::Numeric),
                ("t1.r".into(), ExprTy::Real),
                ("t1.s".into(), ExprTy::Text),
                ("t1.c".into(), ExprTy::Bpchar),
                ("t1.flag".into(), ExprTy::Bool),
                ("t1.d".into(), ExprTy::Date),
                ("t1.ts".into(), ExprTy::Timestamp),
                ("t1.iv".into(), ExprTy::Interval),
            ],
            allow_subquery,
        }
    }

    fn joined_t1_t2(allow_subquery: bool) -> Self {
        let mut s = Self::table_t1(allow_subquery);
        s.cols.extend([
            ("t2.a".into(), ExprTy::Int4),
            ("t2.b".into(), ExprTy::Int8),
            ("t2.n".into(), ExprTy::Numeric),
            ("t2.r".into(), ExprTy::Real),
            ("t2.s".into(), ExprTy::Text),
            ("t2.d".into(), ExprTy::Date),
            ("t2.ts".into(), ExprTy::Timestamp),
            ("t2.iv".into(), ExprTy::Interval),
        ]);
        s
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
}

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
const DATE_PARTS: &[&str] = &["YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY"];
const TS_PARTS: &[&str] = &[
    "YEAR", "MONTH", "DAY", "QUARTER", "DOW", "DOY", "HOUR", "MINUTE", "SECOND",
];

fn gen_lit(rng: &mut Rng, ty: ExprTy) -> String {
    let raw = match ty {
        ExprTy::Int4 => rng.pick(INT4_VALS),
        ExprTy::Int8 => rng.pick(INT8_VALS),
        ExprTy::Numeric => rng.pick(NUMERIC_VALS),
        ExprTy::Real => rng.pick(REAL_VALS),
        ExprTy::Text => rng.pick(TEXT_VALS),
        ExprTy::Bpchar => rng.pick(BPCHAR_VALS),
        ExprTy::Bool => rng.pick(BOOL_VALS),
        ExprTy::Date => rng.pick(DATE_VALS),
        ExprTy::Timestamp => rng.pick(TS_VALS),
        ExprTy::Interval => rng.pick(IV_VALS),
    };
    if raw == "NULL" {
        if ty == ExprTy::Bpchar {
            "CAST(NULL AS TEXT)".to_owned()
        } else {
            format!("CAST(NULL AS {})", ty.sql_name())
        }
    } else if ty == ExprTy::Real {
        format!("CAST({raw} AS DOUBLE PRECISION)")
    } else if ty == ExprTy::Int8 {
        format!("CAST({raw} AS BIGINT)")
    } else {
        raw.to_owned()
    }
}

fn gen_leaf(rng: &mut Rng, scope: &Scope, ty: ExprTy) -> String {
    if rng.gen_range(4) != 0
        && let Some(col) = scope.pick_col(rng, ty)
    {
        return col;
    }
    gen_lit(rng, ty)
}

fn gen_expr(rng: &mut Rng, scope: &Scope, ty: ExprTy, depth: usize) -> String {
    if depth == 0 || rng.gen_range(3) == 0 {
        return gen_leaf(rng, scope, ty);
    }
    let d = depth - 1;
    // Generic polymorphic combinators (COALESCE, NULLIF, CASE).
    match rng.gen_range(12) {
        0 if ty != ExprTy::Bpchar => {
            let a = gen_expr(rng, scope, ty, d);
            let b = gen_expr(rng, scope, ty, d);
            return format!("COALESCE({a}, {b})");
        }
        1 if ty != ExprTy::Bpchar => {
            let a = gen_expr(rng, scope, ty, d);
            let b = gen_expr(rng, scope, ty, d);
            return format!("NULLIF({a}, {b})");
        }
        2 if ty != ExprTy::Bpchar => {
            let cond = gen_expr(rng, scope, ExprTy::Bool, d);
            let t_branch = gen_expr(rng, scope, ty, d);
            let e_branch = gen_expr(rng, scope, ty, d);
            return format!("CASE WHEN {cond} THEN {t_branch} ELSE {e_branch} END");
        }
        _ => {}
    }

    match ty {
        ExprTy::Int4 => gen_int4(rng, scope, d),
        ExprTy::Int8 => gen_int8(rng, scope, d),
        ExprTy::Numeric => gen_numeric(rng, scope, d),
        ExprTy::Real => gen_real(rng, scope, d),
        ExprTy::Text => gen_text(rng, scope, d),
        ExprTy::Bpchar => gen_leaf(rng, scope, ExprTy::Bpchar),
        ExprTy::Bool => gen_bool(rng, scope, d),
        ExprTy::Date => gen_date(rng, scope, d),
        ExprTy::Timestamp => gen_timestamp(rng, scope, d),
        ExprTy::Interval => gen_interval(rng, scope, d),
    }
}

fn gen_int4(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(9) {
        0 => format!("(+({}))", gen_expr(rng, scope, ExprTy::Int4, d)),
        1 => format!("(-({}))", gen_expr(rng, scope, ExprTy::Int4, d)),
        2 => format!("abs({})", gen_expr(rng, scope, ExprTy::Int4, d)),
        3..=4 => {
            let op = rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(rng, scope, ExprTy::Int4, d);
            let b = gen_expr(rng, scope, ExprTy::Int4, d);
            format!("({a} {op} {b})")
        }
        5 => {
            let src = match rng.gen_range(3) {
                0 => gen_expr(rng, scope, ExprTy::Int8, d),
                1 => gen_expr(rng, scope, ExprTy::Numeric, d),
                _ => gen_expr(rng, scope, ExprTy::Real, d),
            };
            format!("CAST({src} AS INT)")
        }
        6 => {
            let a = gen_expr(rng, scope, ExprTy::Date, d);
            let b = gen_expr(rng, scope, ExprTy::Date, d);
            format!("({a} - {b})")
        }
        7 if scope.allow_subquery => match rng.gen_range(3) {
            0 => "(SELECT max(t2.a) FROM t2 WHERE t2.s = t1.s)".to_owned(),
            1 => "(SELECT min(t2.a) FROM t2 WHERE t2.a >= t1.a AND EXISTS (SELECT 1 FROM t1 AS t3 WHERE t3.s = t2.s))".to_owned(),
            _ => "(SELECT max(t2.a) FROM t2 WHERE t2.s = t1.s AND t2.a IN (SELECT t3.a FROM t1 AS t3 WHERE t3.flag = t1.flag))".to_owned(),
        },
        _ => {
            let key = gen_expr(rng, scope, ExprTy::Int4, d);
            let a = gen_expr(rng, scope, ExprTy::Int4, d);
            let b = gen_expr(rng, scope, ExprTy::Int4, d);
            format!("CASE {key} WHEN 0 THEN {a} WHEN 1 THEN {b} ELSE -1 END")
        }
    }
}

fn gen_int8(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(6) {
        0 => format!("(+({}))", gen_expr(rng, scope, ExprTy::Int8, d)),
        1 => format!("(-({}))", gen_expr(rng, scope, ExprTy::Int8, d)),
        2 => format!("abs({})", gen_expr(rng, scope, ExprTy::Int8, d)),
        3..=4 => {
            let op = rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(rng, scope, ExprTy::Int8, d);
            let b = gen_expr(rng, scope, ExprTy::Int8, d);
            format!("({a} {op} {b})")
        }
        _ => {
            let src = match rng.gen_range(3) {
                0 => gen_expr(rng, scope, ExprTy::Int4, d),
                1 => gen_expr(rng, scope, ExprTy::Numeric, d),
                _ => gen_expr(rng, scope, ExprTy::Real, d),
            };
            format!("CAST({src} AS BIGINT)")
        }
    }
}

fn gen_numeric(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(10) {
        0 => format!("(+({}))", gen_expr(rng, scope, ExprTy::Numeric, d)),
        1 => format!("(-({}))", gen_expr(rng, scope, ExprTy::Numeric, d)),
        2 => format!("abs({})", gen_expr(rng, scope, ExprTy::Numeric, d)),
        3..=4 => {
            let op = rng.pick(&["+", "-", "*", "/", "%"]);
            let a = gen_expr(rng, scope, ExprTy::Numeric, d);
            let b = gen_expr(rng, scope, ExprTy::Numeric, d);
            format!("({a} {op} {b})")
        }
        5 => format!("round({})", gen_expr(rng, scope, ExprTy::Numeric, d)),
        6 => {
            let scale = rng.pick(&["-2", "-1", "0", "1", "2", "3"]);
            format!(
                "round({}, {scale})",
                gen_expr(rng, scope, ExprTy::Numeric, d)
            )
        }
        7 => format!(
            "CAST({} AS NUMERIC(9, 2))",
            gen_expr(rng, scope, ExprTy::Numeric, d)
        ),
        8 => {
            let src = match rng.gen_range(3) {
                0 => gen_expr(rng, scope, ExprTy::Int4, d),
                1 => gen_expr(rng, scope, ExprTy::Int8, d),
                _ => gen_expr(rng, scope, ExprTy::Real, d),
            };
            format!("CAST({src} AS NUMERIC)")
        }
        _ => {
            if rng.gen_bool() {
                let part = rng.pick(DATE_PARTS);
                format!(
                    "EXTRACT({part} FROM {})",
                    gen_expr(rng, scope, ExprTy::Date, d)
                )
            } else {
                let part = rng.pick(TS_PARTS);
                format!(
                    "EXTRACT({part} FROM {})",
                    gen_expr(rng, scope, ExprTy::Timestamp, d)
                )
            }
        }
    }
}

fn gen_real(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(7) {
        0 => format!("(+({}))", gen_expr(rng, scope, ExprTy::Real, d)),
        1 => format!("(-({}))", gen_expr(rng, scope, ExprTy::Real, d)),
        2 => format!("abs({})", gen_expr(rng, scope, ExprTy::Real, d)),
        3 => format!("round({})", gen_expr(rng, scope, ExprTy::Real, d)),
        4..=5 => {
            let op = rng.pick(&["+", "-", "*", "/"]);
            let a = gen_expr(rng, scope, ExprTy::Real, d);
            let b = gen_expr(rng, scope, ExprTy::Real, d);
            format!("({a} {op} {b})")
        }
        _ => {
            let src = match rng.gen_range(3) {
                0 => gen_expr(rng, scope, ExprTy::Int4, d),
                1 => gen_expr(rng, scope, ExprTy::Int8, d),
                _ => gen_expr(rng, scope, ExprTy::Numeric, d),
            };
            format!("CAST({src} AS DOUBLE PRECISION)")
        }
    }
}

fn gen_text(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(7) {
        0 => format!("upper({})", gen_expr(rng, scope, ExprTy::Text, d)),
        1 => format!("lower({})", gen_expr(rng, scope, ExprTy::Text, d)),
        2 => {
            let a = gen_expr(rng, scope, ExprTy::Text, d);
            let b = gen_expr(rng, scope, ExprTy::Text, d);
            format!("({a} || {b})")
        }
        3 => {
            let s = gen_expr(rng, scope, ExprTy::Text, d);
            let start = rng.pick(&["-5", "0", "1", "2", "10", "2147483647", "-2147483648"]);
            format!("substring({s} FROM {start})")
        }
        4 => {
            let s = gen_expr(rng, scope, ExprTy::Text, d);
            let start = rng.pick(&["-2", "0", "1", "2", "2147483647", "-2147483648"]);
            let len = rng.pick(&["0", "1", "2", "5", "2147483647"]);
            format!("substring({s} FROM {start} FOR {len})")
        }
        5 => format!("CAST({} AS TEXT)", gen_expr(rng, scope, ExprTy::Bpchar, d)),
        _ => {
            let a = gen_expr(rng, scope, ExprTy::Bpchar, d);
            let b = gen_expr(rng, scope, ExprTy::Text, d);
            format!("({a} || {b})")
        }
    }
}

fn gen_date(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(4) {
        0 => {
            let dt = gen_expr(rng, scope, ExprTy::Date, d);
            let delta = rng.pick(&["-365", "-1", "0", "1", "31"]);
            format!("({dt} + {delta})")
        }
        1 => {
            let dt = gen_expr(rng, scope, ExprTy::Date, d);
            let delta = rng.pick(&["-10", "0", "1", "29"]);
            format!("({dt} - {delta})")
        }
        2 => format!(
            "CAST({} AS DATE)",
            gen_expr(rng, scope, ExprTy::Timestamp, d)
        ),
        _ => "CAST('2024-02-29' AS DATE)".to_owned(),
    }
}

fn gen_timestamp(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(4) {
        0 => {
            let ts = gen_expr(rng, scope, ExprTy::Timestamp, d);
            let iv = gen_expr(rng, scope, ExprTy::Interval, d);
            format!("({ts} + {iv})")
        }
        1 => {
            let ts = gen_expr(rng, scope, ExprTy::Timestamp, d);
            let iv = gen_expr(rng, scope, ExprTy::Interval, d);
            format!("({ts} - {iv})")
        }
        2 => {
            let dt = gen_expr(rng, scope, ExprTy::Date, d);
            let iv = gen_expr(rng, scope, ExprTy::Interval, d);
            let op = if rng.gen_bool() { "+" } else { "-" };
            format!("({dt} {op} {iv})")
        }
        _ => format!(
            "CAST({} AS TIMESTAMP)",
            gen_expr(rng, scope, ExprTy::Date, d)
        ),
    }
}

fn gen_interval(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(3) {
        0 => format!("(-({}))", gen_expr(rng, scope, ExprTy::Interval, d)),
        1 => {
            let a = gen_expr(rng, scope, ExprTy::Interval, d);
            let b = gen_expr(rng, scope, ExprTy::Interval, d);
            format!("({a} + {b})")
        }
        _ => {
            let a = gen_expr(rng, scope, ExprTy::Interval, d);
            let b = gen_expr(rng, scope, ExprTy::Interval, d);
            format!("({a} - {b})")
        }
    }
}

fn gen_bool(rng: &mut Rng, scope: &Scope, d: usize) -> String {
    match rng.gen_range(12) {
        0 => format!("(NOT ({}))", gen_expr(rng, scope, ExprTy::Bool, d)),
        1 => {
            let op = if rng.gen_bool() { "AND" } else { "OR" };
            let a = gen_expr(rng, scope, ExprTy::Bool, d);
            let b = gen_expr(rng, scope, ExprTy::Bool, d);
            format!("({a} {op} {b})")
        }
        2..=4 => {
            let idx = rng.gen_range(ExprTy::ORDERABLE.len());
            let t = ExprTy::ORDERABLE.get(idx).copied().unwrap_or(ExprTy::Int4);
            let cmp = rng.pick(&["<", "<=", ">", ">=", "=", "<>"]);
            let a = gen_expr(rng, scope, t, d);
            let b = gen_expr(rng, scope, t, d);
            format!("({a} {cmp} {b})")
        }
        5 => {
            let idx = rng.gen_range(ExprTy::ALL.len());
            let t = ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Int4);
            let e = gen_expr(rng, scope, t, d);
            let kw = if rng.gen_bool() {
                "IS NULL"
            } else {
                "IS NOT NULL"
            };
            format!("({e} {kw})")
        }
        6 => {
            let idx = rng.gen_range(ExprTy::ALL.len());
            let t = ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Int4);
            let a = gen_expr(rng, scope, t, d);
            let b = gen_expr(rng, scope, t, d);
            let kw = if rng.gen_bool() {
                "IS DISTINCT FROM"
            } else {
                "IS NOT DISTINCT FROM"
            };
            format!("({a} {kw} {b})")
        }
        7 => {
            let a = gen_expr(rng, scope, ExprTy::Int4, d);
            let l = gen_expr(rng, scope, ExprTy::Int4, d);
            let h = gen_expr(rng, scope, ExprTy::Int4, d);
            let kw = if rng.gen_bool() {
                "BETWEEN"
            } else {
                "NOT BETWEEN"
            };
            format!("({a} {kw} {l} AND {h})")
        }
        8 => {
            let s = if rng.gen_bool() {
                gen_expr(rng, scope, ExprTy::Text, d)
            } else {
                gen_expr(rng, scope, ExprTy::Bpchar, d)
            };
            let pat = rng.pick(&["'a%'", "'%b%'", "'a_'", "'a!%'", "'%'", "'_'"]);
            match rng.gen_range(3) {
                0 => format!("({s} LIKE {pat})"),
                1 => format!("({s} NOT LIKE {pat})"),
                _ => format!("({s} LIKE {pat} ESCAPE '!')"),
            }
        }
        9 => {
            let a = gen_expr(rng, scope, ExprTy::Int4, d);
            let b = gen_expr(rng, scope, ExprTy::Int4, d);
            let kw = if rng.gen_bool() { "IN" } else { "NOT IN" };
            format!("({a} {kw} ({b}, 1, NULL))")
        }
        10 if scope.allow_subquery => match rng.gen_range(10) {
            0 => "EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a)".to_owned(),
            1 => "NOT EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s)".to_owned(),
            2 => "t1.a IN (SELECT t2.a FROM t2)".to_owned(),
            3 => "t1.a NOT IN (SELECT t2.a FROM t2)".to_owned(),
            4 => "t1.a < ANY (SELECT t2.a FROM t2)".to_owned(),
            5 => "t1.a >= ALL (SELECT t2.a FROM t2)".to_owned(),
            6 => "EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a AND EXISTS (SELECT 1 FROM t1 AS t3 WHERE t3.s = t2.s AND t3.b >= t1.b))".to_owned(),
            7 => "NOT EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s AND t2.a NOT IN (SELECT t3.a FROM t1 AS t3 WHERE t3.flag = t1.flag))".to_owned(),
            8 => "t1.a IN (SELECT t2.a FROM t2 WHERE t2.n >= (SELECT min(t3.n) FROM t1 AS t3 WHERE t3.s = t2.s))".to_owned(),
            _ => "t1.a < ANY (SELECT t2.a FROM t2 WHERE EXISTS (SELECT 1 FROM t1 AS t3 WHERE t3.a = t2.a AND t3.s = t1.s))".to_owned(),
        },
        _ => gen_leaf(rng, scope, ExprTy::Bool),
    }
}

fn gen_agg(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    let distinct = if rng.gen_range(4) == 0 {
        "DISTINCT "
    } else {
        ""
    };
    let filter = if rng.gen_range(4) == 0 {
        format!(" FILTER (WHERE {})", gen_expr(rng, scope, ExprTy::Bool, 1))
    } else {
        String::new()
    };
    let call = match rng.gen_range(16) {
        0 => "count(*)".to_owned(),
        1 => format!(
            "count({distinct}{})",
            gen_expr(rng, scope, ExprTy::Int4, depth)
        ),
        2 => format!(
            "sum({distinct}{})",
            gen_expr(rng, scope, ExprTy::Int4, depth)
        ),
        3 => format!(
            "sum({distinct}{})",
            gen_expr(rng, scope, ExprTy::Int8, depth)
        ),
        4 => format!(
            "sum({distinct}{})",
            gen_expr(rng, scope, ExprTy::Numeric, depth)
        ),
        5 => format!(
            "sum({distinct}{})",
            gen_expr(rng, scope, ExprTy::Real, depth)
        ),
        6 => format!(
            "avg({distinct}{})",
            gen_expr(rng, scope, ExprTy::Int4, depth)
        ),
        7 => format!(
            "avg({distinct}{})",
            gen_expr(rng, scope, ExprTy::Int8, depth)
        ),
        8 => format!(
            "avg({distinct}{})",
            gen_expr(rng, scope, ExprTy::Numeric, depth)
        ),
        9 => format!(
            "avg({distinct}{})",
            gen_expr(rng, scope, ExprTy::Real, depth)
        ),
        10 => {
            let idx = rng.gen_range(ExprTy::ORDERABLE.len());
            let t = ExprTy::ORDERABLE.get(idx).copied().unwrap_or(ExprTy::Int4);
            let fn_name = if rng.gen_bool() { "min" } else { "max" };
            format!("{fn_name}({distinct}{})", gen_expr(rng, scope, t, depth))
        }
        11 => {
            let fn_name = rng.pick(&["stddev_samp", "stddev_pop", "var_samp", "var_pop"]);
            format!("{fn_name}({})", gen_expr(rng, scope, ExprTy::Int4, depth))
        }
        12 => {
            let fn_name = rng.pick(&["stddev", "stddev_pop", "variance", "var_pop"]);
            format!("{fn_name}({})", gen_expr(rng, scope, ExprTy::Int8, depth))
        }
        13 => {
            let fn_name = rng.pick(&["stddev_samp", "stddev_pop", "var_samp", "var_pop"]);
            format!(
                "{fn_name}({})",
                gen_expr(rng, scope, ExprTy::Numeric, depth)
            )
        }
        14 => {
            let fn_name = rng.pick(&["stddev_samp", "stddev_pop", "var_samp", "var_pop"]);
            format!("{fn_name}({})", gen_expr(rng, scope, ExprTy::Real, depth))
        }
        _ => format!(
            "count({distinct}{})",
            gen_expr(rng, scope, ExprTy::Text, depth)
        ),
    };
    format!("{call}{filter}")
}

fn gen_window_fn(rng: &mut Rng, scope: &Scope) -> String {
    let dir = if rng.gen_bool() { "ASC" } else { "DESC" };
    let nulls = if rng.gen_bool() {
        "NULLS FIRST"
    } else {
        "NULLS LAST"
    };
    let part = if rng.gen_bool() {
        "PARTITION BY t1.s "
    } else {
        ""
    };
    match rng.gen_range(7) {
        0 => format!(
            "row_number() OVER ({part}ORDER BY t1.a {dir} {nulls}, t1.s ASC NULLS LAST, t1.b ASC NULLS LAST, t1.n ASC NULLS LAST)"
        ),
        1 => format!("rank() OVER ({part}ORDER BY t1.a {dir} {nulls})"),
        2 => format!("dense_rank() OVER ({part}ORDER BY t1.a {dir} {nulls})"),
        3 => {
            let frame = rng.pick(&[
                "ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW",
                "ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING",
                "ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING",
                "ROWS BETWEEN 1 FOLLOWING AND 2 FOLLOWING",
                "RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW",
                "RANGE BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING",
            ]);
            let e = gen_expr(rng, scope, ExprTy::Numeric, 1);
            let tie = if frame.starts_with("ROWS") {
                ", t1.s ASC NULLS LAST, t1.b ASC NULLS LAST, t1.n ASC NULLS LAST"
            } else {
                ""
            };
            format!("sum({e}) OVER ({part}ORDER BY t1.a {dir} {nulls}{tie} {frame})")
        }
        4 => {
            let e = gen_expr(rng, scope, ExprTy::Int4, 1);
            format!(
                "avg({e}) OVER ({part}ORDER BY t1.a {dir} {nulls}, t1.s ASC NULLS LAST, t1.b ASC NULLS LAST ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING)"
            )
        }
        5 => {
            let f = gen_expr(rng, scope, ExprTy::Bool, 1);
            format!(
                "count(t1.a) FILTER (WHERE {f}) OVER ({part}ORDER BY t1.a {dir} {nulls} ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)"
            )
        }
        _ => {
            let fn_name = if rng.gen_bool() { "min" } else { "max" };
            let e = gen_expr(rng, scope, ExprTy::Int4, 1);
            format!(
                "{fn_name}({e}) OVER ({part}ORDER BY t1.a {dir} {nulls}, t1.s ASC NULLS LAST, t1.b ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)"
            )
        }
    }
}

/// Generate one 3-column `(INT, NUMERIC, TEXT)` subquery/branch for set operations.
fn gen_setop_branch(rng: &mut Rng, use_t2: bool) -> String {
    let tbl = if use_t2 { "t2" } else { "t1" };
    let scope = if use_t2 {
        Scope {
            cols: vec![
                ("t2.a".into(), ExprTy::Int4),
                ("t2.b".into(), ExprTy::Int8),
                ("t2.n".into(), ExprTy::Numeric),
                ("t2.r".into(), ExprTy::Real),
                ("t2.s".into(), ExprTy::Text),
                ("t2.d".into(), ExprTy::Date),
                ("t2.ts".into(), ExprTy::Timestamp),
                ("t2.iv".into(), ExprTy::Interval),
            ],
            allow_subquery: false,
        }
    } else {
        Scope::table_t1(false)
    };
    let e1 = gen_expr(rng, &scope, ExprTy::Int4, 1);
    let e2 = gen_expr(rng, &scope, ExprTy::Numeric, 1);
    let e3 = gen_expr(rng, &scope, ExprTy::Text, 1);
    let wh = if rng.gen_bool() {
        format!(" WHERE {}", gen_expr(rng, &scope, ExprTy::Bool, 1))
    } else {
        String::new()
    };
    format!("SELECT {e1}, {e2}, {e3} FROM {tbl}{wh}")
}

fn gen_where(rng: &mut Rng, scope: &Scope, depth: usize) -> String {
    if rng.gen_bool() {
        format!(" WHERE {}", gen_expr(rng, scope, ExprTy::Bool, depth))
    } else {
        String::new()
    }
}

fn gen_select_query(rng: &mut Rng) -> String {
    let joined = rng.gen_bool();
    let scope = if joined {
        Scope::joined_t1_t2(true)
    } else {
        Scope::table_t1(true)
    };
    let from = if joined {
        let kind = rng.pick(&["INNER JOIN", "LEFT JOIN", "RIGHT JOIN", "FULL JOIN"]);
        let on_pred = if kind == "FULL JOIN" || rng.gen_bool() {
            "t1.a = t2.a".to_owned()
        } else {
            gen_expr(rng, &Scope::joined_t1_t2(false), ExprTy::Bool, 1)
        };
        format!("t1 {kind} t2 ON {on_pred}")
    } else {
        "t1".to_owned()
    };
    let distinct = if rng.gen_range(4) == 0 {
        "DISTINCT "
    } else {
        ""
    };
    let mut projs = Vec::with_capacity(4);
    for _ in 0..4 {
        let idx = rng.gen_range(ExprTy::ALL.len());
        let t = ExprTy::ALL.get(idx).copied().unwrap_or(ExprTy::Int4);
        let depth = 1 + rng.gen_range(3);
        projs.push(gen_expr(rng, &scope, t, depth));
    }
    let wh = gen_where(rng, &scope, 2);
    format!("SELECT {distinct}{} FROM {from}{wh}", projs.join(", "))
}

fn gen_group_query(rng: &mut Rng) -> String {
    let scope = Scope::table_t1(false);
    let agg1 = gen_agg(rng, &scope, 1);
    let agg2 = gen_agg(rng, &scope, 1);
    let wh = gen_where(rng, &scope, 1);
    let having = match rng.gen_range(6) {
        0 => "",
        1 => " HAVING count(*) >= 1",
        2 => " HAVING count(*) > (SELECT count(*) FROM t2 WHERE t2.s = t1.s)",
        3 => " HAVING EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s)",
        4 => " HAVING NOT EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s AND t2.a > 0)",
        _ => " HAVING t1.s IN (SELECT t2.s FROM t2)",
    };
    match rng.gen_range(4) {
        0 => format!(
            "SELECT t1.s, GROUPING(t1.s), {agg1}, {agg2} FROM t1{wh} GROUP BY ROLLUP(t1.s){having}"
        ),
        1 => format!(
            "SELECT t1.a, t1.s, GROUPING(t1.a, t1.s), {agg1} FROM t1{wh} GROUP BY CUBE(t1.a, t1.s){having}"
        ),
        2 => format!(
            "SELECT t1.a, t1.s, GROUPING(t1.a, t1.s), {agg1} FROM t1{wh} GROUP BY GROUPING SETS ((t1.a), (t1.s), ()){having}"
        ),
        _ => format!("SELECT t1.s, {agg1}, {agg2} FROM t1{wh} GROUP BY t1.s{having}"),
    }
}

fn gen_nested_cte_rollup_window(rng: &mut Rng) -> String {
    let scope = Scope::table_t1(false);
    let wh = gen_where(rng, &scope, 1);
    let e_n = gen_expr(rng, &scope, ExprTy::Numeric, 1);
    if rng.gen_bool() {
        format!(
            "WITH base AS (SELECT t1.a, t1.s, {e_n} AS n FROM t1{wh}), \
             grp AS (SELECT s, GROUPING(s) AS g, sum(n) AS sn, count(*) AS cnt FROM base GROUP BY ROLLUP(s)) \
             SELECT s, g, sn, cnt, \
             sum(sn) OVER (PARTITION BY g ORDER BY s ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), \
             rank() OVER (ORDER BY cnt DESC, s ASC NULLS LAST) \
             FROM grp"
        )
    } else {
        format!(
            "SELECT t1.s, sum(t1.n), \
             sum(sum(t1.n)) OVER (ORDER BY t1.s ASC NULLS LAST ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), \
             dense_rank() OVER (ORDER BY count(*) DESC) \
             FROM t1{wh} GROUP BY t1.s"
        )
    }
}

fn gen_nested_derived_join(rng: &mut Rng) -> String {
    let scope = Scope::table_t1(false);
    let wh = gen_where(rng, &scope, 1);
    match rng.gen_range(3) {
        0 => {
            let join = rng.pick(&["INNER JOIN", "LEFT JOIN", "RIGHT JOIN", "FULL JOIN"]);
            format!(
                "SELECT d1.s, d1.val, d2.cnt \
                 FROM (SELECT t1.s, sum(t1.a) AS val FROM t1{wh} GROUP BY t1.s) AS d1 \
                 {join} (SELECT t2.s, count(*) AS cnt FROM t2 GROUP BY t2.s) AS d2 \
                 ON d1.s = d2.s"
            )
        }
        1 => {
            let op = rng.pick(&["UNION", "UNION ALL", "INTERSECT", "EXCEPT"]);
            format!(
                "SELECT u.a, u.s, (SELECT count(*) FROM t2 WHERE t2.a = u.a) \
                 FROM (SELECT t1.a, t1.s FROM t1{wh} {op} SELECT t2.a, t2.s FROM t2) AS u"
            )
        }
        _ => {
            let e1 = gen_expr(rng, &scope, ExprTy::Numeric, 2);
            format!(
                "SELECT sub.a, sub.s, sub.x, (SELECT max(t2.a) FROM t2 WHERE t2.s = sub.s) \
                 FROM (SELECT t1.a, t1.s, {e1} AS x FROM t1{wh}) AS sub"
            )
        }
    }
}

fn gen_correlated_case_having(rng: &mut Rng) -> String {
    let scope = Scope::table_t1(true);
    let wh = gen_where(rng, &scope, 1);
    if rng.gen_bool() {
        format!(
            "SELECT t1.s, \
             CASE WHEN EXISTS (SELECT 1 FROM t2 WHERE t2.s = t1.s) \
                  THEN (SELECT max(t2.a) FROM t2 WHERE t2.s = t1.s) \
                  ELSE max(t1.a) END, \
             COALESCE((SELECT min(t2.n) FROM t2 WHERE t2.s = t1.s), sum(t1.n)) \
             FROM t1{wh} GROUP BY t1.s \
             HAVING count(*) >= (SELECT count(*) FROM t2 WHERE t2.s = t1.s)"
        )
    } else {
        format!(
            "SELECT t1.a, t1.s, \
             CASE WHEN EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a AND EXISTS (SELECT 1 FROM t1 AS t3 WHERE t3.s = t2.s)) \
                  THEN (SELECT max(t2.a) FROM t2 WHERE t2.a = t1.a) \
                  ELSE t1.a END \
             FROM t1{wh}"
        )
    }
}

fn gen_order_by_unprojected(rng: &mut Rng) -> (String, bool) {
    let scope = Scope::table_t1(false);
    let wh = gen_where(rng, &scope, 1);
    let limit = 1 + rng.gen_range(4);
    let offset = rng.gen_range(2);
    let nulls = if rng.gen_bool() {
        "NULLS FIRST"
    } else {
        "NULLS LAST"
    };
    let dir = if rng.gen_bool() { "ASC" } else { "DESC" };
    let q = if rng.gen_bool() {
        format!(
            "SELECT sub.s FROM (SELECT DISTINCT t1.a, t1.s FROM t1{wh}) AS sub \
             ORDER BY sub.a {dir} {nulls}, upper(sub.s) ASC {nulls}, sub.s ASC {nulls} \
             LIMIT {limit} OFFSET {offset}"
        )
    } else {
        format!(
            "SELECT sub.s FROM (SELECT DISTINCT t1.s FROM t1{wh}) AS sub \
             ORDER BY upper(sub.s) {dir} {nulls}, sub.s ASC {nulls} LIMIT {limit} OFFSET {offset}"
        )
    };
    (q, true)
}

/// Generate a multi-stage relational query and whether its output order is deterministic.
fn gen_query(rng: &mut Rng) -> (String, bool) {
    let scope = Scope::table_t1(false);
    match rng.gen_range(12) {
        0..=1 => (gen_select_query(rng), false),
        2 => (gen_group_query(rng), false),
        3 => {
            let agg1 = gen_agg(rng, &scope, 2);
            let agg2 = gen_agg(rng, &scope, 2);
            let wh = gen_where(rng, &scope, 1);
            (format!("SELECT {agg1}, {agg2} FROM t1{wh}"), false)
        }
        4 => {
            let wf1 = gen_window_fn(rng, &scope);
            let wf2 = gen_window_fn(rng, &scope);
            let wh = gen_where(rng, &scope, 1);
            (
                format!("SELECT t1.a, t1.s, {wf1}, {wf2} FROM t1{wh}"),
                false,
            )
        }
        5 => {
            let wh = gen_where(rng, &scope, 1);
            let agg = gen_agg(rng, &scope, 1);
            let e_n = gen_expr(rng, &scope, ExprTy::Numeric, 1);
            let q = format!(
                "WITH c1(a, b, n, r, s, c, flag, d, ts, iv) AS \
                 (SELECT t1.a, t1.b, {e_n}, t1.r, t1.s, t1.c, t1.flag, t1.d, t1.ts, t1.iv FROM t1{wh}), \
                 c2 AS (SELECT a, b, n, r, upper(s) AS s, c, flag, d, ts, iv FROM c1) \
                 SELECT t1.s, {agg} FROM c2 AS t1 GROUP BY t1.s"
            );
            (q, false)
        }
        6 => {
            let op1 = rng.pick(&[
                "UNION ALL",
                "UNION",
                "INTERSECT",
                "INTERSECT ALL",
                "EXCEPT",
                "EXCEPT ALL",
            ]);
            let left = gen_setop_branch(rng, false);
            let right = gen_setop_branch(rng, true);
            if rng.gen_bool() {
                let op2 = rng.pick(&["UNION ALL", "UNION", "EXCEPT", "INTERSECT"]);
                let third = gen_setop_branch(rng, false);
                (format!("({left} {op1} {right}) {op2} ({third})"), false)
            } else {
                (format!("{left} {op1} {right}"), false)
            }
        }
        7 => (gen_nested_derived_join(rng), false),
        8 => (gen_nested_cte_rollup_window(rng), false),
        9 => (gen_correlated_case_having(rng), false),
        10 => gen_order_by_unprojected(rng),
        _ => {
            let wh = gen_where(rng, &scope, 1);
            let limit = 1 + rng.gen_range(4);
            let offset = rng.gen_range(2);
            let nulls = if rng.gen_bool() {
                "NULLS FIRST"
            } else {
                "NULLS LAST"
            };
            let dir = if rng.gen_bool() { "ASC" } else { "DESC" };
            (
                format!(
                    "SELECT DISTINCT t1.a, t1.s FROM t1{wh} \
                     ORDER BY t1.a {dir} {nulls}, t1.s ASC {nulls} LIMIT {limit} OFFSET {offset}"
                ),
                true,
            )
        }
    }
}

/// Generate `count` deterministic recursive differential test cases from `seed`.
pub(super) fn generate_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let mut setup = vec![
            "CREATE TABLE t1(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, c CHAR(4), flag BOOLEAN, d DATE, ts TIMESTAMP, iv INTERVAL)".to_owned(),
            "CREATE TABLE t2(a INT, b BIGINT, n NUMERIC, r DOUBLE PRECISION, s TEXT, d DATE, ts TIMESTAMP, iv INTERVAL)".to_owned(),
        ];
        let n1 = rng.gen_range(6);
        if n1 > 0 {
            let mut rows = Vec::with_capacity(n1);
            for _ in 0..n1 {
                rows.push(format!(
                    "({}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                    rng.pick(INT4_VALS),
                    rng.pick(INT8_VALS),
                    rng.pick(NUMERIC_VALS),
                    rng.pick(REAL_VALS),
                    rng.pick(TEXT_VALS),
                    rng.pick(BPCHAR_VALS),
                    rng.pick(BOOL_VALS),
                    rng.pick(DATE_VALS),
                    rng.pick(TS_VALS),
                    rng.pick(IV_VALS),
                ));
            }
            setup.push(format!("INSERT INTO t1 VALUES {}", rows.join(", ")));
        }
        let n2 = rng.gen_range(5);
        if n2 > 0 {
            let mut rows = Vec::with_capacity(n2);
            for _ in 0..n2 {
                rows.push(format!(
                    "({}, {}, {}, {}, {}, {}, {}, {})",
                    rng.pick(INT4_VALS),
                    rng.pick(INT8_VALS),
                    rng.pick(NUMERIC_VALS),
                    rng.pick(REAL_VALS),
                    rng.pick(TEXT_VALS),
                    rng.pick(DATE_VALS),
                    rng.pick(TS_VALS),
                    rng.pick(IV_VALS),
                ));
            }
            setup.push(format!("INSERT INTO t2 VALUES {}", rows.join(", ")));
        }

        let (query, ordered) = gen_query(&mut rng);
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
