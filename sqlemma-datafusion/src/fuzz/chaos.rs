//! Adversarial `chaos` and strictly `error-free` SQL query generators for `DataFusion`
//! differential testing, optimizer bug hunting, and `Plan.errorFree` soundness verification.

use super::{DiffCase, Rng};

fn gen_cmp(rng: &mut Rng) -> &'static str {
    const OPS: &[&str] = &[
        "=",
        "<>",
        "<",
        "<=",
        ">",
        ">=",
        "IS DISTINCT FROM",
        "IS NOT DISTINCT FROM",
    ];
    rng.choose(OPS).copied().unwrap_or("=")
}

#[allow(clippy::too_many_lines)]
fn gen_chaos_query(rng: &mut Rng) -> String {
    match rng.gen_range(16) {
        // 0: NOT IN / IN with NULLs and subqueries
        0 => match rng.gen_range(4) {
            0 => "SELECT k, s FROM t_mixed WHERE k NOT IN (SELECT k FROM t_right)".to_owned(),
            1 => "SELECT k, s FROM t_mixed WHERE k IN (SELECT k FROM t_right WHERE v > 10)"
                .to_owned(),
            2 => {
                let op = if rng.gen_bool(1, 2) { "NOT IN" } else { "IN" };
                format!("SELECT k, s FROM t_mixed WHERE k {op} (1, 2, CAST(NULL AS INT))")
            }
            _ => "SELECT k, s FROM t_mixed WHERE k NOT IN (SELECT k FROM t_empty)".to_owned(),
        },
        // 1: EXISTS / NOT EXISTS (correlated and uncorrelated, with empty table and NULLs)
        1 => match rng.gen_range(4) {
            0 => "SELECT m.k, m.s FROM t_mixed m WHERE EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k AND r.v IS NOT NULL)".to_owned(),
            1 => "SELECT m.k, m.s FROM t_mixed m WHERE NOT EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)".to_owned(),
            2 => "SELECT m.k, m.s FROM t_mixed m WHERE NOT EXISTS (SELECT 1 FROM t_empty e WHERE e.k = m.k)".to_owned(),
            _ => "SELECT m.k, m.s FROM t_mixed m WHERE EXISTS (SELECT 1 FROM t_right r WHERE r.k IS NOT DISTINCT FROM m.k)".to_owned(),
        },
        // 2: Correlated scalar subqueries (COUNT(*), SUM, MAX over potentially unmatched groups!)
        2 => match rng.gen_range(4) {
            0 => "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k) AS cnt FROM t_mixed m".to_owned(),
            1 => "SELECT m.k, (SELECT SUM(r.v) FROM t_right r WHERE r.k = m.k) AS total FROM t_mixed m".to_owned(),
            2 => "SELECT m.k FROM t_mixed m WHERE (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k) = 0".to_owned(),
            _ => "SELECT m.k, COALESCE((SELECT MAX(r.v) FROM t_right r WHERE r.k = m.k), -1) AS mv FROM t_mixed m".to_owned(),
        },
        // 3: LEFT / RIGHT / FULL OUTER JOIN + WHERE on nullable/non-nullable cols, COALESCE, CASE
        3 => {
            let join_kw = match rng.gen_range(3) {
                0 => "LEFT JOIN",
                1 => "RIGHT JOIN",
                _ => "FULL OUTER JOIN",
            };
            let where_clause = match rng.gen_range(5) {
                0 => "COALESCE(r.v, 0) >= 0".to_owned(),
                1 => "r.v IS NULL OR m.k > 2".to_owned(),
                2 => "CASE WHEN r.v IS NULL THEN TRUE ELSE r.v > 15 END".to_owned(),
                3 => "m.k IS NOT NULL AND r.tag IS NULL".to_owned(),
                _ => "COALESCE(m.k, r.k) > 1".to_owned(),
            };
            format!(
                "SELECT m.k AS mk, r.k AS rk, COALESCE(r.v, -1) AS rv FROM t_mixed m {join_kw} t_right r ON m.k = r.k WHERE {where_clause}"
            )
        }
        // 4: Fallible expressions guarded by WHERE / CASE / COALESCE (div, mod, cast, abs)
        4 => match rng.gen_range(5) {
            0 => "SELECT i32, (i32 / i32) AS c1 FROM t_ints WHERE i32 <> 0".to_owned(),
            1 => "SELECT i32, (i32 % i32) AS c1 FROM t_ints WHERE i32 <> 0 AND i32 <> -1"
                .to_owned(),
            2 => "SELECT i8, CASE WHEN i8 <> -128 THEN ABS(i8) ELSE CAST(0 AS TINYINT) END AS c1 FROM t_ints".to_owned(),
            3 => "SELECT i64, CAST(i64 AS TINYINT) AS c1 FROM t_ints WHERE i64 >= -10 AND i64 <= 10".to_owned(),
            _ => "SELECT i32, COALESCE(CASE WHEN i32 <> 0 THEN 100 / i32 ELSE NULL END, -1) AS c1 FROM t_ints".to_owned(),
        },
        // 5: Fallible expressions inside HAVING, JOIN ON, and nested projections
        5 => match rng.gen_range(3) {
            0 => "SELECT k, SUM(v) AS sv FROM t_right WHERE k <> 0 GROUP BY k HAVING SUM(v) / k > 5".to_owned(),
            1 => "SELECT i32, (c1 + 1) AS c2 FROM (SELECT i32, (10 / i32) AS c1 FROM t_ints WHERE i32 <> 0) sub WHERE i32 > 0".to_owned(),
            _ => "SELECT m.k, r.v FROM t_mixed m INNER JOIN t_right r ON m.k = r.k AND (r.v / m.k) >= 5 WHERE m.k <> 0".to_owned(),
        },
        // 6: Float32 / Float64 (-0.0, +0.0, NaN, ±Inf) across JOIN, GROUP BY, DISTINCT, ORDER BY
        6 => match rng.gen_range(5) {
            0 => "SELECT a.id AS id1, b.id AS id2, a.f64 FROM t_floats a INNER JOIN t_floats b ON a.f64 = b.f64".to_owned(),
            1 => "SELECT f64, COUNT(*) AS cnt FROM t_floats GROUP BY f64".to_owned(),
            2 => "SELECT DISTINCT f32 FROM t_floats ORDER BY f32 DESC NULLS FIRST".to_owned(),
            3 => "SELECT f64 FROM t_floats UNION SELECT f64 FROM t_floats".to_owned(),
            _ => "SELECT f64 FROM t_floats INTERSECT SELECT f64 FROM t_floats WHERE id <= 8"
                .to_owned(),
        },
        // 7: Float arithmetic & comparisons with NaN / -0.0 / Inf in filters and CASE
        7 => {
            let cmp = gen_cmp(rng);
            match rng.gen_range(3) {
                0 => format!("SELECT id, f64 FROM t_floats WHERE (f64 {cmp} 0.0) OR (f64 {cmp} f64)"),
                1 => "SELECT id, CASE WHEN f64 = f64 THEN f64 + 0.0 ELSE -1.0 END AS c1 FROM t_floats".to_owned(),
                _ => format!("SELECT id, f32 FROM t_floats WHERE f32 {cmp} CAST(-0.0 AS FLOAT)"),
            }
        }
        // 8: Decimal128(10, 2) comparisons, arithmetic, and aggregates
        8 => match rng.gen_range(3) {
            0 => "SELECT b, SUM(d) AS sd, MIN(d) AS md, MAX(d) AS xd FROM t_mixed GROUP BY b"
                .to_owned(),
            1 => "SELECT k, d + CAST(1.50 AS DECIMAL(10, 2)) AS c1 FROM t_mixed WHERE d IS NOT NULL AND d >= CAST(0.00 AS DECIMAL(10, 2))".to_owned(),
            _ => "SELECT k, d FROM t_mixed WHERE d <> CAST(1.00 AS DECIMAL(10, 2)) ORDER BY d DESC NULLS LAST".to_owned(),
        },
        // 9: INTERSECT / EXCEPT / UNION (ALL and DISTINCT)
        9 => {
            let op = match rng.gen_range(6) {
                0 => "UNION",
                1 => "UNION ALL",
                2 => "INTERSECT",
                3 => "INTERSECT ALL",
                4 => "EXCEPT",
                _ => "EXCEPT ALL",
            };
            format!("SELECT k FROM t_mixed {op} SELECT k FROM t_right")
        }
        // 10: DISTINCT ON
        10 => match rng.gen_range(2) {
            0 => "SELECT DISTINCT ON (k) k, v FROM t_right ORDER BY k ASC NULLS LAST, v DESC NULLS LAST".to_owned(),
            _ => "SELECT DISTINCT ON (b) b, k, s FROM t_mixed ORDER BY b ASC NULLS FIRST, k ASC NULLS LAST".to_owned(),
        },
        // 11: WINDOW functions with outer WHERE / LIMIT
        11 => match rng.gen_range(4) {
            0 => "SELECT k, v, rn FROM (SELECT k, v, ROW_NUMBER() OVER (PARTITION BY k ORDER BY v ASC NULLS LAST) AS rn FROM t_right) w WHERE rn = 1".to_owned(),
            1 => "SELECT k, v, rk FROM (SELECT k, v, RANK() OVER (PARTITION BY k ORDER BY v DESC NULLS FIRST) AS rk FROM t_right) w WHERE rk <= 2 LIMIT 4".to_owned(),
            2 => "SELECT k, v, dr FROM (SELECT k, v, DENSE_RANK() OVER (ORDER BY k ASC NULLS LAST) AS dr FROM t_right) w WHERE k IS NOT NULL".to_owned(),
            _ => "SELECT k, v, s FROM (SELECT k, v, SUM(v) OVER (PARTITION BY k) AS s FROM t_right) w WHERE s > 15".to_owned(),
        },
        // 12: WITH CTEs (single-use, multi-use, nested)
        12 => match rng.gen_range(3) {
            0 => "WITH c AS (SELECT k, v FROM t_right WHERE v IS NOT NULL) SELECT c1.k, c1.v + c2.v AS s FROM c c1 INNER JOIN c c2 ON c1.k = c2.k".to_owned(),
            1 => "WITH c1 AS (SELECT k, b FROM t_mixed WHERE k IS NOT NULL), c2 AS (SELECT k FROM c1 WHERE b IS NOT FALSE) SELECT k FROM c2".to_owned(),
            _ => "WITH c AS (SELECT i32 FROM t_ints WHERE i32 <> 0) SELECT i32, i32 / i32 AS q FROM c".to_owned(),
        },
        // 13: LIMIT 0 / OFFSET / ORDER BY NULLS FIRST/LAST
        13 => {
            let lim = match rng.gen_range(3) {
                0 => 0,
                1 => 1,
                _ => 3,
            };
            let off = rng.gen_range(3);
            let dir = if rng.gen_bool(1, 2) { "ASC" } else { "DESC" };
            let nulls = if rng.gen_bool(1, 2) {
                "NULLS FIRST"
            } else {
                "NULLS LAST"
            };
            format!("SELECT k, v FROM t_right ORDER BY k {dir} {nulls}, v ASC NULLS LAST LIMIT {lim} OFFSET {off}")
        }
        // 14: Empty table interactions (joins, aggregates, subqueries)
        14 => match rng.gen_range(3) {
            0 => "SELECT COUNT(*) AS cnt, SUM(v) AS sv FROM t_empty".to_owned(),
            1 => "SELECT m.k, e.v FROM t_mixed m LEFT JOIN t_empty e ON m.k = e.k WHERE e.v IS NULL".to_owned(),
            _ => "SELECT k FROM t_mixed WHERE k > 1 UNION ALL SELECT k FROM t_empty WHERE k > 1"
                .to_owned(),
        },
        // 15: Multi-way boolean 3VL tautologies / contradictions & IS DISTINCT FROM
        _ => {
            let cmp = gen_cmp(rng);
            format!(
                "SELECT k, b FROM t_mixed WHERE (b OR NOT b) AND ((k {cmp} 2) OR k IS NULL)"
            )
        }
    }
}

/// Generate `count` adversarial SQL queries targeting known SQL / `DataFusion` optimizer
/// minefields (`NOT IN`/`NULL`, correlated `COUNT`, outer joins, fallible projections under
/// filters, IEEE-754 floats, `Decimal128`, set ops, `DISTINCT ON`, `WINDOW`, `WITH`, `LIMIT 0`).
pub fn generate_chaos_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        cases.push(DiffCase {
            name: format!("chaos_s{seed}_{idx}"),
            sql: gen_chaos_query(&mut rng),
        });
    }
    cases
}

fn gen_error_free_float_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_bool(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => match rng.gen_range(4) {
                0 => "0.0".to_owned(),
                1 => "-0.0".to_owned(),
                2 => "1.5".to_owned(),
                _ => "-2.0".to_owned(),
            },
            _ => "CAST(NULL AS DOUBLE)".to_owned(),
        };
    }
    let lhs = gen_error_free_float_expr(rng, col, depth - 1);
    let rhs = gen_error_free_float_expr(rng, col, depth - 1);
    match rng.gen_range(4) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_error_free_query(rng: &mut Rng) -> String {
    match rng.gen_range(10) {
        // 0: IEEE-754 float arithmetic (including / 0.0 — non-trapping in DataFusion!)
        0 => {
            let e1 = gen_error_free_float_expr(rng, "f64", 2);
            let cmp = gen_cmp(rng);
            format!("SELECT id, {e1} AS c1 FROM t_floats WHERE (f64 {cmp} 0.0) OR f64 IS NULL")
        }
        // 1: Float32 arithmetic & comparisons
        1 => {
            let cmp = gen_cmp(rng);
            format!(
                "SELECT id, (f32 / CAST(0.0 AS FLOAT)) AS c1, (f32 + CAST(1.0 AS FLOAT)) AS c2 FROM t_floats WHERE f32 {cmp} CAST(0.0 AS FLOAT)"
            )
        }
        // 2: CASE / COALESCE / NULLIF over floats and ints (all error-free)
        2 => match rng.gen_range(2) {
            0 => "SELECT id, CASE WHEN f64 > 0.0 THEN f64 / 0.0 ELSE COALESCE(f64, -1.0) END AS c1 FROM t_floats".to_owned(),
            _ => "SELECT k, COALESCE(NULLIF(k, 2), -1) AS c1, CASE WHEN b THEN k ELSE 0 END AS c2 FROM t_mixed".to_owned(),
        },
        // 3: Widening casts (guaranteed error-free)
        3 => match rng.gen_range(3) {
            0 => "SELECT CAST(i8 AS SMALLINT) AS c1, CAST(i16 AS INT) AS c2, CAST(i32 AS BIGINT) AS c3 FROM t_ints".to_owned(),
            1 => "SELECT CAST(u8 AS SMALLINT UNSIGNED) AS c1, CAST(u16 AS INT UNSIGNED) AS c2, CAST(u32 AS BIGINT UNSIGNED) AS c3 FROM t_ints".to_owned(),
            _ => "SELECT id, CAST(f32 AS DOUBLE) AS c1, CAST(id AS DOUBLE) AS c2 FROM t_floats".to_owned(),
        },
        // 4: String ops (UPPER / LOWER / ||)
        4 => {
            let cmp = gen_cmp(rng);
            format!(
                "SELECT k, UPPER(s) AS u, LOWER(s) AS l, (s || '_ok') AS c FROM t_mixed WHERE (s {cmp} 'beta') OR s IS NULL"
            )
        }
        // 5: COUNT / MIN / MAX aggregates
        5 => {
            let agg = match rng.gen_range(3) {
                0 => "COUNT(v)",
                1 => "MIN(v)",
                _ => "MAX(v)",
            };
            format!("SELECT k, {agg} AS a FROM t_right WHERE k IS NOT NULL OR v IS NULL GROUP BY k")
        }
        // 6: Joins (INNER / LEFT / FULL OUTER) with error-free predicates
        6 => {
            let join_kw = match rng.gen_range(3) {
                0 => "INNER JOIN",
                1 => "LEFT JOIN",
                _ => "FULL OUTER JOIN",
            };
            let cmp = gen_cmp(rng);
            format!(
                "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m {join_kw} t_right r ON m.k = r.k WHERE (r.v {cmp} 20) OR m.b IS NULL"
            )
        }
        // 7: DISTINCT on floats, strings, ints
        7 => match rng.gen_range(3) {
            0 => "SELECT DISTINCT f64 FROM t_floats WHERE f64 IS NOT DISTINCT FROM f64".to_owned(),
            1 => "SELECT DISTINCT s, b FROM t_mixed WHERE k IS NOT NULL OR b IS NULL".to_owned(),
            _ => "SELECT DISTINCT k, v FROM t_right WHERE v >= 10 OR v IS NULL".to_owned(),
        },
        // 8: UNION ALL + filter pushdown
        8 => "SELECT k FROM (SELECT k FROM t_mixed UNION ALL SELECT k FROM t_right) u WHERE k > 1 OR k IS NULL".to_owned(),
        // 9: ORDER BY + LIMIT + OFFSET with error-free columns
        _ => {
            let lim = 1 + rng.gen_range(4);
            let off = rng.gen_range(2);
            format!("SELECT id, f64 FROM t_floats ORDER BY f64 ASC NULLS LAST, id ASC LIMIT {lim} OFFSET {off}")
        }
    }
}

/// Generate `count` SQL queries designed to exercise `Plan.errorFree == true` soundness
/// aggressively (IEEE-754 float arithmetic, comparisons, `CASE`/`COALESCE`, `COUNT`/`MIN`/`MAX`,
/// `UPPER`/`LOWER`/`||`, widening casts, joins, `DISTINCT`).
pub fn generate_error_free_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        cases.push(DiffCase {
            name: format!("error_free_s{seed}_{idx}"),
            sql: gen_error_free_query(&mut rng),
        });
    }
    cases
}
