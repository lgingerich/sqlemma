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

/// Targeted adversarial probes designed to stress-test `DataFusion`'s trickiest logical and
/// physical optimizer rules (`CommonSubexprEliminate`, `SimplifyExpressions`,
/// `ScalarSubqueryToJoin`, `DecorrelatePredicateSubquery`, `EliminateOuterJoin`,
/// `PropagateEmptyRelation`, `PushDownFilter`, `SingleDistinctToGroupBy`, `PushDownLimit`,
/// `EliminateLimit`, `ProjectionPushdown`).
#[allow(clippy::too_many_lines)]
pub fn targeted_optimizer_bug_probes() -> Vec<DiffCase> {
    let specs: &[(&str, &str)] = &[
        // --- CommonSubexprEliminate (CSE) ---
        (
            "cse_case_guarded_div_same_branch",
            "SELECT CASE WHEN i32 <> 0 THEN (10 / i32) + (10 / i32) ELSE 0 END AS c1 FROM t_ints",
        ),
        (
            "cse_case_guarded_div_two_cols",
            "SELECT CASE WHEN i32 > 0 THEN 10 / i32 ELSE 0 END AS a, CASE WHEN i32 < 0 THEN 10 / i32 ELSE 0 END AS b FROM t_ints",
        ),
        (
            "cse_case_guarded_div_same_cond_two_cols",
            "SELECT CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END AS a, CASE WHEN i32 <> 0 THEN (10 / i32) + 1 ELSE 0 END AS b FROM t_ints",
        ),
        (
            "cse_case_guarded_div_in_when_and_then",
            "SELECT CASE WHEN i32 <> 0 AND (10 / i32) > 1 THEN 10 / i32 ELSE 0 END AS c1 FROM t_ints",
        ),
        (
            "cse_coalesce_two_guarded_cases",
            "SELECT COALESCE(CASE WHEN i32 <> 0 THEN 10 / i32 ELSE NULL END, CASE WHEN i32 > 1 THEN 10 / i32 ELSE 0 END) AS c1 FROM t_ints",
        ),
        (
            "cse_where_and_select_guarded_div",
            "SELECT CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END AS c1 FROM t_ints WHERE CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END >= 0",
        ),
        (
            "cse_int_min_div_neg1_two_cases",
            "SELECT CASE WHEN i32 <> -2147483648 THEN i32 / -1 ELSE 0 END AS a, CASE WHEN i32 > 0 THEN i32 / -1 ELSE 0 END AS b FROM t_ints",
        ),
        (
            "cse_guarded_narrowing_cast_two_cases",
            "SELECT CASE WHEN i64 >= -10 AND i64 <= 10 THEN CAST(i64 AS TINYINT) ELSE CAST(0 AS TINYINT) END AS a, CASE WHEN i64 = 1 THEN CAST(i64 AS TINYINT) ELSE CAST(0 AS TINYINT) END AS b FROM t_ints",
        ),
        (
            "cse_guarded_mod_two_cases",
            "SELECT CASE WHEN i32 > 0 THEN 10 % i32 ELSE 0 END AS a, CASE WHEN i32 < -1 THEN 10 % i32 ELSE 0 END AS b FROM t_ints",
        ),
        (
            "cse_short_circuit_and_or_div",
            "SELECT i32 FROM t_ints WHERE (i32 <> 0 AND 10 / i32 > 1) OR (i32 > 1 AND 10 / i32 < 5)",
        ),
        (
            "cse_short_circuit_or_and_div",
            "SELECT i32 FROM t_ints WHERE (i32 = 0 OR 10 / i32 > 1) AND (i32 = 0 OR 10 / i32 < 100)",
        ),
        (
            "cse_agg_guarded_div",
            "SELECT SUM(CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END) AS s, MAX(CASE WHEN i32 > 0 THEN 10 / i32 ELSE 0 END) AS m FROM t_ints",
        ),
        // --- SimplifyExpressions ---
        (
            "simp_nan_eq_nan_const",
            "SELECT CAST('NaN' AS DOUBLE) = CAST('NaN' AS DOUBLE) AS c1",
        ),
        (
            "simp_nan_ne_nan_const",
            "SELECT CAST('NaN' AS DOUBLE) <> CAST('NaN' AS DOUBLE) AS c1",
        ),
        (
            "simp_nan_lt_gt_const",
            "SELECT CAST('NaN' AS DOUBLE) < 1.0 AS a, CAST('NaN' AS DOUBLE) > 1.0 AS b, CAST('NaN' AS DOUBLE) <= CAST('NaN' AS DOUBLE) AS c FROM t_empty",
        ),
        (
            "simp_neg_zero_eq_pos_zero_const",
            "SELECT CAST('-0.0' AS DOUBLE) = CAST('0.0' AS DOUBLE) AS a, CAST('-0.0' AS DOUBLE) < CAST('0.0' AS DOUBLE) AS b",
        ),
        (
            "simp_nan_distinct_const",
            "SELECT CAST('NaN' AS DOUBLE) IS DISTINCT FROM CAST('NaN' AS DOUBLE) AS a, CAST('-0.0' AS DOUBLE) IS DISTINCT FROM CAST('0.0' AS DOUBLE) AS b",
        ),
        (
            "simp_col_eq_nan_literal",
            "SELECT id, f64 = CAST('NaN' AS DOUBLE) AS eq_nan, f64 <> CAST('NaN' AS DOUBLE) AS ne_nan FROM t_floats",
        ),
        (
            "simp_col_lt_gt_nan_literal",
            "SELECT id, f64 < CAST('NaN' AS DOUBLE) AS lt_nan, f64 > CAST('NaN' AS DOUBLE) AS gt_nan FROM t_floats",
        ),
        (
            "simp_float_tautology_le_or_gt",
            "SELECT id FROM t_floats WHERE f64 <= 1.0 OR f64 > 1.0",
        ),
        (
            "simp_float_not_le_and_not_gt",
            "SELECT id FROM t_floats WHERE NOT (f64 <= 1.0) AND NOT (f64 > 1.0)",
        ),
        (
            "simp_float_mul_zero",
            "SELECT id, f64 * 0.0 AS c1 FROM t_floats",
        ),
        (
            "simp_float_sub_self",
            "SELECT id, f64 - f64 AS c1 FROM t_floats",
        ),
        (
            "simp_float_div_self",
            "SELECT id, f64 / f64 AS c1 FROM t_floats",
        ),
        (
            "simp_coalesce_short_circuit_div0",
            "SELECT COALESCE(1, 1 / 0) AS c1",
        ),
        (
            "simp_case_false_div0",
            "SELECT CASE WHEN FALSE THEN 1 / 0 ELSE 1 END AS c1",
        ),
        (
            "simp_case_true_div0",
            "SELECT CASE WHEN TRUE THEN 1 ELSE 1 / 0 END AS c1",
        ),
        (
            "simp_case_col_eq_col_null_else_div0",
            "SELECT i32, CASE WHEN i32 = i32 THEN 1 ELSE 0 END AS c1 FROM t_ints",
        ),
        (
            "simp_null_3vl_and_not",
            "SELECT k, (b AND NOT b) AS c1, (b OR NOT b) AS c2 FROM t_mixed",
        ),
        (
            "simp_null_3vl_contradiction_is_null",
            "SELECT k FROM t_mixed WHERE (k = 1 AND k = 2) IS NULL",
        ),
        (
            "simp_null_3vl_contradiction_not",
            "SELECT k FROM t_mixed WHERE NOT (k = 1 AND k = 2)",
        ),
        (
            "simp_null_3vl_range_contradiction_is_null",
            "SELECT k FROM t_mixed WHERE (k > 5 AND k < 3) IS NULL",
        ),
        (
            "simp_null_3vl_range_contradiction_not",
            "SELECT k FROM t_mixed WHERE NOT (k > 5 AND k < 3)",
        ),
        (
            "simp_null_3vl_eq_or_ne_is_null",
            "SELECT k FROM t_mixed WHERE (k = 1 OR k <> 1) IS NULL",
        ),
        (
            "simp_null_3vl_eq_or_ne_expr",
            "SELECT k, (k = 1 OR k <> 1) AS c1, (k = 1 AND k = 2) AS c2 FROM t_mixed",
        ),
        (
            "simp_float_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 IN (CAST('NaN' AS DOUBLE), 1.0)",
        ),
        (
            "simp_float_not_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (CAST('NaN' AS DOUBLE), 1.0)",
        ),
        (
            "simp_float_between_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT BETWEEN 0.0 AND 1.0",
        ),
        (
            "simp_col_eq_null",
            "SELECT k FROM t_mixed WHERE k = NULL OR k IS NULL",
        ),
        // --- ScalarSubqueryToJoin / DecorrelatePredicateSubquery ---
        (
            "subq_corr_count_plus_one",
            "SELECT m.k, (SELECT COUNT(*) + 1 FROM t_right r WHERE r.k = m.k) AS cnt FROM t_mixed m",
        ),
        (
            "subq_corr_coalesce_sum",
            "SELECT m.k, (SELECT COALESCE(SUM(r.v), 0) FROM t_right r WHERE r.k = m.k) AS sv FROM t_mixed m",
        ),
        (
            "subq_corr_case_count",
            "SELECT m.k, (SELECT CASE WHEN COUNT(*) = 0 THEN -1 ELSE SUM(r.v) END FROM t_right r WHERE r.k = m.k) AS sv FROM t_mixed m",
        ),
        (
            "subq_corr_count_having_gt0",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k HAVING COUNT(*) > 0) AS cnt FROM t_mixed m",
        ),
        (
            "subq_corr_count_having_eq0",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k HAVING COUNT(*) = 0) AS cnt FROM t_mixed m",
        ),
        (
            "subq_corr_count_where_false",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k AND FALSE) AS cnt FROM t_mixed m",
        ),
        (
            "subq_corr_count_empty_table",
            "SELECT m.k, (SELECT COUNT(*) FROM t_empty r WHERE r.k = m.k) AS cnt FROM t_mixed m",
        ),
        (
            "subq_corr_sum_empty_table",
            "SELECT m.k, (SELECT SUM(r.v) FROM t_empty r WHERE r.k = m.k) AS sv FROM t_mixed m",
        ),
        (
            "subq_corr_where_coalesce_sum_eq0",
            "SELECT m.k FROM t_mixed m WHERE (SELECT COALESCE(SUM(r.v), 0) FROM t_right r WHERE r.k = m.k) = 0",
        ),
        (
            "subq_corr_count_distinct",
            "SELECT m.k, (SELECT COUNT(DISTINCT r.v) FROM t_right r WHERE r.k = m.k) AS cnt FROM t_mixed m",
        ),
        (
            "subq_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 IN (SELECT f64 FROM t_floats WHERE id >= 7)",
        ),
        (
            "subq_not_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (SELECT f64 FROM t_floats WHERE id = 8)",
        ),
        (
            "subq_not_in_neg_zero",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (SELECT f64 FROM t_floats WHERE id = 2)",
        ),
        (
            "subq_not_in_empty",
            "SELECT m.k FROM t_mixed m WHERE m.k NOT IN (SELECT e.k FROM t_empty e)",
        ),
        (
            "subq_not_in_nulls",
            "SELECT m.k FROM t_mixed m WHERE m.k NOT IN (SELECT r.k FROM t_right r)",
        ),
        // --- EliminateOuterJoin ---
        (
            "eoj_left_coalesce_eq",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE COALESCE(r.v, 1) = 1",
        ),
        (
            "eoj_left_case_is_null_true",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE CASE WHEN r.v IS NULL THEN TRUE ELSE r.v > 0 END",
        ),
        (
            "eoj_left_is_distinct_from",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE r.v IS DISTINCT FROM 10",
        ),
        (
            "eoj_left_is_not_true",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE (r.v = 10) IS NOT TRUE",
        ),
        (
            "eoj_full_coalesce_eq",
            "SELECT m.k, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE COALESCE(r.v, 1) = 1",
        ),
        (
            "eoj_full_is_distinct_from",
            "SELECT m.k, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE m.k IS DISTINCT FROM 1",
        ),
        // --- PropagateEmptyRelation ---
        (
            "per_count_star_empty",
            "SELECT COUNT(*) AS cnt, SUM(v) AS sv FROM t_empty",
        ),
        (
            "per_count_star_where_false",
            "SELECT COUNT(*) AS cnt, SUM(v) AS sv FROM t_right WHERE FALSE",
        ),
        (
            "per_coalesce_sum_where_false",
            "SELECT COALESCE(SUM(v), 0) AS sv FROM t_right WHERE FALSE",
        ),
        (
            "per_count_where_false_having_eq0",
            "SELECT COUNT(*) AS cnt FROM t_right WHERE FALSE HAVING COUNT(*) = 0",
        ),
        (
            "per_left_join_empty",
            "SELECT r.k, e.v FROM t_right r LEFT JOIN t_empty e ON r.k = e.k",
        ),
        (
            "per_left_join_where_false",
            "SELECT r.k, e.v FROM t_right r LEFT JOIN (SELECT k, v FROM t_right WHERE FALSE) e ON r.k = e.k",
        ),
        (
            "per_full_join_empty",
            "SELECT e.k, r.v FROM t_empty e FULL OUTER JOIN t_right r ON e.k = r.k",
        ),
        (
            "per_full_join_where_false",
            "SELECT e.k, r.v FROM (SELECT k, v FROM t_right WHERE FALSE) e FULL OUTER JOIN t_right r ON e.k = r.k",
        ),
        // --- PushDownFilter / PushDownLimit / EliminateLimit ---
        (
            "pdf_fallible_proj_under_where",
            "SELECT a, 10 / a AS d FROM (SELECT i32 AS a FROM t_ints) sub WHERE a <> 0",
        ),
        (
            "pdf_fallible_nested_where",
            "SELECT i32, d FROM (SELECT i32, 10 / i32 AS d FROM t_ints WHERE i32 <> 0) sub WHERE d > 0",
        ),
        (
            "pdf_nested_filter_order_swap",
            "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0",
        ),
        (
            "pdf_sort_fetch_filter_pushdown",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v DESC NULLS FIRST LIMIT 3) sub WHERE k = 2",
        ),
        (
            "pdf_distinct_on_filter_pushdown",
            "SELECT k, v FROM (SELECT DISTINCT ON (k) k, v FROM t_right ORDER BY k ASC NULLS LAST, v DESC NULLS LAST) sub WHERE v = 20",
        ),
        (
            "pdf_window_non_partition_where",
            "SELECT k, v, rn FROM (SELECT k, v, ROW_NUMBER() OVER (ORDER BY v ASC NULLS LAST) AS rn FROM t_right) w WHERE k = 2",
        ),
        (
            "pdf_window_unpartitioned_sum_where",
            "SELECT k, v, s FROM (SELECT k, v, SUM(v) OVER () AS s FROM t_right) w WHERE k = 2",
        ),
        (
            "pdf_limit_then_where",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v ASC NULLS LAST LIMIT 3) sub WHERE k = 2",
        ),
        (
            "pdf_union_distinct_where",
            "SELECT k FROM (SELECT k FROM t_mixed UNION SELECT k FROM t_right) u WHERE k > 2",
        ),
        (
            "pdf_except_where",
            "SELECT k FROM (SELECT k FROM t_mixed EXCEPT SELECT k FROM t_right) u WHERE k > 1",
        ),
        (
            "pdl_union_all_nested_limits",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 2) a UNION ALL SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v DESC NULLS FIRST LIMIT 2) b LIMIT 3",
        ),
        (
            "pdl_offset_gt_rows",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST LIMIT 5 OFFSET 100",
        ),
        (
            "pdl_limit_0_offset_2",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST LIMIT 0 OFFSET 2",
        ),
        (
            "pdl_nested_limit_offset",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 3 OFFSET 1) sub LIMIT 2 OFFSET 1",
        ),
        // --- SingleDistinctToGroupBy / Aggregate ---
        (
            "agg_count_distinct_f64",
            "SELECT COUNT(DISTINCT f64) AS c1 FROM t_floats",
        ),
        (
            "agg_group_count_distinct_f64_sum",
            "SELECT id % 2 AS g, COUNT(DISTINCT f64) AS cd, SUM(f64) AS s FROM t_floats GROUP BY id % 2",
        ),
        (
            "agg_min_max_floats_nan",
            "SELECT MIN(f64) AS mn64, MAX(f64) AS mx64, MIN(f32) AS mn32, MAX(f32) AS mx32 FROM t_floats",
        ),
        (
            "agg_count_distinct_empty",
            "SELECT COUNT(DISTINCT v) AS c1 FROM t_empty",
        ),
        (
            "agg_count_distinct_where_false",
            "SELECT COUNT(DISTINCT v) AS c1 FROM t_right WHERE FALSE",
        ),
        (
            "agg_group_having_limit0",
            "SELECT k, COUNT(DISTINCT v) AS c1 FROM t_right GROUP BY k HAVING COUNT(DISTINCT v) > 0 LIMIT 0",
        ),
        (
            "agg_dup_group_by_key",
            "SELECT k, SUM(v) AS sv FROM t_right GROUP BY k, k",
        ),
        (
            "agg_dup_distinct_cols",
            "SELECT DISTINCT k, k AS k2 FROM t_right",
        ),
        // --- TopKAggregation (physical LimitAggregation) ---
        (
            "topk_agg_max_desc_nulls_first",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2",
        ),
        (
            "topk_agg_max_desc_nulls_last",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS LAST LIMIT 2",
        ),
        (
            "topk_agg_min_asc_nulls_first",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS FIRST LIMIT 2",
        ),
        (
            "topk_agg_min_asc_nulls_last",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS LAST LIMIT 2",
        ),
        (
            "topk_agg_max_f64_desc_nulls_first",
            "SELECT id, MAX(f64) AS mf FROM t_floats GROUP BY id ORDER BY mf DESC NULLS FIRST LIMIT 3",
        ),
        (
            "topk_agg_min_f64_asc_nulls_first",
            "SELECT id, MIN(f64) AS mf FROM t_floats GROUP BY id ORDER BY mf ASC NULLS FIRST LIMIT 3",
        ),
        (
            "topk_agg_max_offset",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2 OFFSET 1",
        ),
        (
            "topk_agg_min_offset",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS FIRST LIMIT 2 OFFSET 1",
        ),
        (
            "topk_agg_max_desc_nulls_first_filter_null_group",
            "SELECT k, MAX(v) AS mv FROM t_right WHERE k IS NOT NULL GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2",
        ),
        // --- EliminateGroupByConstant ---
        (
            "egbc_empty_table_const_group_by",
            "SELECT 'x' AS g, COUNT(*) AS cnt FROM t_empty GROUP BY 'x'",
        ),
        (
            "egbc_empty_filter_const_group_by",
            "SELECT 1 + 1 AS g, COUNT(*) AS cnt, SUM(v) AS sv FROM t_right WHERE v > 1000 GROUP BY 1 + 1",
        ),
        (
            "egbc_empty_table_const_group_by_sum",
            "SELECT 'x' AS g, SUM(v) AS sv FROM t_empty GROUP BY 'x'",
        ),
        // --- SingleDistinctToGroupBy ---
        (
            "sdtgb_count_distinct_sum_empty",
            "SELECT COUNT(DISTINCT v) AS cd, SUM(v) AS sv FROM t_empty",
        ),
        (
            "sdtgb_count_distinct_sum_floats",
            "SELECT COUNT(DISTINCT f64) AS cd, SUM(f64) AS sf FROM t_floats",
        ),
    ];

    specs
        .iter()
        .map(|(name, sql)| DiffCase {
            name: (*name).to_owned(),
            sql: (*sql).to_owned(),
        })
        .collect()
}
