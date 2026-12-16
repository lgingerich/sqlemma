//! Capability-parameterized SQL query generators for unified multi-engine differential testing,
//! optimizer bug hunting, per-rule falsification, and `Plan.errorFree` soundness checks.
//!
//! This module has zero engine-specific dependencies so every [`super::engine::SqlEngine`]
//! (`DataFusionEngine`, etc.) can share the same boundary matrix, grammar fuzzers, adversarial
//! chaos suite, targeted optimizer probes, and TPC-H smoke queries.

use super::engine::DialectCapabilities;
use super::{DiffCase, Rng};

/// Hand-crafted boundary matrix covering all 15 Arrow/SQL types, arithmetic edge cases, 3VL,
/// empty tables, duplicates, joins, set operations, limits, and opaque barriers.
///
/// Cases requiring unsigned integer types, 8-bit `TINYINT`, or the `double_i64` opaque UDF are
/// gated on `caps` so the same suite runs cleanly across both `DataFusionEngine` (all 80 cases)
/// and `PostgresEngine`.
#[allow(clippy::too_many_lines)]
pub fn boundary_cases(caps: DialectCapabilities) -> Vec<DiffCase> {
    #[derive(Clone, Copy)]
    enum RowOrder {
        Bag,
        Ordered,
    }

    #[derive(Clone, Copy)]
    struct BoundarySpec {
        name: &'static str,
        sql: &'static str,
        order: RowOrder,
        needs_unsigned: bool,
        needs_tinyint: bool,
        needs_opaque_udf: bool,
    }

    const fn case(name: &'static str, sql: &'static str) -> BoundarySpec {
        BoundarySpec {
            name,
            sql,
            order: RowOrder::Bag,
            needs_unsigned: false,
            needs_tinyint: false,
            needs_opaque_udf: false,
        }
    }

    const fn ordered_case(name: &'static str, sql: &'static str) -> BoundarySpec {
        BoundarySpec {
            order: RowOrder::Ordered,
            ..case(name, sql)
        }
    }

    let specs: &[BoundarySpec] = &[
        // All 15 Arrow types
        BoundarySpec {
            name: "all_ints_scan",
            sql: "SELECT i8, i16, i32, i64, u8, u16, u32, u64 FROM t_ints",
            order: RowOrder::Bag,
            needs_unsigned: true,
            needs_tinyint: true,
            needs_opaque_udf: false,
        },
        case("all_floats_scan", "SELECT id, f32, f64 FROM t_floats"),
        case("all_mixed_scan", "SELECT k, b, s, d, dt, ts FROM t_mixed"),
        BoundarySpec {
            name: "int_width_comparisons",
            sql: "SELECT i8, u8, i16, u16, i32, u32, i64, u64 FROM t_ints WHERE i8 >= 0 AND u8 > 0 AND i16 <= 10 AND u16 < 100",
            order: RowOrder::Bag,
            needs_unsigned: true,
            needs_tinyint: true,
            needs_opaque_udf: false,
        },
        case(
            "int_safe_arith",
            "SELECT i32 + 1, i32 - 1, i32 * 2 FROM t_ints WHERE i32 > -100 AND i32 < 100",
        ),
        BoundarySpec {
            name: "int_div_mod_safe",
            sql: "SELECT i32 / 2, i32 % 2, u32 / 2, u32 % 2 FROM t_ints WHERE i32 IS NOT NULL AND u32 IS NOT NULL",
            order: RowOrder::Bag,
            needs_unsigned: true,
            needs_tinyint: false,
            needs_opaque_udf: false,
        },
        // Checked integer runtime errors
        case(
            "int_div_zero_err",
            "SELECT i32 / 0 FROM t_ints WHERE i32 IS NOT NULL",
        ),
        case(
            "int_mod_zero_err",
            "SELECT i32 % 0 FROM t_ints WHERE i32 IS NOT NULL",
        ),
        case(
            "int_add_wrapping",
            "SELECT i32 + CAST(1 AS INT) FROM t_ints",
        ),
        case("int_min_div_neg1_err", "SELECT i32 / -1 FROM t_ints"),
        case("int_min_mod_neg1_err", "SELECT i32 % -1 FROM t_ints"),
        case("int_min_neg_wrapping", "SELECT -i32 FROM t_ints"),
        BoundarySpec {
            name: "uint_sub_underflow_wrapping",
            sql: "SELECT u8 - CAST(1 AS TINYINT UNSIGNED) FROM t_ints",
            order: RowOrder::Bag,
            needs_unsigned: true,
            needs_tinyint: true,
            needs_opaque_udf: false,
        },
        // Float32 & Float64 IEEE-754 / Arrow edge cases
        case(
            "float64_div_zero_non_trapping",
            "SELECT id, f64 / 0.0 FROM t_floats",
        ),
        case(
            "float32_div_zero_non_trapping",
            "SELECT id, f32 / CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        case(
            "float64_zero_div_zero_nan",
            "SELECT id, f64 / f64 FROM t_floats WHERE id <= 4",
        ),
        case("float64_eq_self", "SELECT id, f64 = f64 FROM t_floats"),
        case("float64_ne_self", "SELECT id, f64 <> f64 FROM t_floats"),
        case(
            "float64_lt_gt",
            "SELECT id, f64 < 1.0, f64 > 1.0, f64 <= 0.0, f64 >= 0.0 FROM t_floats",
        ),
        case(
            "float64_neg_zero_eq_pos_zero",
            "SELECT id FROM t_floats WHERE f64 = 0.0",
        ),
        case(
            "float64_is_not_distinct_from",
            "SELECT id, f64 IS NOT DISTINCT FROM f64 FROM t_floats",
        ),
        case("float64_distinct", "SELECT DISTINCT f64 FROM t_floats"),
        case("float32_distinct", "SELECT DISTINCT f32 FROM t_floats"),
        case(
            "float64_filter_split_div",
            "SELECT id, f64 FROM t_floats WHERE (f64 / 0.0 > 0.0) AND (id > 0)",
        ),
        ordered_case(
            "float64_order_limit",
            "SELECT id, f64 FROM t_floats ORDER BY f64 ASC NULLS LAST, id ASC LIMIT 5",
        ),
        // Strings, Decimal128, Date32, Timestamp
        case(
            "utf8_concat_cmp",
            "SELECT k, s || '_x' FROM t_mixed WHERE s < 'gamma'",
        ),
        case(
            "utf8_upper_lower",
            "SELECT k, UPPER(s), LOWER(s) FROM t_mixed",
        ),
        ordered_case(
            "decimal128_cmp",
            "SELECT k, d FROM t_mixed WHERE d IS NOT NULL ORDER BY d ASC, k ASC",
        ),
        case(
            "date32_cmp",
            "SELECT k, dt FROM t_mixed WHERE dt >= DATE '1970-01-01' OR dt IS NULL",
        ),
        ordered_case(
            "timestamp_cmp",
            "SELECT k, ts FROM t_mixed WHERE ts IS NOT NULL ORDER BY ts DESC, k ASC",
        ),
        // Casts
        case(
            "cast_widening_i32_i64_f64",
            "SELECT CAST(i32 AS BIGINT) AS c_i64, CAST(i32 AS DOUBLE) AS c_f64 FROM t_ints",
        ),
        BoundarySpec {
            name: "cast_narrowing_overflow_err",
            sql: "SELECT CAST(i64 AS TINYINT) FROM t_ints",
            order: RowOrder::Bag,
            needs_unsigned: false,
            needs_tinyint: true,
            needs_opaque_udf: false,
        },
        // 3-valued logic
        case(
            "three_vl_and_or_not",
            "SELECT k, b AND TRUE, b OR FALSE, NOT b, b AND FALSE, b OR TRUE FROM t_mixed",
        ),
        case(
            "three_vl_is_null",
            "SELECT k FROM t_mixed WHERE (b IS NULL OR b) AND (s IS NOT NULL)",
        ),
        case(
            "three_vl_distinct_from",
            "SELECT k FROM t_mixed WHERE b IS NOT DISTINCT FROM FALSE OR k IS DISTINCT FROM 2",
        ),
        case(
            "three_vl_case_coalesce",
            "SELECT k, CASE WHEN b THEN 1 ELSE 0 END, COALESCE(k, -1) FROM t_mixed",
        ),
        // Empty tables & duplicates
        case("empty_scan_filter", "SELECT k, v FROM t_empty WHERE k > 0"),
        case(
            "empty_distinct_limit",
            "SELECT DISTINCT k FROM t_empty LIMIT 5 OFFSET 1",
        ),
        case("duplicates_preserved", "SELECT k FROM t_mixed"),
        case("duplicates_distinct", "SELECT DISTINCT k FROM t_mixed"),
        // Joins
        case(
            "join_inner",
            "SELECT m.k, m.s, r.v FROM t_mixed m INNER JOIN t_right r ON m.k = r.k",
        ),
        case(
            "join_left",
            "SELECT m.k, m.s, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k",
        ),
        case(
            "join_full",
            "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k",
        ),
        case(
            "join_left_null_rejecting",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE r.v > 10",
        ),
        case(
            "join_left_semi_exists",
            "SELECT m.k, m.s FROM t_mixed m WHERE EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        case(
            "join_left_anti_not_exists",
            "SELECT m.k, m.s FROM t_mixed m WHERE NOT EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        case(
            "join_with_empty",
            "SELECT m.k, e.v FROM t_mixed m LEFT JOIN t_empty e ON m.k = e.k",
        ),
        // Set operations & limits
        case(
            "union_all_basic",
            "SELECT k FROM t_mixed WHERE TRUE UNION ALL SELECT k FROM t_right WHERE TRUE",
        ),
        case(
            "union_all_empty",
            "SELECT k FROM t_mixed UNION ALL SELECT k FROM t_empty",
        ),
        ordered_case(
            "order_limit_offset",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 3 OFFSET 1",
        ),
        ordered_case(
            "order_limit_zero",
            "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k ASC NULLS LAST LIMIT 0",
        ),
        ordered_case(
            "order_limit_zero_offset",
            "SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v ASC NULLS LAST LIMIT 0 OFFSET 1",
        ),
        ordered_case(
            "order_desc_nulls_first",
            "SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v DESC NULLS LAST LIMIT 4 OFFSET 1",
        ),
        ordered_case(
            "float64_order_desc_nulls_first",
            "SELECT id, f64 FROM t_floats ORDER BY f64 DESC NULLS FIRST, id ASC LIMIT 6 OFFSET 1",
        ),
        ordered_case(
            "float32_order_asc_nulls_first",
            "SELECT id, f32 FROM t_floats ORDER BY f32 ASC NULLS FIRST, id ASC LIMIT 6",
        ),
        // IS DISTINCT FROM / IS NOT DISTINCT FROM on floats & NULLs
        case(
            "float64_is_distinct_from_self",
            "SELECT id, f64 IS DISTINCT FROM f64 FROM t_floats",
        ),
        case(
            "float64_is_not_distinct_from_zero",
            "SELECT id, f64 IS NOT DISTINCT FROM 0.0, f64 IS DISTINCT FROM -0.0 FROM t_floats",
        ),
        case(
            "float64_is_not_distinct_from_null",
            "SELECT id, f64 IS NOT DISTINCT FROM CAST(NULL AS DOUBLE), f64 IS DISTINCT FROM CAST(NULL AS DOUBLE) FROM t_floats",
        ),
        case(
            "float32_is_not_distinct_from",
            "SELECT id, f32 IS NOT DISTINCT FROM f32, f32 IS DISTINCT FROM CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        // Float32 arithmetic & comparisons
        case(
            "float32_arith",
            "SELECT id, f32 + CAST(1.0 AS FLOAT), f32 - CAST(0.5 AS FLOAT), f32 * CAST(2.0 AS FLOAT), -f32 FROM t_floats",
        ),
        case(
            "float32_cmp",
            "SELECT id, f32 = f32, f32 <> f32, f32 < CAST(1.0 AS FLOAT), f32 >= CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        // LEFT SEMI / LEFT ANTI / FULL OUTER joins with WHERE
        case(
            "join_left_semi_where",
            "SELECT m.k, m.s FROM t_mixed m WHERE m.k IS NOT NULL AND EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k AND r.v > 10)",
        ),
        case(
            "join_left_anti_where",
            "SELECT m.k, m.s FROM t_mixed m WHERE m.b IS NOT NULL AND NOT EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        case(
            "join_full_where_null_reject",
            "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE m.k > 1 AND r.v IS NOT NULL",
        ),
        // CASE WHEN / COALESCE / NULLIF
        case(
            "case_when_multi_branch",
            "SELECT k, CASE WHEN k IS NULL THEN -1 WHEN k > 2 THEN k * 10 ELSE k END FROM t_mixed",
        ),
        case(
            "coalesce_nullif",
            "SELECT k, COALESCE(NULLIF(k, 2), -99), NULLIF(s, 'Alpha') FROM t_mixed",
        ),
        case(
            "nullif_floats",
            "SELECT id, NULLIF(f64, 0.0), COALESCE(f64, -1.0) FROM t_floats",
        ),
        // Decimal128 arithmetic & comparisons
        case(
            "decimal128_arith",
            "SELECT k, d + d, d - d, -d FROM t_mixed WHERE d IS NOT NULL",
        ),
        case(
            "decimal128_mul_div",
            "SELECT k, d * d, d / CAST(2.00 AS DECIMAL(10, 2)) FROM t_mixed WHERE d IS NOT NULL",
        ),
        case(
            "decimal128_pred_filter",
            "SELECT k, d FROM t_mixed WHERE d > CAST(0.00 AS DECIMAL(10, 2)) AND d <= CAST(123.45 AS DECIMAL(10, 2))",
        ),
        // Date32 & Timestamp range comparisons
        ordered_case(
            "date32_range_order",
            "SELECT k, dt FROM t_mixed WHERE dt > DATE '1969-01-01' AND dt < DATE '2025-01-01' ORDER BY dt DESC NULLS FIRST, k ASC",
        ),
        ordered_case(
            "timestamp_range_cmp",
            "SELECT k, ts FROM t_mixed WHERE ts >= TIMESTAMP '1970-01-01 00:00:00' OR ts IS NULL ORDER BY ts ASC NULLS FIRST, k ASC",
        ),
        // CAST chains
        BoundarySpec {
            name: "cast_chain_ints",
            sql: "SELECT CAST(CAST(i8 AS SMALLINT) AS BIGINT), CAST(CAST(u8 AS INT UNSIGNED) AS DOUBLE) FROM t_ints",
            order: RowOrder::Bag,
            needs_unsigned: true,
            needs_tinyint: true,
            needs_opaque_udf: false,
        },
        case(
            "cast_chain_floats",
            "SELECT id, CAST(CAST(f32 AS DOUBLE) AS FLOAT) FROM t_floats WHERE f32 IS NOT NULL",
        ),
        // String ops (UPPER / LOWER / ||)
        case(
            "utf8_nested_ops",
            "SELECT k, UPPER(s || '_end'), LOWER(UPPER(s)) FROM t_mixed WHERE LOWER(s) >= 'alpha'",
        ),
        // Nested UNION ALL + Filter pushdown
        case(
            "union_all_filter_pushdown",
            "SELECT k FROM (SELECT k FROM t_mixed UNION ALL SELECT k FROM t_right) u WHERE k > 1 AND TRUE",
        ),
        case(
            "union_all_nested_three_way",
            "SELECT k FROM (SELECT k FROM t_mixed UNION ALL SELECT k FROM t_right UNION ALL SELECT k FROM t_empty) u WHERE k IS NOT NULL",
        ),
        // Opaque barriers (ScalarUDF & Aggregate / Window)
        BoundarySpec {
            name: "opaque_udf_filter",
            sql: "SELECT i64, double_i64(i64) FROM t_ints WHERE i64 > 0 AND TRUE",
            order: RowOrder::Bag,
            needs_unsigned: false,
            needs_tinyint: false,
            needs_opaque_udf: true,
        },
        case(
            "opaque_aggregate",
            "SELECT k, COUNT(v), SUM(v), MIN(v), MAX(v) FROM t_right WHERE v IS NOT NULL AND TRUE GROUP BY k",
        ),
        case(
            "opaque_window",
            "SELECT k, v, ROW_NUMBER() OVER (PARTITION BY k ORDER BY v ASC NULLS LAST) FROM t_right WHERE k IS NOT NULL",
        ),
    ];

    specs
        .iter()
        .filter(|s| {
            (!s.needs_unsigned || caps.supports_unsigned_ints)
                && (!s.needs_tinyint || caps.supports_tinyint)
                && (!s.needs_opaque_udf || caps.supports_opaque_udf)
        })
        .map(|s| match s.order {
            RowOrder::Ordered => DiffCase::ordered(s.name, s.sql),
            RowOrder::Bag => DiffCase::new(s.name, s.sql),
        })
        .collect()
}

fn gen_int_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_ratio(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => {
                const SMALL_INTS: &[&str] = &["-2", "-1", "0", "1", "2"];
                rng.choose(SMALL_INTS).copied().unwrap_or("0").to_owned()
            }
            _ => "CAST(NULL AS INT)".to_owned(),
        };
    }
    let lhs = gen_int_expr(rng, col, depth - 1);
    let rhs = gen_int_expr(rng, col, depth - 1);
    match rng.gen_range(5) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        3 => format!("({lhs} / {rhs})"),
        _ => format!("({lhs} % {rhs})"),
    }
}

fn gen_float_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_ratio(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => match rng.gen_range(4) {
                0 => "0.0".to_owned(),
                1 => "-0.0".to_owned(),
                2 => "1.0".to_owned(),
                _ => "-2.5".to_owned(),
            },
            _ => "CAST(NULL AS DOUBLE)".to_owned(),
        };
    }
    let lhs = gen_float_expr(rng, col, depth - 1);
    let rhs = gen_float_expr(rng, col, depth - 1);
    match rng.gen_range(4) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_f32_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_ratio(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => match rng.gen_range(4) {
                0 => "CAST(0.0 AS FLOAT)".to_owned(),
                1 => "CAST(-0.0 AS FLOAT)".to_owned(),
                2 => "CAST(1.0 AS FLOAT)".to_owned(),
                _ => "CAST(-2.5 AS FLOAT)".to_owned(),
            },
            _ => "CAST(NULL AS FLOAT)".to_owned(),
        };
    }
    let lhs = gen_f32_expr(rng, col, depth - 1);
    let rhs = gen_f32_expr(rng, col, depth - 1);
    match rng.gen_range(4) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_cmp_op(rng: &mut Rng) -> &'static str {
    const OPS: &[&str] = &[
        "=",
        "<>",
        "<",
        "<=",
        ">",
        ">=",
        "IS NOT DISTINCT FROM",
        "IS DISTINCT FROM",
    ];
    rng.choose(OPS).copied().unwrap_or("=")
}

fn gen_pred_for_table(rng: &mut Rng, table: &str, depth: usize) -> String {
    if depth > 0 && rng.gen_ratio(1, 2) {
        return match rng.gen_range(3) {
            0 => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                let b = gen_pred_for_table(rng, table, depth - 1);
                format!("({a} AND {b})")
            }
            1 => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                let b = gen_pred_for_table(rng, table, depth - 1);
                format!("({a} OR {b})")
            }
            _ => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                format!("(NOT ({a}))")
            }
        };
    }

    match table {
        "t_ints" => match rng.gen_range(7) {
            0 => "TRUE".to_owned(),
            1 => "FALSE".to_owned(),
            2 => "i32 IS NULL".to_owned(),
            3 => "i32 IS NOT NULL".to_owned(),
            4 => {
                const SMALL_INTS: &[&str] = &["-2", "-1", "0", "1", "2"];
                let lit = rng.choose(SMALL_INTS).copied().unwrap_or("0");
                format!("(i32 {} {lit})", gen_cmp_op(rng))
            }
            5 => {
                let e = gen_int_expr(rng, "i32", 1);
                format!("({e} {} 0)", gen_cmp_op(rng))
            }
            _ => format!("(i64 {} 1)", gen_cmp_op(rng)),
        },
        "t_floats" => match rng.gen_range(11) {
            0 => "TRUE".to_owned(),
            1 => "f64 IS NULL".to_owned(),
            2 => "f64 IS NOT NULL".to_owned(),
            3 => format!("(f64 {} 0.0)", gen_cmp_op(rng)),
            4 => format!("(f64 {} f64)", gen_cmp_op(rng)),
            5 => {
                let e = gen_float_expr(rng, "f64", 1);
                format!("({e} {} 1.0)", gen_cmp_op(rng))
            }
            6 => format!("(f32 {} CAST(0.0 AS FLOAT))", gen_cmp_op(rng)),
            7 => format!("(f32 {} f32)", gen_cmp_op(rng)),
            8 => {
                let e = gen_f32_expr(rng, "f32", 1);
                format!("({e} {} CAST(1.0 AS FLOAT))", gen_cmp_op(rng))
            }
            9 => "(f32 IS NOT DISTINCT FROM CAST(-0.0 AS FLOAT))".to_owned(),
            _ => format!("(id {} 5)", gen_cmp_op(rng)),
        },
        "t_mixed" => match rng.gen_range(13) {
            0 => "b".to_owned(),
            1 => "NOT b".to_owned(),
            2 => "b IS NULL".to_owned(),
            3 => "s IS NOT NULL".to_owned(),
            4 => format!("(k {} {})", gen_cmp_op(rng), rng.gen_range(6)),
            5 => format!("(s {} 'beta')", gen_cmp_op(rng)),
            6 => "((s || '!') > 'A')".to_owned(),
            7 => format!("(LOWER(s) {} 'beta')", gen_cmp_op(rng)),
            8 => format!("(UPPER(s) {} 'ALPHA')", gen_cmp_op(rng)),
            9 => format!("(d {} CAST(1.00 AS DECIMAL(10, 2)))", gen_cmp_op(rng)),
            10 => format!("(dt {} DATE '1970-01-01')", gen_cmp_op(rng)),
            11 => format!("(ts {} TIMESTAMP '1970-01-01 00:00:00')", gen_cmp_op(rng)),
            _ => format!("(b {} TRUE)", gen_cmp_op(rng)),
        },
        "t_right" => match rng.gen_range(6) {
            0 => "k IS NOT NULL".to_owned(),
            1 => "v IS NULL".to_owned(),
            2 => format!("(k {} {})", gen_cmp_op(rng), rng.gen_range(6)),
            3 => format!("(v {} 20)", gen_cmp_op(rng)),
            4 => format!("(tag {} 'r2a')", gen_cmp_op(rng)),
            _ => "TRUE".to_owned(),
        },
        _ => match rng.gen_range(4) {
            0 => "k IS NULL".to_owned(),
            1 => format!("(k {} 1)", gen_cmp_op(rng)),
            2 => "TRUE".to_owned(),
            _ => "FALSE".to_owned(),
        },
    }
}

fn default_select_cols(table: &str) -> &'static str {
    match table {
        "t_ints" => "i32, i64",
        "t_floats" => "id, f64",
        "t_mixed" => "k, b, s",
        _ => "k, v",
    }
}

#[allow(clippy::too_many_lines)]
fn gen_single_fuzz_query(rng: &mut Rng, caps: DialectCapabilities) -> (String, bool) {
    const TABLES: &[&str] = &["t_ints", "t_floats", "t_mixed", "t_right", "t_empty"];
    let arm = rng.gen_range(13);
    let ordered = arm == 7;
    let sql = match arm {
        // 0: Filter(Scan)
        0 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_mixed");
            let pred = gen_pred_for_table(rng, tbl, 2);
            let cols = default_select_cols(tbl);
            format!("SELECT {cols} FROM {tbl} WHERE {pred}")
        }
        // 1: Stacked Filters
        1 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_ints");
            let p1 = gen_pred_for_table(rng, tbl, 1);
            let p2 = gen_pred_for_table(rng, tbl, 1);
            let cols = default_select_cols(tbl);
            format!("SELECT {cols} FROM (SELECT * FROM {tbl} WHERE {p1}) AS sub WHERE {p2}")
        }
        // 2: Project with expressions (int, float64, float32, utf8, decimal128)
        2 => match rng.gen_range(5) {
            0 => {
                let e1 = gen_int_expr(rng, "i32", 1);
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                format!("SELECT i32, {e1} AS c1 FROM t_ints WHERE {pred}")
            }
            1 => {
                let e1 = gen_float_expr(rng, "f64", 1);
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!("SELECT id, {e1} AS c1 FROM t_floats WHERE {pred}")
            }
            2 => {
                let e1 = gen_f32_expr(rng, "f32", 1);
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!("SELECT id, {e1} AS c1 FROM t_floats WHERE {pred}")
            }
            3 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, s || '_sfx' AS c1, UPPER(s) AS c2, LOWER(s) AS c3 FROM t_mixed WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!("SELECT k, d + d AS c1, d - d AS c2, -d AS c3 FROM t_mixed WHERE {pred}")
            }
        },
        // 3: Distinct
        3 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_floats");
            let pred = gen_pred_for_table(rng, tbl, 1);
            let cols = default_select_cols(tbl);
            format!("SELECT DISTINCT {cols} FROM {tbl} WHERE {pred}")
        }
        // 4: Join (INNER / LEFT / FULL) + WHERE
        4 => {
            let join_kw = match rng.gen_range(3) {
                0 => "INNER JOIN",
                1 => "LEFT JOIN",
                _ => "FULL OUTER JOIN",
            };
            let post_pred = match rng.gen_range(5) {
                0 => "TRUE".to_owned(),
                1 => "r.v IS NOT NULL".to_owned(),
                2 => "m.k > 1".to_owned(),
                3 => "(r.v > 15 AND m.b IS NOT NULL)".to_owned(),
                _ => "(m.k IS NULL OR r.v IS NULL)".to_owned(),
            };
            format!(
                "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m {join_kw} t_right r ON m.k = r.k WHERE {post_pred}"
            )
        }
        // 5: LEFT SEMI (EXISTS) / LEFT ANTI (NOT EXISTS) + WHERE
        5 => {
            let kw = if rng.gen_ratio(1, 2) {
                "EXISTS"
            } else {
                "NOT EXISTS"
            };
            let outer_pred = gen_pred_for_table(rng, "t_mixed", 1);
            let inner_pred = match rng.gen_range(3) {
                0 => "r.k = m.k".to_owned(),
                1 => "r.k = m.k AND r.v > 10".to_owned(),
                _ => "r.k = m.k AND r.tag IS NOT NULL".to_owned(),
            };
            format!(
                "SELECT m.k, m.s FROM t_mixed m WHERE ({outer_pred}) AND {kw} (SELECT 1 FROM t_right r WHERE {inner_pred})"
            )
        }
        // 6: UNION ALL (including nested UNION ALL + outer Filter pushdown)
        6 => {
            let p1 = gen_pred_for_table(rng, "t_mixed", 1);
            let p2 = gen_pred_for_table(rng, "t_right", 1);
            match rng.gen_range(3) {
                0 => format!(
                    "SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2}"
                ),
                1 => format!(
                    "SELECT k FROM (SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2}) u WHERE k > 1 AND k IS NOT NULL"
                ),
                _ => format!(
                    "SELECT k FROM (SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2} UNION ALL SELECT k FROM t_empty) u WHERE k IS DISTINCT FROM 2"
                ),
            }
        }
        // 7: ORDER BY ... NULLS FIRST/LAST + LIMIT / OFFSET across types
        7 => {
            let lim = rng.gen_range(5);
            let off = rng.gen_range(3);
            let dir = if rng.gen_ratio(1, 2) { "ASC" } else { "DESC" };
            let nulls = if rng.gen_ratio(1, 2) {
                "NULLS FIRST"
            } else {
                "NULLS LAST"
            };
            match rng.gen_range(3) {
                0 => {
                    let pred = gen_pred_for_table(rng, "t_right", 1);
                    format!(
                        "SELECT k, v FROM t_right WHERE {pred} ORDER BY k {dir} {nulls}, v ASC NULLS LAST LIMIT {lim} OFFSET {off}"
                    )
                }
                1 => {
                    let pred = gen_pred_for_table(rng, "t_floats", 1);
                    let col = if rng.gen_ratio(1, 2) { "f64" } else { "f32" };
                    format!(
                        "SELECT id, {col} FROM t_floats WHERE {pred} ORDER BY {col} {dir} {nulls}, id ASC LIMIT {lim} OFFSET {off}"
                    )
                }
                _ => {
                    let pred = gen_pred_for_table(rng, "t_mixed", 1);
                    let col = match rng.gen_range(3) {
                        0 => "d",
                        1 => "dt",
                        _ => "ts",
                    };
                    format!(
                        "SELECT k, {col} FROM t_mixed WHERE {pred} ORDER BY {col} {dir} {nulls}, k ASC LIMIT {lim} OFFSET {off}"
                    )
                }
            }
        }
        // 8: CASE WHEN / COALESCE / NULLIF
        8 => match rng.gen_range(3) {
            0 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, CASE WHEN b THEN k ELSE CAST(-1 AS INT) END AS c1, COALESCE(k, CAST(0 AS INT)) AS c2 FROM t_mixed WHERE {pred}"
                )
            }
            1 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, NULLIF(k, 2) AS c1, COALESCE(NULLIF(s, 'Alpha'), 'fallback') AS c2 FROM t_mixed WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!(
                    "SELECT id, NULLIF(f64, 0.0) AS c1, COALESCE(f64, -1.0) AS c2 FROM t_floats WHERE {pred}"
                )
            }
        },
        // 9: CAST chains
        9 => match rng.gen_range(3) {
            0 => {
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                if caps.supports_unsigned_ints && caps.supports_tinyint {
                    format!(
                        "SELECT CAST(CAST(i8 AS SMALLINT) AS BIGINT) AS c1, CAST(CAST(u8 AS INT UNSIGNED) AS DOUBLE) AS c2 FROM t_ints WHERE {pred}"
                    )
                } else {
                    format!(
                        "SELECT CAST(CAST(i16 AS INT) AS BIGINT) AS c1, CAST(CAST(i32 AS BIGINT) AS DOUBLE) AS c2 FROM t_ints WHERE {pred}"
                    )
                }
            }
            1 => {
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!(
                    "SELECT id, CAST(CAST(f32 AS DOUBLE) AS FLOAT) AS c1 FROM t_floats WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                format!(
                    "SELECT i32, CAST(CAST(i16 AS INT) AS DOUBLE) AS c1 FROM t_ints WHERE {pred}"
                )
            }
        },
        // 10: IS DISTINCT FROM / IS NOT DISTINCT FROM on floats & NULLs
        10 => {
            let op = if rng.gen_ratio(1, 2) {
                "IS DISTINCT FROM"
            } else {
                "IS NOT DISTINCT FROM"
            };
            let rhs = match rng.gen_range(4) {
                0 => "0.0",
                1 => "-0.0",
                2 => "f64",
                _ => "CAST(NULL AS DOUBLE)",
            };
            let pred = gen_pred_for_table(rng, "t_floats", 1);
            format!("SELECT id, f64 {op} {rhs} AS cmp FROM t_floats WHERE {pred}")
        }
        // 11: GROUP BY + Aggregate (opaquePlan barrier)
        11 => {
            let pred = gen_pred_for_table(rng, "t_right", 1);
            let agg = match rng.gen_range(4) {
                0 => "COUNT(v)",
                1 => "SUM(v)",
                2 => "MIN(v)",
                _ => "MAX(v)",
            };
            format!("SELECT k, {agg} AS a FROM t_right WHERE {pred} GROUP BY k")
        }
        // 12: ScalarUDF (opaqueOp barrier)
        _ => {
            let pred = gen_pred_for_table(rng, "t_ints", 1);
            if caps.supports_opaque_udf {
                format!("SELECT i64, double_i64(i64) AS d FROM t_ints WHERE {pred}")
            } else {
                format!("SELECT i64, (i64 + i64) AS d FROM t_ints WHERE {pred}")
            }
        }
    };
    (sql, ordered)
}

/// Generate `count` deterministic SQL queries from `seed`, parameterized by `caps`.
pub fn generate_fuzz_cases(caps: DialectCapabilities, seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let (sql, ordered) = gen_single_fuzz_query(&mut rng, caps);
        let name = format!("fuzz_s{seed}_{idx}");
        cases.push(if ordered {
            DiffCase::ordered(name, sql)
        } else {
            DiffCase::new(name, sql)
        });
    }
    cases
}

fn gen_chaos_cmp(rng: &mut Rng) -> &'static str {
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
fn gen_chaos_query(rng: &mut Rng, caps: DialectCapabilities) -> (String, bool) {
    let mut ordered = false;
    let sql = match rng.gen_range(16) {
        // 0: NOT IN / IN with NULLs and subqueries
        0 => match rng.gen_range(4) {
            0 => "SELECT k, s FROM t_mixed WHERE k NOT IN (SELECT k FROM t_right)".to_owned(),
            1 => "SELECT k, s FROM t_mixed WHERE k IN (SELECT k FROM t_right WHERE v > 10)"
                .to_owned(),
            2 => {
                let op = if rng.gen_ratio(1, 2) { "NOT IN" } else { "IN" };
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
        // 2: Correlated scalar subqueries (COUNT(*), SUM, MAX over potentially unmatched groups)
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
            2 => {
                if caps.supports_tinyint {
                    "SELECT i8, CASE WHEN i8 <> -128 THEN ABS(i8) ELSE CAST(0 AS TINYINT) END AS c1 FROM t_ints".to_owned()
                } else {
                    "SELECT i16, CASE WHEN i16 <> -32768 THEN ABS(i16) ELSE CAST(0 AS SMALLINT) END AS c1 FROM t_ints".to_owned()
                }
            }
            3 => {
                if caps.supports_tinyint {
                    "SELECT i64, CAST(i64 AS TINYINT) AS c1 FROM t_ints WHERE i64 >= -10 AND i64 <= 10".to_owned()
                } else {
                    "SELECT i64, CAST(i64 AS SMALLINT) AS c1 FROM t_ints WHERE i64 >= -10 AND i64 <= 10".to_owned()
                }
            }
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
            2 => {
                ordered = true;
                "SELECT DISTINCT f32 FROM t_floats ORDER BY f32 DESC NULLS FIRST".to_owned()
            }
            3 => "SELECT f64 FROM t_floats UNION SELECT f64 FROM t_floats".to_owned(),
            _ => "SELECT f64 FROM t_floats INTERSECT SELECT f64 FROM t_floats WHERE id <= 8"
                .to_owned(),
        },
        // 7: Float arithmetic & comparisons with NaN / -0.0 / Inf in filters and CASE
        7 => {
            let cmp = gen_chaos_cmp(rng);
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
            _ => {
                ordered = true;
                "SELECT k, d FROM t_mixed WHERE d <> CAST(1.00 AS DECIMAL(10, 2)) ORDER BY d DESC NULLS LAST".to_owned()
            }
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
        10 => {
            ordered = true;
            match rng.gen_range(2) {
                0 => "SELECT DISTINCT ON (k) k, v FROM t_right ORDER BY k ASC NULLS LAST, v DESC NULLS LAST".to_owned(),
                _ => "SELECT DISTINCT ON (b) b, k, s FROM t_mixed ORDER BY b ASC NULLS FIRST, k ASC NULLS LAST".to_owned(),
            }
        }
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
            ordered = true;
            let lim = match rng.gen_range(3) {
                0 => 0,
                1 => 1,
                _ => 3,
            };
            let off = rng.gen_range(3);
            let dir = if rng.gen_ratio(1, 2) { "ASC" } else { "DESC" };
            let nulls = if rng.gen_ratio(1, 2) {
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
            let cmp = gen_chaos_cmp(rng);
            format!(
                "SELECT k, b FROM t_mixed WHERE (b OR NOT b) AND ((k {cmp} 2) OR k IS NULL)"
            )
        }
    };
    (sql, ordered)
}

/// Generate `count` adversarial SQL queries targeting known SQL optimizer minefields
/// (`NOT IN`/`NULL`, correlated `COUNT`, outer joins, fallible projections under filters,
/// IEEE-754 floats, `Decimal128`, set ops, `DISTINCT ON`, `WINDOW`, `WITH`, `LIMIT 0`).
pub fn generate_chaos_cases(caps: DialectCapabilities, seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let (sql, ordered) = gen_chaos_query(&mut rng, caps);
        let name = format!("chaos_s{seed}_{idx}");
        cases.push(if ordered {
            DiffCase::ordered(name, sql)
        } else {
            DiffCase::new(name, sql)
        });
    }
    cases
}

fn gen_error_free_float_expr(
    rng: &mut Rng,
    col: &str,
    depth: usize,
    div_non_trapping: bool,
) -> String {
    if depth == 0 || rng.gen_ratio(1, 2) {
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
    let lhs = gen_error_free_float_expr(rng, col, depth - 1, div_non_trapping);
    let rhs = gen_error_free_float_expr(rng, col, depth - 1, div_non_trapping);
    let op_count = if div_non_trapping { 4 } else { 3 };
    match rng.gen_range(op_count) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_error_free_query(rng: &mut Rng, caps: DialectCapabilities) -> (String, bool) {
    let arm = rng.gen_range(10);
    let ordered = arm == 9;
    let sql = match arm {
        // 0: IEEE-754 float arithmetic (including / 0.0 when non-trapping)
        0 => {
            let e1 =
                gen_error_free_float_expr(rng, "f64", 2, caps.float_div_by_zero_non_trapping());
            let cmp = gen_chaos_cmp(rng);
            format!("SELECT id, {e1} AS c1 FROM t_floats WHERE (f64 {cmp} 0.0) OR f64 IS NULL")
        }
        // 1: Float32 arithmetic & comparisons
        1 => {
            let cmp = gen_chaos_cmp(rng);
            if caps.float_div_by_zero_non_trapping() {
                format!(
                    "SELECT id, (f32 / CAST(0.0 AS FLOAT)) AS c1, (f32 + CAST(1.0 AS FLOAT)) AS c2 FROM t_floats WHERE f32 {cmp} CAST(0.0 AS FLOAT)"
                )
            } else {
                format!(
                    "SELECT id, (f32 * CAST(2.0 AS FLOAT)) AS c1, (f32 + CAST(1.0 AS FLOAT)) AS c2 FROM t_floats WHERE f32 {cmp} CAST(0.0 AS FLOAT)"
                )
            }
        }
        // 2: CASE / COALESCE / NULLIF over floats and ints (all error-free)
        2 => match rng.gen_range(2) {
            0 => {
                if caps.float_div_by_zero_non_trapping() {
                    "SELECT id, CASE WHEN f64 > 0.0 THEN f64 / 0.0 ELSE COALESCE(f64, -1.0) END AS c1 FROM t_floats".to_owned()
                } else {
                    "SELECT id, CASE WHEN f64 > 0.0 THEN f64 + 1.0 ELSE COALESCE(f64, -1.0) END AS c1 FROM t_floats".to_owned()
                }
            }
            _ => "SELECT k, COALESCE(NULLIF(k, 2), -1) AS c1, CASE WHEN b THEN k ELSE 0 END AS c2 FROM t_mixed".to_owned(),
        },
        // 3: Widening casts (guaranteed error-free)
        3 => match rng.gen_range(3) {
            0 => {
                if caps.supports_tinyint {
                    "SELECT CAST(i8 AS SMALLINT) AS c1, CAST(i16 AS INT) AS c2, CAST(i32 AS BIGINT) AS c3 FROM t_ints".to_owned()
                } else {
                    "SELECT CAST(i16 AS INT) AS c1, CAST(i32 AS BIGINT) AS c2 FROM t_ints"
                        .to_owned()
                }
            }
            1 => {
                if caps.supports_unsigned_ints && caps.supports_tinyint {
                    "SELECT CAST(u8 AS SMALLINT UNSIGNED) AS c1, CAST(u16 AS INT UNSIGNED) AS c2, CAST(u32 AS BIGINT UNSIGNED) AS c3 FROM t_ints".to_owned()
                } else {
                    "SELECT CAST(i16 AS BIGINT) AS c1, CAST(i32 AS DOUBLE) AS c2 FROM t_ints"
                        .to_owned()
                }
            }
            _ => "SELECT id, CAST(f32 AS DOUBLE) AS c1, CAST(id AS DOUBLE) AS c2 FROM t_floats"
                .to_owned(),
        },
        // 4: String ops (UPPER / LOWER / ||)
        4 => {
            let cmp = gen_chaos_cmp(rng);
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
            format!(
                "SELECT k, {agg} AS a FROM t_right WHERE k IS NOT NULL OR v IS NULL GROUP BY k"
            )
        }
        // 6: Joins (INNER / LEFT / FULL OUTER) with error-free predicates
        6 => {
            let join_kw = match rng.gen_range(3) {
                0 => "INNER JOIN",
                1 => "LEFT JOIN",
                _ => "FULL OUTER JOIN",
            };
            let cmp = gen_chaos_cmp(rng);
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
    };
    (sql, ordered)
}

/// Generate `count` SQL queries designed to exercise `Plan.errorFree == true` soundness
/// aggressively (IEEE-754 float arithmetic, comparisons, `CASE`/`COALESCE`, `COUNT`/`MIN`/`MAX`,
/// `UPPER`/`LOWER`/`||`, widening casts, joins, `DISTINCT`).
pub fn generate_error_free_cases(
    caps: DialectCapabilities,
    seed: u64,
    count: usize,
) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let (sql, ordered) = gen_error_free_query(&mut rng, caps);
        let name = format!("error_free_s{seed}_{idx}");
        cases.push(if ordered {
            DiffCase::ordered(name, sql)
        } else {
            DiffCase::new(name, sql)
        });
    }
    cases
}

/// Targeted adversarial probes designed to stress-test logical and physical optimizer rules
/// (`CommonSubexprEliminate`, `SimplifyExpressions`, `ScalarSubqueryToJoin`,
/// `DecorrelatePredicateSubquery`, `EliminateOuterJoin`, `PropagateEmptyRelation`,
/// `PushDownFilter`, `SingleDistinctToGroupBy`, `PushDownLimit`, `EliminateLimit`,
/// `ProjectionPushdown`).
#[allow(clippy::too_many_lines)]
pub fn targeted_optimizer_bug_probes(caps: DialectCapabilities) -> Vec<DiffCase> {
    let specs: &[(&str, &str, bool)] = &[
        // --- CommonSubexprEliminate (CSE) ---
        (
            "cse_case_guarded_div_same_branch",
            "SELECT CASE WHEN i32 <> 0 THEN (10 / i32) + (10 / i32) ELSE 0 END AS c1 FROM t_ints",
            false,
        ),
        (
            "cse_case_guarded_div_two_cols",
            "SELECT CASE WHEN i32 > 0 THEN 10 / i32 ELSE 0 END AS a, CASE WHEN i32 < 0 THEN 10 / i32 ELSE 0 END AS b FROM t_ints",
            false,
        ),
        (
            "cse_case_guarded_div_same_cond_two_cols",
            "SELECT CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END AS a, CASE WHEN i32 <> 0 THEN (10 / i32) + 1 ELSE 0 END AS b FROM t_ints",
            false,
        ),
        (
            "cse_case_guarded_div_in_when_and_then",
            "SELECT CASE WHEN i32 <> 0 AND (10 / i32) > 1 THEN 10 / i32 ELSE 0 END AS c1 FROM t_ints",
            false,
        ),
        (
            "cse_coalesce_two_guarded_cases",
            "SELECT COALESCE(CASE WHEN i32 <> 0 THEN 10 / i32 ELSE NULL END, CASE WHEN i32 > 1 THEN 10 / i32 ELSE 0 END) AS c1 FROM t_ints",
            false,
        ),
        (
            "cse_where_and_select_guarded_div",
            "SELECT CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END AS c1 FROM t_ints WHERE CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END >= 0",
            false,
        ),
        (
            "cse_int_min_div_neg1_two_cases",
            "SELECT CASE WHEN i32 <> -2147483648 THEN i32 / -1 ELSE 0 END AS a, CASE WHEN i32 > 0 THEN i32 / -1 ELSE 0 END AS b FROM t_ints",
            false,
        ),
        (
            "cse_guarded_narrowing_cast_two_cases",
            "SELECT CASE WHEN i64 >= -10 AND i64 <= 10 THEN CAST(i64 AS TINYINT) ELSE CAST(0 AS TINYINT) END AS a, CASE WHEN i64 = 1 THEN CAST(i64 AS TINYINT) ELSE CAST(0 AS TINYINT) END AS b FROM t_ints",
            true,
        ),
        (
            "cse_guarded_mod_two_cases",
            "SELECT CASE WHEN i32 > 0 THEN 10 % i32 ELSE 0 END AS a, CASE WHEN i32 < -1 THEN 10 % i32 ELSE 0 END AS b FROM t_ints",
            false,
        ),
        (
            "cse_short_circuit_and_or_div",
            "SELECT i32 FROM t_ints WHERE (i32 <> 0 AND 10 / i32 > 1) OR (i32 > 1 AND 10 / i32 < 5)",
            false,
        ),
        (
            "cse_short_circuit_or_and_div",
            "SELECT i32 FROM t_ints WHERE (i32 = 0 OR 10 / i32 > 1) AND (i32 = 0 OR 10 / i32 < 100)",
            false,
        ),
        (
            "cse_agg_guarded_div",
            "SELECT SUM(CASE WHEN i32 <> 0 THEN 10 / i32 ELSE 0 END) AS s, MAX(CASE WHEN i32 > 0 THEN 10 / i32 ELSE 0 END) AS m FROM t_ints",
            false,
        ),
        // --- SimplifyExpressions ---
        (
            "simp_nan_eq_nan_const",
            "SELECT CAST('NaN' AS DOUBLE) = CAST('NaN' AS DOUBLE) AS c1",
            false,
        ),
        (
            "simp_nan_ne_nan_const",
            "SELECT CAST('NaN' AS DOUBLE) <> CAST('NaN' AS DOUBLE) AS c1",
            false,
        ),
        (
            "simp_nan_lt_gt_const",
            "SELECT CAST('NaN' AS DOUBLE) < 1.0 AS a, CAST('NaN' AS DOUBLE) > 1.0 AS b, CAST('NaN' AS DOUBLE) <= CAST('NaN' AS DOUBLE) AS c FROM t_empty",
            false,
        ),
        (
            "simp_neg_zero_eq_pos_zero_const",
            "SELECT CAST('-0.0' AS DOUBLE) = CAST('0.0' AS DOUBLE) AS a, CAST('-0.0' AS DOUBLE) < CAST('0.0' AS DOUBLE) AS b",
            false,
        ),
        (
            "simp_nan_distinct_const",
            "SELECT CAST('NaN' AS DOUBLE) IS DISTINCT FROM CAST('NaN' AS DOUBLE) AS a, CAST('-0.0' AS DOUBLE) IS DISTINCT FROM CAST('0.0' AS DOUBLE) AS b",
            false,
        ),
        (
            "simp_col_eq_nan_literal",
            "SELECT id, f64 = CAST('NaN' AS DOUBLE) AS eq_nan, f64 <> CAST('NaN' AS DOUBLE) AS ne_nan FROM t_floats",
            false,
        ),
        (
            "simp_col_lt_gt_nan_literal",
            "SELECT id, f64 < CAST('NaN' AS DOUBLE) AS lt_nan, f64 > CAST('NaN' AS DOUBLE) AS gt_nan FROM t_floats",
            false,
        ),
        (
            "simp_float_tautology_le_or_gt",
            "SELECT id FROM t_floats WHERE f64 <= 1.0 OR f64 > 1.0",
            false,
        ),
        (
            "simp_float_not_le_and_not_gt",
            "SELECT id FROM t_floats WHERE NOT (f64 <= 1.0) AND NOT (f64 > 1.0)",
            false,
        ),
        (
            "simp_float_mul_zero",
            "SELECT id, f64 * 0.0 AS c1 FROM t_floats",
            false,
        ),
        (
            "simp_float_sub_self",
            "SELECT id, f64 - f64 AS c1 FROM t_floats",
            false,
        ),
        (
            "simp_float_div_self",
            "SELECT id, f64 / f64 AS c1 FROM t_floats",
            false,
        ),
        (
            "simp_coalesce_short_circuit_div0",
            "SELECT COALESCE(1, 1 / 0) AS c1",
            false,
        ),
        (
            "simp_case_false_div0",
            "SELECT CASE WHEN FALSE THEN 1 / 0 ELSE 1 END AS c1",
            false,
        ),
        (
            "simp_case_true_div0",
            "SELECT CASE WHEN TRUE THEN 1 ELSE 1 / 0 END AS c1",
            false,
        ),
        (
            "simp_case_col_eq_col_null_else_div0",
            "SELECT i32, CASE WHEN i32 = i32 THEN 1 ELSE 0 END AS c1 FROM t_ints",
            false,
        ),
        (
            "simp_null_3vl_and_not",
            "SELECT k, (b AND NOT b) AS c1, (b OR NOT b) AS c2 FROM t_mixed",
            false,
        ),
        (
            "simp_null_3vl_contradiction_is_null",
            "SELECT k FROM t_mixed WHERE (k = 1 AND k = 2) IS NULL",
            false,
        ),
        (
            "simp_null_3vl_contradiction_not",
            "SELECT k FROM t_mixed WHERE NOT (k = 1 AND k = 2)",
            false,
        ),
        (
            "simp_null_3vl_range_contradiction_is_null",
            "SELECT k FROM t_mixed WHERE (k > 5 AND k < 3) IS NULL",
            false,
        ),
        (
            "simp_null_3vl_range_contradiction_not",
            "SELECT k FROM t_mixed WHERE NOT (k > 5 AND k < 3)",
            false,
        ),
        (
            "simp_null_3vl_eq_or_ne_is_null",
            "SELECT k FROM t_mixed WHERE (k = 1 OR k <> 1) IS NULL",
            false,
        ),
        (
            "simp_null_3vl_eq_or_ne_expr",
            "SELECT k, (k = 1 OR k <> 1) AS c1, (k = 1 AND k = 2) AS c2 FROM t_mixed",
            false,
        ),
        (
            "simp_float_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 IN (CAST('NaN' AS DOUBLE), 1.0)",
            false,
        ),
        (
            "simp_float_not_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (CAST('NaN' AS DOUBLE), 1.0)",
            false,
        ),
        (
            "simp_float_between_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT BETWEEN 0.0 AND 1.0",
            false,
        ),
        (
            "simp_col_eq_null",
            "SELECT k FROM t_mixed WHERE k = NULL OR k IS NULL",
            false,
        ),
        // --- ScalarSubqueryToJoin / DecorrelatePredicateSubquery ---
        (
            "subq_corr_count_plus_one",
            "SELECT m.k, (SELECT COUNT(*) + 1 FROM t_right r WHERE r.k = m.k) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_coalesce_sum",
            "SELECT m.k, (SELECT COALESCE(SUM(r.v), 0) FROM t_right r WHERE r.k = m.k) AS sv FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_case_count",
            "SELECT m.k, (SELECT CASE WHEN COUNT(*) = 0 THEN -1 ELSE SUM(r.v) END FROM t_right r WHERE r.k = m.k) AS sv FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_count_having_gt0",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k HAVING COUNT(*) > 0) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_count_having_eq0",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k HAVING COUNT(*) = 0) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_count_where_false",
            "SELECT m.k, (SELECT COUNT(*) FROM t_right r WHERE r.k = m.k AND FALSE) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_count_empty_table",
            "SELECT m.k, (SELECT COUNT(*) FROM t_empty r WHERE r.k = m.k) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_sum_empty_table",
            "SELECT m.k, (SELECT SUM(r.v) FROM t_empty r WHERE r.k = m.k) AS sv FROM t_mixed m",
            false,
        ),
        (
            "subq_corr_where_coalesce_sum_eq0",
            "SELECT m.k FROM t_mixed m WHERE (SELECT COALESCE(SUM(r.v), 0) FROM t_right r WHERE r.k = m.k) = 0",
            false,
        ),
        (
            "subq_corr_count_distinct",
            "SELECT m.k, (SELECT COUNT(DISTINCT r.v) FROM t_right r WHERE r.k = m.k) AS cnt FROM t_mixed m",
            false,
        ),
        (
            "subq_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 IN (SELECT f64 FROM t_floats WHERE id >= 7)",
            false,
        ),
        (
            "subq_not_in_nan",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (SELECT f64 FROM t_floats WHERE id = 8)",
            false,
        ),
        (
            "subq_not_in_neg_zero",
            "SELECT id, f64 FROM t_floats WHERE f64 NOT IN (SELECT f64 FROM t_floats WHERE id = 2)",
            false,
        ),
        (
            "subq_not_in_empty",
            "SELECT m.k FROM t_mixed m WHERE m.k NOT IN (SELECT e.k FROM t_empty e)",
            false,
        ),
        (
            "subq_not_in_nulls",
            "SELECT m.k FROM t_mixed m WHERE m.k NOT IN (SELECT r.k FROM t_right r)",
            false,
        ),
        // --- EliminateOuterJoin ---
        (
            "eoj_left_coalesce_eq",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE COALESCE(r.v, 1) = 1",
            false,
        ),
        (
            "eoj_left_case_is_null_true",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE CASE WHEN r.v IS NULL THEN TRUE ELSE r.v > 0 END",
            false,
        ),
        (
            "eoj_left_is_distinct_from",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE r.v IS DISTINCT FROM 10",
            false,
        ),
        (
            "eoj_left_is_not_true",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE (r.v = 10) IS NOT TRUE",
            false,
        ),
        (
            "eoj_full_coalesce_eq",
            "SELECT m.k, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE COALESCE(r.v, 1) = 1",
            false,
        ),
        (
            "eoj_full_is_distinct_from",
            "SELECT m.k, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE m.k IS DISTINCT FROM 1",
            false,
        ),
        // --- PropagateEmptyRelation ---
        (
            "per_count_star_empty",
            "SELECT COUNT(*) AS cnt, SUM(v) AS sv FROM t_empty",
            false,
        ),
        (
            "per_count_star_where_false",
            "SELECT COUNT(*) AS cnt, SUM(v) AS sv FROM t_right WHERE FALSE",
            false,
        ),
        (
            "per_coalesce_sum_where_false",
            "SELECT COALESCE(SUM(v), 0) AS sv FROM t_right WHERE FALSE",
            false,
        ),
        (
            "per_count_where_false_having_eq0",
            "SELECT COUNT(*) AS cnt FROM t_right WHERE FALSE HAVING COUNT(*) = 0",
            false,
        ),
        (
            "per_left_join_empty",
            "SELECT r.k, e.v FROM t_right r LEFT JOIN t_empty e ON r.k = e.k",
            false,
        ),
        (
            "per_left_join_where_false",
            "SELECT r.k, e.v FROM t_right r LEFT JOIN (SELECT k, v FROM t_right WHERE FALSE) e ON r.k = e.k",
            false,
        ),
        (
            "per_full_join_empty",
            "SELECT e.k, r.v FROM t_empty e FULL OUTER JOIN t_right r ON e.k = r.k",
            false,
        ),
        (
            "per_full_join_where_false",
            "SELECT e.k, r.v FROM (SELECT k, v FROM t_right WHERE FALSE) e FULL OUTER JOIN t_right r ON e.k = r.k",
            false,
        ),
        // --- PushDownFilter / PushDownLimit / EliminateLimit ---
        (
            "pdf_fallible_proj_under_where",
            "SELECT a, 10 / a AS d FROM (SELECT i32 AS a FROM t_ints) sub WHERE a <> 0",
            false,
        ),
        (
            "pdf_fallible_nested_where",
            "SELECT i32, d FROM (SELECT i32, 10 / i32 AS d FROM t_ints WHERE i32 <> 0) sub WHERE d > 0",
            false,
        ),
        (
            "pdf_nested_filter_order_swap",
            "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0",
            false,
        ),
        (
            "pdf_sort_fetch_filter_pushdown",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v DESC NULLS FIRST LIMIT 3) sub WHERE k = 2",
            false,
        ),
        (
            "pdf_distinct_on_filter_pushdown",
            "SELECT k, v FROM (SELECT DISTINCT ON (k) k, v FROM t_right ORDER BY k ASC NULLS LAST, v DESC NULLS LAST) sub WHERE v = 20",
            false,
        ),
        (
            "pdf_window_non_partition_where",
            "SELECT k, v, rn FROM (SELECT k, v, ROW_NUMBER() OVER (ORDER BY v ASC NULLS LAST) AS rn FROM t_right) w WHERE k = 2",
            false,
        ),
        (
            "pdf_window_unpartitioned_sum_where",
            "SELECT k, v, s FROM (SELECT k, v, SUM(v) OVER () AS s FROM t_right) w WHERE k = 2",
            false,
        ),
        (
            "pdf_limit_then_where",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v ASC NULLS LAST LIMIT 3) sub WHERE k = 2",
            false,
        ),
        (
            "pdf_union_distinct_where",
            "SELECT k FROM (SELECT k FROM t_mixed UNION SELECT k FROM t_right) u WHERE k > 2",
            false,
        ),
        (
            "pdf_except_where",
            "SELECT k FROM (SELECT k FROM t_mixed EXCEPT SELECT k FROM t_right) u WHERE k > 1",
            false,
        ),
        (
            "pdl_union_all_nested_limits",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 2) a UNION ALL SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v DESC NULLS FIRST LIMIT 2) b LIMIT 3",
            false,
        ),
        (
            "pdl_offset_gt_rows",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST LIMIT 5 OFFSET 100",
            false,
        ),
        (
            "pdl_limit_0_offset_2",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST LIMIT 0 OFFSET 2",
            false,
        ),
        (
            "pdl_nested_limit_offset",
            "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 3 OFFSET 1) sub LIMIT 2 OFFSET 1",
            false,
        ),
        // --- SingleDistinctToGroupBy / Aggregate ---
        (
            "agg_count_distinct_f64",
            "SELECT COUNT(DISTINCT f64) AS c1 FROM t_floats",
            false,
        ),
        (
            "agg_group_count_distinct_f64_sum",
            "SELECT id % 2 AS g, COUNT(DISTINCT f64) AS cd, SUM(f64) AS s FROM t_floats GROUP BY id % 2",
            false,
        ),
        (
            "agg_min_max_floats_nan",
            "SELECT MIN(f64) AS mn64, MAX(f64) AS mx64, MIN(f32) AS mn32, MAX(f32) AS mx32 FROM t_floats",
            false,
        ),
        (
            "agg_count_distinct_empty",
            "SELECT COUNT(DISTINCT v) AS c1 FROM t_empty",
            false,
        ),
        (
            "agg_count_distinct_where_false",
            "SELECT COUNT(DISTINCT v) AS c1 FROM t_right WHERE FALSE",
            false,
        ),
        (
            "agg_group_having_limit0",
            "SELECT k, COUNT(DISTINCT v) AS c1 FROM t_right GROUP BY k HAVING COUNT(DISTINCT v) > 0 LIMIT 0",
            false,
        ),
        (
            "agg_dup_group_by_key",
            "SELECT k, SUM(v) AS sv FROM t_right GROUP BY k, k",
            false,
        ),
        (
            "agg_dup_distinct_cols",
            "SELECT DISTINCT k, k AS k2 FROM t_right",
            false,
        ),
        // --- TopKAggregation (physical LimitAggregation) ---
        (
            "topk_agg_max_desc_nulls_first",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2",
            false,
        ),
        (
            "topk_agg_max_desc_nulls_last",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS LAST LIMIT 2",
            false,
        ),
        (
            "topk_agg_min_asc_nulls_first",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS FIRST LIMIT 2",
            false,
        ),
        (
            "topk_agg_min_asc_nulls_last",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS LAST LIMIT 2",
            false,
        ),
        (
            "topk_agg_max_f64_desc_nulls_first",
            "SELECT id, MAX(f64) AS mf FROM t_floats GROUP BY id ORDER BY mf DESC NULLS FIRST LIMIT 3",
            false,
        ),
        (
            "topk_agg_min_f64_asc_nulls_first",
            "SELECT id, MIN(f64) AS mf FROM t_floats GROUP BY id ORDER BY mf ASC NULLS FIRST LIMIT 3",
            false,
        ),
        (
            "topk_agg_max_offset",
            "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2 OFFSET 1",
            false,
        ),
        (
            "topk_agg_min_offset",
            "SELECT k, MIN(v) AS mv FROM t_right GROUP BY k ORDER BY mv ASC NULLS FIRST LIMIT 2 OFFSET 1",
            false,
        ),
        (
            "topk_agg_max_desc_nulls_first_filter_null_group",
            "SELECT k, MAX(v) AS mv FROM t_right WHERE k IS NOT NULL GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2",
            false,
        ),
        // --- EliminateGroupByConstant ---
        (
            "egbc_empty_table_const_group_by",
            "SELECT 'x' AS g, COUNT(*) AS cnt FROM t_empty GROUP BY 'x'",
            false,
        ),
        (
            "egbc_empty_filter_const_group_by",
            "SELECT 1 + 1 AS g, COUNT(*) AS cnt, SUM(v) AS sv FROM t_right WHERE v > 1000 GROUP BY 1 + 1",
            false,
        ),
        (
            "egbc_empty_table_const_group_by_sum",
            "SELECT 'x' AS g, SUM(v) AS sv FROM t_empty GROUP BY 'x'",
            false,
        ),
        // --- SingleDistinctToGroupBy ---
        (
            "sdtgb_count_distinct_sum_empty",
            "SELECT COUNT(DISTINCT v) AS cd, SUM(v) AS sv FROM t_empty",
            false,
        ),
        (
            "sdtgb_count_distinct_sum_floats",
            "SELECT COUNT(DISTINCT f64) AS cd, SUM(f64) AS sf FROM t_floats",
            false,
        ),
    ];

    specs
        .iter()
        .filter(|(_, _, needs_tinyint)| !*needs_tinyint || caps.supports_tinyint)
        .map(|(name, sql, _)| DiffCase::new(*name, *sql))
        .collect()
}

/// The 8 synthetic TPC-H smoke queries (`Q1`, `Q3`, `Q5`, `Q6`, `Q10`, `Q12`, `Q14`, `Q19`).
#[allow(clippy::too_many_lines)]
pub fn tpch_smoke_queries() -> Vec<DiffCase> {
    let specs: &[(&str, &str, bool)] = &[
        (
            "Q1",
            "SELECT l_returnflag, l_linestatus, SUM(l_quantity) AS sum_qty, \
             SUM(l_extendedprice) AS sum_base_price, COUNT(*) AS count_order \
             FROM lineitem \
             WHERE l_shipdate <= DATE '1998-09-02' \
             GROUP BY l_returnflag, l_linestatus \
             ORDER BY l_returnflag, l_linestatus",
            true,
        ),
        (
            "Q3",
            "SELECT l.l_orderkey, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue, \
             o.o_orderdate, o.o_shippriority \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             WHERE c.c_mktsegment = 'BUILDING' \
               AND o.o_orderdate < DATE '1995-03-15' \
               AND l.l_shipdate > DATE '1995-03-15' \
             GROUP BY l.l_orderkey, o.o_orderdate, o.o_shippriority \
             ORDER BY revenue DESC, o.o_orderdate ASC \
             LIMIT 10",
            false,
        ),
        (
            "Q5",
            "SELECT n.n_name, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             INNER JOIN supplier s ON l.l_suppkey = s.s_suppkey AND c.c_nationkey = s.s_nationkey \
             INNER JOIN nation n ON s.s_nationkey = n.n_nationkey \
             INNER JOIN region r ON n.n_regionkey = r.r_regionkey \
             WHERE r.r_name = 'ASIA' \
               AND o.o_orderdate >= DATE '1994-01-01' \
               AND o.o_orderdate < DATE '1995-01-01' \
             GROUP BY n.n_name \
             ORDER BY revenue DESC",
            false,
        ),
        (
            "Q6",
            "SELECT SUM(l_extendedprice * l_discount) AS revenue \
             FROM lineitem \
             WHERE l_shipdate >= DATE '1994-01-01' \
               AND l_shipdate < DATE '1995-01-01' \
               AND l_discount >= 0.05 AND l_discount <= 0.07 \
               AND l_quantity < 24",
            false,
        ),
        (
            "Q10",
            "SELECT c.c_custkey, c.c_name, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue, \
             c.c_acctbal, n.n_name \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             INNER JOIN nation n ON c.c_nationkey = n.n_nationkey \
             WHERE o.o_orderdate >= DATE '1993-10-01' \
               AND o.o_orderdate < DATE '1994-01-01' \
               AND l.l_returnflag = 'R' \
             GROUP BY c.c_custkey, c.c_name, c.c_acctbal, n.n_name \
             ORDER BY revenue DESC \
             LIMIT 20",
            false,
        ),
        (
            "Q12",
            "SELECT l.l_shipmode, \
             SUM(CASE WHEN o.o_orderpriority = '1-URGENT' OR o.o_orderpriority = '2-HIGH' THEN 1 ELSE 0 END) AS high_line_count, \
             SUM(CASE WHEN o.o_orderpriority <> '1-URGENT' AND o.o_orderpriority <> '2-HIGH' THEN 1 ELSE 0 END) AS low_line_count \
             FROM orders o \
             INNER JOIN lineitem l ON o.o_orderkey = l.l_orderkey \
             WHERE (l.l_shipmode = 'MAIL' OR l.l_shipmode = 'SHIP') \
               AND l.l_commitdate < l.l_receiptdate \
               AND l.l_shipdate < l.l_commitdate \
               AND l.l_receiptdate >= DATE '1994-01-01' \
               AND l.l_receiptdate < DATE '1995-01-01' \
             GROUP BY l.l_shipmode \
             ORDER BY l.l_shipmode",
            true,
        ),
        (
            "Q14",
            "SELECT SUM(CASE WHEN p.p_type LIKE 'PROMO%' THEN l.l_extendedprice * (1 - l.l_discount) ELSE 0 END) AS promo_rev, \
             SUM(l.l_extendedprice * (1 - l.l_discount)) AS total_rev \
             FROM lineitem l \
             INNER JOIN part p ON l.l_partkey = p.p_partkey \
             WHERE l.l_shipdate >= DATE '1995-09-01' \
               AND l.l_shipdate < DATE '1995-10-01'",
            false,
        ),
        (
            "Q19",
            "SELECT SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue \
             FROM lineitem l \
             INNER JOIN part p ON p.p_partkey = l.l_partkey \
             WHERE (p.p_brand = 'Brand#12' \
                    AND (p.p_container = 'SM CASE' OR p.p_container = 'SM PACK') \
                    AND l.l_quantity >= 1 AND l.l_quantity <= 11 \
                    AND p.p_size >= 1 AND p.p_size <= 5 \
                    AND (l.l_shipmode = 'AIR' OR l.l_shipmode = 'AIR REG') \
                    AND l.l_shipinstruct = 'DELIVER IN PERSON') \
                OR (p.p_brand = 'Brand#23' \
                    AND (p.p_container = 'MED BAG' OR p.p_container = 'MED BOX') \
                    AND l.l_quantity >= 10 AND l.l_quantity <= 20 \
                    AND p.p_size >= 1 AND p.p_size <= 10 \
                    AND (l.l_shipmode = 'AIR' OR l.l_shipmode = 'AIR REG') \
                    AND l.l_shipinstruct = 'DELIVER IN PERSON')",
            false,
        ),
    ];

    specs
        .iter()
        .map(|(name, sql, ordered)| {
            if *ordered {
                DiffCase::ordered(*name, *sql)
            } else {
                DiffCase::new(*name, *sql)
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::engine::FloatDivByZero;
    use super::*;

    fn full_caps() -> DialectCapabilities {
        DialectCapabilities {
            supports_unsigned_ints: true,
            supports_tinyint: true,
            supports_opaque_udf: true,
            float_div_by_zero: FloatDivByZero::IeeeNonTrapping,
            slt_engine_tag: "postgresql",
        }
    }

    fn pg_caps() -> DialectCapabilities {
        DialectCapabilities {
            slt_engine_tag: "postgresql",
            ..DialectCapabilities::default()
        }
    }

    #[test]
    fn boundary_and_probe_counts_match_capabilities() {
        let df_boundary = boundary_cases(full_caps());
        assert_eq!(df_boundary.len(), 80);

        let pg_boundary = boundary_cases(pg_caps());
        assert_eq!(pg_boundary.len(), 73);
        assert!(
            pg_boundary
                .iter()
                .all(|c| !c.query.contains("UNSIGNED") && !c.query.contains("double_i64"))
        );

        let df_probes = targeted_optimizer_bug_probes(full_caps());
        assert_eq!(df_probes.len(), 104);

        let pg_probes = targeted_optimizer_bug_probes(pg_caps());
        assert_eq!(pg_probes.len(), 103);
        assert!(pg_probes.iter().all(|c| !c.query.contains("TINYINT")));

        assert_eq!(tpch_smoke_queries().len(), 8);
    }

    #[test]
    fn generators_are_deterministic_and_respect_caps() {
        let a = generate_fuzz_cases(pg_caps(), 42, 50);
        let b = generate_fuzz_cases(pg_caps(), 42, 50);
        assert_eq!(a, b);
        assert!(
            a.iter()
                .all(|c| !c.query.contains("UNSIGNED") && !c.query.contains("double_i64"))
        );

        let chaos = generate_chaos_cases(pg_caps(), 7, 50);
        assert_eq!(chaos.len(), 50);
        assert!(chaos.iter().all(|c| !c.query.contains("TINYINT")));

        let ef = generate_error_free_cases(pg_caps(), 13, 50);
        assert_eq!(ef.len(), 50);
        assert!(
            ef.iter()
                .all(|c| !c.query.contains("UNSIGNED") && !c.query.contains("/ 0.0"))
        );
    }

    #[test]
    fn deterministic_order_by_cases_are_marked_ordered() {
        let boundary = boundary_cases(full_caps());
        let is_ordered = |name: &str| boundary.iter().find(|c| c.name == name).map(|c| c.ordered);
        assert_eq!(is_ordered("float64_order_limit"), Some(true));
        assert_eq!(is_ordered("decimal128_cmp"), Some(true));
        assert_eq!(is_ordered("timestamp_cmp"), Some(true));
        assert_eq!(is_ordered("all_floats_scan"), Some(false));

        let tpch = tpch_smoke_queries();
        let tpch_ordered = |name: &str| tpch.iter().find(|c| c.name == name).map(|c| c.ordered);
        assert_eq!(tpch_ordered("Q1"), Some(true));
        assert_eq!(tpch_ordered("Q12"), Some(true));
        assert_eq!(tpch_ordered("Q3"), Some(false));
        assert_eq!(tpch_ordered("Q5"), Some(false));

        let fuzz = generate_fuzz_cases(full_caps(), 42, 100);
        assert!(
            fuzz.iter()
                .any(|c| c.ordered && c.query.contains("ORDER BY"))
        );
        assert!(fuzz.iter().any(|c| !c.ordered));
    }
}
