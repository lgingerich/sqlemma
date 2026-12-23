#![cfg(test)]

use std::path::PathBuf;
use std::sync::Arc;

use datafusion::arrow::array::{
    ArrayRef, Decimal128Array, Float64Array, Int64Array, Int64Builder, ListBuilder, RecordBatch,
};
use datafusion::arrow::datatypes::{DataType, Field, Schema};
use datafusion::arrow::util::pretty::pretty_format_batches;
use datafusion::common::ScalarValue;
use datafusion::datasource::MemTable;
use datafusion::execution::SessionStateBuilder;
use datafusion::logical_expr::{
    ColumnarValue, Expr, LogicalPlan, LogicalPlanBuilder, ScalarUDF, Sort, SortExpr, Volatility,
    col, create_udf, lit,
};
use datafusion::prelude::SessionContext;
use sqlemma_datafusion::{EquivResult, Guarantee, SqlemmaOptimizerRule, TranslationValidator};

fn api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

/// Format `RecordBatch`es as sorted row strings so bag equivalence is checked deterministically
/// regardless of partition or hash-join output order.
fn sorted_rows(batches: &[RecordBatch]) -> Vec<String> {
    let formatted = pretty_format_batches(batches)
        .expect("format batches")
        .to_string();
    let mut lines: Vec<String> = formatted
        .lines()
        .skip(3) // header border, column names, separator
        .filter(|line| !line.starts_with('+'))
        .map(str::to_owned)
        .collect();
    lines.sort();
    lines
}

fn make_t_table() -> Arc<MemTable> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("a", DataType::Int64, true),
        Field::new("b", DataType::Int64, true),
        Field::new("x", DataType::Float64, true),
        Field::new("y", DataType::Float64, true),
    ]));
    // Includes NULLs, duplicates, 0.0, -0.0, NaN, +Inf, -Inf.
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int64Array::from(vec![
                Some(1),
                Some(2),
                Some(2),
                Some(3),
                Some(4),
                Some(5),
                None,
                Some(6),
                Some(7),
            ])) as ArrayRef,
            Arc::new(Int64Array::from(vec![
                Some(10),
                Some(20),
                Some(20),
                None,
                Some(10),
                Some(30),
                Some(10),
                Some(40),
                Some(50),
            ])) as ArrayRef,
            Arc::new(Float64Array::from(vec![
                Some(2.0),
                Some(4.0),
                Some(4.0),
                Some(0.0),
                Some(-0.0),
                Some(f64::NAN),
                Some(f64::INFINITY),
                Some(1.0),
                None,
            ])) as ArrayRef,
            Arc::new(Float64Array::from(vec![
                Some(1.0),
                Some(2.0),
                Some(2.0),
                Some(0.0),
                Some(0.0),
                Some(1.0),
                Some(2.0),
                Some(0.0), // 1.0 / 0.0 = +Inf > 1.0 (non-trapping IEEE-754!)
                Some(1.0),
            ])) as ArrayRef,
        ],
    )
    .expect("build batch for t");
    Arc::new(MemTable::try_new(schema, vec![vec![batch]]).expect("MemTable t"))
}

fn make_t2_table() -> Arc<MemTable> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("a", DataType::Int64, true),
        Field::new("b", DataType::Int64, true),
    ]));
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int64Array::from(vec![
                Some(1),
                Some(2),
                Some(2),
                Some(4),
                None,
            ])) as ArrayRef,
            Arc::new(Int64Array::from(vec![
                Some(10),
                Some(10),
                Some(99),
                None,
                Some(10),
            ])) as ArrayRef,
        ],
    )
    .expect("build batch for t2");
    Arc::new(MemTable::try_new(schema, vec![vec![batch]]).expect("MemTable t2"))
}

fn make_double_udf() -> ScalarUDF {
    let func = Arc::new(|args: &[ColumnarValue]| {
        let arr = args[0].clone().into_array(1)?;
        let ints = arr
            .as_any()
            .downcast_ref::<Int64Array>()
            .expect("expected Int64Array");
        let out: Int64Array = ints.iter().map(|v| v.map(|n| n.wrapping_mul(2))).collect();
        Ok(ColumnarValue::Array(Arc::new(out) as ArrayRef))
    });
    create_udf(
        "double_i64",
        vec![DataType::Int64],
        DataType::Int64,
        Volatility::Immutable,
        func,
    )
}

fn make_contexts(level: Guarantee) -> (SessionContext, SessionContext, Arc<SqlemmaOptimizerRule>) {
    // Baseline context with no optimizer rules (analyzer / type coercion still runs).
    let base_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![])
        .build();
    let base_ctx = SessionContext::new_with_state(base_state);

    let rule = Arc::new(
        SqlemmaOptimizerRule::spawn(api_bin(), level, 60).expect("spawn SqlemmaOptimizerRule"),
    );
    let opt_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![Arc::clone(&rule) as _])
        .build();
    let opt_ctx = SessionContext::new_with_state(opt_state);

    for ctx in [&base_ctx, &opt_ctx] {
        ctx.register_table("t", make_t_table()).expect("register t");
        ctx.register_table("t1", make_t_table())
            .expect("register t1");
        ctx.register_table("t2", make_t2_table())
            .expect("register t2");
        ctx.register_udf(make_double_udf());
    }
    (base_ctx, opt_ctx, rule)
}

async fn assert_query_equiv(
    base_ctx: &SessionContext,
    opt_ctx: &SessionContext,
    sql: &str,
) -> (LogicalPlan, Vec<String>) {
    let raw_batches = base_ctx
        .sql(sql)
        .await
        .expect("plan raw sql")
        .collect()
        .await
        .expect("exec raw sql");

    let opt_df = opt_ctx.sql(sql).await.expect("plan opt sql");
    let opt_plan = opt_df.clone().into_optimized_plan().expect("optimize plan");
    let opt_batches = opt_df.collect().await.expect("exec opt sql");

    let raw_rows = sorted_rows(&raw_batches);
    let opt_rows = sorted_rows(&opt_batches);
    assert_eq!(
        raw_rows, opt_rows,
        "result mismatch for query:\n  {sql}\nraw: {raw_rows:?}\nopt: {opt_rows:?}"
    );
    (opt_plan, opt_rows)
}

#[tokio::test]
async fn e2e_boolean_and_filter_simplification() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let sql = "SELECT a, b FROM t WHERE (a > 1 AND TRUE) AND (b IS NOT NULL)";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let (_, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report")
        .expect("supported plan");
    assert!(
        !report.trace.is_empty(),
        "expected sqlemma to rewrite boolean/filter query, got empty trace"
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);

    let (_opt_plan, rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    assert_ne!(rows.len(), 0);
}

#[tokio::test]
async fn e2e_left_join_to_inner_and_filter_pushdown() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let sql = "SELECT t1.a, t2.b FROM t1 LEFT JOIN t2 ON t1.a = t2.a WHERE t2.b = 10";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let (rebuilt, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report")
        .expect("supported plan");
    assert!(
        report.trace.iter().any(|s| s.rule == "leftJoinToInner"),
        "expected leftJoinToInner in trace, got: {:?}",
        report.trace
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);
    // Verify the reconstructed DataFusion plan actually contains an Inner Join.
    let plan_str = format!("{}", rebuilt.display_indent());
    assert!(
        plan_str.contains("Inner Join"),
        "expected Inner Join in reconstructed plan:\n{plan_str}"
    );

    let (_opt_plan, rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    assert_ne!(rows.len(), 0);
}

#[tokio::test]
async fn e2e_float64_division_filter_split_at_equiv() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let sql = "SELECT a FROM t WHERE (x / y > 1.0) AND (x > 0.0)";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let (_, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report")
        .expect("supported plan");
    assert!(
        report.trace.iter().any(|s| s.rule == "filterSplit"),
        "expected filterSplit on non-trapping float64 division at Equiv, got: {:?}",
        report.trace
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);
    assert!(report.analyses.error_free);

    let (_opt_plan, rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    // Row with a=6 has x=1.0, y=0.0 -> 1.0 / 0.0 = +Inf > 1.0, so it must be present!
    assert!(
        rows.iter().any(|r| r.contains('6')),
        "expected row a=6 (1.0 / 0.0 = +Inf > 1.0) in results: {rows:?}"
    );
}

#[tokio::test]
async fn e2e_custom_scalar_udf_preserved_as_opaque_op() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let sql = "SELECT a, double_i64(a) AS da FROM t WHERE (double_i64(a) > 2 AND TRUE) AND (b IS NOT NULL)";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let (_, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report")
        .expect("supported plan");
    assert!(
        !report.trace.is_empty(),
        "expected sqlemma to simplify boolean predicate around opaque ScalarUDF"
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);

    let (_opt_plan, rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    assert_ne!(rows.len(), 0);
}

#[tokio::test]
async fn e2e_aggregate_opaque_barrier_optimizes_below() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    // Aggregate is lowered as an opaquePlan barrier; sqlemma optimizes the filter BELOW it.
    let sql = "SELECT b, COUNT(a) AS cnt FROM t WHERE (a > 1 AND TRUE) GROUP BY b";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let (_, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report")
        .expect("supported plan");
    assert!(
        !report.trace.is_empty(),
        "expected sqlemma to optimize below Aggregate opaquePlan barrier, got empty trace"
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);

    let (_opt_plan, rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    assert_ne!(rows.len(), 0);
}

#[tokio::test]
async fn e2e_unsupported_arrow_type_falls_back_gracefully() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    let mut list_builder = ListBuilder::new(Int64Builder::new());
    list_builder.values().append_value(1);
    list_builder.values().append_value(2);
    list_builder.append(true);
    let list_array = Arc::new(list_builder.finish()) as ArrayRef;

    let schema = Arc::new(Schema::new(vec![Field::new(
        "xs",
        list_array.data_type().clone(),
        true,
    )]));
    let batch = RecordBatch::try_new(Arc::clone(&schema), vec![list_array]).expect("list batch");
    let table = Arc::new(MemTable::try_new(schema, vec![vec![batch]]).expect("list MemTable"));

    base_ctx
        .register_table("list_tbl", Arc::clone(&table) as _)
        .expect("register list_tbl");
    opt_ctx
        .register_table("list_tbl", table as _)
        .expect("register list_tbl");

    let sql = "SELECT xs FROM list_tbl";
    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("create logical plan");
    let report = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize_with_report should not error on unsupported type");
    assert!(
        report.is_none(),
        "expected None (graceful no-op) for unsupported Arrow List type"
    );

    let _ = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
}

#[tokio::test]
async fn translation_validator_certifies_join_and_predicate_reordering() {
    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    let mut validator =
        TranslationValidator::spawn(api_bin(), 60).expect("spawn TranslationValidator");

    // 1. Commuted INNER JOIN with swapped equality condition (requires bidirectional search + eqComm)
    let join_ab = base_ctx
        .state()
        .create_logical_plan("SELECT t1.a, t2.b FROM t1 INNER JOIN t2 ON t1.a = t2.a")
        .await
        .expect("join_ab");
    let join_ba = base_ctx
        .state()
        .create_logical_plan("SELECT t1.a, t2.b FROM t2 INNER JOIN t1 ON t2.a = t1.a")
        .await
        .expect("join_ba");
    let rep_join_comm = validator
        .check_equiv(&join_ab, &join_ba)
        .expect("check_equiv commuted inner join");
    assert_eq!(rep_join_comm.result, EquivResult::Equal);

    // 2. Commuted WHERE conjunction and 3-way disjunction odd permutation
    let pred_ab = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t WHERE a = 1 AND b = 10")
        .await
        .expect("pred_ab");
    let pred_ba = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t WHERE b = 10 AND a = 1")
        .await
        .expect("pred_ba");
    let rep_pred_comm = validator
        .check_equiv(&pred_ab, &pred_ba)
        .expect("check_equiv commuted where conjunction");
    assert_eq!(rep_pred_comm.result, EquivResult::Equal);

    let or_123 = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t WHERE a = 1 OR (b = 10 OR a = 2)")
        .await
        .expect("or_123");
    let or_213 = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t WHERE b = 10 OR (a = 1 OR a = 2)")
        .await
        .expect("or_213");
    let rep_or_swap = validator
        .check_equiv(&or_123, &or_213)
        .expect("check_equiv 3-way or permutation");
    assert_eq!(rep_or_swap.result, EquivResult::Equal);
}

#[tokio::test]
async fn translation_validator_certifies_real_rewrites_and_rejects_non_equiv() {
    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    let mut validator =
        TranslationValidator::spawn(api_bin(), 60).expect("spawn TranslationValidator");

    // 1. Stacked filters: Filter(Filter(t, a > 1), b = 10) ≡ Filter(t, a > 1 AND b = 10)
    let scan_t = base_ctx
        .table("t")
        .await
        .expect("table t")
        .into_unoptimized_plan();
    let stacked = LogicalPlanBuilder::from(scan_t.clone())
        .filter(col("t.a").gt(lit(1_i64)))
        .expect("filter 1")
        .filter(col("t.b").eq(lit(10_i64)))
        .expect("filter 2")
        .build()
        .expect("build stacked");
    let merged = LogicalPlanBuilder::from(scan_t.clone())
        .filter(col("t.a").gt(lit(1_i64)).and(col("t.b").eq(lit(10_i64))))
        .expect("filter merged")
        .build()
        .expect("build merged");

    let rep1 = validator
        .check_equiv(&stacked, &merged)
        .expect("check_equiv stacked vs merged");
    assert_eq!(rep1.result, EquivResult::Equal);

    // 2. Filter pushed below INNER JOIN
    let before_push = base_ctx
        .state()
        .create_logical_plan(
            "SELECT t1.a, t2.b FROM t1 INNER JOIN t2 ON t1.a = t2.a WHERE t1.b = 10",
        )
        .await
        .expect("before_push");
    let after_push = base_ctx
        .state()
        .create_logical_plan(
            "SELECT t1.a, t2.b FROM (SELECT * FROM t1 WHERE t1.b = 10) AS t1 INNER JOIN t2 ON t1.a = t2.a",
        )
        .await
        .expect("after_push");
    let rep2 = validator
        .check_equiv(&before_push, &after_push)
        .expect("check_equiv filter push below inner join");
    assert_eq!(rep2.result, EquivResult::Equal);

    // 3. LEFT JOIN with null-rejecting filter vs INNER JOIN
    let before_outer = base_ctx
        .state()
        .create_logical_plan(
            "SELECT t1.a, t2.b FROM t1 LEFT JOIN t2 ON t1.a = t2.a WHERE t2.b = 10",
        )
        .await
        .expect("before_outer");
    let after_inner = base_ctx
        .state()
        .create_logical_plan(
            "SELECT t1.a, t2.b FROM t1 INNER JOIN t2 ON t1.a = t2.a WHERE t2.b = 10",
        )
        .await
        .expect("after_inner");
    let rep3 = validator
        .check_equiv(&before_outer, &after_inner)
        .expect("check_equiv left->inner join");
    assert_eq!(rep3.result, EquivResult::Equal);

    // 4. Non-equivalent plans -> EquivResult::Unknown
    let diff = LogicalPlanBuilder::from(scan_t.clone())
        .filter(Expr::gt(col("t.a"), lit(1_i64)))
        .expect("filter diff")
        .build()
        .expect("build diff");
    let rep4 = validator
        .check_equiv(&diff, &scan_t)
        .expect("check_equiv non-equiv");
    assert_eq!(rep4.result, EquivResult::Unknown);
}

#[tokio::test]
async fn regression_opaque_plan_dedup_key_distinguishes_sort_fetch() {
    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    let mut validator =
        TranslationValidator::spawn(api_bin(), 60).expect("spawn TranslationValidator");

    let scan_t = base_ctx
        .table("t")
        .await
        .expect("table t")
        .into_unoptimized_plan();
    // Non-column sort expression `a + 1` forces lowering through `lower_opaque_plan`.
    let sort_expr = vec![SortExpr::new(col("t.a") + lit(1_i64), true, false)];
    let sort_fetch_5 = LogicalPlan::Sort(Sort {
        expr: sort_expr.clone(),
        input: Arc::new(scan_t.clone()),
        fetch: Some(5),
    });
    let sort_fetch_10 = LogicalPlan::Sort(Sort {
        expr: sort_expr,
        input: Arc::new(scan_t),
        fetch: Some(10),
    });

    let rep = validator
        .check_equiv(&sort_fetch_5, &sort_fetch_10)
        .expect("check_equiv sort fetch=5 vs fetch=10");
    assert_eq!(
        rep.result,
        EquivResult::Unknown,
        "opaque Sort plans with different fetch limits must not deduplicate to the same ID"
    );
}

#[tokio::test]
async fn regression_decimal10_2_filter_false_and_literal_eq() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    let dec_schema = Arc::new(Schema::new(vec![
        Field::new("id", DataType::Int64, true),
        Field::new("d", DataType::Decimal128(10, 2), true),
    ]));
    let dec_array = Decimal128Array::from(vec![Some(100), Some(250), None])
        .with_precision_and_scale(10, 2)
        .expect("decimal128(10, 2) array");
    let batch = RecordBatch::try_new(
        Arc::clone(&dec_schema),
        vec![
            Arc::new(Int64Array::from(vec![Some(1), Some(2), Some(3)])) as ArrayRef,
            Arc::new(dec_array) as ArrayRef,
        ],
    )
    .expect("decimal batch");
    let tbl = Arc::new(MemTable::try_new(dec_schema, vec![vec![batch]]).expect("decimal MemTable"));

    base_ctx
        .register_table("t_dec", Arc::clone(&tbl) as _)
        .expect("register t_dec base");
    opt_ctx
        .register_table("t_dec", tbl as _)
        .expect("register t_dec opt");

    // 1. Filter(Scan(t_dec), FALSE) -> EmptyRelation preserving Decimal128(10, 2) schema
    let scan_dec = base_ctx
        .table("t_dec")
        .await
        .expect("table t_dec")
        .into_unoptimized_plan();
    let filter_false = LogicalPlanBuilder::from(scan_dec.clone())
        .filter(lit(false))
        .expect("filter false")
        .build()
        .expect("build filter false");
    let (rebuilt_false, rep_false) = rule
        .optimize_with_report(&filter_false)
        .expect("optimize filter false")
        .expect("supported plan");
    assert!(
        !rep_false.trace.is_empty(),
        "expected Filter(FALSE) to rewrite to EmptyRelation"
    );
    assert_eq!(
        rebuilt_false.schema().field(1).data_type(),
        &DataType::Decimal128(10, 2)
    );
    let (_plan, rows_false) =
        assert_query_equiv(&base_ctx, &opt_ctx, "SELECT id, d FROM t_dec WHERE FALSE").await;
    assert_eq!(rows_false.len(), 0);

    // 2. Filter(Scan(t_dec), d = Decimal128(100, 10, 2) AND TRUE) preserves Decimal128(10, 2)
    let filter_eq = LogicalPlanBuilder::from(scan_dec)
        .filter(
            col("t_dec.d")
                .eq(Expr::Literal(
                    ScalarValue::Decimal128(Some(100), 10, 2),
                    None,
                ))
                .and(lit(true)),
        )
        .expect("filter dec eq")
        .build()
        .expect("build filter dec eq");
    let (rebuilt_eq, rep_eq) = rule
        .optimize_with_report(&filter_eq)
        .expect("optimize filter dec eq")
        .expect("supported plan");
    assert!(
        !rep_eq.trace.is_empty(),
        "expected AND TRUE simplification on Decimal128(10, 2) filter"
    );
    assert_eq!(
        rebuilt_eq.schema().field(1).data_type(),
        &DataType::Decimal128(10, 2)
    );
    // Execute the optimized plan directly via DataFusion to verify physical planning succeeds.
    let raw_batches = base_ctx
        .execute_logical_plan(filter_eq)
        .await
        .expect("exec raw dec eq")
        .collect()
        .await
        .expect("collect raw dec eq");
    let opt_batches = opt_ctx
        .execute_logical_plan(rebuilt_eq)
        .await
        .expect("exec opt dec eq")
        .collect()
        .await
        .expect("collect opt dec eq");
    assert_eq!(sorted_rows(&raw_batches), sorted_rows(&opt_batches));
    assert_eq!(sorted_rows(&opt_batches).len(), 1);
}

#[tokio::test]
async fn regression_three_way_self_join_and_projection_collision() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    // 1a. Left-deep 3-way self-join `(t JOIN t) JOIN t` with a rewriteable filter
    let sql_self_join = "SELECT t1.a AS a1, t2.a AS a2, t3.a AS a3 \
                         FROM t AS t1 \
                         INNER JOIN t AS t2 ON t1.a = t2.a \
                         INNER JOIN t AS t3 ON t2.a = t3.a \
                         WHERE t1.a > 1 AND TRUE";
    let raw_join = base_ctx
        .state()
        .create_logical_plan(sql_self_join)
        .await
        .expect("plan 3-way self-join");
    let (_, rep_join) = rule
        .optimize_with_report(&raw_join)
        .expect("optimize 3-way self-join")
        .expect("supported plan");
    assert!(
        !rep_join.trace.is_empty(),
        "expected rewrite on 3-way self-join"
    );
    let (_plan, rows_join) = assert_query_equiv(&base_ctx, &opt_ctx, sql_self_join).await;
    assert_ne!(rows_join.len(), 0);

    // 1b. Right-deep 3-way self-join `t JOIN (t JOIN t)` (exercises duplicate column names in right)
    let sql_right_deep = "SELECT t1.a AS a1, j.a2, j.a3 \
                          FROM t AS t1 \
                          INNER JOIN ( \
                              SELECT t2.a AS a2, t3.a AS a3 \
                              FROM t AS t2 INNER JOIN t AS t3 ON t2.a = t3.a \
                          ) AS j ON t1.a = j.a2 \
                          WHERE t1.a > 1 AND TRUE";
    let raw_rd = base_ctx
        .state()
        .create_logical_plan(sql_right_deep)
        .await
        .expect("plan right-deep 3-way self-join");
    let (_, rep_rd) = rule
        .optimize_with_report(&raw_rd)
        .expect("optimize right-deep 3-way self-join")
        .expect("supported plan");
    assert!(
        !rep_rd.trace.is_empty(),
        "expected rewrite on right-deep 3-way self-join"
    );
    let (_plan, rows_rd) = assert_query_equiv(&base_ctx, &opt_ctx, sql_right_deep).await;
    assert_ne!(rows_rd.len(), 0);

    // 2. Unqualified-vs-qualified projection/join collision
    let sql_unqual_join = "SELECT q.a AS qa, t.a AS ta \
                           FROM (SELECT a + 1 AS a FROM t) AS q \
                           INNER JOIN t ON q.a = t.a \
                           WHERE q.a > 1 AND TRUE";
    let raw_uq = base_ctx
        .state()
        .create_logical_plan(sql_unqual_join)
        .await
        .expect("plan unqual join");
    let (_, rep_uq) = rule
        .optimize_with_report(&raw_uq)
        .expect("optimize unqual join")
        .expect("supported plan");
    assert!(
        !rep_uq.trace.is_empty(),
        "expected rewrite on unqualified-vs-qualified join"
    );
    let (_plan, rows_uq) = assert_query_equiv(&base_ctx, &opt_ctx, sql_unqual_join).await;
    assert_ne!(rows_uq.len(), 0);

    // Direct projection with unqualified `a` + qualified `t.a` after optimizer rewrite
    let scan_t = base_ctx
        .table("t")
        .await
        .expect("table t")
        .into_unoptimized_plan();
    let proj_plan = LogicalPlanBuilder::from(scan_t)
        .filter(col("t.a").gt(lit(1_i64)).and(lit(true)))
        .expect("filter")
        .project(vec![col("t.a"), (col("t.a") + lit(1_i64)).alias("a_plus")])
        .expect("project")
        .build()
        .expect("build proj_plan");
    let (rebuilt_proj, rep_p) = rule
        .optimize_with_report(&proj_plan)
        .expect("optimize proj_plan")
        .expect("supported");
    assert!(
        !rep_p.trace.is_empty(),
        "expected rewrite on direct projection plan"
    );
    let raw_b = base_ctx
        .execute_logical_plan(proj_plan)
        .await
        .expect("exec raw proj")
        .collect()
        .await
        .expect("collect raw proj");
    let opt_b = opt_ctx
        .execute_logical_plan(rebuilt_proj)
        .await
        .expect("exec opt proj")
        .collect()
        .await
        .expect("collect opt proj");
    assert_eq!(sorted_rows(&raw_b), sorted_rows(&opt_b));
}

#[tokio::test]
async fn e2e_correlated_exists_decorrelates_to_semi_join() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let sql = "SELECT t1.a FROM t1 WHERE EXISTS (SELECT t2.a FROM t2 WHERE t2.a = t1.a) AND TRUE";

    let raw_plan = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("plan correlated subquery");

    let mut ctx = sqlemma_datafusion::TranslationContext::new();
    let (plan_json, _) =
        sqlemma_datafusion::lower_plan(&mut ctx, &raw_plan).expect("lower correlated EXISTS");
    let s = plan_json.as_value().to_string();
    assert!(
        !s.contains("\"opaquePlan\"") && !s.contains("\"opaqueOp\"") && s.contains("\"quant\""),
        "expected native quant lowering for correlated EXISTS, got: {s}"
    );

    let (rebuilt, report) = rule
        .optimize_with_report(&raw_plan)
        .expect("optimize correlated subquery")
        .expect("supported correlated EXISTS");
    assert!(
        report.trace.iter().any(|st| st.rule == "decorrelate"),
        "expected decorrelate in trace, got: {:?}",
        report.trace
    );
    assert_eq!(report.guarantee, Guarantee::Equiv);
    let plan_str = format!("{}", rebuilt.display_indent());
    assert!(
        plan_str.contains("LeftSemi Join") && !plan_str.contains("Exists"),
        "expected correlated EXISTS to decorrelate into LeftSemi Join, got:\n{plan_str}"
    );

    let default_ctx = SessionContext::new();
    default_ctx
        .register_table("t1", make_t_table())
        .expect("register t1");
    default_ctx
        .register_table("t2", make_t2_table())
        .expect("register t2");
    assert_query_equiv(&default_ctx, &opt_ctx, sql).await;
}

#[tokio::test]
async fn e2e_native_scalar_exprs_case_between_inlist_is_truth_and_udfs() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    let queries = [
        // IS [NOT] TRUE / FALSE / UNKNOWN
        "SELECT a FROM t WHERE ((a > 2) IS TRUE) AND ((b = 10) IS NOT FALSE) AND ((a = 3) IS NOT UNKNOWN)",
        "SELECT a FROM t WHERE ((a > 2) IS FALSE) OR ((b = 10) IS UNKNOWN) OR ((a = 1) IS NOT TRUE)",
        // Searched & simple CASE (with dead branch TRUE simplification)
        "SELECT a, CASE WHEN TRUE THEN b ELSE a END, CASE a WHEN 1 THEN 100 WHEN 2 THEN 200 ELSE 0 END FROM t WHERE (a > 0) AND TRUE",
        // BETWEEN / NOT BETWEEN
        "SELECT a, b FROM t WHERE (a BETWEEN 2 AND 5) AND TRUE",
        "SELECT a, b FROM t WHERE (a NOT BETWEEN 2 AND 5) AND TRUE",
        // IN list / NOT IN list
        "SELECT a, b FROM t WHERE (a IN (1, 3, 5)) AND TRUE",
        "SELECT a, b FROM t WHERE (a NOT IN (1, 3, 5)) AND TRUE",
        // COALESCE, NVL, NULLIF, ABS (UPPER/LOWER stay opaqueOp for Unicode fidelity, tested below)
        "SELECT COALESCE(NULL, a, 0), NVL(a, 99), NULLIF(a, 2), ABS(a - 3), ABS(x) FROM t WHERE (a IS NOT NULL) AND TRUE",
    ];

    for sql in queries {
        let raw_plan = base_ctx
            .state()
            .create_logical_plan(sql)
            .await
            .expect("create logical plan");

        // Verify lowering produces ZERO opaqueOp nodes.
        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) =
            sqlemma_datafusion::lower_plan(&mut ctx, &raw_plan).expect("lower plan");
        let serialized = plan_json.as_value().to_string();
        assert!(
            !serialized.contains("\"opaqueOp\""),
            "expected zero opaqueOp for query `{sql}`, got: {serialized}"
        );

        let (_, report) = rule
            .optimize_with_report(&raw_plan)
            .expect("optimize_with_report")
            .expect("supported plan");
        assert_eq!(report.guarantee, Guarantee::Equiv);

        let (_opt_plan, _rows) = assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    }

    // NVL2: DataFusion's unoptimized physical planner requires NVL2 to be lowered to CASE,
    // which sqlemma's native `ite` lowering does automatically. Compare against default ctx.
    let sql_nvl2 = "SELECT NVL2(a, b, -1) FROM t WHERE (a IS NOT NULL OR b > 0) AND TRUE";
    let raw_nvl2 = base_ctx
        .state()
        .create_logical_plan(sql_nvl2)
        .await
        .expect("plan nvl2");
    let mut ctx_nvl2 = sqlemma_datafusion::TranslationContext::new();
    let (json_nvl2, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_nvl2, &raw_nvl2).expect("lower nvl2");
    assert!(
        !json_nvl2.as_value().to_string().contains("\"opaqueOp\""),
        "expected zero opaqueOp for NVL2"
    );
    let default_ctx = SessionContext::new();
    default_ctx
        .register_table("t", make_t_table())
        .expect("register t");
    assert_query_equiv(&default_ctx, &opt_ctx, sql_nvl2).await;
}

#[tokio::test]
async fn e2e_native_values_and_expression_sort() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    // Native VALUES + DISTINCT on 1-row VALUES simplified by sqlemma (`distinctValues`).
    let sql_values_distinct = "SELECT DISTINCT * FROM (VALUES (1, 10))";
    let raw_vd = base_ctx
        .state()
        .create_logical_plan(sql_values_distinct)
        .await
        .expect("plan values distinct");
    let mut ctx = sqlemma_datafusion::TranslationContext::new();
    let (json_vd, _) = sqlemma_datafusion::lower_plan(&mut ctx, &raw_vd).expect("lower values");
    assert!(
        !json_vd.as_value().to_string().contains("\"opaquePlan\""),
        "expected Values to lower natively without opaquePlan"
    );
    let (_, rep_vd) = rule
        .optimize_with_report(&raw_vd)
        .expect("optimize values distinct")
        .expect("supported");
    assert!(
        !rep_vd.trace.is_empty(),
        "expected sqlemma to simplify DISTINCT over 1-row VALUES"
    );
    // Execute optimized plan (sqlemma eliminated DISTINCT, so even with no other rules it runs!)
    // and compare against default SessionContext.
    let default_ctx = SessionContext::new();
    let expected_batches = default_ctx
        .sql(sql_values_distinct)
        .await
        .expect("plan default")
        .collect()
        .await
        .expect("exec default");
    let opt_batches = opt_ctx
        .sql(sql_values_distinct)
        .await
        .expect("plan opt")
        .collect()
        .await
        .expect("exec opt");
    assert_eq!(sorted_rows(&expected_batches), sorted_rows(&opt_batches));

    // Multi-row VALUES with NULLs and filter
    let sql_values_multi = "SELECT column1, column2 FROM (VALUES (1, 10), (2, NULL), (NULL, 30)) WHERE (column1 > 0) AND TRUE";
    assert_query_equiv(&base_ctx, &opt_ctx, sql_values_multi).await;

    // Expression Sort (`ORDER BY a + b DESC LIMIT 3`) lowers natively without opaquePlan.
    let sql_expr_sort =
        "SELECT a, b FROM t WHERE (a IS NOT NULL) AND TRUE ORDER BY a + b DESC LIMIT 3";
    let raw_es = base_ctx
        .state()
        .create_logical_plan(sql_expr_sort)
        .await
        .expect("plan expr sort");
    let mut ctx_es = sqlemma_datafusion::TranslationContext::new();
    let (json_es, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_es, &raw_es).expect("lower expr sort");
    assert!(
        !json_es.as_value().to_string().contains("\"opaquePlan\""),
        "expected expression Sort to lower natively without opaquePlan, got: {}",
        json_es.as_value()
    );
    let (_, rep_es) = rule
        .optimize_with_report(&raw_es)
        .expect("optimize expr sort")
        .expect("supported");
    assert!(
        !rep_es.trace.is_empty(),
        "expected sqlemma to rewrite expression sort query"
    );
    assert_query_equiv(&base_ctx, &opt_ctx, sql_expr_sort).await;
}

#[tokio::test]
async fn e2e_right_join_and_using() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    // 1. RIGHT JOIN + null-rejecting WHERE converts to INNER JOIN via leftJoinToInner!
    let sql_right = "SELECT t1.a, t2.b FROM t1 RIGHT JOIN t2 ON t1.a = t2.a WHERE t1.b = 10";
    let raw_right = base_ctx
        .state()
        .create_logical_plan(sql_right)
        .await
        .expect("plan right join");
    let mut ctx_r = sqlemma_datafusion::TranslationContext::new();
    let (json_r, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_r, &raw_right).expect("lower right join");
    assert!(
        !json_r.as_value().to_string().contains("\"opaquePlan\""),
        "expected RIGHT JOIN to lower natively"
    );
    let (_, rep_r) = rule
        .optimize_with_report(&raw_right)
        .expect("optimize right join")
        .expect("supported");
    assert!(
        rep_r.trace.iter().any(|s| s.rule == "leftJoinToInner"),
        "expected RIGHT JOIN + null-rejecting WHERE to trigger leftJoinToInner, got: {:?}",
        rep_r.trace
    );
    assert_query_equiv(&base_ctx, &opt_ctx, sql_right).await;

    // 2. JOIN ... USING (a)
    let sql_using = "SELECT t1.a, t1.b, t2.b AS b2 FROM t1 LEFT JOIN t2 USING (a) WHERE t2.b = 10";
    let raw_using = base_ctx
        .state()
        .create_logical_plan(sql_using)
        .await
        .expect("plan join using");
    let mut ctx_u = sqlemma_datafusion::TranslationContext::new();
    let (json_u, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_u, &raw_using).expect("lower join using");
    assert!(
        !json_u.as_value().to_string().contains("\"opaquePlan\""),
        "expected JOIN USING to lower natively"
    );
    assert_query_equiv(&base_ctx, &opt_ctx, sql_using).await;
}

#[tokio::test]
async fn e2e_semi_anti_mark_and_null_aware_joins() {
    use datafusion::common::NullEquality;
    use datafusion::logical_expr::logical_plan::builder::build_join_schema;
    use datafusion::logical_expr::{Join, JoinConstraint, JoinType};

    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let t1_plan = base_ctx
        .table("t1")
        .await
        .expect("t1")
        .into_unoptimized_plan();
    let t2_plan = base_ctx
        .table("t2")
        .await
        .expect("t2")
        .into_unoptimized_plan();

    for (jt, null_aware, expected_kind) in [
        (JoinType::RightSemi, false, "\"semi\""),
        (JoinType::RightAnti, false, "\"anti\""),
        (JoinType::LeftMark, false, "\"mark2\""),
        (JoinType::RightMark, false, "\"mark2\""),
        (JoinType::LeftAnti, true, "\"antiNA\""),
        (JoinType::LeftMark, true, "\"mark\""),
    ] {
        let schema = Arc::new(
            build_join_schema(t1_plan.schema().as_ref(), t2_plan.schema().as_ref(), &jt)
                .expect("build join schema"),
        );
        let join_plan = LogicalPlan::Join(Join {
            left: Arc::new(t1_plan.clone()),
            right: Arc::new(t2_plan.clone()),
            on: vec![(col("t1.a"), col("t2.a"))],
            filter: None,
            join_type: jt,
            join_constraint: JoinConstraint::On,
            schema,
            null_equality: NullEquality::NullEqualsNothing,
            null_aware,
            null_aware_value_keys: usize::from(null_aware),
        });
        // Add a redundant `AND TRUE` filter on top so sqlemma rewrites and reconstructs the join.
        let wrapped = LogicalPlanBuilder::from(join_plan)
            .filter(lit(true).and(lit(true)))
            .expect("filter")
            .build()
            .expect("build");

        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) =
            sqlemma_datafusion::lower_plan(&mut ctx, &wrapped).expect("lower join");
        let s = plan_json.as_value().to_string();
        assert!(
            !s.contains("\"opaquePlan\"") && s.contains(expected_kind),
            "expected native {expected_kind} for {jt:?} (null_aware={null_aware}), got: {s}"
        );

        let (rebuilt, report) = rule
            .optimize_with_report(&wrapped)
            .expect("optimize join")
            .expect("supported");
        assert!(
            !report.trace.is_empty(),
            "expected sqlemma to rewrite filter above {jt:?}"
        );

        let raw_b = base_ctx
            .execute_logical_plan(wrapped)
            .await
            .expect("exec raw join")
            .collect()
            .await
            .expect("collect raw join");
        let opt_b = opt_ctx
            .execute_logical_plan(rebuilt)
            .await
            .expect("exec opt join")
            .collect()
            .await
            .expect("collect opt join");
        assert_eq!(
            sorted_rows(&raw_b),
            sorted_rows(&opt_b),
            "result mismatch for {jt:?} (null_aware={null_aware})"
        );
    }
}

#[tokio::test]
async fn e2e_native_aggregate_and_having_filter_pushdown() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    // 1. HAVING on a grouping key pushes below Aggregate via `filterPushAggregate` at Equiv
    //    when all aggregates are error-free (`COUNT`, `AVG`, `MIN`, `MAX`).
    let sql_having = "SELECT b, COUNT(*) AS cnt, AVG(a) AS av, MIN(a) AS mn, MAX(a) AS mx FROM t GROUP BY b HAVING b = 10";
    let raw_having = base_ctx
        .state()
        .create_logical_plan(sql_having)
        .await
        .expect("plan having");
    let mut ctx_h = sqlemma_datafusion::TranslationContext::new();
    let (json_h, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_h, &raw_having).expect("lower having");
    let s_h = json_h.as_value().to_string();
    assert!(
        !s_h.contains("\"opaquePlan\"") && s_h.contains("\"aggregate\""),
        "expected native aggregate lowering, got: {s_h}"
    );
    let (_, rep_h) = rule
        .optimize_with_report(&raw_having)
        .expect("optimize having")
        .expect("supported");
    assert!(
        rep_h
            .trace
            .iter()
            .any(|st| st.rule == "filterPushAggregate"),
        "expected filterPushAggregate in trace, got: {:?}",
        rep_h.trace
    );
    assert_eq!(rep_h.guarantee, Guarantee::Equiv);
    assert_query_equiv(&base_ctx, &opt_ctx, sql_having).await;

    // 2. Scalar aggregate (including SUM and float MIN/MAX), expression GROUP BY,
    //    FILTER (WHERE ...), and COUNT(DISTINCT a).
    let agg_queries = [
        "SELECT b, COUNT(*), SUM(a), AVG(a), MIN(x), MAX(x) FROM t GROUP BY b HAVING b = 10",
        "SELECT COUNT(*), COUNT(a), SUM(a), AVG(a), MIN(b), MAX(b) FROM t WHERE (a > 0) AND TRUE",
        "SELECT a + 1 AS k, SUM(b), COUNT(a) FILTER (WHERE b > 10) FROM t WHERE (a IS NOT NULL) AND TRUE GROUP BY a + 1",
        "SELECT b, COUNT(DISTINCT a) FROM t WHERE (b IS NOT NULL) AND TRUE GROUP BY b",
    ];
    let default_ctx = SessionContext::new();
    default_ctx
        .register_table("t", make_t_table())
        .expect("register t");
    for sql in agg_queries {
        let raw_plan = base_ctx
            .state()
            .create_logical_plan(sql)
            .await
            .expect("plan agg");
        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) =
            sqlemma_datafusion::lower_plan(&mut ctx, &raw_plan).expect("lower agg");
        assert!(
            !plan_json.as_value().to_string().contains("\"opaquePlan\""),
            "expected native aggregate without opaquePlan for `{sql}`, got: {}",
            plan_json.as_value()
        );
        let (_, rep) = rule
            .optimize_with_report(&raw_plan)
            .expect("optimize agg")
            .expect("supported");
        assert_eq!(rep.guarantee, Guarantee::Equiv);
        assert_query_equiv(&default_ctx, &opt_ctx, sql).await;
    }
}

#[tokio::test]
async fn e2e_native_window_filter_push_and_drop() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);

    // 1. Filter on common PARTITION BY column pushes below Window via `filterPushWindow`!
    let sql_push = "SELECT a, b, rn FROM (SELECT a, b, ROW_NUMBER() OVER (PARTITION BY b ORDER BY a) AS rn FROM t) WHERE b = 10";
    let raw_push = base_ctx
        .state()
        .create_logical_plan(sql_push)
        .await
        .expect("plan window push");
    let mut ctx_p = sqlemma_datafusion::TranslationContext::new();
    let (json_p, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_p, &raw_push).expect("lower window push");
    let s_p = json_p.as_value().to_string();
    assert!(
        !s_p.contains("\"opaquePlan\"") && s_p.contains("\"window\""),
        "expected native window lowering, got: {s_p}"
    );
    let (_, rep_p) = rule
        .optimize_with_report(&raw_push)
        .expect("optimize window push")
        .expect("supported");
    assert!(
        rep_p.trace.iter().any(|st| st.rule == "filterPushWindow"),
        "expected filterPushWindow in trace, got: {:?}",
        rep_p.trace
    );
    assert_eq!(rep_p.guarantee, Guarantee::Equiv);
    assert_query_equiv(&base_ctx, &opt_ctx, sql_push).await;

    // 2. Unused window column is dropped completely via `projectDropWindow`!
    let sql_drop = "SELECT a, b FROM (SELECT a, b, ROW_NUMBER() OVER (PARTITION BY b ORDER BY a) AS rn FROM t)";
    let raw_drop = base_ctx
        .state()
        .create_logical_plan(sql_drop)
        .await
        .expect("plan window drop");
    let (rebuilt_drop, rep_d) = rule
        .optimize_with_report(&raw_drop)
        .expect("optimize window drop")
        .expect("supported");
    assert!(
        rep_d.trace.iter().any(|st| st.rule == "projectDropWindow"),
        "expected projectDropWindow in trace, got: {:?}",
        rep_d.trace
    );
    assert!(
        !format!("{}", rebuilt_drop.display_indent()).contains("WindowAggr"),
        "expected WindowAggr to be eliminated, got:\n{}",
        rebuilt_drop.display_indent()
    );
    assert_query_equiv(&base_ctx, &opt_ctx, sql_drop).await;

    // 3. RANK, DENSE_RANK, COUNT(*), SUM with ROWS frame, and expression PARTITION BY / ORDER BY
    let win_queries = [
        "SELECT a, b, RANK() OVER (PARTITION BY b ORDER BY a), DENSE_RANK() OVER (PARTITION BY b ORDER BY a), COUNT(*) OVER (PARTITION BY b) FROM t WHERE (a IS NOT NULL) AND TRUE",
        "SELECT a, b, SUM(a) OVER (PARTITION BY b ORDER BY a ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM t WHERE (a IS NOT NULL) AND TRUE",
        "SELECT a, b, ROW_NUMBER() OVER (PARTITION BY b + 1 ORDER BY a - 1 DESC) FROM t WHERE (a IS NOT NULL) AND TRUE",
    ];
    for sql in win_queries {
        let raw_plan = base_ctx
            .state()
            .create_logical_plan(sql)
            .await
            .expect("plan win");
        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) =
            sqlemma_datafusion::lower_plan(&mut ctx, &raw_plan).expect("lower win");
        assert!(
            !plan_json.as_value().to_string().contains("\"opaquePlan\""),
            "expected native window without opaquePlan for `{sql}`, got: {}",
            plan_json.as_value()
        );
        let (_, rep) = rule
            .optimize_with_report(&raw_plan)
            .expect("optimize win")
            .expect("supported");
        assert_eq!(rep.guarantee, Guarantee::Equiv);
        assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
    }
}

#[tokio::test]
async fn e2e_native_subqueries() {
    let (base_ctx, _opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let default_ctx = SessionContext::new();
    default_ctx
        .register_table("t", make_t_table())
        .expect("register t");
    default_ctx
        .register_table("t1", make_t_table())
        .expect("register t1");
    default_ctx
        .register_table("t2", make_t2_table())
        .expect("register t2");

    // 1. Subqueries: NOT EXISTS, IN subquery, NOT IN subquery, scalar subquery
    let subquery_sqls = [
        "SELECT t1.a FROM t1 WHERE NOT EXISTS (SELECT t2.a FROM t2 WHERE t2.a = t1.a)",
        "SELECT t1.a FROM t1 WHERE t1.a IN (SELECT t2.a FROM t2 WHERE t2.b = 10)",
        "SELECT t1.a FROM t1 WHERE t1.a NOT IN (SELECT t2.a FROM t2 WHERE t2.a IS NOT NULL)",
        "SELECT t1.a FROM t1 WHERE t1.a = (SELECT MIN(t2.a) FROM t2) AND TRUE",
    ];
    // For subqueries that sqlemma leaves as subqueries (e.g. scalar aggregate subquery),
    // pair SqlemmaOptimizerRule with DataFusion's default optimizer rules so the physical
    // planner can execute any remaining subquery nodes.
    let mut combined_rules = vec![Arc::clone(&rule) as _];
    combined_rules.extend(SessionContext::new().state().optimizer().rules.clone());
    let combined_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(combined_rules)
        .build();
    let combined_ctx = SessionContext::new_with_state(combined_state);
    combined_ctx
        .register_table("t", make_t_table())
        .expect("register t");
    combined_ctx
        .register_table("t1", make_t_table())
        .expect("register t1");
    combined_ctx
        .register_table("t2", make_t2_table())
        .expect("register t2");

    for sql in subquery_sqls {
        let raw_plan = base_ctx
            .state()
            .create_logical_plan(sql)
            .await
            .expect("plan subquery");
        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) =
            sqlemma_datafusion::lower_plan(&mut ctx, &raw_plan).expect("lower subquery");
        let s = plan_json.as_value().to_string();
        assert!(
            !s.contains("\"opaquePlan\"") && !s.contains("\"opaqueOp\""),
            "expected native subquery lowering for `{sql}`, got: {s}"
        );
        if let Some((_rebuilt, rep)) = rule
            .optimize_with_report(&raw_plan)
            .expect("optimize subquery")
        {
            assert_eq!(rep.guarantee, Guarantee::Equiv);
            assert_query_equiv(&default_ctx, &combined_ctx, sql).await;
        }
    }
}

#[tokio::test]
async fn e2e_native_materialized_cte_and_recursive_query() {
    use datafusion::logical_expr::{
        MaterializedCte, MaterializedCteId, MaterializedCtePlan, MaterializedCteScan,
    };

    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let default_ctx = SessionContext::new();
    default_ctx
        .register_table("t", make_t_table())
        .expect("register t");

    // 1. Materialized CTE (`MaterializedCtePlan::Cte` + `Scan`) lowers to `letRel`/`relRef`
    let cte_body = base_ctx
        .state()
        .create_logical_plan("SELECT a, b FROM t WHERE (a > 1) AND TRUE")
        .await
        .expect("plan cte body");
    let cte_id = MaterializedCteId::next();
    let scan1 = LogicalPlan::MaterializedCte(MaterializedCtePlan::Scan(MaterializedCteScan {
        id: cte_id,
        name: "c".to_owned(),
        schema: Arc::clone(cte_body.schema()),
    }));
    let scan2 = LogicalPlan::MaterializedCte(MaterializedCtePlan::Scan(MaterializedCteScan {
        id: cte_id,
        name: "c".to_owned(),
        schema: Arc::clone(cte_body.schema()),
    }));
    let continuation = LogicalPlanBuilder::from(scan1)
        .alias("c1")
        .expect("alias c1")
        .join(
            LogicalPlanBuilder::from(scan2)
                .alias("c2")
                .expect("alias c2")
                .build()
                .expect("build c2"),
            datafusion::logical_expr::JoinType::Inner,
            (vec!["c1.a"], vec!["c2.a"]),
            None,
        )
        .expect("join cte scans")
        .project(vec![col("c1.a"), col("c2.b")])
        .expect("project cte join")
        .build()
        .expect("build continuation");
    let raw_cte = LogicalPlan::MaterializedCte(MaterializedCtePlan::Cte(MaterializedCte {
        id: cte_id,
        name: "c".to_owned(),
        cte: Arc::new(cte_body),
        continuation: Arc::new(continuation),
    }));

    let mut ctx_cte = sqlemma_datafusion::TranslationContext::new();
    let (json_cte, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_cte, &raw_cte).expect("lower materialized cte");
    let s_cte = json_cte.as_value().to_string();
    assert!(
        !s_cte.contains("\"opaquePlan\"") && s_cte.contains("\"letRel\""),
        "expected native letRel lowering for MATERIALIZED CTE, got: {s_cte}"
    );
    let (rebuilt_cte, rep_cte) = rule
        .optimize_with_report(&raw_cte)
        .expect("optimize cte")
        .expect("supported");
    assert!(
        !rep_cte.trace.is_empty(),
        "expected sqlemma to optimize inside/around MaterializedCte"
    );
    assert_eq!(rep_cte.guarantee, Guarantee::Equiv);

    let raw_b = base_ctx
        .execute_logical_plan(raw_cte)
        .await
        .expect("exec raw cte")
        .collect()
        .await
        .expect("collect raw cte");
    let opt_b = opt_ctx
        .execute_logical_plan(rebuilt_cte)
        .await
        .expect("exec opt cte")
        .collect()
        .await
        .expect("collect opt cte");
    assert_eq!(sorted_rows(&raw_b), sorted_rows(&opt_b));

    // 2. Recursive CTE (`WITH RECURSIVE ...`) lowers to `letRec`/`relRef`
    let sql_rec = "WITH RECURSIVE r(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM r WHERE (n < 5) AND TRUE) SELECT n FROM r";
    let raw_rec = base_ctx
        .state()
        .create_logical_plan(sql_rec)
        .await
        .expect("plan recursive cte");
    let mut ctx_rec = sqlemma_datafusion::TranslationContext::new();
    let (json_rec, _) =
        sqlemma_datafusion::lower_plan(&mut ctx_rec, &raw_rec).expect("lower recursive cte");
    let s_rec = json_rec.as_value().to_string();
    assert!(
        !s_rec.contains("\"opaquePlan\"") && s_rec.contains("\"letRec\""),
        "expected native letRec lowering for WITH RECURSIVE, got: {s_rec}"
    );
    let (_, rep_rec) = rule
        .optimize_with_report(&raw_rec)
        .expect("optimize recursive cte")
        .expect("supported");
    assert_eq!(rep_rec.guarantee, Guarantee::Equiv);
    assert_query_equiv(&default_ctx, &opt_ctx, sql_rec).await;
}

#[tokio::test]
async fn datafusion_adapter_rejects_postgres_dialect_client() {
    use sqlemma_client::{Client, ClientError};
    use sqlemma_datafusion::{AdapterError, SqlemmaOptimizerRule, TranslationValidator};

    let (base_ctx, _, _) = make_contexts(Guarantee::Equiv);
    let plan = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t1 WHERE TRUE")
        .await
        .expect("plan");

    let mut pg_client = Client::spawn(api_bin()).expect("spawn default postgres client");
    assert_eq!(pg_client.hello().dialect, "postgres");

    let opt_err =
        SqlemmaOptimizerRule::optimize_with_client(&mut pg_client, &plan, Guarantee::Equiv, 20)
            .expect_err("optimizer must reject postgres dialect client");
    assert!(
        matches!(
            opt_err,
            AdapterError::Client(ClientError::DialectMismatch { ref expected, ref got })
                if expected == "datafusion" && got == "postgres"
        ),
        "unexpected optimizer error: {opt_err:?}"
    );

    let val_err = TranslationValidator::check_equiv_with_client(&mut pg_client, &plan, &plan, 20)
        .expect_err("validator must reject postgres dialect client");
    assert!(
        matches!(
            val_err,
            AdapterError::Client(ClientError::DialectMismatch { ref expected, ref got })
                if expected == "datafusion" && got == "postgres"
        ),
        "unexpected validator error: {val_err:?}"
    );
}

fn register_wave2_extra_tables(ctx: &SessionContext) {
    use std::sync::Arc;

    use datafusion::arrow::array::{Decimal128Array, Int32Array};
    use datafusion::arrow::datatypes::{DataType, Field, Schema};
    use datafusion::arrow::record_batch::RecordBatch;
    use datafusion::datasource::MemTable;

    // `t_div(x INT, y INT)` with `(5, 0)` and `(NULL, 2)`, `t_empty(a INT)`,
    // and `t_dec(d DECIMAL(10, 2))`.
    let div_schema = Arc::new(Schema::new(vec![
        Field::new("x", DataType::Int32, true),
        Field::new("y", DataType::Int32, true),
    ]));
    let div_batch = RecordBatch::try_new(
        Arc::clone(&div_schema),
        vec![
            Arc::new(Int32Array::from(vec![Some(5), None])),
            Arc::new(Int32Array::from(vec![Some(0), Some(2)])),
        ],
    )
    .expect("div batch");
    ctx.register_table(
        "t_div",
        Arc::new(MemTable::try_new(div_schema, vec![vec![div_batch]]).expect("t_div")),
    )
    .expect("register t_div");

    let empty_schema = Arc::new(Schema::new(vec![Field::new("a", DataType::Int32, true)]));
    ctx.register_table(
        "t_empty",
        Arc::new(MemTable::try_new(empty_schema, vec![vec![]]).expect("t_empty")),
    )
    .expect("register t_empty");

    let dec_schema = Arc::new(Schema::new(vec![Field::new(
        "d",
        DataType::Decimal128(10, 2),
        true,
    )]));
    let dec_batch = RecordBatch::try_new(
        Arc::clone(&dec_schema),
        vec![Arc::new(
            Decimal128Array::from(vec![Some(100), None])
                .with_precision_and_scale(10, 2)
                .expect("dec array"),
        )],
    )
    .expect("dec batch");
    ctx.register_table(
        "t_dec",
        Arc::new(MemTable::try_new(dec_schema, vec![vec![dec_batch]]).expect("t_dec")),
    )
    .expect("register t_dec");
}

#[tokio::test]
async fn adversarial_wave2_optimizer_soundness_regressions() {
    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);
    register_wave2_extra_tables(&opt_ctx);

    // 1. Lazy CASE -> COALESCE must NOT introduce eager DivideByZero in DataFusion.
    assert_query_equiv(
        &base_ctx,
        &opt_ctx,
        "SELECT CASE WHEN x IS NULL THEN 10 / y ELSE x END FROM t_div",
    )
    .await;

    // 2. Correlated opaquePlan (dynamic LIMIT t1.a) must be rejected cleanly by lower_plan
    //    and left untouched by SqlemmaOptimizerRule (never hoisted into a broken LeftSemi join).
    let corr_lim_plan = base_ctx
        .state()
        .create_logical_plan("SELECT t1.a FROM t1 WHERE EXISTS (SELECT t2.a FROM t2 LIMIT t1.a)")
        .await;
    if let Ok(plan) = corr_lim_plan {
        let mut lctx = sqlemma_datafusion::TranslationContext::new();
        assert!(
            sqlemma_datafusion::lower_plan(&mut lctx, &plan).is_err(),
            "correlated opaquePlan must not lower as uncorrelated"
        );
        assert!(
            rule.optimize_with_report(&plan)
                .expect("optimizer should skip gracefully")
                .is_none()
        );
    }

    // 3. FILTER (WHERE ...) guarding fallible aggregate and window arguments must preserve
    //    DataFusion's exact error behavior when an unrelated rewrite triggers reconstruction.
    assert_query_equiv(
        &base_ctx,
        &opt_ctx,
        "SELECT SUM(10 / y) FILTER (WHERE y <> 0) FROM t_div WHERE TRUE",
    )
    .await;
    let win_sql = "SELECT SUM(10 / y) FILTER (WHERE y <> 0) OVER () FROM t_div WHERE TRUE";
    let base_win = base_ctx
        .sql(win_sql)
        .await
        .expect("base win")
        .collect()
        .await;
    let opt_win = opt_ctx.sql(win_sql).await.expect("opt win").collect().await;
    assert_eq!(
        base_win.is_err(),
        opt_win.is_err(),
        "window FILTER error behavior must match baseline DataFusion"
    );

    // 4. NULLIF(d, d) = d on Decimal128(10, 2) must align NULL literal type cleanly.
    assert_query_equiv(&base_ctx, &opt_ctx, "SELECT NULLIF(d, d) = d FROM t_dec").await;
}

#[tokio::test]
async fn adversarial_wave2_reconstruct_fallible_join_filter_regression() {
    use datafusion::common::tree_node::TreeNode;
    use datafusion::logical_expr::LogicalPlan;

    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);

    // Reconstructing a `join` JSON node with a fallible equality predicate must NOT promote
    // it into eager HashJoin `Join::on` keys (must stay in `Join::filter`).
    let mut jctx = sqlemma_datafusion::TranslationContext::new();
    let t_div_plan = base_ctx
        .state()
        .create_logical_plan("SELECT x, y FROM t_div")
        .await
        .expect("plan t_div");
    let t_empty_plan = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t_empty")
        .await
        .expect("plan t_empty");
    let _ = sqlemma_datafusion::lower_plan(&mut jctx, &t_div_plan).expect("register t_div");
    let _ = sqlemma_datafusion::lower_plan(&mut jctx, &t_empty_plan).expect("register t_empty");
    let join_json = sqlemma_client::PlanJson::new(serde_json::json!({
        "join": {
            "kind": "left",
            "left": { "scan": { "name": "t_div", "schema": ["int32", "int32"] } },
            "right": { "scan": { "name": "t_empty", "schema": ["int32"] } },
            "cond": {
                "eq": {
                    "left": {
                        "call": {
                            "op": { "name": "divInt", "ty": "int32" },
                            "args": [
                                { "lit": { "ty": "int32", "value": 10 } },
                                { "var": { "depth": 0, "col": 1 } }
                            ]
                        }
                    },
                    "right": { "var": { "depth": 0, "col": 2 } }
                }
            }
        }
    }));
    let target_join = base_ctx
        .state()
        .create_logical_plan("SELECT l.x, l.y, r.a FROM t_div l LEFT JOIN t_empty r ON l.y = r.a")
        .await
        .expect("plan target join");
    let rebuilt_join =
        sqlemma_datafusion::reconstruct_plan(&jctx, &join_json, target_join.schema().as_ref())
            .expect("reconstruct join");
    let mut found_join = false;
    rebuilt_join
        .apply(|node| {
            if let LogicalPlan::Join(j) = node {
                found_join = true;
                assert!(
                    j.on.is_empty(),
                    "fallible equality `10 / l.y = r.a` must not be promoted into Join::on: {:?}",
                    j.on
                );
                assert!(
                    j.filter.is_some(),
                    "fallible equality must stay in Join::filter"
                );
            }
            Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
        })
        .expect("walk rebuilt join");
    assert!(found_join, "expected Join node in reconstructed plan");
}

#[tokio::test]
async fn adversarial_wave2_validator_soundness_regressions() {
    use std::sync::Arc;

    use datafusion::arrow::datatypes::{DataType, Field, Schema};
    use datafusion::datasource::MemTable;
    use sqlemma_client::EquivResult;
    use sqlemma_datafusion::TranslationValidator;

    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);
    let mut validator = TranslationValidator::spawn(api_bin(), 20).expect("spawn validator");

    // 1. Eager NVL2/COALESCE with fallible branch must NOT validate equal to constant.
    let nvl2_plan = base_ctx
        .state()
        .create_logical_plan("SELECT nvl2(1, 0, 10 / y) FROM t_div")
        .await
        .expect("plan nvl2");
    let const_plan = base_ctx
        .state()
        .create_logical_plan("SELECT CAST(0 AS INT) FROM t_div")
        .await
        .expect("plan const");
    assert_eq!(
        validator
            .check_equiv(&nvl2_plan, &const_plan)
            .expect("validate nvl2")
            .result,
        EquivResult::Unknown
    );

    // 2. TranslationValidator must reject dropping or reversing wrapped top-level ORDER BY.
    let ord_asc = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t1 ORDER BY b ASC")
        .await
        .expect("plan asc");
    let ord_desc = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t1 ORDER BY b DESC")
        .await
        .expect("plan desc");
    let unordered = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t1")
        .await
        .expect("plan unordered");
    assert_eq!(
        validator
            .check_equiv(&ord_asc, &unordered)
            .expect("validate asc vs unordered")
            .result,
        EquivResult::Unknown
    );
    assert_eq!(
        validator
            .check_equiv(&ord_asc, &ord_desc)
            .expect("validate asc vs desc")
            .result,
        EquivResult::Unknown
    );

    // 3. Fallible IN (subquery) LHS over empty subquery must NOT validate equal to empty.
    let in_fallible = base_ctx
        .state()
        .create_logical_plan(
            "SELECT y FROM t_div WHERE (10 / y) IN (SELECT a FROM t_empty WHERE FALSE)",
        )
        .await
        .expect("plan in fallible");
    let empty_y = base_ctx
        .state()
        .create_logical_plan("SELECT y FROM t_div WHERE FALSE")
        .await
        .expect("plan empty y");
    assert_eq!(
        validator
            .check_equiv(&in_fallible, &empty_y)
            .expect("validate fallible IN")
            .result,
        EquivResult::Unknown
    );

    // 4. Forged NOT NULL metadata on `after` must NOT be trusted to erase `WHERE x IS NOT NULL`.
    let alt_ctx = SessionContext::new();
    let non_null_schema = Arc::new(Schema::new(vec![
        Field::new("x", DataType::Int32, false),
        Field::new("y", DataType::Int32, true),
    ]));
    alt_ctx
        .register_table(
            "t_div",
            Arc::new(MemTable::try_new(non_null_schema, vec![vec![]]).expect("forged t_div")),
        )
        .expect("register forged t_div");
    let before_filtered = base_ctx
        .state()
        .create_logical_plan("SELECT x FROM t_div WHERE x IS NOT NULL")
        .await
        .expect("plan before_filtered");
    let forged_after = alt_ctx
        .state()
        .create_logical_plan("SELECT x FROM t_div")
        .await
        .expect("plan forged_after");
    assert!(
        validator
            .check_equiv(&before_filtered, &forged_after)
            .is_err(),
        "validator must reject conflicting TableScan nullability between before and after"
    );
}

#[tokio::test]
async fn adversarial_wave2b_sort_and_opaque_regressions() {
    use sqlemma_client::EquivResult;
    use sqlemma_datafusion::TranslationValidator;

    let (base_ctx, opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);
    register_wave2_extra_tables(&opt_ctx);
    let mut validator = TranslationValidator::spawn(api_bin(), 20).expect("spawn validator");

    // 1a. Wrapped root ORDER BY must NOT be dropped by SqlemmaOptimizerRule.
    let ordered_sql = "SELECT a FROM t1 WHERE TRUE ORDER BY b ASC";
    assert_query_equiv(&base_ctx, &opt_ctx, ordered_sql).await;
    let opt_ordered = opt_ctx
        .state()
        .create_logical_plan(ordered_sql)
        .await
        .expect("plan ordered");
    let opt_ordered = opt_ctx
        .state()
        .optimize(&opt_ordered)
        .expect("optimize ordered");
    assert!(
        format!("{}", opt_ordered.display_indent()).contains("Sort:"),
        "wrapped root ORDER BY must be preserved after optimization:\n{}",
        opt_ordered.display_indent()
    );

    // 1b. Interior Sort(fetch = None) under Projection + Limit must NOT be dropped or equated.
    let t1_scan = base_ctx
        .state()
        .create_logical_plan("SELECT a, b FROM t1")
        .await
        .expect("plan t1");
    let sub_asc = datafusion::logical_expr::LogicalPlanBuilder::from(t1_scan.clone())
        .sort(vec![
            datafusion::logical_expr::col("t1.b").sort(true, false),
        ])
        .expect("sort asc")
        .project(vec![datafusion::logical_expr::col("t1.a")])
        .expect("project asc")
        .limit(0, Some(1))
        .expect("limit asc")
        .build()
        .expect("build sub asc");
    let sub_desc = datafusion::logical_expr::LogicalPlanBuilder::from(t1_scan)
        .sort(vec![
            datafusion::logical_expr::col("t1.b").sort(false, true),
        ])
        .expect("sort desc")
        .project(vec![datafusion::logical_expr::col("t1.a")])
        .expect("project desc")
        .limit(0, Some(1))
        .expect("limit desc")
        .build()
        .expect("build sub desc");
    assert_eq!(
        validator
            .check_equiv(&sub_asc, &sub_desc)
            .expect("validate sub sort")
            .result,
        EquivResult::Unknown
    );

    // 1c. Column-swapped Sort under Projection must NOT falsely certify Equal.
    let orig_proj_sort = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM (SELECT a, b FROM t1) s ORDER BY a ASC")
        .await
        .expect("plan orig proj sort");
    let swapped_proj_sort = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM (SELECT a AS b, b AS a FROM t1) s ORDER BY a ASC")
        .await
        .expect("plan swapped proj sort");
    assert_eq!(
        validator
            .check_equiv(&orig_proj_sort, &swapped_proj_sort)
            .expect("validate swapped sort")
            .result,
        EquivResult::Unknown
    );

    // 3. OpaquePlan dedup key must distinguish differing input column names (column-swap rename).
    let lead_orig = base_ctx
        .state()
        .create_logical_plan("SELECT LEAD(a) OVER (ORDER BY b) FROM t1")
        .await
        .expect("plan lead orig");
    let lead_swapped = base_ctx
        .state()
        .create_logical_plan(
            "SELECT LEAD(a) OVER (ORDER BY b) FROM (SELECT a AS b, b AS a FROM t1) s",
        )
        .await
        .expect("plan lead swapped");
    assert_eq!(
        validator
            .check_equiv(&lead_orig, &lead_swapped)
            .expect("validate swapped opaque window")
            .result,
        EquivResult::Unknown
    );
}

#[tokio::test]
async fn adversarial_wave2b_fallible_join_on_opaque_regression() {
    use datafusion::logical_expr::LogicalPlan;

    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);

    // Fallible Join::on key must lower as opaquePlan so eager HashJoin error is preserved.
    let t_div_scan = base_ctx
        .state()
        .create_logical_plan("SELECT x, y FROM t_div")
        .await
        .expect("plan t_div");
    let t_empty_scan = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t_empty")
        .await
        .expect("plan t_empty");
    let join_schema = datafusion::logical_expr::build_join_schema(
        t_div_scan.schema(),
        t_empty_scan.schema(),
        &datafusion::logical_expr::JoinType::Inner,
    )
    .expect("join schema");
    let eager_join = LogicalPlan::Join(datafusion::logical_expr::Join {
        left: std::sync::Arc::new(t_div_scan),
        right: std::sync::Arc::new(t_empty_scan),
        on: vec![(
            datafusion::logical_expr::lit(10_i32) / datafusion::logical_expr::col("t_div.y"),
            datafusion::logical_expr::col("t_empty.a"),
        )],
        filter: None,
        join_type: datafusion::logical_expr::JoinType::Inner,
        join_constraint: datafusion::logical_expr::JoinConstraint::On,
        schema: std::sync::Arc::new(join_schema),
        null_equality: datafusion::common::NullEquality::NullEqualsNothing,
        null_aware: false,
        null_aware_value_keys: 0,
    });
    let mut lctx = sqlemma_datafusion::TranslationContext::new();
    let (eager_json, _) =
        sqlemma_datafusion::lower_plan(&mut lctx, &eager_join).expect("lower eager join");
    assert!(
        eager_json.as_value().to_string().contains("opaquePlan"),
        "fallible Join::on key must lower as opaquePlan, got: {}",
        eager_json.as_value()
    );
}

#[tokio::test]
async fn adversarial_wave2b_letrec_and_quant_regressions() {
    use datafusion::logical_expr::LogicalPlan;

    let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    register_wave2_extra_tables(&base_ctx);

    // Reconstructing a 1-use letRec inside a subquery must wrap in MaterializedCte.
    let mut rctx = sqlemma_datafusion::TranslationContext::new();
    let t_empty_plan = base_ctx
        .state()
        .create_logical_plan("SELECT a FROM t_empty")
        .await
        .expect("plan t_empty");
    let _ = sqlemma_datafusion::lower_plan(&mut rctx, &t_empty_plan).expect("register t_empty");
    let let_rec_sub = sqlemma_client::PlanJson::new(serde_json::json!({
        "letRec": {
            "all": true,
            "base": { "values": { "schema": ["int32"], "rows": [[{ "lit": { "ty": "int32", "value": 1 } }]] } },
            "step": { "values": { "schema": ["int32"], "rows": [] } },
            "body": {
                "filter": {
                    "input": { "scan": { "name": "t_empty", "schema": ["int32"] } },
                    "pred": {
                        "quant": {
                            "quant": "any",
                            "plan": { "relRef": 1 },
                            "pred": { "lit": { "ty": "bool", "value": true } }
                        }
                    }
                }
            }
        }
    }));
    let rebuilt_rec =
        sqlemma_datafusion::reconstruct_plan(&rctx, &let_rec_sub, t_empty_plan.schema().as_ref())
            .expect("reconstruct 1-use letRec in subquery");
    assert!(
        matches!(rebuilt_rec, LogicalPlan::MaterializedCte(_)),
        "1-use letRec in subquery must wrap in MaterializedCte, got:\n{}",
        rebuilt_rec.display_indent()
    );

    // 5. Reconstructing `quant` with a fallible LHS must be refused (never emitted as eager InSubquery).
    let fallible_quant = sqlemma_client::PlanJson::new(serde_json::json!({
        "filter": {
            "input": { "scan": { "name": "t_empty", "schema": ["int32"] } },
            "pred": {
                "quant": {
                    "quant": "any",
                    "plan": { "values": { "schema": ["int32"], "rows": [] } },
                    "pred": {
                        "eq": {
                            "left": {
                                "call": {
                                    "op": { "name": "divInt", "ty": "int32" },
                                    "args": [
                                        { "lit": { "ty": "int32", "value": 10 } },
                                        { "var": { "depth": 1, "col": 0 } }
                                    ]
                                }
                            },
                            "right": { "var": { "depth": 0, "col": 0 } }
                        }
                    }
                }
            }
        }
    }));
    assert!(
        sqlemma_datafusion::reconstruct_plan(
            &rctx,
            &fallible_quant,
            t_empty_plan.schema().as_ref()
        )
        .is_err(),
        "reconstruct_quant must refuse fallible LHS rather than emitting eager InSubquery"
    );
}

#[tokio::test]
async fn wave4b_unicode_upper_lower_and_decimal_arith_regressions() {
    use datafusion::arrow::array::StringArray;

    let (base_ctx, opt_ctx, _rule) = make_contexts(Guarantee::Equiv);

    // 1. Unicode UPPER/LOWER lower as opaqueOp with errorFree=true, strict=true, deterministic=true,
    // preserving Unicode results (`UPPER('café') = 'CAFÉ'`, `UPPER('ß') = 'SS'`) while still
    // enabling strictness-based rewrites.
    let u_schema = Arc::new(Schema::new(vec![
        Field::new("id", DataType::Int64, false),
        Field::new("s", DataType::Utf8, true),
    ]));
    let u_batch = RecordBatch::try_new(
        Arc::clone(&u_schema),
        vec![
            Arc::new(Int64Array::from(vec![1, 2, 3])),
            Arc::new(StringArray::from(vec![Some("café"), Some("ß"), None])),
        ],
    )
    .expect("u_batch");
    let u_tbl: Arc<dyn datafusion::datasource::TableProvider> =
        Arc::new(MemTable::try_new(u_schema, vec![vec![u_batch]]).expect("u_tbl"));
    base_ctx
        .register_table("u", Arc::clone(&u_tbl))
        .expect("reg u");
    opt_ctx.register_table("u", u_tbl).expect("reg u");

    let sql_unicode = "SELECT UPPER(s), LOWER(UPPER(s)) FROM u WHERE UPPER(s) IS NOT NULL AND TRUE";
    let raw_u = base_ctx
        .state()
        .create_logical_plan(sql_unicode)
        .await
        .expect("plan unicode");
    let mut u_ctx = sqlemma_datafusion::TranslationContext::new();
    let (u_json, _) = sqlemma_datafusion::lower_plan(&mut u_ctx, &raw_u).expect("lower unicode");
    let u_str = u_json.as_value().to_string();
    assert!(
        u_str.contains("\"df.upper\"") && u_str.contains("\"df.lower\""),
        "UPPER/LOWER must lower as Unicode-safe opaqueOp, got: {u_str}"
    );
    let (_opt_u, rows_u) = assert_query_equiv(&base_ctx, &opt_ctx, sql_unicode).await;
    assert_eq!(rows_u.len(), 2);
    assert!(
        rows_u
            .iter()
            .any(|r| r.contains("CAFÉ") && r.contains("café"))
            && rows_u.iter().any(|r| r.contains("SS") && r.contains("ss")),
        "Unicode UPPER/LOWER results must match DataFusion: {rows_u:?}"
    );

    // 2. Decimal128(10, 1) division and p < 38 arithmetic stay opaqueOp (preserving Arrow scale).
    let d_schema = Arc::new(Schema::new(vec![
        Field::new("x", DataType::Decimal128(10, 1), false),
        Field::new("y", DataType::Decimal128(10, 1), false),
    ]));
    let d_batch = RecordBatch::try_new(
        Arc::clone(&d_schema),
        vec![
            Arc::new(
                Decimal128Array::from(vec![10])
                    .with_precision_and_scale(10, 1)
                    .expect("d_x"),
            ),
            Arc::new(
                Decimal128Array::from(vec![30])
                    .with_precision_and_scale(10, 1)
                    .expect("d_y"),
            ),
        ],
    )
    .expect("d_batch");
    let d_tbl: Arc<dyn datafusion::datasource::TableProvider> =
        Arc::new(MemTable::try_new(d_schema, vec![vec![d_batch]]).expect("d_tbl"));
    base_ctx
        .register_table("d10", Arc::clone(&d_tbl))
        .expect("reg d10");
    opt_ctx.register_table("d10", d_tbl).expect("reg d10");

    let sql_dec = "SELECT x / y, x + y FROM d10 WHERE (x > CAST(0 AS DECIMAL(10, 1))) AND TRUE";
    let raw_d = base_ctx
        .state()
        .create_logical_plan(sql_dec)
        .await
        .expect("plan dec");
    let mut d_ctx = sqlemma_datafusion::TranslationContext::new();
    let (d_json, _) = sqlemma_datafusion::lower_plan(&mut d_ctx, &raw_d).expect("lower dec");
    let d_str = d_json.as_value().to_string();
    assert!(
        !d_str.contains("\"divDec\"") && !d_str.contains("\"addDec\""),
        "divDec and p<38 Decimal128 arithmetic must stay opaqueOp, got: {d_str}"
    );
    let (_opt_d, rows_d) = assert_query_equiv(&base_ctx, &opt_ctx, sql_dec).await;
    assert_eq!(rows_d.len(), 1);
    assert!(
        rows_d[0].contains("0.33333"),
        "Decimal128(10, 1) division must keep Arrow scale, got: {:?}",
        rows_d[0]
    );

    // 3. Live DataFusion 56 SUM(Int64) wraps on overflow (`i64::MAX + 1 = i64::MIN`), matching
    // Lean `DataFusion.evalAgg .sumInt` (`aggErrorFree = true`, `aggPermInvariant = true`).
}

#[tokio::test]
async fn wave4b_wrapping_sum_overflow_matches_live_datafusion() {
    use sqlemma_client::{Client, ExecOutcome, TableData};

    let (base_ctx, opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
    let o_schema = Arc::new(Schema::new(vec![Field::new("v", DataType::Int64, false)]));
    let o_batch = RecordBatch::try_new(
        Arc::clone(&o_schema),
        vec![Arc::new(Int64Array::from(vec![i64::MAX, 1]))],
    )
    .expect("o_batch");
    let o_tbl: Arc<dyn datafusion::datasource::TableProvider> =
        Arc::new(MemTable::try_new(o_schema, vec![vec![o_batch]]).expect("o_tbl"));
    base_ctx
        .register_table("ovf", Arc::clone(&o_tbl))
        .expect("reg ovf");
    opt_ctx.register_table("ovf", o_tbl).expect("reg ovf");

    let sql_sum = "SELECT SUM(v) FROM ovf";
    let (_opt_s, rows_s) = assert_query_equiv(&base_ctx, &opt_ctx, sql_sum).await;
    assert_eq!(rows_s.len(), 1);
    assert!(
        rows_s[0].contains(&i64::MIN.to_string()),
        "live DataFusion SUM(Int64) must wrap to i64::MIN, got: {:?}",
        rows_s[0]
    );

    // Verify `sqlemma-api --dialect datafusion` `exec` agrees bit-for-bit on SUM(Int64) overflow
    // and statically certifies `error_free = true`.
    let raw_sum = base_ctx
        .state()
        .create_logical_plan(sql_sum)
        .await
        .expect("plan sum");
    let mut s_ctx = sqlemma_datafusion::TranslationContext::new();
    let (sum_json, _) = sqlemma_datafusion::lower_plan(&mut s_ctx, &raw_sum).expect("lower sum");
    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("spawn datafusion api");
    let tables = vec![TableData {
        name: "ovf".to_owned(),
        schema: vec!["int64".to_owned()],
        rows: vec![
            vec![serde_json::json!(i64::MAX)],
            vec![serde_json::json!(1)],
        ],
    }];
    let exec_res = client.exec(&tables, &sum_json).expect("exec sum overflow");
    assert_eq!(
        exec_res,
        ExecOutcome::Ok {
            rows: vec![vec![serde_json::json!(i64::MIN)]],
            error_free: true,
        },
        "Lean DataFusion exec must match live DataFusion 56 wrapping SUM(Int64)"
    );
}

#[tokio::test]
async fn full_outer_join_empty_decimal_preserves_equijoin_types() {
    use datafusion::arrow::array::Decimal128Array;
    use datafusion::common::tree_node::{TreeNode, TreeNodeRecursion};
    use datafusion::logical_expr::ExprSchemable;

    let (base_ctx, opt_ctx, rule) = make_contexts(Guarantee::Equiv);
    let schema = Arc::new(Schema::new(vec![Field::new(
        "d",
        DataType::Decimal128(10, 2),
        true,
    )]));
    let col_arr = Decimal128Array::from(vec![Some(100), Some(250), None])
        .with_precision_and_scale(10, 2)
        .expect("decimal array");
    let batch = RecordBatch::try_new(Arc::clone(&schema), vec![Arc::new(col_arr)]).expect("batch");
    let tbl: Arc<dyn datafusion::datasource::TableProvider> =
        Arc::new(MemTable::try_new(schema, vec![vec![batch]]).expect("memtable"));
    base_ctx
        .register_table("dec_t", Arc::clone(&tbl))
        .expect("reg base");
    opt_ctx.register_table("dec_t", tbl).expect("reg opt");

    // `WHERE FALSE` simplifies the right side to an empty `Plan.values` (`EmptyRelation` with
    // default `Decimal128(38, 0)` wire type). `reconstruct_join` must not emit mismatched
    // `Join::on` equijoin key types (`Decimal128(10, 2)` vs `Decimal128(38, 0)`).
    let sql = "SELECT l.d, r.d FROM dec_t l FULL OUTER JOIN (SELECT d FROM dec_t WHERE FALSE) r ON l.d = r.d";
    let raw = base_ctx
        .state()
        .create_logical_plan(sql)
        .await
        .expect("plan");
    let (rebuilt, report) = rule
        .optimize_with_report(&raw)
        .expect("optimize_with_report")
        .expect("plan must be supported");
    assert!(
        !report.trace.is_empty(),
        "expected sqlemma to simplify WHERE FALSE in FULL OUTER JOIN"
    );
    // Verify every Join::on equijoin pair in `rebuilt` has identical Arrow DataTypes.
    rebuilt
        .apply(|node| {
            if let LogicalPlan::Join(j) = node {
                for (l, r) in &j.on {
                    let lt = l.get_type(j.left.schema().as_ref()).expect("left type");
                    let rt = r.get_type(j.right.schema().as_ref()).expect("right type");
                    assert_eq!(
                        lt, rt,
                        "Join::on equijoin keys must have identical Arrow DataTypes, got {lt:?} vs {rt:?} in:\n{rebuilt}"
                    );
                }
            }
            Ok(TreeNodeRecursion::Continue)
        })
        .expect("walk rebuilt");
    // Execute `rebuilt` directly without DataFusion's optimizer hiding broken Join::on types.
    let mut cfg = datafusion::prelude::SessionConfig::new();
    cfg.options_mut().optimizer.max_passes = 0;
    let unopt_ctx = SessionContext::new_with_config(cfg);
    unopt_ctx
        .register_table("dec_t", base_ctx.table_provider("dec_t").await.expect("tp"))
        .expect("reg unopt");
    let batches = unopt_ctx
        .execute_logical_plan(rebuilt)
        .await
        .expect("execute rebuilt")
        .collect()
        .await
        .expect("collect rebuilt");
    assert_eq!(
        batches.iter().map(RecordBatch::num_rows).sum::<usize>(),
        3,
        "FULL OUTER JOIN with empty right side must preserve all 3 left rows"
    );
    assert_query_equiv(&base_ctx, &opt_ctx, sql).await;
}

/// Force `lower_plan` -> `reconstruct_plan` unconditionally (even when `sqlemma-api` makes no
/// rewrite) across diverse SQL operators and verify Arrow output types and execution results match
/// unoptimized `DataFusion` 56.
#[tokio::test]
async fn unconditional_roundtrip_differential_oracle() {
    // Register an extra table with Decimal128(10, 2) to stress parameterized Arrow types.
    let d_schema = Arc::new(Schema::new(vec![
        Field::new("id", DataType::Int64, true),
        Field::new("d", DataType::Decimal128(10, 2), true),
    ]));
    let d_batch = RecordBatch::try_new(
        Arc::clone(&d_schema),
        vec![
            Arc::new(Int64Array::from(vec![Some(1), Some(2), Some(3), None])) as ArrayRef,
            Arc::new(
                Decimal128Array::from(vec![Some(100), Some(-250), None, Some(0)])
                    .with_precision_and_scale(10, 2)
                    .expect("dec"),
            ) as ArrayRef,
        ],
    )
    .expect("d_batch");
    let exec_ctx = SessionContext::new();
    exec_ctx
        .register_table("t1", make_t_table())
        .expect("reg t1");
    exec_ctx
        .register_table("t2", make_t2_table())
        .expect("reg t2");
    exec_ctx
        .register_table(
            "t_dec",
            Arc::new(MemTable::try_new(d_schema, vec![vec![d_batch]]).expect("mem")),
        )
        .expect("reg t_dec");

    let queries = [
        "SELECT a, b FROM t1 WHERE a > 1 AND b IS NOT NULL",
        "SELECT a, CASE WHEN a > 2 THEN b ELSE COALESCE(a, 0) END FROM t1",
        "SELECT a, b BETWEEN 10 AND 30, a IN (1, 2, NULL) FROM t1",
        "SELECT x, y, x = y, x IS DISTINCT FROM y FROM t1",
        "SELECT a, (a > 2) IS TRUE, (a > 2) IS FALSE, (a > 2) IS UNKNOWN FROM t1",
        "SELECT t1.a, t2.b FROM t1 INNER JOIN t2 ON t1.a = t2.a",
        "SELECT t1.a, t2.b FROM t1 LEFT JOIN t2 ON t1.a = t2.a",
        "SELECT t1.a, t2.b FROM t1 RIGHT JOIN t2 ON t1.a = t2.a",
        "SELECT t1.a, t2.b FROM t1 FULL OUTER JOIN t2 ON t1.a = t2.a",
        "SELECT a FROM t1 UNION ALL SELECT a FROM t2",
        "SELECT a FROM t1 UNION SELECT a FROM t2",
        "SELECT a FROM t1 INTERSECT SELECT a FROM t2",
        "SELECT a FROM t1 EXCEPT SELECT a FROM t2",
        "SELECT b, COUNT(*), COUNT(a), SUM(a), MIN(a), MAX(a) FROM t1 GROUP BY b HAVING COUNT(*) >= 1",
        "SELECT a, b, ROW_NUMBER() OVER (PARTITION BY b ORDER BY a) FROM t1",
        "SELECT a, SUM(b) OVER (PARTITION BY a ORDER BY b ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM t1",
        "WITH c AS (SELECT a, b FROM t1 WHERE a IS NOT NULL) SELECT c.a, t2.b FROM c LEFT JOIN t2 ON c.a = t2.a",
        "SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a)",
        "SELECT a FROM t1 WHERE a IN (SELECT a FROM t2)",
        "SELECT a, (SELECT MAX(b) FROM t2 WHERE t2.a = t1.a) FROM t1",
        "SELECT id, d, d + d FROM t_dec WHERE d IS NOT NULL",
        "SELECT l.id, l.d, r.b FROM t_dec l LEFT JOIN t2 r ON l.id = r.a",
    ];

    for sql in queries {
        let raw = exec_ctx
            .state()
            .create_logical_plan(sql)
            .await
            .unwrap_or_else(|e| panic!("plan failed for `{sql}`: {e}"));
        let mut ctx = sqlemma_datafusion::TranslationContext::new();
        let (plan_json, _) = sqlemma_datafusion::lower_plan(&mut ctx, &raw)
            .unwrap_or_else(|e| panic!("lower_plan failed for `{sql}`: {e}"));
        let rebuilt = sqlemma_datafusion::reconstruct_plan(&ctx, &plan_json, raw.schema().as_ref())
            .unwrap_or_else(|e| panic!("reconstruct_plan failed for `{sql}`: {e}"));

        // Verify output Arrow DataTypes match column-for-column.
        let raw_dts: Vec<&DataType> = raw
            .schema()
            .fields()
            .iter()
            .map(|f| f.data_type())
            .collect();
        let rebuilt_dts: Vec<&DataType> = rebuilt
            .schema()
            .fields()
            .iter()
            .map(|f| f.data_type())
            .collect();
        assert_eq!(
            raw_dts, rebuilt_dts,
            "roundtrip Arrow schema mismatch for `{sql}`"
        );

        let expected = exec_ctx
            .execute_logical_plan(raw)
            .await
            .expect("exec raw")
            .collect()
            .await
            .expect("collect raw");
        let actual = exec_ctx
            .execute_logical_plan(rebuilt)
            .await
            .unwrap_or_else(|e| panic!("exec rebuilt failed for `{sql}`: {e}"))
            .collect()
            .await
            .unwrap_or_else(|e| panic!("collect rebuilt failed for `{sql}`: {e}"));
        assert_eq!(
            sorted_rows(&expected),
            sorted_rows(&actual),
            "roundtrip row mismatch for `{sql}`"
        );
    }
}

mod proptest_roundtrip {
    use super::*;
    use proptest::prelude::*;

    fn arb_int_expr() -> impl Strategy<Value = String> {
        let leaf = prop_oneof![
            Just("t1.a".to_owned()),
            Just("t1.b".to_owned()),
            Just("0".to_owned()),
            Just("1".to_owned()),
            Just("-1".to_owned()),
            Just("10".to_owned()),
            Just("CAST(NULL AS BIGINT)".to_owned()),
        ];
        leaf.prop_recursive(2, 8, 3, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} + {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} - {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("COALESCE({l}, {r})")),
                (inner.clone(), inner).prop_map(|(l, r)| format!("NULLIF({l}, {r})")),
            ]
        })
    }

    fn arb_bool_expr() -> impl Strategy<Value = String> {
        let leaf = prop_oneof![
            Just("TRUE".to_owned()),
            Just("FALSE".to_owned()),
            Just("CAST(NULL AS BOOLEAN)".to_owned()),
            (arb_int_expr(), arb_int_expr()).prop_map(|(l, r)| format!("({l} = {r})")),
            (arb_int_expr(), arb_int_expr()).prop_map(|(l, r)| format!("({l} < {r})")),
            (arb_int_expr(), arb_int_expr())
                .prop_map(|(l, r)| format!("({l} IS DISTINCT FROM {r})")),
            arb_int_expr().prop_map(|e| format!("({e} IS NULL)")),
            arb_int_expr().prop_map(|e| format!("({e} BETWEEN 1 AND 20)")),
        ];
        leaf.prop_recursive(2, 8, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} AND {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} OR {r})")),
                inner.clone().prop_map(|e| format!("(NOT {e})")),
                inner.clone().prop_map(|e| format!("({e} IS TRUE)")),
                inner.prop_map(|e| format!("({e} IS UNKNOWN)")),
            ]
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]
        #[test]
        fn lower_reconstruct_roundtrip_preserves_3vl_and_results(
            pred in arb_bool_expr(),
            proj_a in arb_int_expr(),
            proj_b in arb_bool_expr(),
            use_join in any::<bool>(),
        ) {
            let rt = tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()
                .expect("tokio rt");
            rt.block_on(async move {
                let (base_ctx, _opt_ctx, _rule) = make_contexts(Guarantee::Equiv);
                let sql = if use_join {
                    format!(
                        "SELECT ({proj_a}) AS p1, ({proj_b}) AS p2, t2.b \
                         FROM t1 LEFT JOIN t2 ON t1.a = t2.a WHERE {pred}"
                    )
                } else {
                    format!("SELECT ({proj_a}) AS p1, ({proj_b}) AS p2 FROM t1 WHERE {pred}")
                };
                let raw = base_ctx
                    .state()
                    .create_logical_plan(&sql)
                    .await
                    .unwrap_or_else(|e| panic!("plan failed for `{sql}`: {e}"));
                let mut ctx = sqlemma_datafusion::TranslationContext::new();
                let (plan_json, _) = sqlemma_datafusion::lower_plan(&mut ctx, &raw)
                    .unwrap_or_else(|e| panic!("lower_plan failed for `{sql}`: {e}"));
                let rebuilt =
                    sqlemma_datafusion::reconstruct_plan(&ctx, &plan_json, raw.schema().as_ref())
                        .unwrap_or_else(|e| panic!("reconstruct_plan failed for `{sql}`: {e}"));

                let expected = base_ctx
                    .execute_logical_plan(raw)
                    .await
                    .expect("exec raw")
                    .collect()
                    .await
                    .expect("collect raw");
                let actual = base_ctx
                    .execute_logical_plan(rebuilt)
                    .await
                    .unwrap_or_else(|e| panic!("exec rebuilt failed for `{sql}`: {e}"))
                    .collect()
                    .await
                    .unwrap_or_else(|e| panic!("collect rebuilt failed for `{sql}`: {e}"));
                prop_assert_eq!(sorted_rows(&expected), sorted_rows(&actual));
                Ok(())
            })?;
        }
    }
}
