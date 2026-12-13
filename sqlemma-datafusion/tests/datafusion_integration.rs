use std::path::PathBuf;
use std::sync::Arc;

use datafusion::arrow::array::{
    ArrayRef, Float64Array, Int64Array, Int64Builder, ListBuilder, RecordBatch,
};
use datafusion::arrow::datatypes::{DataType, Field, Schema};
use datafusion::arrow::util::pretty::pretty_format_batches;
use datafusion::datasource::MemTable;
use datafusion::execution::SessionStateBuilder;
use datafusion::logical_expr::{
    ColumnarValue, Expr, LogicalPlan, LogicalPlanBuilder, ScalarUDF, Volatility, col, create_udf,
    lit,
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
