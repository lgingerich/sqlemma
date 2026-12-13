//! `DataFusion` built-in optimizer differential bug hunter (`opt-diff`) and 2-stage automatic
//! rule bisector (`bisect_df_rules`).

use std::fmt::Write as _;
use std::sync::Arc;

use datafusion::arrow::array::{
    Array, BooleanArray, Date32Array, Decimal128Array, Float32Array, Float64Array, Int8Array,
    Int16Array, Int32Array, Int64Array, LargeStringArray, RecordBatch, StringArray,
    StringViewArray, TimestampMicrosecondArray, TimestampMillisecondArray,
    TimestampNanosecondArray, TimestampSecondArray, UInt8Array, UInt16Array, UInt32Array,
    UInt64Array,
};
use datafusion::arrow::datatypes::{DataType, TimeUnit};
use datafusion::arrow::util::display::array_value_to_string;
use datafusion::execution::SessionStateBuilder;
use datafusion::optimizer::OptimizerRule;
use datafusion::optimizer::decorrelate_predicate_subquery::DecorrelatePredicateSubquery;
use datafusion::optimizer::replace_distinct_aggregate::ReplaceDistinctWithAggregate;
use datafusion::optimizer::scalar_subquery_to_join::ScalarSubqueryToJoin;
use datafusion::physical_optimizer::PhysicalOptimizerRule;
use datafusion::prelude::SessionContext;

use crate::error::AdapterError;

use super::{DiffCase, build_fuzz_fixture};

/// Outcome of executing a SQL query in `DataFusion` with panic catching.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecResult {
    /// Execution succeeded and produced a canonical sorted row bag.
    Ok(Vec<String>),
    /// Execution returned a clean `DataFusionError` (or Arrow error).
    Err(String),
    /// Execution panicked inside a worker task.
    Panic(String),
}

impl ExecResult {
    fn short_summary(&self) -> String {
        match self {
            Self::Ok(bag) => format!("Ok({} rows)", bag.len()),
            Self::Err(msg) => format!("Err({msg})"),
            Self::Panic(msg) => format!("Panic({msg})"),
        }
    }
}

/// Classification of a discrepancy between baseline and default `DataFusion`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptDiffKind {
    /// Both succeeded, but produced different row bags.
    WrongResult,
    /// Baseline succeeded, default raised a runtime error.
    SpuriousError,
    /// Baseline raised a runtime error, default succeeded (informational unless strict).
    ErrorRemoved,
    /// Default panicked while baseline succeeded or errored cleanly.
    Panic,
}

impl OptDiffKind {
    /// Short human-readable label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::WrongResult => "WrongResult",
            Self::SpuriousError => "SpuriousError",
            Self::ErrorRemoved => "ErrorRemoved",
            Self::Panic => "Panic",
        }
    }
}

/// Stage-1 classification from [`bisect_df_rules`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BisectStage {
    /// Bug reproduces with default logical rules + safe physical rules only.
    Logical,
    /// Bug reproduces with baseline logical rules + default physical rules only.
    Physical,
    /// Bug requires interaction between logical and physical rules (or triggers on both sides).
    Interaction,
    /// Could not reproduce during bisection.
    None,
}

impl BisectStage {
    /// Short human-readable label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Logical => "Logical",
            Self::Physical => "Physical",
            Self::Interaction => "Interaction",
            Self::None => "None",
        }
    }
}

/// Result of 2-stage automatic optimizer rule bisection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisectResult {
    /// Which optimizer phase is responsible.
    pub stage: BisectStage,
    /// Minimal culprit rule name(s) identified in Stage 2.
    pub culprit_rules: Vec<String>,
    /// Human-readable diagnostic note.
    pub detail: String,
}

/// One discrepancy detected by `opt-diff`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptDiffFinding {
    /// Test case identifier.
    pub case_name: String,
    /// SQL query.
    pub sql: String,
    /// Discrepancy kind.
    pub kind: OptDiffKind,
    /// Summary of baseline execution outcome.
    pub baseline_outcome: String,
    /// Summary of default execution outcome.
    pub default_outcome: String,
    /// Automatic rule bisection result (populated for bugs: `WrongResult`, `SpuriousError`, `Panic`).
    pub bisection: Option<BisectResult>,
}

/// Summary counters and findings from `opt-diff`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OptDiffReport {
    /// Total cases submitted.
    pub total: usize,
    /// Cases where baseline and default were compared.
    pub checked: usize,
    /// Cases skipped because baseline failed to plan/execute (when both errored at planning).
    pub plan_skipped: usize,
    /// Cases where baseline and default agreed (both succeeded with same bag, or both errored).
    pub matches: usize,
    /// Informational cases where baseline errored and default succeeded.
    pub error_removed: usize,
    /// Soundness/crash bug findings (`WrongResult`, `SpuriousError`, `Panic`).
    pub findings: Vec<OptDiffFinding>,
    /// Informational `ErrorRemoved` records (tracked separately from bugs).
    pub error_removed_cases: Vec<OptDiffFinding>,
}

/// Minimal planning-required logical rules for Baseline `DataFusion` 56.0.0:
/// `ReplaceDistinctWithAggregate`, `DecorrelatePredicateSubquery`, and `ScalarSubqueryToJoin`.
pub fn baseline_logical_rules() -> Vec<Arc<dyn OptimizerRule + Send + Sync>> {
    vec![
        Arc::new(ReplaceDistinctWithAggregate::new()),
        Arc::new(DecorrelatePredicateSubquery::new()),
        Arc::new(ScalarSubqueryToJoin::new()),
    ]
}

/// Safe physical rules for Baseline `DataFusion` 56.0.0:
/// default physical rules minus `LimitPushdown` (DF-BUG-001), `ProjectionPushdown` (DF-BUG-002),
/// and `FilterPushdown` (DF-BUG-009: `FilterExec::handle_child_pushdown_result` chains parent
/// filters before self filters, re-introducing DF-BUG-004 at the physical layer).
/// `LimitAggregation` (DF-BUG-006) was fixed in `DataFusion` 56.0.0 and is re-enabled here.
pub fn safe_physical_rules() -> Vec<Arc<dyn PhysicalOptimizerRule + Send + Sync>> {
    SessionStateBuilder::new()
        .with_default_features()
        .build()
        .physical_optimizers()
        .iter()
        .filter(|r| {
            !matches!(
                r.name(),
                "LimitPushdown" | "ProjectionPushdown" | "FilterPushdown"
            )
        })
        .cloned()
        .collect()
}

fn default_logical_rules() -> Vec<Arc<dyn OptimizerRule + Send + Sync>> {
    SessionStateBuilder::new()
        .with_default_features()
        .build()
        .optimizers()
        .to_vec()
}

fn default_physical_rules() -> Vec<Arc<dyn PhysicalOptimizerRule + Send + Sync>> {
    SessionStateBuilder::new()
        .with_default_features()
        .build()
        .physical_optimizers()
        .to_vec()
}

/// Build a [`SessionContext`] with the given logical and physical optimizer rules, copying all
/// registered tables (in `datafusion.public`) and scalar UDFs from `template_ctx`.
pub async fn clone_context_with_rules(
    template_ctx: &SessionContext,
    logical_rules: Vec<Arc<dyn OptimizerRule + Send + Sync>>,
    physical_rules: Vec<Arc<dyn PhysicalOptimizerRule + Send + Sync>>,
) -> Result<SessionContext, AdapterError> {
    let state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(logical_rules)
        .with_physical_optimizer_rules(physical_rules)
        .build();
    let ctx = SessionContext::new_with_state(state);

    if let Some(catalog) = template_ctx.catalog("datafusion")
        && let Some(schema) = catalog.schema("public")
    {
        for table_name in schema.table_names() {
            if let Some(provider) = schema.table(&table_name).await? {
                let _ = ctx.register_table(&table_name, provider)?;
            }
        }
    }

    for udf in template_ctx.state().scalar_functions().values() {
        ctx.register_udf((**udf).clone());
    }

    Ok(ctx)
}

/// Build a Baseline `DataFusion` context (minimal planning-required logical rules + safe physical
/// rules) with all tables and UDFs copied from `template_ctx`.
pub async fn build_baseline_ctx(
    template_ctx: &SessionContext,
) -> Result<SessionContext, AdapterError> {
    clone_context_with_rules(
        template_ctx,
        baseline_logical_rules(),
        safe_physical_rules(),
    )
    .await
}

#[allow(clippy::wildcard_enum_match_arm, clippy::too_many_lines)]
fn canonical_cell_string(array: &dyn Array, row: usize) -> Result<String, String> {
    if array.is_null(row) {
        return Ok("NULL".to_owned());
    }
    let dt = array.data_type();
    match dt {
        DataType::Boolean => array
            .as_any()
            .downcast_ref::<BooleanArray>()
            .map(|a| format!("b:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Int8 => array
            .as_any()
            .downcast_ref::<Int8Array>()
            .map(|a| format!("i8:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Int16 => array
            .as_any()
            .downcast_ref::<Int16Array>()
            .map(|a| format!("i16:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Int32 => array
            .as_any()
            .downcast_ref::<Int32Array>()
            .map(|a| format!("i32:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Int64 => array
            .as_any()
            .downcast_ref::<Int64Array>()
            .map(|a| format!("i64:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::UInt8 => array
            .as_any()
            .downcast_ref::<UInt8Array>()
            .map(|a| format!("u8:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::UInt16 => array
            .as_any()
            .downcast_ref::<UInt16Array>()
            .map(|a| format!("u16:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::UInt32 => array
            .as_any()
            .downcast_ref::<UInt32Array>()
            .map(|a| format!("u32:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::UInt64 => array
            .as_any()
            .downcast_ref::<UInt64Array>()
            .map(|a| format!("u64:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Float32 => array
            .as_any()
            .downcast_ref::<Float32Array>()
            .map(|a| {
                let v = a.value(row);
                if v.is_nan() {
                    "f32:NaN".to_owned()
                } else if v == 0.0 {
                    // Normalize -0.0 and +0.0 for optimizer differential comparison
                    // while keeping exact bit patterns for all other floats.
                    "f32:0".to_owned()
                } else {
                    format!("f32:{}", v.to_bits())
                }
            })
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Float64 => array
            .as_any()
            .downcast_ref::<Float64Array>()
            .map(|a| {
                let v = a.value(row);
                if v.is_nan() {
                    "f64:NaN".to_owned()
                } else if v == 0.0 {
                    "f64:0".to_owned()
                } else {
                    format!("f64:{}", v.to_bits())
                }
            })
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Utf8 => array
            .as_any()
            .downcast_ref::<StringArray>()
            .map(|a| format!("s:{:?}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::LargeUtf8 => array
            .as_any()
            .downcast_ref::<LargeStringArray>()
            .map(|a| format!("ls:{:?}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Utf8View => array
            .as_any()
            .downcast_ref::<StringViewArray>()
            .map(|a| format!("sv:{:?}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Decimal128(_, scale) => array
            .as_any()
            .downcast_ref::<Decimal128Array>()
            .map(|a| format!("dec({},s={scale})", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Date32 => array
            .as_any()
            .downcast_ref::<Date32Array>()
            .map(|a| format!("d32:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Timestamp(TimeUnit::Second, _) => array
            .as_any()
            .downcast_ref::<TimestampSecondArray>()
            .map(|a| format!("ts_s:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Timestamp(TimeUnit::Millisecond, _) => array
            .as_any()
            .downcast_ref::<TimestampMillisecondArray>()
            .map(|a| format!("ts_ms:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Timestamp(TimeUnit::Microsecond, _) => array
            .as_any()
            .downcast_ref::<TimestampMicrosecondArray>()
            .map(|a| format!("ts_us:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        DataType::Timestamp(TimeUnit::Nanosecond, _) => array
            .as_any()
            .downcast_ref::<TimestampNanosecondArray>()
            .map(|a| format!("ts_ns:{}", a.value(row)))
            .ok_or_else(|| format!("downcast failed for {dt}")),
        _ => array_value_to_string(array, row)
            .map(|s| format!("{dt}:{s}"))
            .map_err(|e| e.to_string()),
    }
}

/// Convert Arrow [`RecordBatch`]es into a canonical sorted row bag covering all Arrow types
/// (including full-width `Decimal128`, `NaN` unification, and fallback display formatting).
pub fn record_batches_to_canonical_bag(batches: &[RecordBatch]) -> Result<Vec<String>, String> {
    let mut rows = Vec::new();
    for batch in batches {
        let ncols = batch.num_columns();
        for row_idx in 0..batch.num_rows() {
            let mut rendered = String::from("[");
            for col_idx in 0..ncols {
                if col_idx > 0 {
                    rendered.push(',');
                }
                let cell = canonical_cell_string(batch.column(col_idx).as_ref(), row_idx)?;
                rendered.push_str(&cell);
            }
            rendered.push(']');
            rows.push(rendered);
        }
    }
    rows.sort();
    Ok(rows)
}

/// Execute `sql` in `ctx` inside a spawned Tokio task so any panic (e.g. `TopKHeap::new`
/// assertion failure) is caught cleanly as [`ExecResult::Panic`] rather than aborting the harness.
pub async fn execute_sql_catch_panic(ctx: &SessionContext, sql: &str) -> ExecResult {
    let ctx_owned = ctx.clone();
    let sql_owned = sql.to_owned();
    let handle = tokio::task::spawn(async move {
        let df = match ctx_owned.sql(&sql_owned).await {
            Ok(df) => df,
            Err(err) => return ExecResult::Err(err.to_string()),
        };
        match df.collect().await {
            Ok(batches) => match record_batches_to_canonical_bag(&batches) {
                Ok(bag) => ExecResult::Ok(bag),
                Err(err) => ExecResult::Err(err),
            },
            Err(err) => ExecResult::Err(err.to_string()),
        }
    });

    match handle.await {
        Ok(res) => res,
        Err(join_err) => {
            if join_err.is_panic() {
                let panic_payload = join_err.into_panic();
                let msg = if let Some(s) = panic_payload.downcast_ref::<&str>() {
                    (*s).to_owned()
                } else if let Some(s) = panic_payload.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "non-string panic payload".to_owned()
                };
                ExecResult::Panic(msg)
            } else {
                ExecResult::Panic(format!("task join error: {join_err}"))
            }
        }
    }
}

fn classify_diff(baseline: &ExecResult, candidate: &ExecResult) -> Option<OptDiffKind> {
    match (baseline, candidate) {
        (ExecResult::Ok(b), ExecResult::Ok(c)) => {
            if b == c {
                None
            } else {
                Some(OptDiffKind::WrongResult)
            }
        }
        (ExecResult::Ok(_), ExecResult::Err(_)) => Some(OptDiffKind::SpuriousError),
        (ExecResult::Err(_), ExecResult::Ok(_)) => Some(OptDiffKind::ErrorRemoved),
        (ExecResult::Ok(_) | ExecResult::Err(_), ExecResult::Panic(_)) => Some(OptDiffKind::Panic),
        (ExecResult::Err(_), ExecResult::Err(_)) | (ExecResult::Panic(_), _) => None,
    }
}

fn is_bug(kind: OptDiffKind) -> bool {
    matches!(
        kind,
        OptDiffKind::WrongResult | OptDiffKind::SpuriousError | OptDiffKind::Panic
    )
}

/// 2-stage automatic `DataFusion` optimizer rule bisector.
///
/// - **Stage 1:** Tests `(default_logical, safe_physical)` vs `(baseline_logical, default_physical)`
///   to classify the bug as `Logical`, `Physical`, or `Interaction`.
/// - **Stage 2:** Tests adding each rule individually to the baseline (or leave-one-out on the
///   failing side if no single rule suffices) to isolate the minimal culprit rule name(s).
#[allow(clippy::too_many_lines)]
pub async fn bisect_df_rules(
    template_ctx: &SessionContext,
    sql: &str,
    baseline_outcome: &ExecResult,
) -> Result<BisectResult, AdapterError> {
    let base_log = baseline_logical_rules();
    let base_phys = safe_physical_rules();
    let def_log = default_logical_rules();
    let def_phys = default_physical_rules();

    // Stage 1: isolate Logical vs Physical vs Interaction.
    let log_only_ctx =
        clone_context_with_rules(template_ctx, def_log.clone(), base_phys.clone()).await?;
    let log_only_res = execute_sql_catch_panic(&log_only_ctx, sql).await;
    let log_only_bug = classify_diff(baseline_outcome, &log_only_res).is_some_and(is_bug);

    let phys_only_ctx =
        clone_context_with_rules(template_ctx, base_log.clone(), def_phys.clone()).await?;
    let phys_only_res = execute_sql_catch_panic(&phys_only_ctx, sql).await;
    let phys_only_bug = classify_diff(baseline_outcome, &phys_only_res).is_some_and(is_bug);

    let stage = match (log_only_bug, phys_only_bug) {
        (true, false) => BisectStage::Logical,
        (false, true) => BisectStage::Physical,
        (true, true) | (false, false) => BisectStage::Interaction,
    };

    let mut culprits = Vec::new();
    let base_log_names: Vec<&str> = base_log.iter().map(|r| r.name()).collect();
    let base_phys_names: Vec<&str> = base_phys.iter().map(|r| r.name()).collect();

    // Stage 2: single-rule addition first, then leave-one-out fallback.
    if matches!(stage, BisectStage::Logical | BisectStage::Interaction) {
        for rule in &def_log {
            if base_log_names.contains(&rule.name()) {
                continue;
            }
            let target_name = rule.name();
            let candidate_log: Vec<_> = def_log
                .iter()
                .filter(|r| base_log_names.contains(&r.name()) || r.name() == target_name)
                .cloned()
                .collect();
            let ctx =
                clone_context_with_rules(template_ctx, candidate_log, base_phys.clone()).await?;
            let res = execute_sql_catch_panic(&ctx, sql).await;
            if classify_diff(baseline_outcome, &res).is_some_and(is_bug) {
                culprits.push(target_name.to_owned());
            }
        }
    }

    if matches!(stage, BisectStage::Physical | BisectStage::Interaction) {
        for rule in &def_phys {
            if base_phys_names.contains(&rule.name()) {
                continue;
            }
            let target_name = rule.name();
            let candidate_phys: Vec<_> = def_phys
                .iter()
                .filter(|r| base_phys_names.contains(&r.name()) || r.name() == target_name)
                .cloned()
                .collect();
            let ctx =
                clone_context_with_rules(template_ctx, base_log.clone(), candidate_phys).await?;
            let res = execute_sql_catch_panic(&ctx, sql).await;
            if classify_diff(baseline_outcome, &res).is_some_and(is_bug) {
                culprits.push(target_name.to_owned());
            }
        }
    }

    // Leave-one-out fallback when no single rule reproduces the bug alone.
    if culprits.is_empty() {
        let phys_for_log = if stage == BisectStage::Logical {
            base_phys.clone()
        } else {
            def_phys.clone()
        };
        for rule in &def_log {
            if base_log_names.contains(&rule.name()) {
                continue;
            }
            let omit_name = rule.name();
            let reduced_log: Vec<_> = def_log
                .iter()
                .filter(|r| r.name() != omit_name)
                .cloned()
                .collect();
            let ctx =
                clone_context_with_rules(template_ctx, reduced_log, phys_for_log.clone()).await?;
            let res = execute_sql_catch_panic(&ctx, sql).await;
            if !classify_diff(baseline_outcome, &res).is_some_and(is_bug) {
                culprits.push(omit_name.to_owned());
            }
        }

        let log_for_phys = if stage == BisectStage::Physical {
            base_log.clone()
        } else {
            def_log.clone()
        };
        for rule in &def_phys {
            if base_phys_names.contains(&rule.name()) {
                continue;
            }
            let omit_name = rule.name();
            let reduced_phys: Vec<_> = def_phys
                .iter()
                .filter(|r| r.name() != omit_name)
                .cloned()
                .collect();
            let ctx =
                clone_context_with_rules(template_ctx, log_for_phys.clone(), reduced_phys).await?;
            let res = execute_sql_catch_panic(&ctx, sql).await;
            if !classify_diff(baseline_outcome, &res).is_some_and(is_bug) {
                culprits.push(omit_name.to_owned());
            }
        }
    }

    culprits.sort();
    culprits.dedup();

    let detail = if culprits.is_empty() {
        format!(
            "stage={} (log_only_bug={log_only_bug}, phys_only_bug={phys_only_bug}); no single-rule culprit isolated",
            stage.as_str()
        )
    } else {
        format!(
            "stage={} culprit_rules=[{}]",
            stage.as_str(),
            culprits.join(", ")
        )
    };

    Ok(BisectResult {
        stage,
        culprit_rules: culprits,
        detail,
    })
}

/// Run `opt-diff` (Baseline `DataFusion` vs Default `DataFusion`) over `cases` against the tables
/// and UDFs registered in `template_ctx`.
pub async fn run_opt_diff_on_context(
    template_ctx: &SessionContext,
    cases: &[DiffCase],
) -> Result<OptDiffReport, AdapterError> {
    let baseline_ctx = build_baseline_ctx(template_ctx).await?;
    let default_ctx = clone_context_with_rules(
        template_ctx,
        default_logical_rules(),
        default_physical_rules(),
    )
    .await?;

    let mut report = OptDiffReport {
        total: cases.len(),
        ..OptDiffReport::default()
    };

    for case in cases {
        let base_res = execute_sql_catch_panic(&baseline_ctx, &case.sql).await;
        let def_res = execute_sql_catch_panic(&default_ctx, &case.sql).await;

        if matches!(
            (&base_res, &def_res),
            (ExecResult::Err(_), ExecResult::Err(_))
        ) {
            report.plan_skipped += 1;
            continue;
        }

        report.checked += 1;
        match classify_diff(&base_res, &def_res) {
            None => {
                report.matches += 1;
            }
            Some(OptDiffKind::ErrorRemoved) => {
                report.error_removed += 1;
                report.error_removed_cases.push(OptDiffFinding {
                    case_name: case.name.clone(),
                    sql: case.sql.clone(),
                    kind: OptDiffKind::ErrorRemoved,
                    baseline_outcome: base_res.short_summary(),
                    default_outcome: def_res.short_summary(),
                    bisection: None,
                });
            }
            Some(kind) => {
                let bisection = bisect_df_rules(template_ctx, &case.sql, &base_res).await?;
                report.findings.push(OptDiffFinding {
                    case_name: case.name.clone(),
                    sql: case.sql.clone(),
                    kind,
                    baseline_outcome: base_res.short_summary(),
                    default_outcome: def_res.short_summary(),
                    bisection: Some(bisection),
                });
            }
        }
    }

    Ok(report)
}

/// Run `opt-diff` over `cases` using the shared fuzz fixture tables (`t_ints`, `t_floats`,
/// `t_mixed`, `t_right`, `t_empty`).
pub async fn run_opt_diff_suite(cases: &[DiffCase]) -> Result<OptDiffReport, AdapterError> {
    let fixture = build_fuzz_fixture()?;
    run_opt_diff_on_context(&fixture.default_ctx, cases).await
}

/// Format an [`OptDiffReport`] as a concise human-readable summary.
pub fn format_opt_diff_report(label: &str, report: &OptDiffReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] total={} checked={} skipped={} matches={} error_removed={} findings={}",
        report.total,
        report.checked,
        report.plan_skipped,
        report.matches,
        report.error_removed,
        report.findings.len()
    );
    for f in &report.findings {
        let bisect = f
            .bisection
            .as_ref()
            .map_or_else(|| "none".to_owned(), |b| b.detail.clone());
        let _ = writeln!(
            out,
            "  FINDING [{}] {} | base={} | def={} | {} | sql: {}",
            f.kind.as_str(),
            f.case_name,
            f.baseline_outcome,
            f.default_outcome,
            bisect,
            f.sql
        );
    }
    out
}
