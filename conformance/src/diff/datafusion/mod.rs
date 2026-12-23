//! Apache `DataFusion` implementation of [`SqlEngine`], gated behind `--features datafusion`.
//!
//! Owns a multi-threaded Tokio runtime, default `DataFusion` 56 context, minimal/safe baseline
//! context, unoptimized planning context, and an optional `sqlemma-api --dialect datafusion`
//! client for Lean `exec`, verified rewriting, built-in optimizer translation validation, and
//! per-rule 1-step falsification.

use std::path::Path;
use std::sync::Arc;

use datafusion::datasource::TableProvider;
use datafusion::execution::SessionStateBuilder;
use datafusion::logical_expr::LogicalPlan;
use datafusion::optimizer::OptimizerRule;
use datafusion::optimizer::decorrelate_predicate_subquery::DecorrelatePredicateSubquery;
use datafusion::optimizer::extract_equijoin_predicate::ExtractEquijoinPredicate;
use datafusion::optimizer::replace_distinct_aggregate::ReplaceDistinctWithAggregate;
use datafusion::optimizer::scalar_subquery_to_join::ScalarSubqueryToJoin;
use datafusion::physical_optimizer::PhysicalOptimizerRule;
use datafusion::prelude::SessionContext;
use serde_json::Value;
use sqlemma_client::{
    Client, EquivResult, ExecOutcome, Guarantee, Path as PlanPath, PlanJson, Step, TableData,
};
use sqlemma_datafusion::{
    AdapterError, SqlemmaOptimizerRule, TranslationContext, TranslationValidator, arrow_to_wire_ty,
    lower_plan, reconstruct_plan,
};

mod fixtures;

use crate::diff::engine::{
    BisectResult, BisectStage, DialectCapabilities, EngineFeatures, EngineOutcome, FloatDivByZero,
    GuaranteeLevel, RewriteCheckOutcome, RuleFalsifyCaseResult, RuleFalsifyMoveOutcome, SqlEngine,
    SqlEngineError, SqlemmaEvalOutcome, ValidateOutcome,
};
use crate::diff::runner::is_opt_diff_bug;
use fixtures::{
    FixtureBundle, record_batches_to_engine_outcome, record_batches_to_wire_rows,
    standard_fixture_tables, tpch_fixture_tables, wire_rows_to_engine_outcome,
};

/// Minimal planning-required logical rules for Baseline `DataFusion` 56:
/// `ReplaceDistinctWithAggregate`, `DecorrelatePredicateSubquery`, and `ScalarSubqueryToJoin`.
fn baseline_logical_rules() -> Vec<Arc<dyn OptimizerRule + Send + Sync>> {
    vec![
        Arc::new(ReplaceDistinctWithAggregate::new()),
        Arc::new(DecorrelatePredicateSubquery::new()),
        Arc::new(ScalarSubqueryToJoin::new()),
        Arc::new(ExtractEquijoinPredicate::new()),
    ]
}

/// Safe physical rules for Baseline `DataFusion` 56:
/// default physical rules minus `LimitPushdown` (DF-BUG-001), `ProjectionPushdown` (DF-BUG-002),
/// and `FilterPushdown` (DF-BUG-003).
fn safe_physical_rules() -> Vec<Arc<dyn PhysicalOptimizerRule + Send + Sync>> {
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

fn build_raw_ctx() -> SessionContext {
    let state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![])
        .with_physical_optimizer_rules(safe_physical_rules())
        .build();
    SessionContext::new_with_state(state)
}

fn build_baseline_ctx_empty() -> SessionContext {
    let state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(baseline_logical_rules())
        .with_physical_optimizer_rules(safe_physical_rules())
        .build();
    SessionContext::new_with_state(state)
}

async fn clone_context_with_rules(
    template_ctx: &SessionContext,
    logical_rules: Vec<Arc<dyn OptimizerRule + Send + Sync>>,
    physical_rules: Vec<Arc<dyn PhysicalOptimizerRule + Send + Sync>>,
) -> Result<SessionContext, SqlEngineError> {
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
            if let Some(provider) = schema
                .table(&table_name)
                .await
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?
            {
                let _ = ctx
                    .register_table(&table_name, provider)
                    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            }
        }
    }

    for udf in template_ctx.state().scalar_functions().values() {
        ctx.register_udf((**udf).clone());
    }

    Ok(ctx)
}

fn extract_schema_types(schema: &datafusion::common::DFSchema) -> Vec<String> {
    schema
        .fields()
        .iter()
        .map(|f| {
            arrow_to_wire_ty(f.data_type())
                .map_or_else(|_| f.data_type().to_string(), str::to_owned)
        })
        .collect()
}

fn join_err_to_panic(join_err: tokio::task::JoinError) -> EngineOutcome {
    if join_err.is_panic() {
        let panic_payload = join_err.into_panic();
        let msg = if let Some(s) = panic_payload.downcast_ref::<&str>() {
            (*s).to_owned()
        } else if let Some(s) = panic_payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "non-string panic payload".to_owned()
        };
        EngineOutcome::Panic(msg)
    } else {
        EngineOutcome::Panic(format!("task join error: {join_err}"))
    }
}

/// Execute `sql` in `ctx` inside a spawned Tokio task so any panic is caught cleanly as
/// [`EngineOutcome::Panic`].
async fn execute_sql_catch_panic(ctx: &SessionContext, sql: &str) -> EngineOutcome {
    let ctx_owned = ctx.clone();
    let sql_owned = sql.to_owned();
    let handle = tokio::task::spawn(async move {
        let df = match ctx_owned.sql(&sql_owned).await {
            Ok(df) => df,
            Err(err) => return EngineOutcome::Error(err.to_string()),
        };
        let types = extract_schema_types(df.schema());
        match df.collect().await {
            Ok(batches) => match record_batches_to_engine_outcome(&batches, types) {
                Ok(outcome) => outcome,
                Err(err) => EngineOutcome::Error(err),
            },
            Err(err) => EngineOutcome::Error(err.to_string()),
        }
    });

    match handle.await {
        Ok(res) => res,
        Err(join_err) => join_err_to_panic(join_err),
    }
}

/// Execute a pre-built [`LogicalPlan`] in `ctx` inside a spawned Tokio task with panic catching.
async fn execute_plan_catch_panic(ctx: &SessionContext, plan: LogicalPlan) -> EngineOutcome {
    let ctx_owned = ctx.clone();
    let handle = tokio::task::spawn(async move {
        let types = extract_schema_types(plan.schema().as_ref());
        let df = match ctx_owned.execute_logical_plan(plan).await {
            Ok(df) => df,
            Err(err) => return EngineOutcome::Error(err.to_string()),
        };
        match df.collect().await {
            Ok(batches) => match record_batches_to_engine_outcome(&batches, types) {
                Ok(outcome) => outcome,
                Err(err) => EngineOutcome::Error(err),
            },
            Err(err) => EngineOutcome::Error(err.to_string()),
        }
    });

    match handle.await {
        Ok(res) => res,
        Err(join_err) => join_err_to_panic(join_err),
    }
}

fn map_adapter_err(err: AdapterError) -> SqlEngineError {
    match err {
        AdapterError::Client(e) => SqlEngineError::Api(e.to_string()),
        other @ (AdapterError::UnsupportedType(_)
        | AdapterError::UnsupportedExpr(_)
        | AdapterError::UnrepresentablePlan(_)
        | AdapterError::SchemaMismatch(_)
        | AdapterError::Reconstruction(_)
        | AdapterError::DataFusion(_)) => SqlEngineError::Engine(other.to_string()),
    }
}

fn value_has_opaque(v: &Value) -> bool {
    match v {
        Value::Object(map) => {
            if map.contains_key("opaquePlan") || map.contains_key("opaqueOp") {
                return true;
            }
            map.values().any(value_has_opaque)
        }
        Value::Array(items) => items.iter().any(value_has_opaque),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

fn value_has_fallible_op(v: &Value) -> bool {
    match v {
        Value::Object(map) => {
            if let Some(Value::Object(call)) = map.get("call")
                && let Some(name) = call
                    .get("op")
                    .and_then(|op| op.get("name"))
                    .and_then(Value::as_str)
                && matches!(
                    name,
                    "divInt"
                        | "modInt"
                        | "absInt"
                        | "cast"
                        | "divDec"
                        | "modDec"
                        | "addDec"
                        | "subDec"
                        | "mulDec"
                        | "negDec"
                        | "absDec"
                )
            {
                return true;
            }
            map.values().any(value_has_fallible_op)
        }
        Value::Array(items) => items.iter().any(value_has_fallible_op),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

fn plan_may_short_circuit_error(v: &Value) -> bool {
    match v {
        Value::Object(map) => {
            if let Some(body) = map.get("and").or_else(|| map.get("or")) {
                return value_has_fallible_op(body);
            }
            if let Some(Value::Object(ite)) = map.get("ite") {
                return ite.get("then").is_some_and(value_has_fallible_op)
                    || ite.get("else").is_some_and(value_has_fallible_op)
                    || ite.get("cond").is_some_and(plan_may_short_circuit_error);
            }
            if let Some(Value::Object(coal)) = map.get("coalesce") {
                return coal.get("second").is_some_and(value_has_fallible_op)
                    || coal.get("first").is_some_and(plan_may_short_circuit_error);
            }
            if let Some(Value::Object(quant)) = map.get("quant") {
                return quant.get("pred").is_some_and(value_has_fallible_op)
                    || quant.get("plan").is_some_and(value_has_fallible_op);
            }
            if let Some(Value::Object(flt)) = map.get("filter") {
                return flt.get("pred").is_some_and(plan_may_short_circuit_error)
                    || flt.get("input").is_some_and(plan_may_short_circuit_error);
            }
            if let Some(Value::Object(join)) = map.get("join").or_else(|| map.get("depJoin")) {
                let is_existence_join = join
                    .get("kind")
                    .and_then(Value::as_str)
                    .is_some_and(|k| matches!(k, "semi" | "anti" | "antiNA" | "mark" | "mark2"));
                let cond_short_circuits = if is_existence_join {
                    join.get("cond").is_some_and(value_has_fallible_op)
                } else {
                    join.get("cond").is_some_and(plan_may_short_circuit_error)
                };
                return cond_short_circuits
                    || join.get("left").is_some_and(plan_may_short_circuit_error)
                    || join.get("right").is_some_and(plan_may_short_circuit_error);
            }
            if let Some(Value::Object(lim)) = map.get("limit") {
                let is_unsorted = lim
                    .get("order")
                    .and_then(Value::as_array)
                    .is_some_and(Vec::is_empty);
                if is_unsorted && value_has_fallible_op(v) {
                    return true;
                }
            }
            map.values().any(plan_may_short_circuit_error)
        }
        Value::Array(items) => items.iter().any(plan_may_short_circuit_error),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

fn walk_value_paths(v: &Value, prefix: &mut PlanPath, out: &mut Vec<PlanPath>) {
    out.push(prefix.clone());
    let Value::Object(map) = v else {
        return;
    };

    if let Some(child) = map.get("distinct") {
        prefix.push(Step::Input);
        walk_value_paths(child, prefix, out);
        prefix.pop();
        return;
    }

    for unary_key in ["filter", "project", "limit", "aggregate", "window"] {
        if let Some(Value::Object(body)) = map.get(unary_key)
            && let Some(input) = body.get("input")
        {
            prefix.push(Step::Input);
            walk_value_paths(input, prefix, out);
            prefix.pop();
            return;
        }
    }

    for binary_key in ["join", "setOp", "depJoin"] {
        if let Some(Value::Object(body)) = map.get(binary_key) {
            if let Some(left) = body.get("left") {
                prefix.push(Step::Left);
                walk_value_paths(left, prefix, out);
                prefix.pop();
            }
            if let Some(right) = body.get("right") {
                prefix.push(Step::Right);
                walk_value_paths(right, prefix, out);
                prefix.pop();
            }
            return;
        }
    }

    if let Some(Value::Object(body)) = map.get("letRel") {
        if let Some(bound) = body.get("bound") {
            prefix.push(Step::Bound);
            walk_value_paths(bound, prefix, out);
            prefix.pop();
        }
        if let Some(inner) = body.get("body") {
            prefix.push(Step::Body);
            walk_value_paths(inner, prefix, out);
            prefix.pop();
        }
        return;
    }

    if let Some(Value::Object(body)) = map.get("letRec") {
        if let Some(base) = body.get("base") {
            prefix.push(Step::Bound);
            walk_value_paths(base, prefix, out);
            prefix.pop();
        }
        if let Some(step) = body.get("step") {
            prefix.push(Step::Step);
            walk_value_paths(step, prefix, out);
            prefix.pop();
        }
        if let Some(inner) = body.get("body") {
            prefix.push(Step::Body);
            walk_value_paths(inner, prefix, out);
            prefix.pop();
        }
        return;
    }

    if let Some(Value::Object(body)) = map.get("opaquePlan")
        && let Some(Value::Array(inputs)) = body.get("inputs")
    {
        for (idx, child) in inputs.iter().enumerate() {
            prefix.push(Step::Child(idx));
            walk_value_paths(child, prefix, out);
            prefix.pop();
        }
    }
}

/// Collect every valid sub-plan [`PlanPath`] in `plan` (root-first pre-order).
fn walk_plan_paths(plan: &PlanJson) -> Vec<PlanPath> {
    let mut out = Vec::new();
    let mut prefix = Vec::new();
    walk_value_paths(plan.as_value(), &mut prefix, &mut out);
    out
}

fn to_client_guarantee(g: GuaranteeLevel) -> Guarantee {
    match g {
        GuaranteeLevel::Equiv => Guarantee::Equiv,
        GuaranteeLevel::Refines => Guarantee::Refines,
        GuaranteeLevel::RefinesRemoveErr => Guarantee::RefinesRemoveErr,
    }
}

fn from_client_guarantee(g: Guarantee) -> GuaranteeLevel {
    match g {
        Guarantee::Equiv => GuaranteeLevel::Equiv,
        Guarantee::Refines => GuaranteeLevel::Refines,
        Guarantee::RefinesRemoveErr => GuaranteeLevel::RefinesRemoveErr,
    }
}

/// Synchronous Apache `DataFusion` 56 engine implementing [`SqlEngine`].
pub struct DataFusionEngine {
    rt: tokio::runtime::Runtime,
    raw_ctx: SessionContext,
    baseline_ctx: SessionContext,
    ctx: SessionContext,
    client: Option<Client>,
    wire_tables: Vec<TableData>,
    wire_tables_dirty: bool,
}

impl DataFusionEngine {
    /// Create a [`DataFusionEngine`] without a `sqlemma-api` process.
    ///
    /// Supports `query`, `query_unoptimized`, `bisect_rules`, `apply_ddl`, `reset`,
    /// `load_standard_fixture`, and `load_tpch_fixture`.
    pub fn new() -> Result<Self, SqlEngineError> {
        let rt = tokio::runtime::Builder::new_multi_thread()
            .enable_all()
            .build()
            .map_err(|e| SqlEngineError::Engine(format!("failed to build tokio runtime: {e}")))?;
        Ok(Self {
            rt,
            raw_ctx: build_raw_ctx(),
            baseline_ctx: build_baseline_ctx_empty(),
            ctx: SessionContext::new(),
            client: None,
            wire_tables: Vec::new(),
            wire_tables_dirty: false,
        })
    }

    /// Create a [`DataFusionEngine`] connected to `sqlemma-api --dialect datafusion` at `api_bin`.
    pub fn with_sqlemma_api(api_bin: impl AsRef<Path>) -> Result<Self, SqlEngineError> {
        let client = Client::spawn_with_dialect(api_bin, "datafusion")
            .map_err(|e| SqlEngineError::Api(e.to_string()))?;
        Self::from_client(client)
    }

    /// Create a [`DataFusionEngine`] wrapping an existing `sqlemma-client` [`Client`].
    fn from_client(client: Client) -> Result<Self, SqlEngineError> {
        let mut engine = Self::new()?;
        engine.client = Some(client);
        Ok(engine)
    }

    /// Ensure `self.wire_tables` mirrors all tables registered in `baseline_ctx` when DDL/DML
    /// statements have been applied directly via [`SqlEngine::apply_ddl`].
    fn sync_wire_tables_if_dirty(&mut self) -> Result<(), SqlEngineError> {
        if !self.wire_tables_dirty {
            return Ok(());
        }
        let ctx = self.baseline_ctx.clone();
        let tables = self.rt.block_on(async move {
            let mut out = Vec::new();
            if let Some(catalog) = ctx.catalog("datafusion")
                && let Some(schema) = catalog.schema("public")
            {
                let mut names = schema.table_names();
                names.sort();
                for name in names {
                    let df = ctx
                        .table(&name)
                        .await
                        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
                    let wire_schema: Vec<String> = df
                        .schema()
                        .fields()
                        .iter()
                        .map(|f| {
                            arrow_to_wire_ty(f.data_type())
                                .map(str::to_owned)
                                .map_err(|e| SqlEngineError::Engine(e.to_string()))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let batches = df
                        .collect()
                        .await
                        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
                    let rows = record_batches_to_wire_rows(&batches)?;
                    out.push(TableData {
                        name,
                        schema: wire_schema,
                        rows,
                    });
                }
            }
            Ok::<Vec<TableData>, SqlEngineError>(out)
        })?;
        self.wire_tables = tables;
        self.wire_tables_dirty = false;
        Ok(())
    }

    fn install_fixture_bundle(&mut self, bundle: FixtureBundle) -> Result<(), SqlEngineError> {
        self.reset()?;
        for (name, mem) in bundle.mem_tables {
            let provider: Arc<dyn TableProvider> = mem;
            let _ = self
                .raw_ctx
                .register_table(name, Arc::clone(&provider))
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            let _ = self
                .baseline_ctx
                .register_table(name, Arc::clone(&provider))
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            let _ = self
                .ctx
                .register_table(name, provider)
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
        }
        for udf in bundle.udfs {
            self.raw_ctx.register_udf(udf.clone());
            self.baseline_ctx.register_udf(udf.clone());
            self.ctx.register_udf(udf);
        }
        self.wire_tables = bundle.wire_tables;
        self.wire_tables_dirty = false;
        Ok(())
    }

    fn require_client(&mut self) -> Result<&mut Client, SqlEngineError> {
        self.client.as_mut().ok_or_else(|| {
            SqlEngineError::UnsupportedOperation(
                "DataFusionEngine was created without a sqlemma-api client".to_owned(),
            )
        })
    }
}

impl SqlEngine for DataFusionEngine {
    fn name(&self) -> &'static str {
        "datafusion"
    }

    fn dialect(&self) -> &'static str {
        "datafusion"
    }

    fn capabilities(&self) -> DialectCapabilities {
        DialectCapabilities {
            supports_unsigned_ints: true,
            supports_tinyint: true,
            supports_opaque_udf: true,
            float_div_by_zero: FloatDivByZero::IeeeNonTrapping,
            slt_engine_tag: "postgresql",
        }
    }

    fn features(&self) -> EngineFeatures {
        let base = EngineFeatures::STANDARD_FIXTURE
            .with(EngineFeatures::TPCH_FIXTURE)
            .with(EngineFeatures::UNOPTIMIZED)
            .with(EngineFeatures::BISECT);
        if self.client.is_some() {
            base.with(EngineFeatures::SQLEMMA_EXEC)
                .with(EngineFeatures::REWRITE)
                .with(EngineFeatures::VALIDATE_BUILTIN)
                .with(EngineFeatures::RULE_FALSIFY)
        } else {
            base
        }
    }

    fn reset(&mut self) -> Result<(), SqlEngineError> {
        self.raw_ctx = build_raw_ctx();
        self.baseline_ctx = build_baseline_ctx_empty();
        self.ctx = SessionContext::new();
        self.wire_tables.clear();
        self.wire_tables_dirty = false;
        Ok(())
    }

    fn apply_ddl(&mut self, sql: &str) -> Result<(), SqlEngineError> {
        let trimmed = sql.trim();
        if trimmed.is_empty() {
            return Ok(());
        }
        let def = self.ctx.clone();
        let stmt = trimmed.to_owned();
        // Mark wire tables dirty before executing so a partially-applied DML cannot leave stale
        // cached wire tables. Execute DDL/DML once on `ctx`, then mirror the resulting registered
        // `TableProvider`s and UDFs into fresh `baseline_ctx` and `raw_ctx` so all three contexts
        // never desynchronize on error.
        self.wire_tables_dirty = true;
        let (synced_base, synced_raw) = self.rt.block_on(async move {
            let df = def
                .sql(&stmt)
                .await
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            let _ = df
                .collect()
                .await
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            let base =
                clone_context_with_rules(&def, baseline_logical_rules(), safe_physical_rules())
                    .await?;
            let raw = clone_context_with_rules(&def, vec![], safe_physical_rules()).await?;
            Ok::<_, SqlEngineError>((base, raw))
        })?;
        self.baseline_ctx = synced_base;
        self.raw_ctx = synced_raw;
        Ok(())
    }

    fn query(&mut self, sql: &str) -> Result<EngineOutcome, SqlEngineError> {
        Ok(self.rt.block_on(execute_sql_catch_panic(&self.ctx, sql)))
    }

    fn load_standard_fixture(&mut self) -> Result<(), SqlEngineError> {
        let bundle = standard_fixture_tables()?;
        self.install_fixture_bundle(bundle)
    }

    fn load_tpch_fixture(&mut self) -> Result<(), SqlEngineError> {
        let bundle = tpch_fixture_tables()?;
        self.install_fixture_bundle(bundle)
    }

    fn query_unoptimized(&mut self, sql: &str) -> Result<EngineOutcome, SqlEngineError> {
        Ok(self
            .rt
            .block_on(execute_sql_catch_panic(&self.baseline_ctx, sql)))
    }

    #[allow(clippy::too_many_lines)]
    fn bisect_rules(
        &mut self,
        sql: &str,
        baseline_outcome: &EngineOutcome,
        ordered: bool,
    ) -> Result<BisectResult, SqlEngineError> {
        let template_ctx = self.ctx.clone();
        let sql_owned = sql.to_owned();
        let base_out = baseline_outcome.clone();

        self.rt.block_on(async move {
            let base_log = baseline_logical_rules();
            let base_phys = safe_physical_rules();
            let def_log = default_logical_rules();
            let def_phys = default_physical_rules();

            // Stage 1: isolate Logical vs Physical vs Interaction.
            let log_only_ctx =
                clone_context_with_rules(&template_ctx, def_log.clone(), base_phys.clone()).await?;
            let log_only_res = execute_sql_catch_panic(&log_only_ctx, &sql_owned).await;
            let log_only_bug = is_opt_diff_bug(&base_out, &log_only_res, ordered);

            let phys_only_ctx =
                clone_context_with_rules(&template_ctx, base_log.clone(), def_phys.clone()).await?;
            let phys_only_res = execute_sql_catch_panic(&phys_only_ctx, &sql_owned).await;
            let phys_only_bug = is_opt_diff_bug(&base_out, &phys_only_res, ordered);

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
                        clone_context_with_rules(&template_ctx, candidate_log, base_phys.clone())
                            .await?;
                    let res = execute_sql_catch_panic(&ctx, &sql_owned).await;
                    if is_opt_diff_bug(&base_out, &res, ordered) {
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
                        clone_context_with_rules(&template_ctx, base_log.clone(), candidate_phys)
                            .await?;
                    let res = execute_sql_catch_panic(&ctx, &sql_owned).await;
                    if is_opt_diff_bug(&base_out, &res, ordered) {
                        culprits.push(target_name.to_owned());
                    }
                }
            }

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
                        clone_context_with_rules(&template_ctx, reduced_log, phys_for_log.clone())
                            .await?;
                    let res = execute_sql_catch_panic(&ctx, &sql_owned).await;
                    if !is_opt_diff_bug(&base_out, &res, ordered) {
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
                        clone_context_with_rules(&template_ctx, log_for_phys.clone(), reduced_phys)
                            .await?;
                    let res = execute_sql_catch_panic(&ctx, &sql_owned).await;
                    if !is_opt_diff_bug(&base_out, &res, ordered) {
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
        })
    }

    fn eval_sqlemma_exec(&mut self, sql: &str) -> Result<SqlemmaEvalOutcome, SqlEngineError> {
        self.sync_wire_tables_if_dirty()?;
        let unoptimized = match self
            .rt
            .block_on(self.raw_ctx.state().create_logical_plan(sql))
        {
            Ok(plan) => plan,
            Err(err) => return Ok(SqlemmaEvalOutcome::PlanError(err.to_string())),
        };
        let wire_schema: Vec<String> = match unoptimized
            .schema()
            .fields()
            .iter()
            .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
            .collect()
        {
            Ok(schema) => schema,
            Err(err) => return Ok(SqlemmaEvalOutcome::PlanError(err.to_string())),
        };

        let mut tctx = TranslationContext::new();
        let (plan_json, _constraints) = match lower_plan(&mut tctx, &unoptimized) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(msg) | AdapterError::UnsupportedExpr(msg)) => {
                return Ok(SqlemmaEvalOutcome::Unsupported(msg));
            }
            Err(err) => return Err(map_adapter_err(err)),
        };
        let has_opaque = value_has_opaque(plan_json.as_value());

        let tables = self.wire_tables.clone();
        let client = self.require_client()?;
        let exec_res = client
            .exec(&tables, &plan_json)
            .map_err(|e| SqlEngineError::Api(e.to_string()))?;

        Ok(match exec_res {
            ExecOutcome::OpaqueOp { .. } => SqlemmaEvalOutcome::OpaqueSkipped,
            ExecOutcome::Ok { rows, error_free } => SqlemmaEvalOutcome::Ok {
                outcome: wire_rows_to_engine_outcome(&rows, &wire_schema),
                error_free,
                has_opaque,
            },
            ExecOutcome::RuntimeError { error_free } => SqlemmaEvalOutcome::RuntimeError {
                error_free,
                has_opaque,
            },
            ExecOutcome::OutOfFuel { .. } => SqlemmaEvalOutcome::OutOfFuel,
        })
    }

    fn rewrite_and_query(
        &mut self,
        sql: &str,
        guarantee: GuaranteeLevel,
        fuel: u64,
    ) -> Result<RewriteCheckOutcome, SqlEngineError> {
        let unoptimized = match self
            .rt
            .block_on(self.raw_ctx.state().create_logical_plan(sql))
        {
            Ok(plan) => plan,
            Err(err) => return Ok(RewriteCheckOutcome::Unsupported(format!("plan: {err}"))),
        };

        let opt_res = {
            let client = self.require_client()?;
            SqlemmaOptimizerRule::optimize_with_client(
                client,
                &unoptimized,
                to_client_guarantee(guarantee),
                fuel,
            )
            .map_err(map_adapter_err)?
        };

        let (target_plan, norm, rewritten) = match opt_res {
            sqlemma_datafusion::OptimizeOutcome::Skipped => {
                return Ok(RewriteCheckOutcome::Unsupported(
                    "unsupported Arrow type or expression".to_owned(),
                ));
            }
            sqlemma_datafusion::OptimizeOutcome::Unchanged(norm) => (unoptimized, norm, false),
            sqlemma_datafusion::OptimizeOutcome::Rewritten { plan, report } => (plan, report, true),
        };

        let has_opaque = value_has_opaque(norm.plan.as_value());
        let trace_len = norm.trace.len();
        let error_free = norm.analyses.error_free;
        let rebuilt_plan_debug = if rewritten {
            Some(target_plan.display_indent().to_string())
        } else {
            None
        };
        let outcome = self
            .rt
            .block_on(execute_plan_catch_panic(&self.baseline_ctx, target_plan));

        Ok(RewriteCheckOutcome::Checked {
            outcome,
            rewritten,
            trace_len,
            error_free,
            has_opaque,
            rebuilt_plan_debug,
        })
    }

    fn validate_builtin(
        &mut self,
        sql: &str,
        fuel: u64,
    ) -> Result<ValidateOutcome, SqlEngineError> {
        let unoptimized = match self
            .rt
            .block_on(self.raw_ctx.state().create_logical_plan(sql))
        {
            Ok(plan) => plan,
            Err(err) => return Ok(ValidateOutcome::PlanError(err.to_string())),
        };
        let df_optimized = match self.ctx.state().optimize(&unoptimized) {
            Ok(plan) => plan,
            Err(err) => return Ok(ValidateOutcome::PlanError(err.to_string())),
        };

        let client = self.require_client()?;
        let report = match TranslationValidator::check_equiv_with_client(
            client,
            &unoptimized,
            &df_optimized,
            fuel,
        ) {
            Ok(r) => r,
            Err(AdapterError::UnsupportedType(msg) | AdapterError::UnsupportedExpr(msg)) => {
                return Ok(ValidateOutcome::Unsupported(msg));
            }
            Err(err) => return Err(map_adapter_err(err)),
        };

        let trace_before_len = report.trace_before.len();
        let trace_after_len = report.trace_after.len();
        Ok(match report.result {
            EquivResult::Equal => ValidateOutcome::Equal {
                trace_before_len,
                trace_after_len,
            },
            EquivResult::Unknown => ValidateOutcome::Unknown {
                trace_before_len,
                trace_after_len,
            },
        })
    }

    fn falsify_rules(&mut self, sql: &str) -> Result<RuleFalsifyCaseResult, SqlEngineError> {
        let unoptimized = match self
            .rt
            .block_on(self.raw_ctx.state().create_logical_plan(sql))
        {
            Ok(plan) => plan,
            Err(err) => {
                return Ok(RuleFalsifyCaseResult {
                    planned: false,
                    original: EngineOutcome::Unsupported(format!("plan: {err}")),
                    paths_expanded: 0,
                    moves: Vec::new(),
                });
            }
        };

        // Mirror `SqlemmaOptimizerRule`: preserve a root `Sort` (without `fetch`) outside the
        // bag-valued `Plan` IR so `limitNoneZero` is not tested against root `ORDER BY` output
        // ordering (`SPEC.md` §4.2).
        let (root_sort, target_plan) = if let datafusion::logical_expr::LogicalPlan::Sort(sort) =
            &unoptimized
            && sort.fetch.is_none()
        {
            (Some(sort.clone()), sort.input.as_ref())
        } else {
            (None, &unoptimized)
        };

        let mut tctx = TranslationContext::new();
        let (plan_json, constraints) = match lower_plan(&mut tctx, target_plan) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(msg) | AdapterError::UnsupportedExpr(msg)) => {
                return Ok(RuleFalsifyCaseResult {
                    planned: false,
                    original: EngineOutcome::Unsupported(msg),
                    paths_expanded: 0,
                    moves: Vec::new(),
                });
            }
            Err(err) => return Err(map_adapter_err(err)),
        };

        let original = self.rt.block_on(execute_plan_catch_panic(
            &self.baseline_ctx,
            unoptimized.clone(),
        ));
        let paths = walk_plan_paths(&plan_json);
        let paths_expanded = paths.len();
        let mut moves = Vec::new();

        for path in &paths {
            let expanded = {
                let client = self.require_client()?;
                client
                    .expand(&constraints, &plan_json, path, &[])
                    .map_err(|e| SqlEngineError::Api(e.to_string()))?
            };
            for mv in expanded {
                let guarantee = from_client_guarantee(mv.guarantee);
                match reconstruct_plan(&tctx, &mv.plan, target_plan.schema().as_ref()) {
                    Ok(rebuilt_inner) => {
                        let rebuilt = match &root_sort {
                            Some(sort) => datafusion::logical_expr::LogicalPlan::Sort(
                                datafusion::logical_expr::Sort {
                                    expr: sort.expr.clone(),
                                    input: Arc::new(rebuilt_inner),
                                    fetch: sort.fetch,
                                },
                            ),
                            None => rebuilt_inner,
                        };
                        let outcome = self
                            .rt
                            .block_on(execute_plan_catch_panic(&self.baseline_ctx, rebuilt));
                        moves.push(RuleFalsifyMoveOutcome {
                            rule: mv.rule,
                            guarantee,
                            outcome,
                            reconstruct_error: None,
                        });
                    }
                    Err(AdapterError::UnrepresentablePlan(_)) => {
                        // Internal IR intermediate nodes (e.g. `depJoin`, `single`, or
                        // multi-key/residual-filter null-aware `mark` joins) have no direct
                        // DataFusion LogicalPlan representation; skip rather than flagging
                        // them as soundness violations.
                    }
                    Err(err) => {
                        moves.push(RuleFalsifyMoveOutcome {
                            rule: mv.rule,
                            guarantee,
                            outcome: EngineOutcome::Error(err.to_string()),
                            reconstruct_error: Some(err.to_string()),
                        });
                    }
                }
            }
        }

        Ok(RuleFalsifyCaseResult {
            planned: true,
            original,
            paths_expanded,
            moves,
        })
    }

    fn is_expected_strict_error_diff(&mut self, sql: &str) -> Result<bool, SqlEngineError> {
        let Ok(unoptimized) = self
            .rt
            .block_on(self.raw_ctx.state().create_logical_plan(sql))
        else {
            return Ok(false);
        };
        let mut tctx = TranslationContext::new();
        let Ok((plan_json, _)) = lower_plan(&mut tctx, &unoptimized) else {
            return Ok(false);
        };
        Ok(plan_may_short_circuit_error(plan_json.as_value()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn datafusion_engine_standard_fixture_and_queries() {
        let mut engine = match DataFusionEngine::new() {
            Ok(e) => e,
            Err(e) => {
                assert_eq!(e.to_string(), "");
                return;
            }
        };
        assert_eq!(engine.name(), "datafusion");
        assert_eq!(engine.dialect(), "datafusion");

        let caps = engine.capabilities();
        assert!(caps.supports_unsigned_ints);
        assert!(caps.supports_tinyint);
        assert!(caps.supports_opaque_udf);
        assert!(caps.float_div_by_zero_non_trapping());

        let features = engine.features();
        assert!(features.supports_unoptimized());
        assert!(features.supports_bisect());
        assert!(features.supports_standard_fixture());
        assert!(features.supports_tpch_fixture());
        assert!(!features.supports_sqlemma_exec());
        assert!(!features.supports_rewrite());
        assert!(!features.supports_validate_builtin());
        assert!(!features.supports_rule_falsify());

        assert!(engine.load_standard_fixture().is_ok());

        let sql = "SELECT i64, double_i64(i64) FROM t_ints WHERE i64 IS NOT NULL AND i64 > 0";
        let def = engine.query(sql).ok();
        let base = engine.query_unoptimized(sql).ok();
        assert!(def.is_some());
        assert!(base.is_some());
        if let (Some(d), Some(b)) = (def, base) {
            assert!(d.bags_equal(&b));
            assert_eq!(d.row_count(), Some(4));
        }
    }

    #[test]
    fn datafusion_engine_tpch_fixture_and_ddl_reset() {
        let mut engine = match DataFusionEngine::new() {
            Ok(e) => e,
            Err(e) => {
                assert_eq!(e.to_string(), "");
                return;
            }
        };

        assert!(engine.load_tpch_fixture().is_ok());
        let res = engine.query("SELECT COUNT(*) FROM lineitem").ok();
        assert!(matches!(
            res,
            Some(EngineOutcome::Rows { ref rows, .. }) if rows.len() == 1
        ));

        assert!(engine.reset().is_ok());
        let after_reset = engine.query("SELECT COUNT(*) FROM lineitem").ok();
        assert!(matches!(after_reset, Some(EngineOutcome::Error(_))));

        assert!(engine.apply_ddl("CREATE TABLE t(a INT)").is_ok());
        assert!(engine.apply_ddl("INSERT INTO t VALUES (1), (2)").is_ok());
        let ddl_res = engine.query("SELECT a FROM t ORDER BY a").ok();
        let ddl_base = engine.query_unoptimized("SELECT a FROM t ORDER BY a").ok();
        if let (Some(d), Some(b)) = (ddl_res, ddl_base) {
            assert!(d.bags_equal(&b));
            assert_eq!(d.row_count(), Some(2));
        }
    }

    #[test]
    fn datafusion_engine_float_canonicalization_matches_wire() {
        let mut engine = match DataFusionEngine::new() {
            Ok(e) => e,
            Err(e) => {
                assert_eq!(e.to_string(), "");
                return;
            }
        };
        assert!(engine.load_standard_fixture().is_ok());
        let out = engine
            .query_unoptimized("SELECT f64 FROM t_floats WHERE id IN (1, 2, 8, 9)")
            .ok();
        let wire = wire_rows_to_engine_outcome(
            &[
                vec![serde_json::json!(0.0_f64.to_bits())],
                vec![serde_json::json!((-0.0_f64).to_bits())],
                vec![serde_json::json!(f64::NAN.to_bits())],
                vec![serde_json::json!(f64::NAN.to_bits())],
            ],
            &["float64".to_owned()],
        );
        if let Some(o) = out {
            assert!(o.bags_equal(&wire));
        }
    }

    #[test]
    fn short_circuit_error_detection_is_position_scoped() {
        let mut engine = match DataFusionEngine::new() {
            Ok(e) => e,
            Err(e) => {
                assert_eq!(e.to_string(), "");
                return;
            }
        };
        assert!(engine.apply_ddl("CREATE TABLE a(k BIGINT)").is_ok());
        assert!(engine.apply_ddl("CREATE TABLE b(k BIGINT)").is_ok());

        // Fallible op in a projection above a join is NOT in a short-circuitable position.
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT 1 / (a.k + 1) FROM a JOIN b ON a.k = b.k")
                .ok(),
            Some(false)
        );
        // Fallible op in CASE THEN branch IS short-circuitable.
        assert_eq!(
            engine
                .is_expected_strict_error_diff(
                    "SELECT CASE WHEN k > 0 THEN 1 / k ELSE 0 END FROM a"
                )
                .ok(),
            Some(true)
        );
        // Fallible op ONLY in CASE condition is NOT short-circuitable.
        assert_eq!(
            engine
                .is_expected_strict_error_diff(
                    "SELECT CASE WHEN 1 / k > 0 THEN 1 ELSE 0 END FROM a"
                )
                .ok(),
            Some(false)
        );
        // DataFusion evaluates `COALESCE` arguments eagerly (not short-circuiting), so
        // `lower_coalesce_fn` only lowers `COALESCE` to `sqlemma`'s lazy `coalesce` when
        // non-first arguments are statically error-free; fallible rhs lowers as `opaqueOp`.
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT COALESCE(1 / k, 0) FROM a")
                .ok(),
            Some(false)
        );
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT COALESCE(k, 1 / k) FROM a")
                .ok(),
            Some(false)
        );
        // Bare fallible op in WHERE or INNER JOIN ON is NOT short-circuitable.
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT k FROM a WHERE 1 / k > 0")
                .ok(),
            Some(false)
        );
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT a.k FROM a JOIN b ON a.k / b.k = 1")
                .ok(),
            Some(false)
        );
        // Conjunction in WHERE and EXISTS predicate ARE short-circuitable.
        assert_eq!(
            engine
                .is_expected_strict_error_diff("SELECT k FROM a WHERE k > 0 AND 1 / k > 0")
                .ok(),
            Some(true)
        );
        assert_eq!(
            engine
                .is_expected_strict_error_diff(
                    "SELECT a.k FROM a WHERE EXISTS (SELECT 1 FROM b WHERE 1 / b.k > 0)"
                )
                .ok(),
            Some(true)
        );
    }

    #[test]
    fn apply_ddl_keeps_contexts_synchronized_after_failed_statement() {
        let mut engine = match DataFusionEngine::new() {
            Ok(e) => e,
            Err(e) => {
                assert_eq!(e.to_string(), "");
                return;
            }
        };
        assert!(engine.apply_ddl("CREATE TABLE t(a INT)").is_ok());
        assert!(engine.apply_ddl("INSERT INTO t VALUES (1)").is_ok());
        // Invalid DDL fails cleanly without desynchronizing `ctx` and `baseline_ctx`.
        assert!(engine.apply_ddl("CREATE TABLE t(a INT)").is_err());
        let def = engine.query("SELECT a FROM t").ok();
        let base = engine.query_unoptimized("SELECT a FROM t").ok();
        assert_eq!(def, base);
    }
}
