use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use datafusion::arrow::datatypes::{DataType, Field, TimeUnit};
use datafusion::catalog::cte_worktable::CteWorkTable;
use datafusion::common::tree_node::{Transformed, TreeNode};
use datafusion::common::{Column, DFSchema, NullEquality, ScalarValue, Spans, TableReference};
use datafusion::datasource::provider_as_source;
use datafusion::logical_expr::expr::{
    AggregateFunction, AggregateFunctionParams, Exists, InSubquery, SetComparison, SetQuantifier,
    WindowFunction, WindowFunctionParams,
};
use datafusion::logical_expr::logical_plan::builder::build_join_schema;
use datafusion::logical_expr::{
    Aggregate, BinaryExpr, Case, Cast, Distinct, EmptyRelation, Expr, ExprSchemable, Filter, Join,
    JoinConstraint, JoinType, Limit, LogicalPlan, LogicalPlanBuilder, MaterializedCte,
    MaterializedCteId, MaterializedCtePlan, MaterializedCteScan, Operator, Projection,
    RecursiveQuery, Sort, SortExpr, Subquery, SubqueryAlias, Union, Window, WindowFrame,
    WindowFrameBound, WindowFrameUnits, WindowFunctionDefinition,
};
use serde_json::Value;

use crate::error::AdapterError;
use crate::translate::lower_expr::{expr_is_deterministic, expr_is_statically_error_free};
use crate::translate::{
    PLACEHOLDER_PREFIX, TranslationContext, align_plan_schema, arrow_to_wire_ty, concat_df_schemas,
    fields_collide, req_arr, req_bool, req_field, req_obj, req_str, req_usize,
    schema_has_duplicate_field_names, schemas_have_field_collision, single_entry, unshift_ir_depth,
    wire_ty_to_arrow,
};

#[derive(Clone)]
pub(crate) enum RecBinding {
    Row(DFSchema),
    LetRel {
        id: MaterializedCteId,
        name: String,
        schema: Arc<DFSchema>,
    },
    LetRecWorkTable {
        scan: LogicalPlan,
    },
}

struct RecFrame {
    binding: RecBinding,
    prev_has_local_row_frame: bool,
}

pub(crate) struct RecState {
    frames: Vec<RecFrame>,
    alias_counter: usize,
    has_local_row_frame: bool,
    outer_ref_collectors: Vec<(usize, Vec<Expr>)>,
}

impl RecState {
    pub(crate) fn new() -> Self {
        Self {
            frames: Vec::new(),
            alias_counter: 0,
            has_local_row_frame: true,
            outer_ref_collectors: Vec::new(),
        }
    }

    fn next_alias_id(&mut self) -> usize {
        let id = self.alias_counter;
        self.alias_counter += 1;
        id
    }

    fn push_row(&mut self, schema: DFSchema) {
        self.frames.push(RecFrame {
            binding: RecBinding::Row(schema),
            prev_has_local_row_frame: self.has_local_row_frame,
        });
        self.has_local_row_frame = true;
    }

    fn push_binding(&mut self, binding: RecBinding) {
        self.frames.push(RecFrame {
            binding,
            prev_has_local_row_frame: self.has_local_row_frame,
        });
    }

    fn pop(&mut self) {
        let popped = self.frames.pop();
        debug_assert!(popped.is_some(), "RecState push/pop imbalance");
        if let Some(frame) = popped {
            self.has_local_row_frame = frame.prev_has_local_row_frame;
        }
    }

    fn set_has_local_row_frame(&mut self, has_local: bool) -> bool {
        std::mem::replace(&mut self.has_local_row_frame, has_local)
    }

    fn push_outer_ref_collector(&mut self) {
        self.outer_ref_collectors
            .push((self.frames.len(), Vec::new()));
    }

    fn pop_outer_ref_collector(&mut self) -> Vec<Expr> {
        let popped = self.outer_ref_collectors.pop();
        debug_assert!(popped.is_some(), "RecState outer_ref_collectors imbalance");
        popped.map_or_else(Vec::new, |(_, refs)| refs)
    }

    fn record_outer_ref(&mut self, target_pos: usize, expr: &Expr) {
        for (base_len, collected) in &mut self.outer_ref_collectors {
            if target_pos < *base_len && !collected.contains(expr) {
                collected.push(expr.clone());
            }
        }
    }

    fn record_opaque_outer_ref(&mut self, expr: &Expr) {
        for (base_len, collected) in &mut self.outer_ref_collectors {
            if *base_len > 0 && !collected.contains(expr) {
                collected.push(expr.clone());
            }
        }
    }
}

pub(crate) fn reconstruct_plan_root(
    ctx: &TranslationContext,
    v: &Value,
) -> Result<LogicalPlan, AdapterError> {
    let mut state = RecState::new();
    reconstruct_plan_inner(ctx, v, &mut state)
}

fn dedup_field_name(base: &str, used: &mut HashSet<String>) -> String {
    if used.insert(base.to_owned()) {
        return base.to_owned();
    }
    let mut suffix = 1_usize;
    loop {
        let candidate = format!("{base}_{suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn default_parameterized_null_wire_ty(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Literal(ScalarValue::Decimal128(None, 38, 0), _) => Some("decimal128"),
        Expr::Literal(ScalarValue::TimestampNanosecond(None, None), _) => Some("timestamp"),
        Expr::Literal(ScalarValue::Utf8(None), _) => Some("utf8"),
        _ => None,
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn is_default_parameterized_dt(dt: &DataType) -> Option<&'static str> {
    match dt {
        DataType::Decimal128(38, 0) => Some("decimal128"),
        DataType::Timestamp(TimeUnit::Nanosecond, None) => Some("timestamp"),
        DataType::Utf8 => Some("utf8"),
        _ => None,
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn typed_null_scalar_for_dt(dt: &DataType) -> Option<ScalarValue> {
    match dt {
        DataType::Decimal128(p, s) => Some(ScalarValue::Decimal128(None, *p, *s)),
        DataType::Timestamp(TimeUnit::Second, tz) => {
            Some(ScalarValue::TimestampSecond(None, tz.clone()))
        }
        DataType::Timestamp(TimeUnit::Millisecond, tz) => {
            Some(ScalarValue::TimestampMillisecond(None, tz.clone()))
        }
        DataType::Timestamp(TimeUnit::Microsecond, tz) => {
            Some(ScalarValue::TimestampMicrosecond(None, tz.clone()))
        }
        DataType::Timestamp(TimeUnit::Nanosecond, tz) => {
            Some(ScalarValue::TimestampNanosecond(None, tz.clone()))
        }
        DataType::Utf8 => Some(ScalarValue::Utf8(None)),
        DataType::LargeUtf8 => Some(ScalarValue::LargeUtf8(None)),
        DataType::Utf8View => Some(ScalarValue::Utf8View(None)),
        _ => None,
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn rewrite_default_null_literal(expr: Expr, wire_ty: &str, target_dt: &DataType) -> Expr {
    if default_parameterized_null_wire_ty(&expr) == Some(wire_ty) {
        return typed_null_scalar_for_dt(target_dt).map_or(expr, |s| Expr::Literal(s, None));
    }
    if let Expr::Case(case) = expr {
        let when_then_expr = case
            .when_then_expr
            .into_iter()
            .map(|(w, t)| {
                (
                    w,
                    Box::new(rewrite_default_null_literal(*t, wire_ty, target_dt)),
                )
            })
            .collect();
        let else_expr = case
            .else_expr
            .map(|e| Box::new(rewrite_default_null_literal(*e, wire_ty, target_dt)));
        return Expr::Case(Case::new(case.expr, when_then_expr, else_expr));
    }
    if let Expr::ScalarFunction(mut sf) = expr {
        if sf.func.name().eq_ignore_ascii_case("coalesce") {
            sf.args = sf
                .args
                .into_iter()
                .map(|arg| rewrite_default_null_literal(arg, wire_ty, target_dt))
                .collect();
        }
        return Expr::ScalarFunction(sf);
    }
    expr
}

fn align_null_literal_to_type(expr: Expr, target_dt: &DataType, schema: &DFSchema) -> Expr {
    let Some(expr_dt) = expr.get_type(schema).ok() else {
        return expr;
    };
    if expr_dt == *target_dt {
        return expr;
    }
    if let Some(wire_ty) = is_default_parameterized_dt(&expr_dt)
        && arrow_to_wire_ty(target_dt).ok() == Some(wire_ty)
    {
        return rewrite_default_null_literal(expr, wire_ty, target_dt);
    }
    expr
}

fn align_null_literal_branches(a: Expr, b: Expr, schema: &DFSchema) -> (Expr, Expr) {
    let a_dt = a.get_type(schema).ok();
    let b_dt = b.get_type(schema).ok();
    let (Some(a_dt), Some(b_dt)) = (a_dt, b_dt) else {
        return (a, b);
    };
    if a_dt == b_dt {
        return (a, b);
    }
    if let Some(wire_ty) = is_default_parameterized_dt(&a_dt)
        && arrow_to_wire_ty(&b_dt).ok() == Some(wire_ty)
    {
        return (rewrite_default_null_literal(a, wire_ty, &b_dt), b);
    }
    if let Some(wire_ty) = is_default_parameterized_dt(&b_dt)
        && arrow_to_wire_ty(&a_dt).ok() == Some(wire_ty)
    {
        return (a, rewrite_default_null_literal(b, wire_ty, &a_dt));
    }
    (a, b)
}

pub(crate) fn reconstruct_plan_inner(
    ctx: &TranslationContext,
    v: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let (tag, body) = single_entry(v)?;
    match tag {
        "scan" => {
            let obj = req_obj(body, "scan")?;
            let name = req_str(obj, "name")?;
            let scan = ctx.table_scans.get(name).ok_or_else(|| {
                AdapterError::Reconstruction(format!("unknown table scan `{name}` in context"))
            })?;
            Ok(LogicalPlan::TableScan(scan.clone()))
        }
        "values" => reconstruct_values(ctx, body, state),
        "filter" => {
            let obj = req_obj(body, "filter")?;
            let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, state)?;
            let in_schema = input.schema().as_ref().clone();
            state.push_row(in_schema.clone());
            let pred_res = reconstruct_expr(ctx, &in_schema, req_field(obj, "pred")?, state);
            state.pop();
            let pred = pred_res?;
            if let LogicalPlan::Filter(inner) = input {
                if expr_is_statically_error_free(&pred, inner.input.schema().as_ref()) {
                    let combined = inner.predicate.and(pred);
                    return Ok(LogicalPlan::Filter(Filter::try_new(combined, inner.input)?));
                }
                return Ok(LogicalPlan::Filter(Filter::try_new(
                    pred,
                    Arc::new(LogicalPlan::Filter(inner)),
                )?));
            }
            Ok(LogicalPlan::Filter(Filter::try_new(pred, Arc::new(input))?))
        }
        "project" => {
            let obj = req_obj(body, "project")?;
            let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, state)?;
            let in_schema = input.schema().as_ref().clone();
            let raw_exprs = req_arr(obj, "exprs")?;
            state.push_row(in_schema.clone());
            let mut exprs = Vec::with_capacity(raw_exprs.len());
            for e in raw_exprs {
                match reconstruct_expr(ctx, &in_schema, e, state) {
                    Ok(ex) => exprs.push(ex),
                    Err(err) => {
                        state.pop();
                        return Err(err);
                    }
                }
            }
            state.pop();
            let deduped = deduplicate_projection_exprs(exprs);
            Ok(LogicalPlan::Projection(Projection::try_new(
                deduped,
                Arc::new(input),
            )?))
        }
        "distinct" => {
            let input = reconstruct_plan_inner(ctx, body, state)?;
            Ok(LogicalPlan::Distinct(Distinct::All(Arc::new(input))))
        }
        "join" => reconstruct_join(ctx, body, state),
        "setOp" => reconstruct_set_op(ctx, body, state),
        "limit" => reconstruct_limit(ctx, body, state),
        "aggregate" => reconstruct_aggregate(ctx, body, state),
        "window" => reconstruct_window(ctx, body, state),
        "letRel" => reconstruct_let_rel(ctx, body, state),
        "letRec" => reconstruct_let_rec(ctx, body, state),
        "relRef" => reconstruct_rel_ref(body, &state.frames),
        "depJoin" => Err(AdapterError::UnrepresentablePlan(
            "depJoin has no direct DataFusion LogicalPlan equivalent".to_owned(),
        )),
        "opaquePlan" => reconstruct_opaque_plan(ctx, body, state),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported plan node `{other}` in reconstruction"
        ))),
    }
}

fn reconstruct_let_rel(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "letRel")?;
    let bound = reconstruct_plan_inner(ctx, req_field(obj, "bound")?, state)?;
    let id = MaterializedCteId::next();
    let idx = state.next_alias_id();
    let name = format!("__sqlemma_cte_{idx}");
    let schema = Arc::clone(bound.schema());

    state.push_binding(RecBinding::LetRel {
        id,
        name: name.clone(),
        schema,
    });
    let cont_res = reconstruct_plan_inner(ctx, req_field(obj, "body")?, state);
    state.pop();
    let continuation = cont_res?;

    Ok(LogicalPlan::MaterializedCte(MaterializedCtePlan::Cte(
        MaterializedCte {
            id,
            name,
            cte: Arc::new(bound),
            continuation: Arc::new(continuation),
        },
    )))
}

fn reconstruct_let_rec(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "letRec")?;
    let all = req_bool(obj, "all")?;
    let base = reconstruct_plan_inner(ctx, req_field(obj, "base")?, state)?;
    let base_schema = Arc::clone(base.schema());

    let idx = state.next_alias_id();
    let name = format!("__sqlemma_rec_{idx}");

    // Build a CteWorkTable and RecursiveQuery schema with nullable fields matching DataFusion's
    // `create_cte_work_table` (since recursive terms may widen nullability relative to `base`).
    // Deduplicate unqualified field names consistently across both `work_arrow_schema` and
    // `rq_schema` so `CteWorkTable` and `RecursiveQuery` have matching Arrow schemas.
    let mut used_names = HashSet::with_capacity(base_schema.fields().len());
    let dedup_names: Vec<String> = base_schema
        .fields()
        .iter()
        .map(|f| dedup_field_name(f.name(), &mut used_names))
        .collect();
    let arrow_fields: Vec<Field> = base_schema
        .fields()
        .iter()
        .zip(&dedup_names)
        .map(|(f, unique_name)| Field::new(unique_name, f.data_type().clone(), true))
        .collect();
    let work_arrow_schema = Arc::new(datafusion::arrow::datatypes::Schema::new(arrow_fields));
    let rq_fields: Vec<(Option<TableReference>, Arc<Field>)> = base_schema
        .iter()
        .zip(&dedup_names)
        .map(|((q, f), unique_name)| {
            (
                q.cloned(),
                Arc::new(Field::new(unique_name, f.data_type().clone(), true)),
            )
        })
        .collect();
    let rq_schema = Arc::new(DFSchema::new_with_metadata(rq_fields, HashMap::new())?);
    let work_table = Arc::new(CteWorkTable::new(&name, Arc::clone(&work_arrow_schema)));
    let work_source = provider_as_source(work_table);
    let work_scan = LogicalPlanBuilder::scan(name.clone(), work_source, None)?.build()?;

    state.push_binding(RecBinding::LetRecWorkTable { scan: work_scan });
    let step_res = reconstruct_plan_inner(ctx, req_field(obj, "step")?, state);
    state.pop();
    let step_raw = step_res?;
    let base_aligned = align_plan_schema(base, rq_schema.as_ref())?;
    let step = align_plan_schema(step_raw, rq_schema.as_ref())?;

    let rq_plan = LogicalPlan::RecursiveQuery(RecursiveQuery {
        name,
        static_term: Arc::new(base_aligned),
        recursive_term: Arc::new(step),
        is_distinct: !all,
        schema: Arc::clone(&rq_schema),
    });

    let body_val = req_field(obj, "body")?;
    // The canonical root `RecursiveQuery` lowered by `lower_recursive_query` has `body = relRef 0`.
    if body_val
        .as_object()
        .is_some_and(|m| m.len() == 1 && m.get("relRef").and_then(Value::as_u64) == Some(0))
    {
        return Ok(rq_plan);
    }
    let ref_count = count_rel_ref_at_depth(body_val, 0);
    if ref_count == 0 {
        return Err(AdapterError::UnrepresentablePlan(
            "0-use letRec cannot safely drop recursive query errors/divergence".to_owned(),
        ));
    }
    // Always wrap non-trivial `letRec` bodies in `MaterializedCte` so `rq_plan` is evaluated
    // eagerly once (even if its sole reference sits inside a subquery or non-strict position).
    let cte_id = MaterializedCteId::next();
    let cte_idx = state.next_alias_id();
    let cte_name = format!("__sqlemma_rec_cte_{cte_idx}");
    state.push_binding(RecBinding::LetRel {
        id: cte_id,
        name: cte_name.clone(),
        schema: rq_schema,
    });
    let cont_res = reconstruct_plan_inner(ctx, body_val, state);
    state.pop();
    let continuation = cont_res?;
    Ok(LogicalPlan::MaterializedCte(MaterializedCtePlan::Cte(
        MaterializedCte {
            id: cte_id,
            name: cte_name,
            cte: Arc::new(rq_plan),
            continuation: Arc::new(continuation),
        },
    )))
}

/// Count occurrences of `relRef` pointing to the binding at `target_depth` in plan JSON `v`.
fn count_rel_ref_at_depth(v: &Value, target_depth: usize) -> usize {
    let Ok((tag, body)) = single_entry(v) else {
        return 0;
    };
    match tag {
        "relRef" => usize::from(body.as_u64() == u64::try_from(target_depth).ok()),
        "values" => body
            .as_object()
            .and_then(|o| o.get("rows"))
            .and_then(Value::as_array)
            .map_or(0, |rows| {
                rows.iter()
                    .filter_map(Value::as_array)
                    .flatten()
                    .map(|e| count_rel_ref_in_expr(e, target_depth))
                    .sum()
            }),
        "filter" => body.as_object().map_or(0, |o| {
            o.get("input")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("pred")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth + 1))
        }),
        "project" => body.as_object().map_or(0, |o| {
            o.get("input")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("exprs").and_then(Value::as_array).map_or(0, |es| {
                    es.iter()
                        .map(|e| count_rel_ref_in_expr(e, target_depth + 1))
                        .sum()
                })
        }),
        "distinct" => count_rel_ref_at_depth(body, target_depth),
        "aggregate" | "window" | "limit" => body
            .as_object()
            .and_then(|o| o.get("input"))
            .map_or(0, |p| count_rel_ref_at_depth(p, target_depth)),
        "join" => body.as_object().map_or(0, |o| {
            o.get("left")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("right")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("cond")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth + 1))
        }),
        "depJoin" => body.as_object().map_or(0, |o| {
            o.get("left")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("right")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth + 1))
                + o.get("cond")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth + 1))
        }),
        "setOp" => body.as_object().map_or(0, |o| {
            o.get("left")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("right")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
        }),
        "letRel" => body.as_object().map_or(0, |o| {
            o.get("bound")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("body")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth + 1))
        }),
        "letRec" => body.as_object().map_or(0, |o| {
            o.get("base")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("step")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth + 1))
                + o.get("body")
                    .map_or(0, |p| count_rel_ref_at_depth(p, target_depth + 1))
        }),
        "opaquePlan" => body
            .as_object()
            .and_then(|o| o.get("inputs"))
            .and_then(Value::as_array)
            .map_or(0, |ps| {
                ps.iter()
                    .map(|p| count_rel_ref_at_depth(p, target_depth))
                    .sum()
            }),
        _ => 0,
    }
}

fn count_rel_ref_in_expr(v: &Value, target_depth: usize) -> usize {
    let Ok((tag, body)) = single_entry(v) else {
        return 0;
    };
    match tag {
        "scalar" => body
            .as_object()
            .and_then(|o| o.get("plan"))
            .map_or(0, |p| count_rel_ref_at_depth(p, target_depth)),
        "quant" => body.as_object().map_or(0, |o| {
            o.get("plan")
                .map_or(0, |p| count_rel_ref_at_depth(p, target_depth))
                + o.get("pred")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth + 1))
        }),
        "and" | "or" | "eq" | "notDistinct" => body.as_object().map_or(0, |o| {
            o.get("left")
                .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
                + o.get("right")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
        }),
        "not" | "isNull" => count_rel_ref_in_expr(body, target_depth),
        "ite" => body.as_object().map_or(0, |o| {
            o.get("cond")
                .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
                + o.get("then")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
                + o.get("else")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
        }),
        "coalesce" => body.as_object().map_or(0, |o| {
            o.get("first")
                .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
                + o.get("second")
                    .map_or(0, |e| count_rel_ref_in_expr(e, target_depth))
        }),
        "call" | "opaqueOp" => body
            .as_object()
            .and_then(|o| o.get("args"))
            .and_then(Value::as_array)
            .map_or(0, |es| {
                es.iter()
                    .map(|e| count_rel_ref_in_expr(e, target_depth))
                    .sum()
            }),
        _ => 0,
    }
}

fn reconstruct_rel_ref(body: &Value, rec_frames: &[RecFrame]) -> Result<LogicalPlan, AdapterError> {
    let depth = usize::try_from(body.as_u64().ok_or_else(|| {
        AdapterError::Reconstruction("relRef depth must be non-negative integer".to_owned())
    })?)
    .map_err(|_| AdapterError::Reconstruction("relRef depth overflows usize".to_owned()))?;
    let len = rec_frames.len();
    if depth >= len {
        return Err(AdapterError::Reconstruction(format!(
            "relRef depth {depth} out of range (scope len {len})"
        )));
    }
    let Some(frame) = rec_frames.get(len - 1 - depth) else {
        return Err(AdapterError::Reconstruction(format!(
            "relRef depth {depth} out of range"
        )));
    };
    match &frame.binding {
        RecBinding::LetRel { id, name, schema } => Ok(LogicalPlan::MaterializedCte(
            MaterializedCtePlan::Scan(MaterializedCteScan {
                id: *id,
                name: name.clone(),
                schema: Arc::clone(schema),
            }),
        )),
        RecBinding::LetRecWorkTable { scan } => Ok(scan.clone()),
        RecBinding::Row(_) => Err(AdapterError::Reconstruction(format!(
            "relRef depth {depth} points to a row frame, not a relation"
        ))),
    }
}

fn deduplicate_projection_exprs(exprs: Vec<Expr>) -> Vec<Expr> {
    let mut seen: Vec<(Option<TableReference>, String)> = Vec::with_capacity(exprs.len());
    let mut out = Vec::with_capacity(exprs.len());
    for (i, expr) in exprs.into_iter().enumerate() {
        let (q, name) = expr.qualified_name();
        let collides = seen
            .iter()
            .any(|(sq, sname)| fields_collide(sq.as_ref(), sname, q.as_ref(), &name));
        if collides {
            let mut alias = format!("__sqlemma_c{i}");
            let mut suffix = 0_usize;
            while seen
                .iter()
                .any(|(sq, sname)| fields_collide(sq.as_ref(), sname, None, &alias))
            {
                suffix += 1;
                alias = format!("__sqlemma_c{i}_{suffix}");
            }
            seen.push((None, alias.clone()));
            out.push(expr.alias(alias));
        } else {
            seen.push((q, name));
            out.push(expr);
        }
    }
    out
}

fn reconstruct_values(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "values")?;
    let schema_arr = req_arr(obj, "schema")?;
    let rows_arr = req_arr(obj, "rows")?;

    let mut wire_types = Vec::with_capacity(schema_arr.len());
    let mut col_dts = Vec::with_capacity(schema_arr.len());
    for ty_val in schema_arr {
        let ty_str = ty_val.as_str().ok_or_else(|| {
            AdapterError::Reconstruction("values schema entry must be a string".to_owned())
        })?;
        wire_types.push(ty_str);
        col_dts.push(wire_ty_to_arrow(ty_str)?);
    }

    if rows_arr.is_empty() {
        let fields = col_dts
            .into_iter()
            .enumerate()
            .map(|(i, dt)| (None, Arc::new(Field::new(format!("c{i}"), dt, true))))
            .collect();
        let df_schema = Arc::new(DFSchema::new_with_metadata(fields, HashMap::new())?);
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: false,
            schema: df_schema,
        }));
    }
    if rows_arr.len() == 1 && schema_arr.is_empty() {
        let df_schema = Arc::new(DFSchema::new_with_metadata(Vec::new(), HashMap::new())?);
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: true,
            schema: df_schema,
        }));
    }

    // `Plan.values` evaluates in context `Γ` with no new row frame pushed, so depth 0 indexes
    // `state.scope` directly as an `OuterReferenceColumn`.
    let empty_schema = DFSchema::empty();
    let prev_has_local = state.set_has_local_row_frame(false);
    let mut values = Vec::with_capacity(rows_arr.len());
    for row_val in rows_arr {
        let Some(row_elems) = row_val.as_array() else {
            state.set_has_local_row_frame(prev_has_local);
            return Err(AdapterError::Reconstruction(
                "values row must be an array".to_owned(),
            ));
        };
        let mut row_exprs = Vec::with_capacity(row_elems.len());
        for elem in row_elems {
            match reconstruct_expr(ctx, &empty_schema, elem, state) {
                Ok(ex) => row_exprs.push(ex),
                Err(err) => {
                    state.set_has_local_row_frame(prev_has_local);
                    return Err(err);
                }
            }
        }
        values.push(row_exprs);
    }
    state.set_has_local_row_frame(prev_has_local);

    // Infer parameterized Arrow types (e.g. `Decimal128(38, 2)`, `Timestamp(u, tz)`, `LargeUtf8`,
    // `Utf8View`) from concrete cells in each column and align default-typed NULL literals to them.
    for (col_idx, (&wire_ty, col_dt)) in wire_types.iter().zip(col_dts.iter_mut()).enumerate() {
        if let Some(inferred_dt) = values.iter().find_map(|row| {
            let cell = row.get(col_idx)?;
            if default_parameterized_null_wire_ty(cell).is_some() {
                return None;
            }
            let dt = cell.get_type(&empty_schema).ok()?;
            if arrow_to_wire_ty(&dt).ok() == Some(wire_ty) && dt != *col_dt {
                Some(dt)
            } else {
                None
            }
        }) {
            *col_dt = inferred_dt;
            for row in &mut values {
                if let Some(cell) = row.get_mut(col_idx) {
                    let cur = std::mem::replace(cell, Expr::Literal(ScalarValue::Null, None));
                    *cell = rewrite_default_null_literal(cur, wire_ty, col_dt);
                }
            }
        }
    }

    let fields = col_dts
        .into_iter()
        .enumerate()
        .map(|(i, dt)| (None, Arc::new(Field::new(format!("c{i}"), dt, true))))
        .collect();
    let df_schema = Arc::new(DFSchema::new_with_metadata(fields, HashMap::new())?);

    Ok(LogicalPlan::Values(datafusion::logical_expr::Values {
        schema: df_schema,
        values,
    }))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn split_and_conjuncts(expr: Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::BinaryExpr(BinaryExpr {
            left,
            op: Operator::And,
            right,
        }) => {
            split_and_conjuncts(*left, out);
            split_and_conjuncts(*right, out);
        }
        other => out.push(other),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn expr_refs_only_schema(expr: &Expr, schema: &DFSchema) -> bool {
    let mut ok = true;
    let mut has_local_col = false;
    let _ = expr.apply(|node| {
        match node {
            Expr::Column(col) => {
                if schema.index_of_column(col).is_err() {
                    ok = false;
                } else {
                    has_local_col = true;
                }
            }
            Expr::OuterReferenceColumn(_, _)
            | Expr::ScalarSubquery(_)
            | Expr::Exists(_)
            | Expr::InSubquery(_)
            | Expr::SetComparison(_) => {
                ok = false;
            }
            _ => {}
        }
        if ok {
            Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
        } else {
            Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
        }
    });
    ok && has_local_col
}

fn disambiguate_join_right(
    left: &LogicalPlan,
    mut right: LogicalPlan,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    if schemas_have_field_collision(left.schema().as_ref(), right.schema().as_ref()) {
        let alias_idx = state.next_alias_id();
        let alias_name = format!("__sqlemma_r_{alias_idx}");
        let needs_rename = schema_has_duplicate_field_names(right.schema().as_ref())
            || left.schema().iter().any(|(lq, lf)| {
                lq.is_none()
                    && right
                        .schema()
                        .fields()
                        .iter()
                        .any(|rf| rf.name() == lf.name())
            });
        if needs_rename {
            let mut used: HashSet<String> = left
                .schema()
                .fields()
                .iter()
                .map(|f| f.name().clone())
                .collect();
            let proj_exprs: Vec<Expr> = right
                .schema()
                .iter()
                .enumerate()
                .map(|(i, (q, f))| {
                    let alias =
                        dedup_field_name(&format!("__sqlemma_r_{alias_idx}_c{i}"), &mut used);
                    Expr::Column(Column::from((q, f.as_ref()))).alias(alias)
                })
                .collect();
            right = LogicalPlan::Projection(Projection::try_new(proj_exprs, Arc::new(right))?);
        }
        right = LogicalPlan::SubqueryAlias(SubqueryAlias::try_new(Arc::new(right), alias_name)?);
    }
    Ok(right)
}

/// Attempt to promote `(l, r)` (or swapped `(r, l)`) into a `Join::on` equijoin key pair when
/// both sides are statically error-free and have matching Arrow `DataType`s (aligning a default
/// wire type on an `EmptyRelation` child via a cast on 0 rows).
fn try_promote_equijoin_keys(
    left: &LogicalPlan,
    right: &LogicalPlan,
    l: &Expr,
    r: &Expr,
) -> Option<(Expr, Expr)> {
    let try_dir = |k_l: &Expr, k_r: &Expr| -> Option<(Expr, Expr)> {
        if !(expr_refs_only_schema(k_l, left.schema().as_ref())
            && expr_refs_only_schema(k_r, right.schema().as_ref())
            && expr_is_statically_error_free(k_l, left.schema().as_ref())
            && expr_is_statically_error_free(k_r, right.schema().as_ref()))
        {
            return None;
        }
        let l_dt = k_l.get_type(left.schema().as_ref()).ok()?;
        let r_dt = k_r.get_type(right.schema().as_ref()).ok()?;
        if l_dt == r_dt {
            return Some((k_l.clone(), k_r.clone()));
        }
        if matches!(right, LogicalPlan::EmptyRelation(_))
            && let Some(r_wire) = is_default_parameterized_dt(&r_dt)
            && arrow_to_wire_ty(&l_dt).ok() == Some(r_wire)
        {
            return Some((
                k_l.clone(),
                Expr::Cast(Cast::new(Box::new(k_r.clone()), l_dt)),
            ));
        }
        if matches!(left, LogicalPlan::EmptyRelation(_))
            && let Some(l_wire) = is_default_parameterized_dt(&l_dt)
            && arrow_to_wire_ty(&r_dt).ok() == Some(l_wire)
        {
            return Some((
                Expr::Cast(Cast::new(Box::new(k_l.clone()), r_dt)),
                k_r.clone(),
            ));
        }
        None
    };
    try_dir(l, r).or_else(|| try_dir(r, l))
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "only Literal(true) and Eq/IsNotDistinctFrom promote to Join::on; all other Expr variants stay in filter"
)]
fn reconstruct_join(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "join")?;
    let kind_str = req_str(obj, "kind")?;
    let (join_type, null_aware) = match kind_str {
        "inner" => (JoinType::Inner, false),
        "left" => (JoinType::Left, false),
        "full" => (JoinType::Full, false),
        "semi" => (JoinType::LeftSemi, false),
        "anti" => (JoinType::LeftAnti, false),
        "antiNA" => (JoinType::LeftAnti, true),
        "mark" => (JoinType::LeftMark, true),
        "mark2" => (JoinType::LeftMark, false),
        "single" => {
            return Err(AdapterError::UnrepresentablePlan(
                "single join has no direct DataFusion JoinType equivalent".to_owned(),
            ));
        }
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unsupported join kind `{other}` in reconstruction"
            )));
        }
    };

    let left = reconstruct_plan_inner(ctx, req_field(obj, "left")?, state)?;
    let right_raw = reconstruct_plan_inner(ctx, req_field(obj, "right")?, state)?;
    let right = disambiguate_join_right(&left, right_raw, state)?;

    let combined = concat_df_schemas(left.schema().as_ref(), right.schema().as_ref())?;
    state.push_row(combined.clone());
    let cond_res = reconstruct_expr(ctx, &combined, req_field(obj, "cond")?, state);
    state.pop();
    let cond_expr = cond_res?;

    let mut conjuncts = Vec::new();
    split_and_conjuncts(cond_expr, &mut conjuncts);

    let mut on: Vec<(Expr, Expr)> = Vec::new();
    let mut filter_parts: Vec<Expr> = Vec::new();
    let mut null_eq_mode: Option<bool> = None;

    for conj in conjuncts {
        match conj {
            Expr::Literal(ScalarValue::Boolean(Some(true)), _) => {}
            Expr::BinaryExpr(BinaryExpr {
                left: l,
                op: op @ (Operator::Eq | Operator::IsNotDistinctFrom),
                right: r,
            }) => {
                let is_null_eq = op == Operator::IsNotDistinctFrom;
                let mode_compatible = null_eq_mode.is_none() || null_eq_mode == Some(is_null_eq);
                if mode_compatible
                    && let Some((kl, kr)) = try_promote_equijoin_keys(&left, &right, &l, &r)
                {
                    null_eq_mode = Some(is_null_eq);
                    on.push((kl, kr));
                } else {
                    filter_parts.push(Expr::BinaryExpr(BinaryExpr::new(l, op, r)));
                }
            }
            other => filter_parts.push(other),
        }
    }

    let null_equality = null_equality_from_flag(null_eq_mode.unwrap_or(false));
    let filter = filter_parts.into_iter().reduce(Expr::and);
    if null_aware
        && (on.len() != 1 || filter.is_some() || null_equality != NullEquality::NullEqualsNothing)
    {
        return Err(AdapterError::UnrepresentablePlan(format!(
            "null-aware `{kind_str}` join requires a single equijoin key with no residual filter"
        )));
    }
    let null_aware_value_keys = usize::from(null_aware);
    let schema = Arc::new(build_join_schema(
        left.schema().as_ref(),
        right.schema().as_ref(),
        &join_type,
    )?);

    Ok(LogicalPlan::Join(Join {
        left: Arc::new(left),
        right: Arc::new(right),
        on,
        filter,
        join_type,
        join_constraint: JoinConstraint::On,
        schema,
        null_equality,
        null_aware,
        null_aware_value_keys,
    }))
}

fn null_equality_from_flag(null_equals_null: bool) -> NullEquality {
    if null_equals_null {
        NullEquality::NullEqualsNull
    } else {
        NullEquality::NullEqualsNothing
    }
}

fn reconstruct_set_op(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "setOp")?;
    let op = req_str(obj, "op")?;
    let all = req_bool(obj, "all")?;
    if op != "union" {
        return Err(AdapterError::UnrepresentablePlan(format!(
            "setOp `{op}` has no direct DataFusion LogicalPlan equivalent"
        )));
    }
    let left_raw = reconstruct_plan_inner(ctx, req_field(obj, "left")?, state)?;
    let right_raw = reconstruct_plan_inner(ctx, req_field(obj, "right")?, state)?;
    if left_raw.schema().fields().len() != right_raw.schema().fields().len() {
        return Err(AdapterError::SchemaMismatch(format!(
            "cannot union schemas of {} and {} columns",
            left_raw.schema().fields().len(),
            right_raw.schema().fields().len()
        )));
    }

    // Prefer concrete parameterized Arrow types over default wire types (`Decimal128(38, 0)`,
    // `Timestamp(Nanosecond, None)`, `Utf8`) so an empty `Values`/`EmptyRelation` branch aligns
    // to a real parameterized branch rather than casting the real branch down to defaults.
    let target_dts: Vec<DataType> = left_raw
        .schema()
        .fields()
        .iter()
        .zip(right_raw.schema().fields().iter())
        .map(|(lf, rf)| {
            let l_dt = lf.data_type();
            let r_dt = rf.data_type();
            if l_dt == r_dt {
                return l_dt.clone();
            }
            if let Some(l_wire) = is_default_parameterized_dt(l_dt)
                && arrow_to_wire_ty(r_dt).ok() == Some(l_wire)
            {
                return r_dt.clone();
            }
            if let Some(r_wire) = is_default_parameterized_dt(r_dt)
                && arrow_to_wire_ty(l_dt).ok() == Some(r_wire)
            {
                return l_dt.clone();
            }
            l_dt.clone()
        })
        .collect();

    // Deduplicate unqualified field names since stripping table qualifiers from joins like
    // `(t1.a, t2.a)` would otherwise create duplicate unqualified fields in `DFSchema`.
    let mut used_names = HashSet::with_capacity(left_raw.schema().fields().len());
    let union_fields: Vec<(Option<TableReference>, Arc<Field>)> = left_raw
        .schema()
        .fields()
        .iter()
        .zip(right_raw.schema().fields().iter())
        .zip(target_dts.iter())
        .map(|((lf, rf), target_dt)| {
            let unique_name = dedup_field_name(lf.name(), &mut used_names);
            (
                None,
                Arc::new(Field::new(
                    unique_name,
                    target_dt.clone(),
                    lf.is_nullable() || rf.is_nullable(),
                )),
            )
        })
        .collect();
    let schema = Arc::new(DFSchema::new_with_metadata(union_fields, HashMap::new())?);

    let left_needs_align = matches!(left_raw, LogicalPlan::EmptyRelation(_))
        || left_raw
            .schema()
            .fields()
            .iter()
            .zip(target_dts.iter())
            .any(|(f, dt)| f.data_type() != dt);
    let left = if left_needs_align {
        align_plan_schema(left_raw, schema.as_ref())?
    } else {
        left_raw
    };

    let right_needs_align = matches!(right_raw, LogicalPlan::EmptyRelation(_))
        || right_raw
            .schema()
            .fields()
            .iter()
            .zip(target_dts.iter())
            .any(|(f, dt)| f.data_type() != dt);
    let right = if right_needs_align {
        align_plan_schema(right_raw, schema.as_ref())?
    } else {
        right_raw
    };

    let union_plan = LogicalPlan::Union(Union {
        inputs: vec![Arc::new(left), Arc::new(right)],
        schema,
    });
    if all {
        Ok(union_plan)
    } else {
        Ok(LogicalPlan::Distinct(Distinct::All(Arc::new(union_plan))))
    }
}

fn reconstruct_limit(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "limit")?;
    let mut plan = reconstruct_plan_inner(ctx, req_field(obj, "input")?, state)?;
    let order_arr = req_arr(obj, "order")?;
    let fetch = if req_field(obj, "fetch")?.is_null() {
        None
    } else {
        let v = req_field(obj, "fetch")?;
        let n = v.as_u64().ok_or_else(|| {
            AdapterError::Reconstruction("limit fetch must be null or integer".to_owned())
        })?;
        Some(usize::try_from(n).map_err(|_| {
            AdapterError::Reconstruction(format!("limit fetch {n} overflows usize"))
        })?)
    };
    let offset = req_usize(obj, "offset")?;

    if !order_arr.is_empty() {
        let mut sort_exprs = Vec::with_capacity(order_arr.len());
        for k in order_arr {
            let kobj = req_obj(k, "sortKey")?;
            let col_idx = req_usize(kobj, "col")?;
            let desc = req_bool(kobj, "desc")?;
            let nulls_first = req_bool(kobj, "nullsFirst")?;
            let col_expr = column_expr_at(plan.schema().as_ref(), col_idx)?;
            sort_exprs.push(SortExpr::new(col_expr, !desc, nulls_first));
        }
        let fold_fetch_into_sort = offset == 0 && fetch != Some(0);
        let sort_fetch = if fold_fetch_into_sort { fetch } else { None };
        plan = LogicalPlan::Sort(Sort {
            expr: sort_exprs,
            input: Arc::new(plan),
            fetch: sort_fetch,
        });
        if fold_fetch_into_sort {
            return Ok(plan);
        }
    }

    if fetch.is_some() || offset > 0 {
        let skip = if offset > 0 {
            let offset_i64 = i64::try_from(offset).map_err(|_| {
                AdapterError::Reconstruction(format!("limit offset {offset} overflows i64"))
            })?;
            Some(Box::new(Expr::Literal(
                ScalarValue::Int64(Some(offset_i64)),
                None,
            )))
        } else {
            None
        };
        let fetch_expr = match fetch {
            None => None,
            Some(f) => {
                let f_i64 = i64::try_from(f).map_err(|_| {
                    AdapterError::Reconstruction(format!("limit fetch {f} overflows i64"))
                })?;
                Some(Box::new(Expr::Literal(
                    ScalarValue::Int64(Some(f_i64)),
                    None,
                )))
            }
        };
        plan = LogicalPlan::Limit(Limit {
            skip,
            fetch: fetch_expr,
            input: Arc::new(plan),
        });
    }
    Ok(plan)
}

pub(crate) fn reconstruct_agg_udf(
    op_name: &str,
) -> Result<Arc<datafusion::logical_expr::AggregateUDF>, AdapterError> {
    match op_name {
        "countStar" | "count" => Ok(datafusion::functions_aggregate::count::count_udaf()),
        "sumInt" | "sumFloat" | "sumDec" => Ok(datafusion::functions_aggregate::sum::sum_udaf()),
        "avgInt" | "avgFloat" => Ok(datafusion::functions_aggregate::average::avg_udaf()),
        "min" => Ok(datafusion::functions_aggregate::min_max::min_udaf()),
        "max" => Ok(datafusion::functions_aggregate::min_max::max_udaf()),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported DataFusion aggregate op `{other}` in reconstruction"
        ))),
    }
}

#[allow(clippy::too_many_lines)]
fn reconstruct_aggregate(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "aggregate")?;
    let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, state)?;
    let input_schema = input.schema();

    let (grp_tag, grp_body) = single_entry(req_field(obj, "group")?)?;
    let group_expr: Vec<Expr> = match grp_tag {
        "scalar" => Vec::new(),
        "keys" => {
            let cols = grp_body.as_array().ok_or_else(|| {
                AdapterError::Reconstruction("aggregate group keys must be an array".to_owned())
            })?;
            let mut exprs = Vec::with_capacity(cols.len());
            for c in cols {
                let idx = usize::try_from(c.as_u64().ok_or_else(|| {
                    AdapterError::Reconstruction("group column index must be integer".to_owned())
                })?)
                .map_err(|_| {
                    AdapterError::Reconstruction("group column index overflows usize".to_owned())
                })?;
                exprs.push(column_expr_at(input_schema.as_ref(), idx)?);
            }
            exprs
        }
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unknown aggregate group kind `{other}`"
            )));
        }
    };

    let raw_aggs = req_arr(obj, "aggs")?;
    let mut aggr_expr: Vec<Expr> = Vec::with_capacity(raw_aggs.len());
    for a_val in raw_aggs {
        let a_obj = req_obj(a_val, "aggCall")?;
        let op_obj = req_obj(req_field(a_obj, "op")?, "aggCall.op")?;
        let op_name = req_str(op_obj, "name")?;
        let func = reconstruct_agg_udf(op_name)?;

        let call_args = req_arr(a_obj, "args")?;
        let args = if op_name == "countStar" {
            vec![Expr::Literal(ScalarValue::Int64(Some(1)), None)]
        } else {
            let mut arg_exprs = Vec::with_capacity(call_args.len());
            for c in call_args {
                let idx = usize::try_from(c.as_u64().ok_or_else(|| {
                    AdapterError::Reconstruction("agg arg index must be integer".to_owned())
                })?)
                .map_err(|_| {
                    AdapterError::Reconstruction("agg arg index overflows usize".to_owned())
                })?;
                arg_exprs.push(column_expr_at(input_schema.as_ref(), idx)?);
            }
            arg_exprs
        };

        let distinct = req_bool(a_obj, "distinct")?;
        let filter_val = req_field(a_obj, "filter")?;
        let filter = if filter_val.is_null() {
            None
        } else {
            let idx = usize::try_from(filter_val.as_u64().ok_or_else(|| {
                AdapterError::Reconstruction("agg filter index must be null or integer".to_owned())
            })?)
            .map_err(|_| {
                AdapterError::Reconstruction("agg filter index overflows usize".to_owned())
            })?;
            Some(Box::new(column_expr_at(input_schema.as_ref(), idx)?))
        };

        let raw_order = req_arr(a_obj, "order")?;
        let mut order_by = Vec::with_capacity(raw_order.len());
        for k in raw_order {
            let kobj = req_obj(k, "aggCall.order")?;
            let col_idx = req_usize(kobj, "col")?;
            let desc = req_bool(kobj, "desc")?;
            let nulls_first = req_bool(kobj, "nullsFirst")?;
            order_by.push(SortExpr::new(
                column_expr_at(input_schema.as_ref(), col_idx)?,
                !desc,
                nulls_first,
            ));
        }

        let agg_fn = Expr::AggregateFunction(AggregateFunction {
            func,
            params: AggregateFunctionParams {
                args,
                distinct,
                filter,
                order_by,
                null_treatment: None,
            },
        });
        let agg_id = state.next_alias_id();
        aggr_expr.push(agg_fn.alias(format!("__sqlemma_agg_{agg_id}")));
    }

    let group_expr = deduplicate_projection_exprs(group_expr);
    let mut used_agg_names: HashSet<String> = group_expr
        .iter()
        .map(|e| e.schema_name().to_string())
        .collect();
    let aggr_expr: Vec<Expr> = aggr_expr
        .into_iter()
        .map(|e| {
            let base = e.schema_name().to_string();
            let unique = dedup_field_name(&base, &mut used_agg_names);
            if unique == base { e } else { e.alias(unique) }
        })
        .collect();
    Ok(LogicalPlan::Aggregate(Aggregate::try_new(
        Arc::new(input),
        group_expr,
        aggr_expr,
    )?))
}

fn reconstruct_rows_bound(v: &Value) -> Result<WindowFrameBound, AdapterError> {
    if let Some(s) = v.as_str() {
        return match s {
            "unboundedPreceding" => Ok(WindowFrameBound::Preceding(ScalarValue::UInt64(None))),
            "currentRow" => Ok(WindowFrameBound::CurrentRow),
            "unboundedFollowing" => Ok(WindowFrameBound::Following(ScalarValue::UInt64(None))),
            other => Err(AdapterError::Reconstruction(format!(
                "unknown rows frame bound `{other}`"
            ))),
        };
    }
    let (tag, body) = single_entry(v)?;
    let n = body.as_u64().ok_or_else(|| {
        AdapterError::Reconstruction(format!("frame bound `{tag}` offset must be integer"))
    })?;
    match tag {
        "preceding" => Ok(WindowFrameBound::Preceding(ScalarValue::UInt64(Some(n)))),
        "following" => Ok(WindowFrameBound::Following(ScalarValue::UInt64(Some(n)))),
        other => Err(AdapterError::Reconstruction(format!(
            "unknown rows frame bound `{other}`"
        ))),
    }
}

fn reconstruct_range_bound(v: &Value) -> Result<WindowFrameBound, AdapterError> {
    match v.as_str() {
        Some("unboundedPreceding") => Ok(WindowFrameBound::Preceding(ScalarValue::Null)),
        Some("currentRow") => Ok(WindowFrameBound::CurrentRow),
        Some("unboundedFollowing") => Ok(WindowFrameBound::Following(ScalarValue::Null)),
        _ => Err(AdapterError::Reconstruction(format!(
            "unknown range frame bound `{v}`"
        ))),
    }
}

fn reconstruct_window_frame(v: &Value) -> Result<WindowFrame, AdapterError> {
    let (tag, body) = single_entry(v)?;
    let obj = req_obj(body, "windowFrame")?;
    match tag {
        "rows" => {
            let start = reconstruct_rows_bound(req_field(obj, "start")?)?;
            let end = reconstruct_rows_bound(req_field(obj, "end")?)?;
            Ok(WindowFrame::new_bounds(WindowFrameUnits::Rows, start, end))
        }
        "range" => {
            let start = reconstruct_range_bound(req_field(obj, "start")?)?;
            let end = reconstruct_range_bound(req_field(obj, "end")?)?;
            Ok(WindowFrame::new_bounds(WindowFrameUnits::Range, start, end))
        }
        other => Err(AdapterError::Reconstruction(format!(
            "unknown window frame kind `{other}`"
        ))),
    }
}

struct ReconstructedWinFn {
    fun: WindowFunctionDefinition,
    args: Vec<Expr>,
    filter: Option<Box<Expr>>,
}

fn reconstruct_win_fn(
    input_schema: &DFSchema,
    fn_val: &Value,
) -> Result<ReconstructedWinFn, AdapterError> {
    if let Some(s) = fn_val.as_str() {
        let udwf = match s {
            "rowNumber" => datafusion::functions_window::row_number::row_number_udwf(),
            "rank" => datafusion::functions_window::rank::rank_udwf(),
            "denseRank" => datafusion::functions_window::rank::dense_rank_udwf(),
            other => {
                return Err(AdapterError::Reconstruction(format!(
                    "unknown window function `{other}`"
                )));
            }
        };
        return Ok(ReconstructedWinFn {
            fun: WindowFunctionDefinition::WindowUDF(udwf),
            args: Vec::new(),
            filter: None,
        });
    }

    let (tag, agg_body) = single_entry(fn_val)?;
    if tag != "agg" {
        return Err(AdapterError::Reconstruction(format!(
            "unknown window function `{tag}`"
        )));
    }
    let agg_obj = req_obj(agg_body, "winFn.agg")?;
    let op_obj = req_obj(req_field(agg_obj, "op")?, "winFn.agg.op")?;
    let op_name = req_str(op_obj, "name")?;
    let udaf = reconstruct_agg_udf(op_name)?;
    let call_args = req_arr(agg_obj, "args")?;
    let arg_exprs = if op_name == "countStar" {
        vec![Expr::Literal(ScalarValue::Int64(Some(1)), None)]
    } else {
        let mut xs = Vec::with_capacity(call_args.len());
        for c in call_args {
            let idx = usize::try_from(c.as_u64().ok_or_else(|| {
                AdapterError::Reconstruction("window agg arg must be integer".to_owned())
            })?)
            .map_err(|_| {
                AdapterError::Reconstruction("window agg arg overflows usize".to_owned())
            })?;
            xs.push(column_expr_at(input_schema, idx)?);
        }
        xs
    };
    let flt_val = req_field(agg_obj, "filter")?;
    let flt = if flt_val.is_null() {
        None
    } else {
        let idx = usize::try_from(flt_val.as_u64().ok_or_else(|| {
            AdapterError::Reconstruction("window agg filter must be null or integer".to_owned())
        })?)
        .map_err(|_| {
            AdapterError::Reconstruction("window agg filter overflows usize".to_owned())
        })?;
        Some(Box::new(column_expr_at(input_schema, idx)?))
    };
    Ok(ReconstructedWinFn {
        fun: WindowFunctionDefinition::AggregateUDF(udaf),
        args: arg_exprs,
        filter: flt,
    })
}

fn reconstruct_window(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "window")?;
    let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, state)?;
    let input_schema = input.schema();
    let raw_calls = req_arr(obj, "calls")?;
    if raw_calls.is_empty() {
        return Ok(input);
    }

    let mut window_exprs = Vec::with_capacity(raw_calls.len());
    for c_val in raw_calls {
        let c_obj = req_obj(c_val, "winCall")?;
        let ReconstructedWinFn { fun, args, filter } =
            reconstruct_win_fn(input_schema.as_ref(), req_field(c_obj, "fn")?)?;

        let raw_part = req_arr(c_obj, "partitionBy")?;
        let mut partition_by = Vec::with_capacity(raw_part.len());
        for c in raw_part {
            let idx = usize::try_from(c.as_u64().ok_or_else(|| {
                AdapterError::Reconstruction("partitionBy index must be integer".to_owned())
            })?)
            .map_err(|_| {
                AdapterError::Reconstruction("partitionBy index overflows usize".to_owned())
            })?;
            partition_by.push(column_expr_at(input_schema.as_ref(), idx)?);
        }

        let raw_order = req_arr(c_obj, "orderBy")?;
        let mut order_by = Vec::with_capacity(raw_order.len());
        for k in raw_order {
            let kobj = req_obj(k, "winCall.orderBy")?;
            let col_idx = req_usize(kobj, "col")?;
            let desc = req_bool(kobj, "desc")?;
            let nulls_first = req_bool(kobj, "nullsFirst")?;
            order_by.push(SortExpr::new(
                column_expr_at(input_schema.as_ref(), col_idx)?,
                !desc,
                nulls_first,
            ));
        }

        let window_frame = reconstruct_window_frame(req_field(c_obj, "frame")?)?;
        let wf = Expr::WindowFunction(Box::new(WindowFunction {
            fun,
            params: WindowFunctionParams {
                args,
                partition_by,
                order_by,
                window_frame,
                filter,
                null_treatment: None,
                distinct: false,
            },
        }));
        let win_id = state.next_alias_id();
        window_exprs.push(wf.alias(format!("__sqlemma_win_{win_id}")));
    }

    let mut used_win_names: HashSet<String> = input
        .schema()
        .fields()
        .iter()
        .map(|f| f.name().clone())
        .collect();
    let window_exprs: Vec<Expr> = window_exprs
        .into_iter()
        .map(|e| {
            let base = e.schema_name().to_string();
            let unique = dedup_field_name(&base, &mut used_win_names);
            if unique == base { e } else { e.alias(unique) }
        })
        .collect();
    Ok(LogicalPlan::Window(Window::try_new(
        window_exprs,
        Arc::new(input),
    )?))
}

fn reconstruct_opaque_plan(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "opaquePlan")?;
    let op_obj = req_obj(req_field(obj, "op")?, "opaquePlan.op")?;
    let payload = req_str(op_obj, "payload")?;
    let id: usize = payload.parse().map_err(|_| {
        AdapterError::Reconstruction(format!("invalid opaquePlan payload id `{payload}`"))
    })?;
    let entry = ctx.opaque_plans.get(id).ok_or_else(|| {
        AdapterError::Reconstruction(format!("unknown opaquePlan id {id} in context"))
    })?;

    let raw_inputs = req_arr(obj, "inputs")?;
    let orig_inputs = entry.template.inputs();
    if raw_inputs.len() != orig_inputs.len() {
        return Err(AdapterError::Reconstruction(format!(
            "opaquePlan id {id} expected {} inputs, got {}",
            orig_inputs.len(),
            raw_inputs.len()
        )));
    }

    let mut aligned_children = Vec::with_capacity(raw_inputs.len());
    for (raw_child, orig_child) in raw_inputs.iter().zip(orig_inputs.iter()) {
        let child = reconstruct_plan_inner(ctx, raw_child, state)?;
        let aligned = align_plan_schema(child, orig_child.schema().as_ref())?;
        aligned_children.push(aligned);
    }

    for expr in entry.template.expressions() {
        let _ = expr.apply(|e| {
            if matches!(e, Expr::OuterReferenceColumn(_, _)) {
                state.record_opaque_outer_ref(e);
            }
            Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
        });
    }

    if let LogicalPlan::Aggregate(agg) = &entry.template
        && aligned_children.len() == 1
        && !agg
            .group_expr
            .iter()
            .any(|e| matches!(e, Expr::GroupingSet(_)))
        && agg.group_expr.len() + agg.aggr_expr.len() > agg.schema.fields().len()
    {
        let mut deduped_group = Vec::with_capacity(agg.group_expr.len());
        for g in &agg.group_expr {
            if !deduped_group.contains(g) {
                deduped_group.push(g.clone());
            }
        }
        if deduped_group.len() + agg.aggr_expr.len() == agg.schema.fields().len() {
            let child = aligned_children.remove(0);
            return Ok(LogicalPlan::Aggregate(Aggregate::try_new_with_schema(
                Arc::new(child),
                deduped_group,
                agg.aggr_expr.clone(),
                Arc::clone(&agg.schema),
            )?));
        }
    }

    Ok(entry
        .template
        .with_new_exprs(entry.template.expressions(), aligned_children)?)
}

fn column_expr_at(schema: &DFSchema, idx: usize) -> Result<Expr, AdapterError> {
    let (qual, field) = schema.iter().nth(idx).ok_or_else(|| {
        AdapterError::Reconstruction(format!(
            "column index {idx} out of bounds for schema of length {}",
            schema.fields().len()
        ))
    })?;
    Ok(Expr::Column(Column::from((qual, field.as_ref()))))
}

fn outer_ref_expr_at(
    state: &mut RecState,
    depth: usize,
    col_idx: usize,
) -> Result<Expr, AdapterError> {
    let len = state.frames.len();
    if depth >= len {
        return Err(AdapterError::Reconstruction(format!(
            "outer variable depth {depth} out of range (scope len {len})"
        )));
    }
    let target_pos = len - 1 - depth;
    let Some(RecFrame {
        binding: RecBinding::Row(outer_schema),
        ..
    }) = state.frames.get(target_pos)
    else {
        return Err(AdapterError::Reconstruction(format!(
            "outer variable depth {depth} does not point to a row frame"
        )));
    };
    let (qual, field) = outer_schema.iter().nth(col_idx).ok_or_else(|| {
        AdapterError::Reconstruction(format!(
            "outer column index {col_idx} out of bounds for schema of length {}",
            outer_schema.fields().len()
        ))
    })?;
    let expr = Expr::OuterReferenceColumn(Arc::clone(field), Column::from((qual, field.as_ref())));
    state.record_outer_ref(target_pos, &expr);
    Ok(expr)
}

#[allow(clippy::too_many_lines)]
fn reconstruct_expr(
    ctx: &TranslationContext,
    schema: &DFSchema,
    v: &Value,
    state: &mut RecState,
) -> Result<Expr, AdapterError> {
    let (tag, body) = single_entry(v)?;
    match tag {
        "var" => {
            let obj = req_obj(body, "var")?;
            let depth = req_usize(obj, "depth")?;
            let col_idx = req_usize(obj, "col")?;
            if depth == 0 && state.has_local_row_frame {
                column_expr_at(schema, col_idx)
            } else {
                outer_ref_expr_at(state, depth, col_idx)
            }
        }
        "lit" => reconstruct_literal(body),
        "and" => {
            let obj = req_obj(body, "and")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?, state)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?, state)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::And,
                Box::new(r),
            )))
        }
        "or" => {
            let obj = req_obj(body, "or")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?, state)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?, state)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Or,
                Box::new(r),
            )))
        }
        "not" => {
            let inner = reconstruct_expr(ctx, schema, body, state)?;
            Ok(Expr::Not(Box::new(inner)))
        }
        "isNull" => {
            let inner = reconstruct_expr(ctx, schema, body, state)?;
            Ok(Expr::IsNull(Box::new(inner)))
        }
        "eq" => {
            let obj = req_obj(body, "eq")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?, state)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?, state)?;
            let (l, r) = align_null_literal_branches(l, r, schema);
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Eq,
                Box::new(r),
            )))
        }
        "notDistinct" => {
            let obj = req_obj(body, "notDistinct")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?, state)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?, state)?;
            let (l, r) = align_null_literal_branches(l, r, schema);
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::IsNotDistinctFrom,
                Box::new(r),
            )))
        }
        "ite" => {
            let obj = req_obj(body, "ite")?;
            let cond = reconstruct_expr(ctx, schema, req_field(obj, "cond")?, state)?;
            let then_e = reconstruct_expr(ctx, schema, req_field(obj, "then")?, state)?;
            let else_e = reconstruct_expr(ctx, schema, req_field(obj, "else")?, state)?;
            let (then_e, else_e) = align_null_literal_branches(then_e, else_e, schema);
            Ok(Expr::Case(Case::new(
                None,
                vec![(Box::new(cond), Box::new(then_e))],
                Some(Box::new(else_e)),
            )))
        }
        "coalesce" => {
            let obj = req_obj(body, "coalesce")?;
            let first = reconstruct_expr(ctx, schema, req_field(obj, "first")?, state)?;
            let second = reconstruct_expr(ctx, schema, req_field(obj, "second")?, state)?;
            let (first, second) = align_null_literal_branches(first, second, schema);
            // DataFusion's `coalesce` ScalarUDF evaluates all arguments eagerly, whereas
            // `sqlemma`'s `Expr.coalesce` is lazy (and `iteIsNullToCoalesce` can introduce
            // `coalesce` from a lazy `CASE`). Preserve laziness via `CASE` whenever `second`
            // is not statically error-free.
            if !expr_is_statically_error_free(&second, schema) {
                if !expr_is_deterministic(&first) {
                    return Err(AdapterError::UnrepresentablePlan(
                        "lazy coalesce with non-deterministic first argument and fallible second argument cannot be reconstructed safely"
                            .to_owned(),
                    ));
                }
                return Ok(Expr::Case(Case::new(
                    None,
                    vec![(
                        Box::new(Expr::IsNotNull(Box::new(first.clone()))),
                        Box::new(first),
                    )],
                    Some(Box::new(second)),
                )));
            }
            Ok(datafusion::functions::core::coalesce().call(vec![first, second]))
        }
        "scalar" => reconstruct_scalar_subquery(ctx, body, state),
        "quant" => reconstruct_quant(ctx, schema, body, state),
        "call" => reconstruct_call(ctx, schema, body, state),
        "opaqueOp" => reconstruct_opaque_expr(ctx, schema, body, state),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported expression kind `{other}` in reconstruction"
        ))),
    }
}

fn reconstruct_scalar_subquery(
    ctx: &TranslationContext,
    body: &Value,
    state: &mut RecState,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "scalar")?;
    let mode = req_str(obj, "mode")?;
    if mode != "errorOnMany" {
        return Err(AdapterError::UnrepresentablePlan(format!(
            "DataFusion ScalarSubquery only supports `errorOnMany`, got `{mode}`"
        )));
    }
    state.push_outer_ref_collector();
    let plan_res = reconstruct_plan_inner(ctx, req_field(obj, "plan")?, state);
    let outer_ref_columns = state.pop_outer_ref_collector();
    let plan = plan_res?;
    Ok(Expr::ScalarSubquery(Subquery {
        subquery: Arc::new(plan),
        outer_ref_columns,
        spans: Spans::new(),
    }))
}

fn is_var_0_0(v: &Value) -> bool {
    v.as_object()
        .and_then(|o| (o.len() == 1).then(|| o.get("var")).flatten())
        .and_then(Value::as_object)
        .is_some_and(|m| {
            m.get("depth").and_then(Value::as_u64) == Some(0)
                && m.get("col").and_then(Value::as_u64) == Some(0)
        })
}

fn is_lit_bool_true(v: &Value) -> bool {
    v.as_object()
        .and_then(|o| (o.len() == 1).then(|| o.get("lit")).flatten())
        .and_then(Value::as_object)
        .is_some_and(|m| {
            m.get("ty").and_then(Value::as_str) == Some("bool")
                && m.get("value").and_then(Value::as_bool) == Some(true)
        })
}

fn extract_quant_comparison(pred_val: &Value) -> Option<(Operator, &Value, &Value)> {
    let (tag, body) = single_entry(pred_val).ok()?;
    match tag {
        "eq" => {
            let obj = body.as_object()?;
            Some((Operator::Eq, obj.get("left")?, obj.get("right")?))
        }
        "call" => {
            let obj = body.as_object()?;
            let op_name = obj.get("op")?.as_object()?.get("name")?.as_str()?;
            let op = match op_name {
                "ne" => Operator::NotEq,
                "lt" => Operator::Lt,
                "le" => Operator::LtEq,
                "gt" => Operator::Gt,
                "ge" => Operator::GtEq,
                _ => return None,
            };
            let args = obj.get("args")?.as_array()?;
            if args.len() != 2 {
                return None;
            }
            Some((op, args.first()?, args.get(1)?))
        }
        _ => None,
    }
}

fn reconstruct_quant(
    ctx: &TranslationContext,
    outer_schema: &DFSchema,
    body: &Value,
    state: &mut RecState,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "quant")?;
    let quant_str = req_str(obj, "quant")?;
    let quantifier = match quant_str {
        "any" => SetQuantifier::Any,
        "all" => SetQuantifier::All,
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unknown quantifier `{other}`"
            )));
        }
    };

    state.push_outer_ref_collector();
    let plan_res = reconstruct_plan_inner(ctx, req_field(obj, "plan")?, state);
    let outer_ref_columns = state.pop_outer_ref_collector();
    let plan = plan_res?;
    let sub_schema = plan.schema().as_ref().clone();
    let subquery = Subquery {
        subquery: Arc::new(plan),
        outer_ref_columns,
        spans: Spans::new(),
    };

    let pred_val = req_field(obj, "pred")?;

    if quant_str == "any" && is_lit_bool_true(pred_val) {
        return Ok(Expr::Exists(Exists {
            subquery,
            negated: false,
        }));
    }

    if sub_schema.fields().len() == 1
        && let Some((raw_op, left_val, right_val)) = extract_quant_comparison(pred_val)
    {
        let oriented = if is_var_0_0(right_val) {
            Some((raw_op, left_val))
        } else if is_var_0_0(left_val) {
            raw_op.swap().map(|op| (op, right_val))
        } else {
            None
        };
        if let Some((op, outer_val)) = oriented {
            let Some(unshifted_left) = unshift_ir_depth(outer_val, 0) else {
                return Err(AdapterError::UnrepresentablePlan(
                    "quantified subquery LHS references inner subquery columns".to_owned(),
                ));
            };
            let lhs_raw = reconstruct_expr(ctx, outer_schema, &unshifted_left, state)?;
            if !expr_is_statically_error_free(&lhs_raw, outer_schema) {
                return Err(AdapterError::UnrepresentablePlan(
                    "quantified subquery with fallible LHS cannot be reconstructed as eager InSubquery/SetComparison"
                        .to_owned(),
                ));
            }
            let lhs = if let Some(sub_field) = sub_schema.fields().first() {
                align_null_literal_to_type(lhs_raw, sub_field.data_type(), outer_schema)
            } else {
                lhs_raw
            };
            if quant_str == "any" && op == Operator::Eq {
                return Ok(Expr::InSubquery(InSubquery {
                    expr: Box::new(lhs),
                    subquery,
                    negated: false,
                }));
            }
            return Ok(Expr::SetComparison(SetComparison {
                expr: Box::new(lhs),
                subquery,
                op,
                quantifier,
            }));
        }
    }

    Err(AdapterError::UnrepresentablePlan(
        "general quantified subquery predicate cannot be reconstructed into DataFusion Expr"
            .to_owned(),
    ))
}

#[allow(clippy::too_many_lines)]
fn reconstruct_literal(body: &Value) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "lit")?;
    let ty = req_str(obj, "ty")?;
    let val = req_field(obj, "value")?;

    let scalar = match ty {
        "bool" => {
            if val.is_null() {
                ScalarValue::Boolean(None)
            } else {
                ScalarValue::Boolean(Some(val.as_bool().ok_or_else(|| {
                    AdapterError::Reconstruction("expected bool literal".to_owned())
                })?))
            }
        }
        "int8" => ScalarValue::Int8(
            decode_opt_i64(val)?
                .map(i8::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int8 literal out of range".to_owned())
                })?,
        ),
        "int16" => ScalarValue::Int16(
            decode_opt_i64(val)?
                .map(i16::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int16 literal out of range".to_owned())
                })?,
        ),
        "int32" => ScalarValue::Int32(
            decode_opt_i64(val)?
                .map(i32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int32 literal out of range".to_owned())
                })?,
        ),
        "int64" => ScalarValue::Int64(decode_opt_i64(val)?),
        "uint8" => {
            ScalarValue::UInt8(decode_opt_u64(val)?.map(u8::try_from).transpose().map_err(
                |_| AdapterError::Reconstruction("uint8 literal out of range".to_owned()),
            )?)
        }
        "uint16" => ScalarValue::UInt16(
            decode_opt_u64(val)?
                .map(u16::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("uint16 literal out of range".to_owned())
                })?,
        ),
        "uint32" => ScalarValue::UInt32(
            decode_opt_u64(val)?
                .map(u32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("uint32 literal out of range".to_owned())
                })?,
        ),
        "uint64" => ScalarValue::UInt64(decode_opt_u64(val)?),
        "float32" => ScalarValue::Float32(
            decode_opt_u64(val)?
                .map(u32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("float32 bit pattern out of range".to_owned())
                })?
                .map(f32::from_bits),
        ),
        "float64" => ScalarValue::Float64(decode_opt_u64(val)?.map(f64::from_bits)),
        "utf8" => {
            if val.is_null() {
                ScalarValue::Utf8(None)
            } else {
                ScalarValue::Utf8(Some(
                    val.as_str()
                        .ok_or_else(|| {
                            AdapterError::Reconstruction("expected utf8 string literal".to_owned())
                        })?
                        .to_owned(),
                ))
            }
        }
        "decimal128" => reconstruct_decimal128_scalar(val)?,
        "date32" => ScalarValue::Date32(
            decode_opt_i64(val)?
                .map(i32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("date32 literal out of range".to_owned())
                })?,
        ),
        "timestamp" => ScalarValue::TimestampNanosecond(decode_opt_i64(val)?, None),
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unknown literal type `{other}`"
            )));
        }
    };
    Ok(Expr::Literal(scalar, None))
}

fn reconstruct_decimal128_scalar(val: &Value) -> Result<ScalarValue, AdapterError> {
    if val.is_null() {
        return Ok(ScalarValue::Decimal128(None, 38, 0));
    }
    let dobj = req_obj(val, "decimal128 literal")?;
    let coeff = req_field(dobj, "coeff")?
        .as_number()
        .and_then(|n| n.as_str().parse::<i128>().ok())
        .ok_or_else(|| {
            AdapterError::Reconstruction("decimal128 coeff must be a 128-bit integer".to_owned())
        })?;
    let scale_u = req_usize(dobj, "scale")?;
    let scale = i8::try_from(scale_u)
        .map_err(|_| AdapterError::Reconstruction("decimal128 scale out of range".to_owned()))?;
    Ok(ScalarValue::Decimal128(Some(coeff), 38, scale))
}

fn decode_opt_i64(v: &Value) -> Result<Option<i64>, AdapterError> {
    if v.is_null() {
        Ok(None)
    } else {
        Ok(Some(v.as_i64().ok_or_else(|| {
            AdapterError::Reconstruction(format!("expected signed integer literal, got: {v}"))
        })?))
    }
}

fn decode_opt_u64(v: &Value) -> Result<Option<u64>, AdapterError> {
    if v.is_null() {
        Ok(None)
    } else {
        Ok(Some(v.as_u64().ok_or_else(|| {
            AdapterError::Reconstruction(format!("expected unsigned integer literal, got: {v}"))
        })?))
    }
}

fn reconstruct_call(
    ctx: &TranslationContext,
    schema: &DFSchema,
    body: &Value,
    state: &mut RecState,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "call")?;
    let op_obj = req_obj(req_field(obj, "op")?, "call.op")?;
    let op_name = req_str(op_obj, "name")?;
    let raw_args = req_arr(obj, "args")?;
    let mut args = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        args.push(reconstruct_expr(ctx, schema, a, state)?);
    }

    let mut args_iter = args.into_iter();
    let mut next_arg = |what: &str| -> Result<Expr, AdapterError> {
        args_iter
            .next()
            .ok_or_else(|| AdapterError::Reconstruction(format!("missing argument for `{what}`")))
    };

    let bin = |op: Operator, l: Expr, r: Expr| {
        let (l, r) = align_null_literal_branches(l, r, schema);
        Expr::BinaryExpr(BinaryExpr::new(Box::new(l), op, Box::new(r)))
    };

    match op_name {
        "lt" => Ok(bin(Operator::Lt, next_arg("lt")?, next_arg("lt")?)),
        "le" => Ok(bin(Operator::LtEq, next_arg("le")?, next_arg("le")?)),
        "gt" => Ok(bin(Operator::Gt, next_arg("gt")?, next_arg("gt")?)),
        "ge" => Ok(bin(Operator::GtEq, next_arg("ge")?, next_arg("ge")?)),
        "ne" => Ok(bin(Operator::NotEq, next_arg("ne")?, next_arg("ne")?)),
        "addInt" | "addFloat" | "addDec" => {
            Ok(bin(Operator::Plus, next_arg(op_name)?, next_arg(op_name)?))
        }
        "subInt" | "subFloat" | "subDec" => {
            Ok(bin(Operator::Minus, next_arg(op_name)?, next_arg(op_name)?))
        }
        "mulInt" | "mulFloat" | "mulDec" => Ok(bin(
            Operator::Multiply,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "divInt" | "divFloat" | "divDec" => Ok(bin(
            Operator::Divide,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "modInt" | "modFloat" | "modDec" => Ok(bin(
            Operator::Modulo,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "negInt" | "negFloat" | "negDec" => Ok(Expr::Negative(Box::new(next_arg(op_name)?))),
        "absInt" | "absFloat" | "absDec" => {
            Ok(datafusion::functions::math::abs().call(vec![next_arg(op_name)?]))
        }
        "concat" => Ok(bin(
            Operator::StringConcat,
            next_arg("concat")?,
            next_arg("concat")?,
        )),
        "upper" => Ok(datafusion::functions::string::upper().call(vec![next_arg("upper")?])),
        "lower" => Ok(datafusion::functions::string::lower().call(vec![next_arg("lower")?])),
        "cast" => {
            let dst = req_str(op_obj, "dst")?;
            let dst_dt = wire_ty_to_arrow(dst)?;
            Ok(Expr::Cast(Cast::new(Box::new(next_arg("cast")?), dst_dt)))
        }
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported DataFusion call operator `{other}` in reconstruction"
        ))),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn reconstruct_opaque_expr(
    ctx: &TranslationContext,
    schema: &DFSchema,
    body: &Value,
    state: &mut RecState,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "opaqueOp")?;
    let op_obj = req_obj(req_field(obj, "op")?, "opaqueOp.op")?;
    let payload = req_str(op_obj, "payload")?;
    let id: usize = payload.parse().map_err(|_| {
        AdapterError::Reconstruction(format!("invalid opaqueOp payload id `{payload}`"))
    })?;
    let entry = ctx.opaque_exprs.get(id).ok_or_else(|| {
        AdapterError::Reconstruction(format!("unknown opaqueOp id {id} in context"))
    })?;

    let raw_args = req_arr(obj, "args")?;
    let mut arg_exprs = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        arg_exprs.push(reconstruct_expr(ctx, schema, a, state)?);
    }

    let mut first_err: Option<AdapterError> = None;
    let rebuilt = entry.template.clone().transform_up(|node| match node {
        Expr::Column(ref col)
            if col.relation.is_none() && col.name.starts_with(PLACEHOLDER_PREFIX) =>
        {
            let suffix = col.name.trim_start_matches(PLACEHOLDER_PREFIX);
            if let Ok(pos) = suffix.parse::<usize>() {
                if let Some(replacement) = arg_exprs.get(pos) {
                    Ok(Transformed::yes(replacement.clone()))
                } else {
                    first_err = Some(AdapterError::Reconstruction(format!(
                        "opaqueOp placeholder index {pos} out of bounds for {} args",
                        arg_exprs.len()
                    )));
                    Ok(Transformed::no(node))
                }
            } else {
                first_err = Some(AdapterError::Reconstruction(format!(
                    "invalid opaqueOp placeholder `{}`",
                    col.name
                )));
                Ok(Transformed::no(node))
            }
        }
        other => Ok(Transformed::no(other)),
    })?;

    if let Some(err) = first_err {
        return Err(err);
    }
    Ok(rebuilt.data)
}
