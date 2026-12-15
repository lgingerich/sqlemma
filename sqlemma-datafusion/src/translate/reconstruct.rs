use std::collections::HashMap;
use std::sync::Arc;

use datafusion::arrow::datatypes::Field;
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
    Aggregate, BinaryExpr, Case, Cast, Distinct, EmptyRelation, Expr, Filter, Join, JoinConstraint,
    JoinType, Limit, LogicalPlan, LogicalPlanBuilder, MaterializedCte, MaterializedCteId,
    MaterializedCtePlan, MaterializedCteScan, Operator, Projection, RecursiveQuery, Sort, SortExpr,
    Subquery, SubqueryAlias, Union, Window, WindowFrame, WindowFrameBound, WindowFrameUnits,
    WindowFunctionDefinition,
};
use serde_json::Value;

use crate::error::AdapterError;
use crate::translate::lower_expr::expr_is_statically_error_free;
use crate::translate::{
    PLACEHOLDER_PREFIX, TranslationContext, align_plan_schema, concat_df_schemas, fields_collide,
    req_arr, req_bool, req_field, req_obj, req_str, req_usize, schema_has_duplicate_field_names,
    schemas_have_field_collision, single_entry, wire_ty_to_arrow,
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
    LetRecBody {
        plan: LogicalPlan,
    },
}

pub(crate) fn reconstruct_plan_inner(
    ctx: &TranslationContext,
    v: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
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
        "values" => reconstruct_values(ctx, body, rec_scope, alias_counter),
        "filter" => {
            let obj = req_obj(body, "filter")?;
            let input =
                reconstruct_plan_inner(ctx, req_field(obj, "input")?, rec_scope, alias_counter)?;
            let in_schema = input.schema().as_ref().clone();
            rec_scope.push(RecBinding::Row(in_schema.clone()));
            let pred_res = reconstruct_expr(
                ctx,
                &in_schema,
                req_field(obj, "pred")?,
                rec_scope,
                alias_counter,
            );
            rec_scope.pop();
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
            let input =
                reconstruct_plan_inner(ctx, req_field(obj, "input")?, rec_scope, alias_counter)?;
            let in_schema = input.schema().as_ref().clone();
            let raw_exprs = req_arr(obj, "exprs")?;
            rec_scope.push(RecBinding::Row(in_schema.clone()));
            let mut exprs = Vec::with_capacity(raw_exprs.len());
            for e in raw_exprs {
                match reconstruct_expr(ctx, &in_schema, e, rec_scope, alias_counter) {
                    Ok(ex) => exprs.push(ex),
                    Err(err) => {
                        rec_scope.pop();
                        return Err(err);
                    }
                }
            }
            rec_scope.pop();
            let deduped = deduplicate_projection_exprs(exprs);
            Ok(LogicalPlan::Projection(Projection::try_new(
                deduped,
                Arc::new(input),
            )?))
        }
        "distinct" => {
            let input = reconstruct_plan_inner(ctx, body, rec_scope, alias_counter)?;
            Ok(LogicalPlan::Distinct(Distinct::All(Arc::new(input))))
        }
        "join" => reconstruct_join(ctx, body, rec_scope, alias_counter),
        "setOp" => reconstruct_set_op(ctx, body, rec_scope, alias_counter),
        "limit" => reconstruct_limit(ctx, body, rec_scope, alias_counter),
        "aggregate" => reconstruct_aggregate(ctx, body, rec_scope, alias_counter),
        "window" => reconstruct_window(ctx, body, rec_scope, alias_counter),
        "letRel" => reconstruct_let_rel(ctx, body, rec_scope, alias_counter),
        "letRec" => reconstruct_let_rec(ctx, body, rec_scope, alias_counter),
        "relRef" => reconstruct_rel_ref(body, rec_scope),
        "depJoin" => Err(AdapterError::UnrepresentablePlan(
            "depJoin has no direct DataFusion LogicalPlan equivalent".to_owned(),
        )),
        "opaquePlan" => reconstruct_opaque_plan(ctx, body, rec_scope, alias_counter),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported plan node `{other}` in reconstruction"
        ))),
    }
}

fn reconstruct_let_rel(
    ctx: &TranslationContext,
    body: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "letRel")?;
    let bound = reconstruct_plan_inner(ctx, req_field(obj, "bound")?, rec_scope, alias_counter)?;
    let id = MaterializedCteId::next();
    let idx = *alias_counter;
    *alias_counter += 1;
    let name = format!("__sqlemma_cte_{idx}");
    let schema = Arc::clone(bound.schema());

    rec_scope.push(RecBinding::LetRel {
        id,
        name: name.clone(),
        schema,
    });
    let cont_res = reconstruct_plan_inner(ctx, req_field(obj, "body")?, rec_scope, alias_counter);
    rec_scope.pop();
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "letRec")?;
    let all = req_bool(obj, "all")?;
    let base = reconstruct_plan_inner(ctx, req_field(obj, "base")?, rec_scope, alias_counter)?;
    let base_schema = Arc::clone(base.schema());

    let idx = *alias_counter;
    *alias_counter += 1;
    let name = format!("__sqlemma_rec_{idx}");

    // Build a CteWorkTable and RecursiveQuery schema with nullable fields matching DataFusion's
    // `create_cte_work_table` (since recursive terms may widen nullability relative to `base`).
    let arrow_fields: Vec<Field> = base_schema
        .fields()
        .iter()
        .map(|f| Field::new(f.name(), f.data_type().clone(), true))
        .collect();
    let work_arrow_schema = Arc::new(datafusion::arrow::datatypes::Schema::new(arrow_fields));
    let rq_fields: Vec<(Option<TableReference>, Arc<Field>)> = base_schema
        .iter()
        .map(|(q, f)| {
            (
                q.cloned(),
                Arc::new(Field::new(f.name(), f.data_type().clone(), true)),
            )
        })
        .collect();
    let rq_schema = Arc::new(DFSchema::new_with_metadata(rq_fields, HashMap::new())?);
    let work_table = Arc::new(CteWorkTable::new(&name, Arc::clone(&work_arrow_schema)));
    let work_source = provider_as_source(work_table);
    let work_scan = LogicalPlanBuilder::scan(name.clone(), work_source, None)?.build()?;

    rec_scope.push(RecBinding::LetRecWorkTable { scan: work_scan });
    let step_res = reconstruct_plan_inner(ctx, req_field(obj, "step")?, rec_scope, alias_counter);
    rec_scope.pop();
    let step_raw = step_res?;
    let step = align_plan_schema(step_raw, rq_schema.as_ref())?;

    let rq_plan = LogicalPlan::RecursiveQuery(RecursiveQuery {
        name,
        static_term: Arc::new(base),
        recursive_term: Arc::new(step),
        is_distinct: !all,
        schema: rq_schema,
    });

    rec_scope.push(RecBinding::LetRecBody { plan: rq_plan });
    let body_res = reconstruct_plan_inner(ctx, req_field(obj, "body")?, rec_scope, alias_counter);
    rec_scope.pop();
    body_res
}

fn reconstruct_rel_ref(
    body: &Value,
    rec_scope: &[RecBinding],
) -> Result<LogicalPlan, AdapterError> {
    let depth = usize::try_from(body.as_u64().ok_or_else(|| {
        AdapterError::Reconstruction("relRef depth must be non-negative integer".to_owned())
    })?)
    .map_err(|_| AdapterError::Reconstruction("relRef depth overflows usize".to_owned()))?;
    let len = rec_scope.len();
    if depth >= len {
        return Err(AdapterError::Reconstruction(format!(
            "relRef depth {depth} out of range (scope len {len})"
        )));
    }
    let Some(binding) = rec_scope.get(len - 1 - depth) else {
        return Err(AdapterError::Reconstruction(format!(
            "relRef depth {depth} out of range"
        )));
    };
    match binding {
        RecBinding::LetRel { id, name, schema } => Ok(LogicalPlan::MaterializedCte(
            MaterializedCtePlan::Scan(MaterializedCteScan {
                id: *id,
                name: name.clone(),
                schema: Arc::clone(schema),
            }),
        )),
        RecBinding::LetRecWorkTable { scan } => Ok(scan.clone()),
        RecBinding::LetRecBody { plan } => Ok(plan.clone()),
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "values")?;
    let schema_arr = req_arr(obj, "schema")?;
    let rows_arr = req_arr(obj, "rows")?;

    let mut fields = Vec::with_capacity(schema_arr.len());
    for (i, ty_val) in schema_arr.iter().enumerate() {
        let ty_str = ty_val.as_str().ok_or_else(|| {
            AdapterError::Reconstruction("values schema entry must be a string".to_owned())
        })?;
        let dt = wire_ty_to_arrow(ty_str)?;
        fields.push((None, Arc::new(Field::new(format!("c{i}"), dt, true))));
    }
    let df_schema = Arc::new(DFSchema::new_with_metadata(fields, HashMap::new())?);

    if rows_arr.is_empty() {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: false,
            schema: df_schema,
        }));
    }
    if rows_arr.len() == 1 && schema_arr.is_empty() {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: true,
            schema: df_schema,
        }));
    }

    let empty_schema = DFSchema::empty();
    let mut values = Vec::with_capacity(rows_arr.len());
    for row_val in rows_arr {
        let row_elems = row_val.as_array().ok_or_else(|| {
            AdapterError::Reconstruction("values row must be an array".to_owned())
        })?;
        let mut row_exprs = Vec::with_capacity(row_elems.len());
        for elem in row_elems {
            row_exprs.push(reconstruct_expr(
                ctx,
                &empty_schema,
                elem,
                rec_scope,
                alias_counter,
            )?);
        }
        values.push(row_exprs);
    }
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

fn expr_refs_only_schema(expr: &Expr, schema: &DFSchema) -> bool {
    let mut ok = true;
    let _ = expr.apply(|node| {
        if let Expr::Column(col) = node
            && schema.index_of_column(col).is_err()
        {
            ok = false;
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    ok
}

fn disambiguate_join_right(
    left: &LogicalPlan,
    mut right: LogicalPlan,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    if schemas_have_field_collision(left.schema().as_ref(), right.schema().as_ref()) {
        let alias_idx = *alias_counter;
        *alias_counter += 1;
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
            let proj_exprs: Vec<Expr> = right
                .schema()
                .iter()
                .enumerate()
                .map(|(i, (q, f))| {
                    Expr::Column(Column::from((q, f.as_ref())))
                        .alias(format!("__sqlemma_r_{alias_idx}_c{i}"))
                })
                .collect();
            right = LogicalPlan::Projection(Projection::try_new(proj_exprs, Arc::new(right))?);
        }
        right = LogicalPlan::SubqueryAlias(SubqueryAlias::try_new(Arc::new(right), alias_name)?);
    }
    Ok(right)
}

#[allow(clippy::wildcard_enum_match_arm)]
fn reconstruct_join(
    ctx: &TranslationContext,
    body: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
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

    let left = reconstruct_plan_inner(ctx, req_field(obj, "left")?, rec_scope, alias_counter)?;
    let right_raw =
        reconstruct_plan_inner(ctx, req_field(obj, "right")?, rec_scope, alias_counter)?;
    let right = disambiguate_join_right(&left, right_raw, alias_counter)?;

    let combined = concat_df_schemas(left.schema().as_ref(), right.schema().as_ref())?;
    rec_scope.push(RecBinding::Row(combined.clone()));
    let cond_res = reconstruct_expr(
        ctx,
        &combined,
        req_field(obj, "cond")?,
        rec_scope,
        alias_counter,
    );
    rec_scope.pop();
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
                    && expr_refs_only_schema(&l, left.schema().as_ref())
                    && expr_refs_only_schema(&r, right.schema().as_ref())
                {
                    null_eq_mode = Some(is_null_eq);
                    on.push((*l, *r));
                } else if mode_compatible
                    && expr_refs_only_schema(&r, left.schema().as_ref())
                    && expr_refs_only_schema(&l, right.schema().as_ref())
                {
                    null_eq_mode = Some(is_null_eq);
                    on.push((*r, *l));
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "setOp")?;
    let op = req_str(obj, "op")?;
    let all = req_bool(obj, "all")?;
    if op != "union" {
        return Err(AdapterError::UnrepresentablePlan(format!(
            "setOp `{op}` has no direct DataFusion LogicalPlan equivalent"
        )));
    }
    let left = reconstruct_plan_inner(ctx, req_field(obj, "left")?, rec_scope, alias_counter)?;
    let right_raw =
        reconstruct_plan_inner(ctx, req_field(obj, "right")?, rec_scope, alias_counter)?;
    let right = align_plan_schema(right_raw, left.schema().as_ref())?;
    let union_fields: Vec<(Option<TableReference>, Arc<Field>)> = left
        .schema()
        .fields()
        .iter()
        .zip(right.schema().fields().iter())
        .map(|(lf, rf)| {
            (
                None,
                Arc::new(Field::new(
                    lf.name(),
                    lf.data_type().clone(),
                    lf.is_nullable() || rf.is_nullable(),
                )),
            )
        })
        .collect();
    let schema = Arc::new(DFSchema::new_with_metadata(union_fields, HashMap::new())?);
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "limit")?;
    let mut plan = reconstruct_plan_inner(ctx, req_field(obj, "input")?, rec_scope, alias_counter)?;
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "aggregate")?;
    let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, rec_scope, alias_counter)?;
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
        let agg_id = *alias_counter;
        *alias_counter += 1;
        aggr_expr.push(agg_fn.alias(format!("__sqlemma_agg_{agg_id}")));
    }

    let group_expr = deduplicate_projection_exprs(group_expr);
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "window")?;
    let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, rec_scope, alias_counter)?;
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
        let win_id = *alias_counter;
        *alias_counter += 1;
        window_exprs.push(wf.alias(format!("__sqlemma_win_{win_id}")));
    }

    Ok(LogicalPlan::Window(Window::try_new(
        window_exprs,
        Arc::new(input),
    )?))
}

fn reconstruct_opaque_plan(
    ctx: &TranslationContext,
    body: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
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
        let child = reconstruct_plan_inner(ctx, raw_child, rec_scope, alias_counter)?;
        let aligned = align_plan_schema(child, orig_child.schema().as_ref())?;
        aligned_children.push(aligned);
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
    rec_scope: &[RecBinding],
    depth: usize,
    col_idx: usize,
) -> Result<Expr, AdapterError> {
    let len = rec_scope.len();
    if depth >= len {
        return Err(AdapterError::Reconstruction(format!(
            "outer variable depth {depth} out of range (scope len {len})"
        )));
    }
    let Some(RecBinding::Row(outer_schema)) = rec_scope.get(len - 1 - depth) else {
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
    Ok(Expr::OuterReferenceColumn(
        Arc::clone(field),
        Column::from((qual, field.as_ref())),
    ))
}

fn collect_outer_refs(plan: &LogicalPlan) -> Vec<Expr> {
    let mut out = Vec::new();
    let _ = plan.apply_with_subqueries(|node| {
        for expr in node.expressions() {
            let _ = expr.apply(|e| {
                if matches!(e, Expr::OuterReferenceColumn(_, _)) && !out.contains(e) {
                    out.push(e.clone());
                }
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
            });
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    out
}

#[allow(clippy::too_many_lines)]
fn reconstruct_expr(
    ctx: &TranslationContext,
    schema: &DFSchema,
    v: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<Expr, AdapterError> {
    let (tag, body) = single_entry(v)?;
    match tag {
        "var" => {
            let obj = req_obj(body, "var")?;
            let depth = req_usize(obj, "depth")?;
            let col_idx = req_usize(obj, "col")?;
            if depth == 0 {
                column_expr_at(schema, col_idx)
            } else {
                outer_ref_expr_at(rec_scope, depth, col_idx)
            }
        }
        "lit" => reconstruct_literal(body),
        "and" => {
            let obj = req_obj(body, "and")?;
            let l = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "left")?,
                rec_scope,
                alias_counter,
            )?;
            let r = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "right")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::And,
                Box::new(r),
            )))
        }
        "or" => {
            let obj = req_obj(body, "or")?;
            let l = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "left")?,
                rec_scope,
                alias_counter,
            )?;
            let r = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "right")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Or,
                Box::new(r),
            )))
        }
        "not" => {
            let inner = reconstruct_expr(ctx, schema, body, rec_scope, alias_counter)?;
            Ok(Expr::Not(Box::new(inner)))
        }
        "isNull" => {
            let inner = reconstruct_expr(ctx, schema, body, rec_scope, alias_counter)?;
            Ok(Expr::IsNull(Box::new(inner)))
        }
        "eq" => {
            let obj = req_obj(body, "eq")?;
            let l = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "left")?,
                rec_scope,
                alias_counter,
            )?;
            let r = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "right")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Eq,
                Box::new(r),
            )))
        }
        "notDistinct" => {
            let obj = req_obj(body, "notDistinct")?;
            let l = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "left")?,
                rec_scope,
                alias_counter,
            )?;
            let r = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "right")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::IsNotDistinctFrom,
                Box::new(r),
            )))
        }
        "ite" => {
            let obj = req_obj(body, "ite")?;
            let cond = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "cond")?,
                rec_scope,
                alias_counter,
            )?;
            let then_e = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "then")?,
                rec_scope,
                alias_counter,
            )?;
            let else_e = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "else")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(Expr::Case(Case::new(
                None,
                vec![(Box::new(cond), Box::new(then_e))],
                Some(Box::new(else_e)),
            )))
        }
        "coalesce" => {
            let obj = req_obj(body, "coalesce")?;
            let first = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "first")?,
                rec_scope,
                alias_counter,
            )?;
            let second = reconstruct_expr(
                ctx,
                schema,
                req_field(obj, "second")?,
                rec_scope,
                alias_counter,
            )?;
            Ok(datafusion::functions::core::coalesce().call(vec![first, second]))
        }
        "scalar" => reconstruct_scalar_subquery(ctx, body, rec_scope, alias_counter),
        "quant" => reconstruct_quant(ctx, schema, body, rec_scope, alias_counter),
        "call" => reconstruct_call(ctx, schema, body, rec_scope, alias_counter),
        "opaqueOp" => reconstruct_opaque_expr(ctx, schema, body, rec_scope, alias_counter),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported expression kind `{other}` in reconstruction"
        ))),
    }
}

fn reconstruct_scalar_subquery(
    ctx: &TranslationContext,
    body: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "scalar")?;
    let plan = reconstruct_plan_inner(ctx, req_field(obj, "plan")?, rec_scope, alias_counter)?;
    let outer_ref_columns = collect_outer_refs(&plan);
    Ok(Expr::ScalarSubquery(Subquery {
        subquery: Arc::new(plan),
        outer_ref_columns,
        spans: Spans::new(),
    }))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn unshift_outer_refs_for_lhs(expr: Expr) -> Expr {
    // When reconstructing `lhs` of `InSubquery` / `SetComparison` from inside `quant`'s pred,
    // `lhs` was shifted by `+1` so depth 1 refers to the enclosing query's current row.
    // Converting `OuterReferenceColumn(_, col)` at depth 1 back to `Expr::Column(col)` yields
    // the exact DataFusion LHS expression.
    expr.transform_up(|node| match node {
        Expr::OuterReferenceColumn(_, col) => Ok(Transformed::yes(Expr::Column(col))),
        other => Ok(Transformed::no(other)),
    })
    .map_or_else(
        |_| Expr::Literal(ScalarValue::Boolean(None), None),
        |t| t.data,
    )
}

#[allow(clippy::wildcard_enum_match_arm)]
fn reconstruct_quant(
    ctx: &TranslationContext,
    _outer_schema: &DFSchema,
    body: &Value,
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "quant")?;
    let quant_str = req_str(obj, "quant")?;
    let plan = reconstruct_plan_inner(ctx, req_field(obj, "plan")?, rec_scope, alias_counter)?;
    let outer_ref_columns = collect_outer_refs(&plan);
    let subquery = Subquery {
        subquery: Arc::new(plan.clone()),
        outer_ref_columns,
        spans: Spans::new(),
    };

    let sub_schema = plan.schema().as_ref().clone();
    rec_scope.push(RecBinding::Row(sub_schema.clone()));
    let pred_res = reconstruct_expr(
        ctx,
        &sub_schema,
        req_field(obj, "pred")?,
        rec_scope,
        alias_counter,
    );
    rec_scope.pop();
    let pred = pred_res?;

    if quant_str == "any" && matches!(pred, Expr::Literal(ScalarValue::Boolean(Some(true)), _)) {
        return Ok(Expr::Exists(Exists {
            subquery,
            negated: false,
        }));
    }

    if let Expr::BinaryExpr(BinaryExpr { left, op, right }) = pred
        && sub_schema.fields().len() == 1
        && matches!(right.as_ref(), Expr::Column(_))
    {
        let lhs = unshift_outer_refs_for_lhs(*left);
        if quant_str == "any" && op == Operator::Eq {
            return Ok(Expr::InSubquery(InSubquery {
                expr: Box::new(lhs),
                subquery,
                negated: false,
            }));
        }
        let quantifier = match quant_str {
            "any" => SetQuantifier::Any,
            "all" => SetQuantifier::All,
            other => {
                return Err(AdapterError::Reconstruction(format!(
                    "unknown quantifier `{other}`"
                )));
            }
        };
        return Ok(Expr::SetComparison(SetComparison {
            expr: Box::new(lhs),
            subquery,
            op,
            quantifier,
        }));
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
    let coeff = req_field(dobj, "coeff")?.as_i64().ok_or_else(|| {
        AdapterError::Reconstruction("decimal128 coeff must be integer".to_owned())
    })?;
    let scale_u = req_usize(dobj, "scale")?;
    let scale = i8::try_from(scale_u)
        .map_err(|_| AdapterError::Reconstruction("decimal128 scale out of range".to_owned()))?;
    Ok(ScalarValue::Decimal128(Some(i128::from(coeff)), 38, scale))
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "call")?;
    let op_obj = req_obj(req_field(obj, "op")?, "call.op")?;
    let op_name = req_str(op_obj, "name")?;
    let raw_args = req_arr(obj, "args")?;
    let mut args = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        args.push(reconstruct_expr(ctx, schema, a, rec_scope, alias_counter)?);
    }

    let mut args_iter = args.into_iter();
    let mut next_arg = |what: &str| -> Result<Expr, AdapterError> {
        args_iter
            .next()
            .ok_or_else(|| AdapterError::Reconstruction(format!("missing argument for `{what}`")))
    };

    let bin = |op: Operator, l: Expr, r: Expr| {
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
    rec_scope: &mut Vec<RecBinding>,
    alias_counter: &mut usize,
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
        arg_exprs.push(reconstruct_expr(ctx, schema, a, rec_scope, alias_counter)?);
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
