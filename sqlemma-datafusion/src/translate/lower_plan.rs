use datafusion::arrow::datatypes::DataType;
use datafusion::catalog::cte_worktable::CteWorkTable;
use datafusion::common::tree_node::TreeNode;
use datafusion::common::{Constraint as DfConstraint, DFSchema, NullEquality, ScalarValue};
use datafusion::datasource::source_as_provider;
use datafusion::logical_expr::expr::{AggregateFunction, NullTreatment, WindowFunction};
use datafusion::logical_expr::{
    Aggregate, Distinct, EmptyRelation, Expr, ExprSchemable, Join, JoinType, Limit, LogicalPlan,
    MaterializedCtePlan, RecursiveQuery, Sort, SortExpr, TableScan, Union, Values, Window,
    WindowFrame, WindowFrameBound, WindowFrameUnits, WindowFunctionDefinition,
};
use serde_json::{Value, json};
use sqlemma_client::{Constraint, OpaquePlanDesc, PlanJson, Table, expr as sq_expr};

use crate::error::AdapterError;
use crate::translate::lower_expr::{
    check_no_correlated_expr, expr_is_deterministic, expr_is_statically_error_free, lower_expr,
};
use crate::translate::{
    LoweringScope, TranslationContext, arrow_to_wire_ty, concat_df_schemas, df_schema_to_wire,
    is_float_wire_ty, is_identity_projection, is_int_wire_ty, is_signed_int_wire_ty, ite_json,
    limit_json, lit_null_json, not_distinct_json, schemas_have_field_collision, set_op_json,
};

fn push_unique_constraint(constraints: &mut Vec<Constraint>, c: Constraint) {
    if !constraints.contains(&c) {
        constraints.push(c);
    }
}

fn extract_scan_constraints(scan: &TableScan, table: &Table, constraints: &mut Vec<Constraint>) {
    for (col_idx, field) in scan.projected_schema.fields().iter().enumerate() {
        if !field.is_nullable() {
            push_unique_constraint(
                constraints,
                Constraint::NotNull {
                    table: table.clone(),
                    col: col_idx,
                },
            );
        }
    }

    if let Some(df_constraints) = scan.source.constraints() {
        let n_cols = scan.projected_schema.fields().len();
        let map_cols = |source_cols: &[usize]| -> Option<Vec<usize>> {
            match &scan.projection {
                None => source_cols
                    .iter()
                    .all(|&idx| idx < n_cols)
                    .then(|| source_cols.to_vec()),
                Some(proj) => source_cols
                    .iter()
                    .map(|src_idx| proj.iter().position(|p| p == src_idx))
                    .collect(),
            }
        };
        for c in df_constraints.iter() {
            match c {
                DfConstraint::PrimaryKey(cols) => {
                    if let Some(mapped) = map_cols(cols) {
                        push_unique_constraint(
                            constraints,
                            Constraint::PrimaryKey {
                                table: table.clone(),
                                cols: mapped,
                            },
                        );
                    }
                }
                DfConstraint::Unique(cols) => {
                    if let Some(mapped) = map_cols(cols) {
                        push_unique_constraint(
                            constraints,
                            Constraint::Unique {
                                table: table.clone(),
                                cols: mapped,
                                nulls_not_distinct: false,
                            },
                        );
                    }
                }
            }
        }
    }
}

pub(crate) fn lower_plan_inner(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    // Validate that the plan's output schema uses only modeled Arrow types.
    let _out_types = df_schema_to_wire(plan.schema().as_ref())?;

    match plan {
        LogicalPlan::TableScan(scan) => lower_table_scan(ctx, scan, scope, constraints),
        LogicalPlan::Filter(filter) => {
            let input = lower_plan_inner(ctx, filter.input.as_ref(), scope, constraints)?;
            let in_schema = filter.input.schema().as_ref();
            scope.push_row(in_schema.clone(), 0);
            let pred = lower_expr(ctx, in_schema, &filter.predicate, 0, scope, constraints);
            scope.pop();
            Ok(PlanJson::filter(input, pred?))
        }
        LogicalPlan::Projection(proj) => {
            let input = lower_plan_inner(ctx, proj.input.as_ref(), scope, constraints)?;
            let in_schema = proj.input.schema().as_ref();
            scope.push_row(in_schema.clone(), 0);
            let mut exprs = Vec::with_capacity(proj.expr.len());
            for e in &proj.expr {
                match lower_expr(ctx, in_schema, e, 0, scope, constraints) {
                    Ok(v) => exprs.push(v),
                    Err(err) => {
                        scope.pop();
                        return Err(err);
                    }
                }
            }
            scope.pop();
            Ok(PlanJson::project(input, exprs))
        }
        LogicalPlan::Distinct(Distinct::All(input)) => {
            let inner = lower_plan_inner(ctx, input.as_ref(), scope, constraints)?;
            Ok(PlanJson::distinct(inner))
        }
        LogicalPlan::Join(join) => lower_join(ctx, join, plan, scope, constraints),
        LogicalPlan::Union(union) => lower_union(ctx, union, plan, scope, constraints),
        LogicalPlan::Limit(limit) => lower_limit(ctx, limit, plan, scope, constraints),
        LogicalPlan::Sort(sort) => lower_sort(ctx, sort, plan, scope, constraints),
        LogicalPlan::SubqueryAlias(alias) => {
            lower_plan_inner(ctx, alias.input.as_ref(), scope, constraints)
        }
        LogicalPlan::Subquery(sub) => {
            lower_plan_inner(ctx, sub.subquery.as_ref(), scope, constraints)
        }
        LogicalPlan::EmptyRelation(empty) => {
            lower_empty_relation(ctx, empty, plan, scope, constraints)
        }
        LogicalPlan::Values(values) => lower_values(ctx, values, plan, scope, constraints),
        LogicalPlan::Aggregate(agg) => lower_aggregate(ctx, agg, plan, scope, constraints),
        LogicalPlan::Window(win) => lower_window(ctx, win, plan, scope, constraints),
        LogicalPlan::MaterializedCte(mat) => {
            lower_materialized_cte(ctx, mat, plan, scope, constraints)
        }
        LogicalPlan::RecursiveQuery(rq) => lower_recursive_query(ctx, rq, scope, constraints),
        LogicalPlan::Repartition(rep) => {
            let input_schema = rep.input.schema().as_ref();
            let (error_free, deterministic) = match &rep.partitioning_scheme {
                datafusion::logical_expr::Partitioning::RoundRobinBatch(_) => (true, true),
                datafusion::logical_expr::Partitioning::Hash(exprs, _)
                | datafusion::logical_expr::Partitioning::DistributeBy(exprs) => (
                    exprs
                        .iter()
                        .all(|e| expr_is_statically_error_free(e, input_schema)),
                    exprs.iter().all(expr_is_deterministic),
                ),
                datafusion::logical_expr::Partitioning::Range(_) => (false, false),
            };
            lower_opaque_plan_with_flags(ctx, plan, scope, constraints, error_free, deterministic)
        }
        // Exhaustively listed unmodeled DataFusion 56 LogicalPlan variants (non-read-query
        // statements, DDL/DML, explain/analyze, custom extensions, UNNEST, ASOF JOIN):
        LogicalPlan::Distinct(Distinct::On(_))
        | LogicalPlan::Statement(_)
        | LogicalPlan::Explain(_)
        | LogicalPlan::Analyze(_)
        | LogicalPlan::Extension(_)
        | LogicalPlan::Dml(_)
        | LogicalPlan::Ddl(_)
        | LogicalPlan::Copy(_)
        | LogicalPlan::Show(_)
        | LogicalPlan::Unnest(_)
        | LogicalPlan::AsOfJoin(_) => lower_opaque_plan(ctx, plan, scope, constraints),
    }
}

fn lower_table_scan(
    ctx: &mut TranslationContext,
    scan: &TableScan,
    scope: &LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    // Detect a self-reference to an active `RecursiveQuery` worktable (`CteWorkTable`).
    // Never fall through to `register_table_scan` (`Plan.scan`) for a `CteWorkTable`, since a
    // worktable is a dynamic recursive binding, not a static base table.
    if let Ok(provider) = source_as_provider(&scan.source)
        && let Some(wt) = (provider.as_ref() as &dyn std::any::Any).downcast_ref::<CteWorkTable>()
    {
        let Some(depth) = scope.resolve_rec_cte(wt.name()) else {
            return Err(AdapterError::UnrepresentablePlan(format!(
                "unresolved recursive CTE worktable `{}`",
                wt.name()
            )));
        };
        if !is_identity_projection(scan) || !scan.filters.is_empty() || scan.fetch.is_some() {
            return Err(AdapterError::UnrepresentablePlan(format!(
                "recursive CTE worktable `{}` with pushed-down projection, filters, or fetch is not supported",
                wt.name()
            )));
        }
        return Ok(PlanJson::new(json!({ "relRef": depth })));
    }

    let schema_types = df_schema_to_wire(scan.projected_schema.as_ref())?;
    let key = ctx.register_table_scan(scan, &schema_types)?;
    let table = Table {
        name: key,
        schema: schema_types,
    };
    extract_scan_constraints(scan, &table, constraints);
    Ok(PlanJson::scan(&table))
}

fn lower_materialized_cte(
    ctx: &mut TranslationContext,
    mat: &MaterializedCtePlan,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    match mat {
        MaterializedCtePlan::Cte(cte) => {
            let bound = lower_plan_inner(ctx, cte.cte.as_ref(), scope, constraints)?;
            scope.push_mat_cte(cte.id.as_u64());
            let body = lower_plan_inner(ctx, cte.continuation.as_ref(), scope, constraints);
            scope.pop();
            Ok(PlanJson::new(json!({
                "letRel": {
                    "bound": bound.into_value(),
                    "body": body?.into_value(),
                }
            })))
        }
        MaterializedCtePlan::Scan(scan) => {
            if let Some(depth) = scope.resolve_mat_cte(scan.id.as_u64()) {
                Ok(PlanJson::new(json!({ "relRef": depth })))
            } else {
                lower_opaque_plan(ctx, full_plan, scope, constraints)
            }
        }
    }
}

fn lower_recursive_query(
    ctx: &mut TranslationContext,
    rq: &RecursiveQuery,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let base = lower_plan_inner(ctx, rq.static_term.as_ref(), scope, constraints)?;
    scope.push_rec_cte(rq.name.clone());
    let step = lower_plan_inner(ctx, rq.recursive_term.as_ref(), scope, constraints);
    scope.pop();
    Ok(PlanJson::new(json!({
        "letRec": {
            "all": !rq.is_distinct,
            "base": base.into_value(),
            "step": step?.into_value(),
            "body": { "relRef": 0 },
        }
    })))
}

#[allow(clippy::too_many_lines)]
fn lower_join(
    ctx: &mut TranslationContext,
    join: &Join,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    // Both `JoinConstraint::On` and `JoinConstraint::Using` have identical LogicalPlan schema
    // (`build_join_schema`) and physical evaluation in DataFusion 56.
    let _ = join.join_constraint;

    let (kind, swapped, restore_order) = if join.null_aware {
        if join.filter.is_some()
            || join.on.len() != 1
            || join.null_aware_value_keys != 1
            || join.null_equality != NullEquality::NullEqualsNothing
        {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        }
        match join.join_type {
            JoinType::LeftAnti => ("antiNA", false, false),
            JoinType::RightAnti => ("antiNA", true, false),
            JoinType::LeftMark => ("mark", false, false),
            JoinType::RightMark => ("mark", true, false),
            JoinType::Inner
            | JoinType::Left
            | JoinType::Right
            | JoinType::Full
            | JoinType::LeftSemi
            | JoinType::RightSemi => {
                return lower_opaque_plan(ctx, full_plan, scope, constraints);
            }
        }
    } else {
        match join.join_type {
            JoinType::Inner => ("inner", false, false),
            JoinType::Left => ("left", false, false),
            JoinType::Right => ("left", true, true),
            JoinType::Full => ("full", false, false),
            JoinType::LeftSemi => ("semi", false, false),
            JoinType::RightSemi => ("semi", true, false),
            JoinType::LeftAnti => ("anti", false, false),
            JoinType::RightAnti => ("anti", true, false),
            JoinType::LeftMark => ("mark2", false, false),
            JoinType::RightMark => ("mark2", true, false),
        }
    };

    let left_schema = join.left.schema().as_ref();
    let right_schema = join.right.schema().as_ref();
    let left_ncols = left_schema.fields().len();
    let right_ncols = right_schema.fields().len();

    let has_collision = schemas_have_field_collision(left_schema, right_schema);
    if has_collision
        && (join.filter.is_some()
            || join
                .on
                .iter()
                .any(|(l, r)| expr_has_subquery(l) || expr_has_subquery(r)))
    {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }

    let (l_offset, r_offset) = if swapped {
        (right_ncols, 0)
    } else {
        (0, left_ncols)
    };

    // Push a placeholder row frame for the join condition so any outer references resolve at
    // depth >= 1.
    let cond_frame_schema = if has_collision {
        DFSchema::empty()
    } else if swapped {
        concat_df_schemas(right_schema, left_schema)?
    } else {
        concat_df_schemas(left_schema, right_schema)?
    };
    scope.push_row(cond_frame_schema.clone(), 0);

    let mut conjuncts = Vec::new();
    for (l_expr, r_expr) in &join.on {
        let l_dt = match l_expr.get_type(left_schema) {
            Ok(dt) => dt,
            Err(e) => {
                scope.pop();
                return Err(e.into());
            }
        };
        let r_dt = match r_expr.get_type(right_schema) {
            Ok(dt) => dt,
            Err(e) => {
                scope.pop();
                return Err(e.into());
            }
        };
        if let Err(e) = arrow_to_wire_ty(&l_dt) {
            scope.pop();
            return Err(e);
        }
        if let Err(e) = arrow_to_wire_ty(&r_dt) {
            scope.pop();
            return Err(e);
        }
        if l_dt != r_dt
            || !expr_is_statically_error_free(l_expr, left_schema)
            || !expr_is_deterministic(l_expr)
            || !expr_is_statically_error_free(r_expr, right_schema)
            || !expr_is_deterministic(r_expr)
        {
            scope.pop();
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        }
        let l_json = match lower_expr(ctx, left_schema, l_expr, l_offset, scope, constraints) {
            Ok(v) => v,
            Err(e) => {
                scope.pop();
                return Err(e);
            }
        };
        let r_json = match lower_expr(ctx, right_schema, r_expr, r_offset, scope, constraints) {
            Ok(v) => v,
            Err(e) => {
                scope.pop();
                return Err(e);
            }
        };
        let cmp = match join.null_equality {
            NullEquality::NullEqualsNull => not_distinct_json(&l_json, &r_json),
            NullEquality::NullEqualsNothing => sq_expr::eq(l_json, r_json),
        };
        conjuncts.push(cmp);
    }

    if let Some(flt) = &join.filter {
        let flt_json = match lower_expr(ctx, &cond_frame_schema, flt, 0, scope, constraints) {
            Ok(v) => v,
            Err(e) => {
                scope.pop();
                return Err(e);
            }
        };
        conjuncts.push(flt_json);
    }
    scope.pop();

    let left_json = lower_plan_inner(ctx, join.left.as_ref(), scope, constraints)?;
    let right_json = lower_plan_inner(ctx, join.right.as_ref(), scope, constraints)?;
    let cond = fold_and(conjuncts);
    let join_json = if swapped {
        PlanJson::join(kind, right_json, left_json, cond)
    } else {
        PlanJson::join(kind, left_json, right_json, cond)
    };

    if restore_order {
        let mut proj_exprs = Vec::with_capacity(left_ncols + right_ncols);
        for i in 0..left_ncols {
            proj_exprs.push(sq_expr::var(0, right_ncols + i));
        }
        for i in 0..right_ncols {
            proj_exprs.push(sq_expr::var(0, i));
        }
        Ok(PlanJson::project(join_json, proj_exprs))
    } else {
        Ok(join_json)
    }
}

fn lower_union(
    ctx: &mut TranslationContext,
    union: &Union,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let Some((first, rest)) = union.inputs.split_first() else {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    };
    if rest.is_empty() {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }
    let union_fields = union.schema.fields();
    let all_inputs_match = union.inputs.iter().all(|input| {
        let fields = input.schema().fields();
        fields.len() == union_fields.len()
            && fields
                .iter()
                .zip(union_fields.iter())
                .all(|(a, b)| a.data_type() == b.data_type())
    });
    if !all_inputs_match {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }
    let mut acc = lower_plan_inner(ctx, first.as_ref(), scope, constraints)?;
    for input in rest {
        let right = lower_plan_inner(ctx, input.as_ref(), scope, constraints)?;
        acc = set_op_json("union", true, acc, right);
    }
    Ok(acc)
}

enum LimitBound {
    Unbounded,
    Literal(usize),
    Dynamic,
}

fn extract_limit_bound(expr: Option<&Expr>) -> LimitBound {
    match expr {
        None => LimitBound::Unbounded,
        Some(Expr::Literal(ScalarValue::Int64(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::Int32(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::UInt64(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::UInt32(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(_) => LimitBound::Dynamic,
    }
}

fn lower_sort_keys_columns_only(schema: &DFSchema, exprs: &[SortExpr]) -> Option<Vec<Value>> {
    let mut keys = Vec::with_capacity(exprs.len());
    for se in exprs {
        let Expr::Column(col) = &se.expr else {
            return None;
        };
        let idx = schema.index_of_column(col).ok()?;
        keys.push(json!({
            "col": idx,
            "desc": !se.asc,
            "nullsFirst": se.nulls_first,
        }));
    }
    Some(keys)
}

fn lower_sort_with_bounds(
    ctx: &mut TranslationContext,
    sort: &Sort,
    fetch: Option<usize>,
    offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let input_schema = sort.input.schema().as_ref();
    let input_json = lower_plan_inner(ctx, sort.input.as_ref(), scope, constraints)?;

    if let Some(keys) = lower_sort_keys_columns_only(input_schema, &sort.expr) {
        return Ok(limit_json(input_json, &keys, fetch, offset));
    }

    let n_in = input_schema.fields().len();
    let mut pre_exprs: Vec<Value> = (0..n_in).map(|i| sq_expr::var(0, i)).collect();
    let mut keys = Vec::with_capacity(sort.expr.len());

    scope.push_row(input_schema.clone(), 0);
    for se in &sort.expr {
        let col_idx = if let Expr::Column(col) = &se.expr {
            match input_schema.index_of_column(col) {
                Ok(i) => i,
                Err(e) => {
                    scope.pop();
                    return Err(e.into());
                }
            }
        } else {
            let e_json = match lower_expr(ctx, input_schema, &se.expr, 0, scope, constraints) {
                Ok(v) => v,
                Err(e) => {
                    scope.pop();
                    return Err(e);
                }
            };
            let idx = pre_exprs.len();
            pre_exprs.push(e_json);
            idx
        };
        keys.push(json!({
            "col": col_idx,
            "desc": !se.asc,
            "nullsFirst": se.nulls_first,
        }));
    }
    scope.pop();

    let pre_proj = PlanJson::project(input_json, pre_exprs);
    let limited = limit_json(pre_proj, &keys, fetch, offset);
    let post_exprs: Vec<Value> = (0..n_in).map(|i| sq_expr::var(0, i)).collect();
    Ok(PlanJson::project(limited, post_exprs))
}

fn lower_limit(
    ctx: &mut TranslationContext,
    limit: &Limit,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let offset = match extract_limit_bound(limit.skip.as_deref()) {
        LimitBound::Unbounded => 0,
        LimitBound::Literal(n) => n,
        LimitBound::Dynamic => return lower_opaque_plan(ctx, full_plan, scope, constraints),
    };
    let fetch_opt = match extract_limit_bound(limit.fetch.as_deref()) {
        LimitBound::Unbounded => None,
        LimitBound::Literal(n) => Some(n),
        LimitBound::Dynamic => return lower_opaque_plan(ctx, full_plan, scope, constraints),
    };

    if let LogicalPlan::Sort(sort) = limit.input.as_ref()
        && sort.fetch.is_none()
        && (fetch_opt.is_some() || offset > 0)
    {
        return lower_sort_with_bounds(ctx, sort, fetch_opt, offset, scope, constraints);
    }

    let input = lower_plan_inner(ctx, limit.input.as_ref(), scope, constraints)?;
    Ok(limit_json(input, &[], fetch_opt, offset))
}

fn lower_sort(
    ctx: &mut TranslationContext,
    sort: &Sort,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    // An unfused `Sort(fetch = None)` carries observable order (at the query root, under
    // `Projection`/`Filter`/`SubqueryAlias`, or below a non-adjacent `Limit`). Lowering it to
    // `Plan.limit(fetch = None, offset = 0)` would let `limitNoneZero` delete it; keep it as an
    // `opaquePlan` barrier so ordering is preserved while child plans are still optimized.
    if sort.fetch.is_none() {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }
    lower_sort_with_bounds(ctx, sort, sort.fetch, 0, scope, constraints)
}

fn lower_empty_relation(
    ctx: &mut TranslationContext,
    empty: &EmptyRelation,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let schema = df_schema_to_wire(empty.schema.as_ref())?;
    if !empty.produce_one_row {
        Ok(PlanJson::new(json!({
            "values": {
                "schema": schema,
                "rows": []
            }
        })))
    } else if schema.is_empty() {
        Ok(PlanJson::new(json!({
            "values": {
                "schema": [],
                "rows": [[]]
            }
        })))
    } else {
        lower_opaque_plan(ctx, full_plan, scope, constraints)
    }
}

fn lower_values(
    ctx: &mut TranslationContext,
    values: &Values,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let schema_wire = df_schema_to_wire(values.schema.as_ref())?;
    let empty_schema = DFSchema::empty();

    // `Plan.values` evaluates in context `Γ` with no new row frame pushed, so outer references
    // resolve starting at depth 0 (`scope.entries[len - 1]`).
    let prev_min_outer_depth = scope.set_min_outer_depth(0);
    let mut rows_json = Vec::with_capacity(values.values.len());
    for row in &values.values {
        if row.len() != values.schema.fields().len() {
            scope.set_min_outer_depth(prev_min_outer_depth);
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        }
        let mut cells_json = Vec::with_capacity(row.len());
        for (cell, field) in row.iter().zip(values.schema.fields().iter()) {
            let cell_dt = match cell.get_type(&empty_schema) {
                Ok(dt) => dt,
                Err(err) => {
                    scope.set_min_outer_depth(prev_min_outer_depth);
                    return Err(err.into());
                }
            };
            if cell_dt != *field.data_type() {
                scope.set_min_outer_depth(prev_min_outer_depth);
                return lower_opaque_plan(ctx, full_plan, scope, constraints);
            }
            match lower_expr(ctx, &empty_schema, cell, 0, scope, constraints) {
                Ok(v) => cells_json.push(v),
                Err(err) => {
                    scope.set_min_outer_depth(prev_min_outer_depth);
                    return Err(err);
                }
            }
        }
        rows_json.push(cells_json);
    }
    scope.set_min_outer_depth(prev_min_outer_depth);

    Ok(PlanJson::new(json!({
        "values": {
            "schema": schema_wire,
            "rows": rows_json,
        }
    })))
}

fn strip_alias(expr: &Expr) -> &Expr {
    let mut cur = expr;
    while let Expr::Alias(a) = cur {
        cur = &a.expr;
    }
    cur
}

/// Map a `DataFusion` aggregate function name, argument types, and expected output Arrow `DataType`
/// to a `(sqlemma_agg_op_json, is_count_star)` pair, or `None` if unmodeled.
pub(crate) fn lower_agg_op(
    name: &str,
    args: &[Expr],
    distinct: bool,
    input_schema: &DFSchema,
    out_dt: &DataType,
) -> Result<Option<(Value, bool)>, AdapterError> {
    match name {
        "count" => {
            if *out_dt != DataType::Int64 {
                return Ok(None);
            }
            if args.is_empty()
                || (!distinct
                    && args.len() == 1
                    && matches!(
                        args.first(),
                        Some(Expr::Literal(ScalarValue::Int64(Some(1)), _))
                    ))
            {
                return Ok(Some((json!({ "name": "countStar" }), true)));
            }
            if args.len() != 1 {
                return Ok(None);
            }
            let Some(first_arg) = args.first() else {
                return Ok(None);
            };
            let arg_dt = first_arg.get_type(input_schema)?;
            // Avoid triggering DataFusion 56 DF-BUG-004 (`COUNT(DISTINCT float)` wrong result
            // when rewritten to `GROUP BY`) by keeping distinct float aggregates opaque.
            if distinct && matches!(arg_dt, DataType::Float32 | DataType::Float64) {
                return Ok(None);
            }
            let arg_ty = arrow_to_wire_ty(&arg_dt)?;
            Ok(Some((json!({ "name": "count", "ty": arg_ty }), false)))
        }
        "sum" if args.len() == 1 => {
            let Some(first_arg) = args.first() else {
                return Ok(None);
            };
            let arg_dt = first_arg.get_type(input_schema)?;
            let arg_ty = arrow_to_wire_ty(&arg_dt)?;
            if (is_signed_int_wire_ty(arg_ty) && *out_dt == DataType::Int64)
                || (is_int_wire_ty(arg_ty)
                    && !is_signed_int_wire_ty(arg_ty)
                    && *out_dt == DataType::UInt64)
            {
                Ok(Some((json!({ "name": "sumInt", "ty": arg_ty }), false)))
            } else if is_float_wire_ty(arg_ty) && *out_dt == arg_dt {
                Ok(Some((json!({ "name": "sumFloat", "ty": arg_ty }), false)))
            } else if matches!(
                (&arg_dt, out_dt),
                (DataType::Decimal128(_, s1), DataType::Decimal128(_, s2))
                    if *s1 >= 0 && s1 == s2
            ) {
                Ok(Some((json!({ "name": "sumDec" }), false)))
            } else {
                Ok(None)
            }
        }
        "avg" if args.len() == 1 => {
            let Some(first_arg) = args.first() else {
                return Ok(None);
            };
            let arg_dt = first_arg.get_type(input_schema)?;
            let arg_ty = arrow_to_wire_ty(&arg_dt)?;
            if *out_dt != DataType::Float64 {
                return Ok(None);
            }
            if is_int_wire_ty(arg_ty) {
                Ok(Some((json!({ "name": "avgInt", "ty": arg_ty }), false)))
            } else if is_float_wire_ty(arg_ty) {
                Ok(Some((json!({ "name": "avgFloat", "ty": arg_ty }), false)))
            } else {
                Ok(None)
            }
        }
        "min" | "max" if args.len() == 1 => {
            let Some(first_arg) = args.first() else {
                return Ok(None);
            };
            let arg_dt = first_arg.get_type(input_schema)?;
            if *out_dt != arg_dt {
                return Ok(None);
            }
            let arg_ty = arrow_to_wire_ty(&arg_dt)?;
            Ok(Some((json!({ "name": name, "ty": arg_ty }), false)))
        }
        _ => Ok(None),
    }
}

struct PreProjectBuilder {
    pre_exprs: Vec<Value>,
    needs_project: bool,
}

impl PreProjectBuilder {
    fn new(preserve_input_cols: Option<usize>) -> Self {
        match preserve_input_cols {
            Some(n) => Self {
                pre_exprs: (0..n).map(|i| sq_expr::var(0, i)).collect(),
                needs_project: false,
            },
            None => Self {
                pre_exprs: Vec::new(),
                needs_project: false,
            },
        }
    }

    fn push_preserving(
        &mut self,
        ctx: &mut TranslationContext,
        input_schema: &DFSchema,
        expr: &Expr,
        scope: &mut LoweringScope,
        constraints: &mut Vec<Constraint>,
    ) -> Result<usize, AdapterError> {
        let stripped = strip_alias(expr);
        if let Expr::Column(col) = stripped {
            return Ok(input_schema.index_of_column(col)?);
        }
        self.needs_project = true;
        let idx = self.pre_exprs.len();
        let lowered = lower_expr(ctx, input_schema, stripped, 0, scope, constraints)?;
        self.pre_exprs.push(lowered);
        Ok(idx)
    }

    fn push_filtered_arg(
        &mut self,
        ctx: &mut TranslationContext,
        input_schema: &DFSchema,
        filter: &Expr,
        arg: &Expr,
        scope: &mut LoweringScope,
        constraints: &mut Vec<Constraint>,
    ) -> Result<usize, AdapterError> {
        let stripped_arg = strip_alias(arg);
        let arg_dt = stripped_arg.get_type(input_schema)?;
        let arg_ty = arrow_to_wire_ty(&arg_dt)?;
        let flt_json = lower_expr(
            ctx,
            input_schema,
            strip_alias(filter),
            0,
            scope,
            constraints,
        )?;
        let arg_json = lower_expr(ctx, input_schema, stripped_arg, 0, scope, constraints)?;
        self.needs_project = true;
        let idx = self.pre_exprs.len();
        self.pre_exprs
            .push(ite_json(&flt_json, &arg_json, &lit_null_json(arg_ty)));
        Ok(idx)
    }

    fn finish(self, input_json: PlanJson) -> PlanJson {
        if self.needs_project {
            PlanJson::project(input_json, self.pre_exprs)
        } else {
            input_json
        }
    }
}

#[allow(clippy::too_many_lines)]
fn lower_aggregate(
    ctx: &mut TranslationContext,
    agg: &Aggregate,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    if agg
        .group_expr
        .iter()
        .any(|e| matches!(e, Expr::GroupingSet(_)))
        || agg.group_expr.len() + agg.aggr_expr.len() != agg.schema.fields().len()
    {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }

    let input_schema = agg.input.schema().as_ref();
    let n_in = input_schema.fields().len();

    let mut agg_specs: Vec<(&AggregateFunction, Value, bool)> =
        Vec::with_capacity(agg.aggr_expr.len());
    for (idx, a_expr) in agg.aggr_expr.iter().enumerate() {
        let Expr::AggregateFunction(af) = strip_alias(a_expr) else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        if af.params.null_treatment == Some(NullTreatment::IgnoreNulls) {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        }
        let Some(out_field) = agg.schema.fields().get(agg.group_expr.len() + idx) else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        let Some((op_json, is_count_star)) = lower_agg_op(
            af.func.name(),
            &af.params.args,
            af.params.distinct,
            input_schema,
            out_field.data_type(),
        )?
        else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        agg_specs.push((af, op_json, is_count_star));
    }

    let input_json = lower_plan_inner(ctx, agg.input.as_ref(), scope, constraints)?;

    scope.push_row(input_schema.clone(), 0);
    let mut pre = PreProjectBuilder::new(Some(n_in));
    let mut group_cols = Vec::with_capacity(agg.group_expr.len());
    for g in &agg.group_expr {
        match pre.push_preserving(ctx, input_schema, g, scope, constraints) {
            Ok(idx) => group_cols.push(idx),
            Err(e) => {
                scope.pop();
                return Err(e);
            }
        }
    }

    let mut agg_calls_json = Vec::with_capacity(agg_specs.len());
    for (af, op_json, is_count_star) in agg_specs {
        let arg_cols = if is_count_star {
            Vec::new()
        } else {
            let mut cols = Vec::with_capacity(af.params.args.len());
            for arg in &af.params.args {
                let res = match &af.params.filter {
                    Some(flt) if !expr_is_statically_error_free(arg, input_schema) => {
                        if !expr_is_statically_error_free(flt, input_schema)
                            || !expr_is_deterministic(flt)
                        {
                            scope.pop();
                            return lower_opaque_plan(ctx, full_plan, scope, constraints);
                        }
                        pre.push_filtered_arg(ctx, input_schema, flt, arg, scope, constraints)
                    }
                    _ => pre.push_preserving(ctx, input_schema, arg, scope, constraints),
                };
                match res {
                    Ok(idx) => cols.push(idx),
                    Err(e) => {
                        scope.pop();
                        return Err(e);
                    }
                }
            }
            cols
        };
        let filter_col = match &af.params.filter {
            Some(flt) => match pre.push_preserving(ctx, input_schema, flt, scope, constraints) {
                Ok(idx) => Some(idx),
                Err(e) => {
                    scope.pop();
                    return Err(e);
                }
            },
            None => None,
        };
        let mut order_json = Vec::with_capacity(af.params.order_by.len());
        for se in &af.params.order_by {
            let res = match &af.params.filter {
                Some(flt) if !expr_is_statically_error_free(&se.expr, input_schema) => {
                    if !expr_is_statically_error_free(flt, input_schema)
                        || !expr_is_deterministic(flt)
                    {
                        scope.pop();
                        return lower_opaque_plan(ctx, full_plan, scope, constraints);
                    }
                    pre.push_filtered_arg(ctx, input_schema, flt, &se.expr, scope, constraints)
                }
                _ => pre.push_preserving(ctx, input_schema, &se.expr, scope, constraints),
            };
            let col_idx = match res {
                Ok(idx) => idx,
                Err(e) => {
                    scope.pop();
                    return Err(e);
                }
            };
            order_json.push(json!({
                "col": col_idx,
                "desc": !se.asc,
                "nullsFirst": se.nulls_first,
            }));
        }
        agg_calls_json.push(json!({
            "op": op_json,
            "args": arg_cols,
            "distinct": af.params.distinct,
            "filter": filter_col,
            "order": order_json,
        }));
    }
    scope.pop();

    let pre_plan = pre.finish(input_json);
    let group_json = if group_cols.is_empty() {
        json!({ "scalar": Value::Null })
    } else {
        json!({ "keys": group_cols })
    };

    Ok(PlanJson::new(json!({
        "aggregate": {
            "input": pre_plan.into_value(),
            "group": group_json,
            "aggs": agg_calls_json,
        }
    })))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn extract_nonneg_bound_nat(scalar: &ScalarValue) -> Option<usize> {
    match scalar {
        ScalarValue::UInt64(Some(n)) => usize::try_from(*n).ok(),
        ScalarValue::Int64(Some(n)) => usize::try_from(*n).ok(),
        ScalarValue::UInt32(Some(n)) => usize::try_from(*n).ok(),
        ScalarValue::Int32(Some(n)) => usize::try_from(*n).ok(),
        ScalarValue::UInt16(Some(n)) => Some(usize::from(*n)),
        ScalarValue::Int16(Some(n)) => usize::try_from(*n).ok(),
        ScalarValue::UInt8(Some(n)) => Some(usize::from(*n)),
        ScalarValue::Int8(Some(n)) => usize::try_from(*n).ok(),
        _ => None,
    }
}

fn lower_rows_bound(bound: &WindowFrameBound) -> Option<Value> {
    match bound {
        WindowFrameBound::Preceding(sv) => {
            if sv.is_null() {
                Some(json!("unboundedPreceding"))
            } else {
                extract_nonneg_bound_nat(sv).map(|n| json!({ "preceding": n }))
            }
        }
        WindowFrameBound::CurrentRow => Some(json!("currentRow")),
        WindowFrameBound::Following(sv) => {
            if sv.is_null() {
                Some(json!("unboundedFollowing"))
            } else {
                extract_nonneg_bound_nat(sv).map(|n| json!({ "following": n }))
            }
        }
    }
}

fn lower_range_bound(bound: &WindowFrameBound) -> Option<Value> {
    match bound {
        WindowFrameBound::Preceding(sv) if sv.is_null() => Some(json!("unboundedPreceding")),
        WindowFrameBound::CurrentRow => Some(json!("currentRow")),
        WindowFrameBound::Following(sv) if sv.is_null() => Some(json!("unboundedFollowing")),
        WindowFrameBound::Preceding(_) | WindowFrameBound::Following(_) => None,
    }
}

fn lower_window_frame(frame: &WindowFrame) -> Option<Value> {
    match frame.units {
        WindowFrameUnits::Rows => {
            let start = lower_rows_bound(&frame.start_bound)?;
            let end = lower_rows_bound(&frame.end_bound)?;
            Some(json!({ "rows": { "start": start, "end": end } }))
        }
        WindowFrameUnits::Range => {
            let start = lower_range_bound(&frame.start_bound)?;
            let end = lower_range_bound(&frame.end_bound)?;
            Some(json!({ "range": { "start": start, "end": end } }))
        }
        WindowFrameUnits::Groups => None,
    }
}

enum LoweredWinFnSpec {
    RowNumber,
    Rank,
    DenseRank,
    Agg { op: Value, is_count_star: bool },
}

fn lower_win_fn_spec(
    wf: &WindowFunction,
    input_schema: &DFSchema,
    out_dt: &DataType,
) -> Result<Option<LoweredWinFnSpec>, AdapterError> {
    match &wf.fun {
        WindowFunctionDefinition::WindowUDF(udwf) => {
            if !wf.params.args.is_empty()
                || wf.params.filter.is_some()
                || *out_dt != DataType::UInt64
            {
                return Ok(None);
            }
            match udwf.name() {
                "row_number" => Ok(Some(LoweredWinFnSpec::RowNumber)),
                "rank" => Ok(Some(LoweredWinFnSpec::Rank)),
                "dense_rank" => Ok(Some(LoweredWinFnSpec::DenseRank)),
                _ => Ok(None),
            }
        }
        WindowFunctionDefinition::AggregateUDF(udaf) => {
            Ok(
                lower_agg_op(udaf.name(), &wf.params.args, false, input_schema, out_dt)?
                    .map(|(op, is_count_star)| LoweredWinFnSpec::Agg { op, is_count_star }),
            )
        }
    }
}

#[allow(clippy::too_many_lines)]
fn lower_window(
    ctx: &mut TranslationContext,
    win: &Window,
    full_plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let input_schema = win.input.schema().as_ref();
    let n_in = input_schema.fields().len();
    if n_in + win.window_expr.len() != win.schema.fields().len() {
        return lower_opaque_plan(ctx, full_plan, scope, constraints);
    }

    let mut win_specs: Vec<(&WindowFunction, LoweredWinFnSpec, Value)> =
        Vec::with_capacity(win.window_expr.len());
    for (idx, w_expr) in win.window_expr.iter().enumerate() {
        let Expr::WindowFunction(wf) = strip_alias(w_expr) else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        if wf.params.distinct || wf.params.null_treatment == Some(NullTreatment::IgnoreNulls) {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        }
        let Some(frame_json) = lower_window_frame(&wf.params.window_frame) else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        let Some(out_field) = win.schema.fields().get(n_in + idx) else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        let Some(fn_spec) = lower_win_fn_spec(wf, input_schema, out_field.data_type())? else {
            return lower_opaque_plan(ctx, full_plan, scope, constraints);
        };
        win_specs.push((wf.as_ref(), fn_spec, frame_json));
    }

    let input_json = lower_plan_inner(ctx, win.input.as_ref(), scope, constraints)?;

    scope.push_row(input_schema.clone(), 0);
    let mut pre = PreProjectBuilder::new(Some(n_in));
    let mut calls_json = Vec::with_capacity(win_specs.len());

    for (wf, fn_spec, frame_json) in win_specs {
        let fn_json = match fn_spec {
            LoweredWinFnSpec::RowNumber => json!("rowNumber"),
            LoweredWinFnSpec::Rank => json!("rank"),
            LoweredWinFnSpec::DenseRank => json!("denseRank"),
            LoweredWinFnSpec::Agg { op, is_count_star } => {
                let arg_cols = if is_count_star {
                    Vec::new()
                } else {
                    let mut cols = Vec::with_capacity(wf.params.args.len());
                    for arg in &wf.params.args {
                        if wf.params.filter.is_some()
                            && !expr_is_statically_error_free(arg, input_schema)
                        {
                            // WindowAggExec evaluates window arguments before applying FILTER,
                            // unlike AggregateExec. Keep fallible filtered window args opaque so
                            // neither lowering nor reconstruction alters error behavior.
                            scope.pop();
                            return lower_opaque_plan(ctx, full_plan, scope, constraints);
                        }
                        match pre.push_preserving(ctx, input_schema, arg, scope, constraints) {
                            Ok(idx) => cols.push(idx),
                            Err(e) => {
                                scope.pop();
                                return Err(e);
                            }
                        }
                    }
                    cols
                };
                let filter_col = match &wf.params.filter {
                    Some(flt) => {
                        match pre.push_preserving(ctx, input_schema, flt, scope, constraints) {
                            Ok(idx) => Some(idx),
                            Err(e) => {
                                scope.pop();
                                return Err(e);
                            }
                        }
                    }
                    None => None,
                };
                json!({
                    "agg": {
                        "op": op,
                        "args": arg_cols,
                        "filter": filter_col,
                    }
                })
            }
        };

        let mut part_cols = Vec::with_capacity(wf.params.partition_by.len());
        for p in &wf.params.partition_by {
            match pre.push_preserving(ctx, input_schema, p, scope, constraints) {
                Ok(idx) => part_cols.push(idx),
                Err(e) => {
                    scope.pop();
                    return Err(e);
                }
            }
        }

        let mut order_json = Vec::with_capacity(wf.params.order_by.len());
        for se in &wf.params.order_by {
            let col_idx = match pre.push_preserving(ctx, input_schema, &se.expr, scope, constraints)
            {
                Ok(idx) => idx,
                Err(e) => {
                    scope.pop();
                    return Err(e);
                }
            };
            order_json.push(json!({
                "col": col_idx,
                "desc": !se.asc,
                "nullsFirst": se.nulls_first,
            }));
        }

        calls_json.push(json!({
            "fn": fn_json,
            "partitionBy": part_cols,
            "orderBy": order_json,
            "frame": frame_json,
        }));
    }
    scope.pop();

    let n_pre = pre.pre_exprs.len();
    let needs_post_proj = pre.needs_project;
    let n_calls = calls_json.len();

    let pre_plan = pre.finish(input_json);
    let win_plan = PlanJson::new(json!({
        "window": {
            "input": pre_plan.into_value(),
            "calls": calls_json,
        }
    }));

    if needs_post_proj {
        let mut post_exprs = Vec::with_capacity(n_in + n_calls);
        for i in 0..n_in {
            post_exprs.push(sq_expr::var(0, i));
        }
        for i in 0..n_calls {
            post_exprs.push(sq_expr::var(0, n_pre + i));
        }
        Ok(PlanJson::project(win_plan, post_exprs))
    } else {
        Ok(win_plan)
    }
}

fn lower_opaque_plan(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    lower_opaque_plan_with_flags(ctx, plan, scope, constraints, false, false)
}

#[allow(clippy::wildcard_enum_match_arm)]
fn expr_has_subquery(expr: &Expr) -> bool {
    let mut found = false;
    let _ = expr.apply(|node| {
        if matches!(
            node,
            Expr::ScalarSubquery(_)
                | Expr::InSubquery(_)
                | Expr::Exists(_)
                | Expr::SetComparison(_)
        ) {
            found = true;
            return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    found
}

fn lower_opaque_plan_with_flags(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
    error_free: bool,
    deterministic: bool,
) -> Result<PlanJson, AdapterError> {
    // `Plan.opaquePlan` in `sqlemma` has no access to outer row frames (`eval` does not pass `ρ`),
    // so `Plan.strengthen` would treat any correlated `opaquePlan` as uncorrelated. Refuse any
    // opaque plan node whose own expressions mention an outer reference or correlated subquery.
    for expr in plan.expressions() {
        check_no_correlated_expr(&expr)?;
    }
    let children = plan.inputs();
    let mut lowered_inputs = Vec::with_capacity(children.len());
    let mut in_schemas = Vec::with_capacity(children.len());
    for child in &children {
        in_schemas.push(df_schema_to_wire(child.schema().as_ref())?);
        lowered_inputs.push(lower_plan_inner(ctx, child, scope, constraints)?);
    }
    let out_schema = df_schema_to_wire(plan.schema().as_ref())?;

    let variant_name = plan_variant_name(plan);
    let child_df_schemas: Vec<&DFSchema> = children.iter().map(|c| c.schema().as_ref()).collect();
    let join_extra = if let LogicalPlan::Join(j) = plan {
        format!(
            "|join({},{:?},{})",
            j.null_aware, j.null_equality, j.null_aware_value_keys
        )
    } else {
        String::new()
    };
    let dedup_key = format!(
        "{variant_name}|{}|{:?}|{child_df_schemas:?}|{:?}|{in_schemas:?}|{out_schema:?}|{error_free}|{deterministic}{join_extra}",
        plan.display(),
        plan.expressions(),
        plan.schema()
    );
    let id = ctx.register_opaque_plan(dedup_key, plan.clone());

    let desc = OpaquePlanDesc {
        name: format!("df.{variant_name}"),
        payload: id.to_string(),
        ins: in_schemas,
        out: out_schema,
        error_free,
        deterministic,
    };
    Ok(PlanJson::opaque_plan(&desc, lowered_inputs))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn plan_variant_name(plan: &LogicalPlan) -> &'static str {
    match plan {
        LogicalPlan::Aggregate(_) => "Aggregate",
        LogicalPlan::Window(_) => "Window",
        LogicalPlan::Repartition(_) => "Repartition",
        LogicalPlan::Extension(_) => "Extension",
        LogicalPlan::Distinct(_) => "Distinct",
        LogicalPlan::Join(_) => "Join",
        LogicalPlan::Limit(_) => "Limit",
        LogicalPlan::Sort(_) => "Sort",
        LogicalPlan::Union(_) => "Union",
        LogicalPlan::Values(_) => "Values",
        LogicalPlan::Unnest(_) => "Unnest",
        LogicalPlan::Subquery(_) => "Subquery",
        LogicalPlan::EmptyRelation(_) => "EmptyRelation",
        LogicalPlan::RecursiveQuery(_) => "RecursiveQuery",
        LogicalPlan::AsOfJoin(_) => "AsOfJoin",
        LogicalPlan::MaterializedCte(_) => "MaterializedCte",
        _ => "LogicalPlan",
    }
}

fn fold_and(mut conjuncts: Vec<Value>) -> Value {
    if conjuncts.is_empty() {
        return sq_expr::lit_bool(Some(true));
    }
    let first = conjuncts.remove(0);
    conjuncts.into_iter().fold(first, sq_expr::and)
}
