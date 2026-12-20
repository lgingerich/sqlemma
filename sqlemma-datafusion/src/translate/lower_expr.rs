use std::collections::HashMap;

use datafusion::arrow::datatypes::DataType;
use datafusion::common::tree_node::{Transformed, TreeNode};
use datafusion::common::{Column, DFSchema, ScalarValue};
use datafusion::logical_expr::expr::{
    Exists, InList, InSubquery, ScalarFunction, SetComparison, SetQuantifier,
};
use datafusion::logical_expr::{
    Between, BinaryExpr, Case, Expr, ExprSchemable, Operator, Subquery, TryCast, Volatility,
};
use serde_json::{Value, json};
use sqlemma_client::{Constraint, OpaqueOpDesc, expr as sq_expr};

use crate::error::AdapterError;
use crate::translate::lower_plan::lower_plan_inner;
use crate::translate::{
    LoweringScope, PLACEHOLDER_PREFIX, TranslationContext, arrow_to_wire_ty, coalesce_json,
    is_float_wire_ty, is_int_wire_ty, is_signed_int_wire_ty, ite_json, lit_null_json,
    not_distinct_json, shift_ir_depth,
};

fn is_cast_lowerable(src: &DataType, dst: &DataType) -> bool {
    // Only lower casts that `DataFusion.evalCast` in `Sqlemma/Dialects/DataFusion.lean`
    // actually models:
    // - Identity casts on non-parameterized types (`Boolean`, integers, floats, `Utf8`, `Date32`);
    // - All numeric-to-numeric casts (`Int8..Int64`, `UInt8..UInt64`, `Float32`, `Float64`).
    // Parameterized types (`Decimal128(p, s)`, `Timestamp(unit, tz)`) and unmodeled casts such as
    // `Utf8 -> Date32` or `Int32 -> Utf8` stay as `opaqueOp` so semantics and Arrow metadata are
    // preserved losslessly.
    let is_numeric = |dt: &DataType| {
        matches!(
            dt,
            DataType::Int8
                | DataType::Int16
                | DataType::Int32
                | DataType::Int64
                | DataType::UInt8
                | DataType::UInt16
                | DataType::UInt32
                | DataType::UInt64
                | DataType::Float32
                | DataType::Float64
        )
    };
    let is_simple = |dt: &DataType| {
        is_numeric(dt) || matches!(dt, DataType::Boolean | DataType::Utf8 | DataType::Date32)
    };
    (src == dst && is_simple(src)) || (is_numeric(src) && is_numeric(dst))
}

#[allow(deprecated, clippy::too_many_lines)]
pub(crate) fn lower_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    match expr {
        Expr::Alias(alias) => lower_expr(ctx, schema, &alias.expr, col_offset, scope, constraints),
        Expr::Column(col) => {
            let idx = schema.index_of_column(col)?;
            Ok(sq_expr::var(0, col_offset + idx))
        }
        Expr::OuterReferenceColumn(_, col) => {
            if let Some((depth, idx)) = scope.resolve_outer_col(col) {
                Ok(sq_expr::var(depth, idx))
            } else {
                Err(AdapterError::UnsupportedExpr(format!(
                    "unresolved correlated outer reference `{col}`"
                )))
            }
        }
        Expr::Literal(scalar, _) => match lower_scalar(scalar)? {
            Some(val) => Ok(val),
            None => lower_opaque_expr(ctx, schema, expr, col_offset),
        },
        Expr::BinaryExpr(bin) => {
            lower_binary_expr(ctx, schema, bin, expr, col_offset, scope, constraints)
        }
        Expr::Not(inner) => Ok(sq_expr::not(lower_expr(
            ctx,
            schema,
            inner,
            col_offset,
            scope,
            constraints,
        )?)),
        Expr::IsNull(inner) | Expr::IsUnknown(inner) => Ok(sq_expr::is_null(lower_expr(
            ctx,
            schema,
            inner,
            col_offset,
            scope,
            constraints,
        )?)),
        Expr::IsNotNull(inner) | Expr::IsNotUnknown(inner) => Ok(sq_expr::not(sq_expr::is_null(
            lower_expr(ctx, schema, inner, col_offset, scope, constraints)?,
        ))),
        Expr::IsTrue(inner) => {
            let e = lower_expr(ctx, schema, inner, col_offset, scope, constraints)?;
            Ok(not_distinct_json(&e, &sq_expr::lit_bool(Some(true))))
        }
        Expr::IsFalse(inner) => {
            let e = lower_expr(ctx, schema, inner, col_offset, scope, constraints)?;
            Ok(not_distinct_json(&e, &sq_expr::lit_bool(Some(false))))
        }
        Expr::IsNotTrue(inner) => {
            let e = lower_expr(ctx, schema, inner, col_offset, scope, constraints)?;
            Ok(sq_expr::not(not_distinct_json(
                &e,
                &sq_expr::lit_bool(Some(true)),
            )))
        }
        Expr::IsNotFalse(inner) => {
            let e = lower_expr(ctx, schema, inner, col_offset, scope, constraints)?;
            Ok(sq_expr::not(not_distinct_json(
                &e,
                &sq_expr::lit_bool(Some(false)),
            )))
        }
        Expr::Negative(inner) => {
            let inner_dt = inner.get_type(schema)?;
            let wire_ty = arrow_to_wire_ty(&inner_dt)?;
            let op_json = if is_signed_int_wire_ty(wire_ty) {
                json!({ "name": "negInt", "ty": wire_ty })
            } else if is_float_wire_ty(wire_ty) {
                json!({ "name": "negFloat", "ty": wire_ty })
            } else if matches!(inner_dt, DataType::Decimal128(38, s) if s >= 0) {
                json!({ "name": "negDec" })
            } else {
                return lower_opaque_expr(ctx, schema, expr, col_offset);
            };
            let arg = lower_expr(ctx, schema, inner, col_offset, scope, constraints)?;
            Ok(sq_expr::call(op_json, vec![arg]))
        }
        Expr::Case(case) => lower_case(ctx, schema, case, expr, col_offset, scope, constraints),
        Expr::Between(between) => {
            lower_between(ctx, schema, between, expr, col_offset, scope, constraints)
        }
        Expr::InList(in_list) => {
            lower_in_list(ctx, schema, in_list, expr, col_offset, scope, constraints)
        }
        Expr::Cast(cast) => {
            let src_dt = cast.expr.get_type(schema)?;
            let dst_dt = cast.field.data_type();
            if !is_cast_lowerable(&src_dt, dst_dt) {
                return lower_opaque_expr(ctx, schema, expr, col_offset);
            }
            let src_ty = arrow_to_wire_ty(&src_dt)?;
            let dst_ty = arrow_to_wire_ty(dst_dt)?;
            let arg = lower_expr(ctx, schema, &cast.expr, col_offset, scope, constraints)?;
            Ok(sq_expr::call(
                json!({ "name": "cast", "src": src_ty, "dst": dst_ty }),
                vec![arg],
            ))
        }
        Expr::TryCast(tc) => lower_try_cast_opaque(ctx, schema, tc, expr, col_offset),
        Expr::ScalarFunction(func) => {
            lower_scalar_function(ctx, schema, func, expr, col_offset, scope, constraints)
        }
        Expr::Exists(ex) => lower_exists(ctx, ex, scope, constraints),
        Expr::InSubquery(in_sub) => {
            lower_in_subquery(ctx, schema, in_sub, expr, col_offset, scope, constraints)
        }
        Expr::ScalarSubquery(sub) => {
            lower_scalar_subquery(ctx, schema, sub, expr, col_offset, scope, constraints)
        }
        Expr::SetComparison(sc) => {
            lower_set_comparison(ctx, schema, sc, expr, col_offset, scope, constraints)
        }
        // Unmodeled DataFusion 56 Expr variants (exhaustively listed so parser/DF upgrades
        // surface any new variant at compile time):
        // - `Like` / `SimilarTo`: pattern matching not yet in `DataFusion.Op`
        // - `AggregateFunction` / `WindowFunction` / `GroupingSet`: handled at plan level
        // - `ScalarVariable` / `Placeholder` / `Wildcard`: planner/session constructs
        // - `Unnest` / `HigherOrderFunction` / `Lambda` / `LambdaVariable`: nested/lambda exprs
        Expr::Like(_)
        | Expr::SimilarTo(_)
        | Expr::AggregateFunction(_)
        | Expr::WindowFunction(_)
        | Expr::GroupingSet(_)
        | Expr::ScalarVariable(_, _)
        | Expr::Placeholder(_)
        | Expr::Wildcard { .. }
        | Expr::Unnest(_)
        | Expr::HigherOrderFunction(_)
        | Expr::Lambda(_)
        | Expr::LambdaVariable(_) => lower_opaque_expr(ctx, schema, expr, col_offset),
    }
}

fn lower_exists(
    ctx: &mut TranslationContext,
    ex: &Exists,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let sub_plan = lower_plan_inner(ctx, ex.subquery.subquery.as_ref(), scope, constraints)?;
    let quant = json!({
        "quant": {
            "quant": "any",
            "plan": sub_plan.into_value(),
            "pred": sq_expr::lit_bool(Some(true)),
        }
    });
    if ex.negated {
        Ok(sq_expr::not(quant))
    } else {
        Ok(quant)
    }
}

fn lower_in_subquery(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    in_sub: &InSubquery,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let sub_schema = in_sub.subquery.subquery.schema();
    if sub_schema.fields().len() != 1 {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    let Some(sub_field) = sub_schema.fields().first() else {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    };
    let lhs_dt = in_sub.expr.get_type(schema)?;
    let _ = arrow_to_wire_ty(&lhs_dt)?;
    if lhs_dt != *sub_field.data_type() {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    if !expr_is_statically_error_free(&in_sub.expr, schema) {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    let lhs_json = lower_expr(ctx, schema, &in_sub.expr, col_offset, scope, constraints)?;
    let lhs_shifted = shift_ir_depth(&lhs_json, 0, 1);
    let sub_plan = lower_plan_inner(ctx, in_sub.subquery.subquery.as_ref(), scope, constraints)?;
    let pred = sq_expr::eq(lhs_shifted, sq_expr::var(0, 0));
    let quant = json!({
        "quant": {
            "quant": "any",
            "plan": sub_plan.into_value(),
            "pred": pred,
        }
    });
    if in_sub.negated {
        Ok(sq_expr::not(quant))
    } else {
        Ok(quant)
    }
}

fn lower_scalar_subquery(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    sub: &Subquery,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let sub_schema = sub.subquery.schema();
    if sub_schema.fields().len() != 1 {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    let sub_plan = lower_plan_inner(ctx, sub.subquery.as_ref(), scope, constraints)?;
    Ok(json!({
        "scalar": {
            "mode": "errorOnMany",
            "plan": sub_plan.into_value(),
        }
    }))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_set_comparison(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    sc: &SetComparison,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let sub_schema = sc.subquery.subquery.schema();
    if sub_schema.fields().len() != 1 {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    let Some(sub_field) = sub_schema.fields().first() else {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    };
    let lhs_dt = sc.expr.get_type(schema)?;
    let ty = arrow_to_wire_ty(&lhs_dt)?;
    if lhs_dt != *sub_field.data_type() {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    let op_name = match sc.op {
        Operator::Eq => None,
        Operator::NotEq => Some("ne"),
        Operator::Lt => Some("lt"),
        Operator::LtEq => Some("le"),
        Operator::Gt => Some("gt"),
        Operator::GtEq => Some("ge"),
        _ => return lower_opaque_expr(ctx, schema, full_expr, col_offset),
    };

    if !expr_is_statically_error_free(&sc.expr, schema) {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    let lhs_json = lower_expr(ctx, schema, &sc.expr, col_offset, scope, constraints)?;
    let lhs_shifted = shift_ir_depth(&lhs_json, 0, 1);
    let sub_plan = lower_plan_inner(ctx, sc.subquery.subquery.as_ref(), scope, constraints)?;
    let rhs = sq_expr::var(0, 0);
    let pred = match op_name {
        None => sq_expr::eq(lhs_shifted, rhs),
        Some(name) => sq_expr::call(json!({ "name": name, "ty": ty }), vec![lhs_shifted, rhs]),
    };
    let quant_str = match sc.quantifier {
        SetQuantifier::Any => "any",
        SetQuantifier::All => "all",
    };
    Ok(json!({
        "quant": {
            "quant": quant_str,
            "plan": sub_plan.into_value(),
            "pred": pred,
        }
    }))
}

#[allow(clippy::too_many_arguments)]
fn lower_expr_with_expected_null(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    expected_dt: &DataType,
    expected_wire_ty: &str,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Option<Value>, AdapterError> {
    if matches!(expr, Expr::Literal(ScalarValue::Null, _)) {
        return Ok(Some(lit_null_json(expected_wire_ty)));
    }
    if expr.get_type(schema)? != *expected_dt {
        return Ok(None);
    }
    Ok(Some(lower_expr(
        ctx,
        schema,
        expr,
        col_offset,
        scope,
        constraints,
    )?))
}

#[allow(clippy::too_many_lines)]
fn lower_case(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    case: &Case,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let out_dt = full_expr.get_type(schema)?;
    let out_ty = arrow_to_wire_ty(&out_dt)?;

    // Check that all THEN branches and ELSE branch match `out_dt` (or are untyped NULL).
    for (_, then_e) in &case.when_then_expr {
        if !matches!(then_e.as_ref(), Expr::Literal(ScalarValue::Null, _))
            && then_e.get_type(schema)? != out_dt
        {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
    }
    if let Some(else_e) = &case.else_expr
        && !matches!(else_e.as_ref(), Expr::Literal(ScalarValue::Null, _))
        && else_e.get_type(schema)? != out_dt
    {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    // Check base expression for simple `CASE base WHEN v THEN ...`.
    let base_info = if let Some(base) = &case.expr {
        if !expr_is_deterministic(base)
            || (case.when_then_expr.is_empty() && !expr_is_statically_error_free(base, schema))
        {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        let base_dt = base.get_type(schema)?;
        let base_ty = arrow_to_wire_ty(&base_dt)?;
        // DataFusion 56 DF-BUG-006: simple `CASE <float> WHEN ...` fails to normalize `-0.0`
        // to `+0.0` (in both `WithExpression` and `WithExprScalarLookupTable`), disagreeing with
        // searched `CASE WHEN <float> = ...`. Keep float simple CASE as `opaqueOp`.
        if is_float_wire_ty(base_ty) {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        for (when_e, _) in &case.when_then_expr {
            if !matches!(when_e.as_ref(), Expr::Literal(ScalarValue::Null, _))
                && when_e.get_type(schema)? != base_dt
            {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
        }
        if expr_node_count(base).saturating_mul(case.when_then_expr.len()) > MAX_EXPANDED_EXPR_NODES
        {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        Some((
            lower_expr(ctx, schema, base, col_offset, scope, constraints)?,
            base_dt,
            base_ty,
        ))
    } else {
        for (when_e, _) in &case.when_then_expr {
            if !matches!(when_e.as_ref(), Expr::Literal(ScalarValue::Null, _))
                && when_e.get_type(schema)? != DataType::Boolean
            {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
        }
        None
    };

    let mut acc = match &case.else_expr {
        Some(else_e) => {
            let Some(v) = lower_expr_with_expected_null(
                ctx,
                schema,
                else_e,
                &out_dt,
                out_ty,
                col_offset,
                scope,
                constraints,
            )?
            else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            v
        }
        None => lit_null_json(out_ty),
    };

    for (when_e, then_e) in case.when_then_expr.iter().rev() {
        let cond = if let Some((base_json, base_dt, base_ty)) = &base_info {
            let Some(w) = lower_expr_with_expected_null(
                ctx,
                schema,
                when_e,
                base_dt,
                base_ty,
                col_offset,
                scope,
                constraints,
            )?
            else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            sq_expr::eq(base_json.clone(), w)
        } else {
            let Some(c) = lower_expr_with_expected_null(
                ctx,
                schema,
                when_e,
                &DataType::Boolean,
                "bool",
                col_offset,
                scope,
                constraints,
            )?
            else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            c
        };
        let Some(then_json) = lower_expr_with_expected_null(
            ctx,
            schema,
            then_e,
            &out_dt,
            out_ty,
            col_offset,
            scope,
            constraints,
        )?
        else {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        };
        acc = ite_json(&cond, &then_json, &acc);
    }

    Ok(acc)
}

fn lower_between(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    between: &Between,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    if !expr_is_deterministic(&between.expr)
        || expr_node_count(&between.expr).saturating_mul(2) > MAX_EXPANDED_EXPR_NODES
    {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    let e_dt = between.expr.get_type(schema)?;
    let l_dt = between.low.get_type(schema)?;
    let h_dt = between.high.get_type(schema)?;
    let ty = arrow_to_wire_ty(&e_dt)?;
    if e_dt != l_dt || e_dt != h_dt {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    let x = lower_expr(ctx, schema, &between.expr, col_offset, scope, constraints)?;
    let lo = lower_expr(ctx, schema, &between.low, col_offset, scope, constraints)?;
    let hi = lower_expr(ctx, schema, &between.high, col_offset, scope, constraints)?;

    let ge_expr = sq_expr::call(json!({ "name": "ge", "ty": ty }), vec![x.clone(), lo]);
    let le_expr = sq_expr::call(json!({ "name": "le", "ty": ty }), vec![x, hi]);
    let in_range = sq_expr::and(ge_expr, le_expr);
    if between.negated {
        Ok(sq_expr::not(in_range))
    } else {
        Ok(in_range)
    }
}

fn lower_in_list(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    in_list: &InList,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let e_dt = in_list.expr.get_type(schema)?;
    let _ = arrow_to_wire_ty(&e_dt)?;

    if in_list.list.is_empty() {
        if expr_is_statically_error_free(&in_list.expr, schema) {
            return Ok(sq_expr::lit_bool(Some(in_list.negated)));
        }
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    if in_list.list.len() > 1
        && (!expr_is_deterministic(&in_list.expr)
            || expr_node_count(&in_list.expr).saturating_mul(in_list.list.len())
                > MAX_EXPANDED_EXPR_NODES)
    {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    for item in &in_list.list {
        if item.get_type(schema)? != e_dt {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
    }

    let x = lower_expr(ctx, schema, &in_list.expr, col_offset, scope, constraints)?;
    let mut disjuncts = Vec::with_capacity(in_list.list.len());
    for item in &in_list.list {
        let item_json = lower_expr(ctx, schema, item, col_offset, scope, constraints)?;
        disjuncts.push(sq_expr::eq(x.clone(), item_json));
    }
    let first = disjuncts.remove(0);
    let pred = disjuncts.into_iter().fold(first, sq_expr::or);
    if in_list.negated {
        Ok(sq_expr::not(pred))
    } else {
        Ok(pred)
    }
}

#[allow(clippy::too_many_lines)]
fn lower_scalar_function(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    func: &ScalarFunction,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    if !matches!(func.func.signature().volatility, Volatility::Immutable) {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    match func.func.name() {
        "coalesce" => lower_coalesce_fn(
            ctx,
            schema,
            &func.args,
            full_expr,
            col_offset,
            scope,
            constraints,
        ),
        "nvl" | "ifnull" if func.args.len() == 2 => lower_coalesce_fn(
            ctx,
            schema,
            &func.args,
            full_expr,
            col_offset,
            scope,
            constraints,
        ),
        "nvl2" if func.args.len() == 3 => {
            let Some([cond_arg, not_null_arg, null_arg]) = func.args.get(0..3) else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            // DataFusion evaluates `ScalarUDF` arguments eagerly before dispatch, whereas
            // `sqlemma`'s `ite` is lazy. Only lower `nvl2` when both result arguments are
            // statically error-free.
            if !expr_is_statically_error_free(not_null_arg, schema)
                || !expr_is_statically_error_free(null_arg, schema)
            {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let out_dt = full_expr.get_type(schema)?;
            let out_ty = arrow_to_wire_ty(&out_dt)?;
            let _ = arrow_to_wire_ty(&cond_arg.get_type(schema)?)?;
            let Some(nn) = lower_expr_with_expected_null(
                ctx,
                schema,
                not_null_arg,
                &out_dt,
                out_ty,
                col_offset,
                scope,
                constraints,
            )?
            else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            let Some(nl) = lower_expr_with_expected_null(
                ctx,
                schema,
                null_arg,
                &out_dt,
                out_ty,
                col_offset,
                scope,
                constraints,
            )?
            else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            let c = lower_expr(ctx, schema, cond_arg, col_offset, scope, constraints)?;
            Ok(ite_json(&sq_expr::is_null(c), &nl, &nn))
        }
        "nullif" if func.args.len() == 2 => {
            let Some([a, b]) = func.args.get(0..2) else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            if !expr_is_deterministic(a) {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let a_dt = a.get_type(schema)?;
            let b_dt = b.get_type(schema)?;
            let out_dt = full_expr.get_type(schema)?;
            let out_ty = arrow_to_wire_ty(&out_dt)?;
            // DataFusion 56's `nullif` does not normalize `-0.0 = +0.0` on floats
            // (`NULLIF(-0.0, 0.0)` returns `-0.0` rather than `NULL`), unlike `=` / `eq`.
            if a_dt != b_dt || a_dt != out_dt || is_float_wire_ty(out_ty) {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let a_json = lower_expr(ctx, schema, a, col_offset, scope, constraints)?;
            let b_json = lower_expr(ctx, schema, b, col_offset, scope, constraints)?;
            Ok(ite_json(
                &sq_expr::eq(a_json.clone(), b_json),
                &lit_null_json(out_ty),
                &a_json,
            ))
        }
        "abs" if func.args.len() == 1 => {
            let Some(arg_expr) = func.args.first() else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            let arg_dt = arg_expr.get_type(schema)?;
            let out_dt = full_expr.get_type(schema)?;
            if arg_dt != out_dt {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let wire_ty = arrow_to_wire_ty(&arg_dt)?;
            let op_json = if is_signed_int_wire_ty(wire_ty) {
                json!({ "name": "absInt", "ty": wire_ty })
            } else if is_float_wire_ty(wire_ty) {
                json!({ "name": "absFloat", "ty": wire_ty })
            } else if matches!(arg_dt, DataType::Decimal128(38, s) if s >= 0) {
                json!({ "name": "absDec" })
            } else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            let arg = lower_expr(ctx, schema, arg_expr, col_offset, scope, constraints)?;
            Ok(sq_expr::call(op_json, vec![arg]))
        }
        // DataFusion 56's `upper`/`lower` perform full Unicode case mapping
        // (`str::to_uppercase`/`str::to_lowercase`), whereas `DataFusion.Op.upper`/`lower`
        // are ASCII-only. Lower as an `opaqueOp` carrying `error_free`/`strict`/`deterministic`
        // flags so Unicode semantics are preserved while structural rewrites still fire.
        "upper" | "lower" if func.args.len() == 1 => {
            let Some(arg_expr) = func.args.first() else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            let arg_dt = arg_expr.get_type(schema)?;
            let out_dt = full_expr.get_type(schema)?;
            if arrow_to_wire_ty(&arg_dt)? != "utf8" || arrow_to_wire_ty(&out_dt)? != "utf8" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let op_name = if func.func.name() == "upper" {
                "df.upper"
            } else {
                "df.lower"
            };
            let error_free = expr_is_statically_error_free(arg_expr, schema);
            let strict = expr_is_strict_in_cols(arg_expr);
            let deterministic = expr_is_deterministic(arg_expr);
            lower_opaque_expr_with_flags(
                ctx,
                schema,
                full_expr,
                col_offset,
                op_name,
                error_free,
                strict,
                deterministic,
            )
        }
        _ => lower_opaque_expr(ctx, schema, full_expr, col_offset),
    }
}

fn lower_coalesce_fn(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    args: &[Expr],
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    if args.is_empty() {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    // DataFusion evaluates `coalesce`/`nvl`/`ifnull` as an eager `ScalarUDF`, whereas
    // `sqlemma`'s `Expr.coalesce` is lazy. Only lower when every non-first argument is
    // statically error-free so eager errors cannot be hidden or dropped.
    if args
        .iter()
        .skip(1)
        .any(|arg| !expr_is_statically_error_free(arg, schema))
    {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }
    let out_dt = full_expr.get_type(schema)?;
    let out_ty = arrow_to_wire_ty(&out_dt)?;
    let mut lowered = Vec::with_capacity(args.len());
    for arg in args {
        let Some(v) = lower_expr_with_expected_null(
            ctx,
            schema,
            arg,
            &out_dt,
            out_ty,
            col_offset,
            scope,
            constraints,
        )?
        else {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        };
        lowered.push(v);
    }
    let Some(mut acc) = lowered.pop() else {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    };
    while let Some(prev) = lowered.pop() {
        acc = coalesce_json(&prev, &acc);
    }
    Ok(acc)
}

/// Conservative check that `expr` is strict in every column reference it contains (if any
/// referenced column evaluates to `NULL`, `expr` evaluates to `NULL`).
///
/// Ceiling: handles bare columns and unary NULL-preserving wrappers (`Alias`, `Cast`, `TryCast`,
/// `Negative`), returning `false` for compound expressions such as `COALESCE`, `CASE`, or UDFs.
/// Upgrade path: extend to strict binary arithmetic/comparison operators whose operands are all
/// strict in their columns.
#[allow(clippy::wildcard_enum_match_arm)]
fn expr_is_strict_in_cols(expr: &Expr) -> bool {
    match expr {
        Expr::Column(_) => true,
        Expr::Alias(a) => expr_is_strict_in_cols(&a.expr),
        Expr::Cast(c) => expr_is_strict_in_cols(&c.expr),
        Expr::TryCast(tc) => expr_is_strict_in_cols(&tc.expr),
        Expr::Negative(inner) => expr_is_strict_in_cols(inner),
        _ => false,
    }
}

fn lower_try_cast_opaque(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    tc: &TryCast,
    full_expr: &Expr,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    let error_free = expr_is_statically_error_free(&tc.expr, schema);
    let strict = expr_is_strict_in_cols(&tc.expr);
    let deterministic = expr_is_deterministic(&tc.expr);
    lower_opaque_expr_with_flags(
        ctx,
        schema,
        full_expr,
        col_offset,
        "df.TryCast",
        error_free,
        strict,
        deterministic,
    )
}

#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn lower_scalar(scalar: &ScalarValue) -> Result<Option<Value>, AdapterError> {
    let lit = |ty: &str, value: Value| json!({ "lit": { "ty": ty, "value": value } });
    let res = match scalar {
        ScalarValue::Boolean(v) => Some(lit("bool", json!(v))),
        ScalarValue::Int8(v) => Some(lit("int8", json!(v))),
        ScalarValue::Int16(v) => Some(lit("int16", json!(v))),
        ScalarValue::Int32(v) => Some(lit("int32", json!(v))),
        ScalarValue::Int64(v) => Some(lit("int64", json!(v))),
        ScalarValue::UInt8(v) => Some(lit("uint8", json!(v))),
        ScalarValue::UInt16(v) => Some(lit("uint16", json!(v))),
        ScalarValue::UInt32(v) => Some(lit("uint32", json!(v))),
        ScalarValue::UInt64(v) => Some(lit("uint64", json!(v))),
        ScalarValue::Float32(v) => Some(lit("float32", json!(v.map(f32::to_bits)))),
        ScalarValue::Float64(v) => Some(lit("float64", json!(v.map(f64::to_bits)))),
        ScalarValue::Utf8(v) => Some(lit("utf8", json!(v))),
        ScalarValue::Decimal128(v, prec, scale) => {
            if *prec != 38 || *scale < 0 {
                None
            } else {
                let scale_u = u32::try_from(*scale).ok();
                match (v, scale_u) {
                    (None, Some(0)) => Some(lit("decimal128", Value::Null)),
                    (Some(coeff), Some(s)) if coeff.unsigned_abs() < 10_u128.pow(38) => {
                        Some(lit("decimal128", json!({ "coeff": coeff, "scale": s })))
                    }
                    _ => None,
                }
            }
        }
        ScalarValue::Date32(v) => Some(lit("date32", json!(v))),
        ScalarValue::TimestampNanosecond(v, None) => Some(lit("timestamp", json!(v))),
        other => {
            let _ = arrow_to_wire_ty(&other.data_type())?;
            None
        }
    };
    Ok(res)
}

#[allow(clippy::wildcard_enum_match_arm, clippy::too_many_lines)]
fn lower_binary_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    full_expr: &Expr,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let l_dt = bin.left.get_type(schema)?;
    let r_dt = bin.right.get_type(schema)?;
    let l_ty = arrow_to_wire_ty(&l_dt)?;
    let _r_ty = arrow_to_wire_ty(&r_dt)?;

    if l_dt != r_dt {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    match bin.op {
        Operator::And => {
            if l_ty != "bool" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(sq_expr::and(l, r))
        }
        Operator::Or => {
            if l_ty != "bool" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(sq_expr::or(l, r))
        }
        Operator::Eq => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(sq_expr::eq(l, r))
        }
        Operator::IsNotDistinctFrom => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(not_distinct_json(&l, &r))
        }
        Operator::IsDistinctFrom => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(sq_expr::not(not_distinct_json(&l, &r)))
        }
        Operator::NotEq => {
            lower_typed_bin_call(ctx, schema, bin, "ne", l_ty, col_offset, scope, constraints)
        }
        Operator::Lt => {
            lower_typed_bin_call(ctx, schema, bin, "lt", l_ty, col_offset, scope, constraints)
        }
        Operator::LtEq => {
            lower_typed_bin_call(ctx, schema, bin, "le", l_ty, col_offset, scope, constraints)
        }
        Operator::Gt => {
            lower_typed_bin_call(ctx, schema, bin, "gt", l_ty, col_offset, scope, constraints)
        }
        Operator::GtEq => {
            lower_typed_bin_call(ctx, schema, bin, "ge", l_ty, col_offset, scope, constraints)
        }
        Operator::Plus => lower_arith_bin_call(
            ctx,
            schema,
            bin,
            full_expr,
            l_ty,
            "addInt",
            "addFloat",
            "addDec",
            col_offset,
            scope,
            constraints,
        ),
        Operator::Minus => lower_arith_bin_call(
            ctx,
            schema,
            bin,
            full_expr,
            l_ty,
            "subInt",
            "subFloat",
            "subDec",
            col_offset,
            scope,
            constraints,
        ),
        Operator::Multiply => lower_arith_bin_call(
            ctx,
            schema,
            bin,
            full_expr,
            l_ty,
            "mulInt",
            "mulFloat",
            "mulDec",
            col_offset,
            scope,
            constraints,
        ),
        Operator::Divide => lower_arith_bin_call(
            ctx,
            schema,
            bin,
            full_expr,
            l_ty,
            "divInt",
            "divFloat",
            "divDec",
            col_offset,
            scope,
            constraints,
        ),
        Operator::Modulo => lower_arith_bin_call(
            ctx,
            schema,
            bin,
            full_expr,
            l_ty,
            "modInt",
            "modFloat",
            "modDec",
            col_offset,
            scope,
            constraints,
        ),
        Operator::StringConcat => {
            if l_ty != "utf8" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
            Ok(sq_expr::call(json!({ "name": "concat" }), vec![l, r]))
        }
        _ => lower_opaque_expr(ctx, schema, full_expr, col_offset),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_typed_bin_call(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    op_name: &str,
    ty: &str,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
    let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
    Ok(sq_expr::call(
        json!({ "name": op_name, "ty": ty }),
        vec![l, r],
    ))
}

#[allow(clippy::too_many_arguments)]
fn lower_arith_bin_call(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    full_expr: &Expr,
    ty: &str,
    int_op: &str,
    float_op: &str,
    dec_op: &str,
    col_offset: usize,
    scope: &mut LoweringScope,
    constraints: &mut Vec<Constraint>,
) -> Result<Value, AdapterError> {
    let op_json = if is_int_wire_ty(ty) {
        json!({ "name": int_op, "ty": ty })
    } else if is_float_wire_ty(ty) {
        json!({ "name": float_op, "ty": ty })
    } else if ty == "decimal128" {
        // `DataFusion.Decimal128` models precision-38 non-negative-scale arithmetic and does not
        // model Arrow's precision/scale-dependent `divDec` result scale. Keep `divDec`, `p < 38`,
        // negative scales, and mismatched output precision/scale as `opaqueOp`.
        if dec_op == "divDec" {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        let DataType::Decimal128(38, s) = bin.left.get_type(schema)? else {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        };
        if s < 0 {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        let out_dt = full_expr.get_type(schema)?;
        let expected_scale = if dec_op == "mulDec" {
            let Some(doubled) = s.checked_mul(2) else {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            };
            if doubled > 38 {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            doubled
        } else {
            s
        };
        if out_dt != DataType::Decimal128(38, expected_scale) {
            return lower_opaque_expr(ctx, schema, full_expr, col_offset);
        }
        json!({ "name": dec_op })
    } else {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    };
    let l = lower_expr(ctx, schema, &bin.left, col_offset, scope, constraints)?;
    let r = lower_expr(ctx, schema, &bin.right, col_offset, scope, constraints)?;
    Ok(sq_expr::call(op_json, vec![l, r]))
}

#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn expr_is_deterministic(expr: &Expr) -> bool {
    let mut det = true;
    let _ = expr.apply(|node| {
        match node {
            Expr::ScalarFunction(func) => {
                if !matches!(func.func.signature().volatility, Volatility::Immutable) {
                    det = false;
                }
            }
            Expr::ScalarSubquery(_)
            | Expr::InSubquery(_)
            | Expr::Exists(_)
            | Expr::SetComparison(_)
            | Expr::OuterReferenceColumn(_, _) => {
                det = false;
            }
            _ => {}
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    det
}

const MAX_EXPANDED_EXPR_NODES: usize = 64;

fn expr_node_count(expr: &Expr) -> usize {
    let mut count = 0_usize;
    let _ = expr.apply(|_| {
        count = count.saturating_add(1);
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    count
}

#[allow(clippy::wildcard_enum_match_arm)]
fn check_no_cte_refs_in_plan(
    plan: &datafusion::logical_expr::LogicalPlan,
) -> Result<(), AdapterError> {
    use datafusion::catalog::cte_worktable::CteWorkTable;
    use datafusion::common::tree_node::{TreeNode, TreeNodeRecursion};
    use datafusion::datasource::source_as_provider;
    use datafusion::logical_expr::{LogicalPlan, MaterializedCtePlan};

    let mut err: Option<AdapterError> = None;
    let _ = plan.apply(|node| {
        if err.is_some() {
            return Ok(TreeNodeRecursion::Stop);
        }
        match node {
            LogicalPlan::MaterializedCte(MaterializedCtePlan::Scan(scan)) => {
                err = Some(AdapterError::UnsupportedExpr(format!(
                    "CTE scan `{}` inside opaque subquery",
                    scan.name
                )));
                Ok(TreeNodeRecursion::Stop)
            }
            LogicalPlan::TableScan(scan)
                if source_as_provider(&scan.source).is_ok_and(|p| {
                    (p.as_ref() as &dyn std::any::Any)
                        .downcast_ref::<CteWorkTable>()
                        .is_some()
                }) =>
            {
                err = Some(AdapterError::UnsupportedExpr(format!(
                    "recursive CTE worktable `{}` inside opaque subquery",
                    scan.table_name
                )));
                Ok(TreeNodeRecursion::Stop)
            }
            _ => Ok(TreeNodeRecursion::Continue),
        }
    });
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn check_no_correlated_expr(expr: &Expr) -> Result<(), AdapterError> {
    let mut err: Option<AdapterError> = None;
    let _ = expr.apply(|node| {
        if err.is_some() {
            return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
        }
        match node {
            Expr::OuterReferenceColumn(_, col) => {
                err = Some(AdapterError::UnsupportedExpr(format!(
                    "correlated outer reference `{col}`"
                )));
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
            }
            Expr::ScalarSubquery(sub) => {
                if !sub.outer_ref_columns.is_empty() {
                    err = Some(AdapterError::UnsupportedExpr(
                        "correlated scalar subquery".to_owned(),
                    ));
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                if let Err(e) = check_no_cte_refs_in_plan(sub.subquery.as_ref()) {
                    err = Some(e);
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
            }
            Expr::InSubquery(sub) => {
                if !sub.subquery.outer_ref_columns.is_empty() {
                    err = Some(AdapterError::UnsupportedExpr(
                        "correlated IN subquery".to_owned(),
                    ));
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                if let Err(e) = check_no_cte_refs_in_plan(sub.subquery.subquery.as_ref()) {
                    err = Some(e);
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
            }
            Expr::Exists(ex) => {
                if !ex.subquery.outer_ref_columns.is_empty() {
                    err = Some(AdapterError::UnsupportedExpr(
                        "correlated EXISTS subquery".to_owned(),
                    ));
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                if let Err(e) = check_no_cte_refs_in_plan(ex.subquery.subquery.as_ref()) {
                    err = Some(e);
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
            }
            Expr::SetComparison(sc) => {
                if !sc.subquery.outer_ref_columns.is_empty() {
                    err = Some(AdapterError::UnsupportedExpr(
                        "correlated set comparison subquery".to_owned(),
                    ));
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                if let Err(e) = check_no_cte_refs_in_plan(sc.subquery.subquery.as_ref()) {
                    err = Some(e);
                    return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
                }
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
            }
            _ => Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue),
        }
    });
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_opaque_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    let name = match expr {
        Expr::ScalarFunction(func) => format!("df.udf.{}", func.func.name()),
        Expr::Case(_) => "df.Case".to_owned(),
        Expr::InList(_) => "df.InList".to_owned(),
        Expr::Between(_) => "df.Between".to_owned(),
        Expr::Like(_) => "df.Like".to_owned(),
        Expr::SimilarTo(_) => "df.SimilarTo".to_owned(),
        Expr::TryCast(_) => "df.TryCast".to_owned(),
        _ => "df.Expr".to_owned(),
    };
    let deterministic = expr_is_deterministic(expr);
    lower_opaque_expr_with_flags(
        ctx,
        schema,
        expr,
        col_offset,
        &name,
        false,
        false,
        deterministic,
    )
}

#[allow(clippy::too_many_arguments, clippy::wildcard_enum_match_arm)]
fn lower_opaque_expr_with_flags(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    col_offset: usize,
    name: &str,
    error_free: bool,
    strict: bool,
    deterministic: bool,
) -> Result<Value, AdapterError> {
    check_no_correlated_expr(expr)?;
    let ret_dt = expr.get_type(schema)?;
    let ret_ty = arrow_to_wire_ty(&ret_dt)?.to_owned();

    let mut col_to_pos: HashMap<usize, usize> = HashMap::new();
    let mut arg_types: Vec<String> = Vec::new();
    let mut args: Vec<Value> = Vec::new();
    let mut first_err: Option<AdapterError> = None;

    let transformed = expr.clone().transform_up(|node| match node {
        Expr::Column(col) => {
            let idx = match schema.index_of_column(&col) {
                Ok(i) => i,
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(AdapterError::DataFusion(e));
                    }
                    return Ok(Transformed::no(Expr::Column(col)));
                }
            };
            let pos = if let Some(&existing) = col_to_pos.get(&idx) {
                existing
            } else {
                let Some(field) = schema.fields().get(idx) else {
                    if first_err.is_none() {
                        first_err = Some(AdapterError::SchemaMismatch(format!(
                            "column index {idx} out of bounds"
                        )));
                    }
                    return Ok(Transformed::no(Expr::Column(col)));
                };
                let wire_ty = match arrow_to_wire_ty(field.data_type()) {
                    Ok(t) => t.to_owned(),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                        return Ok(Transformed::no(Expr::Column(col)));
                    }
                };
                let p = args.len();
                col_to_pos.insert(idx, p);
                arg_types.push(wire_ty);
                args.push(sq_expr::var(0, col_offset + idx));
                p
            };
            let placeholder = Column::new_unqualified(format!("{PLACEHOLDER_PREFIX}{pos}"));
            Ok(Transformed::yes(Expr::Column(placeholder)))
        }
        other => Ok(Transformed::no(other)),
    })?;

    if let Some(err) = first_err {
        return Err(err);
    }

    let template = transformed.data;
    let dedup_key =
        format!("{name}|{template:?}|{arg_types:?}|{ret_ty}|{error_free}|{strict}|{deterministic}");
    let id = ctx.register_opaque_expr(dedup_key, template);

    let desc = OpaqueOpDesc {
        name: name.to_owned(),
        payload: id.to_string(),
        args: arg_types,
        ret: ret_ty,
        error_free,
        strict,
        deterministic,
    };
    Ok(sq_expr::opaque_op(&desc, args))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn is_error_free_cast(src: &DataType, dst: &DataType) -> bool {
    if src == dst {
        return true;
    }
    matches!(
        (src, dst),
        (
            DataType::Int8,
            DataType::Int16 | DataType::Int32 | DataType::Int64
        ) | (DataType::Int16, DataType::Int32 | DataType::Int64)
            | (DataType::Int32, DataType::Int64)
            | (
                DataType::UInt8,
                DataType::UInt16
                    | DataType::UInt32
                    | DataType::UInt64
                    | DataType::Int16
                    | DataType::Int32
                    | DataType::Int64
            )
            | (
                DataType::UInt16,
                DataType::UInt32 | DataType::UInt64 | DataType::Int32 | DataType::Int64
            )
            | (DataType::UInt32, DataType::UInt64 | DataType::Int64)
            | (DataType::Float32, DataType::Float64)
            | (
                DataType::Int8
                    | DataType::Int16
                    | DataType::Int32
                    | DataType::Int64
                    | DataType::UInt8
                    | DataType::UInt16
                    | DataType::UInt32
                    | DataType::UInt64,
                DataType::Float32 | DataType::Float64
            )
    )
}

/// Conservative static check that `expr` cannot raise a runtime error on any input row.
///
/// Mirrors `filterMerge_sound`'s side condition: used when coalescing stacked `Filter`
/// nodes during reconstruction and when lowering empty `InList` / `TryCast`.
#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn expr_is_statically_error_free(expr: &Expr, schema: &DFSchema) -> bool {
    match expr {
        Expr::Column(_) | Expr::OuterReferenceColumn(_, _) | Expr::Literal(_, _) => true,
        Expr::Alias(a) => expr_is_statically_error_free(&a.expr, schema),
        Expr::Not(e)
        | Expr::IsNull(e)
        | Expr::IsNotNull(e)
        | Expr::IsTrue(e)
        | Expr::IsFalse(e)
        | Expr::IsUnknown(e)
        | Expr::IsNotTrue(e)
        | Expr::IsNotFalse(e)
        | Expr::IsNotUnknown(e) => expr_is_statically_error_free(e, schema),
        Expr::BinaryExpr(bin) => {
            let op_ok = match bin.op {
                Operator::And
                | Operator::Or
                | Operator::Eq
                | Operator::NotEq
                | Operator::Lt
                | Operator::LtEq
                | Operator::Gt
                | Operator::GtEq
                | Operator::IsDistinctFrom
                | Operator::IsNotDistinctFrom => true,
                // IEEE-754 floating-point arithmetic is non-trapping in Arrow/DataFusion
                // (produces Inf/NaN rather than runtime errors). Integer arithmetic stays
                // conservatively false to remain sound under `fail_on_overflow = true`.
                Operator::Plus
                | Operator::Minus
                | Operator::Multiply
                | Operator::Divide
                | Operator::Modulo => {
                    matches!(
                        (bin.left.get_type(schema), bin.right.get_type(schema)),
                        (
                            Ok(DataType::Float32 | DataType::Float64),
                            Ok(DataType::Float32 | DataType::Float64)
                        )
                    )
                }
                _ => false,
            };
            op_ok
                && expr_is_statically_error_free(&bin.left, schema)
                && expr_is_statically_error_free(&bin.right, schema)
        }
        Expr::Between(b) => {
            expr_is_statically_error_free(&b.expr, schema)
                && expr_is_statically_error_free(&b.low, schema)
                && expr_is_statically_error_free(&b.high, schema)
        }
        Expr::InList(in_list) => {
            expr_is_statically_error_free(&in_list.expr, schema)
                && in_list
                    .list
                    .iter()
                    .all(|e| expr_is_statically_error_free(e, schema))
        }
        Expr::Cast(cast) => {
            expr_is_statically_error_free(&cast.expr, schema)
                && cast
                    .expr
                    .get_type(schema)
                    .is_ok_and(|src_dt| is_error_free_cast(&src_dt, cast.field.data_type()))
        }
        Expr::TryCast(tc) => expr_is_statically_error_free(&tc.expr, schema),
        _ => false,
    }
}
