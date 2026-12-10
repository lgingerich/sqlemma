//! Scalar expressions: `sqlparser` expressions to positional [`RawExpr`]s.

use std::rc::Rc;

use sqlparser::ast::{
    BinaryOperator, CaseWhen, CastKind, DateTimeField, DuplicateTreatment, Expr, Function,
    FunctionArg, FunctionArgExpr, FunctionArgumentClause, FunctionArguments, InTarget, Interval,
    ObjectNamePart, Query, TypedString, UnaryOperator, Value, WindowType,
};

use super::agg::{
    AggBuilder, AggKind, classify_aggregate, is_aggregate_call, is_grouping_call, outer_aggregate,
};
use super::query;
use super::scope::Scope;
use super::types::column_type;
use super::win::{WinBuilder, translate_window_call};
use super::{Catalog, Name, Result, fail, ident_name, refuse, unsupported};
use crate::raw::{IntervalParts, Literal, Operator, Quant, RawExpr, RawPlan, ScalarMode, TypeName};
use crate::util::variant_name;

/// Translation context for scalar expressions: optional [`AggBuilder`] (post-aggregation clauses),
/// optional [`WinBuilder`] (`SELECT` / `ORDER BY` where window functions are allowed), and
/// `SELECT` output aliases `(name, expr)` for fallback resolution of unqualified identifiers
/// inside compound `ORDER BY` expressions (empty outside `ORDER BY`).
pub(crate) struct ExprCtx<'a> {
    pub(crate) agg: Option<&'a mut AggBuilder>,
    pub(crate) win: Option<&'a mut WinBuilder>,
    pub(crate) order_aliases: &'a [(Option<Name>, RawExpr)],
}

/// PostgreSQL niladic SQL-value / session functions that parse as bare identifiers
/// (PG manual §9.26).
const NILADIC_SESSION_FUNCTIONS: &[&str] = &[
    "current_schema",
    "current_user",
    "session_user",
    "current_catalog",
    "current_role",
    "user",
];

/// Resolve an unqualified identifier `name` against `SELECT` output aliases (used as a fallback in
/// compound `ORDER BY` expressions when `name` is not in `FROM`). Returns `Ok(None)` if no alias
/// matches, `Ok(Some(expr))` if all matching aliases compute the same expression, and `Err(fail)`
/// if ambiguous.
fn resolve_order_alias(aliases: &[(Option<Name>, RawExpr)], name: &str) -> Result<Option<RawExpr>> {
    let mut matched: Option<&RawExpr> = None;
    for (alias, raw) in aliases {
        if alias.as_deref() == Some(name) {
            if let Some(prev) = matched {
                if prev != raw {
                    return fail(format!("ambiguous output column {name}"));
                }
            } else {
                matched = Some(raw);
            }
        }
    }
    Ok(matched.cloned())
}

/// Whether `e` contains any non-window aggregate function call (without descending into
/// subqueries).
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive match over sqlparser::ast::Expr"
)]
pub(crate) fn contains_aggregate(e: &Expr) -> bool {
    match e {
        Expr::Function(f) => {
            if is_aggregate_call(f) || is_grouping_call(f) {
                return true;
            }
            let in_args = match &f.args {
                FunctionArguments::List(list) => {
                    list.args.iter().any(|a| {
                        let arg_expr = match a {
                            FunctionArg::Unnamed(ae)
                            | FunctionArg::Named { arg: ae, .. }
                            | FunctionArg::ExprNamed { arg: ae, .. } => ae,
                        };
                        match arg_expr {
                            FunctionArgExpr::Expr(x) => contains_aggregate(x),
                            FunctionArgExpr::Wildcard
                            | FunctionArgExpr::QualifiedWildcard(_)
                            | FunctionArgExpr::WildcardWithOptions(_) => false,
                        }
                    }) || list.clauses.iter().any(|c| match c {
                        FunctionArgumentClause::OrderBy(items) => {
                            items.iter().any(|i| contains_aggregate(&i.expr))
                        }
                        FunctionArgumentClause::IgnoreOrRespectNulls(_)
                        | FunctionArgumentClause::Where(_)
                        | FunctionArgumentClause::Limit(_)
                        | FunctionArgumentClause::OnOverflow(_)
                        | FunctionArgumentClause::Having(_)
                        | FunctionArgumentClause::Separator(_)
                        | FunctionArgumentClause::JsonNullClause(_)
                        | FunctionArgumentClause::JsonReturningClause(_) => false,
                    })
                }
                FunctionArguments::None | FunctionArguments::Subquery(_) => false,
            };
            let in_over = match &f.over {
                Some(WindowType::WindowSpec(spec)) => {
                    spec.partition_by.iter().any(contains_aggregate)
                        || spec.order_by.iter().any(|o| contains_aggregate(&o.expr))
                }
                Some(WindowType::NamedWindow(_)) | None => false,
            };
            in_args || in_over || f.filter.as_deref().is_some_and(contains_aggregate)
        }
        Expr::Nested(a)
        | Expr::IsNull(a)
        | Expr::IsNotNull(a)
        | Expr::UnaryOp { expr: a, .. }
        | Expr::Cast { expr: a, .. }
        | Expr::Extract { expr: a, .. } => contains_aggregate(a),
        Expr::Interval(iv) => contains_aggregate(&iv.value),
        Expr::IsNotDistinctFrom(a, b)
        | Expr::IsDistinctFrom(a, b)
        | Expr::BinaryOp {
            left: a, right: b, ..
        } => contains_aggregate(a) || contains_aggregate(b),
        // The subquery's own aggregates are its own.
        Expr::AnyOp { left, .. } | Expr::AllOp { left, .. } => contains_aggregate(left),
        Expr::Between {
            expr: a, low, high, ..
        } => contains_aggregate(a) || contains_aggregate(low) || contains_aggregate(high),
        Expr::In {
            expr: a, target, ..
        } => {
            contains_aggregate(a)
                || matches!(target, InTarget::List(list) if list.iter().any(contains_aggregate))
        }
        Expr::Case {
            operand,
            conditions,
            else_result,
            ..
        } => {
            operand.as_deref().is_some_and(contains_aggregate)
                || conditions
                    .iter()
                    .any(|w| contains_aggregate(&w.condition) || contains_aggregate(&w.result))
                || else_result.as_deref().is_some_and(contains_aggregate)
        }
        Expr::Like {
            expr: a,
            pattern,
            escape_char,
            ..
        } => {
            contains_aggregate(a)
                || contains_aggregate(pattern)
                || escape_char.as_deref().is_some_and(contains_aggregate)
        }
        Expr::Substring {
            expr: a,
            substring_from,
            substring_for,
            ..
        } => {
            contains_aggregate(a)
                || substring_from.as_deref().is_some_and(contains_aggregate)
                || substring_for.as_deref().is_some_and(contains_aggregate)
        }
        Expr::Identifier(_)
        | Expr::CompoundIdentifier(_)
        | Expr::CompoundFieldAccess { .. }
        | Expr::JsonAccess { .. }
        | Expr::IsFalse(_)
        | Expr::IsNotFalse(_)
        | Expr::IsTrue(_)
        | Expr::IsNotTrue(_)
        | Expr::IsUnknown(_)
        | Expr::IsNotUnknown(_)
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::RLike { .. }
        | Expr::Convert { .. }
        | Expr::AtTimeZone { .. }
        | Expr::Ceil { .. }
        | Expr::Floor { .. }
        | Expr::Position { .. }
        | Expr::Trim { .. }
        | Expr::Overlay { .. }
        | Expr::Collate { .. }
        | Expr::Value(_)
        | Expr::Prefixed { .. }
        | Expr::TypedString(_)
        | Expr::Exists { .. }
        | Expr::Subquery(_)
        | Expr::GroupingSets(_)
        | Expr::Cube(_)
        | Expr::Rollup(_)
        | Expr::Tuple(_)
        | Expr::Struct { .. }
        | Expr::Named { .. }
        | Expr::Dictionary(_)
        | Expr::Map(_)
        | Expr::Array(_)
        | Expr::MatchAgainst { .. }
        | Expr::Wildcard(_)
        | Expr::QualifiedWildcard(..)
        | Expr::OuterJoin(_)
        | Expr::Prior(_)
        | Expr::Lambda(_)
        | Expr::MemberOf(_) => false,
    }
}

/// Whether any subquery nested inside `e` satisfies `pred`.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive match over sqlparser::ast::Expr"
)]
pub(crate) fn expr_any_subquery(e: &Expr, pred: &impl Fn(&Query) -> bool) -> bool {
    match e {
        Expr::Subquery(q) | Expr::Exists { subquery: q, .. } => pred(q),
        Expr::In {
            expr: a, target, ..
        } => {
            expr_any_subquery(a, pred)
                || match target {
                    InTarget::List(list) => list.iter().any(|x| expr_any_subquery(x, pred)),
                    InTarget::Subquery(q) => pred(q),
                    InTarget::Unnest(u) => expr_any_subquery(u, pred),
                    InTarget::Table { .. } => false,
                }
        }
        Expr::AnyOp { left, right, .. } | Expr::AllOp { left, right, .. } => {
            expr_any_subquery(left, pred) || expr_any_subquery(right, pred)
        }
        Expr::Function(f) => {
            let in_args = match &f.args {
                FunctionArguments::List(list) => {
                    list.args.iter().any(|a| {
                        let arg_expr = match a {
                            FunctionArg::Unnamed(ae)
                            | FunctionArg::Named { arg: ae, .. }
                            | FunctionArg::ExprNamed { arg: ae, .. } => ae,
                        };
                        match arg_expr {
                            FunctionArgExpr::Expr(x) => expr_any_subquery(x, pred),
                            FunctionArgExpr::Wildcard
                            | FunctionArgExpr::QualifiedWildcard(_)
                            | FunctionArgExpr::WildcardWithOptions(_) => false,
                        }
                    }) || list.clauses.iter().any(|c| match c {
                        FunctionArgumentClause::OrderBy(items) => {
                            items.iter().any(|i| expr_any_subquery(&i.expr, pred))
                        }
                        FunctionArgumentClause::IgnoreOrRespectNulls(_)
                        | FunctionArgumentClause::Where(_)
                        | FunctionArgumentClause::Limit(_)
                        | FunctionArgumentClause::OnOverflow(_)
                        | FunctionArgumentClause::Having(_)
                        | FunctionArgumentClause::Separator(_)
                        | FunctionArgumentClause::JsonNullClause(_)
                        | FunctionArgumentClause::JsonReturningClause(_) => false,
                    })
                }
                FunctionArguments::Subquery(q) => pred(q),
                FunctionArguments::None => false,
            };
            let in_over = match &f.over {
                Some(WindowType::WindowSpec(spec)) => {
                    spec.partition_by.iter().any(|x| expr_any_subquery(x, pred))
                        || spec
                            .order_by
                            .iter()
                            .any(|o| expr_any_subquery(&o.expr, pred))
                }
                Some(WindowType::NamedWindow(_)) | None => false,
            };
            in_args
                || in_over
                || f.filter
                    .as_deref()
                    .is_some_and(|x| expr_any_subquery(x, pred))
        }
        Expr::Nested(a)
        | Expr::IsNull(a)
        | Expr::IsNotNull(a)
        | Expr::IsFalse(a)
        | Expr::IsNotFalse(a)
        | Expr::IsTrue(a)
        | Expr::IsNotTrue(a)
        | Expr::IsUnknown(a)
        | Expr::IsNotUnknown(a)
        | Expr::UnaryOp { expr: a, .. }
        | Expr::Cast { expr: a, .. }
        | Expr::Extract { expr: a, .. }
        | Expr::Collate { expr: a, .. }
        | Expr::AtTimeZone { timestamp: a, .. }
        | Expr::Ceil { expr: a, .. }
        | Expr::Floor { expr: a, .. } => expr_any_subquery(a, pred),
        Expr::Interval(iv) => expr_any_subquery(&iv.value, pred),
        Expr::IsNotDistinctFrom(a, b)
        | Expr::IsDistinctFrom(a, b)
        | Expr::BinaryOp {
            left: a, right: b, ..
        } => expr_any_subquery(a, pred) || expr_any_subquery(b, pred),
        Expr::Between {
            expr: a, low, high, ..
        } => {
            expr_any_subquery(a, pred)
                || expr_any_subquery(low, pred)
                || expr_any_subquery(high, pred)
        }
        Expr::Case {
            operand,
            conditions,
            else_result,
            ..
        } => {
            operand
                .as_deref()
                .is_some_and(|x| expr_any_subquery(x, pred))
                || conditions.iter().any(|w| {
                    expr_any_subquery(&w.condition, pred) || expr_any_subquery(&w.result, pred)
                })
                || else_result
                    .as_deref()
                    .is_some_and(|x| expr_any_subquery(x, pred))
        }
        Expr::Like {
            expr: a,
            pattern,
            escape_char,
            ..
        }
        | Expr::ILike {
            expr: a,
            pattern,
            escape_char,
            ..
        }
        | Expr::SimilarTo {
            expr: a,
            pattern,
            escape_char,
            ..
        } => {
            expr_any_subquery(a, pred)
                || expr_any_subquery(pattern, pred)
                || escape_char
                    .as_deref()
                    .is_some_and(|x| expr_any_subquery(x, pred))
        }
        Expr::Substring {
            expr: a,
            substring_from,
            substring_for,
            ..
        } => {
            expr_any_subquery(a, pred)
                || substring_from
                    .as_deref()
                    .is_some_and(|x| expr_any_subquery(x, pred))
                || substring_for
                    .as_deref()
                    .is_some_and(|x| expr_any_subquery(x, pred))
        }
        Expr::Tuple(xs) | Expr::Array(sqlparser::ast::Array { elem: xs, .. }) => {
            xs.iter().any(|x| expr_any_subquery(x, pred))
        }
        Expr::Identifier(_)
        | Expr::CompoundIdentifier(_)
        | Expr::CompoundFieldAccess { .. }
        | Expr::JsonAccess { .. }
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::RLike { .. }
        | Expr::Convert { .. }
        | Expr::Position { .. }
        | Expr::Trim { .. }
        | Expr::Overlay { .. }
        | Expr::Value(_)
        | Expr::Prefixed { .. }
        | Expr::TypedString(_)
        | Expr::GroupingSets(_)
        | Expr::Cube(_)
        | Expr::Rollup(_)
        | Expr::Struct { .. }
        | Expr::Named { .. }
        | Expr::Dictionary(_)
        | Expr::Map(_)
        | Expr::MatchAgainst { .. }
        | Expr::Wildcard(_)
        | Expr::QualifiedWildcard(..)
        | Expr::OuterJoin(_)
        | Expr::Prior(_)
        | Expr::Lambda(_)
        | Expr::MemberOf(_) => false,
    }
}

/// Translates `e`, whose columns are resolved in `scope` and its enclosing query levels; `cat`
/// names the tables of its subqueries.
pub(crate) fn expr(cat: &Catalog, scope: &Scope, e: &Expr) -> Result<RawExpr> {
    expr_in(
        cat,
        scope,
        &mut ExprCtx {
            agg: None,
            win: None,
            order_aliases: &[],
        },
        e,
    )
}

/// Translates `e` in `mode`, resolving base columns in `scope`.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of unsupported variants"
)]
pub(crate) fn expr_in(
    cat: &Catalog,
    scope: &Scope,
    mode: &mut ExprCtx<'_>,
    e: &Expr,
) -> Result<RawExpr> {
    if let Expr::Function(f) = e
        && f.over.is_some()
    {
        return if let Some(wb) = mode.win.as_deref_mut() {
            translate_window_call(cat, scope, mode.agg.as_deref_mut(), wb, f)
        } else {
            fail("window functions are not allowed here")
        };
    }
    if let Some(agg) = mode.agg.as_deref_mut() {
        if let Expr::Function(f) = e {
            if is_aggregate_call(f) {
                return agg.translate_agg_call(cat, scope, f);
            }
            if is_grouping_call(f) {
                return agg.translate_grouping_call(cat, scope, f);
            }
        }
        if !contains_aggregate(e)
            && let Ok(raw) = expr(cat, scope, e)
            && let Some(gidx) = agg.find_group_expr(&raw)
        {
            return Ok(RawExpr::col(gidx));
        }
        if let Expr::Identifier(ident) = e {
            let name = ident_name(ident);
            match expr(cat, scope, e) {
                Ok(raw) => {
                    if matches!(raw, RawExpr::Col { depth: 1.., .. }) {
                        return Ok(raw);
                    }
                    return fail(
                        "column must appear in the GROUP BY clause or be used in an aggregate function",
                    );
                }
                Err(err) => {
                    if let Some(raw) = resolve_order_alias(mode.order_aliases, &name)? {
                        return Ok(raw);
                    }
                    return Err(err);
                }
            }
        }
        if matches!(e, Expr::CompoundIdentifier(_)) {
            let raw = expr(cat, scope, e)?;
            if matches!(raw, RawExpr::Col { depth: 1.., .. }) {
                return Ok(raw);
            }
            return fail(
                "column must appear in the GROUP BY clause or be used in an aggregate function",
            );
        }
    }
    match e {
        Expr::Identifier(ident) => {
            let name = ident_name(ident);
            match scope.resolve_column(None, &name) {
                Ok(raw) => Ok(raw),
                Err(err) => {
                    if let Some(raw) = resolve_order_alias(mode.order_aliases, &name)? {
                        return Ok(raw);
                    }
                    if ident.quote_style.is_none()
                        && NILADIC_SESSION_FUNCTIONS.contains(&name.as_str())
                    {
                        return unsupported(format!("niladic session function {name}"));
                    }
                    Err(err)
                }
            }
        }
        Expr::CompoundIdentifier(parts) => match parts.as_slice() {
            [table, column] => scope.resolve_column(Some(&ident_name(table)), &ident_name(column)),
            _ => unsupported("qualified column name"),
        },
        Expr::Nested(inner) => expr_in(cat, scope, mode, inner),
        Expr::Value(value) => literal(scope, &value.value),
        Expr::IsNull(a) => Ok(RawExpr::IsNull(Box::new(expr_in(cat, scope, mode, a)?))),
        Expr::IsNotNull(a) => Ok(RawExpr::Not(Box::new(RawExpr::IsNull(Box::new(expr_in(
            cat, scope, mode, a,
        )?))))),
        Expr::IsNotDistinctFrom(a, b) => {
            let a = Box::new(expr_in(cat, scope, mode, a)?);
            let b = Box::new(expr_in(cat, scope, mode, b)?);
            Ok(RawExpr::NotDistinct(a, b))
        }
        Expr::IsDistinctFrom(a, b) => {
            let a = Box::new(expr_in(cat, scope, mode, a)?);
            let b = Box::new(expr_in(cat, scope, mode, b)?);
            Ok(RawExpr::Not(Box::new(RawExpr::NotDistinct(a, b))))
        }
        Expr::BinaryOp { left, op, right } => {
            let op = binary(op)?;
            // `a = b < c` nests differently in different engines, and ISO SQL's <comparison
            // predicate> takes no comparison as an unparenthesized operand.
            if op.is_comparison() && (is_comparison(left) || is_comparison(right)) {
                return unsupported("chained comparison");
            }
            let l = expr_in(cat, scope, mode, left)?;
            let r = expr_in(cat, scope, mode, right)?;
            Ok(op.apply(l, r))
        }
        Expr::UnaryOp { op, expr: a } => match op {
            UnaryOperator::Plus => Ok(RawExpr::op(
                Operator::Pos,
                vec![expr_in(cat, scope, mode, a)?],
            )),
            UnaryOperator::Minus => {
                // PostgreSQL's grammar folds `-2147483648` into `int4` `i32::MIN` and
                // `-9223372036854775808` into `int8` `i64::MIN` (`doNegate` in `gram.y`),
                // including non-decimal and underscored forms, whereas `-(2147483648)` stays
                // unary minus on `int8`.
                if let Expr::Value(v) = a.as_ref()
                    && let Value::Number(text, false) = &v.value
                    && let Ok(ParsedNumber::Int(dec)) = parse_pg_number(text)
                {
                    let trimmed = dec.trim_start_matches('0');
                    if trimmed == "2147483648" {
                        return Ok(RawExpr::Lit(Literal::Int4(i32::MIN)));
                    }
                    if trimmed == "9223372036854775808" {
                        return Ok(RawExpr::Lit(Literal::Int(i64::MIN)));
                    }
                }
                Ok(RawExpr::op(
                    Operator::Neg,
                    vec![expr_in(cat, scope, mode, a)?],
                ))
            }
            UnaryOperator::Not => Ok(RawExpr::Not(Box::new(expr_in(cat, scope, mode, a)?))),
            UnaryOperator::AtDashAt
            | UnaryOperator::BangNot
            | UnaryOperator::BitwiseNot
            | UnaryOperator::DoubleAt
            | UnaryOperator::Hash
            | UnaryOperator::PGAbs
            | UnaryOperator::PGCubeRoot
            | UnaryOperator::PGPostfixFactorial
            | UnaryOperator::PGPrefixFactorial
            | UnaryOperator::PGSquareRoot
            | UnaryOperator::QuestionDash
            | UnaryOperator::QuestionPipe => {
                unsupported(format!("unary operator {}", variant_name(op)))
            }
        },
        Expr::Cast {
            kind,
            expr: inner,
            data_type,
            format,
        } => {
            refuse(format.is_some(), "cast format")?;
            match kind {
                CastKind::Cast | CastKind::DoubleColon => {}
                CastKind::TryCast | CastKind::SafeCast => {
                    return unsupported(format!("cast {}", variant_name(kind)));
                }
            }
            let ct = column_type(data_type)?;
            refuse(ct.char_limit.is_some(), "cast with length limit")?;
            let raw_cast = RawExpr::Cast {
                expr: Box::new(expr_in(cat, scope, mode, inner)?),
                ty: ct.ty,
            };
            Ok(match ct.numeric_mod {
                Some((p, s)) => RawExpr::Call {
                    func: format!("cast_numeric:{p}:{s}"),
                    args: vec![raw_cast],
                },
                None => raw_cast,
            })
        }
        Expr::Between {
            expr: a,
            negated,
            low,
            high,
        } => {
            // `a BETWEEN l AND h` is `a >= l AND a <= h` (ISO 9075-2, 8.3).
            let a = expr_in(cat, scope, mode, a)?;
            let l = expr_in(cat, scope, mode, low)?;
            let h = expr_in(cat, scope, mode, high)?;
            let between = RawExpr::And(
                Box::new(RawExpr::op(Operator::Ge, vec![a.clone(), l])),
                Box::new(RawExpr::op(Operator::Le, vec![a, h])),
            );
            Ok(negate_if(*negated, between))
        }
        Expr::In {
            expr: a,
            target,
            negated,
            global,
        } => {
            refuse(*global, "in GLOBAL")?;
            match target {
                InTarget::List(list) => {
                    // `IN (list)` is a derived form the runner expands (SPEC §4.2).
                    if list.is_empty() {
                        return fail("IN with an empty list");
                    }
                    let x = Box::new(expr_in(cat, scope, mode, a)?);
                    let list = list
                        .iter()
                        .map(|item| expr_in(cat, scope, mode, item))
                        .collect::<Result<Vec<_>>>()?;
                    Ok(negate_if(*negated, RawExpr::InList { expr: x, list }))
                }
                InTarget::Subquery(q) => {
                    // `x IN (q)` is `x = ANY (q)` (ISO 9075-2, 8.4 <in predicate>), and
                    // `x NOT IN (q)` is `NOT (x IN (q))`.
                    let x = expr_in(cat, scope, mode, a)?;
                    let plan = one_column(cat, scope, mode, q)?;
                    Ok(negate_if(
                        *negated,
                        quantified(Quant::Any, Binary::Eq, &x, plan),
                    ))
                }
                InTarget::Unnest(_) | InTarget::Table { .. } => {
                    unsupported(format!("in {}", variant_name(target)))
                }
            }
        }
        Expr::Case {
            operand,
            conditions,
            else_result,
            case_token: _,
            end_token: _,
        } => case(
            cat,
            scope,
            mode,
            operand.as_deref(),
            conditions,
            else_result.as_deref(),
        ),
        Expr::Function(f) => function(cat, scope, mode, f),
        Expr::Exists { subquery, negated } => {
            // `EXISTS (q)` is `TRUE` iff `q` has a row (ISO 9075-2, 8.10 <exists predicate>):
            // the `any` of `TRUE` over its rows, whatever its columns.
            let (plan, _) = subquery_plan(cat, scope, mode, subquery)?;
            let exists = RawExpr::Quant {
                quant: Quant::Any,
                plan: Box::new(plan),
                pred: Box::new(RawExpr::Lit(Literal::Bool(true))),
            };
            Ok(negate_if(*negated, exists))
        }
        Expr::Subquery(q) => {
            // A scalar subquery with more than one row is a runtime error (ISO 9075-2, 7.15
            // <subquery>, general rule 3; PostgreSQL "more than one row returned by a subquery
            // used as an expression").
            let plan = one_column(cat, scope, mode, q)?;
            Ok(RawExpr::Scalar {
                mode: ScalarMode::ErrorOnMany,
                plan: Box::new(plan),
            })
        }
        Expr::AnyOp {
            left,
            compare_op,
            right,
            is_some: _,
        } => quantified_comparison(cat, scope, mode, Quant::Any, left, compare_op, right),
        Expr::AllOp {
            left,
            compare_op,
            right,
        } => quantified_comparison(cat, scope, mode, Quant::All, left, compare_op, right),
        Expr::TypedString(ts) => typed_string(ts),
        Expr::Interval(iv) => interval_literal(iv),
        Expr::Extract {
            field,
            syntax: _,
            expr: inner,
        } => {
            let op = extract_op(field)?;
            let arg = expr_in(cat, scope, mode, inner)?;
            Ok(RawExpr::op(op, vec![arg]))
        }
        Expr::Like {
            negated,
            any,
            expr: inner,
            pattern,
            escape_char,
        } => {
            refuse(*any, "like any")?;
            let lhs = expr_in(cat, scope, mode, inner)?;
            let pat = expr_in(cat, scope, mode, pattern)?;
            let like_expr = match escape_char {
                Some(esc) => RawExpr::op(
                    Operator::LikeEscape,
                    vec![lhs, pat, expr_in(cat, scope, mode, esc)?],
                ),
                None => RawExpr::op(Operator::Like, vec![lhs, pat]),
            };
            Ok(negate_if(*negated, like_expr))
        }
        Expr::Substring {
            expr: inner,
            substring_from,
            substring_for,
            special: _,
            shorthand: _,
        } => {
            let s = expr_in(cat, scope, mode, inner)?;
            match (substring_from, substring_for) {
                (Some(from), None) => Ok(RawExpr::op(
                    Operator::SubstringFrom,
                    vec![s, expr_in(cat, scope, mode, from)?],
                )),
                (Some(from), Some(for_len)) => Ok(RawExpr::op(
                    Operator::SubstringFromFor,
                    vec![
                        s,
                        expr_in(cat, scope, mode, from)?,
                        expr_in(cat, scope, mode, for_len)?,
                    ],
                )),
                (None, Some(for_len)) => Ok(RawExpr::op(
                    Operator::SubstringFromFor,
                    vec![
                        s,
                        RawExpr::Lit(Literal::Int4(1)),
                        expr_in(cat, scope, mode, for_len)?,
                    ],
                )),
                (None, None) => unsupported("substring without bounds"),
            }
        }
        Expr::CompoundFieldAccess { .. }
        | Expr::JsonAccess { .. }
        | Expr::IsFalse(..)
        | Expr::IsNotFalse(..)
        | Expr::IsTrue(..)
        | Expr::IsNotTrue(..)
        | Expr::IsUnknown(..)
        | Expr::IsNotUnknown(..)
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::RLike { .. }
        | Expr::Convert { .. }
        | Expr::AtTimeZone { .. }
        | Expr::Ceil { .. }
        | Expr::Floor { .. }
        | Expr::Position { .. }
        | Expr::Trim { .. }
        | Expr::Overlay { .. }
        | Expr::Collate { .. }
        | Expr::Prefixed { .. }
        | Expr::GroupingSets(..)
        | Expr::Cube(..)
        | Expr::Rollup(..)
        | Expr::Tuple(..)
        | Expr::Struct { .. }
        | Expr::Named { .. }
        | Expr::Dictionary(..)
        | Expr::Map(..)
        | Expr::Array(..)
        | Expr::MatchAgainst { .. }
        | Expr::Wildcard(..)
        | Expr::QualifiedWildcard(..)
        | Expr::OuterJoin(..)
        | Expr::Prior(..)
        | Expr::Lambda(..)
        | Expr::MemberOf(..) => unsupported(format!("expression {}", variant_name(e))),
    }
}

/// The query level a subquery of an expression over `scope` in `mode` encloses: the `FROM` row,
/// or after aggregation the `Aggregate`'s output row, in which only grouping keys can be read.
fn enclosing(scope: &Scope, mode: &ExprCtx<'_>) -> Rc<Scope> {
    Rc::new(
        mode.agg
            .as_ref()
            .map_or_else(|| scope.clone(), |agg| agg.output_scope()),
    )
}

/// A subquery of an expression, with its arity.
fn subquery_plan(
    cat: &Catalog,
    scope: &Scope,
    mode: &ExprCtx<'_>,
    q: &Query,
) -> Result<(RawPlan, usize)> {
    query::expression_subquery(cat, enclosing(scope, mode), q)
}

/// A subquery of an expression that must return one column.
fn one_column(cat: &Catalog, scope: &Scope, mode: &ExprCtx<'_>, q: &Query) -> Result<RawPlan> {
    match subquery_plan(cat, scope, mode, q)? {
        (plan, 1) => Ok(plan),
        (_, n) => fail(format!("subquery returns {n} columns")),
    }
}

/// `x op ANY (q)` or `x op ALL (q)` over a one-column `q`: the quantifier of `x op y` over the
/// rows `y` of `q`. In the predicate the subquery's row is depth 0, so `x` moves one frame in.
fn quantified(quant: Quant, op: Binary, x: &RawExpr, plan: RawPlan) -> RawExpr {
    RawExpr::Quant {
        quant,
        plan: Box::new(plan),
        pred: Box::new(op.apply(x.shifted(0), RawExpr::col(0))),
    }
}

/// `left op ANY (q)` or `left op ALL (q)` (ISO 9075-2, 8.9 <quantified comparison predicate>).
/// Only a subquery is a quantified comparison's right side in ISO SQL; PostgreSQL's array form
/// is outside the stage.
fn quantified_comparison(
    cat: &Catalog,
    scope: &Scope,
    mode: &mut ExprCtx<'_>,
    quant: Quant,
    left: &Expr,
    compare_op: &BinaryOperator,
    right: &Expr,
) -> Result<RawExpr> {
    let op = binary(compare_op)?;
    if !op.is_comparison() {
        return unsupported(format!("quantified operator {}", variant_name(compare_op)));
    }
    if is_comparison(left) {
        return unsupported("chained comparison");
    }
    let Expr::Subquery(q) = right else {
        return unsupported("quantified comparison with an array");
    };
    let x = expr_in(cat, scope, mode, left)?;
    let plan = one_column(cat, scope, mode, q)?;
    Ok(quantified(quant, op, &x, plan))
}

fn negate_if(negated: bool, e: RawExpr) -> RawExpr {
    if negated {
        RawExpr::Not(Box::new(e))
    } else {
        e
    }
}

/// Typed string literal (`DATE 'YYYY-MM-DD'`, `TIMESTAMP 'YYYY-MM-DD HH:MM:SS'`).
fn typed_string(ts: &TypedString) -> Result<RawExpr> {
    let Value::SingleQuotedString(s) = &ts.value.value else {
        return unsupported(format!(
            "typed string value {}",
            variant_name(&ts.value.value)
        ));
    };
    let ct = column_type(&ts.data_type)?;
    refuse(
        ct.char_limit.is_some() || ct.numeric_mod.is_some(),
        "typed string with length limit",
    )?;
    match ct.ty {
        TypeName::Date => Ok(RawExpr::Lit(Literal::Date(s.clone()))),
        TypeName::Time => Ok(RawExpr::Lit(Literal::Time(s.clone()))),
        TypeName::Timestamp => Ok(RawExpr::Lit(Literal::Timestamp(s.clone()))),
        TypeName::Timestamptz => Ok(RawExpr::Lit(Literal::Timestamptz(s.clone()))),
        TypeName::Numeric => Ok(RawExpr::Lit(Literal::Numeric(s.clone()))),
        TypeName::Int
        | TypeName::Int2
        | TypeName::Int4
        | TypeName::Text
        | TypeName::Bool
        | TypeName::Float4
        | TypeName::Real
        | TypeName::Bpchar
        | TypeName::Interval => {
            unsupported(format!("typed string {}", variant_name(&ts.data_type)))
        }
    }
}

/// Convert a signed integer count and a single unit into [`IntervalParts`].
fn single_unit_interval(n: i64, unit: &str) -> Result<IntervalParts> {
    const USEC_PER_SEC: i64 = 1_000_000;
    const USEC_PER_MIN: i64 = 60 * USEC_PER_SEC;
    const USEC_PER_HOUR: i64 = 3600 * USEC_PER_SEC;
    match unit {
        "year" | "years" => n
            .checked_mul(12)
            .map(|months| IntervalParts {
                months,
                days: 0,
                usec: 0,
            })
            .ok_or_else(|| super::Reject::Unsupported("interval literal overflow".into())),
        "month" | "months" => Ok(IntervalParts {
            months: n,
            days: 0,
            usec: 0,
        }),
        "day" | "days" => Ok(IntervalParts {
            months: 0,
            days: n,
            usec: 0,
        }),
        "hour" | "hours" => n
            .checked_mul(USEC_PER_HOUR)
            .map(|usec| IntervalParts {
                months: 0,
                days: 0,
                usec,
            })
            .ok_or_else(|| super::Reject::Unsupported("interval literal overflow".into())),
        "minute" | "minutes" => n
            .checked_mul(USEC_PER_MIN)
            .map(|usec| IntervalParts {
                months: 0,
                days: 0,
                usec,
            })
            .ok_or_else(|| super::Reject::Unsupported("interval literal overflow".into())),
        "second" | "seconds" => n
            .checked_mul(USEC_PER_SEC)
            .map(|usec| IntervalParts {
                months: 0,
                days: 0,
                usec,
            })
            .ok_or_else(|| super::Reject::Unsupported("interval literal overflow".into())),
        _ => unsupported(format!("interval unit {unit}")),
    }
}

/// Map a `sqlparser` `DateTimeField` used as an `INTERVAL` unit to its unit name.
fn interval_field_unit(field: &DateTimeField) -> Result<&'static str> {
    match field {
        DateTimeField::Year | DateTimeField::Years => Ok("year"),
        DateTimeField::Month | DateTimeField::Months => Ok("month"),
        DateTimeField::Day | DateTimeField::Days => Ok("day"),
        DateTimeField::Hour | DateTimeField::Hours => Ok("hour"),
        DateTimeField::Minute | DateTimeField::Minutes => Ok("minute"),
        DateTimeField::Second | DateTimeField::Seconds => Ok("second"),
        DateTimeField::Week(_)
        | DateTimeField::Weeks
        | DateTimeField::DayOfWeek
        | DateTimeField::DayOfYear
        | DateTimeField::Date
        | DateTimeField::Datetime
        | DateTimeField::Century
        | DateTimeField::Decade
        | DateTimeField::Dow
        | DateTimeField::Doy
        | DateTimeField::Epoch
        | DateTimeField::Isodow
        | DateTimeField::Isoyear
        | DateTimeField::IsoWeek
        | DateTimeField::Julian
        | DateTimeField::Microsecond
        | DateTimeField::Microseconds
        | DateTimeField::Millenium
        | DateTimeField::Millennium
        | DateTimeField::Millisecond
        | DateTimeField::Milliseconds
        | DateTimeField::Nanosecond
        | DateTimeField::Nanoseconds
        | DateTimeField::Quarter
        | DateTimeField::Time
        | DateTimeField::Timezone
        | DateTimeField::TimezoneAbbr
        | DateTimeField::TimezoneHour
        | DateTimeField::TimezoneMinute
        | DateTimeField::TimezoneRegion
        | DateTimeField::NoDateTime
        | DateTimeField::Custom(_) => {
            unsupported(format!("interval field {}", variant_name(field)))
        }
    }
}

/// Translate single-unit SQL `INTERVAL` literals (`INTERVAL '90' DAY`, `INTERVAL '1' YEAR`,
/// `INTERVAL '90 days'`). Unhandled compound or fractional forms remain `unsupported`.
fn interval_literal(iv: &Interval) -> Result<RawExpr> {
    refuse(
        iv.leading_precision.is_some()
            || iv.last_field.is_some()
            || iv.fractional_seconds_precision.is_some(),
        "interval precision or range",
    )?;
    let Expr::Value(v) = iv.value.as_ref() else {
        return unsupported("non-literal interval");
    };
    let Value::SingleQuotedString(s) = &v.value else {
        return unsupported("non-string interval");
    };
    let parts = if let Some(field) = &iv.leading_field {
        let unit = interval_field_unit(field)?;
        let Ok(n) = s.trim().parse::<i64>() else {
            return unsupported("interval literal syntax");
        };
        single_unit_interval(n, unit)?
    } else {
        let mut tokens = s.split_whitespace();
        let (Some(num_s), Some(unit_s), None) = (tokens.next(), tokens.next(), tokens.next())
        else {
            return unsupported("interval literal syntax");
        };
        let Ok(n) = num_s.parse::<i64>() else {
            return unsupported("interval literal syntax");
        };
        single_unit_interval(n, &unit_s.to_ascii_lowercase())?
    };
    Ok(RawExpr::Lit(Literal::Interval(parts)))
}

/// Map `EXTRACT(field FROM ...)` to its canonical wire operator.
fn extract_op(field: &DateTimeField) -> Result<Operator> {
    match field {
        DateTimeField::Year | DateTimeField::Years => Ok(Operator::ExtractYear),
        DateTimeField::Month | DateTimeField::Months => Ok(Operator::ExtractMonth),
        DateTimeField::Day | DateTimeField::Days => Ok(Operator::ExtractDay),
        DateTimeField::Quarter => Ok(Operator::ExtractQuarter),
        DateTimeField::Dow => Ok(Operator::ExtractDow),
        DateTimeField::Doy => Ok(Operator::ExtractDoy),
        DateTimeField::Hour | DateTimeField::Hours => Ok(Operator::ExtractHour),
        DateTimeField::Minute | DateTimeField::Minutes => Ok(Operator::ExtractMinute),
        DateTimeField::Second | DateTimeField::Seconds => Ok(Operator::ExtractSecond),
        DateTimeField::Week(_)
        | DateTimeField::Weeks
        | DateTimeField::DayOfWeek
        | DateTimeField::DayOfYear
        | DateTimeField::Date
        | DateTimeField::Datetime
        | DateTimeField::Century
        | DateTimeField::Decade
        | DateTimeField::Epoch
        | DateTimeField::Isodow
        | DateTimeField::Isoyear
        | DateTimeField::IsoWeek
        | DateTimeField::Julian
        | DateTimeField::Microsecond
        | DateTimeField::Microseconds
        | DateTimeField::Millenium
        | DateTimeField::Millennium
        | DateTimeField::Millisecond
        | DateTimeField::Milliseconds
        | DateTimeField::Nanosecond
        | DateTimeField::Nanoseconds
        | DateTimeField::Time
        | DateTimeField::Timezone
        | DateTimeField::TimezoneAbbr
        | DateTimeField::TimezoneHour
        | DateTimeField::TimezoneMinute
        | DateTimeField::TimezoneRegion
        | DateTimeField::NoDateTime
        | DateTimeField::Custom(_) => unsupported(format!("extract {}", variant_name(field))),
    }
}

fn literal(scope: &Scope, value: &Value) -> Result<RawExpr> {
    match value {
        Value::Null => Ok(RawExpr::Null(())),
        Value::Boolean(b) => Ok(RawExpr::Lit(Literal::Bool(*b))),
        Value::SingleQuotedString(s) => Ok(RawExpr::Lit(Literal::Text(s.clone()))),
        Value::Number(text, long) => {
            refuse(*long, "literal with L suffix")?;
            number(text)
        }
        Value::Placeholder(s) => {
            if let Some(rest) = s.strip_prefix('$')
                && !rest.is_empty()
                && rest.bytes().all(|b| b.is_ascii_digit())
            {
                let k: usize = rest
                    .parse()
                    .map_err(|_| super::Reject::Fail(format!("there is no parameter {s}")))?;
                if k == 0 || k > scope.param_count() {
                    return fail(format!("there is no parameter {s}"));
                }
                return Ok(RawExpr::Col {
                    depth: scope.param_depth(),
                    index: k - 1,
                });
            }
            unsupported(format!("literal {}", variant_name(value)))
        }
        Value::DollarQuotedString(..)
        | Value::TripleSingleQuotedString(..)
        | Value::TripleDoubleQuotedString(..)
        | Value::EscapedStringLiteral(..)
        | Value::UnicodeStringLiteral(..)
        | Value::SingleQuotedByteStringLiteral(..)
        | Value::DoubleQuotedByteStringLiteral(..)
        | Value::TripleSingleQuotedByteStringLiteral(..)
        | Value::TripleDoubleQuotedByteStringLiteral(..)
        | Value::SingleQuotedRawStringLiteral(..)
        | Value::DoubleQuotedRawStringLiteral(..)
        | Value::TripleSingleQuotedRawStringLiteral(..)
        | Value::TripleDoubleQuotedRawStringLiteral(..)
        | Value::NationalStringLiteral(..)
        | Value::QuoteDelimitedStringLiteral(..)
        | Value::NationalQuoteDelimitedStringLiteral(..)
        | Value::HexStringLiteral(..)
        | Value::DoubleQuotedString(..) => unsupported(format!("literal {}", variant_name(value))),
    }
}

/// A parsed PostgreSQL 16+ numeric literal (PostgreSQL manual §4.1.2.6).
enum ParsedNumber {
    /// Non-negative integer literal (decimal, `0b`, `0o`, or `0x`), represented as its
    /// exact unsigned decimal digit string.
    Int(String),
    /// Non-integer decimal or scientific-notation literal with underscores removed.
    Numeric(String),
}

/// Convert validated base-`radix` digits (ignoring `_`) into an exact base-10 string.
fn radix_to_decimal(digits: &str, radix: u32) -> String {
    let mut dec: Vec<u8> = vec![0];
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        let d = match b {
            b'0'..=b'9' => u32::from(b - b'0'),
            b'a'..=b'f' => u32::from(b - b'a' + 10),
            b'A'..=b'F' => u32::from(b - b'A' + 10),
            _ => continue,
        };
        let mut carry = d;
        for slot in &mut dec {
            let val = u32::from(*slot) * radix + carry;
            *slot = u8::try_from(val % 10).unwrap_or(0);
            carry = val / 10;
        }
        while carry > 0 {
            dec.push(u8::try_from(carry % 10).unwrap_or(0));
            carry /= 10;
        }
    }
    dec.iter().rev().map(|&d| char::from(b'0' + d)).collect()
}

/// Validate and parse a PostgreSQL 16 non-decimal integer literal body after its `0b`/`0o`/`0x`
/// prefix: a single leading `_` is allowed immediately after the prefix, `_` is allowed between
/// digits, no `__`, no trailing `_`, and at least one valid radix digit.
fn parse_radix_int(rest: &str, radix: u32) -> Result<ParsedNumber> {
    let mut saw_digit = false;
    let mut prev_underscore = false;
    for b in rest.bytes() {
        if b == b'_' {
            if prev_underscore {
                return fail("invalid underscore in numeric literal");
            }
            prev_underscore = true;
        } else {
            let valid = match radix {
                2 => matches!(b, b'0' | b'1'),
                8 => matches!(b, b'0'..=b'7'),
                16 => b.is_ascii_hexdigit(),
                _ => false,
            };
            if !valid {
                return fail("invalid digit in non-decimal integer literal");
            }
            saw_digit = true;
            prev_underscore = false;
        }
    }
    if !saw_digit || prev_underscore {
        return fail("invalid non-decimal integer literal");
    }
    Ok(ParsedNumber::Int(radix_to_decimal(rest, radix)))
}

/// Consume a PostgreSQL 16 `decinteger` (`[0-9](_?[0-9])*`) starting at `*pos`, appending digits
/// (without `_`) to `out`. Returns `Ok(true)` if at least one digit was consumed, `Ok(false)` if
/// the next byte is neither a digit nor `_`, or `Err(Fail)` on invalid `_` placement.
fn scan_dec_digits(bytes: &[u8], pos: &mut usize, out: &mut String) -> Result<bool> {
    if bytes.get(*pos) == Some(&b'_') {
        return fail("invalid underscore in numeric literal");
    }
    let mut saw_digit = false;
    let mut prev_underscore = false;
    while let Some(&b) = bytes.get(*pos) {
        if b.is_ascii_digit() {
            out.push(char::from(b));
            saw_digit = true;
            prev_underscore = false;
            *pos += 1;
        } else if b == b'_' {
            if !saw_digit || prev_underscore {
                return fail("invalid underscore in numeric literal");
            }
            prev_underscore = true;
            *pos += 1;
        } else {
            break;
        }
    }
    if prev_underscore {
        return fail("invalid underscore in numeric literal");
    }
    Ok(saw_digit)
}

/// Validate and normalize a PostgreSQL 16+ numeric literal (`0b`/`0o`/`0x` integers, decimal
/// integers, decimals, and scientific notation with optional `_` digit separators).
fn parse_pg_number(text: &str) -> Result<ParsedNumber> {
    if let Some(rest) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
        return parse_radix_int(rest, 2);
    }
    if let Some(rest) = text.strip_prefix("0o").or_else(|| text.strip_prefix("0O")) {
        return parse_radix_int(rest, 8);
    }
    if let Some(rest) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        return parse_radix_int(rest, 16);
    }
    let bytes = text.as_bytes();
    let mut pos = 0;
    let mut out = String::with_capacity(text.len());
    let has_int = scan_dec_digits(bytes, &mut pos, &mut out)?;
    let mut is_decimal = false;
    let mut has_frac = false;
    if bytes.get(pos) == Some(&b'.') {
        is_decimal = true;
        out.push('.');
        pos += 1;
        has_frac = scan_dec_digits(bytes, &mut pos, &mut out)?;
    }
    if !has_int && !has_frac {
        return fail("invalid numeric literal");
    }
    if matches!(bytes.get(pos), Some(b'e' | b'E')) {
        is_decimal = true;
        out.push(char::from(*bytes.get(pos).unwrap_or(&b'e')));
        pos += 1;
        if let Some(&sign @ (b'+' | b'-')) = bytes.get(pos) {
            out.push(char::from(sign));
            pos += 1;
        }
        if !scan_dec_digits(bytes, &mut pos, &mut out)? {
            return fail("invalid exponent in numeric literal");
        }
    }
    if pos != bytes.len() {
        return fail("invalid numeric literal");
    }
    if is_decimal {
        Ok(ParsedNumber::Numeric(out))
    } else {
        Ok(ParsedNumber::Int(out))
    }
}

/// A numeric literal: an exact `int4` if it is an integer that fits in signed 32-bit, an `int`
/// (`int8`) if it fits in signed 64-bit, else `numeric` carrying its normalized text (PostgreSQL
/// manual §4.1.2.6).
fn number(text: &str) -> Result<RawExpr> {
    match parse_pg_number(text)? {
        ParsedNumber::Int(dec) => {
            if let Ok(n) = dec.parse::<i32>() {
                Ok(RawExpr::Lit(Literal::Int4(n)))
            } else if let Ok(n) = dec.parse::<i64>() {
                Ok(RawExpr::Lit(Literal::Int(n)))
            } else {
                Ok(RawExpr::Lit(Literal::Numeric(dec)))
            }
        }
        ParsedNumber::Numeric(s) => Ok(RawExpr::Lit(Literal::Numeric(s))),
    }
}

/// The literal value of `e` if it is an unsigned integer literal, possibly in parentheses.
fn unsigned_integer(e: &Expr) -> Option<u64> {
    if let Expr::Nested(inner) = e {
        unsigned_integer(inner)
    } else if let Expr::Value(v) = e
        && let Value::Number(text, false) = &v.value
        && let Ok(ParsedNumber::Int(dec)) = parse_pg_number(text)
    {
        dec.parse().ok()
    } else {
        None
    }
}

/// The value of `e` if PostgreSQL's parser reads it as an integer constant: an unsigned integer
/// literal under any number of parentheses and unary minus signs. PostgreSQL's grammar folds a
/// minus sign applied to a numeric constant into the constant (`doNegate` in `gram.y`), so
/// `-1` and `-(1)` are the constant -1, while a unary plus stays an operator.
pub(crate) fn integer_constant(e: &Expr) -> Option<i128> {
    if let Expr::Nested(inner) = e {
        integer_constant(inner)
    } else if let Expr::UnaryOp {
        op: UnaryOperator::Minus,
        expr: inner,
    } = e
    {
        integer_constant(inner).map(|n| -n)
    } else {
        unsigned_integer(e).map(i128::from)
    }
}

/// Whether `e` is a numeric literal under any number of parentheses and unary minus signs.
/// PostgreSQL folds unary minus into any numeric constant (`doNegate` in `gram.y`), whereas
/// unary plus stays an operator.
fn is_numeric_constant(e: &Expr) -> bool {
    if let Expr::Nested(inner) = e {
        is_numeric_constant(inner)
    } else if let Expr::UnaryOp {
        op: UnaryOperator::Minus,
        expr: inner,
    } = e
    {
        is_numeric_constant(inner)
    } else {
        matches!(e, Expr::Value(v) if matches!(&v.value, Value::Number(_, false)))
    }
}

/// Whether `e` is a non-integer constant as PostgreSQL reads one in `ORDER BY`: `NULL`, a boolean
/// or string literal, or a non-integer numeric constant (including negated floats), possibly
/// parenthesized. PostgreSQL rejects every such constant (`"non-integer constant in ORDER BY"`),
/// whereas unary plus (`+1`) and operator expressions (`1 + 1`, `NOT TRUE`) stay sort keys.
pub(crate) fn is_non_integer_constant(e: &Expr) -> bool {
    if integer_constant(e).is_some() {
        false
    } else if is_numeric_constant(e) {
        true
    } else if let Expr::Nested(inner) = e {
        is_non_integer_constant(inner)
    } else if let Expr::Value(v) = e {
        matches!(
            &v.value,
            Value::Null | Value::Boolean(_) | Value::SingleQuotedString(_)
        )
    } else {
        false
    }
}

/// The text of `e` if it is a string literal, possibly in parentheses: a constant PostgreSQL
/// types by the column it is stored in.
pub(crate) fn string_literal(e: &Expr) -> Option<&str> {
    if let Expr::Nested(inner) = e {
        string_literal(inner)
    } else if let Expr::Value(v) = e
        && let Value::SingleQuotedString(text) = &v.value
    {
        Some(text)
    } else {
        None
    }
}

/// What a binary operator of SQL becomes.
#[derive(Clone, Copy)]
enum Binary {
    Op(Operator),
    Eq,
    And,
    Or,
}

impl Binary {
    /// Whether the operator is a comparison (`=`, `<>`, `<`, `<=`, `>`, `>=`).
    fn is_comparison(self) -> bool {
        match self {
            Binary::Eq
            | Binary::Op(
                Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge | Operator::Ne,
            ) => true,
            Binary::And
            | Binary::Or
            | Binary::Op(
                Operator::Pos
                | Operator::Neg
                | Operator::Add
                | Operator::Sub
                | Operator::Mul
                | Operator::Div
                | Operator::Mod
                | Operator::Concat
                | Operator::ExtractYear
                | Operator::ExtractMonth
                | Operator::ExtractDay
                | Operator::ExtractQuarter
                | Operator::ExtractDow
                | Operator::ExtractDoy
                | Operator::ExtractHour
                | Operator::ExtractMinute
                | Operator::ExtractSecond
                | Operator::Like
                | Operator::LikeEscape
                | Operator::SubstringFrom
                | Operator::SubstringFromFor,
            ) => false,
        }
    }

    /// The operator applied to its operands, which it takes by value.
    fn apply(self, a: RawExpr, b: RawExpr) -> RawExpr {
        match self {
            Binary::Op(name) => RawExpr::op(name, vec![a, b]),
            Binary::Eq => RawExpr::Eq(Box::new(a), Box::new(b)),
            Binary::And => RawExpr::And(Box::new(a), Box::new(b)),
            Binary::Or => RawExpr::Or(Box::new(a), Box::new(b)),
        }
    }
}

/// Whether `e` is a comparison written without parentheses around it.
fn is_comparison(e: &Expr) -> bool {
    if let Expr::BinaryOp { op, .. } = e {
        binary(op).is_ok_and(Binary::is_comparison)
    } else {
        false
    }
}

fn binary(op: &BinaryOperator) -> Result<Binary> {
    match op {
        BinaryOperator::Plus => Ok(Binary::Op(Operator::Add)),
        BinaryOperator::Minus => Ok(Binary::Op(Operator::Sub)),
        BinaryOperator::Multiply => Ok(Binary::Op(Operator::Mul)),
        BinaryOperator::Divide => Ok(Binary::Op(Operator::Div)),
        BinaryOperator::Modulo => Ok(Binary::Op(Operator::Mod)),
        BinaryOperator::StringConcat => Ok(Binary::Op(Operator::Concat)),
        BinaryOperator::Lt => Ok(Binary::Op(Operator::Lt)),
        BinaryOperator::LtEq => Ok(Binary::Op(Operator::Le)),
        BinaryOperator::Gt => Ok(Binary::Op(Operator::Gt)),
        BinaryOperator::GtEq => Ok(Binary::Op(Operator::Ge)),
        BinaryOperator::NotEq => Ok(Binary::Op(Operator::Ne)),
        BinaryOperator::Eq => Ok(Binary::Eq),
        BinaryOperator::And => Ok(Binary::And),
        BinaryOperator::Or => Ok(Binary::Or),
        BinaryOperator::Spaceship
        | BinaryOperator::Xor
        | BinaryOperator::BitwiseOr
        | BinaryOperator::BitwiseAnd
        | BinaryOperator::BitwiseXor
        | BinaryOperator::DuckIntegerDivide
        | BinaryOperator::MyIntegerDivide
        | BinaryOperator::Match
        | BinaryOperator::Regexp
        | BinaryOperator::Glob
        | BinaryOperator::Custom(..)
        | BinaryOperator::PGBitwiseXor
        | BinaryOperator::PGBitwiseShiftLeft
        | BinaryOperator::PGBitwiseShiftRight
        | BinaryOperator::PGExp
        | BinaryOperator::PGOverlap
        | BinaryOperator::PGRegexMatch
        | BinaryOperator::PGRegexIMatch
        | BinaryOperator::PGRegexNotMatch
        | BinaryOperator::PGRegexNotIMatch
        | BinaryOperator::PGLikeMatch
        | BinaryOperator::PGILikeMatch
        | BinaryOperator::PGNotLikeMatch
        | BinaryOperator::PGNotILikeMatch
        | BinaryOperator::PGStartsWith
        | BinaryOperator::Arrow
        | BinaryOperator::LongArrow
        | BinaryOperator::HashArrow
        | BinaryOperator::HashLongArrow
        | BinaryOperator::AtAt
        | BinaryOperator::AtArrow
        | BinaryOperator::ArrowAt
        | BinaryOperator::HashMinus
        | BinaryOperator::AtQuestion
        | BinaryOperator::Question
        | BinaryOperator::QuestionAnd
        | BinaryOperator::QuestionPipe
        | BinaryOperator::PGCustomBinaryOperator(..)
        | BinaryOperator::Overlaps
        | BinaryOperator::DoubleHash
        | BinaryOperator::LtDashGt
        | BinaryOperator::AndLt
        | BinaryOperator::AndGt
        | BinaryOperator::LtLtPipe
        | BinaryOperator::PipeGtGt
        | BinaryOperator::AndLtPipe
        | BinaryOperator::PipeAndGt
        | BinaryOperator::LtCaret
        | BinaryOperator::GtCaret
        | BinaryOperator::QuestionHash
        | BinaryOperator::QuestionDash
        | BinaryOperator::QuestionDashPipe
        | BinaryOperator::QuestionDoublePipe
        | BinaryOperator::At
        | BinaryOperator::TildeEq
        | BinaryOperator::Assignment
        | BinaryOperator::Is
        | BinaryOperator::IsNot => unsupported(format!("binary operator {}", variant_name(op))),
    }
}

/// `CASE` as nested `ite`, innermost last; a missing `ELSE` is `NULL`. The simple form
/// `CASE x WHEN v THEN r` compares with `x = v` (ISO 9075-2, 6.12).
fn case(
    cat: &Catalog,
    scope: &Scope,
    mode: &mut ExprCtx<'_>,
    operand: Option<&Expr>,
    conditions: &[CaseWhen],
    else_result: Option<&Expr>,
) -> Result<RawExpr> {
    let operand = operand.map(|o| expr_in(cat, scope, mode, o)).transpose()?;
    let mut acc = match else_result {
        Some(e) => expr_in(cat, scope, mode, e)?,
        None => RawExpr::Null(()),
    };
    for when in conditions.iter().rev() {
        let test = expr_in(cat, scope, mode, &when.condition)?;
        let test = match &operand {
            Some(o) => RawExpr::Eq(Box::new(o.clone()), Box::new(test)),
            None => test,
        };
        acc = RawExpr::Ite(
            Box::new(test),
            Box::new(expr_in(cat, scope, mode, &when.result)?),
            Box::new(acc),
        );
    }
    Ok(acc)
}

fn function(cat: &Catalog, scope: &Scope, mode: &mut ExprCtx<'_>, f: &Function) -> Result<RawExpr> {
    let Function {
        name,
        uses_odbc_syntax,
        parameters,
        args,
        within_group,
        filter,
        null_treatment,
        over,
    } = f;
    if over.is_some() {
        return fail("window functions are not allowed here");
    }
    let name = match name.0.as_slice() {
        [ObjectNamePart::Identifier(ident)] => ident_name(ident),
        _ => return unsupported("qualified function name"),
    };
    if name == "grouping" {
        if outer_aggregate(cat, scope, f) {
            return unsupported("outer grouping");
        }
        return fail("GROUPING is not allowed here");
    }
    let list = match args {
        FunctionArguments::List(list) => list,
        FunctionArguments::None => return unsupported("function without argument list"),
        FunctionArguments::Subquery(_) => return unsupported("subquery"),
    };
    if let Some(kind) = classify_aggregate(&name, list.args.len()) {
        // An aggregate of a subquery over columns of an enclosing level only is that level's
        // aggregate, which may be allowed where this one is not (PostgreSQL manual §4.2.7).
        if outer_aggregate(cat, scope, f) {
            return unsupported("outer aggregate");
        }
        return match kind {
            AggKind::Supported(_) => fail("aggregate functions are not allowed here"),
            AggKind::Unsupported => unsupported("aggregate"),
        };
    }
    refuse(*uses_odbc_syntax, "function ODBC syntax")?;
    refuse(
        !matches!(parameters, FunctionArguments::None),
        "function parameters",
    )?;
    refuse(!within_group.is_empty(), "function WITHIN GROUP")?;
    refuse(filter.is_some(), "function FILTER")?;
    refuse(null_treatment.is_some(), "function null treatment")?;
    match list.duplicate_treatment {
        None => {}
        Some(DuplicateTreatment::All | DuplicateTreatment::Distinct) => {
            return unsupported("function argument quantifier");
        }
    }
    refuse(!list.clauses.is_empty(), "function argument clause")?;
    let mut raw = Vec::with_capacity(list.args.len());
    for arg in &list.args {
        match arg {
            FunctionArg::Unnamed(FunctionArgExpr::Expr(e)) => {
                raw.push(expr_in(cat, scope, mode, e)?);
            }
            FunctionArg::Unnamed(
                FunctionArgExpr::Wildcard
                | FunctionArgExpr::QualifiedWildcard(_)
                | FunctionArgExpr::WildcardWithOptions(_),
            ) => return unsupported("function argument *"),
            FunctionArg::Named { .. } | FunctionArg::ExprNamed { .. } => {
                return unsupported("named function argument");
            }
        }
    }
    match name.as_str() {
        "row" => unsupported("row constructor"),
        "coalesce" => coalesce(raw),
        "nullif" => match <[RawExpr; 2]>::try_from(raw) {
            // `NULLIF(a, b)` is `CASE WHEN a = b THEN NULL ELSE a END` (ISO 9075-2, 6.12).
            Ok([a, b]) => Ok(RawExpr::Ite(
                Box::new(RawExpr::Eq(Box::new(a.clone()), Box::new(b))),
                Box::new(RawExpr::Null(())),
                Box::new(a),
            )),
            Err(raw) => unsupported(format!("function nullif/{}", raw.len())),
        },
        // Any other function goes to the runner by name, which never resolves it to an
        // operator.
        _ => Ok(RawExpr::Call {
            func: name,
            args: raw,
        }),
    }
}

/// `COALESCE(a, b, c, ...)` as `coalesce(a, coalesce(b, ...))` (ISO 9075-2, 6.12).
fn coalesce(args: Vec<RawExpr>) -> Result<RawExpr> {
    let arity = args.len();
    let mut rev = args.into_iter().rev();
    match (rev.next(), arity) {
        (Some(last), 2..) => {
            Ok(rev.fold(last, |acc, a| RawExpr::Coalesce(Box::new(a), Box::new(acc))))
        }
        _ => unsupported(format!("function coalesce/{arity}")),
    }
}
