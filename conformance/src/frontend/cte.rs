//! `WITH` and `WITH RECURSIVE` CTE analysis, validation (PostgreSQL manual §7.8.2), and
//! translation into `RawPlan::LetRel` / `RawPlan::LetRec`.

use std::collections::HashSet;

use sqlparser::ast::{
    Cte, Distinct, Expr, GroupByExpr, JoinConstraint, JoinOperator, ObjectNamePart, OrderByKind,
    Query, Select, SelectItem, SetExpr, SetOperator, TableAlias, TableAliasColumnDef, TableFactor,
    TableWithJoins, With,
};

use super::expr::expr_any_subquery;
use super::query::{Env, clauses, set_operation, subquery, translate};
use super::scope::CteBinding;
use super::{Name, Result, fail, ident_name, refuse, unsupported};
use crate::raw::{DepJoinKind, JoinKind, RawPlan, SetOpKind};

/// A translated CTE binding: either non-recursive (`LetRel`) or recursive (`LetRec`).
pub(super) enum CtePlan {
    NonRec(RawPlan),
    Rec {
        all: bool,
        base: RawPlan,
        step: RawPlan,
    },
}

/// Wraps `body` in nested `RawPlan::LetRel` / `RawPlan::LetRec` nodes for `bound_plans`
/// (outermost first).
pub(super) fn wrap_ctes(bound_plans: Vec<CtePlan>, mut body: RawPlan) -> RawPlan {
    for cte in bound_plans.into_iter().rev() {
        body = match cte {
            CtePlan::NonRec(bound) => RawPlan::LetRel {
                bound: Box::new(bound),
                body: Box::new(body),
            },
            CtePlan::Rec { all, base, step } => RawPlan::LetRec {
                all,
                base: Box::new(base),
                step: Box::new(step),
                body: Box::new(body),
            },
        };
    }
    body
}

/// Whether an unqualified table name in `f` (or any nested subquery/join) matches a name in `names`.
fn table_factor_refs_any(names: &HashSet<Name>, f: &TableFactor) -> bool {
    match f {
        TableFactor::Table { name, .. } => {
            if name.0.len() == 1
                && let Some(ObjectNamePart::Identifier(ident)) = name.0.first()
            {
                names.contains(&ident_name(ident))
            } else {
                false
            }
        }
        TableFactor::Derived { subquery, .. } => query_refs_any(names, subquery),
        TableFactor::NestedJoin {
            table_with_joins, ..
        } => table_with_joins_refs_any(names, table_with_joins),
        TableFactor::TableFunction { .. }
        | TableFactor::UNNEST { .. }
        | TableFactor::JsonTable { .. }
        | TableFactor::OpenJsonTable { .. }
        | TableFactor::Pivot { .. }
        | TableFactor::Unpivot { .. }
        | TableFactor::MatchRecognize { .. }
        | TableFactor::Function { .. }
        | TableFactor::XmlTable { .. }
        | TableFactor::SemanticView { .. }
        | TableFactor::UnpivotExpr { .. } => false,
    }
}

fn table_with_joins_refs_any(names: &HashSet<Name>, twj: &TableWithJoins) -> bool {
    table_factor_refs_any(names, &twj.relation)
        || twj.joins.iter().any(|j| {
            table_factor_refs_any(names, &j.relation) || join_op_refs_any(names, &j.join_operator)
        })
}

fn join_constraint_refs_any(names: &HashSet<Name>, c: &JoinConstraint) -> bool {
    match c {
        JoinConstraint::On(e) => expr_any_subquery(e, &|q| query_refs_any(names, q)),
        JoinConstraint::Using(_)
        | JoinConstraint::UsingAlias(..)
        | JoinConstraint::Natural
        | JoinConstraint::None => false,
    }
}

fn join_op_refs_any(names: &HashSet<Name>, op: &JoinOperator) -> bool {
    match op {
        JoinOperator::Join(c)
        | JoinOperator::Inner(c)
        | JoinOperator::Left(c)
        | JoinOperator::LeftOuter(c)
        | JoinOperator::Right(c)
        | JoinOperator::RightOuter(c)
        | JoinOperator::FullOuter(c)
        | JoinOperator::CrossJoin(c)
        | JoinOperator::Semi(c)
        | JoinOperator::LeftSemi(c)
        | JoinOperator::RightSemi(c)
        | JoinOperator::Anti(c)
        | JoinOperator::LeftAnti(c)
        | JoinOperator::RightAnti(c)
        | JoinOperator::StraightJoin(c) => join_constraint_refs_any(names, c),
        JoinOperator::AsOf {
            match_condition,
            constraint,
        } => {
            expr_any_subquery(match_condition, &|q| query_refs_any(names, q))
                || join_constraint_refs_any(names, constraint)
        }
        JoinOperator::CrossApply
        | JoinOperator::OuterApply
        | JoinOperator::ArrayJoin
        | JoinOperator::LeftArrayJoin
        | JoinOperator::InnerArrayJoin => false,
    }
}

fn select_refs_any(names: &HashSet<Name>, s: &Select) -> bool {
    let check_e = |e: &Expr| expr_any_subquery(e, &|q| query_refs_any(names, q));
    s.from
        .iter()
        .any(|twj| table_with_joins_refs_any(names, twj))
        || s.selection.as_ref().is_some_and(check_e)
        || s.having.as_ref().is_some_and(check_e)
        || s.qualify.as_ref().is_some_and(check_e)
        || s.projection.iter().any(|item| match item {
            SelectItem::UnnamedExpr(e)
            | SelectItem::ExprWithAlias { expr: e, .. }
            | SelectItem::ExprWithAliases { expr: e, .. } => check_e(e),
            SelectItem::QualifiedWildcard(..) | SelectItem::Wildcard(_) => false,
        })
        || match &s.group_by {
            GroupByExpr::Expressions(es, _) => es.iter().any(check_e),
            GroupByExpr::All(_) => false,
        }
        || match &s.distinct {
            Some(Distinct::On(es)) => es.iter().any(check_e),
            Some(Distinct::Distinct | Distinct::All) | None => false,
        }
}

fn set_expr_refs_any(names: &HashSet<Name>, s: &SetExpr) -> bool {
    match s {
        SetExpr::Select(sel) => select_refs_any(names, sel),
        SetExpr::Query(q) => query_refs_any(names, q),
        SetExpr::SetOperation { left, right, .. } => {
            set_expr_refs_any(names, left) || set_expr_refs_any(names, right)
        }
        SetExpr::Values(v) => v.rows.iter().any(|row| {
            row.content
                .iter()
                .any(|e| expr_any_subquery(e, &|q| query_refs_any(names, q)))
        }),
        SetExpr::Insert(_)
        | SetExpr::Update(_)
        | SetExpr::Delete(_)
        | SetExpr::Merge(_)
        | SetExpr::Table(_) => false,
    }
}

fn query_refs_any(names: &HashSet<Name>, q: &Query) -> bool {
    if names.is_empty() {
        return false;
    }
    let mut active = names.clone();
    if let Some(with) = &q.with {
        for cte in &with.cte_tables {
            let cte_name = ident_name(&cte.alias.name);
            if with.recursive {
                active.remove(&cte_name);
                if query_refs_any(&active, &cte.query) {
                    return true;
                }
            } else {
                if query_refs_any(&active, &cte.query) {
                    return true;
                }
                active.remove(&cte_name);
            }
        }
    }
    if active.is_empty() {
        return false;
    }
    let check_e = |e: &Expr| expr_any_subquery(e, &|sub| query_refs_any(&active, sub));
    set_expr_refs_any(&active, &q.body)
        || q.order_by.as_ref().is_some_and(|ob| match &ob.kind {
            OrderByKind::Expressions(es) => es.iter().any(|o| check_e(&o.expr)),
            OrderByKind::All(_) => false,
        })
}

fn set_expr_refs_cte(name: &str, s: &SetExpr) -> bool {
    let mut set = HashSet::with_capacity(1);
    set.insert(name.to_owned());
    set_expr_refs_any(&set, s)
}

fn query_refs_cte(name: &str, q: &Query) -> bool {
    let mut set = HashSet::with_capacity(1);
    set.insert(name.to_owned());
    query_refs_any(&set, q)
}

/// Whether `cte_name` appears inside any derived table (`FROM (SELECT ...) sub`) in `s`.
/// PostgreSQL forbids recursive references inside subqueries, including `FROM` derived tables.
fn table_factor_has_derived_ref(names: &HashSet<Name>, f: &TableFactor) -> bool {
    match f {
        TableFactor::Derived { subquery, .. } => query_refs_any(names, subquery),
        TableFactor::NestedJoin {
            table_with_joins, ..
        } => {
            table_factor_has_derived_ref(names, &table_with_joins.relation)
                || table_with_joins
                    .joins
                    .iter()
                    .any(|j| table_factor_has_derived_ref(names, &j.relation))
        }
        TableFactor::Table { .. }
        | TableFactor::TableFunction { .. }
        | TableFactor::UNNEST { .. }
        | TableFactor::JsonTable { .. }
        | TableFactor::OpenJsonTable { .. }
        | TableFactor::Pivot { .. }
        | TableFactor::Unpivot { .. }
        | TableFactor::MatchRecognize { .. }
        | TableFactor::Function { .. }
        | TableFactor::XmlTable { .. }
        | TableFactor::SemanticView { .. }
        | TableFactor::UnpivotExpr { .. } => false,
    }
}

fn set_expr_has_derived_ref(name: &str, s: &SetExpr) -> bool {
    fn go(names: &HashSet<Name>, s: &SetExpr) -> bool {
        match s {
            SetExpr::Select(sel) => sel.from.iter().any(|twj| {
                table_factor_has_derived_ref(names, &twj.relation)
                    || twj
                        .joins
                        .iter()
                        .any(|j| table_factor_has_derived_ref(names, &j.relation))
            }),
            SetExpr::Query(q) => go(names, &q.body),
            SetExpr::SetOperation { left, right, .. } => go(names, left) || go(names, right),
            SetExpr::Values(_)
            | SetExpr::Insert(_)
            | SetExpr::Update(_)
            | SetExpr::Delete(_)
            | SetExpr::Merge(_)
            | SetExpr::Table(_) => false,
        }
    }
    let mut set = HashSet::with_capacity(1);
    set.insert(name.to_owned());
    go(&set, s)
}

/// Validates PostgreSQL's structural restrictions on the recursive term of a `WITH RECURSIVE`
/// CTE (PG manual §7.8.2) and returns the number of references to `target` (the self CTE).
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive match over RawPlan variants"
)]
fn validate_rec_step(cte_name: &str, p: &RawPlan, target: usize) -> Result<usize> {
    match p {
        RawPlan::Scan(_) => Ok(0),
        RawPlan::RelRef { depth } => Ok(usize::from(*depth == target)),
        RawPlan::Values { rows, .. } => {
            if rows.iter().flatten().any(|e| e.refs_rel(target)) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            Ok(0)
        }
        RawPlan::Filter { input, pred } => {
            if pred.refs_rel(target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            validate_rec_step(cte_name, input, target)
        }
        RawPlan::Project { input, exprs } => {
            if exprs.iter().any(|e| e.refs_rel(target)) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            validate_rec_step(cte_name, input, target)
        }
        RawPlan::Distinct(input) => {
            if input.refs_rel(target) {
                return fail(format!(
                    "DISTINCT is not implemented in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Aggregate { input, .. } => {
            if input.refs_rel(target) {
                return fail(format!(
                    "aggregate functions and GROUP BY are not allowed in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Window { input, .. } => {
            if input.refs_rel(target) {
                return fail(format!(
                    "window functions are not allowed in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Limit { input, .. } => {
            if input.refs_rel(target) {
                return fail(format!(
                    "ORDER BY / LIMIT / OFFSET are not allowed in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Join {
            kind,
            left,
            right,
            on,
        } => {
            if on.refs_rel(target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            match kind {
                JoinKind::Inner => Ok(validate_rec_step(cte_name, left, target)?
                    + validate_rec_step(cte_name, right, target)?),
                JoinKind::Left => {
                    if right.refs_rel(target) {
                        return fail(format!(
                            "recursive reference to query {cte_name} must not appear within an outer join"
                        ));
                    }
                    validate_rec_step(cte_name, left, target)
                }
                JoinKind::Full => {
                    if left.refs_rel(target) || right.refs_rel(target) {
                        return fail(format!(
                            "recursive reference to query {cte_name} must not appear within an outer join"
                        ));
                    }
                    Ok(0)
                }
            }
        }
        RawPlan::DepJoin {
            kind,
            left,
            right,
            on,
        } => {
            if on.refs_rel(target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            match kind {
                DepJoinKind::Inner => Ok(validate_rec_step(cte_name, left, target)?
                    + validate_rec_step(cte_name, right, target)?),
                DepJoinKind::Left => {
                    if right.refs_rel(target) {
                        return fail(format!(
                            "recursive reference to query {cte_name} must not appear within an outer join"
                        ));
                    }
                    validate_rec_step(cte_name, left, target)
                }
            }
        }
        RawPlan::SetOp {
            op, left, right, ..
        } => match op {
            SetOpKind::Union => Ok(validate_rec_step(cte_name, left, target)?
                + validate_rec_step(cte_name, right, target)?),
            SetOpKind::Intersect | SetOpKind::Except => {
                if left.refs_rel(target) || right.refs_rel(target) {
                    return fail(format!(
                        "recursive query {cte_name} does not have the form non-recursive-term UNION [ALL] recursive-term"
                    ));
                }
                Ok(0)
            }
        },
        RawPlan::LetRel { bound, body } => Ok(validate_rec_step(cte_name, bound, target)?
            + validate_rec_step(cte_name, body, target + 1)?),
        RawPlan::LetRec {
            base, step, body, ..
        } => Ok(validate_rec_step(cte_name, base, target)?
            + validate_rec_step(cte_name, step, target + 1)?
            + validate_rec_step(cte_name, body, target + 1)?),
    }
}

/// Applies CTE column aliases (supporting partial alias lists, matching PostgreSQL) to `columns`.
fn apply_cte_aliases(
    cte_name: &str,
    mut columns: Vec<Option<Name>>,
    alias_cols: &[TableAliasColumnDef],
) -> Result<Vec<Option<Name>>> {
    if alias_cols.len() > columns.len() {
        return fail(format!(
            "WITH query {cte_name} has {} columns available but {} columns specified",
            columns.len(),
            alias_cols.len()
        ));
    }
    for (slot, TableAliasColumnDef { name, data_type }) in columns.iter_mut().zip(alias_cols.iter())
    {
        refuse(data_type.is_some(), "typed column alias")?;
        *slot = Some(ident_name(name));
    }
    Ok(columns)
}

/// Translates a self-referencing CTE inside `WITH RECURSIVE`, pushing its binding onto `inner_env`.
fn translate_rec_cte(
    inner_env: &mut Env<'_>,
    cte_name: &str,
    alias_cols: &[TableAliasColumnDef],
    query: &Query,
) -> Result<CtePlan> {
    let qc = clauses(query)?;
    refuse(qc.with.is_some(), "nested with in recursive cte")?;
    refuse(
        qc.order_by.is_some() || qc.limit_clause.is_some() || qc.fetch.is_some(),
        "order by or limit in recursive cte",
    )?;
    let body_expr = unwrap_bare_query(qc.body)?;
    let SetExpr::SetOperation {
        op: SetOperator::Union,
        set_quantifier,
        left,
        right,
    } = body_expr
    else {
        return fail(format!(
            "recursive query {cte_name} does not have the form non-recursive-term UNION [ALL] recursive-term"
        ));
    };
    let (_, all) = set_operation(SetOperator::Union, *set_quantifier)?;
    if set_expr_refs_cte(cte_name, left) {
        return fail(format!(
            "recursive reference to query {cte_name} must not appear in its non-recursive term"
        ));
    }
    if set_expr_has_derived_ref(cte_name, right) {
        return fail(format!(
            "recursive reference to query {cte_name} must not appear within a subquery"
        ));
    }
    let base = translate(inner_env, left)?.finish();
    let columns = apply_cte_aliases(cte_name, base.names, alias_cols)?;
    let base_width = columns.len();
    inner_env.ctes.push(CteBinding {
        name: cte_name.to_owned(),
        columns,
    });
    let step = translate(inner_env, right)?.finish();
    if base_width != step.names.len() {
        return fail(format!(
            "recursive query {cte_name} has {base_width} columns in non-recursive term and {} in recursive term",
            step.names.len()
        ));
    }
    let refs = validate_rec_step(cte_name, &step.plan, 0)?;
    if refs > 1 {
        return fail(format!(
            "recursive reference to query {cte_name} must not appear more than once"
        ));
    }
    Ok(CtePlan::Rec {
        all,
        base: base.plan,
        step: step.plan,
    })
}

/// Translates an optional `WITH` or `WITH RECURSIVE` clause into `(bound_plans, inner_env)`.
///
/// Refuses unsupported CTE clauses as `unsupported`; rejects duplicate CTE names within one
/// `WITH` clause, CTE column alias lists wider than the CTE query, and ill-formed recursive
/// CTEs as `fail` (matching PostgreSQL §7.8.2).
pub(super) fn translate_with<'a>(
    env: &Env<'a>,
    with: Option<&With>,
) -> Result<(Vec<CtePlan>, Env<'a>)> {
    let mut inner_env = Env {
        cat: env.cat,
        outer: env.outer.clone(),
        ctes: env.ctes.clone(),
        param_count: env.param_count,
    };
    let Some(With {
        with_token: _,
        recursive,
        cte_tables,
    }) = with
    else {
        return Ok((Vec::new(), inner_env));
    };
    let all_names: Vec<Name> = cte_tables
        .iter()
        .map(|cte| ident_name(&cte.alias.name))
        .collect();
    let mut bound_plans = Vec::with_capacity(cte_tables.len());
    let mut seen: HashSet<Name> = HashSet::with_capacity(cte_tables.len());
    for (idx, cte) in cte_tables.iter().enumerate() {
        let Cte {
            alias,
            query,
            from,
            closing_paren_token: _,
            materialized: _,
        } = cte;
        refuse(from.is_some(), "cte FROM")?;
        let TableAlias {
            explicit: _,
            name,
            columns: alias_cols,
            at,
        } = alias;
        refuse(at.is_some(), "cte alias AT")?;
        let cte_name = ident_name(name);
        if !seen.insert(cte_name.clone()) {
            return fail(format!(
                "WITH query name {cte_name} specified more than once"
            ));
        }
        if *recursive {
            let later: HashSet<Name> = all_names
                .get(idx + 1..)
                .unwrap_or_default()
                .iter()
                .cloned()
                .collect();
            if query_refs_any(&later, query) {
                return unsupported("forward or mutually recursive cte");
            }
            if query_refs_cte(&cte_name, query) {
                bound_plans.push(translate_rec_cte(
                    &mut inner_env,
                    &cte_name,
                    alias_cols,
                    query,
                )?);
                continue;
            }
        }
        let body = subquery(&inner_env, query)?;
        let columns = apply_cte_aliases(&cte_name, body.names, alias_cols)?;
        bound_plans.push(CtePlan::NonRec(body.plan));
        inner_env.ctes.push(CteBinding {
            name: cte_name,
            columns,
        });
    }
    Ok((bound_plans, inner_env))
}

/// Unwraps bare parenthesized `SetExpr::Query(q)` wrappers that carry no clauses, rejecting any
/// inner `WITH` / `ORDER BY` / `LIMIT` / `OFFSET` on a recursive CTE wrapper as `unsupported`.
fn unwrap_bare_query(mut s: &SetExpr) -> Result<&SetExpr> {
    while let SetExpr::Query(q) = s {
        let qc = clauses(q)?;
        refuse(qc.with.is_some(), "nested with in recursive cte")?;
        refuse(
            qc.order_by.is_some() || qc.limit_clause.is_some() || qc.fetch.is_some(),
            "order by or limit in recursive cte",
        )?;
        s = qc.body;
    }
    Ok(s)
}
