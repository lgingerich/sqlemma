//! Queries: `SELECT`, `FROM`, `UNION ALL`, `VALUES` and the root's `ORDER BY`/`LIMIT`/`OFFSET`.

use std::collections::HashSet;
use std::rc::Rc;

use sqlparser::ast::{
    Cte, Distinct, Expr, Fetch, Function, FunctionArg, FunctionArgExpr, FunctionArguments,
    GroupByExpr, Join, JoinConstraint, JoinOperator, LimitClause, ObjectNamePart, Offset, OrderBy,
    OrderByExpr, OrderByKind, OrderByOptions, OrderBySort, Query, Select, SelectFlavor, SelectItem,
    SelectItemQualifiedWildcardKind, SetExpr, SetOperator, SetQuantifier, TableAlias,
    TableAliasColumnDef, TableFactor, TableWithJoins, Values, WildcardAdditionalOptions, With,
};

use super::agg::AggBuilder;
use super::expr::{
    ExprCtx, contains_aggregate, expr, expr_any_subquery, expr_in, integer_constant,
    is_non_integer_constant,
};
use super::scope::{CteBinding, Expanded, Scope};
use super::win::WinBuilder;
use super::{Catalog, Name, Result, fail, ident_name, object_name, refuse, unsupported};
use crate::raw::{DepJoinKind, JoinKind, Literal, RawExpr, RawPlan, RawQuery, SetOpKind, SortKey};
use crate::util::variant_name;

/// A translated query expression: its plan and the names of its output columns.
struct Body {
    plan: RawPlan,
    names: Vec<Option<Name>>,
}

/// A translated query expression before its projection is fixed: a `SELECT` keeps its parts,
/// so that the root can sort by expressions it does not return.
enum Translated {
    Select(Box<SelectParts>),
    Other(Body),
}

impl Translated {
    fn finish(self) -> Body {
        match self {
            Translated::Select(parts) => {
                let names = parts.names.clone();
                Body {
                    plan: parts.finish(Vec::new()),
                    names,
                }
            }
            Translated::Other(body) => body,
        }
    }
}

/// The clauses of a `Query` that Core knows, after refusing the others.
struct Clauses<'a> {
    with: Option<&'a With>,
    body: &'a SetExpr,
    order_by: Option<&'a OrderBy>,
    limit_clause: Option<&'a LimitClause>,
    fetch: Option<&'a Fetch>,
}

fn clauses(q: &Query) -> Result<Clauses<'_>> {
    let Query {
        with,
        body,
        order_by,
        limit_clause,
        fetch,
        locks,
        for_clause,
        settings,
        format_clause,
        pipe_operators,
    } = q;
    refuse(!locks.is_empty(), "locking clause")?;
    refuse(for_clause.is_some(), "for clause")?;
    refuse(settings.is_some(), "settings")?;
    refuse(format_clause.is_some(), "format clause")?;
    refuse(!pipe_operators.is_empty(), "pipe operator")?;
    Ok(Clauses {
        with: with.as_ref(),
        body,
        order_by: order_by.as_ref(),
        limit_clause: limit_clause.as_ref(),
        fetch: fetch.as_ref(),
    })
}

/// What a query level is translated in: the catalog, the scope of the enclosing query level when
/// the query is a subquery of an expression (`None` at the root and in statements), the
/// non-recursive CTEs in scope (outermost first), and the number of statement parameters (`$1..$N`)
/// bound in the query's outermost row frame.
struct Env<'a> {
    cat: &'a Catalog,
    outer: Option<Rc<Scope>>,
    ctes: Vec<CteBinding>,
    param_count: usize,
}

impl Env<'_> {
    fn ctes_rc(&self) -> Rc<[CteBinding]> {
        self.ctes.clone().into()
    }

    /// Look up a CTE by name, innermost first. Returns `(depth, columns)` where `depth = 0` is
    /// the innermost CTE in scope.
    fn lookup_cte(&self, name: &str) -> Option<(usize, &[Option<Name>])> {
        self.ctes
            .iter()
            .rev()
            .enumerate()
            .find(|(_, cte)| cte.name == name)
            .map(|(depth, cte)| (depth, cte.columns.as_slice()))
    }
}

/// A translated CTE binding: either non-recursive (`LetRel`) or recursive (`LetRec`).
enum CtePlan {
    NonRec(RawPlan),
    Rec {
        all: bool,
        base: RawPlan,
        step: RawPlan,
    },
}

/// Wraps `body` in nested `RawPlan::LetRel` / `RawPlan::LetRec` nodes for `bound_plans`
/// (outermost first).
fn wrap_ctes(bound_plans: Vec<CtePlan>, mut body: RawPlan) -> RawPlan {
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

/// Whether `e` contains any `RawPlan::RelRef { depth: target }` (inside a subquery).
fn raw_expr_refs_rel(e: &RawExpr, target: usize) -> bool {
    match e {
        RawExpr::Col { .. } | RawExpr::Lit(_) | RawExpr::Null(()) => false,
        RawExpr::Op { args, .. } | RawExpr::Call { args, .. } => {
            args.iter().any(|a| raw_expr_refs_rel(a, target))
        }
        RawExpr::Cast { expr: a, .. } | RawExpr::Not(a) | RawExpr::IsNull(a) => {
            raw_expr_refs_rel(a, target)
        }
        RawExpr::And(a, b)
        | RawExpr::Or(a, b)
        | RawExpr::Coalesce(a, b)
        | RawExpr::Eq(a, b)
        | RawExpr::NotDistinct(a, b) => {
            raw_expr_refs_rel(a, target) || raw_expr_refs_rel(b, target)
        }
        RawExpr::Ite(a, b, c) => {
            raw_expr_refs_rel(a, target)
                || raw_expr_refs_rel(b, target)
                || raw_expr_refs_rel(c, target)
        }
        RawExpr::InList { expr: a, list } => {
            raw_expr_refs_rel(a, target) || list.iter().any(|x| raw_expr_refs_rel(x, target))
        }
        RawExpr::Scalar { plan, .. } => raw_plan_refs_rel(plan, target),
        RawExpr::Quant { plan, pred, .. } => {
            raw_plan_refs_rel(plan, target) || raw_expr_refs_rel(pred, target)
        }
    }
}

/// Whether `p` contains any `RawPlan::RelRef { depth: target }`.
fn raw_plan_refs_rel(p: &RawPlan, target: usize) -> bool {
    match p {
        RawPlan::Scan(_) => false,
        RawPlan::RelRef { depth } => *depth == target,
        RawPlan::Values { rows, .. } => rows.iter().flatten().any(|e| raw_expr_refs_rel(e, target)),
        RawPlan::Filter { input, pred } => {
            raw_plan_refs_rel(input, target) || raw_expr_refs_rel(pred, target)
        }
        RawPlan::Project { input, exprs } => {
            raw_plan_refs_rel(input, target) || exprs.iter().any(|e| raw_expr_refs_rel(e, target))
        }
        RawPlan::Distinct(input)
        | RawPlan::Limit { input, .. }
        | RawPlan::Aggregate { input, .. }
        | RawPlan::Window { input, .. } => raw_plan_refs_rel(input, target),
        RawPlan::Join {
            left, right, on, ..
        }
        | RawPlan::DepJoin {
            left, right, on, ..
        } => {
            raw_plan_refs_rel(left, target)
                || raw_plan_refs_rel(right, target)
                || raw_expr_refs_rel(on, target)
        }
        RawPlan::SetOp { left, right, .. } => {
            raw_plan_refs_rel(left, target) || raw_plan_refs_rel(right, target)
        }
        RawPlan::LetRel { bound, body } => {
            raw_plan_refs_rel(bound, target) || raw_plan_refs_rel(body, target + 1)
        }
        RawPlan::LetRec {
            base, step, body, ..
        } => {
            raw_plan_refs_rel(base, target)
                || raw_plan_refs_rel(step, target + 1)
                || raw_plan_refs_rel(body, target + 1)
        }
    }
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
            if rows.iter().flatten().any(|e| raw_expr_refs_rel(e, target)) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            Ok(0)
        }
        RawPlan::Filter { input, pred } => {
            if raw_expr_refs_rel(pred, target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            validate_rec_step(cte_name, input, target)
        }
        RawPlan::Project { input, exprs } => {
            if exprs.iter().any(|e| raw_expr_refs_rel(e, target)) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            validate_rec_step(cte_name, input, target)
        }
        RawPlan::Distinct(input) => {
            if raw_plan_refs_rel(input, target) {
                return fail(format!(
                    "DISTINCT is not implemented in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Aggregate { input, .. } => {
            if raw_plan_refs_rel(input, target) {
                return fail(format!(
                    "aggregate functions and GROUP BY are not allowed in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Window { input, .. } => {
            if raw_plan_refs_rel(input, target) {
                return fail(format!(
                    "window functions are not allowed in recursive query {cte_name}"
                ));
            }
            Ok(0)
        }
        RawPlan::Limit { input, .. } => {
            if raw_plan_refs_rel(input, target) {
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
            if raw_expr_refs_rel(on, target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            match kind {
                JoinKind::Inner => Ok(validate_rec_step(cte_name, left, target)?
                    + validate_rec_step(cte_name, right, target)?),
                JoinKind::Left => {
                    if raw_plan_refs_rel(right, target) {
                        return fail(format!(
                            "recursive reference to query {cte_name} must not appear within an outer join"
                        ));
                    }
                    validate_rec_step(cte_name, left, target)
                }
                JoinKind::Full => {
                    if raw_plan_refs_rel(left, target) || raw_plan_refs_rel(right, target) {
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
            if raw_expr_refs_rel(on, target) {
                return fail(format!(
                    "recursive reference to query {cte_name} must not appear within a subquery"
                ));
            }
            match kind {
                DepJoinKind::Inner => Ok(validate_rec_step(cte_name, left, target)?
                    + validate_rec_step(cte_name, right, target)?),
                DepJoinKind::Left => {
                    if raw_plan_refs_rel(right, target) {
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
                if raw_plan_refs_rel(left, target) || raw_plan_refs_rel(right, target) {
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
fn translate_with<'a>(env: &Env<'a>, with: Option<&With>) -> Result<(Vec<CtePlan>, Env<'a>)> {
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

/// Translates a query at the root, where `ORDER BY`, `LIMIT` and `OFFSET` are allowed.
pub(crate) fn root(cat: &Catalog, q: &Query) -> Result<RawQuery> {
    root_with_params(cat, q, &[])
}

/// Translates a query at the root with statement parameter types `params` (`$1..$N`).
pub(crate) fn root_with_params(
    cat: &Catalog,
    q: &Query,
    params: &[crate::raw::TypeName],
) -> Result<RawQuery> {
    let env = Env {
        cat,
        outer: None,
        ctes: Vec::new(),
        param_count: params.len(),
    };
    let c = clauses(q)?;
    let (bound_plans, inner_env) = translate_with(&env, c.with)?;
    let (fetch, offset) = window(c.limit_clause, c.fetch)?;
    let items = order_items(c.order_by)?;
    let mut order = Vec::with_capacity(items.len());
    let (plan, width) = match translate(&inner_env, c.body)? {
        Translated::Select(mut parts) => {
            let mut extra = Vec::new();
            for (e, options) in items {
                order.push(sort_key(parts.sort_column(cat, e, &mut extra)?, options)?);
            }
            let width = parts.exprs.len();
            (parts.finish(extra), width)
        }
        Translated::Other(body) => {
            for (e, options) in items {
                // Two output columns are never the same column here.
                let col = output_column(&body.names, |_, _| false, e)?;
                let Some(col) = col else {
                    return unsupported("order by non-output column with set operation");
                };
                order.push(sort_key(col, options)?);
            }
            (body.plan, body.names.len())
        }
    };
    let plan = wrap_ctes(bound_plans, plan);
    Ok(RawQuery {
        params: params.to_vec(),
        plan,
        order,
        fetch,
        offset,
        width,
    })
}

/// Translates a query below the root (a derived table or a parenthesized set operand).
fn subquery(env: &Env<'_>, q: &Query) -> Result<Body> {
    let c = clauses(q)?;
    let (bound_plans, inner_env) = translate_with(env, c.with)?;
    let (fetch, offset) = window(c.limit_clause, c.fetch)?;
    let items = order_items(c.order_by)?;
    if items.is_empty() && fetch.is_none() && offset == 0 {
        let mut body = translate(&inner_env, c.body)?.finish();
        body.plan = wrap_ctes(bound_plans, body.plan);
        return Ok(body);
    }
    let mut order = Vec::with_capacity(items.len());
    let (plan, names, has_extra) = match translate(&inner_env, c.body)? {
        Translated::Select(mut parts) => {
            let mut extra = Vec::new();
            for (e, options) in items {
                order.push(sort_key(
                    parts.sort_column(env.cat, e, &mut extra)?,
                    options,
                )?);
            }
            let names = parts.names.clone();
            let has_extra = !extra.is_empty();
            (parts.finish(extra), names, has_extra)
        }
        Translated::Other(body) => {
            for (e, options) in items {
                let col = output_column(&body.names, |_, _| false, e)?;
                let Some(col) = col else {
                    return unsupported("order by non-output column with set operation");
                };
                order.push(sort_key(col, options)?);
            }
            (body.plan, body.names, false)
        }
    };
    let limited = RawPlan::Limit {
        input: Box::new(plan),
        order,
        fetch,
        offset,
    };
    let plan = if has_extra {
        RawPlan::Project {
            input: Box::new(limited),
            exprs: (0..names.len()).map(RawExpr::col).collect(),
        }
    } else {
        limited
    };
    let plan = wrap_ctes(bound_plans, plan);
    Ok(Body { plan, names })
}

/// Translates a subquery of an expression whose query level `outer` names, with its arity. Its
/// plan's node expressions read that level's row one frame out (`SPEC.md` §6.4).
pub(crate) fn expression_subquery(
    cat: &Catalog,
    outer: Rc<Scope>,
    q: &Query,
) -> Result<(RawPlan, usize)> {
    let ctes = outer.ctes().to_vec();
    let param_count = outer.param_count();
    let body = subquery(
        &Env {
            cat,
            outer: Some(outer),
            ctes,
            param_count,
        },
        q,
    )?;
    let arity = body.names.len();
    Ok((body.plan, arity))
}

fn translate(env: &Env<'_>, s: &SetExpr) -> Result<Translated> {
    match s {
        SetExpr::Select(select) => Ok(Translated::Select(Box::new(select_parts(env, select)?))),
        SetExpr::Query(q) => Ok(Translated::Other(subquery(env, q)?)),
        SetExpr::SetOperation {
            left,
            op,
            set_quantifier,
            right,
        } => {
            let (kind, all) = set_operation(*op, *set_quantifier)?;
            let left = translate(env, left)?.finish();
            let right = translate(env, right)?.finish();
            if left.names.len() != right.names.len() {
                return fail("set operation sides differ in arity");
            }
            Ok(Translated::Other(Body {
                plan: RawPlan::SetOp {
                    op: kind,
                    all,
                    left: Box::new(left.plan),
                    right: Box::new(right.plan),
                },
                names: left.names,
            }))
        }
        SetExpr::Values(values) => {
            let (plan, arity) = values_plan(env, values)?;
            // PostgreSQL assigns default column names `column1`, `column2`, ... to bare `VALUES`
            // lists (PostgreSQL manual §7.7).
            let names = (1..=arity).map(|i| Some(format!("column{i}"))).collect();
            Ok(Translated::Other(Body { plan, names }))
        }
        SetExpr::Insert(_)
        | SetExpr::Update(_)
        | SetExpr::Delete(_)
        | SetExpr::Merge(_)
        | SetExpr::Table(_) => unsupported(format!("query body {}", variant_name(s))),
    }
}

/// Translates SQL set operations (`UNION`, `INTERSECT`, `EXCEPT`, each `ALL` or `DISTINCT`).
fn set_operation(op: SetOperator, quantifier: SetQuantifier) -> Result<(SetOpKind, bool)> {
    let all = match quantifier {
        SetQuantifier::All => true,
        SetQuantifier::None | SetQuantifier::Distinct => false,
        SetQuantifier::ByName | SetQuantifier::AllByName | SetQuantifier::DistinctByName => {
            return unsupported("set operation by name");
        }
    };
    let kind = match op {
        SetOperator::Union => SetOpKind::Union,
        SetOperator::Intersect => SetOpKind::Intersect,
        SetOperator::Except => SetOpKind::Except,
        SetOperator::Minus => return unsupported("minus"),
    };
    Ok((kind, all))
}

/// A `VALUES` list as a plan, with its arity. Its rows are evaluated in the plan's own context,
/// with no row of their own (`SPEC.md` §4.3): in a subquery of an expression, depth 0 is the
/// enclosing level's row, so the rows resolve names in that level's scope directly.
fn values_plan(env: &Env<'_>, values: &Values) -> Result<(RawPlan, usize)> {
    let Values {
        explicit_row,
        value_keyword,
        rows,
    } = values;
    refuse(*explicit_row, "values ROW")?;
    refuse(*value_keyword, "values VALUE")?;
    let arity = rows.first().map_or(0, |row| row.content.len());
    let context = env
        .outer
        .as_deref()
        .map_or_else(|| Scope::values_root(env.param_count), Clone::clone)
        .with_ctes(env.ctes_rc());
    let mut raw = Vec::with_capacity(rows.len());
    for row in rows {
        if row.content.len() != arity {
            return fail("values rows differ in arity");
        }
        raw.push(
            row.content
                .iter()
                .map(|e| expr(env.cat, &context, e))
                .collect::<Result<Vec<_>>>()?,
        );
    }
    Ok((RawPlan::Values { arity, rows: raw }, arity))
}

/// Whether a `SELECT` evaluates over its `FROM`/`WHERE` rows directly or through an
/// `Aggregate` node.
enum SelectBody {
    Plain { input: RawPlan, scope: Scope },
    Aggregated(AggBuilder),
}

/// A translated `SELECT` before its projection is built, so that the root can add `ORDER BY`
/// expressions to it.
struct SelectParts {
    body: SelectBody,
    win: WinBuilder,
    /// The select-list expressions over the `SelectBody` (and `WinBuilder`) output.
    exprs: Vec<RawExpr>,
    names: Vec<Option<Name>>,
    distinct: bool,
}

impl SelectParts {
    /// The projection of the select list followed by `extra`, under `distinct` if asked.
    fn finish(mut self, mut extra: Vec<RawExpr>) -> RawPlan {
        let (base_plan, base_width) = match self.body {
            SelectBody::Plain { input, scope } => (input, scope.len()),
            SelectBody::Aggregated(agg) => agg.finish_base(),
        };
        let input = if self.win.is_empty() {
            base_plan
        } else {
            self.win
                .finish(base_plan, base_width, &mut self.exprs, &mut extra)
        };
        let mut exprs = self.exprs;
        exprs.extend(extra);
        let project = RawPlan::Project {
            input: Box::new(input),
            exprs,
        };
        if self.distinct {
            RawPlan::Distinct(Box::new(project))
        } else {
            project
        }
    }

    /// The column of the full schema an `ORDER BY` expression sorts by: an ordinal, an output
    /// column name, a select-list expression, or else a new column appended to `extra`.
    fn sort_column(&mut self, cat: &Catalog, e: &Expr, extra: &mut Vec<RawExpr>) -> Result<usize> {
        let width = self.exprs.len();
        // Output columns of one name are the same column if they compute the same expression.
        let same = |i: usize, j: usize| self.exprs.get(i) == self.exprs.get(j);
        if let Some(col) = output_column(&self.names, same, e)? {
            return Ok(col);
        }
        let order_aliases: Vec<(Option<Name>, RawExpr)> = self
            .names
            .iter()
            .cloned()
            .zip(self.exprs.iter().cloned())
            .collect();
        let raw = match &mut self.body {
            SelectBody::Plain { scope, .. } => {
                let mut ctx = ExprCtx {
                    agg: None,
                    win: Some(&mut self.win),
                    order_aliases: &order_aliases,
                };
                expr_in(cat, scope, &mut ctx, e)?
            }
            SelectBody::Aggregated(agg) => {
                agg.translate_post_expr_with_win(cat, &mut self.win, &order_aliases, e)?
            }
        };
        if let Some(i) = self.exprs.iter().position(|x| *x == raw) {
            return Ok(i);
        }
        if let Some(j) = extra.iter().position(|x| *x == raw) {
            return Ok(width + j);
        }
        refuse(self.distinct, "order by non-output column with distinct")?;
        extra.push(raw);
        Ok(width + extra.len() - 1)
    }
}

/// The output column an `ORDER BY` expression names, by ordinal or by output name, among output
/// columns called `names`; `None` if it does neither. An ordinal is any integer constant, as
/// PostgreSQL reads one: under parentheses and minus signs too, so `ORDER BY -1` is the ordinal
/// -1 and out of range, never a constant sort key. Any other constant (`'x'`, `NULL`, `TRUE`,
/// `1.5`, `-1.5`) fails, as in PostgreSQL (`"non-integer constant in ORDER BY"`). Several columns
/// of the name are ambiguous unless `same` says each is the first one.
fn output_column(
    names: &[Option<Name>],
    same: impl Fn(usize, usize) -> bool,
    e: &Expr,
) -> Result<Option<usize>> {
    if let Some(k) = integer_constant(e) {
        return ordinal(k, names.len()).map(Some);
    }
    if is_non_integer_constant(e) {
        return fail("non-integer constant in order by");
    }
    let Expr::Identifier(ident) = e else {
        return Ok(None);
    };
    let name = ident_name(ident);
    let mut positions = names
        .iter()
        .enumerate()
        .filter(|(_, n)| n.as_deref() == Some(name.as_str()))
        .map(|(i, _)| i);
    let Some(first) = positions.next() else {
        return Ok(None);
    };
    if positions.all(|i| same(first, i)) {
        Ok(Some(first))
    } else {
        fail(format!("ambiguous output column {name}"))
    }
}

fn ordinal(k: i128, width: usize) -> Result<usize> {
    match usize::try_from(k) {
        Ok(k) if (1..=width).contains(&k) => Ok(k - 1),
        _ => fail(format!("order by ordinal {k} out of range")),
    }
}

fn order_items(order_by: Option<&OrderBy>) -> Result<Vec<(&Expr, &OrderByOptions)>> {
    let Some(OrderBy { kind, interpolate }) = order_by else {
        return Ok(Vec::new());
    };
    refuse(interpolate.is_some(), "order by INTERPOLATE")?;
    match kind {
        OrderByKind::All(_) => unsupported("order by all"),
        OrderByKind::Expressions(items) => items
            .iter()
            .map(
                |OrderByExpr {
                     expr,
                     options,
                     with_fill,
                 }| {
                    refuse(with_fill.is_some(), "order by WITH FILL")?;
                    Ok((expr, options))
                },
            )
            .collect(),
    }
}

/// A sort key. Without `NULLS FIRST`/`LAST`, PostgreSQL sorts NULLs as larger than any non-null
/// value (`NULLS LAST` for `ASC`, `NULLS FIRST` for `DESC`).
pub(crate) fn sort_key(col: usize, options: &OrderByOptions) -> Result<SortKey> {
    let desc = match &options.sort {
        None | Some(OrderBySort::Asc) => false,
        Some(OrderBySort::Desc) => true,
        Some(OrderBySort::Using(_)) => return unsupported("order by USING"),
    };
    Ok(SortKey {
        col,
        desc,
        nulls_first: options.nulls_first.unwrap_or(desc),
    })
}

/// A non-negative integer constant for `LIMIT`, `OFFSET` or `FETCH`. Negative integer constants
/// fail as PostgreSQL does (`"LIMIT must not be negative"` / `"OFFSET must not be negative"`),
/// while non-constant expressions remain `unsupported`.
fn window_count(e: &Expr, kind: &str, non_negative_kind: &str) -> Result<u64> {
    let Some(k) = integer_constant(e) else {
        return unsupported(format!("{kind} expression"));
    };
    if k < 0 {
        return fail(format!("{non_negative_kind} must not be negative"));
    }
    u64::try_from(k).map_or_else(|_| unsupported(format!("{kind} expression")), Ok)
}

/// The root's row window: `(fetch, offset)`.
fn window(limit: Option<&LimitClause>, fetch: Option<&Fetch>) -> Result<(Option<u64>, u64)> {
    let (mut count, offset) = match limit {
        None => (None, 0),
        Some(LimitClause::LimitOffset {
            limit,
            offset,
            limit_by,
        }) => {
            refuse(!limit_by.is_empty(), "limit by")?;
            let count = match limit {
                None => None,
                Some(e) => Some(window_count(e, "limit", "limit")?),
            };
            let offset = match offset {
                None => 0,
                Some(Offset { value, rows: _ }) => window_count(value, "offset", "offset")?,
            };
            (count, offset)
        }
        Some(LimitClause::OffsetCommaLimit { .. }) => return unsupported("limit with comma"),
    };
    if let Some(Fetch {
        with_ties,
        percent,
        quantity,
    }) = fetch
    {
        refuse(*with_ties, "fetch WITH TIES")?;
        refuse(*percent, "fetch PERCENT")?;
        if count.is_some() {
            return fail("both limit and fetch");
        }
        count = Some(match quantity {
            None => 1,
            Some(e) => window_count(e, "fetch", "limit")?,
        });
    }
    Ok((count, offset))
}

/// Refuses every clause of a `SELECT` outside Core. The full destructuring makes a new
/// `sqlparser` field a compile error here rather than a silently ignored clause.
fn refuse_select_clauses(select: &Select) -> Result<()> {
    let Select {
        select_token: _,
        optimizer_hints,
        distinct: _,
        select_modifiers,
        top,
        top_before_distinct: _,
        projection: _,
        exclude,
        into,
        from: _,
        lateral_views,
        prewhere,
        selection: _,
        connect_by,
        group_by,
        cluster_by,
        distribute_by,
        sort_by,
        having,
        named_window,
        qualify,
        window_before_qualify: _,
        value_table_mode,
        flavor,
    } = select;
    refuse(!optimizer_hints.is_empty(), "optimizer hint")?;
    refuse(select_modifiers.is_some(), "select modifier")?;
    refuse(top.is_some(), "select TOP")?;
    refuse(exclude.is_some(), "select EXCLUDE")?;
    refuse(into.is_some(), "select INTO")?;
    refuse(!lateral_views.is_empty(), "lateral view")?;
    refuse(prewhere.is_some(), "prewhere")?;
    refuse(!connect_by.is_empty(), "connect by")?;
    let _ = having;
    match group_by {
        GroupByExpr::Expressions(_, modifiers) if !modifiers.is_empty() => {
            return unsupported("group by modifier");
        }
        GroupByExpr::Expressions(..) => {}
        GroupByExpr::All(_) => return unsupported("group by all"),
    }
    refuse(
        !cluster_by.is_empty() || !distribute_by.is_empty() || !sort_by.is_empty(),
        "hive clauses",
    )?;
    refuse(!named_window.is_empty(), "window clause")?;
    refuse(qualify.is_some(), "qualify")?;
    refuse(value_table_mode.is_some(), "select AS VALUE")?;
    match flavor {
        SelectFlavor::Standard => Ok(()),
        SelectFlavor::FromFirst | SelectFlavor::FromFirstNoSelect => {
            unsupported("from-first select")
        }
    }
}

/// One expanded `SELECT` item: either an explicit AST expression or a column position from `*`,
/// paired with its output column name (if any) and whether that name is an explicit `AS` alias.
enum ExpandedItem<'a> {
    Expr(&'a Expr, Option<Name>, bool),
    Col(usize, Option<Name>),
}

/// Expand `SELECT` items (wildcards and expressions) against `scope`.
fn expand_projection<'a>(
    projection: &'a [SelectItem],
    has_from: bool,
    scope: &Scope,
) -> Result<Vec<ExpandedItem<'a>>> {
    let mut out = Vec::with_capacity(projection.len());
    for item in projection {
        let expanded: Expanded = match item {
            SelectItem::UnnamedExpr(e) => {
                out.push(ExpandedItem::Expr(e, implicit_name(e), false));
                continue;
            }
            SelectItem::ExprWithAlias { expr: e, alias } => {
                out.push(ExpandedItem::Expr(e, Some(ident_name(alias)), true));
                continue;
            }
            SelectItem::ExprWithAliases { .. } => {
                return unsupported("select item with several aliases");
            }
            SelectItem::Wildcard(options) => {
                plain_wildcard(options)?;
                if !has_from {
                    return fail("* without FROM");
                }
                scope.all()
            }
            SelectItem::QualifiedWildcard(kind, options) => {
                plain_wildcard(options)?;
                match kind {
                    SelectItemQualifiedWildcardKind::ObjectName(name) => {
                        scope.qualified_all(&object_name(name)?)?
                    }
                    SelectItemQualifiedWildcardKind::Expr(_) => {
                        return unsupported("wildcard on expression");
                    }
                }
            }
        };
        for (position, name) in expanded {
            out.push(ExpandedItem::Col(position, name.cloned()));
        }
    }
    Ok(out)
}

/// Maximum number of grouping sets expanded into a `UNION ALL` plan.
const MAX_GROUPING_SETS: usize = 64;

/// Expand `ROLLUP(g_1, ..., g_n)` into its `n + 1` prefix grouping sets (longest to empty).
fn expand_rollup<'a>(groups: &[Vec<&'a Expr>]) -> Result<Vec<Vec<&'a Expr>>> {
    if groups.len() + 1 > MAX_GROUPING_SETS {
        return unsupported("too many grouping sets");
    }
    let mut out = Vec::with_capacity(groups.len() + 1);
    for k in (0..=groups.len()).rev() {
        let mut set = Vec::new();
        for g in groups.iter().take(k) {
            set.extend_from_slice(g);
        }
        out.push(set);
    }
    Ok(out)
}

/// Expand `CUBE(g_1, ..., g_n)` into its `2^n` subset grouping sets (full to empty).
fn expand_cube<'a>(groups: &[Vec<&'a Expr>]) -> Result<Vec<Vec<&'a Expr>>> {
    let n = groups.len();
    let count = 1usize
        .checked_shl(u32::try_from(n).unwrap_or(u32::MAX))
        .filter(|&c| c <= MAX_GROUPING_SETS)
        .ok_or_else(|| super::Reject::Unsupported("too many grouping sets".into()))?;
    let mut out = Vec::with_capacity(count);
    for mask in (0..count).rev() {
        let mut set = Vec::new();
        for (i, g) in groups.iter().enumerate() {
            if (mask & (1usize << (n - 1 - i))) != 0 {
                set.extend_from_slice(g);
            }
        }
        out.push(set);
    }
    Ok(out)
}

/// Whether a nested grouping function call is `ROLLUP` or `CUBE`.
enum GroupingFnKind {
    Rollup,
    Cube,
}

/// If `f` is a nested `ROLLUP(...)` or `CUBE(...)` parsed as a function call inside
/// `GROUPING SETS (...)`, extract its kind and group-element slices.
fn nested_grouping_fn(f: &Function) -> Option<(GroupingFnKind, Vec<Vec<&Expr>>)> {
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
    if *uses_odbc_syntax
        || !matches!(parameters, FunctionArguments::None)
        || !within_group.is_empty()
        || filter.is_some()
        || null_treatment.is_some()
        || over.is_some()
    {
        return None;
    }
    let [ObjectNamePart::Identifier(ident)] = name.0.as_slice() else {
        return None;
    };
    if ident.quote_style.is_some() {
        return None;
    }
    let kind = match ident_name(ident).as_str() {
        "rollup" => GroupingFnKind::Rollup,
        "cube" => GroupingFnKind::Cube,
        _ => return None,
    };
    let FunctionArguments::List(list) = args else {
        return None;
    };
    if list.duplicate_treatment.is_some() || !list.clauses.is_empty() {
        return None;
    }
    let mut groups = Vec::with_capacity(list.args.len());
    for arg in &list.args {
        let FunctionArg::Unnamed(FunctionArgExpr::Expr(e)) = arg else {
            return None;
        };
        if let Expr::Tuple(elems) = e {
            groups.push(elems.iter().collect());
        } else if let Expr::Nested(inner) = e {
            groups.push(vec![inner.as_ref()]);
        } else {
            groups.push(vec![e]);
        }
    }
    Some((kind, groups))
}

/// Expand a single `GROUP BY` element into a list of grouping sets (`ROLLUP`, `CUBE`,
/// `GROUPING SETS`, tuple, or plain expression; PostgreSQL manual §7.2.4).
fn expand_grouping_elem(e: &Expr) -> Result<Vec<Vec<&Expr>>> {
    if let Expr::Rollup(groups) = e {
        let refs: Vec<Vec<&Expr>> = groups.iter().map(|g| g.iter().collect()).collect();
        expand_rollup(&refs)
    } else if let Expr::Cube(groups) = e {
        let refs: Vec<Vec<&Expr>> = groups.iter().map(|g| g.iter().collect()).collect();
        expand_cube(&refs)
    } else if let Expr::GroupingSets(sets) = e {
        let mut out = Vec::new();
        for s in sets {
            let expanded = expand_grouping_list(s)?;
            if out.len().saturating_add(expanded.len()) > MAX_GROUPING_SETS {
                return unsupported("too many grouping sets");
            }
            out.extend(expanded);
        }
        Ok(out)
    } else if let Expr::Function(f) = e
        && let Some((kind, groups)) = nested_grouping_fn(f)
    {
        match kind {
            GroupingFnKind::Rollup => expand_rollup(&groups),
            GroupingFnKind::Cube => expand_cube(&groups),
        }
    } else if let Expr::Tuple(elems) = e {
        expand_grouping_list(elems)
    } else if let Expr::Nested(inner) = e {
        expand_grouping_elem(inner)
    } else {
        Ok(vec![vec![e]])
    }
}

/// Expand a comma-separated list of `GROUP BY` elements by taking the Cartesian product of their
/// grouping sets (PostgreSQL manual §7.2.4).
fn expand_grouping_list(items: &[Expr]) -> Result<Vec<Vec<&Expr>>> {
    let mut acc: Vec<Vec<&Expr>> = vec![Vec::new()];
    for item in items {
        let sets = expand_grouping_elem(item)?;
        let total = acc.len().saturating_mul(sets.len());
        if total > MAX_GROUPING_SETS {
            return unsupported("too many grouping sets");
        }
        let mut next = Vec::with_capacity(total);
        for prefix in &acc {
            for suffix in &sets {
                let mut combined = Vec::with_capacity(prefix.len() + suffix.len());
                combined.extend_from_slice(prefix);
                combined.extend_from_slice(suffix);
                next.push(combined);
            }
        }
        acc = next;
    }
    Ok(acc)
}

/// Resolve one `GROUP BY` item against `scope` and expanded `SELECT` items (supporting PostgreSQL
/// ordinals and fallback to explicit `SELECT` aliases when an unqualified identifier is not in
/// `FROM`).
fn resolve_group_item(
    cat: &Catalog,
    scope: &Scope,
    items: &[ExpandedItem<'_>],
    ge: &Expr,
) -> Result<RawExpr> {
    if let Some(k) = integer_constant(ge) {
        let idx = match usize::try_from(k) {
            Ok(k) if (1..=items.len()).contains(&k) => k - 1,
            _ => return fail(format!("group by ordinal {k} out of range")),
        };
        return match items.get(idx) {
            Some(ExpandedItem::Expr(e, _, _)) => expr(cat, scope, e),
            Some(ExpandedItem::Col(pos, _)) => Ok(RawExpr::col(*pos)),
            None => fail(format!("group by ordinal {k} out of range")),
        };
    }
    if let Expr::Identifier(ident) = ge {
        let name = ident_name(ident);
        if let Ok(pos) = scope.resolve(None, &name) {
            return Ok(RawExpr::col(pos));
        }
        let mut matched: Option<RawExpr> = None;
        for item in items {
            if let ExpandedItem::Expr(e, Some(alias), true) = item
                && *alias == name
            {
                let raw = expr(cat, scope, e)?;
                if let Some(prev) = &matched {
                    if *prev != raw {
                        return fail(format!("ambiguous group by column {name}"));
                    }
                } else {
                    matched = Some(raw);
                }
            }
        }
        if let Some(raw) = matched {
            return Ok(raw);
        }
    }
    expr(cat, scope, ge)
}

/// Expand and resolve `GROUP BY` items into deduplicated grouping expressions and per-set
/// indices into that list.
fn resolve_grouping_sets(
    cat: &Catalog,
    scope: &Scope,
    items: &[ExpandedItem<'_>],
    group_ast: &[Expr],
) -> Result<(Vec<RawExpr>, Vec<Vec<usize>>)> {
    if group_ast.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let sets_ast = expand_grouping_list(group_ast)?;
    if sets_ast.is_empty() {
        return fail("empty grouping sets");
    }
    let mut all_exprs: Vec<RawExpr> = Vec::new();
    let mut sets: Vec<Vec<usize>> = Vec::with_capacity(sets_ast.len());
    for gs in sets_ast {
        let mut indices = Vec::with_capacity(gs.len());
        for ge in gs {
            let raw = resolve_group_item(cat, scope, items, ge)?;
            let gidx = if let Some(i) = all_exprs.iter().position(|x| *x == raw) {
                i
            } else {
                all_exprs.push(raw);
                all_exprs.len() - 1
            };
            if !indices.contains(&gidx) {
                indices.push(gidx);
            }
        }
        sets.push(indices);
    }
    Ok((all_exprs, sets))
}

fn select_parts(env: &Env<'_>, select: &Select) -> Result<SelectParts> {
    refuse_select_clauses(select)?;
    let Select {
        distinct,
        projection,
        from,
        selection,
        group_by,
        having,
        ..
    } = select;
    let distinct = match distinct {
        None | Some(Distinct::All) => false,
        Some(Distinct::Distinct) => true,
        Some(Distinct::On(_)) => return unsupported("distinct on"),
    };
    let (mut input, scope) = from_clause(env, from)?;
    if let Some(pred) = selection {
        input = RawPlan::Filter {
            input: Box::new(input),
            pred: expr(env.cat, &scope, pred)?,
        };
    }
    let items = expand_projection(projection, !from.is_empty(), &scope)?;
    let group_ast: &[Expr] = match group_by {
        GroupByExpr::Expressions(exprs, _) => exprs.as_slice(),
        GroupByExpr::All(_) => return unsupported("group by all"),
    };
    let has_agg = !group_ast.is_empty()
        || having.is_some()
        || items
            .iter()
            .any(|it| matches!(it, ExpandedItem::Expr(e, _, _) if contains_aggregate(e)));
    if !has_agg {
        let mut win = WinBuilder::default();
        let mut exprs = Vec::with_capacity(items.len());
        let mut names = Vec::with_capacity(items.len());
        for item in items {
            match item {
                ExpandedItem::Expr(e, name, _) => {
                    let mut ctx = ExprCtx {
                        agg: None,
                        win: Some(&mut win),
                        order_aliases: &[],
                    };
                    exprs.push(expr_in(env.cat, &scope, &mut ctx, e)?);
                    names.push(name);
                }
                ExpandedItem::Col(pos, name) => {
                    exprs.push(RawExpr::col(pos));
                    names.push(name);
                }
            }
        }
        return Ok(SelectParts {
            body: SelectBody::Plain { input, scope },
            win,
            exprs,
            names,
            distinct,
        });
    }
    let (group_exprs, grouping_sets) = resolve_grouping_sets(env.cat, &scope, &items, group_ast)?;
    let mut agg = AggBuilder::new(input, scope, group_exprs, grouping_sets);
    let mut win = WinBuilder::default();
    let mut exprs = Vec::with_capacity(items.len());
    let mut names = Vec::with_capacity(items.len());
    for item in items {
        match item {
            ExpandedItem::Expr(e, name, _) => {
                exprs.push(agg.translate_post_expr_with_win(env.cat, &mut win, &[], e)?);
                names.push(name);
            }
            ExpandedItem::Col(pos, name) => {
                let Some(gidx) = agg.find_group_expr(&RawExpr::col(pos)) else {
                    return fail(
                        "column must appear in the GROUP BY clause or be used in an aggregate function",
                    );
                };
                exprs.push(RawExpr::col(gidx));
                names.push(name);
            }
        }
    }
    if let Some(pred) = having {
        agg.set_having(env.cat, pred)?;
    }
    Ok(SelectParts {
        body: SelectBody::Aggregated(agg),
        win,
        exprs,
        names,
        distinct,
    })
}

/// The name of an unaliased select-list column: the column name of a column reference.
fn implicit_name(e: &Expr) -> Option<Name> {
    if let Expr::Identifier(ident) = e {
        Some(ident_name(ident))
    } else if let Expr::CompoundIdentifier(parts) = e {
        parts.last().map(ident_name)
    } else if let Expr::Cast { expr, .. } | Expr::Nested(expr) = e {
        // PostgreSQL `FigureColnameInternal` (`parse_target.c`) inherits the column name through
        // `CAST(x AS T)` and parenthesized expressions `(x)`.
        implicit_name(expr)
    } else {
        None
    }
}

fn plain_wildcard(options: &WildcardAdditionalOptions) -> Result<()> {
    let WildcardAdditionalOptions {
        wildcard_token: _,
        opt_ilike,
        opt_exclude,
        opt_except,
        opt_replace,
        opt_rename,
        opt_alias,
    } = options;
    refuse(
        opt_ilike.is_some()
            || opt_exclude.is_some()
            || opt_except.is_some()
            || opt_replace.is_some()
            || opt_rename.is_some()
            || opt_alias.is_some(),
        "wildcard options",
    )
}

/// Lateral enclosing scope for `LATERAL` derived tables inside a `FROM` clause.
///
/// `outer` chains `depth` lateral row frames above `env.outer` (so `LATERAL` subqueries see
/// preceding `FROM` items at depth `0..depth` and `env.outer` at depth `>= depth`), while
/// non-lateral siblings and `ON` clauses are translated in `env` and shifted by `depth`.
struct LateralCtx {
    outer: Rc<Scope>,
    depth: usize,
}

/// Whether a `TableFactor` is a `LATERAL` derived table or a parenthesized join containing one.
fn contains_lateral_factor(f: &TableFactor) -> bool {
    match f {
        TableFactor::Derived { lateral, .. } => *lateral,
        TableFactor::NestedJoin {
            table_with_joins, ..
        } => contains_lateral_twj(table_with_joins),
        TableFactor::Table { .. }
        | TableFactor::TableFunction { .. }
        | TableFactor::Function { .. }
        | TableFactor::UNNEST { .. }
        | TableFactor::JsonTable { .. }
        | TableFactor::OpenJsonTable { .. }
        | TableFactor::Pivot { .. }
        | TableFactor::Unpivot { .. }
        | TableFactor::UnpivotExpr { .. }
        | TableFactor::MatchRecognize { .. }
        | TableFactor::XmlTable { .. }
        | TableFactor::SemanticView { .. } => false,
    }
}

/// Whether a `TableWithJoins` contains a `LATERAL` derived table in its relation or any join RHS.
fn contains_lateral_twj(item: &TableWithJoins) -> bool {
    contains_lateral_factor(&item.relation)
        || item
            .joins
            .iter()
            .any(|j| contains_lateral_factor(&j.relation))
}

/// `FROM a, b, ...`: comma joins are inner joins on `TRUE` (or dependent inner joins when the
/// right item contains a `LATERAL` derived table). Without `FROM`, one empty row. Two items of
/// one name (a table name or an alias), whether joined by a comma or a `JOIN`, are refused by
/// [`Scope::concat`].
fn from_clause(env: &Env<'_>, from: &[TableWithJoins]) -> Result<(RawPlan, Scope)> {
    let mut acc: Option<(RawPlan, Scope)> = None;
    for item in from {
        acc = Some(match acc {
            None => table_with_joins(env, item, None)?,
            Some((left, left_scope)) => {
                if contains_lateral_twj(item) {
                    let lateral = LateralCtx {
                        outer: Rc::new(left_scope.clone()),
                        depth: 1,
                    };
                    let (right, right_scope) = table_with_joins(env, item, Some(&lateral))?;
                    let scope_after = left_scope.concat(right_scope)?;
                    let plan = RawPlan::DepJoin {
                        kind: DepJoinKind::Inner,
                        left: Box::new(left),
                        right: Box::new(right),
                        on: RawExpr::Lit(Literal::Bool(true)),
                    };
                    (plan, scope_after)
                } else {
                    let (plan, scope) = table_with_joins(env, item, None)?;
                    (cross(left, plan), left_scope.concat(scope)?)
                }
            }
        });
    }
    Ok(acc.unwrap_or_else(|| {
        (
            RawPlan::Values {
                arity: 0,
                rows: vec![Vec::new()],
            },
            Scope::empty(env.outer.clone())
                .with_ctes(env.ctes_rc())
                .with_params(env.param_count),
        )
    }))
}

fn cross(left: RawPlan, right: RawPlan) -> RawPlan {
    RawPlan::Join {
        kind: JoinKind::Inner,
        left: Box::new(left),
        right: Box::new(right),
        on: RawExpr::Lit(Literal::Bool(true)),
    }
}

fn join_on(cat: &Catalog, scope: &Scope, constraint: &JoinConstraint) -> Result<RawExpr> {
    match constraint {
        JoinConstraint::On(e) => expr(cat, scope, e),
        JoinConstraint::Using(_) | JoinConstraint::UsingAlias(..) => unsupported("join USING"),
        JoinConstraint::Natural => unsupported("natural join"),
        JoinConstraint::None => unsupported("join without condition"),
    }
}

/// Desugars `left RIGHT [OUTER] JOIN right ON constraint` as `LEFT JOIN` with swapped
/// inputs under a column-reordering projection (`SPEC.md` §4.2).
fn right_outer_join(
    cat: &Catalog,
    left: RawPlan,
    left_scope: Scope,
    right: RawPlan,
    right_scope: Scope,
    constraint: &JoinConstraint,
    lateral_depth: usize,
) -> Result<(RawPlan, Scope)> {
    let left_width = left_scope.len();
    let right_width = right_scope.len();
    let swapped_scope = right_scope.clone().concat(left_scope.clone())?;
    let mut on = join_on(cat, &swapped_scope, constraint)?;
    on.shift_by(1, lateral_depth);
    let scope_after = left_scope.concat(right_scope)?;
    let joined = RawPlan::Join {
        kind: JoinKind::Left,
        left: Box::new(right),
        right: Box::new(left),
        on,
    };
    let exprs = (0..left_width)
        .map(|i| RawExpr::col(right_width + i))
        .chain((0..right_width).map(RawExpr::col))
        .collect();
    Ok((
        RawPlan::Project {
            input: Box::new(joined),
            exprs,
        },
        scope_after,
    ))
}

/// The supported join shapes after refusing unsupported `JoinOperator` variants.
#[derive(Clone, Copy)]
enum JoinShape<'a> {
    Inner(Option<&'a JoinConstraint>),
    Left(&'a JoinConstraint),
    Right(&'a JoinConstraint),
    Full(&'a JoinConstraint),
}

fn classify_join(op: &JoinOperator) -> Result<JoinShape<'_>> {
    match op {
        JoinOperator::Right(c) | JoinOperator::RightOuter(c) => Ok(JoinShape::Right(c)),
        JoinOperator::Join(c) | JoinOperator::Inner(c) => Ok(JoinShape::Inner(Some(c))),
        JoinOperator::CrossJoin(JoinConstraint::None) => Ok(JoinShape::Inner(None)),
        JoinOperator::CrossJoin(
            JoinConstraint::On(_)
            | JoinConstraint::Using(_)
            | JoinConstraint::UsingAlias(..)
            | JoinConstraint::Natural,
        ) => unsupported("cross join with condition"),
        JoinOperator::Left(c) | JoinOperator::LeftOuter(c) => Ok(JoinShape::Left(c)),
        JoinOperator::FullOuter(c) => Ok(JoinShape::Full(c)),
        JoinOperator::Semi(_) => unsupported("join semi"),
        JoinOperator::LeftSemi(_) => unsupported("join left semi"),
        JoinOperator::RightSemi(_) => unsupported("join right semi"),
        JoinOperator::Anti(_) => unsupported("join anti"),
        JoinOperator::LeftAnti(_) => unsupported("join left anti"),
        JoinOperator::RightAnti(_) => unsupported("join right anti"),
        JoinOperator::CrossApply => unsupported("cross apply"),
        JoinOperator::OuterApply => unsupported("outer apply"),
        JoinOperator::AsOf { .. } => unsupported("asof join"),
        JoinOperator::StraightJoin(_) => unsupported("straight join"),
        JoinOperator::ArrayJoin | JoinOperator::LeftArrayJoin | JoinOperator::InnerArrayJoin => {
            unsupported("array join")
        }
    }
}

/// How a join should be emitted once `LATERAL` resolution has decided between plain and
/// dependent joins.
#[derive(Clone, Copy)]
enum JoinEmit<'a> {
    Plain(JoinKind, Option<&'a JoinConstraint>),
    Dep(DepJoinKind, Option<&'a JoinConstraint>),
    Right(&'a JoinConstraint),
}

/// Combines `left` and `right` according to `emit`.
fn combine_join(
    cat: &Catalog,
    emit: JoinEmit<'_>,
    left: RawPlan,
    left_scope: Scope,
    right: RawPlan,
    right_scope: Scope,
    lateral_depth: usize,
) -> Result<(RawPlan, Scope)> {
    let (scope_after, joined) = match emit {
        JoinEmit::Right(constraint) => {
            return right_outer_join(
                cat,
                left,
                left_scope,
                right,
                right_scope,
                constraint,
                lateral_depth,
            );
        }
        JoinEmit::Plain(kind, constraint) => {
            let scope_after = left_scope.concat(right_scope)?;
            let mut on = match constraint {
                Some(c) => join_on(cat, &scope_after, c)?,
                None => RawExpr::Lit(Literal::Bool(true)),
            };
            on.shift_by(1, lateral_depth);
            (
                scope_after,
                RawPlan::Join {
                    kind,
                    left: Box::new(left),
                    right: Box::new(right),
                    on,
                },
            )
        }
        JoinEmit::Dep(kind, constraint) => {
            let scope_after = left_scope.concat(right_scope)?;
            let mut on = match constraint {
                Some(c) => join_on(cat, &scope_after, c)?,
                None => RawExpr::Lit(Literal::Bool(true)),
            };
            on.shift_by(1, lateral_depth);
            (
                scope_after,
                RawPlan::DepJoin {
                    kind,
                    left: Box::new(left),
                    right: Box::new(right),
                    on,
                },
            )
        }
    };
    Ok((joined, scope_after))
}

fn table_with_joins(
    env: &Env<'_>,
    item: &TableWithJoins,
    lateral: Option<&LateralCtx>,
) -> Result<(RawPlan, Scope)> {
    let lateral_depth = lateral.map_or(0, |l| l.depth);
    let (mut plan, mut scope) = factor(env, &item.relation, lateral)?;
    for Join {
        relation,
        global,
        join_operator,
    } in &item.joins
    {
        refuse(*global, "join GLOBAL")?;
        let shape = classify_join(join_operator)?;
        let (right, right_scope, emit) = if contains_lateral_factor(relation) {
            let chained_outer =
                lateral.map_or_else(|| env.outer.clone(), |l| Some(l.outer.clone()));
            let next_lateral = LateralCtx {
                outer: Rc::new(scope.clone().with_outer(chained_outer)),
                depth: lateral_depth + 1,
            };
            let (mut r, rs) = factor(env, relation, Some(&next_lateral))?;
            match shape {
                JoinShape::Inner(c) => (r, rs, JoinEmit::Dep(DepJoinKind::Inner, c)),
                JoinShape::Left(c) => (r, rs, JoinEmit::Dep(DepJoinKind::Left, Some(c))),
                JoinShape::Right(c) => {
                    if r.reads_frame(0) {
                        return fail(
                            "the combining JOIN type must be INNER or LEFT for a LATERAL reference",
                        );
                    }
                    r.unshift(0);
                    (r, rs, JoinEmit::Right(c))
                }
                JoinShape::Full(c) => {
                    if r.reads_frame(0) {
                        return fail(
                            "the combining JOIN type must be INNER or LEFT for a LATERAL reference",
                        );
                    }
                    r.unshift(0);
                    (r, rs, JoinEmit::Plain(JoinKind::Full, Some(c)))
                }
            }
        } else {
            let (r, rs) = factor(env, relation, lateral)?;
            let emit = match shape {
                JoinShape::Inner(c) => JoinEmit::Plain(JoinKind::Inner, c),
                JoinShape::Left(c) => JoinEmit::Plain(JoinKind::Left, Some(c)),
                JoinShape::Full(c) => JoinEmit::Plain(JoinKind::Full, Some(c)),
                JoinShape::Right(c) => JoinEmit::Right(c),
            };
            (r, rs, emit)
        };
        (plan, scope) = combine_join(
            env.cat,
            emit,
            plan,
            scope,
            right,
            right_scope,
            lateral_depth,
        )?;
    }
    Ok((plan, scope))
}

fn derived_factor(
    env: &Env<'_>,
    is_lateral: bool,
    q: &Query,
    alias: Option<&TableAlias>,
    lateral: Option<&LateralCtx>,
) -> Result<(RawPlan, Scope)> {
    let body = if is_lateral && let Some(lat) = lateral {
        let lateral_env = Env {
            cat: env.cat,
            outer: Some(lat.outer.clone()),
            ctes: env.ctes.clone(),
            param_count: env.param_count,
        };
        subquery(&lateral_env, q)?
    } else {
        let mut body = subquery(env, q)?;
        body.plan.shift_by(0, lateral.map_or(0, |l| l.depth));
        body
    };
    let (qualifier, columns) = aliased(alias, None, body.names)?;
    Ok((
        body.plan,
        Scope::single(qualifier, columns)
            .with_outer(env.outer.clone())
            .with_ctes(env.ctes_rc())
            .with_params(env.param_count),
    ))
}

fn factor(
    env: &Env<'_>,
    f: &TableFactor,
    lateral: Option<&LateralCtx>,
) -> Result<(RawPlan, Scope)> {
    match f {
        TableFactor::Table {
            name,
            alias,
            args,
            with_hints,
            version,
            with_ordinality,
            partitions,
            json_path,
            sample,
            index_directives,
            inheritance,
        } => {
            refuse(args.is_some(), "table function")?;
            refuse(
                !with_hints.is_empty()
                    || version.is_some()
                    || *with_ordinality
                    || !partitions.is_empty()
                    || json_path.is_some()
                    || sample.is_some()
                    || !index_directives.is_empty()
                    || inheritance.is_some(),
                "table reference options",
            )?;
            let table = object_name(name)?;
            if let Some((depth, cte_cols)) = env.lookup_cte(&table) {
                let (qualifier, columns) = aliased(alias.as_ref(), Some(table), cte_cols.to_vec())?;
                return Ok((
                    RawPlan::RelRef { depth },
                    Scope::single(qualifier, columns)
                        .with_outer(env.outer.clone())
                        .with_ctes(env.ctes_rc())
                        .with_params(env.param_count),
                ));
            }
            let columns = env
                .cat
                .table(&table)?
                .iter()
                .map(|c| Some(c.name.clone()))
                .collect();
            let (qualifier, columns) = aliased(alias.as_ref(), Some(table.clone()), columns)?;
            Ok((
                RawPlan::Scan(table),
                Scope::table(qualifier, columns)
                    .with_outer(env.outer.clone())
                    .with_ctes(env.ctes_rc())
                    .with_params(env.param_count),
            ))
        }
        TableFactor::Derived {
            lateral: is_lateral,
            subquery: q,
            alias,
            sample,
        } => {
            refuse(sample.is_some(), "table sample")?;
            derived_factor(env, *is_lateral, q, alias.as_ref(), lateral)
        }
        TableFactor::NestedJoin {
            table_with_joins: inner,
            alias,
        } => {
            refuse(alias.is_some(), "aliased parenthesized join")?;
            table_with_joins(env, inner, lateral)
        }
        TableFactor::TableFunction { .. }
        | TableFactor::Function { .. }
        | TableFactor::UNNEST { .. }
        | TableFactor::JsonTable { .. }
        | TableFactor::OpenJsonTable { .. }
        | TableFactor::Pivot { .. }
        | TableFactor::Unpivot { .. }
        | TableFactor::UnpivotExpr { .. }
        | TableFactor::MatchRecognize { .. }
        | TableFactor::XmlTable { .. }
        | TableFactor::SemanticView { .. } => {
            unsupported(format!("table factor {}", variant_name(f)))
        }
    }
}

/// The qualifier and column names of a `FROM` item after its alias.
fn aliased(
    alias: Option<&TableAlias>,
    qualifier: Option<Name>,
    columns: Vec<Option<Name>>,
) -> Result<(Option<Name>, Vec<Option<Name>>)> {
    let Some(TableAlias {
        explicit: _,
        name,
        columns: renamed,
        at,
    }) = alias
    else {
        return Ok((qualifier, columns));
    };
    refuse(at.is_some(), "table alias AT")?;
    if renamed.is_empty() {
        return Ok((Some(ident_name(name)), columns));
    }
    if renamed.len() > columns.len() {
        return fail("column alias count exceeds the relation's arity");
    }
    let mut columns = columns;
    for (slot, TableAliasColumnDef { name, data_type }) in columns.iter_mut().zip(renamed) {
        refuse(data_type.is_some(), "typed column alias")?;
        *slot = Some(ident_name(name));
    }
    Ok((Some(ident_name(name)), columns))
}
