//! Aggregate query builder: `GROUP BY`, `HAVING`, and aggregate function calls.

use sqlparser::ast::{
    DuplicateTreatment, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArgumentClause,
    FunctionArguments, ObjectNamePart,
};

use super::expr::{ExprCtx, expr, expr_in};
use super::query::sort_key;
use super::scope::Scope;
use super::{Catalog, Result, fail, ident_name, refuse, unsupported};
use crate::raw::{AggOp, Literal, RawAggCall, RawExpr, RawPlan, SetOpKind, SortKey};

/// Whether the aggregate call `f`, written in a query level whose row `scope` names, belongs to
/// an enclosing level: its arguments, `ORDER BY`, and `FILTER` read columns of enclosing levels
/// and none of this one (PostgreSQL manual §4.2.7; `transformAggregateCall`; ISO 9075-2, 6.9
/// <set function specification>, syntax rule 6). Such an aggregate is outside the stage. An
/// argument that does not translate is left to the caller to report.
pub(crate) fn outer_aggregate(cat: &Catalog, scope: &Scope, f: &Function) -> bool {
    let param_depth = scope.param_depth();
    if param_depth <= 1 {
        return false;
    }
    let FunctionArguments::List(list) = &f.args else {
        return false;
    };
    let args = list.args.iter().filter_map(|a| match a {
        FunctionArg::Unnamed(FunctionArgExpr::Expr(e)) => Some(e),
        FunctionArg::Unnamed(
            FunctionArgExpr::Wildcard
            | FunctionArgExpr::QualifiedWildcard(_)
            | FunctionArgExpr::WildcardWithOptions(_),
        )
        | FunctionArg::Named { .. }
        | FunctionArg::ExprNamed { .. } => None,
    });
    let order_exprs = list
        .clauses
        .iter()
        .flat_map(|clause| match clause {
            FunctionArgumentClause::OrderBy(items) => items.as_slice(),
            FunctionArgumentClause::IgnoreOrRespectNulls(_)
            | FunctionArgumentClause::Limit(_)
            | FunctionArgumentClause::OnOverflow(_)
            | FunctionArgumentClause::Having(_)
            | FunctionArgumentClause::Separator(_)
            | FunctionArgumentClause::JsonNullClause(_)
            | FunctionArgumentClause::JsonReturningClause(_)
            | FunctionArgumentClause::Where(_) => &[],
        })
        .map(|item| &item.expr);
    let (mut here, mut outer) = (false, false);
    for e in args.chain(order_exprs).chain(f.filter.as_deref()) {
        let Ok(raw) = expr(cat, scope, e) else {
            return false;
        };
        raw.walk(0, &mut |depth, _, frames| {
            if depth == frames {
                here = true;
            } else if depth > frames && depth < frames + param_depth {
                outer = true;
            }
        });
    }
    outer && !here
}

/// Classification of a SQL aggregate function name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AggKind {
    /// Supported aggregate (`COUNT` uses `CountStar` for `*` and `Count` for a single expression).
    Supported(AggOp),
    /// Known SQL aggregate not yet supported (`TOTAL`, `GROUP_CONCAT`, `STRING_AGG`).
    Unsupported,
}

/// Classify a lowercased SQL function name (and argument count) as an aggregate, or `None` if it
/// is not an aggregate function.
pub(crate) fn classify_aggregate(name: &str, arity: usize) -> Option<AggKind> {
    match name {
        "count" => Some(AggKind::Supported(AggOp::Count)),
        "sum" => Some(AggKind::Supported(AggOp::Sum)),
        "avg" => Some(AggKind::Supported(AggOp::Avg)),
        "stddev" | "stddev_samp" => Some(AggKind::Supported(AggOp::StddevSamp)),
        "stddev_pop" => Some(AggKind::Supported(AggOp::StddevPop)),
        "variance" | "var_samp" => Some(AggKind::Supported(AggOp::VarSamp)),
        "var_pop" => Some(AggKind::Supported(AggOp::VarPop)),
        // With several arguments `min` and `max` are scalar functions in some engines.
        "min" if arity == 1 => Some(AggKind::Supported(AggOp::Min)),
        "max" if arity == 1 => Some(AggKind::Supported(AggOp::Max)),
        "total"
        | "group_concat"
        | "string_agg"
        | "bool_and"
        | "bool_or"
        | "every"
        | "bit_and"
        | "bit_or"
        | "bit_xor"
        | "array_agg"
        | "json_agg"
        | "jsonb_agg"
        | "json_object_agg"
        | "jsonb_object_agg"
        | "xmlagg"
        | "any_value"
        | "range_agg"
        | "range_intersect_agg"
        | "corr"
        | "covar_pop"
        | "covar_samp"
        | "regr_avgx"
        | "regr_avgy"
        | "regr_count"
        | "regr_intercept"
        | "regr_r2"
        | "regr_slope"
        | "regr_sxx"
        | "regr_sxy"
        | "regr_syy" => Some(AggKind::Unsupported),
        _ => None,
    }
}

/// Whether a SQL function call is an aggregate function.
pub(crate) fn is_aggregate_name(name: &str, arity: usize) -> bool {
    classify_aggregate(name, arity).is_some()
}

/// Translate aggregate arguments for `name` using `translate_arg` to lower each argument
/// expression into a pre-operator column index. Shared by `AggBuilder` and `WinBuilder`.
pub(crate) fn translate_agg_args_with<F>(
    name: &str,
    args: &[FunctionArg],
    distinct: bool,
    mut translate_arg: F,
) -> Result<(AggOp, Vec<usize>)>
where
    F: FnMut(&Expr) -> Result<usize>,
{
    let Some(AggKind::Supported(op)) = classify_aggregate(name, args.len()) else {
        return unsupported("aggregate");
    };
    if op == AggOp::Count
        && let [FunctionArg::Unnamed(FunctionArgExpr::Wildcard)] = args
    {
        if distinct {
            return fail("COUNT(DISTINCT *) is not allowed");
        }
        return Ok((AggOp::CountStar, Vec::new()));
    }
    match args {
        [FunctionArg::Unnamed(FunctionArgExpr::Expr(a))] => {
            let col = translate_arg(a)?;
            Ok((op, vec![col]))
        }
        [FunctionArg::Unnamed(FunctionArgExpr::QualifiedWildcard(_))] => {
            unsupported("whole-row aggregate argument")
        }
        [
            FunctionArg::Unnamed(
                FunctionArgExpr::Wildcard | FunctionArgExpr::WildcardWithOptions(_),
            ),
        ] => fail(format!("wildcard argument not allowed in {name}")),
        _ => unsupported("aggregate"),
    }
}

/// Whether `f` is an aggregate function call (not a window function with `OVER`).
pub(crate) fn is_aggregate_call(f: &Function) -> bool {
    if f.over.is_some() {
        return false;
    }
    let [ObjectNamePart::Identifier(ident)] = f.name.0.as_slice() else {
        return false;
    };
    let FunctionArguments::List(list) = &f.args else {
        return false;
    };
    is_aggregate_name(&ident_name(ident), list.args.len())
}

/// Whether `f` is a `GROUPING(...)` call (not a window function with `OVER`).
pub(crate) fn is_grouping_call(f: &Function) -> bool {
    if f.over.is_some() {
        return false;
    }
    let [ObjectNamePart::Identifier(ident)] = f.name.0.as_slice() else {
        return false;
    };
    ident_name(ident) == "grouping"
}

/// One post-aggregation output item following the grouping key columns: either an aggregate call
/// or a `GROUPING(e_1, ..., e_m)` bitmask over indices into `group_exprs`.
#[derive(PartialEq)]
enum PostAggItem {
    Agg(RawAggCall),
    Grouping(Vec<usize>),
}

/// Bitmask for `GROUPING(e_1, ..., e_m)` in grouping set `gs` (PostgreSQL manual §9.21): bit
/// `m - 1 - i` is `1` when `e_i` is absent from `gs` (rolled up) and `0` when present.
fn grouping_mask(gs: &[usize], args: &[usize]) -> i32 {
    let mut mask: i32 = 0;
    for &gidx in args {
        mask <<= 1;
        if !gs.contains(&gidx) {
            mask |= 1;
        }
    }
    mask
}

/// Accumulates the pre-aggregation projection, grouping keys, grouping sets, aggregate calls,
/// `GROUPING(...)` calls, and optional `HAVING` predicate for an aggregated `SELECT` block.
pub(crate) struct AggBuilder {
    base_input: RawPlan,
    pub(crate) base_scope: Scope,
    pre_exprs: Vec<RawExpr>,
    group_pre_cols: Vec<usize>,
    group_exprs: Vec<RawExpr>,
    grouping_sets: Vec<Vec<usize>>,
    post_items: Vec<PostAggItem>,
    having: Option<RawExpr>,
}

impl AggBuilder {
    /// Start an aggregate builder over `base_input` / `base_scope` with deduplicated grouping
    /// expressions `group_exprs` and `grouping_sets` (each a deduplicated list of indices into
    /// `group_exprs`). An empty `grouping_sets` or a single empty set represents scalar
    /// aggregation.
    pub(crate) fn new(
        base_input: RawPlan,
        base_scope: Scope,
        group_exprs: Vec<RawExpr>,
        grouping_sets: Vec<Vec<usize>>,
    ) -> Self {
        let mut builder = Self {
            base_input,
            base_scope,
            pre_exprs: Vec::new(),
            group_pre_cols: Vec::with_capacity(group_exprs.len()),
            group_exprs: Vec::new(),
            grouping_sets,
            post_items: Vec::new(),
            having: None,
        };
        for e in &group_exprs {
            let col = builder.add_pre_expr(e.clone());
            builder.group_pre_cols.push(col);
        }
        builder.group_exprs = group_exprs;
        builder
    }

    /// Number of grouping key columns at the front of the `Aggregate` output schema.
    pub(crate) fn group_len(&self) -> usize {
        self.group_exprs.len()
    }

    /// Look up an already-translated base expression among the `GROUP BY` keys.
    pub(crate) fn find_group_expr(&self, raw: &RawExpr) -> Option<usize> {
        self.group_exprs.iter().position(|g| g == raw)
    }

    /// Translate a post-aggregation expression (in `SELECT`, `HAVING`, or `ORDER BY`).
    pub(crate) fn translate_post_expr(&mut self, cat: &Catalog, e: &Expr) -> Result<RawExpr> {
        let scope = self.base_scope.clone();
        let mut ctx = ExprCtx {
            agg: Some(self),
            win: None,
            order_aliases: &[],
        };
        expr_in(cat, &scope, &mut ctx, e)
    }

    /// Translate a post-aggregation expression where window functions are allowed (`SELECT` or
    /// `ORDER BY`).
    pub(crate) fn translate_post_expr_with_win(
        &mut self,
        cat: &Catalog,
        win: &mut super::win::WinBuilder,
        order_aliases: &[(Option<super::Name>, RawExpr)],
        e: &Expr,
    ) -> Result<RawExpr> {
        let scope = self.base_scope.clone();
        let mut ctx = ExprCtx {
            agg: Some(self),
            win: Some(win),
            order_aliases,
        };
        expr_in(cat, &scope, &mut ctx, e)
    }

    /// Translate and attach a `HAVING` predicate.
    pub(crate) fn set_having(&mut self, cat: &Catalog, pred: &Expr) -> Result<()> {
        self.having = Some(self.translate_post_expr(cat, pred)?);
        Ok(())
    }

    /// The scope of the `Aggregate`'s output row, as a subquery of a post-aggregation
    /// expression sees it: a `FROM` column is readable only as a grouping key of its own.
    pub(crate) fn output_scope(&self) -> Scope {
        let mut group = vec![None; self.base_scope.len()];
        for (key, g) in self.group_exprs.iter().enumerate() {
            if let RawExpr::Col { depth: 0, index } = g
                && let Some(slot @ None) = group.get_mut(*index)
            {
                *slot = Some(key);
            }
        }
        self.base_scope.clone().grouped(group)
    }

    /// Add (or reuse) an expression in the pre-aggregation projection and return its column index.
    fn add_pre_expr(&mut self, e: RawExpr) -> usize {
        if let Some(i) = self.pre_exprs.iter().position(|x| *x == e) {
            i
        } else {
            self.pre_exprs.push(e);
            self.pre_exprs.len() - 1
        }
    }

    /// Add (or reuse) a post-aggregation item and return its column index in the aggregated output.
    fn add_post_item(&mut self, item: PostAggItem) -> usize {
        let item_idx = if let Some(i) = self.post_items.iter().position(|x| *x == item) {
            i
        } else {
            self.post_items.push(item);
            self.post_items.len() - 1
        };
        self.group_len() + item_idx
    }

    /// Add (or reuse) an aggregate call and return its column index in the `Aggregate` output.
    fn add_call(&mut self, call: RawAggCall) -> usize {
        self.add_post_item(PostAggItem::Agg(call))
    }

    /// Translate `GROUPING(e_1, ..., e_m)` against `scope` (PostgreSQL manual §9.21).
    pub(crate) fn translate_grouping_call(
        &mut self,
        cat: &Catalog,
        scope: &Scope,
        f: &Function,
    ) -> Result<RawExpr> {
        if outer_aggregate(cat, scope, f) {
            return unsupported("outer grouping");
        }
        let Function {
            name: _,
            uses_odbc_syntax,
            parameters,
            args,
            within_group,
            filter,
            null_treatment,
            over,
        } = f;
        refuse(over.is_some(), "window function")?;
        refuse(*uses_odbc_syntax, "function ODBC syntax")?;
        refuse(
            !matches!(parameters, FunctionArguments::None),
            "function parameters",
        )?;
        refuse(!within_group.is_empty(), "function WITHIN GROUP")?;
        refuse(filter.is_some(), "function FILTER")?;
        refuse(null_treatment.is_some(), "function null treatment")?;
        let FunctionArguments::List(list) = args else {
            return fail("GROUPING requires at least one argument");
        };
        match list.duplicate_treatment {
            None => {}
            Some(DuplicateTreatment::All | DuplicateTreatment::Distinct) => {
                return fail("GROUPING does not accept DISTINCT or ALL");
            }
        }
        refuse(!list.clauses.is_empty(), "function argument clause")?;
        if list.args.is_empty() {
            return fail("GROUPING requires at least one argument");
        }
        if list.args.len() > 31 {
            return fail("GROUPING supports at most 31 arguments");
        }
        let mut gidxs = Vec::with_capacity(list.args.len());
        for arg in &list.args {
            let FunctionArg::Unnamed(FunctionArgExpr::Expr(e)) = arg else {
                return fail("invalid argument to GROUPING");
            };
            let raw = expr(cat, scope, e)?;
            let Some(gidx) = self.find_group_expr(&raw) else {
                return fail(
                    "arguments to GROUPING must be grouping expressions of the associated query level",
                );
            };
            gidxs.push(gidx);
        }
        if self.grouping_sets.len() <= 1 {
            let mask = self
                .grouping_sets
                .first()
                .map_or(0, |gs| grouping_mask(gs, &gidxs));
            return Ok(RawExpr::Lit(Literal::Int4(mask)));
        }
        let col = self.add_post_item(PostAggItem::Grouping(gidxs));
        Ok(RawExpr::col(col))
    }

    /// Translate one aggregate function call `f` against `scope` and return its column reference
    /// in the `Aggregate` output schema.
    pub(crate) fn translate_agg_call(
        &mut self,
        cat: &Catalog,
        scope: &Scope,
        f: &Function,
    ) -> Result<RawExpr> {
        if outer_aggregate(cat, scope, f) {
            return unsupported("outer aggregate");
        }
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
        refuse(over.is_some(), "window function")?;
        refuse(*uses_odbc_syntax, "function ODBC syntax")?;
        refuse(
            !matches!(parameters, FunctionArguments::None),
            "function parameters",
        )?;
        refuse(!within_group.is_empty(), "function WITHIN GROUP")?;
        refuse(null_treatment.is_some(), "function null treatment")?;
        let name = match name.0.as_slice() {
            [ObjectNamePart::Identifier(ident)] => ident_name(ident),
            _ => return unsupported("qualified function name"),
        };
        let FunctionArguments::List(list) = args else {
            return unsupported("aggregate");
        };
        let distinct = match list.duplicate_treatment {
            None | Some(DuplicateTreatment::All) => false,
            Some(DuplicateTreatment::Distinct) => true,
        };
        let mut order: Vec<SortKey> = Vec::new();
        for clause in &list.clauses {
            match clause {
                FunctionArgumentClause::OrderBy(items) => {
                    for item in items {
                        refuse(item.with_fill.is_some(), "order by WITH FILL")?;
                        let raw = expr(cat, scope, &item.expr)?;
                        let col = self.add_pre_expr(raw);
                        order.push(sort_key(col, &item.options)?);
                    }
                }
                FunctionArgumentClause::IgnoreOrRespectNulls(_)
                | FunctionArgumentClause::Limit(_)
                | FunctionArgumentClause::OnOverflow(_)
                | FunctionArgumentClause::Having(_)
                | FunctionArgumentClause::Separator(_)
                | FunctionArgumentClause::JsonNullClause(_)
                | FunctionArgumentClause::JsonReturningClause(_)
                | FunctionArgumentClause::Where(_) => {
                    return unsupported("function argument clause");
                }
            }
        }
        let filter_col = match filter {
            None => None,
            Some(flt) => {
                let raw = expr(cat, scope, flt)?;
                Some(self.add_pre_expr(raw))
            }
        };
        let (op, arg_cols) = self.translate_agg_args(cat, scope, &name, &list.args, distinct)?;
        let col = self.add_call(RawAggCall {
            op,
            args: arg_cols,
            distinct,
            filter: filter_col,
            order,
        });
        Ok(RawExpr::col(col))
    }

    fn translate_agg_args(
        &mut self,
        cat: &Catalog,
        scope: &Scope,
        name: &str,
        args: &[FunctionArg],
        distinct: bool,
    ) -> Result<(AggOp, Vec<usize>)> {
        translate_agg_args_with(name, args, distinct, |a| {
            let raw = expr(cat, scope, a)?;
            Ok(self.add_pre_expr(raw))
        })
    }

    /// Build the `LetRel (pre) → UNION ALL` body for a query with two or more grouping sets.
    fn build_grouping_sets_plan(
        pre: RawPlan,
        group_len: usize,
        group_pre_cols: &[usize],
        post_items: Vec<PostAggItem>,
        first_gs: Vec<usize>,
        second_gs: Vec<usize>,
        rest_sets: impl Iterator<Item = Vec<usize>>,
    ) -> RawPlan {
        enum PostMap {
            Agg(usize),
            Grouping(Vec<usize>),
        }
        let mut agg_calls = Vec::new();
        let mut post_map = Vec::with_capacity(post_items.len());
        for item in post_items {
            match item {
                PostAggItem::Agg(c) => {
                    let idx = agg_calls.len();
                    agg_calls.push(c);
                    post_map.push(PostMap::Agg(idx));
                }
                PostAggItem::Grouping(gidxs) => {
                    post_map.push(PostMap::Grouping(gidxs));
                }
            }
        }
        let build_branch = |gs: Vec<usize>| {
            let group = if gs.is_empty() {
                None
            } else {
                Some(
                    gs.iter()
                        .filter_map(|&g| group_pre_cols.get(g).copied())
                        .collect(),
                )
            };
            let agg = RawPlan::Aggregate {
                input: Box::new(RawPlan::RelRef { depth: 0 }),
                group,
                calls: agg_calls.clone(),
            };
            let mut exprs = Vec::with_capacity(group_len + post_map.len());
            for gidx in 0..group_len {
                if let Some(pos) = gs.iter().position(|&g| g == gidx) {
                    exprs.push(RawExpr::col(pos));
                } else {
                    exprs.push(RawExpr::Null(()));
                }
            }
            for item in &post_map {
                match item {
                    PostMap::Agg(agg_idx) => exprs.push(RawExpr::col(gs.len() + agg_idx)),
                    PostMap::Grouping(gidxs) => {
                        exprs.push(RawExpr::Lit(Literal::Int4(grouping_mask(&gs, gidxs))));
                    }
                }
            }
            RawPlan::Project {
                input: Box::new(agg),
                exprs,
            }
        };
        let mut union = RawPlan::SetOp {
            op: SetOpKind::Union,
            all: true,
            left: Box::new(build_branch(first_gs)),
            right: Box::new(build_branch(second_gs)),
        };
        for gs in rest_sets {
            union = RawPlan::SetOp {
                op: SetOpKind::Union,
                all: true,
                left: Box::new(union),
                right: Box::new(build_branch(gs)),
            };
        }
        RawPlan::LetRel {
            bound: Box::new(pre),
            body: Box::new(union),
        }
    }

    /// Assemble the `Project → Aggregate → [Filter (HAVING)]` plan (or `LetRel (Project) →
    /// UNION ALL of per-grouping-set Aggregates → ...` when there are multiple grouping sets),
    /// returning the plan and its output width.
    pub(crate) fn finish_base(self) -> (RawPlan, usize) {
        let width = self.group_exprs.len() + self.post_items.len();
        let pre = RawPlan::Project {
            input: Box::new(self.base_input),
            exprs: self.pre_exprs,
        };
        let mut sets = self.grouping_sets.into_iter();
        let mut plan = match (sets.next(), sets.next()) {
            (first, None) => {
                let group = first.filter(|gs| !gs.is_empty()).map(|gs| {
                    gs.into_iter()
                        .filter_map(|g| self.group_pre_cols.get(g).copied())
                        .collect()
                });
                let calls = self
                    .post_items
                    .into_iter()
                    .filter_map(|item| match item {
                        PostAggItem::Agg(c) => Some(c),
                        PostAggItem::Grouping(_) => None,
                    })
                    .collect();
                RawPlan::Aggregate {
                    input: Box::new(pre),
                    group,
                    calls,
                }
            }
            (Some(first_gs), Some(second_gs)) => Self::build_grouping_sets_plan(
                pre,
                self.group_exprs.len(),
                &self.group_pre_cols,
                self.post_items,
                first_gs,
                second_gs,
                sets,
            ),
            (None, Some(_)) => RawPlan::Aggregate {
                input: Box::new(pre),
                group: None,
                calls: Vec::new(),
            },
        };
        if let Some(pred) = self.having {
            plan = RawPlan::Filter {
                input: Box::new(plan),
                pred,
            };
        }
        (plan, width)
    }
}
