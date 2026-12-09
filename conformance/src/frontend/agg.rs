//! Aggregate query builder: `GROUP BY`, `HAVING`, and aggregate function calls.

use sqlparser::ast::{
    DuplicateTreatment, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArgumentClause,
    FunctionArguments, ObjectNamePart,
};

use super::expr::{ExprMode, expr, expr_in};
use super::query::sort_key;
use super::scope::Scope;
use super::{Catalog, Result, fail, ident_name, refuse, unsupported};
use crate::raw::{AggOp, RawAggCall, RawExpr, RawPlan, SortKey};

/// Whether the aggregate call `f`, written in a query level whose row `scope` names, belongs to
/// an enclosing level: its arguments and `FILTER` read columns of enclosing levels and none of
/// this one (PostgreSQL manual §4.2.7; ISO 9075-2, 6.9 <set function specification>, syntax
/// rule 6). Such an aggregate is outside the stage. An argument that does not translate is
/// left to the caller to report.
pub(crate) fn outer_aggregate(cat: &Catalog, scope: &Scope, f: &Function) -> bool {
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
    let (mut here, mut outer) = (false, false);
    for e in args.chain(f.filter.as_deref()) {
        let Ok(raw) = expr(cat, scope, e) else {
            return false;
        };
        let (h, o) = raw.reads(0);
        here |= h;
        outer |= o;
    }
    outer && !here
}

/// Whether a SQL function call is an aggregate function (`COUNT`, `SUM`, `AVG`, `MIN`, `MAX`,
/// `STDDEV_SAMP`/`STDDEV`, `STDDEV_POP`, `VAR_SAMP`/`VARIANCE`, `VAR_POP`, or an unsupported
/// aggregate such as `TOTAL`, `GROUP_CONCAT`, `STRING_AGG`).
pub(crate) fn is_aggregate_name(name: &str, arity: usize) -> bool {
    match name {
        "count" | "sum" | "avg" | "total" | "group_concat" | "string_agg" | "stddev"
        | "stddev_samp" | "stddev_pop" | "variance" | "var_samp" | "var_pop" => true,
        // With several arguments `min` and `max` are scalar functions in some engines.
        "min" | "max" => arity == 1,
        _ => false,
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

/// Accumulates the pre-aggregation projection, grouping keys, aggregate calls, and optional
/// `HAVING` predicate for an aggregated `SELECT` block.
pub(crate) struct AggBuilder {
    base_input: RawPlan,
    pub(crate) base_scope: Scope,
    pre_exprs: Vec<RawExpr>,
    group: Option<Vec<usize>>,
    group_exprs: Vec<RawExpr>,
    calls: Vec<RawAggCall>,
    having: Option<RawExpr>,
}

impl AggBuilder {
    /// Start an aggregate builder over `base_input` / `base_scope` with optional grouping
    /// expressions (`None` for scalar aggregation, `Some(exprs)` for `GROUP BY`).
    pub(crate) fn new(
        base_input: RawPlan,
        base_scope: Scope,
        group_exprs: Option<Vec<RawExpr>>,
    ) -> Self {
        let mut builder = Self {
            base_input,
            base_scope,
            pre_exprs: Vec::new(),
            group: None,
            group_exprs: Vec::new(),
            calls: Vec::new(),
            having: None,
        };
        if let Some(exprs) = group_exprs {
            let mut cols = Vec::with_capacity(exprs.len());
            for e in &exprs {
                cols.push(builder.add_pre_expr(e.clone()));
            }
            builder.group = Some(cols);
            builder.group_exprs = exprs;
        }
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
        let mut mode = ExprMode::PostAgg(self);
        expr_in(cat, &scope, &mut mode, e)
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

    /// Add (or reuse) an aggregate call and return its column index in the `Aggregate` output.
    fn add_call(&mut self, call: RawAggCall) -> usize {
        let call_idx = if let Some(i) = self.calls.iter().position(|c| *c == call) {
            i
        } else {
            self.calls.push(call);
            self.calls.len() - 1
        };
        self.group_len() + call_idx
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
        let single_expr = |builder: &mut Self| -> Result<Vec<usize>> {
            match args {
                [FunctionArg::Unnamed(FunctionArgExpr::Expr(a))] => {
                    let raw = expr(cat, scope, a)?;
                    Ok(vec![builder.add_pre_expr(raw)])
                }
                [
                    FunctionArg::Unnamed(
                        FunctionArgExpr::Wildcard
                        | FunctionArgExpr::QualifiedWildcard(_)
                        | FunctionArgExpr::WildcardWithOptions(_),
                    ),
                ] => fail(format!("wildcard argument not allowed in {name}")),
                _ => unsupported("aggregate"),
            }
        };
        match name {
            "count" => match args {
                [FunctionArg::Unnamed(FunctionArgExpr::Wildcard)] => {
                    if distinct {
                        return fail("COUNT(DISTINCT *) is not allowed");
                    }
                    Ok((AggOp::CountStar, Vec::new()))
                }
                _ => Ok((AggOp::Count, single_expr(self)?)),
            },
            "sum" => Ok((AggOp::Sum, single_expr(self)?)),
            "avg" => Ok((AggOp::Avg, single_expr(self)?)),
            "min" => Ok((AggOp::Min, single_expr(self)?)),
            "max" => Ok((AggOp::Max, single_expr(self)?)),
            "stddev_samp" | "stddev" => Ok((AggOp::StddevSamp, single_expr(self)?)),
            "stddev_pop" => Ok((AggOp::StddevPop, single_expr(self)?)),
            "var_samp" | "variance" => Ok((AggOp::VarSamp, single_expr(self)?)),
            "var_pop" => Ok((AggOp::VarPop, single_expr(self)?)),
            _ => unsupported("aggregate"),
        }
    }

    /// Assemble the `Project → Aggregate → [Filter (HAVING)] → Project → [Distinct]` plan.
    pub(crate) fn finish(
        self,
        mut post_exprs: Vec<RawExpr>,
        extra: Vec<RawExpr>,
        distinct: bool,
    ) -> RawPlan {
        let pre = RawPlan::Project {
            input: Box::new(self.base_input),
            exprs: self.pre_exprs,
        };
        let mut plan = RawPlan::Aggregate {
            input: Box::new(pre),
            group: self.group,
            calls: self.calls,
        };
        if let Some(pred) = self.having {
            plan = RawPlan::Filter {
                input: Box::new(plan),
                pred,
            };
        }
        post_exprs.extend(extra);
        let project = RawPlan::Project {
            input: Box::new(plan),
            exprs: post_exprs,
        };
        if distinct {
            RawPlan::Distinct(Box::new(project))
        } else {
            project
        }
    }
}
