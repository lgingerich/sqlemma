//! Window function builder: `OVER (PARTITION BY ... ORDER BY ... ROWS/RANGE ...)`.

use sqlparser::ast::{
    DuplicateTreatment, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArgumentClause,
    FunctionArguments, ObjectNamePart, OrderByExpr, WindowFrame, WindowFrameBound,
    WindowFrameUnits, WindowSpec, WindowType,
};

use super::agg::{AggBuilder, is_aggregate_name};
use super::expr::{ExprMode, expr_in, integer_constant};
use super::query::sort_key;
use super::scope::Scope;
use super::{Catalog, Result, fail, ident_name, refuse, unsupported};
use crate::raw::{
    AggOp, RawExpr, RawFrameBound, RawPlan, RawRangeBound, RawWinCall, RawWinFn, RawWinFrame,
};

/// Sentinel offset for placeholder window-column references while `SELECT` and `ORDER BY`
/// expressions are being translated (before the pre-window schema width is finalized).
const WIN_COL_BASE: usize = 1 << 30;

/// Accumulates pre-window expressions and [`RawWinCall`]s for a `SELECT` block.
#[derive(Default)]
pub(crate) struct WinBuilder {
    pre_exprs: Vec<RawExpr>,
    calls: Vec<RawWinCall>,
}

impl WinBuilder {
    /// Whether no window functions were encountered in this `SELECT` block.
    pub(crate) fn is_empty(&self) -> bool {
        self.calls.is_empty()
    }

    /// Add (or reuse) a pre-window expression and return its 0-based index in `pre_exprs`.
    fn add_pre_expr(&mut self, e: RawExpr) -> usize {
        if let Some(i) = self.pre_exprs.iter().position(|x| *x == e) {
            i
        } else {
            self.pre_exprs.push(e);
            self.pre_exprs.len() - 1
        }
    }

    /// Add (or reuse) a window call and return its placeholder [`RawExpr::Col`].
    fn add_call(&mut self, call: RawWinCall) -> RawExpr {
        let idx = if let Some(i) = self.calls.iter().position(|x| *x == call) {
            i
        } else {
            self.calls.push(call);
            self.calls.len() - 1
        };
        RawExpr::col(WIN_COL_BASE + idx)
    }

    /// Wrap `base_plan` (of width `base_width`) in `Project -> Window`, shifting every
    /// `RawWinCall`'s column indices by `base_width` and remapping placeholder window column
    /// references in `post_exprs` and `extra` to `base_width + pre_exprs.len() + win_idx`.
    pub(crate) fn finish(
        self,
        base_plan: RawPlan,
        base_width: usize,
        post_exprs: &mut [RawExpr],
        extra: &mut [RawExpr],
    ) -> RawPlan {
        if self.calls.is_empty() {
            return base_plan;
        }
        let pre_len = self.pre_exprs.len();
        let mut proj_exprs = Vec::with_capacity(base_width + pre_len);
        for i in 0..base_width {
            proj_exprs.push(RawExpr::col(i));
        }
        proj_exprs.extend(self.pre_exprs);
        let pre_plan = RawPlan::Project {
            input: Box::new(base_plan),
            exprs: proj_exprs,
        };
        let shifted_calls = self
            .calls
            .into_iter()
            .map(|c| shift_win_call(c, base_width))
            .collect();
        let win_plan = RawPlan::Window {
            input: Box::new(pre_plan),
            calls: shifted_calls,
        };
        let win_offset = base_width + pre_len;
        let remap = |e: &mut RawExpr| {
            e.remap_depth0(&mut |idx| {
                if *idx >= WIN_COL_BASE {
                    *idx = (*idx - WIN_COL_BASE) + win_offset;
                }
            });
        };
        for e in post_exprs {
            remap(e);
        }
        for e in extra {
            remap(e);
        }
        win_plan
    }
}

/// Shift every input column index inside `call` by `offset`.
fn shift_win_call(mut call: RawWinCall, offset: usize) -> RawWinCall {
    match &mut call.func {
        RawWinFn::RowNumber | RawWinFn::Rank | RawWinFn::DenseRank => {}
        RawWinFn::Agg { args, filter, .. } => {
            for a in args {
                *a += offset;
            }
            if let Some(f) = filter {
                *f += offset;
            }
        }
    }
    for p in &mut call.partition_by {
        *p += offset;
    }
    for k in &mut call.order_by {
        k.col += offset;
    }
    call
}

/// Translate a single expression inside a window function's arguments, filter, `PARTITION BY`, or
/// `ORDER BY` (where nested window functions are disallowed, while aggregates and `GROUPING(...)`
/// are allowed when `agg` is `Some`).
fn translate_win_subexpr(
    cat: &Catalog,
    scope: &Scope,
    agg: &mut Option<&mut AggBuilder>,
    e: &Expr,
) -> Result<RawExpr> {
    if let Some(a) = agg {
        let mut mode = ExprMode::PostAgg {
            agg: a,
            win: None,
            order_aliases: &[],
        };
        expr_in(cat, scope, &mut mode, e)
    } else {
        let mut mode = ExprMode::Plain {
            win: None,
            order_aliases: &[],
        };
        expr_in(cat, scope, &mut mode, e)
    }
}

/// Translate a `ROWS` window frame bound.
fn translate_rows_bound(b: &WindowFrameBound) -> Result<RawFrameBound> {
    match b {
        WindowFrameBound::CurrentRow => Ok(RawFrameBound::CurrentRow),
        WindowFrameBound::Preceding(None) => Ok(RawFrameBound::UnboundedPreceding),
        WindowFrameBound::Following(None) => Ok(RawFrameBound::UnboundedFollowing),
        WindowFrameBound::Preceding(Some(e)) => {
            let Some(k) = integer_constant(e) else {
                return unsupported("non-constant frame offset");
            };
            let Ok(n) = usize::try_from(k) else {
                return fail("frame offset must not be negative");
            };
            Ok(RawFrameBound::Preceding(n))
        }
        WindowFrameBound::Following(Some(e)) => {
            let Some(k) = integer_constant(e) else {
                return unsupported("non-constant frame offset");
            };
            let Ok(n) = usize::try_from(k) else {
                return fail("frame offset must not be negative");
            };
            Ok(RawFrameBound::Following(n))
        }
    }
}

/// Translate a `RANGE` window frame bound (value-offset bounds are unsupported).
fn translate_range_bound(b: &WindowFrameBound) -> Result<RawRangeBound> {
    match b {
        WindowFrameBound::CurrentRow => Ok(RawRangeBound::CurrentRow),
        WindowFrameBound::Preceding(None) => Ok(RawRangeBound::UnboundedPreceding),
        WindowFrameBound::Following(None) => Ok(RawRangeBound::UnboundedFollowing),
        WindowFrameBound::Preceding(Some(_)) | WindowFrameBound::Following(Some(_)) => {
            unsupported("range frame with offset")
        }
    }
}

/// Translate a window frame specification (or the SQL / PostgreSQL §4.2.8 default frame when
/// `frame` is `None`: `RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW`).
fn translate_frame(frame: Option<&WindowFrame>) -> Result<RawWinFrame> {
    let Some(WindowFrame {
        units,
        start_bound,
        end_bound,
    }) = frame
    else {
        return Ok(RawWinFrame::Range {
            start_bound: RawRangeBound::UnboundedPreceding,
            end_bound: RawRangeBound::CurrentRow,
        });
    };
    match units {
        WindowFrameUnits::Rows => {
            let start = translate_rows_bound(start_bound)?;
            let end = match end_bound {
                Some(eb) => translate_rows_bound(eb)?,
                None => RawFrameBound::CurrentRow,
            };
            if start == RawFrameBound::UnboundedFollowing {
                return fail("frame start cannot be UNBOUNDED FOLLOWING");
            }
            if end == RawFrameBound::UnboundedPreceding {
                return fail("frame end cannot be UNBOUNDED PRECEDING");
            }
            if start == RawFrameBound::CurrentRow && matches!(end, RawFrameBound::Preceding(_)) {
                return fail("frame starting from current row cannot have preceding rows");
            }
            if matches!(start, RawFrameBound::Following(_))
                && matches!(end, RawFrameBound::Preceding(_) | RawFrameBound::CurrentRow)
            {
                return fail("frame starting from following row cannot have preceding rows");
            }
            Ok(RawWinFrame::Rows {
                start_bound: start,
                end_bound: end,
            })
        }
        WindowFrameUnits::Range => {
            let start = translate_range_bound(start_bound)?;
            let end = match end_bound {
                Some(eb) => translate_range_bound(eb)?,
                None => RawRangeBound::CurrentRow,
            };
            if start == RawRangeBound::UnboundedFollowing {
                return fail("frame start cannot be UNBOUNDED FOLLOWING");
            }
            if end == RawRangeBound::UnboundedPreceding {
                return fail("frame end cannot be UNBOUNDED PRECEDING");
            }
            Ok(RawWinFrame::Range {
                start_bound: start,
                end_bound: end,
            })
        }
        WindowFrameUnits::Groups => unsupported("window frame groups"),
    }
}

/// Translate the window function name, arguments, and optional `FILTER` clause into a [`RawWinFn`].
fn translate_win_fn(
    cat: &Catalog,
    scope: &Scope,
    agg: &mut Option<&mut AggBuilder>,
    win: &mut WinBuilder,
    name: &str,
    args: &[FunctionArg],
    filter: Option<&Expr>,
) -> Result<RawWinFn> {
    match name {
        "row_number" | "rank" | "dense_rank" => {
            if !args.is_empty() {
                return fail(format!("{name} takes no arguments"));
            }
            if filter.is_some() {
                return fail("FILTER is not supported for non-aggregate window functions");
            }
            Ok(match name {
                "row_number" => RawWinFn::RowNumber,
                "rank" => RawWinFn::Rank,
                _ => RawWinFn::DenseRank,
            })
        }
        other if is_aggregate_name(other, args.len()) => {
            let mut arg_cols = Vec::new();
            let op = match (other, args) {
                ("count", [FunctionArg::Unnamed(FunctionArgExpr::Wildcard)]) => AggOp::CountStar,
                ("count", [FunctionArg::Unnamed(FunctionArgExpr::Expr(e))]) => {
                    let raw = translate_win_subexpr(cat, scope, agg, e)?;
                    arg_cols.push(win.add_pre_expr(raw));
                    AggOp::Count
                }
                (
                    "sum" | "avg" | "min" | "max" | "stddev" | "stddev_samp" | "stddev_pop"
                    | "variance" | "var_samp" | "var_pop",
                    [FunctionArg::Unnamed(FunctionArgExpr::Expr(e))],
                ) => {
                    let raw = translate_win_subexpr(cat, scope, agg, e)?;
                    arg_cols.push(win.add_pre_expr(raw));
                    match other {
                        "sum" => AggOp::Sum,
                        "avg" => AggOp::Avg,
                        "min" => AggOp::Min,
                        "max" => AggOp::Max,
                        "stddev" | "stddev_samp" => AggOp::StddevSamp,
                        "stddev_pop" => AggOp::StddevPop,
                        "variance" | "var_samp" => AggOp::VarSamp,
                        _ => AggOp::VarPop,
                    }
                }
                _ => return unsupported("window aggregate"),
            };
            let filter_col = match filter {
                Some(pred) => {
                    let raw = translate_win_subexpr(cat, scope, agg, pred)?;
                    Some(win.add_pre_expr(raw))
                }
                None => None,
            };
            Ok(RawWinFn::Agg {
                op,
                args: arg_cols,
                filter: filter_col,
            })
        }
        _ => unsupported("window function"),
    }
}

/// Translate a window function call `f` (with `f.over.is_some()`) into `win` and return a
/// placeholder column reference to its result.
pub(crate) fn translate_window_call(
    cat: &Catalog,
    scope: &Scope,
    mut agg: Option<&mut AggBuilder>,
    win: &mut WinBuilder,
    f: &Function,
) -> Result<RawExpr> {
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
    let list = match args {
        FunctionArguments::List(list) => list,
        FunctionArguments::None => return unsupported("function without argument list"),
        FunctionArguments::Subquery(_) => return unsupported("subquery"),
    };
    match list.duplicate_treatment {
        None | Some(DuplicateTreatment::All) => {}
        Some(DuplicateTreatment::Distinct) => return unsupported("window aggregate distinct"),
    }
    if let Some(clause) = list.clauses.first() {
        return match clause {
            FunctionArgumentClause::OrderBy(_) => unsupported("window aggregate order by"),
            FunctionArgumentClause::IgnoreOrRespectNulls(_)
            | FunctionArgumentClause::Where(_)
            | FunctionArgumentClause::Limit(_)
            | FunctionArgumentClause::OnOverflow(_)
            | FunctionArgumentClause::Having(_)
            | FunctionArgumentClause::Separator(_)
            | FunctionArgumentClause::JsonNullClause(_)
            | FunctionArgumentClause::JsonReturningClause(_) => {
                unsupported("function argument clause")
            }
        };
    }

    let spec = match over {
        Some(WindowType::WindowSpec(spec)) => spec,
        Some(WindowType::NamedWindow(_)) => return unsupported("named window"),
        None => return fail("window function missing OVER clause"),
    };
    let WindowSpec {
        window_name,
        partition_by,
        order_by,
        window_frame,
    } = spec;
    refuse(window_name.is_some(), "named window")?;

    let func = translate_win_fn(
        cat,
        scope,
        &mut agg,
        win,
        &name,
        &list.args,
        filter.as_deref(),
    )?;

    let mut part_cols = Vec::with_capacity(partition_by.len());
    for pe in partition_by {
        let raw = translate_win_subexpr(cat, scope, &mut agg, pe)?;
        part_cols.push(win.add_pre_expr(raw));
    }
    let mut order_keys = Vec::with_capacity(order_by.len());
    for OrderByExpr {
        expr: oe,
        options,
        with_fill,
    } in order_by
    {
        refuse(with_fill.is_some(), "order by WITH FILL")?;
        let raw = translate_win_subexpr(cat, scope, &mut agg, oe)?;
        let col = win.add_pre_expr(raw);
        order_keys.push(sort_key(col, options)?);
    }
    let frame = translate_frame(window_frame.as_ref())?;

    Ok(win.add_call(RawWinCall {
        func,
        partition_by: part_cols,
        order_by: order_keys,
        frame,
    }))
}
