//! The plans of the wire protocol: positional, untyped queries, as `Runner/RawPlan.lean` decodes
//! them. The messages that carry them are [`crate::protocol`]'s. `tests/contract.rs` sends every
//! shape below to the built runner, and `Tests/Runner.lean` pins the Lean half.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::util::write_wire_name;

/// A canonical type name, the only type vocabulary the front end knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TypeName {
    Int,
    Int2,
    Int4,
    Text,
    Bool,
    Float4,
    Real,
    Bpchar,
    Numeric,
    Date,
    Time,
    Timestamp,
    Timestamptz,
    Interval,
}

/// The wire name, as serde writes it, so that it is spelled in one place.
impl fmt::Display for TypeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_wire_name(self, f)
    }
}

/// The three components of a PostgreSQL `INTERVAL` on the wire: months, days, and microseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntervalParts {
    pub months: i64,
    pub days: i64,
    pub usec: i64,
}

/// A literal: its canonical type and value. A real literal carries its source text, because the
/// front end does not interpret numbers it cannot represent exactly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "ty", content = "value", rename_all = "lowercase")]
pub enum Literal {
    Int(i64),
    Int4(i32),
    Text(String),
    Bool(bool),
    Real(String),
    Bpchar(String),
    Numeric(String),
    Date(String),
    Time(String),
    Timestamp(String),
    Timestamptz(String),
    Interval(IntervalParts),
}

/// An operator of SQL syntax, by canonical name. Operators are not SQL functions: a function
/// call written in SQL is a [`RawExpr::Call`], whatever its name, so it can never reach one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Operator {
    /// Unary `+`.
    Pos,
    /// Unary `-`.
    Neg,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    /// `||`.
    Concat,
    Lt,
    Le,
    Gt,
    Ge,
    /// `<>`.
    Ne,
    #[serde(rename = "extract_year")]
    ExtractYear,
    #[serde(rename = "extract_month")]
    ExtractMonth,
    #[serde(rename = "extract_day")]
    ExtractDay,
    #[serde(rename = "extract_quarter")]
    ExtractQuarter,
    #[serde(rename = "extract_dow")]
    ExtractDow,
    #[serde(rename = "extract_doy")]
    ExtractDoy,
    #[serde(rename = "extract_hour")]
    ExtractHour,
    #[serde(rename = "extract_minute")]
    ExtractMinute,
    #[serde(rename = "extract_second")]
    ExtractSecond,
    Like,
    #[serde(rename = "like_escape")]
    LikeEscape,
    #[serde(rename = "substring_from")]
    SubstringFrom,
    #[serde(rename = "substring_from_for")]
    SubstringFromFor,
}

/// A positional, untyped scalar expression.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum RawExpr {
    /// A column of an enclosing row frame; `depth` counts frames outward and is 0 in Core.
    Col {
        depth: usize,
        index: usize,
    },
    Lit(Literal),
    /// The SQL `NULL`; serializes as `{"null":null}`.
    Null(()),
    Op {
        name: Operator,
        args: Vec<RawExpr>,
    },
    /// A SQL function call, by its lower-case name as written.
    Call {
        #[serde(rename = "fn")]
        func: String,
        args: Vec<RawExpr>,
    },
    /// An explicit cast `CAST(expr AS ty)` or `expr::ty`.
    Cast {
        expr: Box<RawExpr>,
        ty: TypeName,
    },
    /// A `NUMERIC(precision, scale)` typmod cast (rounding and overflow check).
    CastNumeric {
        expr: Box<RawExpr>,
        precision: u32,
        scale: u32,
    },
    /// A `CHAR(len)` assignment typmod cast (strips trailing spaces, errors on length `> len`,
    /// else right-pads with ASCII spaces to `len`).
    PadBpchar {
        expr: Box<RawExpr>,
        len: u32,
    },
    And(Box<RawExpr>, Box<RawExpr>),
    Or(Box<RawExpr>, Box<RawExpr>),
    Not(Box<RawExpr>),
    Ite(Box<RawExpr>, Box<RawExpr>, Box<RawExpr>),
    Coalesce(Box<RawExpr>, Box<RawExpr>),
    IsNull(Box<RawExpr>),
    /// `NULLIF(left, right)`: elaborated with a shared type between `=` and the `ELSE` branch.
    NullIf {
        left: Box<RawExpr>,
        right: Box<RawExpr>,
    },
    /// Simple `CASE operand WHEN w₁ THEN t₁ ... ELSE else_result END`.
    SimpleCase {
        operand: Box<RawExpr>,
        whens: Vec<(RawExpr, RawExpr)>,
        #[serde(rename = "elseResult")]
        else_result: Box<RawExpr>,
    },
    Eq(Box<RawExpr>, Box<RawExpr>),
    NotDistinct(Box<RawExpr>, Box<RawExpr>),
    /// `expr IN (list)`, a derived form (SPEC.md §4.2) the runner expands into `=` and `OR`
    /// with PostgreSQL's typing of the list; `NOT IN` is its [`RawExpr::Not`].
    InList {
        expr: Box<RawExpr>,
        list: Vec<RawExpr>,
    },
    /// A scalar subquery over a one-column plan (`SPEC.md` §6.4). The plan's node expressions
    /// see the row of this expression one frame further out.
    Scalar {
        mode: ScalarMode,
        plan: Box<RawPlan>,
    },
    /// A quantified predicate: the Kleene `or` (`any`) or `and` (`all`) of `pred` over the rows
    /// of `plan`. `pred` is evaluated with the subquery's row at depth 0, so the row of this
    /// expression is at depth 1 there.
    Quant {
        quant: Quant,
        plan: Box<RawPlan>,
        pred: Box<RawExpr>,
    },
}

/// What a scalar subquery does with more than one row (`ScalarMode` in Core).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum ScalarMode {
    /// The SQL runtime error, as ISO SQL and PostgreSQL require.
    ErrorOnMany,
    /// Any one of the rows.
    AnyRow,
}

/// The quantifiers of `Quant` in Core.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Quant {
    Any,
    All,
}

impl RawExpr {
    /// A column of the current row.
    pub fn col(index: usize) -> RawExpr {
        RawExpr::Col { depth: 0, index }
    }

    /// An operator applied to arguments.
    pub fn op(name: Operator, args: Vec<RawExpr>) -> RawExpr {
        RawExpr::Op { name, args }
    }

    /// The expression moved one frame inward: every column of depth `cutoff` or more reads one
    /// frame further out, so the expression means the same under one more frame (de Bruijn
    /// shifting). Columns below `cutoff` are bound inside the expression.
    #[must_use]
    pub fn shifted(&self, cutoff: usize) -> RawExpr {
        let mut e = self.clone();
        e.shift(cutoff);
        e
    }

    fn shift(&mut self, cutoff: usize) {
        self.shift_by(cutoff, 1);
    }

    /// Shifts every free column reference of depth `>= cutoff` up by `delta`.
    pub fn shift_by(&mut self, cutoff: usize, delta: usize) {
        if delta == 0 {
            return;
        }
        self.walk_mut(cutoff, &mut |depth, _, frames| {
            if *depth >= frames {
                *depth += delta;
            }
        });
    }

    /// Whether the expression reads a column of the frame at depth `frames` (its own row when
    /// `frames` is 0), and whether it reads a column further out.
    #[must_use]
    pub fn reads(&self, frames: usize) -> (bool, bool) {
        let (mut here, mut outer) = (false, false);
        self.walk(frames, &mut |depth, _, frames| {
            if depth == frames {
                here = true;
            } else if depth > frames {
                outer = true;
            }
        });
        (here, outer)
    }

    /// Whether `self` contains any `RawPlan::RelRef { depth: target }` (inside a subquery).
    pub(crate) fn refs_rel(&self, target: usize) -> bool {
        match self {
            RawExpr::Col { .. } | RawExpr::Lit(_) | RawExpr::Null(()) => false,
            RawExpr::Op { args, .. } | RawExpr::Call { args, .. } => {
                args.iter().any(|a| a.refs_rel(target))
            }
            RawExpr::Cast { expr: a, .. }
            | RawExpr::CastNumeric { expr: a, .. }
            | RawExpr::PadBpchar { expr: a, .. }
            | RawExpr::Not(a)
            | RawExpr::IsNull(a) => a.refs_rel(target),
            RawExpr::And(a, b)
            | RawExpr::Or(a, b)
            | RawExpr::Coalesce(a, b)
            | RawExpr::Eq(a, b)
            | RawExpr::NotDistinct(a, b)
            | RawExpr::NullIf { left: a, right: b } => a.refs_rel(target) || b.refs_rel(target),
            RawExpr::Ite(a, b, c) => a.refs_rel(target) || b.refs_rel(target) || c.refs_rel(target),
            RawExpr::SimpleCase {
                operand,
                whens,
                else_result,
            } => {
                operand.refs_rel(target)
                    || whens
                        .iter()
                        .any(|(w, t)| w.refs_rel(target) || t.refs_rel(target))
                    || else_result.refs_rel(target)
            }
            RawExpr::InList { expr: a, list } => {
                a.refs_rel(target) || list.iter().any(|x| x.refs_rel(target))
            }
            RawExpr::Scalar { plan, .. } => plan.refs_rel(target),
            RawExpr::Quant { plan, pred, .. } => plan.refs_rel(target) || pred.refs_rel(target),
        }
    }

    /// Calls `f(depth, index, frames)` on every column reference without mutating or cloning.
    pub(crate) fn walk(&self, frames: usize, f: &mut impl FnMut(usize, usize, usize)) {
        match self {
            RawExpr::Col { depth, index } => f(*depth, *index, frames),
            RawExpr::Lit(_) | RawExpr::Null(()) => {}
            RawExpr::Op { args, .. } | RawExpr::Call { args, .. } => {
                for a in args {
                    a.walk(frames, f);
                }
            }
            RawExpr::Cast { expr: a, .. }
            | RawExpr::CastNumeric { expr: a, .. }
            | RawExpr::PadBpchar { expr: a, .. }
            | RawExpr::Not(a)
            | RawExpr::IsNull(a) => {
                a.walk(frames, f);
            }
            RawExpr::And(a, b)
            | RawExpr::Or(a, b)
            | RawExpr::Coalesce(a, b)
            | RawExpr::Eq(a, b)
            | RawExpr::NotDistinct(a, b)
            | RawExpr::NullIf { left: a, right: b } => {
                a.walk(frames, f);
                b.walk(frames, f);
            }
            RawExpr::Ite(a, b, c) => {
                a.walk(frames, f);
                b.walk(frames, f);
                c.walk(frames, f);
            }
            RawExpr::SimpleCase {
                operand,
                whens,
                else_result,
            } => {
                operand.walk(frames, f);
                for (w, t) in whens {
                    w.walk(frames, f);
                    t.walk(frames, f);
                }
                else_result.walk(frames, f);
            }
            RawExpr::InList { expr, list } => {
                expr.walk(frames, f);
                for a in list {
                    a.walk(frames, f);
                }
            }
            RawExpr::Scalar { plan, .. } => plan.walk(frames, f),
            RawExpr::Quant { plan, pred, .. } => {
                plan.walk(frames, f);
                pred.walk(frames + 1, f);
            }
        }
    }

    /// Remap column indices of the current row frame (`depth == 0` at the root, adjusted across
    /// binders). Used by the window builder to resolve placeholder window-column references once
    /// the pre-window schema width is finalized.
    pub fn remap_depth0(&mut self, f: &mut impl FnMut(&mut usize)) {
        self.walk_mut(0, &mut |depth, index, frames| {
            if *depth == frames {
                f(index);
            }
        });
    }

    /// Calls `f` on the depth and index of every column, with the number of frames between the
    /// column's position and the frame that was at depth `frames` here.
    fn walk_mut(&mut self, frames: usize, f: &mut impl FnMut(&mut usize, &mut usize, usize)) {
        match self {
            RawExpr::Col { depth, index } => f(depth, index, frames),
            RawExpr::Lit(_) | RawExpr::Null(()) => {}
            RawExpr::Op { args, .. } | RawExpr::Call { args, .. } => {
                for a in args {
                    a.walk_mut(frames, f);
                }
            }
            RawExpr::Cast { expr: a, .. }
            | RawExpr::CastNumeric { expr: a, .. }
            | RawExpr::PadBpchar { expr: a, .. }
            | RawExpr::Not(a)
            | RawExpr::IsNull(a) => {
                a.walk_mut(frames, f);
            }
            RawExpr::And(a, b)
            | RawExpr::Or(a, b)
            | RawExpr::Coalesce(a, b)
            | RawExpr::Eq(a, b)
            | RawExpr::NotDistinct(a, b)
            | RawExpr::NullIf { left: a, right: b } => {
                a.walk_mut(frames, f);
                b.walk_mut(frames, f);
            }
            RawExpr::Ite(a, b, c) => {
                a.walk_mut(frames, f);
                b.walk_mut(frames, f);
                c.walk_mut(frames, f);
            }
            RawExpr::SimpleCase {
                operand,
                whens,
                else_result,
            } => {
                operand.walk_mut(frames, f);
                for (w, t) in whens {
                    w.walk_mut(frames, f);
                    t.walk_mut(frames, f);
                }
                else_result.walk_mut(frames, f);
            }
            RawExpr::InList { expr, list } => {
                expr.walk_mut(frames, f);
                for a in list {
                    a.walk_mut(frames, f);
                }
            }
            RawExpr::Scalar { plan, .. } => plan.walk_mut(frames, f),
            RawExpr::Quant { plan, pred, .. } => {
                plan.walk_mut(frames, f);
                pred.walk_mut(frames + 1, f);
            }
        }
    }
}

impl RawPlan {
    /// Shifts every free column reference of depth `>= cutoff` up by `delta` (moving the plan
    /// under `delta` additional enclosing row frames).
    pub fn shift_by(&mut self, cutoff: usize, delta: usize) {
        if delta == 0 {
            return;
        }
        self.walk_mut(cutoff, &mut |depth, _, frames| {
            if *depth >= frames {
                *depth += delta;
            }
        });
    }

    /// Shifts every free column reference of depth `> cutoff` down by 1 (removing an unused
    /// enclosing row frame at `cutoff`).
    pub fn unshift(&mut self, cutoff: usize) {
        self.walk_mut(cutoff, &mut |depth, _, frames| {
            if *depth > frames {
                *depth -= 1;
            }
        });
    }

    /// Whether any expression inside this plan reads the enclosing row frame at `depth`.
    #[must_use]
    pub fn reads_frame(&self, depth: usize) -> bool {
        let mut found = false;
        self.walk(depth, &mut |d, _, frames| {
            if d == frames {
                found = true;
            }
        });
        found
    }

    /// Read-only [`RawPlan::walk_mut`]: calls `f(depth, index, frames)` on every column reference
    /// in the plan's expressions without cloning.
    pub fn walk(&self, frames: usize, f: &mut impl FnMut(usize, usize, usize)) {
        match self {
            RawPlan::Scan(_) | RawPlan::RelRef { .. } => {}
            RawPlan::Values { rows, .. } => {
                for e in rows.iter().flatten() {
                    e.walk(frames, f);
                }
            }
            RawPlan::Filter { input, pred } => {
                input.walk(frames, f);
                pred.walk(frames + 1, f);
            }
            RawPlan::Project { input, exprs } => {
                input.walk(frames, f);
                for e in exprs {
                    e.walk(frames + 1, f);
                }
            }
            RawPlan::Join {
                left, right, on, ..
            } => {
                left.walk(frames, f);
                right.walk(frames, f);
                on.walk(frames + 1, f);
            }
            RawPlan::DepJoin {
                left, right, on, ..
            } => {
                left.walk(frames, f);
                right.walk(frames + 1, f);
                on.walk(frames + 1, f);
            }
            RawPlan::SetOp { left, right, .. } => {
                left.walk(frames, f);
                right.walk(frames, f);
            }
            RawPlan::Distinct(input)
            | RawPlan::Limit { input, .. }
            | RawPlan::Aggregate { input, .. }
            | RawPlan::Window { input, .. } => input.walk(frames, f),
            RawPlan::LetRel { bound, body } => {
                bound.walk(frames, f);
                body.walk(frames, f);
            }
            RawPlan::LetRec {
                base, step, body, ..
            } => {
                base.walk(frames, f);
                step.walk(frames, f);
                body.walk(frames, f);
            }
        }
    }

    /// [`RawExpr::walk_mut`] over the plan's expressions: a node's expressions see its input
    /// row as one more frame, and `VALUES` rows see none (`SPEC.md` §4.3).
    fn walk_mut(&mut self, frames: usize, f: &mut impl FnMut(&mut usize, &mut usize, usize)) {
        match self {
            RawPlan::Scan(_) | RawPlan::RelRef { .. } => {}
            RawPlan::Values { rows, .. } => {
                for e in rows.iter_mut().flatten() {
                    e.walk_mut(frames, f);
                }
            }
            RawPlan::Filter { input, pred } => {
                input.walk_mut(frames, f);
                pred.walk_mut(frames + 1, f);
            }
            RawPlan::Project { input, exprs } => {
                input.walk_mut(frames, f);
                for e in exprs {
                    e.walk_mut(frames + 1, f);
                }
            }
            RawPlan::Join {
                left, right, on, ..
            } => {
                left.walk_mut(frames, f);
                right.walk_mut(frames, f);
                on.walk_mut(frames + 1, f);
            }
            RawPlan::DepJoin {
                left, right, on, ..
            } => {
                left.walk_mut(frames, f);
                right.walk_mut(frames + 1, f);
                on.walk_mut(frames + 1, f);
            }
            RawPlan::SetOp { left, right, .. } => {
                left.walk_mut(frames, f);
                right.walk_mut(frames, f);
            }
            RawPlan::Distinct(input)
            | RawPlan::Limit { input, .. }
            | RawPlan::Aggregate { input, .. }
            | RawPlan::Window { input, .. } => input.walk_mut(frames, f),
            RawPlan::LetRel { bound, body } => {
                bound.walk_mut(frames, f);
                body.walk_mut(frames, f);
            }
            RawPlan::LetRec {
                base, step, body, ..
            } => {
                base.walk_mut(frames, f);
                step.walk_mut(frames, f);
                body.walk_mut(frames, f);
            }
        }
    }

    /// Whether `self` contains any `RawPlan::RelRef { depth: target }`.
    pub(crate) fn refs_rel(&self, target: usize) -> bool {
        match self {
            RawPlan::Scan(_) => false,
            RawPlan::RelRef { depth } => *depth == target,
            RawPlan::Values { rows, .. } => rows.iter().flatten().any(|e| e.refs_rel(target)),
            RawPlan::Filter { input, pred } => input.refs_rel(target) || pred.refs_rel(target),
            RawPlan::Project { input, exprs } => {
                input.refs_rel(target) || exprs.iter().any(|e| e.refs_rel(target))
            }
            RawPlan::Distinct(input)
            | RawPlan::Limit { input, .. }
            | RawPlan::Aggregate { input, .. }
            | RawPlan::Window { input, .. } => input.refs_rel(target),
            RawPlan::Join {
                left, right, on, ..
            }
            | RawPlan::DepJoin {
                left, right, on, ..
            } => left.refs_rel(target) || right.refs_rel(target) || on.refs_rel(target),
            RawPlan::SetOp { left, right, .. } => left.refs_rel(target) || right.refs_rel(target),
            RawPlan::LetRel { bound, body } => bound.refs_rel(target) || body.refs_rel(target + 1),
            RawPlan::LetRec {
                base, step, body, ..
            } => base.refs_rel(target) || step.refs_rel(target + 1) || body.refs_rel(target + 1),
        }
    }
}

/// The join kinds of `JoinKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum JoinKind {
    Inner,
    Left,
    Full,
}

/// The dependent join kinds of `RawDepKind` (`LATERAL` derived tables).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum DepJoinKind {
    Inner,
    Left,
}

/// The set operations of `SetOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SetOpKind {
    Union,
    Intersect,
    Except,
}

/// The canonical wire names of aggregate functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum AggOp {
    CountStar,
    Count,
    Sum,
    Avg,
    Min,
    Max,
    #[serde(rename = "stddev_samp")]
    StddevSamp,
    #[serde(rename = "stddev_pop")]
    StddevPop,
    #[serde(rename = "var_samp")]
    VarSamp,
    #[serde(rename = "var_pop")]
    VarPop,
}

/// A positional aggregate call over columns of the aggregate's input plan.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RawAggCall {
    pub op: AggOp,
    pub args: Vec<usize>,
    pub distinct: bool,
    pub filter: Option<usize>,
    pub order: Vec<SortKey>,
}

/// One endpoint of a `ROWS` window frame (`FrameBound` in Core).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum RawFrameBound {
    UnboundedPreceding,
    Preceding(usize),
    CurrentRow,
    Following(usize),
    UnboundedFollowing,
}

/// One endpoint of a `RANGE` window frame (`RangeBound` in Core).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum RawRangeBound {
    UnboundedPreceding,
    CurrentRow,
    UnboundedFollowing,
}

/// A window frame specification (`WinFrame` in Core).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "lowercase")]
pub enum RawWinFrame {
    #[serde(rename_all = "camelCase")]
    Rows {
        start_bound: RawFrameBound,
        end_bound: RawFrameBound,
    },
    #[serde(rename_all = "camelCase")]
    Range {
        start_bound: RawRangeBound,
        end_bound: RawRangeBound,
    },
}

/// A window function over columns of the window node's input plan (`RawWinFn` in Runner).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum RawWinFn {
    RowNumber,
    Rank,
    DenseRank,
    Agg {
        op: AggOp,
        args: Vec<usize>,
        filter: Option<usize>,
    },
}

/// One window call over columns of the window node's input plan (`RawWinCall` in Runner).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RawWinCall {
    #[serde(rename = "fn")]
    pub func: RawWinFn,
    pub partition_by: Vec<usize>,
    pub order_by: Vec<SortKey>,
    pub frame: RawWinFrame,
}

/// A positional, untyped plan.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum RawPlan {
    Scan(String),
    Values {
        arity: usize,
        rows: Vec<Vec<RawExpr>>,
    },
    Filter {
        input: Box<RawPlan>,
        pred: RawExpr,
    },
    Project {
        input: Box<RawPlan>,
        exprs: Vec<RawExpr>,
    },
    Distinct(Box<RawPlan>),
    Join {
        kind: JoinKind,
        left: Box<RawPlan>,
        right: Box<RawPlan>,
        on: RawExpr,
    },
    DepJoin {
        kind: DepJoinKind,
        left: Box<RawPlan>,
        right: Box<RawPlan>,
        on: RawExpr,
    },
    SetOp {
        op: SetOpKind,
        all: bool,
        left: Box<RawPlan>,
        right: Box<RawPlan>,
    },
    Limit {
        input: Box<RawPlan>,
        order: Vec<SortKey>,
        fetch: Option<u64>,
        offset: u64,
    },
    Aggregate {
        input: Box<RawPlan>,
        group: Option<Vec<usize>>,
        calls: Vec<RawAggCall>,
    },
    Window {
        input: Box<RawPlan>,
        calls: Vec<RawWinCall>,
    },
    LetRel {
        bound: Box<RawPlan>,
        body: Box<RawPlan>,
    },
    LetRec {
        all: bool,
        base: Box<RawPlan>,
        step: Box<RawPlan>,
        body: Box<RawPlan>,
    },
    RelRef {
        depth: usize,
    },
}

/// A sort key: a column of the query's full schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SortKey {
    pub col: usize,
    pub desc: bool,
    pub nulls_first: bool,
}

/// The query root: optional statement parameter types, a plan, its ordering and row window,
/// and how many of the plan's leading columns are returned. The columns after them only carry
/// sort keys.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RawQuery {
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub params: Vec<TypeName>,
    pub plan: RawPlan,
    pub order: Vec<SortKey>,
    pub fetch: Option<u64>,
    pub offset: u64,
    pub width: usize,
}

impl RawQuery {
    /// The query returning the first `width` columns of every row of `plan`, unordered.
    pub fn new(plan: RawPlan, width: usize) -> RawQuery {
        RawQuery {
            params: Vec::new(),
            plan,
            order: Vec::new(),
            fetch: None,
            offset: 0,
            width,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn col(depth: usize, index: usize) -> RawExpr {
        RawExpr::Col { depth, index }
    }

    /// Shifting moves free columns only: inside a subquery's node expressions and a quantifier's
    /// predicate one more frame is bound, and `VALUES` rows bind none.
    #[test]
    fn shifting_moves_free_columns_only() {
        let eq = |a, b| RawExpr::Eq(Box::new(a), Box::new(b));
        // `c3 AND ALL (SELECT * FROM t WHERE c0 = <filter>  UNION ALL VALUES (<row>)) <pred>`,
        // with the subquery's own columns at depth 0 inside it.
        let e = |outer: usize, filter: usize, row: usize, pred: usize| {
            RawExpr::And(
                Box::new(col(outer, 3)),
                Box::new(RawExpr::Quant {
                    quant: Quant::All,
                    plan: Box::new(RawPlan::SetOp {
                        op: SetOpKind::Union,
                        all: true,
                        left: Box::new(RawPlan::Filter {
                            input: Box::new(RawPlan::Scan("t".into())),
                            pred: eq(col(0, 0), col(filter, 1)),
                        }),
                        right: Box::new(RawPlan::Values {
                            arity: 1,
                            rows: vec![vec![col(row, 4)]],
                        }),
                    }),
                    pred: Box::new(eq(col(0, 0), col(pred, 2))),
                }),
            )
        };
        assert_eq!(e(0, 1, 0, 1).shifted(0), e(1, 2, 1, 2));
        // Every free column reads the frame at depth 0, and after the shift none does.
        assert_eq!(e(0, 1, 0, 1).reads(0), (true, false));
        assert_eq!(e(1, 2, 1, 2).reads(0), (false, true));
        assert_eq!(e(0, 2, 0, 1).reads(0), (true, true));
    }

    #[test]
    fn type_names_display_as_on_the_wire() {
        assert_eq!(TypeName::Int.to_string(), "int");
        assert_eq!(TypeName::Int2.to_string(), "int2");
        assert_eq!(TypeName::Int4.to_string(), "int4");
        assert_eq!(TypeName::Real.to_string(), "real");
        assert_eq!(TypeName::Bpchar.to_string(), "bpchar");
    }
}
