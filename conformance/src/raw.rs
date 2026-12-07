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
    Int4,
    Text,
    Bool,
    Real,
}

/// The wire name, as serde writes it, so that it is spelled in one place.
impl fmt::Display for TypeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_wire_name(self, f)
    }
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
    And(Box<RawExpr>, Box<RawExpr>),
    Or(Box<RawExpr>, Box<RawExpr>),
    Not(Box<RawExpr>),
    Ite(Box<RawExpr>, Box<RawExpr>, Box<RawExpr>),
    Coalesce(Box<RawExpr>, Box<RawExpr>),
    IsNull(Box<RawExpr>),
    Eq(Box<RawExpr>, Box<RawExpr>),
    NotDistinct(Box<RawExpr>, Box<RawExpr>),
    /// `expr IN (list)`, a derived form (SPEC.md §4.2) the runner expands into `=` and `OR`
    /// with PostgreSQL's typing of the list; `NOT IN` is its [`RawExpr::Not`].
    InList {
        expr: Box<RawExpr>,
        list: Vec<RawExpr>,
    },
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
}

/// The join kinds of `JoinKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum JoinKind {
    Inner,
    Left,
    Full,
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
}

/// A sort key: a column of the query's full schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SortKey {
    pub col: usize,
    pub desc: bool,
    pub nulls_first: bool,
}

/// The query root: a plan, its ordering and row window, and how many of the plan's leading
/// columns are returned. The columns after them only carry sort keys.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RawQuery {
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

    #[test]
    fn type_names_display_as_on_the_wire() {
        assert_eq!(TypeName::Int.to_string(), "int");
        assert_eq!(TypeName::Int4.to_string(), "int4");
        assert_eq!(TypeName::Real.to_string(), "real");
    }
}
