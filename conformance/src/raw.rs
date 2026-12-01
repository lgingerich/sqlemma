//! The wire protocol between this crate and `sqlemma-run`: one JSON object per line in each
//! direction. The Lean side (`Runner/RawPlan.lean`, `Runner/Handler.lean`) decodes and writes
//! exactly these shapes; `tests/contract.rs` sends every shape below to the built runner and
//! checks its answers, and `Tests/Runner.lean` pins the Lean half.

use std::fmt;

use serde::{Deserialize, Serialize};

/// A canonical type name, the only type vocabulary the front end knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum TypeName {
    Int,
    Text,
    Bool,
    Real,
}

/// The wire name, as serde writes it, so that it is spelled in one place.
impl fmt::Display for TypeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match serde_json::to_value(self) {
            Ok(serde_json::Value::String(name)) => f.write_str(&name),
            Ok(_) | Err(_) => Err(fmt::Error),
        }
    }
}

/// A literal: its canonical type and value. A real literal carries its source text, because the
/// front end does not interpret numbers it cannot represent exactly.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "ty", content = "value", rename_all = "lowercase")]
pub enum Literal {
    Int(i64),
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
    /// `x IN (a, b, ...)`, tested value first (SPEC.md §4.2).
    In,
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
    And(Box<RawExpr>, Box<RawExpr>),
    Or(Box<RawExpr>, Box<RawExpr>),
    Not(Box<RawExpr>),
    Ite(Box<RawExpr>, Box<RawExpr>, Box<RawExpr>),
    Coalesce(Box<RawExpr>, Box<RawExpr>),
    IsNull(Box<RawExpr>),
    Eq(Box<RawExpr>, Box<RawExpr>),
    NotDistinct(Box<RawExpr>, Box<RawExpr>),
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

/// The join kinds of Core's `JoinKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum JoinKind {
    Inner,
}

/// The set operations of Core's `SetOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SetOpKind {
    Union,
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

/// A request that changes the runner's tables: what a file's applied statements are logged as.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum Change {
    CreateTable {
        name: String,
        columns: Vec<TypeName>,
    },
    DropTable {
        name: String,
    },
    /// Append the rows of `query`; column `i` of the query goes to position `columns[i]`.
    Insert {
        table: String,
        columns: Vec<usize>,
        query: RawQuery,
    },
}

impl Change {
    /// The table the change is to.
    pub fn table(&self) -> &str {
        match self {
            Change::CreateTable { name, .. } | Change::DropTable { name } => name,
            Change::Insert { table, .. } => table,
        }
    }
}

/// The requests that are not changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum Request<'a> {
    /// Drop every table.
    Reset,
    Query {
        query: &'a RawQuery,
    },
}

/// A result value. Real values are not part of the M1 protocol.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Text(String),
}

/// The typed rows of a query.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct ResultSet {
    pub types: Vec<TypeName>,
    pub rows: Vec<Vec<Value>>,
}

/// The runner's answer to one request.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Response {
    /// A reset or a change succeeded.
    Ok(()),
    /// A query's result.
    Rows(ResultSet),
    Unsupported(String),
    /// `exec` returned the SQL runtime error.
    Error(()),
    /// The bound on intermediate row counts exceeded the runner's limit; nothing was evaluated.
    /// The bound is a natural number of any size (a product of table sizes), so it is kept as
    /// a JSON number rather than a fixed-width integer.
    TooLarge(serde_json::Number),
    Fail(String),
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the runner never writes, which `tests/contract.rs` therefore cannot cover.
    #[test]
    fn malformed_responses_are_rejected() {
        let parse = |s: &str| serde_json::from_str::<Response>(s);
        assert!(matches!(
            parse(r#"{"tooLarge":100000000000000000000000000000000000000000}"#),
            Ok(Response::TooLarge(_))
        ));
        assert!(parse(r#"{"ok":null,"fail":"x"}"#).is_err());
        assert!(parse(r#"{"rows":{"types":["int"],"rows":[[1.5]]}}"#).is_err());
        assert!(parse(r#"{"ok":{"types":[],"rows":[]}}"#).is_err());
    }

    #[test]
    fn type_names_display_as_on_the_wire() {
        assert_eq!(TypeName::Int.to_string(), "int");
        assert_eq!(TypeName::Real.to_string(), "real");
    }
}
