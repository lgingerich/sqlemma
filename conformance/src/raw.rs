//! The wire protocol between this crate and `sqlemma-run`: one JSON object per line in each
//! direction. The Lean side decodes and writes exactly these shapes: `Runner/Protocol.lean` the
//! requests and responses, `Runner/RawPlan.lean` the plans they carry. `tests/contract.rs` sends
//! every shape below to the built runner and checks its answers, and `Tests/Runner.lean` pins the
//! Lean half. Both sides name the protocol by [`PROTOCOL_VERSION`], which the client checks when
//! it starts a runner.

use std::fmt;

use serde::{Deserialize, Serialize};

/// The version of the protocol this crate speaks: the runner's answer to [`Request::Hello`] must
/// be this (`protocolVersion` in `Runner/Protocol.lean`). A change to any message shape bumps it
/// on both sides.
pub const PROTOCOL_VERSION: u64 = 1;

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
    /// Ask for the protocol version.
    Hello,
    /// Drop every table.
    Reset,
    Query {
        query: &'a RawQuery,
    },
    /// Falsify every registered rule and law probe at every node of the query's plan
    /// (`SPEC.md` §9.4), skipping a comparison when either side's intermediate row bound
    /// exceeds `max_rows`.
    Falsify {
        query: &'a RawQuery,
        #[serde(rename = "maxRows")]
        max_rows: u64,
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

/// The relation a probe claims between the original and the rewritten plan (`SPEC.md` §6.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Relation {
    Equiv,
    Refines,
    RefinesRemoveErr,
}

/// The wire name, as serde writes it, so that it is spelled in one place.
impl fmt::Display for Relation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match serde_json::to_value(self) {
            Ok(serde_json::Value::String(name)) => f.write_str(&name),
            Ok(_) | Err(_) => Err(fmt::Error),
        }
    }
}

/// What one probe did over one query: comparisons made, comparisons skipped by the row limit,
/// and comparisons that violated the probe's relation (a subset of those made).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct ProbeTally {
    pub name: String,
    pub relation: Relation,
    pub checked: u64,
    pub skipped: u64,
    pub violated: u64,
}

/// One side of a violation: the runtime error, or the row count and a few rows. When both
/// sides are results, each side's sample is rows it has and the other lacks.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    Error(()),
    Rows { count: u64, sample: Vec<Vec<Value>> },
}

/// A comparison that violated its probe's relation, at the node of the given pre-order index
/// of the query's plan (the root is 0).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct Violation {
    pub probe: String,
    pub relation: Relation,
    pub node: u64,
    pub original: Outcome,
    pub rewritten: Outcome,
}

/// What falsifying one query found: a tally for every registered probe, in registry order,
/// and the first few violations (every violation is counted in the tallies).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct FalsifyReport {
    pub probes: Vec<ProbeTally>,
    pub violations: Vec<Violation>,
}

/// The runner's answer to one request.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Response {
    /// The runner's protocol version, the answer to [`Request::Hello`].
    Hello {
        protocol: u64,
    },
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
    /// What a `falsify` request found.
    Falsified(FalsifyReport),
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
        assert_eq!(Relation::RefinesRemoveErr.to_string(), "refinesRemoveErr");
    }

    /// The real runner reports no violation for a proved rule, so `tests/contract.rs` cannot
    /// make it write one; these lines are the ones `Tests/Falsify.lean` pins.
    #[test]
    fn violations_decode_as_the_runner_writes_them() {
        let line = r#"{"falsified":{"probes":[{"checked":1,"name":"dropFilter","relation":"equiv","skipped":0,"violated":1}],"violations":[{"node":0,"original":{"rows":{"count":1,"sample":[]}},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":2,"sample":[[2]]}}}]}}"#;
        assert_eq!(
            serde_json::from_str::<Response>(line).unwrap(),
            Response::Falsified(FalsifyReport {
                probes: vec![ProbeTally {
                    name: "dropFilter".into(),
                    relation: Relation::Equiv,
                    checked: 1,
                    skipped: 0,
                    violated: 1,
                }],
                violations: vec![Violation {
                    probe: "dropFilter".into(),
                    relation: Relation::Equiv,
                    node: 0,
                    original: Outcome::Rows {
                        count: 1,
                        sample: vec![]
                    },
                    rewritten: Outcome::Rows {
                        count: 2,
                        sample: vec![vec![Value::Int(2)]]
                    },
                }],
            })
        );
        let error = r#"{"node":0,"original":{"error":null},"probe":"splitAsEquiv","relation":"equiv","rewritten":{"rows":{"count":1,"sample":[[1]]}}}"#;
        assert_eq!(
            serde_json::from_str::<Violation>(error).unwrap().original,
            Outcome::Error(())
        );
    }
}
