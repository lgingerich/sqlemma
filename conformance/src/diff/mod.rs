//! Unified multi-engine differential testing, fuzzing, optimizer bisection, per-rule
//! falsification, translation validation, TPC-H, `sqllogictest`, and live PostgreSQL
//! differential & regression replay.

pub mod engine;
pub mod generator;
mod pg_gen;
pub mod pg_regress;
pub mod postgres;
pub mod runner;

#[cfg(feature = "datafusion")]
pub mod datafusion;

use crate::raw::TypeName;

/// One self-contained SQL differential, fuzz, or boundary test case shared by all engines
/// (`diff/runner.rs`, `diff/generator.rs`, `diff/postgres.rs`, `diff/pg_gen.rs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffCase {
    /// Human-readable case identifier.
    pub name: String,
    /// Optional DDL/DML setup statements executed before `query`.
    /// When empty, engine-backed runners execute `query` against the already-loaded fixture.
    pub setup: Vec<String>,
    /// SQL query to plan and execute.
    pub query: String,
    /// Whether top-level row order is significant (`ORDER BY` comparison vs multiset bag).
    pub ordered: bool,
    /// When `true`, `sqlemma` claims this query's operators/aggregates are error-free, so a
    /// runtime error from a reference engine is a soundness violation.
    pub expect_error_free: bool,
    /// Optional statement parameters: `(type, json_arg_for_sqlemma, sql_literal_for_pg_execute)`.
    pub params: Vec<(TypeName, serde_json::Value, String)>,
}

impl DiffCase {
    /// Construct a fixture-backed unordered differential test case.
    pub fn new(name: impl Into<String>, query: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            setup: Vec::new(),
            query: query.into(),
            ordered: false,
            expect_error_free: false,
            params: Vec::new(),
        }
    }

    /// Construct a fixture-backed ordered (`ORDER BY`) differential test case.
    pub fn ordered(name: impl Into<String>, query: impl Into<String>) -> Self {
        Self {
            ordered: true,
            ..Self::new(name, query)
        }
    }
}

pub use crate::util::Rng;
