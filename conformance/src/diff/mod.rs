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

/// Deterministic xorshift64 pseudo-random number generator (zero external dependencies), shared
/// by both [`generator`] and `pg_gen`.
#[derive(Clone, Debug)]
pub(crate) struct Rng(u64);

impl Rng {
    /// Create a new PRNG from `seed`, falling back to a non-zero constant if `seed == 0`.
    pub(crate) fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    /// Advance the state and return the next 64-bit word.
    pub(crate) fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// Return a uniform index in `0..bound` (or `0` when `bound <= 1`).
    pub(crate) fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let Ok(bound_u64) = u64::try_from(bound) else {
            return 0;
        };
        usize::try_from(self.next_u64() % bound_u64).unwrap_or(0)
    }

    /// Return `true` with probability `1/2`.
    pub(crate) fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    /// Return `true` with probability `num / den`.
    pub(crate) fn gen_ratio(&mut self, num: usize, den: usize) -> bool {
        self.gen_range(den) < num
    }

    /// Choose a random element from `items`, or `None` if empty.
    pub(crate) fn choose<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() {
            None
        } else {
            items.get(self.gen_range(items.len()))
        }
    }

    /// Pick a random `&str` from `items`, or `""` if empty.
    pub(crate) fn pick<'a>(&mut self, items: &'a [&'a str]) -> &'a str {
        let idx = self.gen_range(items.len());
        items.get(idx).copied().unwrap_or("")
    }
}
