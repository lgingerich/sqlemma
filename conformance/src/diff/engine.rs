//! Unified synchronous SQL engine abstraction for multi-engine differential testing,
//! optimizer bisection, rewrite soundness checks, translation validation, and per-rule
//! falsification.
//!
//! This module has zero engine-specific dependencies so the default `conformance` build stays
//! lightweight while `PostgresEngine` and feature-gated engines (such as `DataFusionEngine`)
//! share one common interface.

use std::fmt;

use thiserror::Error;

/// Infrastructure or protocol error raised by a [`SqlEngine`] implementation.
///
/// Query-level SQL syntax, planning, or runtime errors are represented as
/// [`EngineOutcome::Error`] rather than `Err(SqlEngineError)`.
#[derive(Debug, Error)]
pub enum SqlEngineError {
    #[error("failed to spawn `{program}`: {source}")]
    Spawn {
        program: String,
        #[source]
        source: std::io::Error,
    },
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("engine setup or execution error: {0}")]
    Engine(String),
    #[error("sqlemma-api client error: {0}")]
    Api(String),
    #[error("operation not supported by this engine: {0}")]
    UnsupportedOperation(String),
}

/// Outcome of executing a SQL query on a [`SqlEngine`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EngineOutcome {
    /// Execution succeeded and produced string-normalized rows together with engine type names.
    ///
    /// `None` represents SQL `NULL`; `Some(s)` is a canonical engine-formatted cell value.
    Rows {
        rows: Vec<Vec<Option<String>>>,
        types: Vec<String>,
    },
    /// Execution returned a clean SQL planning or runtime error.
    Error(String),
    /// Execution panicked (caught cleanly, e.g. via a spawned worker task).
    Panic(String),
    /// The query uses a construct outside the engine's or harness's supported subset.
    Unsupported(String),
}

impl EngineOutcome {
    /// Render one row canonically so `None` (`NULL`) and `Some("NULL")` never collide.
    fn render_row(row: &[Option<String>]) -> String {
        let mut out = String::from("[");
        for (idx, cell) in row.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            match cell {
                None => out.push_str("NULL"),
                Some(val) => {
                    // JSON-escape string values so commas, quotes, and brackets are unambiguous.
                    let escaped = serde_json::Value::String(val.clone()).to_string();
                    out.push_str(&escaped);
                }
            }
        }
        out.push(']');
        out
    }

    /// Return a canonically sorted multiset (bag) of rendered rows, or `None` if this outcome
    /// is not [`EngineOutcome::Rows`].
    pub fn canonical_bag(&self) -> Option<Vec<String>> {
        match self {
            Self::Rows { rows, types: _ } => {
                let mut bag: Vec<String> = rows.iter().map(|r| Self::render_row(r)).collect();
                bag.sort();
                Some(bag)
            }
            Self::Error(_) | Self::Panic(_) | Self::Unsupported(_) => None,
        }
    }

    /// Return `true` if both outcomes are [`EngineOutcome::Rows`] with equal row multisets.
    pub fn bags_equal(&self, other: &Self) -> bool {
        match (self.canonical_bag(), other.canonical_bag()) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }

    /// Return `true` if both outcomes are [`EngineOutcome::Rows`] with identical row sequences.
    pub fn rows_equal_ordered(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Rows { rows: a, types: _ }, Self::Rows { rows: b, types: _ }) => a == b,
            _ => false,
        }
    }

    /// Return the row count when this outcome is [`EngineOutcome::Rows`].
    pub fn row_count(&self) -> Option<usize> {
        match self {
            Self::Rows { rows, types: _ } => Some(rows.len()),
            Self::Error(_) | Self::Panic(_) | Self::Unsupported(_) => None,
        }
    }

    /// Concise human-readable summary for reports and diagnostics.
    pub fn short_summary(&self) -> String {
        match self {
            Self::Rows { rows, types: _ } => format!("Rows({})", rows.len()),
            Self::Error(msg) => format!("Error({msg})"),
            Self::Panic(msg) => format!("Panic({msg})"),
            Self::Unsupported(msg) => format!("Unsupported({msg})"),
        }
    }
}

/// How floating-point division by zero behaves in a SQL dialect.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FloatDivByZero {
    /// Raises a runtime error (e.g. PostgreSQL).
    #[default]
    Trap,
    /// Produces IEEE-754 `Inf` / `NaN` without raising an error (e.g. `DataFusion`).
    IeeeNonTrapping,
}

/// Pure SQL dialect capability flags advertised by a [`SqlEngine`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DialectCapabilities {
    /// Engine supports unsigned integer column types (`UInt8`..`UInt64`).
    pub supports_unsigned_ints: bool,
    /// Engine supports 8-bit `TINYINT` / `Int8` column types and casts.
    pub supports_tinyint: bool,
    /// Engine's standard fixture registers the `double_i64` opaque scalar UDF.
    pub supports_opaque_udf: bool,
    /// Floating-point division-by-zero semantics.
    pub float_div_by_zero: FloatDivByZero,
    /// `sqllogictest` engine tag used to filter `onlyif`/`skipif` directives (e.g. `"postgresql"`).
    pub slt_engine_tag: &'static str,
}

impl DialectCapabilities {
    /// Returns `true` when floating-point division by zero yields IEEE-754 `Inf`/`NaN` instead
    /// of raising a runtime error.
    pub const fn float_div_by_zero_non_trapping(self) -> bool {
        matches!(self.float_div_by_zero, FloatDivByZero::IeeeNonTrapping)
    }
}

/// Optional harness hooks supported by a [`SqlEngine`] implementation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EngineFeatures(u16);

impl EngineFeatures {
    /// No optional hooks supported.
    pub const NONE: Self = Self(0);
    /// Engine implements [`SqlEngine::load_standard_fixture`].
    pub const STANDARD_FIXTURE: Self = Self(1 << 0);
    /// Engine implements [`SqlEngine::load_tpch_fixture`].
    pub const TPCH_FIXTURE: Self = Self(1 << 1);
    /// Engine implements [`SqlEngine::query_unoptimized`].
    pub const UNOPTIMIZED: Self = Self(1 << 2);
    /// Engine implements [`SqlEngine::bisect_rules`].
    pub const BISECT: Self = Self(1 << 3);
    /// Engine implements [`SqlEngine::eval_sqlemma_exec`].
    pub const SQLEMMA_EXEC: Self = Self(1 << 4);
    /// Engine implements [`SqlEngine::rewrite_and_query`].
    pub const REWRITE: Self = Self(1 << 5);
    /// Engine implements [`SqlEngine::validate_builtin`].
    pub const VALIDATE_BUILTIN: Self = Self(1 << 6);
    /// Engine implements [`SqlEngine::falsify_rules`].
    pub const RULE_FALSIFY: Self = Self(1 << 7);

    /// Combine two feature sets.
    #[must_use]
    pub const fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `true` when all flags in `other` are present in `self`.
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    /// Engine implements [`SqlEngine::load_standard_fixture`].
    pub const fn supports_standard_fixture(self) -> bool {
        self.contains(Self::STANDARD_FIXTURE)
    }

    /// Engine implements [`SqlEngine::load_tpch_fixture`].
    pub const fn supports_tpch_fixture(self) -> bool {
        self.contains(Self::TPCH_FIXTURE)
    }

    /// Engine implements [`SqlEngine::query_unoptimized`].
    pub const fn supports_unoptimized(self) -> bool {
        self.contains(Self::UNOPTIMIZED)
    }

    /// Engine implements [`SqlEngine::bisect_rules`].
    pub const fn supports_bisect(self) -> bool {
        self.contains(Self::BISECT)
    }

    /// Engine implements [`SqlEngine::eval_sqlemma_exec`].
    pub const fn supports_sqlemma_exec(self) -> bool {
        self.contains(Self::SQLEMMA_EXEC)
    }

    /// Engine implements [`SqlEngine::rewrite_and_query`].
    pub const fn supports_rewrite(self) -> bool {
        self.contains(Self::REWRITE)
    }

    /// Engine implements [`SqlEngine::validate_builtin`].
    pub const fn supports_validate_builtin(self) -> bool {
        self.contains(Self::VALIDATE_BUILTIN)
    }

    /// Engine implements [`SqlEngine::falsify_rules`].
    pub const fn supports_rule_falsify(self) -> bool {
        self.contains(Self::RULE_FALSIFY)
    }
}

/// Guarantee level requested when rewriting or falsifying rules via `sqlemma`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GuaranteeLevel {
    /// Strict bag equivalence, preserving runtime errors.
    Equiv,
    /// Refinement preserving runtime errors while allowing non-deterministic tie-breaking.
    Refines,
    /// Refinement that may remove runtime errors while preserving all non-erroring results.
    RefinesRemoveErr,
}

impl GuaranteeLevel {
    /// Wire/display label matching `sqlemma-api`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equiv => "equiv",
            Self::Refines => "refines",
            Self::RefinesRemoveErr => "refinesRemoveErr",
        }
    }
}

impl fmt::Display for GuaranteeLevel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Stage-1 classification from 2-stage optimizer rule bisection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BisectStage {
    /// Bug reproduces with default logical rules + safe physical rules only.
    Logical,
    /// Bug reproduces with baseline logical rules + default physical rules only.
    Physical,
    /// Bug requires interaction between logical and physical rules (or triggers on both sides).
    Interaction,
    /// Could not reproduce during bisection.
    None,
}

impl BisectStage {
    /// Short human-readable label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Logical => "Logical",
            Self::Physical => "Physical",
            Self::Interaction => "Interaction",
            Self::None => "None",
        }
    }
}

impl fmt::Display for BisectStage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Result of automatic optimizer rule bisection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisectResult {
    /// Which optimizer phase is responsible.
    pub stage: BisectStage,
    /// Minimal culprit rule name(s) identified in Stage 2.
    pub culprit_rules: Vec<String>,
    /// Human-readable diagnostic note.
    pub detail: String,
}

/// Outcome of evaluating a SQL query through Lean `sqlemma`'s dialect `exec`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SqlemmaEvalOutcome {
    /// Lean `exec` succeeded and produced normalized rows.
    Ok {
        outcome: EngineOutcome,
        error_free: bool,
        has_opaque: bool,
    },
    /// Lean `exec` returned a runtime error.
    RuntimeError { error_free: bool, has_opaque: bool },
    /// Skipped because the lowered plan contained an opaque operator or plan node.
    OpaqueSkipped,
    /// Lean `exec` ran out of fuel.
    OutOfFuel,
    /// SQL planning or output schema mapping failed before lowering.
    PlanError(String),
    /// Query could not be lowered to `sqlemma`'s IR.
    Unsupported(String),
}

/// Outcome of rewriting a SQL query with `sqlemma`'s verified normalizer and executing the
/// rewritten plan on the engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RewriteCheckOutcome {
    /// Plan was lowered, normalized, reconstructed (if changed), and executed.
    Checked {
        outcome: EngineOutcome,
        rewritten: bool,
        trace_len: usize,
        error_free: bool,
        has_opaque: bool,
        rebuilt_plan_debug: Option<String>,
    },
    /// Query could not be planned or lowered to `sqlemma`'s IR.
    Unsupported(String),
}

/// Outcome of translation-validating the engine's built-in optimizer via `sqlemma` `checkEquiv`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValidateOutcome {
    /// Certified bag-equivalent (`EquivResult::Equal`).
    Equal {
        trace_before_len: usize,
        trace_after_len: usize,
    },
    /// Normalizer could not prove equivalence (`EquivResult::Unknown`).
    Unknown {
        trace_before_len: usize,
        trace_after_len: usize,
    },
    /// SQL planning or built-in optimization failed before lowering.
    PlanError(String),
    /// Query could not be lowered to `sqlemma`'s IR.
    Unsupported(String),
}

/// Outcome of executing one 1-step catalog rewrite move during per-rule falsification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleFalsifyMoveOutcome {
    /// Rule name reported by `sqlemma-api` `expand`.
    pub rule: String,
    /// Certified guarantee level of the move.
    pub guarantee: GuaranteeLevel,
    /// Execution outcome of the rewritten plan on the engine.
    pub outcome: EngineOutcome,
    /// Present if reconstructing the rewritten plan failed before execution.
    pub reconstruct_error: Option<String>,
}

/// Outcome of running 1-step per-rule falsification on a single SQL query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleFalsifyCaseResult {
    /// Whether the query planned and lowered cleanly.
    pub planned: bool,
    /// Execution outcome of the original (unoptimized) plan.
    pub original: EngineOutcome,
    /// Number of sub-plan paths expanded via `sqlemma-api`.
    pub paths_expanded: usize,
    /// All 1-step moves checked for this query.
    pub moves: Vec<RuleFalsifyMoveOutcome>,
}

/// Unified synchronous interface for SQL engines tested by the conformance harness.
pub trait SqlEngine {
    /// Human-readable engine name (e.g. `"postgres"`, `"datafusion"`).
    fn name(&self) -> &'static str;

    /// `sqlemma` dialect name passed to `sqlemma-api` / `sqlemma-run` (e.g. `"postgres"`,
    /// `"datafusion"`).
    fn dialect(&self) -> &'static str;

    /// SQL dialect capabilities supported by this engine.
    fn capabilities(&self) -> DialectCapabilities;

    /// Optional harness hooks supported by this engine.
    fn features(&self) -> EngineFeatures {
        EngineFeatures::NONE
    }

    /// Reset all tables, views, and buffered session state to a clean empty database.
    fn reset(&mut self) -> Result<(), SqlEngineError>;

    /// Apply a DDL or DML setup statement (`CREATE TABLE`, `INSERT`, etc.).
    fn apply_ddl(&mut self, sql: &str) -> Result<(), SqlEngineError>;

    /// Execute a SQL query using the engine's default configuration.
    fn query(&mut self, sql: &str) -> Result<EngineOutcome, SqlEngineError>;

    /// Load the engine's standard multi-type differential fixture (e.g. `t_ints`, `t_floats`,
    /// `t_mixed`, `t_right`, `t_empty`, plus any dialect UDFs).
    fn load_standard_fixture(&mut self) -> Result<(), SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not provide a built-in standard fixture",
            self.name()
        )))
    }

    /// Load the engine's synthetic 8-table TPC-H fixture.
    fn load_tpch_fixture(&mut self) -> Result<(), SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not provide a built-in TPC-H fixture",
            self.name()
        )))
    }

    /// Execute a SQL query on the engine's minimal/unoptimized baseline configuration.
    fn query_unoptimized(&mut self, _sql: &str) -> Result<EngineOutcome, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support unoptimized baseline execution",
            self.name()
        )))
    }

    /// Bisect which built-in optimizer rule(s) cause a discrepancy between `baseline_outcome`
    /// and default execution on `sql`.
    fn bisect_rules(
        &mut self,
        _sql: &str,
        _baseline_outcome: &EngineOutcome,
        _ordered: bool,
    ) -> Result<BisectResult, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support optimizer rule bisection",
            self.name()
        )))
    }

    /// Lower `sql` and evaluate it using Lean `sqlemma`'s dialect `exec`.
    fn eval_sqlemma_exec(&mut self, _sql: &str) -> Result<SqlemmaEvalOutcome, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support Lean sqlemma exec evaluation",
            self.name()
        )))
    }

    /// Rewrite `sql` via `sqlemma`'s verified normalizer at `guarantee` with `fuel`, and execute
    /// the resulting plan on the engine's baseline executor.
    fn rewrite_and_query(
        &mut self,
        _sql: &str,
        _guarantee: GuaranteeLevel,
        _fuel: u64,
    ) -> Result<RewriteCheckOutcome, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support sqlemma rewrite-and-query",
            self.name()
        )))
    }

    /// Validate `(unoptimized, engine_optimized)` equivalence using `sqlemma`'s `checkEquiv`.
    fn validate_builtin(
        &mut self,
        _sql: &str,
        _fuel: u64,
    ) -> Result<ValidateOutcome, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support built-in optimizer translation validation",
            self.name()
        )))
    }

    /// Enumerate all 1-step `sqlemma-api` `expand` moves for `sql` and execute each move on
    /// the engine's baseline executor.
    fn falsify_rules(&mut self, _sql: &str) -> Result<RuleFalsifyCaseResult, SqlEngineError> {
        Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support per-rule falsification",
            self.name()
        )))
    }

    /// Returns `true` when Lean `exec` raising a runtime error while the live engine succeeds on
    /// `sql` is an expected `SPEC.md §6.3` strict-vs-short-circuiting error difference.
    fn is_expected_strict_error_diff(&mut self, _sql: &str) -> Result<bool, SqlEngineError> {
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_bag_ignores_row_order_and_distinguishes_null() {
        let a = EngineOutcome::Rows {
            rows: vec![
                vec![Some("1".to_owned()), None],
                vec![Some("2".to_owned()), Some("NULL".to_owned())],
            ],
            types: vec!["int4".to_owned(), "text".to_owned()],
        };
        let b = EngineOutcome::Rows {
            rows: vec![
                vec![Some("2".to_owned()), Some("NULL".to_owned())],
                vec![Some("1".to_owned()), None],
            ],
            types: vec!["int4".to_owned(), "text".to_owned()],
        };
        let c = EngineOutcome::Rows {
            rows: vec![
                vec![Some("1".to_owned()), Some("NULL".to_owned())],
                vec![Some("2".to_owned()), Some("NULL".to_owned())],
            ],
            types: vec!["int4".to_owned(), "text".to_owned()],
        };

        assert!(a.bags_equal(&b));
        assert!(!a.rows_equal_ordered(&b));
        assert!(!a.bags_equal(&c));
        assert_eq!(a.row_count(), Some(2));
        assert_eq!(a.short_summary(), "Rows(2)");
    }

    #[test]
    fn non_row_outcomes_never_match_bags() {
        let err = EngineOutcome::Error("boom".to_owned());
        let panic = EngineOutcome::Panic("assert".to_owned());
        let rows = EngineOutcome::Rows {
            rows: vec![],
            types: vec![],
        };

        assert!(err.canonical_bag().is_none());
        assert!(!err.bags_equal(&err));
        assert!(!err.bags_equal(&rows));
        assert_eq!(panic.short_summary(), "Panic(assert)");
    }
}
