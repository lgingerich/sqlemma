//! Live PostgreSQL implementation of [`SqlEngine`] backed by [`PsqlOracle`].
//!
//! Each [`SqlEngine::apply_ddl`] call buffers a setup statement, and each [`SqlEngine::query`]
//! executes `BEGIN; <setup>; <query>; ROLLBACK;` inside a fresh transaction so test cases stay
//! completely isolated without leaving tables behind.

use std::path::PathBuf;

use crate::diff_pg::{DiffCase, DiffPgError, PgOracle, PgOutcome, PsqlOracle};
use crate::engine::{
    DialectCapabilities, EngineFeatures, EngineOutcome, FloatDivByZero, SqlEngine, SqlEngineError,
};

/// Live PostgreSQL engine adapter wrapping a [`PgOracle`] (defaulting to [`PsqlOracle`]).
pub struct PostgresEngine<O = PsqlOracle> {
    oracle: O,
    setup_stmts: Vec<String>,
}

impl PostgresEngine<PsqlOracle> {
    /// Create a [`PostgresEngine`] invoking the `psql` binary at `psql` against `url`.
    pub fn new(psql: PathBuf, url: String) -> Self {
        Self::from_oracle(PsqlOracle::new(psql, url))
    }

    /// Warn on `stderr` if the target PostgreSQL database does not use C/POSIX collation.
    pub fn warn_if_non_c_locale(&self) {
        self.oracle.warn_if_non_c_locale();
    }
}

impl<O> PostgresEngine<O> {
    /// Wrap an existing [`PgOracle`].
    pub fn from_oracle(oracle: O) -> Self {
        Self {
            oracle,
            setup_stmts: Vec::new(),
        }
    }

    /// Return the currently buffered DDL/DML setup statements.
    pub fn setup_stmts(&self) -> &[String] {
        &self.setup_stmts
    }
}

fn map_diff_pg_error(err: DiffPgError) -> SqlEngineError {
    match err {
        DiffPgError::Spawn { program, source } => SqlEngineError::Spawn { program, source },
        DiffPgError::Io(source) => SqlEngineError::Io(source),
        DiffPgError::Runner(runner_err) => SqlEngineError::Engine(runner_err.to_string()),
    }
}

impl<O: PgOracle> SqlEngine for PostgresEngine<O> {
    fn name(&self) -> &'static str {
        "postgres"
    }

    fn dialect(&self) -> &'static str {
        "postgres"
    }

    fn capabilities(&self) -> DialectCapabilities {
        DialectCapabilities {
            supports_unsigned_ints: false,
            supports_tinyint: false,
            supports_opaque_udf: false,
            float_div_by_zero: FloatDivByZero::Trap,
            slt_engine_tag: "postgresql",
        }
    }

    fn features(&self) -> EngineFeatures {
        EngineFeatures::NONE
    }

    fn reset(&mut self) -> Result<(), SqlEngineError> {
        self.setup_stmts.clear();
        Ok(())
    }

    fn apply_ddl(&mut self, sql: &str) -> Result<(), SqlEngineError> {
        let trimmed = sql.trim();
        if trimmed.is_empty() {
            return Ok(());
        }
        // Dry-run the DDL/DML inside a rolled-back transaction before buffering it so
        // callers (such as SLT replay) learn immediately when setup fails.
        let case = DiffCase {
            name: String::from("engine_pg_ddl_check"),
            setup: self.setup_stmts.clone(),
            query: trimmed.to_owned(),
            ordered: false,
            expect_error_free: false,
            params: Vec::new(),
        };
        match self.oracle.run_case(&case).map_err(map_diff_pg_error)? {
            PgOutcome::Rows(_) => {
                self.setup_stmts.push(trimmed.to_owned());
                Ok(())
            }
            PgOutcome::Error(msg) => Err(SqlEngineError::Engine(msg)),
        }
    }

    fn query(&mut self, sql: &str) -> Result<EngineOutcome, SqlEngineError> {
        let case = DiffCase {
            name: String::from("engine_pg"),
            setup: self.setup_stmts.clone(),
            query: sql.to_owned(),
            ordered: false,
            expect_error_free: false,
            params: Vec::new(),
        };
        match self.oracle.run_case(&case).map_err(map_diff_pg_error)? {
            PgOutcome::Rows(rows) => Ok(EngineOutcome::Rows {
                rows,
                types: Vec::new(),
            }),
            PgOutcome::Error(msg) => Ok(EngineOutcome::Error(msg)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct MockPgOracle {
        fail_if_contains: &'static str,
    }

    impl PgOracle for MockPgOracle {
        fn run_case(&mut self, case: &DiffCase) -> Result<PgOutcome, DiffPgError> {
            if !self.fail_if_contains.is_empty() && case.query.contains(self.fail_if_contains) {
                Ok(PgOutcome::Error(format!(
                    "syntax error near {}",
                    case.query
                )))
            } else {
                Ok(PgOutcome::Rows(Vec::new()))
            }
        }
    }

    #[test]
    fn postgres_engine_metadata_and_capabilities() {
        let engine = PostgresEngine::new(PathBuf::from("psql"), "postgres://localhost/test".into());
        assert_eq!(engine.name(), "postgres");
        assert_eq!(engine.dialect(), "postgres");

        let caps = engine.capabilities();
        assert!(!caps.supports_unsigned_ints);
        assert!(!caps.supports_tinyint);
        assert!(!caps.supports_opaque_udf);
        assert!(!caps.float_div_by_zero_non_trapping());
        assert_eq!(caps.slt_engine_tag, "postgresql");

        let features = engine.features();
        assert!(!features.supports_unoptimized());
        assert!(!features.supports_bisect());
        assert!(!features.supports_sqlemma_exec());
        assert!(!features.supports_rewrite());
        assert!(!features.supports_validate_builtin());
        assert!(!features.supports_rule_falsify());
        assert!(!features.supports_standard_fixture());
        assert!(!features.supports_tpch_fixture());
    }

    #[test]
    fn postgres_engine_validates_buffers_ddl_and_resets() {
        let mut engine = PostgresEngine::from_oracle(MockPgOracle {
            fail_if_contains: "BAD_SYNTAX",
        });
        assert_eq!(engine.setup_stmts(), &[] as &[String]);

        assert!(engine.apply_ddl("  CREATE TABLE t(x INT)  ").is_ok());
        assert!(engine.apply_ddl("   ").is_ok());
        assert!(matches!(
            engine.apply_ddl("CREATE TABLE BAD_SYNTAX(x INT)"),
            Err(SqlEngineError::Engine(_))
        ));
        assert!(engine.apply_ddl("INSERT INTO t VALUES (1)").is_ok());
        assert_eq!(
            engine.setup_stmts(),
            &[
                "CREATE TABLE t(x INT)".to_owned(),
                "INSERT INTO t VALUES (1)".to_owned(),
            ]
        );

        assert!(engine.reset().is_ok());
        assert_eq!(engine.setup_stmts(), &[] as &[String]);
    }

    #[test]
    fn postgres_engine_unsupported_optional_ops_return_error() {
        let mut engine =
            PostgresEngine::new(PathBuf::from("psql"), "postgres://localhost/test".into());
        assert!(matches!(
            engine.query_unoptimized("SELECT 1"),
            Err(SqlEngineError::UnsupportedOperation(_))
        ));
        assert!(matches!(
            engine.load_standard_fixture(),
            Err(SqlEngineError::UnsupportedOperation(_))
        ));
        assert!(matches!(
            engine.load_tpch_fixture(),
            Err(SqlEngineError::UnsupportedOperation(_))
        ));
        assert!(matches!(
            engine.is_expected_strict_error_diff("SELECT 1"),
            Ok(false)
        ));
    }
}
