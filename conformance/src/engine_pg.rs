//! Live PostgreSQL implementation of [`SqlEngine`] backed by [`PsqlOracle`].
//!
//! Each [`SqlEngine::apply_ddl`] call buffers a setup statement, and each [`SqlEngine::query`]
//! executes `BEGIN; <setup>; <query>; ROLLBACK;` inside a fresh transaction so test cases stay
//! completely isolated without leaving tables behind.

use std::path::PathBuf;

use crate::diff_pg::{DiffCase, DiffPgError, PgOracle, PgOutcome, PsqlOracle};
use crate::engine::{DialectCapabilities, EngineOutcome, SqlEngine, SqlEngineError};

/// Live PostgreSQL engine adapter wrapping [`PsqlOracle`].
pub struct PostgresEngine {
    oracle: PsqlOracle,
    setup_stmts: Vec<String>,
}

impl PostgresEngine {
    /// Create a [`PostgresEngine`] invoking the `psql` binary at `psql` against `url`.
    pub fn new(psql: PathBuf, url: String) -> Self {
        Self::from_oracle(PsqlOracle::new(psql, url))
    }

    /// Wrap an existing [`PsqlOracle`].
    pub fn from_oracle(oracle: PsqlOracle) -> Self {
        Self {
            oracle,
            setup_stmts: Vec::new(),
        }
    }

    /// Warn on `stderr` if the target PostgreSQL database does not use C/POSIX collation.
    pub fn warn_if_non_c_locale(&self) {
        self.oracle.warn_if_non_c_locale();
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

impl SqlEngine for PostgresEngine {
    fn name(&self) -> &'static str {
        "postgres"
    }

    fn dialect(&self) -> &'static str {
        "postgres"
    }

    fn capabilities(&self) -> DialectCapabilities {
        DialectCapabilities {
            unsigned_ints: false,
            supports_tinyint: false,
            supports_opaque_udf: false,
            float_div_by_zero_non_trapping: false,
            int_overflow_wrapping: false,
            supports_unoptimized: false,
            supports_bisect: false,
            supports_validate_builtin: false,
            supports_rule_falsify: false,
            supports_standard_fixture: false,
            supports_tpch_fixture: false,
            slt_engine_tag: "postgresql",
        }
    }

    fn reset(&mut self) -> Result<(), SqlEngineError> {
        self.setup_stmts.clear();
        Ok(())
    }

    fn apply_ddl(&mut self, sql: &str) -> Result<(), SqlEngineError> {
        let trimmed = sql.trim();
        if !trimmed.is_empty() {
            self.setup_stmts.push(trimmed.to_owned());
        }
        Ok(())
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

    #[test]
    fn postgres_engine_metadata_and_capabilities() {
        let engine = PostgresEngine::new(PathBuf::from("psql"), "postgres://localhost/test".into());
        assert_eq!(engine.name(), "postgres");
        assert_eq!(engine.dialect(), "postgres");

        let caps = engine.capabilities();
        assert!(!caps.unsigned_ints);
        assert!(!caps.float_div_by_zero_non_trapping);
        assert!(!caps.int_overflow_wrapping);
        assert!(!caps.supports_unoptimized);
        assert!(!caps.supports_bisect);
        assert!(!caps.supports_validate_builtin);
        assert!(!caps.supports_rule_falsify);
        assert!(!caps.supports_standard_fixture);
        assert!(!caps.supports_tpch_fixture);
    }

    #[test]
    fn postgres_engine_buffers_ddl_and_resets() {
        let mut engine =
            PostgresEngine::new(PathBuf::from("psql"), "postgres://localhost/test".into());
        assert_eq!(engine.setup_stmts(), &[] as &[String]);

        assert!(engine.apply_ddl("  CREATE TABLE t(x INT)  ").is_ok());
        assert!(engine.apply_ddl("   ").is_ok());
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
