//! The conformance harness of `sqlemma` (SPEC.md §9): reads the SQLite `sqllogictest` corpus,
//! translates each record for the Lean runner `sqlemma-run`, and compares its answers with the
//! records. It is test tooling: no proof depends on it.

pub mod coverage;
pub mod diff;
pub mod diff_gen;
pub mod diff_pg;
pub mod diff_pg_regress;
pub mod engine;
#[cfg(feature = "datafusion")]
pub mod engine_df;
#[cfg(feature = "datafusion")]
mod engine_df_fixtures;
pub mod engine_pg;
pub mod frontend;
pub mod protocol;
pub mod raw;
pub mod runner;
pub mod slt;
mod util;
