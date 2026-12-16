//! The conformance harness of `sqlemma` (SPEC.md §9): reads the SQLite `sqllogictest` corpus,
//! translates each record for the Lean runner `sqlemma-run`, and compares its answers with the
//! records. It is test tooling: no proof depends on it.

pub mod coverage;
pub mod diff;
pub mod frontend;
pub mod protocol;
pub mod raw;
pub mod runner;
pub mod slt;
pub mod util;
