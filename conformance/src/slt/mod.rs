//! SQLite `sqllogictest` corpus harness (`SPEC.md` §9.3–§9.4): parsing, file selection,
//! baseline/exclusions config, statement replay, parallel scheduling, checkpointing, `check`,
//! and `falsify`.

pub mod check;
pub mod checkpoint;
pub mod config;
mod cursor;
pub mod driver;
pub mod falsify;
mod file;
pub mod progress;
mod report;
pub mod schedule;
pub(crate) mod suite;
#[cfg(test)]
mod testing;

pub use file::Work;
pub use report::FileRun;
pub use suite::read_file;
