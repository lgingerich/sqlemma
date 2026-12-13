//! SQLite `sqllogictest` corpus harness (`SPEC.md` §9.3–§9.4): parsing, file selection,
//! baseline/exclusions config, statement replay, parallel scheduling, checkpointing, `check`,
//! and `falsify`.

mod check;
mod checkpoint;
pub mod config;
mod cursor;
pub mod driver;
mod falsify;
mod file;
mod progress;
mod report;
mod schedule;
pub(crate) mod suite;
#[cfg(test)]
mod testing;

pub(crate) use file::Work;
pub(crate) use report::FileRun;
pub(crate) use suite::read_file;
