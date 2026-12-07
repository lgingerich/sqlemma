//! What a run found in each test file: the status of every record (`SPEC.md` §9.3), counted, with
//! every fail and exclusion kept by line. Each serializes, so that `falsify --results` can keep
//! a file's result and read it back unchanged (`crate::checkpoint`).

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::status::{FailKind, Status};

/// A record that failed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Failure {
    pub line: u32,
    pub sql: String,
    pub expected: Vec<String>,
    pub actual: Vec<String>,
    pub kind: FailKind,
    pub reason: String,
}

/// A record listed in `exclusions.toml`, with the reason given there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Excluded {
    pub line: u32,
    pub reason: String,
}

/// The statuses of one file's records.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileResult {
    pub pass: u64,
    /// `unsupported` counts by reason.
    pub unsupported: BTreeMap<String, u64>,
    /// Records stopped by the runner's deterministic intermediate-row guard.
    pub resource_limit: u64,
    /// The excluded records, by line.
    pub excluded: Vec<Excluded>,
    /// The failed records, by line.
    pub fails: Vec<Failure>,
    /// Records skipped for PostgreSQL by `skipif`/`onlyif`.
    pub other_engine: u64,
    /// Why the file could not be run, or not as written; such a file fails the run.
    pub error: Option<String>,
}

impl FileResult {
    /// The result of a file that could not be run.
    pub fn failed(error: String) -> FileResult {
        FileResult {
            error: Some(error),
            ..FileResult::default()
        }
    }

    /// Counts the status of the record at `line`.
    pub fn tally(&mut self, line: u32, sql: &str, expected: &[String], status: Status) {
        match status {
            Status::Pass => self.pass += 1,
            Status::Unsupported(reason) => *self.unsupported.entry(reason).or_default() += 1,
            Status::ResourceLimit => self.resource_limit += 1,
            Status::Fail {
                kind,
                reason,
                actual,
            } => {
                let failure = Failure {
                    line,
                    sql: sql.to_owned(),
                    expected: expected.to_vec(),
                    actual,
                    kind,
                    reason,
                };
                // Kept in line order, whatever order the records finish in.
                let at = self.fails.partition_point(|f| f.line <= line);
                self.fails.insert(at, failure);
            }
        }
    }
}

/// A run's results for one test file: the statuses of its records, and what the run's mode
/// found in its queries beside them (`crate::mode::QueryMode::Found`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileRun<F> {
    /// The file's path relative to the suite root, as `baseline.toml` keys it.
    pub file: String,
    pub result: FileResult,
    pub found: F,
}
