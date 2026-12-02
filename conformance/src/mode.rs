//! What a run does with each query job left once a file's statements ran: its mode. `check`
//! evaluates each query and compares it with its record (`crate::check::Check`); `falsify`
//! falsifies rules on it (`crate::falsify::Falsify`). The file selection, the statement pass,
//! the replay and the schedule are the same for every mode, and [`run_job`] is the one place a
//! job's request is made at its point of its file's log.

use crate::cursor::{Cursor, CursorError};
use crate::file::QueryJob;
use crate::protocol::Change;
use crate::result::FileResult;
use crate::runner::{Engine, EngineError};

/// A run's mode: the request it makes for each query job, and how it counts the answer.
pub trait QueryMode: Sync {
    /// What the mode finds in a file's queries beside their statuses, counted per file.
    type Found: Default + Send;
    /// What the mode keeps of the answer to one job's request until it is counted.
    type Answer;
    /// Makes the mode's request for `job` of `engine`, which is at the job's point of its file's
    /// log, and reduces the answer to what [`QueryMode::tally`] counts.
    fn ask<E: Engine>(&self, engine: &mut E, job: &QueryJob) -> Result<Self::Answer, EngineError>;
    /// Counts the answer to `job`'s request, or why there is none, into its file's statuses and
    /// findings.
    fn tally(
        &self,
        result: &mut FileResult,
        found: &mut Self::Found,
        job: &QueryJob,
        answer: Result<Self::Answer, CursorError>,
    );
}

/// Makes `mode`'s request for `job`, a query job of `file` whose log is `log`, at the job's own
/// point of that log: the query sees the tables as they were when its record was reached.
pub fn run_job<M: QueryMode, E: Engine>(
    mode: &M,
    cursor: &mut Cursor<E>,
    file: usize,
    log: &[Change],
    job: &QueryJob,
) -> Result<M::Answer, CursorError> {
    cursor.request(file, job.log(log), |engine| mode.ask(engine, job))
}
