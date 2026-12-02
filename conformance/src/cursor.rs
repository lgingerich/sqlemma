//! An [`Engine`] positioned in a test file's log of applied changes.
//!
//! A file's statements run once, and the changes the runner accepted form the file's log. Any
//! request of the file is made at a point of that log: a query sees the tables as they were when
//! the query's record was reached. The cursor brings its engine there by sending the part of
//! the log it lacks, or, when the engine holds another file, is past that point or may have lost
//! its tables, by resetting it and replaying the log from the start. This is the harness's only
//! replay mechanism: it serves a query run on another worker than its file's statements, and a
//! runner restarted after a timeout or a crash, alike.

use thiserror::Error;

use crate::raw::{Change, FalsifyReport, RawQuery, ResultSet};
use crate::runner::{Engine, EngineError};

/// A request made through a cursor that did not succeed.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CursorError {
    /// The engine could not be brought to the request's point of the log.
    #[error("replaying the file's statements: {0}")]
    Replay(EngineError),
    /// The request itself did not succeed.
    #[error("{0}")]
    Request(EngineError),
}

impl CursorError {
    /// The engine's error, whichever step it came from.
    pub fn engine_error(&self) -> &EngineError {
        match self {
            CursorError::Replay(e) | CursorError::Request(e) => e,
        }
    }
}

/// An engine and the point of a file's log its tables are known to be at.
pub struct Cursor<E> {
    engine: E,
    /// The file (an index chosen by the caller) and the length of its log the engine holds;
    /// `None` when its tables are unknown.
    at: Option<(usize, usize)>,
}

impl<E: Engine> Cursor<E> {
    /// A cursor whose engine's tables are unknown.
    pub fn new(engine: E) -> Cursor<E> {
        Cursor { engine, at: None }
    }

    /// The engine, for tests to inspect.
    #[cfg(test)]
    pub fn into_engine(self) -> E {
        self.engine
    }

    /// The file the engine holds, if known.
    pub fn file(&self) -> Option<usize> {
        self.at.map(|(file, _)| file)
    }

    /// Brings the engine to the end of `log`, the log of `file`.
    fn sync(&mut self, file: usize, log: &[Change]) -> Result<(), CursorError> {
        let start = match self.at {
            Some((f, n)) if f == file && n <= log.len() => n,
            Some(_) | None => {
                self.at = None;
                self.engine.reset().map_err(CursorError::Replay)?;
                0
            }
        };
        self.at = Some((file, start));
        for (n, change) in log.iter().enumerate().skip(start) {
            if let Err(e) = self.engine.apply(change) {
                // A change the runner accepted once and refuses now leaves its tables unknown.
                self.at = None;
                return Err(CursorError::Replay(e));
            }
            self.at = Some((file, n + 1));
        }
        Ok(())
    }

    /// Records the outcome of a request: an error that may have cost the engine its tables
    /// leaves them unknown.
    fn settle<T>(&mut self, outcome: Result<T, EngineError>) -> Result<T, CursorError> {
        outcome.map_err(|e| {
            if e.loses_state() {
                self.at = None;
            }
            CursorError::Request(e)
        })
    }

    /// Applies `change` at the end of `log`, the log of `file`, and appends it to the log if the
    /// engine accepts it.
    pub fn apply(
        &mut self,
        file: usize,
        log: &mut Vec<Change>,
        change: Change,
    ) -> Result<(), CursorError> {
        self.sync(file, log)?;
        let outcome = self.engine.apply(&change);
        self.settle(outcome)?;
        log.push(change);
        self.at = Some((file, log.len()));
        Ok(())
    }

    /// Runs `query` at the end of `log`, the log of `file`.
    pub fn query(
        &mut self,
        file: usize,
        log: &[Change],
        query: &RawQuery,
    ) -> Result<ResultSet, CursorError> {
        self.sync(file, log)?;
        let outcome = self.engine.query(query);
        self.settle(outcome)
    }

    /// Falsifies the registered probes over `query` at the end of `log`, the log of `file`.
    pub fn falsify(
        &mut self,
        file: usize,
        log: &[Change],
        query: &RawQuery,
        max_rows: u64,
    ) -> Result<FalsifyReport, CursorError> {
        self.sync(file, log)?;
        let outcome = self.engine.falsify(query, max_rows);
        self.settle(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::raw::{RawPlan, TypeName};

    /// Logs what it is sent; fails the `n`th request (counting from 1) with `error` if asked.
    #[derive(Default)]
    struct Log {
        sent: Vec<String>,
        fail_at: Option<(usize, EngineError)>,
    }

    impl Log {
        fn record(&mut self, what: String) -> Result<(), EngineError> {
            self.sent.push(what);
            match &self.fail_at {
                Some((n, e)) if *n == self.sent.len() => Err(e.clone()),
                Some(_) | None => Ok(()),
            }
        }
    }

    impl Engine for Log {
        fn reset(&mut self) -> Result<(), EngineError> {
            self.record("reset".into())
        }
        fn apply(&mut self, change: &Change) -> Result<(), EngineError> {
            self.record(change.table().to_owned())
        }
        fn query(&mut self, _: &RawQuery) -> Result<ResultSet, EngineError> {
            self.record("query".into()).map(|()| ResultSet {
                types: vec![],
                rows: vec![],
            })
        }
        fn falsify(&mut self, _: &RawQuery, _: u64) -> Result<FalsifyReport, EngineError> {
            self.record("falsify".into()).map(|()| FalsifyReport {
                probes: vec![],
                violations: vec![],
            })
        }
    }

    fn create(name: &str) -> Change {
        Change::CreateTable {
            name: name.into(),
            columns: vec![TypeName::Int],
        }
    }

    fn query() -> RawQuery {
        RawQuery {
            plan: RawPlan::Scan("a".into()),
            order: vec![],
            fetch: None,
            offset: 0,
            width: 1,
        }
    }

    #[test]
    fn sends_only_the_missing_suffix_and_replays_when_ahead_or_elsewhere() {
        let mut cursor = Cursor::new(Log::default());
        let mut log = Vec::new();
        cursor.apply(0, &mut log, create("a")).unwrap();
        cursor.apply(0, &mut log, create("b")).unwrap();
        cursor.query(0, &log, &query()).unwrap();
        // Behind: the prefix of one change needs a reset and a replay.
        cursor.query(0, &log[..1], &query()).unwrap();
        // Forward again: only the missing change.
        cursor.query(0, &log, &query()).unwrap();
        // Another file: reset and replay its log.
        cursor.query(1, &[create("c")], &query()).unwrap();
        // A falsification request is positioned the same way.
        cursor.falsify(0, &log, &query(), 10).unwrap();
        assert_eq!(
            cursor.engine.sent,
            [
                "reset", "a", "b", "query", "reset", "a", "query", "b", "query", "reset", "c",
                "query", "reset", "a", "b", "falsify"
            ]
        );
    }

    #[test]
    fn an_error_that_loses_the_tables_forces_a_replay() {
        let mut cursor = Cursor::new(Log {
            fail_at: Some((4, EngineError::Timeout)),
            ..Log::default()
        });
        let mut log = Vec::new();
        cursor.apply(0, &mut log, create("a")).unwrap();
        cursor.apply(0, &mut log, create("b")).unwrap();
        assert_eq!(
            cursor.query(0, &log, &query()),
            Err(CursorError::Request(EngineError::Timeout))
        );
        cursor.query(0, &log, &query()).unwrap();
        assert_eq!(
            cursor.engine.sent,
            ["reset", "a", "b", "query", "reset", "a", "b", "query"]
        );
    }

    #[test]
    fn a_refused_change_is_not_logged_and_keeps_the_tables() {
        let mut cursor = Cursor::new(Log {
            fail_at: Some((3, EngineError::Unsupported("type real".into()))),
            ..Log::default()
        });
        let mut log = Vec::new();
        cursor.apply(0, &mut log, create("a")).unwrap();
        assert!(cursor.apply(0, &mut log, create("r")).is_err());
        cursor.query(0, &log, &query()).unwrap();
        assert_eq!(log, [create("a")]);
        assert_eq!(cursor.engine.sent, ["reset", "a", "r", "query"]);
    }

    #[test]
    fn a_failed_replay_is_reported_as_such() {
        let mut cursor = Cursor::new(Log {
            fail_at: Some((2, EngineError::Timeout)),
            ..Log::default()
        });
        assert_eq!(
            cursor.query(0, &[create("a")], &query()),
            Err(CursorError::Replay(EngineError::Timeout))
        );
        assert_eq!(cursor.file(), None);
    }
}
