//! The status every record ends in (`SPEC.md` §9.3).

use crate::cursor::CursorError;
use crate::frontend::Reject;
use crate::runner::EngineError;

/// Why a record failed, as far as the report counts fails apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FailKind {
    /// The runner's bound on intermediate row counts (`SPEC.md` §9.3, resource guard).
    ResourceLimit,
    /// A request outlived the timeout.
    Timeout,
    Other,
}

/// The status of one record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    Pass,
    Unsupported(String),
    /// `actual` is what the harness would have written as the expected lines, if anything.
    Fail {
        kind: FailKind,
        reason: String,
        actual: Vec<String>,
    },
}

impl Status {
    /// A fail of kind [`FailKind::Other`] with nothing to show as the actual result.
    pub fn fail(reason: impl Into<String>) -> Status {
        Status::Fail {
            kind: FailKind::Other,
            reason: reason.into(),
            actual: Vec::new(),
        }
    }

    /// The status of a record of several statements: the first fail, else the first
    /// `unsupported`, else pass. A fail is never hidden behind an `unsupported`.
    #[must_use]
    pub fn worse(self, other: Status) -> Status {
        match (self, other) {
            (fail @ Status::Fail { .. }, _) | (_, fail @ Status::Fail { .. }) => fail,
            (unsupported @ Status::Unsupported(_), _)
            | (_, unsupported @ Status::Unsupported(_)) => unsupported,
            (Status::Pass, Status::Pass) => Status::Pass,
        }
    }
}

impl From<Reject> for Status {
    fn from(reject: Reject) -> Status {
        match reject {
            Reject::Unsupported(reason) => Status::Unsupported(reason),
            Reject::Fail(reason) => Status::fail(reason),
        }
    }
}

/// The kind of fail an engine error is.
fn kind(error: &EngineError) -> FailKind {
    match error {
        EngineError::TooLarge => FailKind::ResourceLimit,
        EngineError::Timeout => FailKind::Timeout,
        EngineError::Unsupported(_)
        | EngineError::RuntimeError
        | EngineError::Fail(_)
        | EngineError::Crashed(_)
        | EngineError::Malformed(_)
        | EngineError::Spawn(_) => FailKind::Other,
    }
}

impl From<CursorError> for Status {
    /// A request the runner answered `unsupported` is unsupported. Anything else is a fail,
    /// including a replayed change that the runner accepted once and does not now.
    fn from(error: CursorError) -> Status {
        if let CursorError::Request(EngineError::Unsupported(reason)) = error {
            return Status::Unsupported(reason);
        }
        Status::Fail {
            kind: kind(error.engine_error()),
            reason: error.to_string(),
            actual: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn engine_errors_keep_their_kind_and_a_failed_replay_is_never_unsupported() {
        let status = |e: CursorError| Status::from(e);
        assert_eq!(
            status(CursorError::Request(EngineError::Unsupported("x".into()))),
            Status::Unsupported("x".into())
        );
        assert_eq!(
            status(CursorError::Request(EngineError::TooLarge)),
            Status::Fail {
                kind: FailKind::ResourceLimit,
                reason: "resource limit".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Replay(EngineError::Timeout)),
            Status::Fail {
                kind: FailKind::Timeout,
                reason: "replaying the file's statements: timeout".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Replay(EngineError::Unsupported("x".into()))),
            Status::Fail {
                kind: FailKind::Other,
                reason: "replaying the file's statements: unsupported: x".into(),
                actual: vec![]
            }
        );
        assert_eq!(
            status(CursorError::Request(EngineError::RuntimeError)),
            Status::fail("runtime error")
        );
    }
}
