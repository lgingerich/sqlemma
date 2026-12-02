//! The [`Engine`] interface and its implementation by a `sqlemma-run` process: one JSON line per
//! request and per response, and a timeout per request. A runner that times out, crashes or
//! answers outside the protocol is killed, and the next request starts a fresh one with no
//! tables; bringing it back to a file's state is [`crate::cursor::Cursor`]'s job. A runner that
//! does not speak this crate's [`PROTOCOL_VERSION`] is refused when it starts.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::Duration;

use serde::Serialize;
use thiserror::Error;

use crate::raw::{Change, FalsifyReport, PROTOCOL_VERSION, RawQuery, Request, Response, ResultSet};

/// Something that holds tables and answers queries: the runner process, or a stand-in in tests.
pub trait Engine {
    /// Drops every table.
    fn reset(&mut self) -> Result<(), EngineError>;
    /// Applies a change to the tables.
    fn apply(&mut self, change: &Change) -> Result<(), EngineError>;
    /// Evaluates a query.
    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError>;
    /// Falsifies the registered rule and law probes at every node of a query's plan, skipping
    /// comparisons whose intermediate row bound exceeds `max_rows` (`SPEC.md` §9.4).
    fn falsify(&mut self, query: &RawQuery, max_rows: u64) -> Result<FalsifyReport, EngineError>;
}

/// Why a request did not succeed: the runner's answer, or a failure to get one.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum EngineError {
    #[error("unsupported: {0}")]
    Unsupported(String),
    #[error("runtime error")]
    RuntimeError,
    #[error("resource limit")]
    TooLarge,
    #[error("{0}")]
    Fail(String),
    #[error("timeout")]
    Timeout,
    #[error("runner crashed: {0}")]
    Crashed(String),
    #[error("malformed response: {0}")]
    Malformed(String),
    #[error("cannot start the runner: {0}")]
    Spawn(String),
}

impl EngineError {
    /// Whether the engine may have lost its tables: after any error but an answer from the
    /// runner, the process is gone.
    pub fn loses_state(&self) -> bool {
        match self {
            EngineError::Unsupported(_)
            | EngineError::RuntimeError
            | EngineError::TooLarge
            | EngineError::Fail(_) => false,
            EngineError::Timeout
            | EngineError::Crashed(_)
            | EngineError::Malformed(_)
            | EngineError::Spawn(_) => true,
        }
    }

    /// The error for a response that is not a success.
    fn refused(response: Response) -> EngineError {
        match response {
            Response::Hello { .. } => EngineError::Malformed("unexpected hello".into()),
            Response::Ok(()) => EngineError::Malformed("unexpected ok".into()),
            Response::Rows(_) => EngineError::Malformed("unexpected rows".into()),
            Response::Unsupported(reason) => EngineError::Unsupported(reason),
            Response::Error(()) => EngineError::RuntimeError,
            Response::TooLarge(_) => EngineError::TooLarge,
            Response::Fail(message) => EngineError::Fail(message),
            Response::Falsified(_) => EngineError::Malformed("unexpected falsified".into()),
        }
    }
}

/// A running `sqlemma-run` process.
struct Process {
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<std::io::Result<String>>,
}

impl Process {
    /// Starts the runner and checks that it speaks [`PROTOCOL_VERSION`].
    fn spawn(
        program: &PathBuf,
        args: &[String],
        timeout: Duration,
    ) -> Result<Process, EngineError> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| EngineError::Spawn(format!("{}: {e}", program.display())))?;
        let (Some(stdin), Some(stdout)) = (child.stdin.take(), child.stdout.take()) else {
            let _ = child.kill();
            let _ = child.wait();
            return Err(EngineError::Spawn("no pipes to the runner".into()));
        };
        let (sender, lines) = mpsc::channel();
        // The reader ends when the process closes its output, so it never outlives it.
        thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                if sender.send(line).is_err() {
                    break;
                }
            }
        });
        let mut process = Process {
            child,
            stdin,
            lines,
        };
        // On a refusal the process is dropped, which kills it.
        process.check_protocol(program, timeout)?;
        Ok(process)
    }

    /// Asks the runner for its protocol version, and refuses a runner whose version is not this
    /// crate's, or which predates the request: a stale binary is then one clear error, not a run
    /// of malformed answers.
    fn check_protocol(&mut self, program: &Path, timeout: Duration) -> Result<(), EngineError> {
        let line = serde_json::to_string(&Request::Hello)
            .map_err(|e| EngineError::Malformed(e.to_string()))?;
        let answer = self.exchange(&line, timeout)?;
        let rebuild = "rebuild it with `lake build sqlemma-run`";
        match serde_json::from_str::<Response>(&answer) {
            Ok(Response::Hello { protocol }) if protocol == PROTOCOL_VERSION => Ok(()),
            Ok(Response::Hello { protocol }) => Err(EngineError::Spawn(format!(
                "{} speaks protocol {protocol}, this harness protocol {PROTOCOL_VERSION}: {rebuild}",
                program.display()
            ))),
            Ok(
                Response::Ok(())
                | Response::Rows(_)
                | Response::Unsupported(_)
                | Response::Error(())
                | Response::TooLarge(_)
                | Response::Fail(_)
                | Response::Falsified(_),
            )
            | Err(_) => Err(EngineError::Spawn(format!(
                "{} does not report a protocol version (it answered {answer}), so it predates \
                 protocol {PROTOCOL_VERSION}: {rebuild}",
                program.display()
            ))),
        }
    }

    /// Sends one line and waits for one line back.
    fn exchange(&mut self, line: &str, timeout: Duration) -> Result<String, EngineError> {
        writeln!(self.stdin, "{line}")
            .and_then(|()| self.stdin.flush())
            .map_err(|e| EngineError::Crashed(e.to_string()))?;
        match self.lines.recv_timeout(timeout) {
            Ok(Ok(answer)) => Ok(answer),
            Ok(Err(e)) => Err(EngineError::Crashed(e.to_string())),
            Err(RecvTimeoutError::Timeout) => Err(EngineError::Timeout),
            Err(RecvTimeoutError::Disconnected) => {
                Err(EngineError::Crashed("runner exited".into()))
            }
        }
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        // The process may already have exited; nothing is left to do if this fails.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The runner client. It starts the process on first use and after a failure.
pub struct Runner {
    program: PathBuf,
    args: Vec<String>,
    timeout: Duration,
    process: Option<Process>,
}

impl Runner {
    /// A client of `program`, which bounds intermediate row counts by `max_rows` if given (else
    /// by its own default), and whose requests may each take `timeout`.
    pub fn new(program: PathBuf, timeout: Duration, max_rows: Option<u64>) -> Runner {
        let args = match max_rows {
            Some(n) => vec!["--max-rows".to_owned(), n.to_string()],
            None => Vec::new(),
        };
        Runner {
            program,
            args,
            timeout,
            process: None,
        }
    }

    /// Sends one request and reads its response. On any failure to get a response the process
    /// is dropped (killed), and the next request starts a fresh one.
    fn send(&mut self, request: &impl Serialize) -> Result<Response, EngineError> {
        let line =
            serde_json::to_string(request).map_err(|e| EngineError::Malformed(e.to_string()))?;
        let mut process = match self.process.take() {
            Some(process) => process,
            None => Process::spawn(&self.program, &self.args, self.timeout)?,
        };
        let answer = process.exchange(&line, self.timeout)?;
        let response = serde_json::from_str::<Response>(&answer)
            .map_err(|e| EngineError::Malformed(format!("{e}: {answer}")))?;
        self.process = Some(process);
        Ok(response)
    }

    /// Sends a request whose success is `ok`.
    fn send_ok(&mut self, request: &impl Serialize) -> Result<(), EngineError> {
        match self.send(request)? {
            Response::Ok(()) => Ok(()),
            other @ (Response::Hello { .. }
            | Response::Rows(_)
            | Response::Unsupported(_)
            | Response::Error(())
            | Response::TooLarge(_)
            | Response::Fail(_)
            | Response::Falsified(_)) => Err(self.refused(other)),
        }
    }

    /// The error for an answer that is not the expected success; an answer outside the protocol
    /// also kills the process.
    fn refused(&mut self, response: Response) -> EngineError {
        let error = EngineError::refused(response);
        if error.loses_state() {
            self.process = None;
        }
        error
    }
}

impl Engine for Runner {
    fn reset(&mut self) -> Result<(), EngineError> {
        // A process that is not running is started on the next request, with no tables.
        if self.process.is_none() {
            return Ok(());
        }
        self.send_ok(&Request::Reset)
    }

    fn apply(&mut self, change: &Change) -> Result<(), EngineError> {
        self.send_ok(change)
    }

    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError> {
        match self.send(&Request::Query { query })? {
            Response::Rows(rows) => Ok(rows),
            other @ (Response::Hello { .. }
            | Response::Ok(())
            | Response::Unsupported(_)
            | Response::Error(())
            | Response::TooLarge(_)
            | Response::Fail(_)
            | Response::Falsified(_)) => Err(self.refused(other)),
        }
    }

    fn falsify(&mut self, query: &RawQuery, max_rows: u64) -> Result<FalsifyReport, EngineError> {
        match self.send(&Request::Falsify { query, max_rows })? {
            Response::Falsified(report) => Ok(report),
            other @ (Response::Hello { .. }
            | Response::Ok(())
            | Response::Rows(_)
            | Response::Unsupported(_)
            | Response::Error(())
            | Response::TooLarge(_)
            | Response::Fail(_)) => Err(self.refused(other)),
        }
    }
}
