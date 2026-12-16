//! The [`Engine`] interface and its implementation by a `sqlemma-run` process: one JSON line per
//! request and per response, and a timeout per request. A runner that times out, crashes or
//! answers outside the protocol is killed, and the next request starts a fresh one with no
//! tables; bringing it back to a file's state is `crate::slt::cursor::Cursor`'s job. A runner that
//! does not speak this crate's [`PROTOCOL_VERSION`] is refused when it starts.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::Duration;

use thiserror::Error;

use crate::protocol::{
    Change, EquivVerdict, FalsifyReport, PROTOCOL_VERSION, RawConstraint, Request, Response,
    ResultSet, TraceStep,
};
use crate::raw::RawQuery;

/// Something that holds tables and answers queries: the runner process, or a stand-in in tests.
/// Each method is one request of the protocol and the success it expects.
pub trait Engine {
    /// Drops every table.
    fn reset(&mut self) -> Result<(), EngineError>;
    /// Applies a change to the tables.
    fn apply(&mut self, change: &Change) -> Result<(), EngineError>;
    /// Evaluates a query.
    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError>;
    /// Falsifies the registered rule and law probes at every node of a query's plan, skipping
    /// comparisons whose intermediate row bound exceeds `max_rows` (`SPEC.md` §9.4): every
    /// probe if `probes` is `None`, else only the probes of those names.
    fn falsify(
        &mut self,
        query: &RawQuery,
        max_rows: u64,
        probes: Option<&[String]>,
    ) -> Result<FalsifyReport, EngineError>;
}

/// The typed outcome of a [`Runner::check_equiv`] request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EquivOutcome {
    Equal {
        trace_a: Vec<TraceStep>,
        trace_b: Vec<TraceStep>,
    },
    Unknown {
        trace_a: Vec<TraceStep>,
        trace_b: Vec<TraceStep>,
    },
    SchemaMismatch(String),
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

    /// The error for a response that is not the success its request expects: the one
    /// classifier of responses. A success of another request is outside the protocol.
    fn refused(response: Response) -> EngineError {
        let unexpected = |what: &str| EngineError::Malformed(format!("unexpected {what}"));
        match response {
            Response::Hello { .. } => unexpected("hello"),
            Response::Ok(()) => unexpected("ok"),
            Response::Rows(_) => unexpected("rows"),
            Response::Falsified(_) => unexpected("falsified"),
            Response::ProbeNames(_) => unexpected("probeNames"),
            Response::Equiv { .. } => unexpected("equiv"),
            Response::Unsupported(reason) => EngineError::Unsupported(reason),
            Response::Error(()) => EngineError::RuntimeError,
            Response::TooLarge(_) => EngineError::TooLarge,
            Response::Fail(message) => EngineError::Fail(message),
        }
    }
}

/// The runner executable `lake build sqlemma-run` writes, relative to this crate.
pub fn default_program() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-run")
}

/// The API executable `lake build sqlemma-api` writes, relative to this crate.
pub fn default_api_bin() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

/// Start a `sqlemma-run` process at `program` so a missing, stale, or mismatched runner fails
/// once before a run starts rather than failing every record.
pub fn start_runner(
    program: &Path,
    timeout: u64,
    max_rows: Option<u64>,
) -> Result<Runner, EngineError> {
    if !program.is_file() {
        return Err(EngineError::Spawn(format!(
            "no runner at {}: build it with `lake build sqlemma-run`",
            program.display()
        )));
    }
    let mut engine = Runner::new(program.to_owned(), Duration::from_secs(timeout), max_rows);
    engine.start()?;
    Ok(engine)
}

/// A running `sqlemma-run` process.
struct Process {
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<std::io::Result<String>>,
}

impl Process {
    /// Starts the runner and checks that it speaks [`PROTOCOL_VERSION`].
    fn spawn(program: &Path, args: &[String], timeout: Duration) -> Result<Process, EngineError> {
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
        let answer = self.exchange(&Request::Hello, timeout)?;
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
                | Response::Falsified(_)
                | Response::ProbeNames(_)
                | Response::Equiv { .. },
            )
            | Err(_) => Err(EngineError::Spawn(format!(
                "{} does not report a protocol version (it answered {answer}), so it predates \
                 protocol {PROTOCOL_VERSION}: {rebuild}",
                program.display()
            ))),
        }
    }

    /// Sends one request line and waits for one line back.
    fn exchange(
        &mut self,
        request: &Request<'_>,
        timeout: Duration,
    ) -> Result<String, EngineError> {
        let line =
            serde_json::to_string(request).map_err(|e| EngineError::Malformed(e.to_string()))?;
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

    /// Starts the process if it is not running, which checks its protocol version. A harness
    /// calls this once before a run, so that a runner that cannot start, or speaks another
    /// protocol, is one error rather than a fail of every record.
    pub fn start(&mut self) -> Result<(), EngineError> {
        if self.process.is_none() {
            self.process = Some(Process::spawn(&self.program, &self.args, self.timeout)?);
        }
        Ok(())
    }

    /// The name of every probe the runner's registry holds, in registry order: what
    /// `falsify --probes` patterns are matched against, and part of a results file's
    /// fingerprint.
    pub fn probe_names(&mut self) -> Result<Vec<String>, EngineError> {
        let response = self.send(&Request::ProbeNames)?;
        let Response::ProbeNames(names) = response else {
            return Err(self.refused(response));
        };
        Ok(names)
    }

    /// Evaluates a query after running the verified `.equiv` normalizer (`normalize: true`).
    pub fn query_normalized(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError> {
        self.query_with_args(query, &[], true)
    }

    /// Evaluates a (possibly parameterized) query with JSON arguments `args`, optionally running
    /// the verified `.equiv` normalizer (`normalize`).
    pub fn query_with_args(
        &mut self,
        query: &RawQuery,
        args: &[serde_json::Value],
        normalize: bool,
    ) -> Result<ResultSet, EngineError> {
        let response = self.send(&Request::Query {
            query,
            normalize,
            args,
        })?;
        let Response::Rows(rows) = response else {
            return Err(self.refused(response));
        };
        Ok(rows)
    }

    /// Checks whether `query_a` and `query_b` are equivalent under `constraints` with the given
    /// normalization `fuel`.
    pub fn check_equiv(
        &mut self,
        query_a: &RawQuery,
        query_b: &RawQuery,
        constraints: &[RawConstraint],
        fuel: u64,
    ) -> Result<EquivOutcome, EngineError> {
        let response = self.send(&Request::CheckEquiv {
            query_a,
            query_b,
            constraints,
            fuel,
        })?;
        let Response::Equiv {
            result,
            trace_a,
            trace_b,
            detail,
        } = response
        else {
            return Err(self.refused(response));
        };
        Ok(match result {
            EquivVerdict::Equal => EquivOutcome::Equal { trace_a, trace_b },
            EquivVerdict::Unknown => EquivOutcome::Unknown { trace_a, trace_b },
            EquivVerdict::SchemaMismatch => EquivOutcome::SchemaMismatch(detail),
        })
    }

    /// Sends one request and reads its response. On any failure to get a response the process
    /// is dropped (killed), and the next request starts a fresh one.
    fn send(&mut self, request: &Request<'_>) -> Result<Response, EngineError> {
        let mut process = match self.process.take() {
            Some(process) => process,
            None => Process::spawn(&self.program, &self.args, self.timeout)?,
        };
        let answer = process.exchange(request, self.timeout)?;
        let response = serde_json::from_str::<Response>(&answer)
            .map_err(|e| EngineError::Malformed(format!("{e}: {answer}")))?;
        self.process = Some(process);
        Ok(response)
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

    /// Sends a request whose success is `ok`.
    fn send_ok(&mut self, request: &Request<'_>) -> Result<(), EngineError> {
        let response = self.send(request)?;
        let Response::Ok(()) = response else {
            return Err(self.refused(response));
        };
        Ok(())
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
        self.send_ok(&Request::Change(change))
    }

    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError> {
        self.query_with_args(query, &[], false)
    }

    fn falsify(
        &mut self,
        query: &RawQuery,
        max_rows: u64,
        probes: Option<&[String]>,
    ) -> Result<FalsifyReport, EngineError> {
        let response = self.send(&Request::Falsify {
            query,
            max_rows,
            probes,
        })?;
        let Response::Falsified(report) = response else {
            return Err(self.refused(response));
        };
        Ok(report)
    }
}
