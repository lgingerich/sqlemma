use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path as FsPath;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde::{Deserialize, Serialize};

use crate::error::ClientError;
use crate::types::{
    API_VERSION, ApplyOutcome, CatalogRule, CheckEquivResult, Constraint, ExecOutcome, Guarantee,
    HelloInfo, Move, NormalizeResult, Path, PlanJson, RuleGroup, Step, TableData, VerifyVerdict,
};

#[derive(Serialize)]
struct VerifyTraceStepRef<'a> {
    path: &'a [Step],
    rule: &'a str,
}

#[derive(Serialize)]
#[serde(tag = "op", rename_all = "camelCase")]
enum WireRequest<'a> {
    Hello,
    Catalog,
    Normalize {
        constraints: &'a [Constraint],
        plan: &'a PlanJson,
        level: Guarantee,
        fuel: u64,
    },
    #[serde(rename_all = "camelCase")]
    CheckEquiv {
        constraints: &'a [Constraint],
        plan_a: &'a PlanJson,
        plan_b: &'a PlanJson,
        fuel: u64,
    },
    ApplyAt {
        constraints: &'a [Constraint],
        plan: &'a PlanJson,
        path: &'a [Step],
        rule: &'a str,
    },
    VerifyTrace {
        constraints: &'a [Constraint],
        before: &'a PlanJson,
        after: &'a PlanJson,
        trace: Vec<VerifyTraceStepRef<'a>>,
    },
    Expand {
        constraints: &'a [Constraint],
        plan: &'a PlanJson,
        path: &'a [Step],
        groups: &'a [RuleGroup],
    },
    Exec {
        tables: &'a [TableData],
        plan: &'a PlanJson,
    },
}

#[derive(Deserialize)]
struct ExpandedPayload {
    moves: Vec<Move>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
enum WireResponse {
    Hello(HelloInfo),
    Catalog(Vec<CatalogRule>),
    Normalized(NormalizeResult),
    Equiv(CheckEquivResult),
    Applied(ApplyOutcome),
    Verified(VerifyVerdict),
    Expanded(ExpandedPayload),
    Exec(ExecOutcome),
    Error(String),
}

impl WireResponse {
    const fn kind(&self) -> &'static str {
        match self {
            Self::Hello(_) => "hello",
            Self::Catalog(_) => "catalog",
            Self::Normalized(_) => "normalized",
            Self::Equiv(_) => "equiv",
            Self::Applied(_) => "applied",
            Self::Verified(_) => "verified",
            Self::Expanded(_) => "expanded",
            Self::Exec(_) => "exec",
            Self::Error(_) => "error",
        }
    }

    fn unexpected(self, expected: &'static str) -> ClientError {
        ClientError::UnexpectedResponse {
            expected,
            got: self.kind().to_owned(),
        }
    }
}

macro_rules! expect_response {
    ($resp:expr, $variant:ident, $expected:literal) => {{
        let resp = $resp;
        if let WireResponse::$variant(val) = resp {
            Ok(val)
        } else {
            Err(resp.unexpected($expected))
        }
    }};
}

struct Process {
    child: Child,
    stdin: Option<BufWriter<ChildStdin>>,
    stdout: Option<BufReader<ChildStdout>>,
}

impl Process {
    fn spawn(path: &FsPath, args: &[&str]) -> Result<Self, ClientError> {
        let mut child = Command::new(path)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|source| ClientError::Spawn {
                path: path.to_path_buf(),
                source,
            })?;

        let Some(stdin) = child.stdin.take() else {
            let _ = child.kill();
            let _ = child.wait();
            return Err(ClientError::Io(std::io::Error::other(
                "child stdin pipe was not captured",
            )));
        };
        let Some(stdout) = child.stdout.take() else {
            drop(stdin);
            let _ = child.kill();
            let _ = child.wait();
            return Err(ClientError::Io(std::io::Error::other(
                "child stdout pipe was not captured",
            )));
        };

        Ok(Self {
            child,
            stdin: Some(BufWriter::new(stdin)),
            stdout: Some(BufReader::new(stdout)),
        })
    }

    fn kill_and_wait(&mut self) {
        drop(self.stdin.take());
        drop(self.stdout.take());
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    fn roundtrip(&mut self, req: &WireRequest<'_>) -> Result<WireResponse, ClientError> {
        // Serialize completely into a buffer before writing so a serialization error
        // cannot leave partial bytes in the framed stdin stream.
        let mut buf = serde_json::to_vec(req)?;
        buf.push(b'\n');

        let io_result = (|| -> Result<String, ClientError> {
            let stdin = self.stdin.as_mut().ok_or_else(|| {
                ClientError::Io(std::io::Error::new(
                    std::io::ErrorKind::BrokenPipe,
                    "sqlemma-api stdin is closed",
                ))
            })?;
            stdin.write_all(&buf)?;
            stdin.flush()?;

            let stdout = self.stdout.as_mut().ok_or_else(|| {
                ClientError::Io(std::io::Error::new(
                    std::io::ErrorKind::BrokenPipe,
                    "sqlemma-api stdout is closed",
                ))
            })?;
            let mut line = String::new();
            let n = stdout.read_line(&mut line)?;
            if n == 0 {
                return Err(ClientError::Io(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "sqlemma-api closed stdout unexpectedly",
                )));
            }
            Ok(line)
        })();

        let line = match io_result {
            Ok(line) => line,
            Err(err) => {
                // Kill and close pipes so a partial write or broken pipe can never leave
                // desynchronized JSON-lines framing for subsequent requests.
                self.kill_and_wait();
                return Err(err);
            }
        };

        let resp: WireResponse = match serde_json::from_str(&line) {
            Ok(resp) => resp,
            Err(err) => {
                self.kill_and_wait();
                return Err(err.into());
            }
        };
        if let WireResponse::Error(msg) = resp {
            return Err(ClientError::ApiError(msg));
        }
        Ok(resp)
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        // Closing stdin signals EOF to sqlemma-api's main loop so it exits cleanly;
        // closing stdout prevents a child blocked on writing to a full pipe from hanging wait.
        drop(self.stdin.take());
        drop(self.stdout.take());
        for _ in 0..20 {
            match self.child.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(10)),
                Err(_) => break,
            }
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Client for a running `sqlemma-api` JSON-lines subprocess.
pub struct Client {
    process: Process,
    hello: HelloInfo,
}

impl Client {
    /// Spawn `sqlemma-api` at `bin` using its default dialect (`postgres`), perform
    /// the `hello` handshake, and verify [`API_VERSION`].
    pub fn spawn(bin: impl AsRef<FsPath>) -> Result<Self, ClientError> {
        Self::spawn_with_args(bin.as_ref(), &[], None)
    }

    /// Spawn `sqlemma-api` at `bin` with `--dialect <dialect>` (e.g. `"postgres"` or
    /// `"datafusion"`), perform the `hello` handshake, and verify [`API_VERSION`] and
    /// that the server reports `dialect`.
    pub fn spawn_with_dialect(bin: impl AsRef<FsPath>, dialect: &str) -> Result<Self, ClientError> {
        Self::spawn_with_args(bin.as_ref(), &["--dialect", dialect], Some(dialect))
    }

    fn spawn_with_args(
        bin: &FsPath,
        args: &[&str],
        expected_dialect: Option<&str>,
    ) -> Result<Self, ClientError> {
        let mut process = Process::spawn(bin, args)?;

        let handshake = (|| -> Result<HelloInfo, ClientError> {
            let info = expect_response!(process.roundtrip(&WireRequest::Hello)?, Hello, "hello")?;
            if info.api_version != API_VERSION {
                return Err(ClientError::ProtocolVersionMismatch {
                    expected: API_VERSION,
                    got: info.api_version,
                });
            }
            if let Some(expected) = expected_dialect
                && info.dialect != expected
            {
                return Err(ClientError::DialectMismatch {
                    expected: expected.to_owned(),
                    got: info.dialect,
                });
            }
            Ok(info)
        })();

        match handshake {
            Ok(hello) => Ok(Self { process, hello }),
            Err(err) => {
                process.kill_and_wait();
                Err(err)
            }
        }
    }

    /// Server metadata returned by the initial `hello` handshake.
    pub fn hello(&self) -> &HelloInfo {
        &self.hello
    }

    /// List all verified rewrite rules and their groups in the server catalog.
    pub fn catalog(&mut self) -> Result<Vec<CatalogRule>, ClientError> {
        expect_response!(
            self.process.roundtrip(&WireRequest::Catalog)?,
            Catalog,
            "catalog"
        )
    }

    /// Run the verified multi-phase normalizer up to `fuel` steps at guarantee `level`.
    pub fn normalize(
        &mut self,
        constraints: &[Constraint],
        plan: &PlanJson,
        level: Guarantee,
        fuel: u64,
    ) -> Result<NormalizeResult, ClientError> {
        let req = WireRequest::Normalize {
            constraints,
            plan,
            level,
            fuel,
        };
        expect_response!(self.process.roundtrip(&req)?, Normalized, "normalized")
    }

    /// Check syntactic equivalence of `plan_a` and `plan_b` after `.equiv` normalization.
    pub fn check_equiv(
        &mut self,
        constraints: &[Constraint],
        plan_a: &PlanJson,
        plan_b: &PlanJson,
        fuel: u64,
    ) -> Result<CheckEquivResult, ClientError> {
        let req = WireRequest::CheckEquiv {
            constraints,
            plan_a,
            plan_b,
            fuel,
        };
        expect_response!(self.process.roundtrip(&req)?, Equiv, "equiv")
    }

    /// Apply a single named catalog rule at `path`.
    pub fn apply_at(
        &mut self,
        constraints: &[Constraint],
        plan: &PlanJson,
        path: &[Step],
        rule: &str,
    ) -> Result<ApplyOutcome, ClientError> {
        let req = WireRequest::ApplyAt {
            constraints,
            plan,
            path,
            rule,
        };
        expect_response!(self.process.roundtrip(&req)?, Applied, "applied")
    }

    /// Replay and certify a `(path, rule)` rewrite trace from `before` to `after`.
    pub fn verify_trace(
        &mut self,
        constraints: &[Constraint],
        before: &PlanJson,
        after: &PlanJson,
        trace: &[(Path, String)],
    ) -> Result<VerifyVerdict, ClientError> {
        let trace_refs = trace
            .iter()
            .map(|(path, rule)| VerifyTraceStepRef {
                path: path.as_slice(),
                rule: rule.as_str(),
            })
            .collect();
        let req = WireRequest::VerifyTrace {
            constraints,
            before,
            after,
            trace: trace_refs,
        };
        expect_response!(self.process.roundtrip(&req)?, Verified, "verified")
    }

    /// Enumerate all 1-step catalog moves matching at `path` within `groups`.
    pub fn expand(
        &mut self,
        constraints: &[Constraint],
        plan: &PlanJson,
        path: &[Step],
        groups: &[RuleGroup],
    ) -> Result<Vec<Move>, ClientError> {
        let req = WireRequest::Expand {
            constraints,
            plan,
            path,
            groups,
        };
        expect_response!(self.process.roundtrip(&req)?, Expanded, "expanded")
            .map(|payload| payload.moves)
    }

    /// Execute `plan` against the concrete table datasets `tables` under the active dialect.
    pub fn exec(
        &mut self,
        tables: &[TableData],
        plan: &PlanJson,
    ) -> Result<ExecOutcome, ClientError> {
        let req = WireRequest::Exec { tables, plan };
        expect_response!(self.process.roundtrip(&req)?, Exec, "exec")
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    fn write_stub(script: &str) -> std::io::Result<PathBuf> {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("sqlemma-client-stub-{}-{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let path = dir.join("stub.sh");
        fs::write(&path, format!("#!/bin/sh\n{script}\n"))?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755))?;
        Ok(path)
    }

    #[test]
    fn spawn_rejects_protocol_version_mismatch() {
        let stub = write_stub(
            r#"read line; echo '{"hello":{"apiVersion":999,"dialect":"postgres","ruleCount":1}}'"#,
        )
        .unwrap();
        let Err(err) = Client::spawn(&stub) else {
            panic!("expected protocol version mismatch");
        };
        assert!(
            matches!(
                err,
                ClientError::ProtocolVersionMismatch {
                    expected: API_VERSION,
                    got: 999
                }
            ),
            "unexpected error: {err:?}"
        );
        let _ = fs::remove_dir_all(stub.parent().unwrap());
    }

    #[test]
    fn spawn_with_dialect_rejects_dialect_mismatch() {
        let stub = write_stub(
            r#"read line; echo '{"hello":{"apiVersion":1,"dialect":"postgres","ruleCount":1}}'"#,
        )
        .unwrap();
        let Err(err) = Client::spawn_with_dialect(&stub, "datafusion") else {
            panic!("expected dialect mismatch");
        };
        assert!(
            matches!(
                err,
                ClientError::DialectMismatch {
                    ref expected,
                    ref got
                } if expected == "datafusion" && got == "postgres"
            ),
            "unexpected error: {err:?}"
        );
        let _ = fs::remove_dir_all(stub.parent().unwrap());
    }

    #[test]
    fn unexpected_response_variant_returns_typed_error() {
        let stub = write_stub(
            r#"read line; echo '{"hello":{"apiVersion":1,"dialect":"postgres","ruleCount":1}}'
read line; echo '{"hello":{"apiVersion":1,"dialect":"postgres","ruleCount":1}}'"#,
        )
        .unwrap();
        let mut client = Client::spawn(&stub).unwrap();
        let err = client.catalog().unwrap_err();
        assert!(
            matches!(
                err,
                ClientError::UnexpectedResponse {
                    expected: "catalog",
                    ref got
                } if got == "hello"
            ),
            "unexpected error: {err:?}"
        );
        let _ = fs::remove_dir_all(stub.parent().unwrap());
    }

    #[test]
    fn malformed_json_kills_process_and_subsequent_calls_fail_cleanly() {
        let stub = write_stub(
            r#"read line; echo '{"hello":{"apiVersion":1,"dialect":"postgres","ruleCount":1}}'
read line; echo 'not-valid-json'
sleep 30"#,
        )
        .unwrap();
        let mut client = Client::spawn(&stub).unwrap();
        let err = client.catalog().unwrap_err();
        assert!(matches!(err, ClientError::Json(_)), "got {err:?}");
        // After killing the desynced child, subsequent requests must immediately fail with BrokenPipe.
        let err2 = client.catalog().unwrap_err();
        assert!(
            matches!(err2, ClientError::Io(ref e) if e.kind() == std::io::ErrorKind::BrokenPipe),
            "expected BrokenPipe after crash cleanup, got {err2:?}"
        );
        let _ = fs::remove_dir_all(stub.parent().unwrap());
    }

    #[test]
    fn mid_request_eof_kills_process_and_prevents_hang() {
        let stub = write_stub(
            r#"read line; echo '{"hello":{"apiVersion":1,"dialect":"postgres","ruleCount":1}}'
read line; exit 0"#,
        )
        .unwrap();
        let mut client = Client::spawn(&stub).unwrap();
        let err = client.catalog().unwrap_err();
        assert!(
            matches!(err, ClientError::Io(ref e) if e.kind() == std::io::ErrorKind::UnexpectedEof),
            "expected UnexpectedEof, got {err:?}"
        );
        let err2 = client.catalog().unwrap_err();
        assert!(
            matches!(err2, ClientError::Io(ref e) if e.kind() == std::io::ErrorKind::BrokenPipe),
            "expected BrokenPipe on closed pipes, got {err2:?}"
        );
        let _ = fs::remove_dir_all(stub.parent().unwrap());
    }
}
