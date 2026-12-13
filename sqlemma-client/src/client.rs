use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path as FsPath;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde::{Deserialize, Serialize};

use crate::error::ClientError;
use crate::types::{
    API_VERSION, ApplyOutcome, CatalogRule, CheckEquivResult, Constraint, Guarantee, HelloInfo,
    Move, NormalizeResult, Path, PlanJson, RuleGroup, Step, VerifyVerdict,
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

/// Client for a running `sqlemma-api` JSON-lines subprocess.
pub struct Client {
    child: Child,
    stdin: Option<BufWriter<ChildStdin>>,
    stdout: BufReader<ChildStdout>,
    hello: HelloInfo,
}

impl Client {
    /// Spawn `sqlemma-api` at `bin`, perform the `hello` handshake, and verify [`API_VERSION`].
    pub fn spawn(bin: impl AsRef<FsPath>) -> Result<Self, ClientError> {
        let path = bin.as_ref();
        let mut child = Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|source| ClientError::Spawn {
                path: path.to_path_buf(),
                source,
            })?;

        let stdin = child.stdin.take().ok_or_else(|| {
            ClientError::Io(std::io::Error::other("child stdin pipe was not captured"))
        })?;
        let stdout = child.stdout.take().ok_or_else(|| {
            ClientError::Io(std::io::Error::other("child stdout pipe was not captured"))
        })?;

        let mut client = Self {
            child,
            stdin: Some(BufWriter::new(stdin)),
            stdout: BufReader::new(stdout),
            hello: HelloInfo {
                api_version: 0,
                dialect: String::new(),
                rule_count: 0,
            },
        };

        let info = match client.roundtrip(&WireRequest::Hello)? {
            WireResponse::Hello(info) => info,
            WireResponse::Error(msg) => return Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Catalog(_)
            | WireResponse::Normalized(_)
            | WireResponse::Equiv(_)
            | WireResponse::Applied(_)
            | WireResponse::Verified(_)
            | WireResponse::Expanded(_)) => return Err(other.unexpected("hello")),
        };

        if info.api_version != API_VERSION {
            return Err(ClientError::ProtocolVersionMismatch {
                expected: API_VERSION,
                got: info.api_version,
            });
        }

        client.hello = info;
        Ok(client)
    }

    /// Server metadata returned by the initial `hello` handshake.
    pub fn hello(&self) -> &HelloInfo {
        &self.hello
    }

    /// List all verified rewrite rules and their groups in the server catalog.
    pub fn catalog(&mut self) -> Result<Vec<CatalogRule>, ClientError> {
        match self.roundtrip(&WireRequest::Catalog)? {
            WireResponse::Catalog(items) => Ok(items),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Normalized(_)
            | WireResponse::Equiv(_)
            | WireResponse::Applied(_)
            | WireResponse::Verified(_)
            | WireResponse::Expanded(_)) => Err(other.unexpected("catalog")),
        }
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
        match self.roundtrip(&req)? {
            WireResponse::Normalized(res) => Ok(res),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Catalog(_)
            | WireResponse::Equiv(_)
            | WireResponse::Applied(_)
            | WireResponse::Verified(_)
            | WireResponse::Expanded(_)) => Err(other.unexpected("normalized")),
        }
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
        match self.roundtrip(&req)? {
            WireResponse::Equiv(res) => Ok(res),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Catalog(_)
            | WireResponse::Normalized(_)
            | WireResponse::Applied(_)
            | WireResponse::Verified(_)
            | WireResponse::Expanded(_)) => Err(other.unexpected("equiv")),
        }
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
        match self.roundtrip(&req)? {
            WireResponse::Applied(outcome) => Ok(outcome),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Catalog(_)
            | WireResponse::Normalized(_)
            | WireResponse::Equiv(_)
            | WireResponse::Verified(_)
            | WireResponse::Expanded(_)) => Err(other.unexpected("applied")),
        }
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
        match self.roundtrip(&req)? {
            WireResponse::Verified(verdict) => Ok(verdict),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Catalog(_)
            | WireResponse::Normalized(_)
            | WireResponse::Equiv(_)
            | WireResponse::Applied(_)
            | WireResponse::Expanded(_)) => Err(other.unexpected("verified")),
        }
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
        match self.roundtrip(&req)? {
            WireResponse::Expanded(payload) => Ok(payload.moves),
            WireResponse::Error(msg) => Err(ClientError::ApiError(msg)),
            other @ (WireResponse::Hello(_)
            | WireResponse::Catalog(_)
            | WireResponse::Normalized(_)
            | WireResponse::Equiv(_)
            | WireResponse::Applied(_)
            | WireResponse::Verified(_)) => Err(other.unexpected("expanded")),
        }
    }

    fn roundtrip(&mut self, req: &WireRequest<'_>) -> Result<WireResponse, ClientError> {
        let stdin = self.stdin.as_mut().ok_or_else(|| {
            ClientError::Io(std::io::Error::new(
                std::io::ErrorKind::BrokenPipe,
                "sqlemma-api stdin is closed",
            ))
        })?;
        serde_json::to_writer(&mut *stdin, req)?;
        stdin.write_all(b"\n")?;
        stdin.flush()?;

        let mut line = String::new();
        let n = self.stdout.read_line(&mut line)?;
        if n == 0 {
            return Err(ClientError::Io(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "sqlemma-api closed stdout unexpectedly",
            )));
        }

        Ok(serde_json::from_str(&line)?)
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        // Closing stdin signals EOF to sqlemma-api's main loop so it exits cleanly.
        drop(self.stdin.take());
        if self.child.wait().is_err() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}
