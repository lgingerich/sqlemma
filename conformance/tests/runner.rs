//! The runner client against a stub runner, for what the real runner cannot be made to do on
//! demand: hang, crash, break the protocol and speak another version of it. The stub is a shell
//! script that logs its arguments and each request, and answers with canned lines: the version
//! request with a given line, a query of table `slow` by sleeping, one of `crash` by exiting, and
//! a change of table `rows` with rows.

#![cfg(test)]

use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::time::Duration;

use conformance::protocol::{Change, PROTOCOL_VERSION, RawConstraint, ResultSet, TraceStep, Value};
use conformance::raw::{RawPlan, RawQuery, TypeName};
use conformance::runner::{Engine, EngineError, EquivOutcome, Runner};

/// A fresh directory holding the stub, removed when dropped.
struct Stub {
    dir: PathBuf,
}

impl Stub {
    /// A stub that speaks this crate's protocol version.
    fn new(name: &str) -> Stub {
        Stub::answering_hello(
            name,
            &format!(r#"{{"hello":{{"protocol":{PROTOCOL_VERSION}}}}}"#),
        )
    }

    /// A stub that answers the version request with `hello`.
    fn answering_hello(name: &str, hello: &str) -> Stub {
        let dir =
            std::env::temp_dir().join(format!("sqlemma-conformance-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let stub = Stub { dir };
        std::fs::write(
            stub.script(),
            format!(
                r#"#!/bin/sh
printf 'args %s\n' "$*" >> '{log}'
while IFS= read -r line; do
  printf '%s\n' "$line" >> '{log}'
  case "$line" in
    '{{"op":"hello"}}') echo '{hello}' ;;
    *'"op":"query"'*)
      case "$line" in
        *'"scan":"slow"'*) sleep 30 ;;
        *'"scan":"crash"'*) exit 3 ;;
      esac
      echo '{{"rows":{{"errorFree":true,"rows":[[1],[null]],"types":["int"]}}}}' ;;
    *'"op":"checkEquiv"'*)
      case "$line" in
        *'"scan":"bad"'*) echo '{{"ok":null}}' ;;
        *) echo '{{"equiv":{{"result":"equal","traceA":[{{"rule":"r1","path":[],"guarantee":"equiv"}}],"traceB":[],"detail":"ok"}}}}' ;;
      esac ;;
    *'"name":"rows"'*) echo '{{"rows":{{"errorFree":true,"rows":[],"types":[]}}}}' ;;
    *) echo '{{"ok":null}}' ;;
  esac
done
"#,
                log = stub.log().display()
            ),
        )
        .unwrap();
        std::fs::set_permissions(stub.script(), std::fs::Permissions::from_mode(0o755)).unwrap();
        stub
    }

    fn script(&self) -> PathBuf {
        self.dir.join("stub-runner.sh")
    }

    fn log(&self) -> PathBuf {
        self.dir.join("requests.log")
    }

    fn log_lines(&self) -> Vec<String> {
        std::fs::read_to_string(self.log())
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect()
    }

    fn runner(&self, timeout: Duration, max_rows: Option<u64>) -> Runner {
        Runner::new(self.script(), timeout, max_rows)
    }
}

impl Drop for Stub {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn scan(table: &str) -> RawQuery {
    RawQuery::new(RawPlan::Scan(table.into()), 1)
}

fn create(name: &str) -> Change {
    Change::CreateTable {
        name: name.into(),
        columns: vec![TypeName::Int],
    }
}

fn two_rows() -> ResultSet {
    ResultSet {
        types: vec![TypeName::Int],
        rows: vec![vec![Value::Int(1)], vec![Value::Null]],
        error_free: true,
        rewritten: false,
    }
}

#[test]
fn a_timeout_kills_the_runner_and_the_next_request_starts_a_fresh_one() {
    let stub = Stub::new("timeout");
    // Long enough for the stub to start and answer on a loaded machine, well short of its sleep.
    let mut runner = stub.runner(Duration::from_secs(2), None);
    runner.apply(&create("t1")).unwrap();
    assert_eq!(runner.query(&scan("slow")), Err(EngineError::Timeout));
    assert_eq!(runner.query(&scan("t1")), Ok(two_rows()));
    let lines = stub.log_lines();
    let creates = lines.iter().filter(|l| l.contains("createTable")).count();
    let starts = lines.iter().filter(|l| l.starts_with("args")).count();
    assert_eq!((creates, starts), (1, 2), "nothing is replayed: {lines:?}");
}

#[test]
fn reset_on_a_dead_runner_starts_a_fresh_one_without_replaying() {
    let stub = Stub::new("crash");
    let mut runner = stub.runner(Duration::from_secs(5), None);
    runner.apply(&create("t1")).unwrap();
    assert!(matches!(
        runner.query(&scan("crash")),
        Err(EngineError::Crashed(_))
    ));
    runner.reset().unwrap();
    assert_eq!(runner.query(&scan("t1")), Ok(two_rows()));
    let lines = stub.log_lines();
    assert_eq!(
        lines.iter().filter(|l| l.starts_with("args")).count(),
        2,
        "{lines:?}"
    );
    assert!(
        !lines.iter().any(|l| l.contains(r#""op":"reset""#)),
        "a fresh runner has no tables to reset: {lines:?}"
    );
    assert_eq!(
        lines.iter().filter(|l| l.contains("createTable")).count(),
        1
    );
}

#[test]
fn an_answer_of_the_wrong_kind_is_malformed() {
    let stub = Stub::new("kind");
    let mut runner = stub.runner(Duration::from_secs(5), None);
    assert!(matches!(
        runner.apply(&create("rows")),
        Err(EngineError::Malformed(_))
    ));
}

#[test]
fn max_rows_is_passed_to_the_runner() {
    let stub = Stub::new("args");
    let mut runner = stub.runner(Duration::from_secs(5), Some(123));
    runner.reset().unwrap();
    runner.apply(&create("t1")).unwrap();
    assert_eq!(
        stub.log_lines().first().map(String::as_str),
        Some("args --max-rows 123")
    );
}

#[test]
fn a_runner_of_another_protocol_version_is_refused_when_it_starts() {
    let stub = Stub::answering_hello("version", r#"{"hello":{"protocol":0}}"#);
    let mut runner = stub.runner(Duration::from_secs(5), None);
    let error = runner.apply(&create("t1")).unwrap_err();
    assert!(
        matches!(&error, EngineError::Spawn(m) if m.contains(&format!(
            "speaks protocol 0, this harness protocol {PROTOCOL_VERSION}"
        ))),
        "{error}"
    );
    let lines = stub.log_lines();
    assert!(
        !lines.iter().any(|l| l.contains("createTable")),
        "only the version request is sent: {lines:?}"
    );
}

/// The harness starts one runner before a run (`main.rs`), so that a runner of another protocol
/// version is one error, not a fail of every record; nothing but the version request is sent.
#[test]
fn starting_a_runner_of_another_protocol_version_is_refused() {
    let stub = Stub::answering_hello("start", r#"{"hello":{"protocol":0}}"#);
    let mut runner = stub.runner(Duration::from_secs(5), None);
    let error = runner.start().unwrap_err();
    assert_eq!(
        error.to_string(),
        format!(
            "cannot start the runner: {} speaks protocol 0, this harness protocol \
             {PROTOCOL_VERSION}: rebuild it with `lake build sqlemma-run`",
            stub.script().display()
        )
    );
    assert_eq!(stub.log_lines(), ["args ", r#"{"op":"hello"}"#]);
    let good = Stub::new("start-good");
    let mut runner = good.runner(Duration::from_secs(5), None);
    assert_eq!(runner.start(), Ok(()));
    assert_eq!(
        runner.start(),
        Ok(()),
        "a started runner is not started again"
    );
    assert_eq!(good.log_lines(), ["args ", r#"{"op":"hello"}"#]);
}

#[test]
fn a_runner_that_predates_the_version_request_is_refused_when_it_starts() {
    let stub = Stub::answering_hello(
        "predates",
        r#"{"fail":"malformed request: unknown op `hello`"}"#,
    );
    let mut runner = stub.runner(Duration::from_secs(5), None);
    let error = runner.query(&scan("t1")).unwrap_err();
    assert!(
        matches!(&error, EngineError::Spawn(m) if m.contains("does not report a protocol version")),
        "{error}"
    );
}

#[test]
fn a_missing_runner_is_an_error_not_a_panic() {
    let mut runner = Runner::new(
        PathBuf::from("/nonexistent/sqlemma-run"),
        Duration::from_secs(1),
        None,
    );
    assert!(matches!(
        runner.apply(&create("t1")),
        Err(EngineError::Spawn(_))
    ));
}

#[test]
fn check_equiv_decodes_equiv_response_and_rejects_wrong_kind() {
    let stub = Stub::new("check-equiv");
    let mut runner = stub.runner(Duration::from_secs(5), None);
    let constraints = [RawConstraint::NotNull {
        table: "t1".into(),
        col: 0,
    }];
    let resp = runner
        .check_equiv(&scan("t1"), &scan("t1"), &constraints, 25)
        .unwrap();
    assert_eq!(
        resp,
        EquivOutcome::Equal {
            trace_a: vec![TraceStep {
                rule: "r1".into(),
                path: vec![],
                guarantee: "equiv".into(),
            }],
            trace_b: vec![],
        }
    );
    assert!(matches!(
        runner.check_equiv(&scan("bad"), &scan("t1"), &[], 25),
        Err(EngineError::Malformed(_))
    ));
}
