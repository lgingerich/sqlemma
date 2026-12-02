# `conformance/`

The Rust conformance harness for `sqlemma` (`SPEC.md` §9). It is **untrusted test tooling** — no Lean proof depends on it. Its job is to check that `sqlemma`'s SQL semantics matches real PostgreSQL across millions of queries from the SQLite `sqllogictest` corpus.

## How it works

1. Starts one `sqlemma-run` and checks its protocol version, so a missing or stale runner is one error before the run (`src/main.rs`, `src/runner.rs`); then selects the files (`src/selection.rs`) and reads them from `testdata/sqllogictest/` (`src/suite.rs`).
2. Parses PostgreSQL-applicable SQL with `sqlparser`, resolves table/column names to numeric positions, expands `*`, tracks poisoned tables, and desugars SQL into positional plans (`src/frontend/`, `src/raw.rs`), sent as the protocol's requests (`src/protocol.rs`).
3. Runs each file's statements once (`src/file.rs`), then spreads its queries over parallel `sqlemma-run` workers with timeouts and state replay (`src/schedule.rs`, `src/cursor.rs`). What is done with each query is the run's mode (`src/mode.rs`): `check` compares its rows (`src/check.rs`, `src/compare.rs`), `falsify` checks rules on it (`src/falsify.rs`).
4. Counts each record's status per file (`src/result.rs`), reports the shared summary and each mode's own sections (`src/report.rs`), checks exclusions (`exclusions.toml`), and enforces the per-file floor/ceiling ratchet (`baseline.toml`).

## Key files & folders

- `src/main.rs` — CLI entry point (`cargo run --release -- check` for the smoke set; `--full` for all 622 files; `--update-baseline` and `--allow-reason-shift` for updating `baseline.toml`).
- `src/check.rs` — `check`: every query's rows compared with its record; the report lists the `unsupported` histogram, every excluded record with its reason, every fail, and every file regressing against `baseline.toml`.
- `src/falsify.rs` — `cargo run --release -- falsify` (`SPEC.md` §9.4): the same files, statement pass, replay and workers as `check`, but every query `check` would evaluate is sent as a `falsify` request, which checks every registered rule and law probe (`Runner/Falsify/Registry.lean`) at every node of its plan. Prints a table per `(probe, relation)` pair (comparisons checked and skipped, violations) and every violation with file, record line, SQL, node index and both outcomes; exits nonzero on a violation, a non-timeout fail or a file error. `--falsify-rows N` sets the row limit above which a comparison is skipped (default 100,000); `--full` runs the whole corpus. It never touches `baseline.toml` or `exclusions.toml`. A probe with 0 checked was not exercised by the files run.
- `src/mode.rs` — `QueryMode`, what a new mode implements: the request it makes for a query job and how it counts the answer. Every job's request goes through `run_job`, at the job's own point of its file's log.
- `src/frontend/` — SQL-to-`RawPlan` translator (never optimizes or simplifies).
- `src/protocol.rs`, `src/raw.rs` — the wire protocol, mirroring `Runner/Protocol.lean` and `Runner/RawPlan.lean`.
- `tests/` — Rust integration tests (`contract.rs` tests the JSON wire contract against `sqlemma-run`; `runner.rs` tests timeout/crash handling and the protocol-version check at start).
- `smoke.txt` — fixed subset of test files run on every change.
- `baseline.toml` — committed per-file `pass` floors and `resource_limit` / per-reason `unsupported` ceilings that `check` refuses to regress against.
- `exclusions.toml` — hand-documented exclusions with written justifications.
