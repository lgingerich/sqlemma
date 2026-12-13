# `conformance/`

The Rust conformance harness for `sqlemma` (`SPEC.md` §9). It is **untrusted test tooling** — no Lean proof depends on it. Its job is to check that `sqlemma`'s SQL semantics matches real PostgreSQL and Apache DataFusion across `sqllogictest`, SQL:2016 `sqltest`, TPC-H/TPC-DS, and multi-engine differential/fuzzing/bisection suites.

## How it works

1. Starts one `sqlemma-run` and checks its protocol version, so a missing or stale runner is one error before the run (`src/main.rs`, `src/runner.rs`); then selects the files (`src/slt/config.rs`) and reads them from `testdata/sqllogictest/` (`src/slt/suite.rs`).
2. Parses PostgreSQL-applicable SQL with `sqlparser`, resolves table/column names to numeric positions, expands `*`, tracks poisoned tables, and desugars SQL into positional plans (`src/frontend/`, `src/raw.rs`), sent as the protocol's requests (`src/protocol.rs`).
3. Runs each file's statements once (`src/slt/file.rs`), then spreads its queries over parallel `sqlemma-run` workers with timeouts and state replay (`src/slt/schedule.rs`, `src/slt/cursor.rs`). What is done with each query is the run's mode (`src/slt/file.rs`): `check` compares its rows (`src/slt/check.rs`), `falsify` checks rules on it (`src/slt/falsify.rs`).
4. Counts each record's status per file (`src/slt/mod.rs`), reports the shared summary and each mode's own sections (`src/slt/report.rs`), checks exclusions (`exclusions.toml`), and enforces the per-file floor/ceiling ratchet (`baseline.toml`).

## Key files & folders

- `src/main.rs` — CLI entry point (`check`, `falsify`, `sqltest`, `tpc`, `diff-pg`, and unified `diff --engine datafusion`).
- `src/lib.rs`, `src/protocol.rs`, `src/raw.rs`, `src/runner.rs`, `src/util.rs` — shared wire protocol (mirroring `Runner/Protocol.lean` and `Runner/RawPlan.lean`), `sqlemma-run` subprocess management, and helpers.
- `src/frontend/` — SQL-to-`RawPlan` translator (never optimizes or simplifies): `agg.rs`, `catalog.rs`, `cte.rs`, `expr.rs`, `mod.rs`, `query.rs`, `scope.rs`, `statement.rs`, `types.rs`, `win.rs`, and `tests.rs`.
- `src/slt/` — `sqllogictest` runner, `check`, `falsify` (`SPEC.md` §9.4, including `--stratified`, `--probes`, `--results`, and `--time-budget` checkpointing under workspace `target/falsify/`), `checkpoint.rs`, `config.rs`, `cursor.rs`, `file.rs`, `progress.rs`, `report.rs`, `schedule.rs`, `suite.rs`, and `testing.rs`.
- `src/coverage/` — front-end coverage suites: `sqltest.rs` (SQL:2016 `testdata/sqltest`) and `tpc.rs` (TPC-H / TPC-DS `testdata/lingo-db`).
- `src/diff/` — unified multi-engine differential testing, fuzzing, optimizer bisection, per-rule falsification, translation validation, TPC-H, `sqllogictest`, and live PostgreSQL differential & regression replay: `engine.rs`, `generator.rs`, `runner.rs`, `postgres.rs`, `pg_gen.rs`, `pg_regress.rs`, and `datafusion/` (behind `--features datafusion`).
- `tests/` — Rust integration tests (`contract.rs`, `runner.rs`, `falsify_cli.rs`, and `datafusion_conformance.rs` under `--features datafusion`).
- `smoke.txt` — fixed 19-file subset run on every change.
- `falsify.txt` — 37-file stratified falsification corpus (`--stratified`, the milestone-exit falsification check).
- `baseline.toml` — committed per-file `pass` floors and `resource_limit` / per-reason `unsupported` ceilings that `check` refuses to regress against.
- `exclusions.toml` — hand-documented exclusions with written justifications.
