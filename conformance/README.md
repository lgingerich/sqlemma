# `conformance/`

The Rust conformance harness for `sqlemma` (`SPEC.md` §9). It is **untrusted test tooling** — no Lean proof depends on it. Its job is to check that `sqlemma`'s SQL semantics matches real PostgreSQL across millions of queries from the SQLite `sqllogictest` corpus.

## How it works

1. Reads `.test` files from `testdata/sqllogictest/` (`src/suite.rs`).
2. Parses PostgreSQL-applicable SQL with `sqlparser`, resolves table/column names to numeric positions, expands `*`, tracks poisoned tables, and desugars SQL into JSON wire requests (`src/frontend/`, `src/raw.rs`).
3. Runs parallel `sqlemma-run` worker processes with timeouts and state replay (`src/runner.rs`, `src/cursor.rs`, `src/schedule.rs`, `src/file.rs`).
4. Formats and compares query results/hashes (`src/compare.rs`), checks exclusions (`exclusions.toml`), and enforces the pass-count ratchet (`baseline.toml`).

## Key files & folders

- `src/main.rs` — CLI entry point (`cargo run --release -- check` for the smoke set; `--full` for all 622 files).
- `src/falsify.rs` — `cargo run --release -- falsify` (`SPEC.md` §9.4): the same files, statement pass, replay and workers as `check`, but every query `check` would evaluate is sent as a `falsify` request, which checks every registered rule and law probe (`Runner/Falsify/Registry.lean`) at every node of its plan. Prints a table per probe (relation, comparisons checked and skipped, violations) and every violation with file, record line, SQL, node index and both outcomes; exits nonzero on a violation, a non-timeout fail or a file error. `--falsify-rows N` sets the row limit above which a comparison is skipped (default 100,000); `--full` runs the whole corpus. It never touches `baseline.toml` or `exclusions.toml`. A probe with 0 checked was not exercised by the files run.
- `src/frontend/` — SQL-to-`RawPlan` translator (never optimizes or simplifies).
- `tests/` — Rust integration tests (`contract.rs` tests the JSON wire contract against `sqlemma-run`; `runner.rs` tests timeout/crash handling and the protocol-version check at start).
- `smoke.txt` — fixed subset of test files run on every change.
- `baseline.toml` — committed per-file pass counts that `check` refuses to regress below.
- `exclusions.toml` — hand-documented exclusions with written justifications.
