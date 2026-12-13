# `conformance/`

The Rust conformance harness for `sqlemma` (`SPEC.md` §9). It is **untrusted test tooling** — no Lean proof depends on it. Its job is to check that `sqlemma`'s SQL semantics matches real PostgreSQL and Apache DataFusion across `sqllogictest`, SQL:2016 `sqltest`, TPC-H/TPC-DS, and multi-engine differential/fuzzing/bisection suites.

## Architecture

- `src/main.rs` — thin CLI entrypoint (`check`, `falsify`, `sqltest`, `tpc`, `diff-pg`, and `diff`).
- `src/frontend/` — SQL-to-`RawPlan` translator (parsing with `sqlparser`, name resolution, `*` expansion, poisoning, and `SPEC.md` §4.2 desugaring; never optimizes or simplifies).
- `src/slt/` — `sqllogictest` corpus driver (`check`, `falsify`, parallel scheduling, checkpointing, progress estimation, baseline/exclusions ratchets).
- `src/coverage/` — non-SLT front-end coverage suites (`sqltest` SQL:2016 and `tpc` TPC-H/TPC-DS).
- `src/diff/` — unified multi-engine differential testing, fuzzing, optimizer bisection, per-rule falsification, translation validation, TPC-H, `sqllogictest`, and live PostgreSQL differential & regression replay (`datafusion/` gated behind `--features datafusion`).
- `src/protocol.rs`, `src/raw.rs`, `src/runner.rs` — wire protocol mirroring `Runner/` and `sqlemma-run` subprocess management.
- `tests/` — integration tests for the wire contract, runner lifecycle, `falsify` CLI, and DataFusion conformance (`--features datafusion`).
- `smoke.txt`, `falsify.txt`, `baseline.toml`, `exclusions.toml` — curated file lists, per-file floor/ceiling ratchets, and documented exclusions.

See [`SPEC.md`](../SPEC.md) §9 and §11 for full details.
