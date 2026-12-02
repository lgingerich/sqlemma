# `Runner/`

The Lean side of the conformance test pipeline (`SPEC.md` §9.2), compiled into the `sqlemma-run` executable.

`sqlemma-run` is **untrusted test tooling** (no proof depends on it). It speaks a newline-delimited JSON protocol over stdin/stdout so the Rust harness in [`conformance/`](../conformance/README.md) can feed real SQL queries into Lean's core evaluator.

## Files

- `RawPlan.lean` — untyped, positional plan/expression types (`RawExpr`, `RawPlan`, `Request`) and strict JSON decoders matching `conformance/src/raw.rs`.
- `Elaborate.lean` — converts an untyped `RawQuery` into a fully typed `Sqlemma.Query`: infers types, resolves operators, checks column indices, and reports out-of-scope constructs (like implicit casts or untyped `NULL`s) as `unsupported`.
- `Postgres.lean` — the `Postgres` dialect's `FrontEnd` glue: wire type names, JSON literal decoding/rendering, and operator overload resolution.
- `Falsify.lean` — rule falsification (`SPEC.md` §9.4): probes, the registry `probes` (rules; law probes instantiated at each `filter` and `join` predicate by `Probe.ofPredicateLaw`; rules run on left-hand sides built from each node by `Probe.ofRuleAt`; and the ternary partition at each `filter`), and the checker that compares each probe's rewrites with every node of a query's plan under `exec`, answering a `falsify` request.
- `Handler.lean` — pure request handler managing in-memory tables (`CREATE TABLE`, `INSERT`, `DROP TABLE`, `reset`), enforcing the deterministic intermediate-row limit (`--max-rows`, default 2,000,000), and invoking `execQ`.
- `Main.lean` — CLI entry point for `sqlemma-run`; reads one JSON request per line, runs `handleLine`, and writes one JSON response per line.
