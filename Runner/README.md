# `Runner/`

The Lean side of the conformance test pipeline (`SPEC.md` §9.2), compiled into the `sqlemma-run` executable.

`sqlemma-run` is **untrusted test tooling** (no proof depends on it). It speaks a newline-delimited JSON protocol over stdin/stdout so the Rust harness in [`conformance/`](../conformance/README.md) can feed real SQL queries into Lean's core evaluator.

## Files

- `RawPlan.lean` — untyped, positional plan/expression types (`RawExpr`, `RawPlan`, `RawQuery`) and their strict JSON decoders (an undefined field is an error), matching `conformance/src/raw.rs`. It knows nothing of requests or tables, so a plan decoder can be reused without the test suites' statements.
- `Elaborate.lean` — converts an untyped `RawQuery` into a fully typed `Sqlemma.Query`: infers types, resolves operators, checks column indices, and reports out-of-scope constructs (like implicit casts or untyped `NULL`s) as `unsupported`.
- `Postgres.lean` — the `Postgres` dialect's `FrontEnd` glue: wire type names, JSON literal decoding/rendering, and operator overload resolution.
- `Bound.lean` — the one resource bound (`SPEC.md` §9.3): the largest intermediate row count of a typed plan, used by the query guard and by falsification's comparison skip.
- `Falsify/` — rule falsification (`SPEC.md` §9.4):
  - `Check.lean` — probes (`Probe.ofRule` at every node, `Probe.ofRuleOn` on built inputs, `Probe.ofLaw` and `Probe.ofPredicateLaw` for laws with no rule), using `Sqlemma.Guarantee` directly, outcomes and bag comparison, and the checker `falsify`, which compares each probe's rewrites with every node of a query's plan under `exec` and returns a report keyed by `(probe, guarantee)`.
  - `Inputs.lean` — the left-hand sides built from each corpus node (stacked filters, filters over joins, unions and projections, outer projections, conjoined join conditions, ...) and from each `filter` and `join` predicate.
  - `Registry.lean` — one `RuleEntry` per unified rule (identifier, rule returning `Option (Plan × Guarantee)`, input builders), from which its probes are derived, and the laws with no rule (including `filter_partition_equiv`); `probes` is the list `sqlemma-run` runs, and `Tests/RegistrySound.lean` proves every probe in `probes` satisfies its emitted `Guarantee` against `eval`.
- `Protocol.lean` — the wire protocol: `Request` and `Response`, request decoding (`parseRequest`), every response's JSON, and the protocol version (`protocolVersion`, answered to `{"op":"hello"}`); `{"op":"probeNames"}` lists the registry's probe names, and a `falsify` request's `probes` selects some of them.
- `Handler.lean` — the runner's state and its step: in-memory tables (`CREATE TABLE`, `INSERT`, `DROP TABLE`, `reset`), queries under the intermediate-row limit (`--max-rows`, default 2,000,000) via `execQ`, `falsify` requests dispatched to the checker with the probe list it is given, or only the probes the request names (`selectProbes`: an unknown name is a `fail`), and `handleLine`, which decodes a line, steps and encodes the response.
- `Main.lean` — CLI entry point for `sqlemma-run`; reads one JSON request per line, runs `handleLine` with the registry's probes, and writes one JSON response per line.
