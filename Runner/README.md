# `Runner/`

The Lean side of the conformance test pipeline (`SPEC.md` §9.2, §9.4), compiled into the `sqlemma-run` executable.

`sqlemma-run` is **untrusted test tooling** (no proof depends on it and it imports no Mathlib). It speaks a newline-delimited JSON protocol over stdin/stdout so the Rust harness in [`conformance/`](../conformance/README.md) can feed real SQL queries into Lean's core evaluator and rule falsification checker:

- Decodes untyped positional plans, elaborates them into typed `Sqlemma.Query` values for `Postgres`, and enforces the intermediate-row resource bound (`--max-rows`).
- Maintains per-file in-memory table state and executes queries (`execQ`) or runs the rule-falsification probe registry (`Falsify/`, mechanically proved sound in `Tests/RegistrySound.lean`).

See [`SPEC.md`](../SPEC.md) §11 and [`lakefile.lean`](../lakefile.lean) for the module list.
