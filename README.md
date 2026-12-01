# sqlemma

sqlemma ("sequel lemma") — verified SQL relational algebra laws and a single-pass query normalizer in Lean 4.

sqlemma is a library of proved properties of SQL operations: which filters can be split, which joins can swap sides, when two queries return the same rows. You use a property like that to rearrange a query, or to check that two queries mean the same thing, and keep the answer — duplicate rows, `NULL`s, and failing expressions included. A query optimizer is one program that does this, when it rewrites a query so it costs less to run. Each proof sits on a formal description of SQL, checked by running real SQL test suites through an evaluator.

A plan is a Lean type indexed by the bindings in scope and the types of its output columns, so a plan that refers to a missing column or mixes up types does not type-check. Each rewrite is an ordinary function from a plan to a plan, together with a proof that the result means the same thing on every database — or a stated, weaker relation when the rule only removes errors or leaves an implementation-defined choice.

The design (the plan language, the semantics, what is proved, and what is only trusted) is in [`SPEC.md`](SPEC.md). For an exploratory sketch of how a query engine optimizer could eventually integrate with sqlemma (as a verified rewrite/move generator or via translation validation), see [`docs/optimizer-integration-sketch.md`](docs/optimizer-integration-sketch.md).

## Where the project is

Early in the first milestone: a typed plan language, an evaluator, and a conformance harness. The semantics and the proofs of the rewrite laws come next in that milestone. A verified normalizer is a later one.

The dialect is Generic: portable SQL, parsed with the `sqlparser` crate's `GenericDialect`. These counts are its 19-file smoke set, taken from the SQLite [sqllogictest](https://www.sqlite.org/sqllogictest/doc/trunk/about.wiki) corpus:

| result | queries | meaning |
|---|---:|---|
| pass | 21,646 | the evaluator matches the expected result |
| unsupported | 48,268 | the query uses SQL this stage does not cover |
| engine-specific | 47,809 | marked for one engine, so not compared |
| fail | 0 | a wrong answer |

`cargo run --release -- check` prints the current counts.

## Build

Needs the Lean version in `lean-toolchain` (4.36) and a Rust toolchain for the harness.

```bash
lake build --wfail
lake test

cd conformance
cargo run --release -- check
```

`lake build` checks the Lean code. `lake test` runs the `#guard` tests and scans for proof escape hatches. `cargo run -- check` runs the smoke set of SQL tests against the committed baseline.
