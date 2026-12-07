# sqlemma

sqlemma ("sequel lemma") — verified SQL relational algebra laws and a single-pass query normalizer in Lean 4.

sqlemma is a library of proved properties of SQL operations: which filters can be split, which joins can swap sides, when two queries return the same rows. You use a property like that to rearrange a query, or to check that two queries mean the same thing, and keep the answer — duplicate rows, `NULL`s, and failing expressions included. A query optimizer is one program that does this, when it rewrites a query so it costs less to run. Each proof sits on a formal description of SQL, checked by running real SQL test suites through an evaluator.

A plan is a Lean type indexed by the bindings in scope and the types of its output columns, so a plan that refers to a missing column or mixes up types does not type-check. Each rewrite is an ordinary function from a plan to a rewritten plan and the guarantee it certifies, together with a proof that the result satisfies that guarantee on every database — whether full equivalence or a stated, weaker relation when the rule only removes errors or narrows an implementation-defined choice.

The design (the plan language, the semantics, what is proved, and what is only trusted) is in [`SPEC.md`](SPEC.md). For an exploratory sketch of how a query engine optimizer could eventually integrate with sqlemma (as a verified rewrite/move generator or via translation validation), see [`docs/optimizer-integration-sketch.md`](docs/optimizer-integration-sketch.md).

## Where the project is

Milestones 1 (Core) and 2 (Extended) are complete: the typed plan language (including `LEFT`/`FULL` outer joins, `UNION`/`INTERSECT`/`EXCEPT` in both `ALL` and `DISTINCT` forms, `aggregate`, and inner `limit`), executable evaluator, conformance harness, `sqltest` SQL:2016 feature coverage report, trusted SQL semantics (`Core/Semantics.lean`), schema constraints (`Core/Constraint.lean` and `M ⊨ C`), dialect lawfulness (`LawfulDialect Postgres` with 32-bit `int4`, 64-bit `int`, `real`, casts, and `count`/`sum`/`avg`/`min`/`max`), agreement and totality proofs (`Core/ExecSound.lean`), full congruence (`Laws/Congruence.lean`), verified static analyses (`errorFree`, `notNull`/`notNullWith`, `nullRejects`, `respectsKeys`, `deterministic`, `atMostOneRow`, `uniqueKeys`, `funcDeps`), and the rewrite rules and law-only probes (`Rewrite/`, `Laws/`; 77 rule entries and 14 law-only probes in the registry today, M3's included) are all in place, mechanically proved sound (`Tests/RegistrySound.lean`), and falsified over the conformance corpus (`SPEC.md` §9.4). Milestone 3 (subqueries and decorrelation) is under way: `IN (list)` and the subquery expressions `scalar` and `quant` (`EXISTS`, `IN (SELECT …)`, `NOT IN`, `op ANY`/`ALL`, scalar subqueries; correlated names resolve outward) are in, with trusted semantics, agreement, congruence and analyses (M3.1); so are the join kinds `semi`, `anti`, `antiNA`, `mark`, `mark2` and `single`, the dependent join `depJoin`, and the relation binders `letRel` and `relRef` that decorrelation will produce, with the same (M3.2); and the first decorrelation rules, proved sound: a filter on a quantified subquery to a `semi` or `antiNA` dependent join, any other subquery in a strict position to a `mark` or `single` dependent join, an uncorrelated dependent join to a `join`, `single` to `left` and `antiNA` to `anti`, which take `NOT IN (SELECT …)` to an `antiNA` join, proved equivalent (M3.3). M3.4 pushes a dependent join through a filter and a column projection, and an `inner` one through a computing projection, a join with one uncorrelated input and a one-row `VALUES`, rewrites it to its domain form (the left input bound with `letRel` and deduplicated), and, over a unique left input, rewrites a scalar aggregate to a grouped aggregate left-joined back, with each aggregate's value on no rows (the count bug), distributes the dependent join over the six set operations (the left input also deterministic) and lifts a `DISTINCT` above it; the atomic `decorrelate` applies all of these anywhere in a plan, certifies `Equiv` or returns `none`, and takes both `SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k = l.k)` and `SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k EXCEPT SELECT 10)` to plans with no subquery and no dependent join, proved equivalent. M3's steps are done but for one exit check: `falsify --full` over the whole corpus has not completed (the last run was stopped after 3 of 622 files; the smoke set falsifies with 0 violations), so M3 is not closed. The rules have ceilings, listed in `SPEC.md` §8.2 and §12: `decorrelate` reaches a correlated subquery only through the shapes it has a push for, and one it cannot finish leaves the plan unchanged (`none`), so some correlated queries stay correlated. The verified normalizer (M4) is the next milestone.

The dialect is `Postgres`: PostgreSQL, parsed with the `sqlparser` crate's `PostgreSqlDialect`. These counts are from the PostgreSQL-applicable records of the SQLite [sqllogictest](https://www.sqlite.org/sqllogictest/doc/trunk/about.wiki) corpus:

| result | smoke (19 files) | full (622 files) | meaning |
|---|---:|---:|---|
| pass | 88,482 | 5,299,149 | the evaluator matches the expected result |
| unsupported | 2,780 | 373,740 | the query uses SQL this stage does not cover |
| resource limit | 0 | 2,020 | exceeds the evaluator's row guard |
| excluded | 1 | 271 | documented exclusion in `conformance/exclusions.toml` |
| other engine | 26,385 | 1,745,458 | skipped by `skipif postgresql` or `onlyif <other>` |
| fail | 0 | 0 | a wrong answer |

`cargo run --release -- check` runs the smoke set; `--full` runs all 622 files. `cargo run --release -- falsify` checks every registered rule and law probe at every node of the smoke set's queries; a full falsification takes many hours, so it is run in resumable slices: repeat `cargo run --release -- falsify --full --jobs 2 --time-budget 30m` until it exits `0` (done, nothing found) or `1` (a finding); it exits `3` while unfinished, and keeps its results in `conformance/target/falsify/full.jsonl`. `--probes 'decorrelate*'` restricts a run to some probes (`SPEC.md` §9.4). `cargo run --release -- sqltest` reports SQL:2016 standard-feature coverage on `testdata/sqltest` (57 full, 13 partial of 134 features; 382/743 cases accepted, 0 fail). `cargo run --release -- tpc` reports how many TPC-H and TPC-DS queries (`testdata/lingo-db`) the front end represents, over empty tables: none yet (TPC-H 0/22, TPC-DS 0/103 query files, 0 fail), because 30 of the 32 tables use `CHAR(n)` or `DECIMAL` columns, which the dialect does not have, and the next reason is `WITH` (35 queries).

## Build

Needs the Lean version in `lean-toolchain` (4.36) and a Rust toolchain for the harness. On a fresh clone, fetch prebuilt Mathlib oleans before building so Mathlib is never compiled from source:

```bash
lake exe cache get
lake build --wfail
lake test

cd conformance
cargo run --release -- check
```

`lake build --wfail` builds the compute layer (`SqlemmaRuntime`, Mathlib-free), the proof layer (`SqlemmaProofs`), and the runner (`sqlemma-run`). The umbrella files `SqlemmaRuntime.lean` and `SqlemmaProofs.lean` are the lists of each layer's modules; a new module under `Sqlemma/` goes into exactly one of them. `lake test` runs the `#guard` tests, checks that every `Sqlemma` declaration uses only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`), proves that every falsification probe in the registry satisfies its guarantee (`Tests.RegistrySound`), scans the sources (layers and imports, proof escape hatches, and metaprograms), and replays every `Sqlemma` module and `Tests.RegistrySound` through Lean's external kernel checker (`leanchecker`). `cargo run --release -- check` runs the smoke set of SQL tests against the committed per-file baseline.
