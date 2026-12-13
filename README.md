# sqlemma

sqlemma ("sequel lemma") — verified SQL relational algebra laws and a single-pass query normalizer in Lean 4.

sqlemma is a library of proved properties of SQL operations: which filters can be split, which joins can swap sides, when two queries return the same rows. You use a property like that to rearrange a query, or to check that two queries mean the same thing, and keep the answer — duplicate rows, `NULL`s, and failing expressions included. A query optimizer is one program that does this, when it rewrites a query so it costs less to run. Each proof sits on a formal description of SQL, checked by running real SQL test suites through an evaluator.

A plan is a Lean type indexed by the bindings in scope and the types of its output columns, so a plan that refers to a missing column or mixes up types does not type-check. Each rewrite is an ordinary function from a plan to a rewritten plan and the guarantee it certifies, together with a proof that the result satisfies that guarantee on every database — whether full equivalence or a stated, weaker relation when the rule only removes errors or narrows an implementation-defined choice.

The design (the plan language, the semantics, what is proved, and what is only trusted) is in [`SPEC.md`](SPEC.md). For an exploratory sketch of how a query engine optimizer could eventually integrate with sqlemma (as a verified rewrite/move generator or via translation validation), see [`docs/optimizer-integration-sketch.md`](docs/optimizer-integration-sketch.md). Verified Apache DataFusion 47.0.0 bugs discovered by `sqlemma-datafusion`'s differential and bisection suites are cataloged in [`docs/datafusion-bugs.md`](docs/datafusion-bugs.md).

## Where the project is

Milestones 1 (Core), 2 (Extended), 3 (Subqueries and decorrelation), 4 (Catalog, normalizer, and equivalence checker), 5 (PostgreSQL data types and read-query constructs), 6 (Rewrite laws for `letRel`, `window`, and `letRec`), 7 (Opaque operators & Public API), and 8 (DataFusion Dialect & Engine Adapter) are complete: the typed plan language (including `LEFT`/`FULL` outer joins, `UNION`/`INTERSECT`/`EXCEPT` in both `ALL` and `DISTINCT` forms, `aggregate`, `window`, inner `limit`, `depJoin`, `letRel`, `letRec`, `relRef`, `opaqueOp`/`opaquePlan` uninterpreted operators, and statement parameters `$1..$N`), executable evaluator, conformance harness, `sqltest` SQL:2016 feature coverage report, `tpc` TPC-H/TPC-DS coverage report, trusted SQL semantics (`Core/Semantics.lean`), schema constraints (`Core/Constraint.lean` and `M ⊨ C`), dialect lawfulness (`LawfulDialect Postgres` and `LawfulDialect DataFusion`), agreement and totality proofs (`Core/ExecSound.lean`), full congruence (`Laws/Congruence.lean`), verified static analyses (`errorFree`, `notNull`/`notNullWith`, `nullRejects`, `respectsKeys`, `deterministic`, `atMostOneRow`, `uniqueKeys`, `funcDeps`), the verified 100-rule catalog with rule groups, translation validation (`verifyTrace`), 1-step move generation (`expandAt`), five-phase guarantee-filtered normalizer, syntactic equivalence checker (`Catalog.lean`, `CatalogSound.lean`, `Normalize.lean`, `NormalizeSound.lean`), the multi-dialect `sqlemma-api` JSON-lines server (`--dialect postgres|datafusion`), the `sqlemma-client` Rust client crate, and the `sqlemma-datafusion` Apache DataFusion optimizer rule and translation validator crate are all in place, mechanically proved sound (`Tests/RegistrySound.lean`), and falsified over the conformance corpus (`SPEC.md` §9.4).

In Milestone 8, a second lawful dialect (`DataFusion` / Apache Arrow 55 / DataFusion 47 SQL semantics in `Sqlemma/Dialects/DataFusion.lean` and `Sqlemma/Dialects/DataFusionLawful.lean`) was proved lawful, demonstrating that the polymorphic IR, semantics, static analyses, 100-rule catalog, and normalizer work unchanged across genuinely different SQL engines (including IEEE-754 non-trapping float arithmetic with `opErrorFree = true`, Arrow 55 `total_cmp` float ordering/equality/grouping with `eqIsKeyEq`/`keyIsId` kept conservatively `false`, signed/unsigned fixed-width integers with wrapping `+`/`-`/`*`/unary `-` and checked `/`/`%` trapping on div-by-zero and `MIN / -1` / `MIN % -1` with `opErrorFree` kept conservatively `false`, and `decimal128`). The `Api/` layer and `sqlemma-api` executable were parameterized by `DialectCodec D` (`--dialect postgres|datafusion`) and extended with a dialect-polymorphic `exec` endpoint (8 endpoints total: `hello`, `catalog`, `normalize`, `checkEquiv`, `applyAt`, `verifyTrace`, `expand`, `exec`), `sqlemma-client` gained `Client::spawn_with_dialect` and `Client::exec`, and the `sqlemma-datafusion/` Rust crate bridges Apache DataFusion `LogicalPlan` / `Expr` bidirectionally to `sqlemma-api` (wrapping unmodeled operators and UDFs as `opaquePlan` / `opaqueOp`), providing a verified `SqlemmaOptimizerRule` (`datafusion::optimizer::OptimizerRule`), Pattern B `TranslationValidator`, and a feature-gated 3-way differential/fuzz/validator/TPC-H test suite (`fuzz` feature; `df_fuzz` CLI under `--features fuzz-cli`) comparing live DataFusion execution against Lean `DataFusion` `exec` and `SqlemmaOptimizerRule` across boundary cases, seeded fuzz queries, DataFusion's built-in optimizer, and synthetic TPC-H smoke queries.

In Milestone 7, opaque/uninterpreted operators (`Expr.opaqueOp` and `Plan.opaquePlan`, parameterized by `errorFree`, `strict`, and `deterministic` semantic flags and lossless `name`/`payload` metadata) were added across the IR, semantics, analyses, congruence, catalog, and normalizer so external engine plans pass through `sqlemma` intact while still enabling verified rewrites above, below, and across opaque nodes (such as `LEFT JOIN` → `INNER JOIN` on strict opaque predicates). Every rule in the 100-rule catalog was tagged with a `RuleGroup`, backed by verified `verifyTrace` (translation validation, `verifyTrace_sound`) and `expandAt` (1-step move generation, `expandAt_sound`). The Mathlib-free `Api/` layer and `sqlemma-api` executable expose all seven endpoints (`hello`, `catalog`, `normalize`, `checkEquiv`, `applyAt`, `verifyTrace`, `expand`) over a strict, lossless typed-IR JSON-lines protocol (`apiVersion = 1`), paired with the `sqlemma-client` Rust client crate and end-to-end integration tests.

In Milestone 6, 15 verified rewrite rules were added for the M5 query operators (`letRelId`, `letRelUnused`, `letRelInline`, `letRelAssoc`, `filterPushLetRel`, `projectPushLetRel`, `windowNil`, `windowEmpty`, `projectDropWindow`, `filterPushWindow`, `letRecUnused`, `letRecEmptyBase`, `letRecEmptyStep`, `filterPushLetRec`, `projectPushLetRec`), bringing the catalog to 100 verified rules, wired into `Normalize.lean` and the falsification registry (`lake build --wfail`, `lake test` with 9,303 declarations within standard axioms and 83 modules replayed by `leanchecker`, and smoke `falsify` with 18,530,142 comparisons checked and 0 violations).

In Milestone 5, PostgreSQL read-query coverage expanded across data types (`CHAR(n)`, `NUMERIC`/`DECIMAL`, `DATE`, `TIME`, `TIMESTAMP`, `TIMESTAMPTZ`, `INTERVAL`, `SMALLINT`, `FLOAT4`), scalar operators (`LIKE`/`NOT LIKE`, `SUBSTRING`, `EXTRACT`, `ROUND`, `UPPER`/`LOWER`, `ABS`, temporal/decimal/integer casts), statistical aggregates (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`), and query constructs (non-recursive `WITH`, `GROUPING SETS`/`ROLLUP`/`CUBE`/`GROUPING(...)`, `Plan.window` window functions, `LATERAL` derived tables via `Plan.depJoin`, statement parameters `$1..$N`, and `WITH RECURSIVE` via `Plan.letRec`), bringing TPC-H to 22/22 and TPC-DS to 103/103 representable queries (0 fail). M5's exit checks are all green (`lake build --wfail`, `lake test` with 8,710 declarations within standard axioms and 77 modules replayed by `leanchecker`, `check --full` over all 622 files, and `falsify --stratified` over 37 stratified files: 31,857,349 comparisons checked, including 139,406 for `normalize`, 0 violations).

The dialect is `Postgres`: PostgreSQL, parsed with the `sqlparser` crate's `PostgreSqlDialect`. These counts are from the PostgreSQL-applicable records of the SQLite [sqllogictest](https://www.sqlite.org/sqllogictest/doc/trunk/about.wiki) corpus:

| result | smoke (19 files) | full (622 files) | meaning |
|---|---:|---:|---|
| pass | 90,229 | 5,300,896 | the evaluator matches the expected result |
| unsupported | 1,033 | 371,993 | the query uses SQL this stage does not cover |
| resource limit | 0 | 2,020 | exceeds the evaluator's row guard |
| excluded | 1 | 271 | documented exclusion in `conformance/exclusions.toml` |
| other engine | 26,385 | 1,745,458 | skipped by `skipif postgresql` or `onlyif <other>` |
| fail | 0 | 0 | a wrong answer |

`cargo run --release -- check` runs the smoke set; `--full` runs all 622 files. `cargo run --release -- falsify` checks every registered rule and law probe at every node of the smoke set's queries; `--stratified` runs the 37-file stratified falsification corpus (`conformance/falsify.txt`, the milestone-exit check covering every query family in ~5 minutes), `--probes 'decorrelate*'` restricts a run to specific probes (for fast pre-proof falsification of candidate rules), and `--time-budget` / `--results` checkpoint and resume long runs (`SPEC.md` §9.4). `cargo run --release -- sqltest` reports SQL:2016 standard-feature coverage on `testdata/sqltest` (66 full, 16 partial of 134 features; 431/743 cases accepted, 0 fail). `cargo run --release -- tpc` reports how many TPC-H and TPC-DS queries (`testdata/lingo-db`) the front end represents, over empty tables: **TPC-H 22/22** and **TPC-DS 103/103** representable, 0 fail.

## Build

Needs the Lean version in `lean-toolchain` (4.36) and a Rust toolchain for the harness. On a fresh clone, fetch prebuilt Mathlib oleans before building so Mathlib is never compiled from source:

```bash
lake exe cache get
lake build --wfail
lake test

cd sqlemma-client
cargo test

cd ../sqlemma-datafusion
cargo test
cargo run --release --features fuzz-cli --bin df_fuzz -- --suite all --seed 1 --count 500

cd ../conformance
cargo run --release -- check
```

`lake build --wfail` builds the compute layer (`SqlemmaRuntime`, Mathlib-free), the proof layer (`SqlemmaProofs`), the public API server (`sqlemma-api`), and the conformance runner (`sqlemma-run`). The umbrella files `SqlemmaRuntime.lean` and `SqlemmaProofs.lean` are the lists of each layer's modules; a new module under `Sqlemma/` goes into exactly one of them. `lake test` runs the `#guard` tests, checks that every `Sqlemma` declaration uses only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`), proves that every falsification probe in the registry satisfies its guarantee (`Tests.RegistrySound`), scans the sources (layers and imports, proof escape hatches, and metaprograms), and replays every `Sqlemma` module and `Tests.RegistrySound` through Lean's external kernel checker (`leanchecker`). `sqlemma-client` runs end-to-end integration tests against `sqlemma-api`. `cargo run --release -- check` runs the smoke set of SQL tests against the committed per-file baseline.
