# `Sqlemma/`

The core Lean 4 library of `sqlemma`.

This directory holds the SQL query representation, dialect definitions, static analyses, executable evaluator, trusted formal SQL semantics, evaluator agreement proofs, executable rewrite rules, and machine-checked rewrite laws (see [`SPEC.md`](../SPEC.md)).

## Subfolders

- [`Core/`](Core/README.md) — dialect-independent building blocks: the `Dialect` interface, typed contexts/column references, the SQL plan IR (`Expr`, `Plan`, `Query`), `Guarantee`, renaming/substitution, the executable evaluator (`exec`), `LawfulDialect`, the trusted SQL semantics (`eval`), the algebra of outcome sets and bag combinators (`Outcomes`, `OutcomesRel`, `Bag`, `BagFilter`), truth values in a lawful dialect (`Truth`), and evaluator agreement/totality (`ExecSound`).
- [`Dialects/`](Dialects/README.md) — concrete SQL engine models implementing `Dialect` and their `LawfulDialect` proofs (currently PostgreSQL).
- [`Analyses/`](Analyses/README.md) — computable static analyses over `Expr`/`Plan` (`Static`), the semantic properties they establish (`Property`), and their soundness proofs (`ErrorFreeSound`, `NullSound`, `KeysSound`).
- [`Rewrite/`](Rewrite/README.md) — computable, dialect-polymorphic rewrite rule definitions (`Rule`, `Filter`, `Join`, `Boolean`, `Project`, `Union`, `Distinct`).
- [`Laws/`](Laws/README.md) — machine-checked semantic lemmas and soundness proofs for the rewrite rules (`Congruence`, `Eval`, `Subst`, `Rule`, `Boolean`, `Filter`, `FilterPush`, `FilterPartition`, `Join`, `JoinAssoc`, `Project`, `Union`, `Distinct`).

## Layering rule

Each module's layer is the umbrella that imports it: [`SqlemmaRuntime.lean`](../SqlemmaRuntime.lean) for the **compute layer**, [`SqlemmaProofs.lean`](../SqlemmaProofs.lean) for the proof layer. A new file goes into exactly one of them; `lake test` fails otherwise. Compute modules import only core and other compute modules, so no Mathlib and no proof module, and avoid non-computable or unsafe Lean features (`sorry`, `partial`, `unsafe`, `panic!` and the other panicking `!` accessors), so they compile to ordinary executable code. Proof modules (`Core/Lawful.lean`, `Core/Semantics.lean`, `Core/Truth.lean`, `Core/Outcomes.lean`, `Core/OutcomesRel.lean`, `Core/Bag.lean`, `Core/BagFilter.lean`, `Core/ExecSound.lean`, `Dialects/PostgresLawful.lean`, `Analyses/Property.lean`, `Analyses/*Sound.lean`, `Laws/*` today) may import targeted Mathlib modules.
