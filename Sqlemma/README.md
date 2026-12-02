# `Sqlemma/`

The core Lean 4 library of `sqlemma`.

This directory holds the SQL query representation, dialect definitions, static analyses, executable evaluator, trusted formal SQL semantics, evaluator agreement proofs, executable rewrite rules, and machine-checked rewrite laws (see [`SPEC.md`](../SPEC.md)).

## Subfolders

- [`Core/`](Core/README.md) — dialect-independent building blocks: the `Dialect` interface, typed contexts/column references, the SQL plan IR (`Expr`, `Plan`, `Query`), renaming/substitution, the executable evaluator (`exec`), `LawfulDialect`, the trusted SQL semantics (`eval`), and evaluator agreement/totality (`ExecSound`).
- [`Dialects/`](Dialects/README.md) — concrete SQL engine models implementing `Dialect` and their `LawfulDialect` proofs (currently PostgreSQL).
- [`Analyses/`](Analyses/README.md) — computable static analyses over `Expr`/`Plan` (`Static`) and their semantic soundness proofs (`Sound`).
- [`Rewrite/`](Rewrite/README.md) — computable, dialect-polymorphic rewrite rule definitions (`Rule`, `Filter`, `Join`, `Boolean`).
- [`Laws/`](Laws/README.md) — machine-checked semantic lemmas and soundness proofs for the rewrite rules (`Congruence`, `Outcomes`, `Eval`, `Filter`, `Join`, `Boolean`, `Rule`).

## Layering rule

Modules in the **compute layer** (`SqlemmaRuntime` in [`lakefile.lean`](../lakefile.lean)) do not import Mathlib and avoid non-computable or unsafe Lean features (`sorry`, `partial`, `unsafe`, `panic!`), so they compile to ordinary executable code. Proof modules (`SqlemmaProofs`: `Core/Lawful.lean`, `Core/Semantics.lean`, `Core/ExecSound.lean`, `Dialects/PostgresLawful.lean`, `Analyses/Sound.lean`, `Laws/*`) sit alongside them in a separate library and may import targeted Mathlib modules.
