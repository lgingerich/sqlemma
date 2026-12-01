# `Sqlemma/`

The core Lean 4 library of `sqlemma`.

This directory holds the SQL query representation, dialect definitions, executable evaluator, trusted formal SQL semantics, evaluator agreement proofs, and machine-checked rewrite laws (see [`SPEC.md`](../SPEC.md)).

## Subfolders

- [`Core/`](Core/README.md) — dialect-independent building blocks: the `Dialect` interface, typed contexts/column references, the SQL plan IR (`Expr`, `Plan`, `Query`), renaming/substitution, the executable evaluator (`exec`), `LawfulDialect`, the trusted SQL semantics (`eval`), and evaluator agreement/totality (`ExecSound`).
- [`Dialects/`](Dialects/README.md) — concrete SQL engine models implementing `Dialect` and their `LawfulDialect` proofs (currently PostgreSQL).
- [`Laws/`](Laws/README.md) — machine-checked algebraic and relational laws proved against the trusted semantics (`Congruence`, and forthcoming M1 rewrite laws).

## Layering rule

Modules in the **compute layer** (`SqlemmaRuntime` in [`lakefile.lean`](../lakefile.lean)) do not import Mathlib and avoid non-computable or unsafe Lean features (`sorry`, `partial`, `unsafe`, `panic!`), so they compile to ordinary executable code. Proof modules (`SqlemmaProofs`: `Core/Lawful.lean`, `Core/Semantics.lean`, `Core/ExecSound.lean`, `Dialects/PostgresLawful.lean`, `Laws/*`) sit alongside them in a separate library and may import targeted Mathlib modules.
