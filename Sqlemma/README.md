# `Sqlemma/`

The core Lean 4 library of `sqlemma`.

This directory holds the SQL query representation, dialect definitions, and executable evaluator — and, in later steps of Milestone 1+, the formal SQL semantics, static analyses, and machine-checked rewrite laws (see [`SPEC.md`](../SPEC.md)).

## Subfolders

- [`Core/`](Core/README.md) — dialect-independent building blocks: the `Dialect` interface, typed contexts/column references, the SQL plan IR (`Expr`, `Plan`, `Query`), renaming/substitution, and the executable evaluator (`exec`).
- [`Dialects/`](Dialects/README.md) — concrete SQL engine models implementing `Dialect` (currently PostgreSQL).

## Layering rule

Modules in the **compute layer** (`SqlemmaRuntime` in [`lakefile.lean`](../lakefile.lean)) do not import Mathlib and avoid non-computable or unsafe Lean features (`sorry`, `partial`, `unsafe`, `panic!`), so they compile to ordinary executable code. Future proof modules (`Semantics.lean`, `Laws/`, etc.) will sit alongside them in a separate proof library.
