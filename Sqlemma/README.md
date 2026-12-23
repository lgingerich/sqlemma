# `Sqlemma/`

The core Lean 4 library of `sqlemma`: SQL query IR, concrete dialects, static analyses, executable evaluator, trusted formal SQL semantics, machine-checked rewrite rules and laws, rule catalog, and multi-phase normalizer.

## Subfolders

- [`Core/`](Core/README.md) — dialect-independent IR, executable evaluator, trusted SQL semantics, and semantic combinators.
- [`Dialects/`](Dialects/README.md) — concrete `Dialect` instances (`Postgres`, `DataFusion`), shared dialect helpers, and `LawfulDialect` proofs.
- [`Analyses/`](Analyses/README.md) — computable static analyses, semantic properties, and soundness proofs.
- [`Rewrite/`](Rewrite/README.md) — computable, dialect-polymorphic rewrite rules (`SqlemmaRuntime`).
- [`Laws/`](Laws/README.md) — machine-checked rewrite laws and rule soundness proofs (`SqlemmaProofs`).
- `Catalog.lean` / `CatalogSound.lean`, `Normalize.lean` / `NormalizeSound.lean`, and `EquivSearch.lean` / `EquivSearchSound.lean` — verified rule catalog, trace verification, multi-phase normalizer, and bidirectional equivalence checker.

## Module inventory & layering

The authoritative module list and layer assignment live in [`SqlemmaRuntime.lean`](../SqlemmaRuntime.lean) (compute layer, Mathlib-free), [`SqlemmaProofs.lean`](../SqlemmaProofs.lean) (proof layer), and [`SPEC.md`](../SPEC.md) §11. Every `.lean` file under `Sqlemma/` must belong to exactly one umbrella; `lake test` enforces this mechanically.
