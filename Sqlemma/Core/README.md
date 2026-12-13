# `Sqlemma/Core/`

Dialect-independent foundations of `sqlemma` (`SPEC.md` §4–§6). Every definition and proof here is polymorphic over an arbitrary `Dialect` / `LawfulDialect`.

- **Compute layer** ([`SqlemmaRuntime.lean`](../../SqlemmaRuntime.lean), Mathlib-free): the `Dialect` interface, typed de Bruijn contexts and column pointers, the typed SQL IR (`Expr`, `Plan`, `Query`), IR decidable equality, schema constraints, `Guarantee`, renaming/substitution, and the deterministic evaluator (`exec`).
- **Proof layer** ([`SqlemmaProofs.lean`](../../SqlemmaProofs.lean)): the trusted specification (`Lawful.lean`, `Semantics.lean`), Kleene truth-value bridges, outcome-set and bag/join combinator algebras, and evaluator agreement/totality (`ExecSound.lean`).

See [`SPEC.md`](../../SPEC.md) §11 for the full module layout.
