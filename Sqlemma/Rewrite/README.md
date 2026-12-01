# `Sqlemma/Rewrite/`

Computable, dialect-polymorphic SQL rewrite rules (`SPEC.md` §7, §11). Every module here belongs to `SqlemmaRuntime` (Mathlib-free) and compiles to ordinary executable code. Soundness proofs live in [`../Laws/`](../Laws/README.md).

## Files

- `Rule.lean` — the `Rule` type alias (`Plan D Γ s → Option (Plan D Γ s)`).
- `Filter.lean` — filter rewrite rules: `filterSplit`, `filterSplitEquiv`, and `filterMerge`.
- `Join.lean` — inner-join rewrite rules: `joinComm`, `joinAssocRight`, `joinAssocRightEquiv`, `joinAssocLeft`, and `joinAssocLeftEquiv`.
