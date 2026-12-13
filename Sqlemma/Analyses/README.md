# `Sqlemma/Analyses/`

Computable static analyses over SQL expressions and plans, the semantic properties they establish, and their soundness proofs against the trusted semantics (`SPEC.md` §7, §11).

- **Compute layer** ([`SqlemmaRuntime.lean`](../../SqlemmaRuntime.lean), Mathlib-free): conservative static analyses (error-freedom, non-nullness, null-rejection, key-respecting, determinism, row-cardinality, unique keys, and functional dependencies).
- **Proof layer** ([`SqlemmaProofs.lean`](../../SqlemmaProofs.lean)): the semantic property definitions in `Property.lean` (the file to read when auditing a law's hypotheses) and soundness proofs connecting each analysis to its semantic property.

Every analysis is sound and conservative: `true` is a guarantee, `false` means "not shown". See [`SPEC.md`](../../SPEC.md) §11 for the full module list.
