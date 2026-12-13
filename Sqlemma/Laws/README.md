# `Sqlemma/Laws/`

Machine-checked semantic lemmas, SQL rewrite laws, and rule soundness proofs against [`Core/Semantics.lean`](../Core/Semantics.lean) (`SPEC.md` §6.5, §11). Every module here belongs to [`SqlemmaProofs.lean`](../../SqlemmaProofs.lean) and is polymorphic over `Dialect` / `LawfulDialect`.

Conditional laws that hold at `Equiv` under a side condition and `RefinesRemoveErr` without it are proved once via a relation-generic helper (`Outcomes.Rel.of_eq_of_err`), and every rule in `Rewrite/` has a `_sound` theorem of the uniform shape `r p = some (q, g) → Rel g C p q` (or `RelE g C e e'`).

See [`SPEC.md`](../../SPEC.md) §11 and [`SqlemmaProofs.lean`](../../SqlemmaProofs.lean) for the full list of law modules.
