# `Sqlemma/Rewrite/`

Computable, dialect-polymorphic SQL rewrite rules (`SPEC.md` §7, §8.1, §11). Every module here belongs to [`SqlemmaRuntime.lean`](../../SqlemmaRuntime.lean) (Mathlib-free) and compiles to ordinary executable code; soundness proofs live in [`../Laws/`](../Laws/README.md).

Each rule returns `Option (Plan D Γ s × Guarantee)` (or `Option (Expr D Γ t × Guarantee)`): the rewritten plan or expression paired with the strongest `Guarantee` (`Core/Guarantee.lean`) it certifies on that input.

See [`SPEC.md`](../../SPEC.md) §11 and [`SqlemmaRuntime.lean`](../../SqlemmaRuntime.lean) for the full list of rule modules.
