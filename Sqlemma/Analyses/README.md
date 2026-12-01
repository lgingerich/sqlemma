# `Sqlemma/Analyses/`

Static analyses over SQL expressions and plans and their soundness proofs against the trusted semantics (`SPEC.md` §7, §11).

## Files

- `Static.lean` (`SqlemmaRuntime`, Mathlib-free) — computable static analyses (`Expr.errorFree`, `Exprs.errorFree`).
- `Sound.lean` (`SqlemmaProofs`) — soundness proofs linking static analyses to `evalE`/`evalEs` (`Expr.errorFree_sound`, `Exprs.errorFree_sound`).
