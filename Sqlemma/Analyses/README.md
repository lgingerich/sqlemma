# `Sqlemma/Analyses/`

Static analyses over SQL expressions and plans and their soundness proofs against the trusted semantics (`SPEC.md` §7, §11).

## Files

- `Static.lean` (`SqlemmaRuntime`, Mathlib-free) — the computable analyses: `errorFree` on expressions, expression lists and plans; `Plan.notNull` and `Plan.notNullCols`; `Expr.nullRejects`; `respectsKeys` on expressions and expression lists. `Plan.notNull` and `Expr.nullRejects` are read off `Expr.truthSet`, an abstract interpretation over `TruthSet` (which of `NULL`, `TRUE`, `FALSE` a value may be).
- `Sound.lean` (`SqlemmaProofs`) — the semantic property of each analysis (`Plan.ErrorFree`, `Plan.NotNull`, `Expr.NullRejects`, `Expr.RespectsKeys`, and the expression-level ones) and its soundness theorem against `eval` (`Plan.errorFree_sound`, `Plan.notNull_sound`, `Expr.nullRejects_sound`, `Expr.respectsKeys_sound`), plus determinism of Core expressions.

## Reading an answer

Every analysis is sound and conservative: `true` is a guarantee, `false` means "not shown". Each docstring in `Static.lean` says what its analysis gives up and how that could be recovered. Laws take the semantic property as a hypothesis; rules check the computable analysis.
