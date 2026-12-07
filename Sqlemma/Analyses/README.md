# `Sqlemma/Analyses/`

Static analyses over SQL expressions and plans and their soundness proofs against the trusted semantics (`SPEC.md` §7, §11).

## Files

- `Static.lean` (`SqlemmaRuntime`, Mathlib-free) — the computable analyses: `errorFree` on expressions, expression lists and plans, and `Exprs.errorFreeExcept` for the expressions a projection drops; `Plan.notNull` and `Plan.notNullCols`; `Expr.nullRejects`; `respectsKeys` on expressions and expression lists; and `deterministic` on expressions, expression lists and plans (a subquery is `false` under `scalar .anyRow`). `Plan.notNull` and `Expr.nullRejects` are read off `Expr.truthSet`, an abstract interpretation over `TruthSet` (which of `NULL`, `TRUE`, `FALSE` a value may be).
- `Property.lean` (`SqlemmaProofs`) — every semantic property a law takes as a hypothesis or an analysis establishes, as definitions over `eval`: `Expr.ErrorFree`, `Exprs.ErrorFree`, `Plan.ErrorFree`; `Expr.Deterministic`, `Exprs.Deterministic`, `Plan.Deterministic`; `Expr.NotNull`, `Plan.NotNull`, `Expr.NullRejects`; `Valuation.KeyEq` (with `Valuation.KeyEq.refl`), `Outcomes.AgreeUpTo`, `Expr.RespectsKeys`, `Exprs.RespectsKeys`. The file to read when auditing a law's side conditions.
- `ErrorFreeSound.lean` (`SqlemmaProofs`) — soundness of `errorFree` (`Expr.errorFree_sound`, `Exprs.errorFree_sound`, `Plan.errorFree_sound`) and of `Exprs.errorFreeExcept` (`Exprs.errorFreeExcept_sound`).
- `NullSound.lean` (`SqlemmaProofs`) — soundness of the truth-set interpretation, and from it of `Expr.notNull` (`evalE_notNull`, `Expr.notNull_sound`), `Expr.nullRejects` (`Expr.nullRejects_sound`) and `Plan.notNull` (`Plan.notNull_sound`).
- `KeysSound.lean` (`SqlemmaProofs`) — soundness of `respectsKeys` (`Expr.respectsKeys_sound`, `Exprs.respectsKeys_sound`) on key-equal valuations (`Valuation.KeyEq.lookup`), and soundness of the `deterministic` analysis (`evalE_subsingleton_of_deterministic`, `eval_subsingleton_of_deterministic`, `Expr.deterministic_sound`, `Exprs.deterministic_sound`, `Plan.deterministic_sound`).

## Reading an answer

Every analysis is sound and conservative: `true` is a guarantee, `false` means "not shown". Each docstring in `Static.lean` says what its analysis gives up and how that could be recovered. Laws take the semantic property (`Property.lean`) as a hypothesis; rules check the computable analysis.
