# `Sqlemma/Rewrite/`

Computable, dialect-polymorphic SQL rewrite rules (`SPEC.md` §7, §11). Every module here belongs to `SqlemmaRuntime` (Mathlib-free) and compiles to ordinary executable code. Soundness proofs live in [`../Laws/`](../Laws/README.md).

## Files

- `Rule.lean` — the `Rule` type alias (`Plan D Γ s → Option (Plan D Γ s)`), the `ExprRule` alias, `Expr.rewriteFirst` (first pre-order position where an expression rule fires) and `Plan.rewriteExpr`, which lifts an expression rule to a plan rule on a node's own expressions; and the literal recognisers rules of several families match on (`Expr.boolLit?`, `Expr.isNullLit`, `Expr.isRejectLit`).
- `Filter.lean` — filter rewrite rules: `filterSplit`, `filterSplitEquiv`, `filterMerge`, `filterComm`, `filterCommEquiv`, `filterTrue`, `filterFalse`, `filterFalseEquiv`, `filterPushUnion`, `filterIntoJoin`, `filterPushJoinLeft`, `filterPushJoinLeftEquiv`, `filterPushJoinRight`, and `filterPushJoinRightEquiv`. The ternary partition has a law but no rule (`SPEC.md` §8.1).
- `Join.lean` — inner-join rewrite rules: `joinComm`, `joinAssocRight`, `joinAssocRightEquiv`, `joinAssocLeft`, `joinAssocLeftEquiv`, and condition simplification: `joinFalse`, `joinFalseEquiv`, `joinCondSplit`, `joinCondSplitEquiv`. Boolean simplification of a condition is any rule of `Boolean.lean` through `Plan.rewriteExpr`.
- `Union.lean` — `UNION ALL` rewrite rules: `unionComm`, `unionAssoc`, `unionEmpty`. None matches `UNION` without `ALL` (`SPEC.md` §2).
- `Distinct.lean` — `DISTINCT` rewrite rules: `distinctIdem`, `distinctValues` (over a `values` of zero rows or one row).
- `Project.lean` — projection rewrite rules: `projectId`, `projectFuse`, `projectFuseEquiv`, `projectPruneEquiv` (which checks `Exprs.errorFreeExcept`, an analysis in `Analyses/Static.lean`), `projectPushUnion`. Pruning at `RefinesRemoveErr` has no rule of its own: `projectFuse` makes that plan.
- `Boolean.lean` — expression rules for `AND`, `OR`, `NOT`, `CASE`, `COALESCE` and `IS NULL`: commutation, association, De Morgan, double negation, units and zeros, `CASE` on a literal, `COALESCE` with `NULL` or a non-`NULL` first operand, `IS NULL` of a non-`NULL` expression. Idempotence has laws but no rule until the IR has decidable equality (`SPEC.md` §8.1).
