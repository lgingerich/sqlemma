# `Sqlemma/Rewrite/`

Computable, dialect-polymorphic SQL rewrite rules (`SPEC.md` §7, §8.1, §11). Every module here belongs to `SqlemmaRuntime` (Mathlib-free) and compiles to ordinary executable code. Soundness proofs live in [`../Laws/`](../Laws/README.md).

Each rule returns `Option (Plan D Γ s × Guarantee)` (or `Option (Expr D Γ t × Guarantee)`): the rewritten plan or expression paired with the strongest `Guarantee` (`Core/Guarantee.lean`) it certifies on that input.

## Files

- `Rule.lean` — the `Rule` type alias (`Plan D Γ s → Option (Plan D Γ s × Guarantee)`), the `ExprRule` alias (`Expr D Γ t → Option (Expr D Γ t × Guarantee)`), `Expr.rewriteFirst` (first pre-order position where an expression rule fires) and `Plan.rewriteExpr`, which lifts an expression rule to a plan rule on a node's own expressions while propagating its certified `Guarantee`; and the literal recognisers rules of several families match on (`Expr.boolLit?`, `Expr.isNullLit`, `Expr.isRejectLit`).
- `Filter.lean` — filter rewrite rules: `filterSplit`, `filterMerge`, `filterComm`, `filterTrue`, `filterFalse`, `filterPushUnion`, `filterPushDistinct`, `filterPushProject`, `filterIntoJoin`, `filterPushJoinLeft`, and `filterPushJoinRight`. The ternary partition has a law but no rule (`SPEC.md` §8.1).
- `Join.lean` — inner-join rewrite rules: `joinComm`, `joinAssocRight`, `joinAssocLeft`, and condition simplification: `joinFalse`, `joinCondSplit`. Boolean simplification of a condition is any rule of `Boolean.lean` through `Plan.rewriteExpr`.
- `Union.lean` — `UNION ALL` rewrite rules: `unionComm`, `unionAssoc`, `unionEmpty`. None matches `UNION` without `ALL` (`SPEC.md` §2).
- `Distinct.lean` — `DISTINCT` rewrite rules: `distinctIdem`, `distinctValues` (over a `values` of zero rows or one row).
- `Project.lean` — projection rewrite rules: `projectId`, `projectFuse`, `projectPrune` (which checks `Exprs.errorFreeExcept`, an analysis in `Analyses/Static.lean`), `projectPushUnion`.
- `Boolean.lean` — expression rules for `AND`, `OR`, `NOT`, `CASE`, `COALESCE` and `IS NULL`: commutation, association, De Morgan, double negation, units and zeros, `CASE` on a literal, `COALESCE` with `NULL` or a non-`NULL` first operand, `IS NULL` of a non-`NULL` expression. Idempotence has laws but no rule until the IR has decidable equality (`SPEC.md` §8.1).
- `Subquery.lean` — subqueries to dependent joins: `filterQuantToDepJoin` (a filter on `quant` or its negation to a `semi` or `antiNA` dependent join) and `subqueryToDepJoin` (the first subquery in a strict position of a `project` or `filter`, `Expr.extractSub`, to a column computed by a `mark` or `single` dependent join, `Plan.withSubColumn`).
- `DepJoin.lean` — `depJoinToJoin` (an uncorrelated, error-free dependent join to a `join`), `singleToLeft`, `antiNAToAnti`, and `quantFilterToJoin` (`Rule.andThen` of `filterQuantToDepJoin` and `depJoinToJoin`). `Rule.lean` holds the combinators `Rule.andThen` and `Rule.atProjectInput`.
