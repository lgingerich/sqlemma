# `Sqlemma/Laws/`

Machine-checked semantic properties and SQL rewrite laws proved against the trusted semantics in [`Core/Semantics.lean`](../Core/Semantics.lean) (`SPEC.md` §6.5, §11). Every module here belongs to `SqlemmaProofs` and is polymorphic over `Dialect` / `LawfulDialect`.

## Files

- `Congruence.lean` — proves reflexivity, transitivity, symmetry (for `Equiv`), the nesting hierarchy (`Equiv → Refines → RefinesRemoveErr`), and congruence for every Core constructor of `Expr`, `Exprs`, `Rows`, `Plan`, and `Query`, polymorphically over `g : Guarantee`.
- `Eval.lean` — semantic infrastructure shared by rewrite proofs: determinism (`Expr.Deterministic`, `Expr.deterministic_core`), expression evaluation under renaming (`evalE_rename`, `evalE_renameOpt`, `evalEs_rename`), `Row.select`/`Row.split` projection lemmas, and `evalBagMap`/`evalBagFilter` algebraic identities.
- `Filter.lean` — algebraic filter laws (`filter_split_refines`, `filter_split_equiv`, `filter_merge`) and soundness proofs for `filterSplit`, `filterSplitEquiv`, and `filterMerge`.
- `Boolean.lean` — the Boolean, `CASE` and `COALESCE` laws (`Expr.and_comm`, `Expr.not_and`, `Expr.and_false_equiv` / `Expr.and_false`, `Expr.ite_lit`, `Expr.coalesce_of_notNull`, `Expr.isNull_of_notNull`, ...), the semantic property `Expr.NotNull`, and soundness of every rule of `Rewrite/Boolean.lean`.
- `Rule.lean` — soundness of the expression-rule lift (`Expr.rewriteFirst_sound`, `Exprs.rewriteFirst_sound`, `Rows.rewriteFirst_sound`, `Plan.rewriteExpr_sound`), generic in the relation, by congruence.
- `Join.lean` — algebraic inner-join laws (`join_comm`, `join_assoc_right_refines`, `join_assoc_right_equiv`, `join_assoc_left_refines`, `join_assoc_left_equiv`) and soundness proofs for `joinComm`, `joinAssocRight`, `joinAssocRightEquiv`, `joinAssocLeft`, and `joinAssocLeftEquiv`.
