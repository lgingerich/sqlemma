# `Sqlemma/Laws/`

Machine-checked semantic properties and SQL rewrite laws proved against the trusted semantics in [`Core/Semantics.lean`](../Core/Semantics.lean) (`SPEC.md` §6.5, §11). Every module here belongs to `SqlemmaProofs` and is polymorphic over `Dialect` / `LawfulDialect`.

## Files

- `Congruence.lean` — proves reflexivity, transitivity, symmetry (for `Equiv`), the nesting hierarchy (`Equiv → Refines → RefinesRemoveErr`), and congruence for every Core constructor of `Expr`, `Exprs`, `Rows`, `Plan`, and `Query`, polymorphically over `g : Guarantee`.
