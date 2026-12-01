# `Sqlemma/Core/`

Dialect-independent foundations of `sqlemma` (`SPEC.md` §4–§6). Everything here is polymorphic over any SQL `Dialect`.

## Compute layer (`SqlemmaRuntime`, Mathlib-free)

- `Dialect.lean` — defines the `Dialect` interface (types, values, grouping keys, ordering, SQL `=`, scalar operators) along with typed heterogeneous lists (`HList`), positional `Schema`s, `Row`s, row keys, and Kleene three-valued logic helpers.
- `Ctx.lean` — defines scopes (`Ctx`), typed column pointers (`Col`, `Var`, `RelVar` using de Bruijn indices so out-of-scope or mistyped column lookups cannot compile), runtime `Valuation`s, and variable renamings (`Ren`, `PRen`).
- `Plan.lean` — defines the typed SQL intermediate representation: scalar expressions (`Expr`), relational operators (`Plan`: `scan`, `values`, `filter`, `project`, `distinct`, inner `join`, `union`), top-level `Query` (`ORDER BY`, `LIMIT`, `OFFSET`, output selection), and pure row-ordering/slicing helpers (`SortKey.cmpVal`, `cmpRows`, `sliceRows`).
- `Subst.lean` — defines renaming (`rename`), expression substitution (`subst`), and scope strengthening (`strengthen`), together with proved identity and composition theorems used when rewriting plans.
- `Exec.lean` — the computable, deterministic SQL evaluator (`execE`, `exec`, `execQ`) implementing three-valued Kleene logic (`TRUE` / `FALSE` / `NULL`), strict error propagation, and stable sorting.

## Proof layer (`SqlemmaProofs`)

- `Lawful.lean` — defines `LawfulDialect D` (the Core semantic obligations on `ofBool`/`toBool`, `cmp`, `opStrict`, `opErrorFree`, `eqIsKeyEq`, `keyIsId`) and derived preorder lemmas (`cmp_refl`, `cmp_le_total`). **Trusted specification.**
- `Semantics.lean` — defines the trusted bag + choice + error SQL semantics (`Model`, `Bag`, `Outcomes`, `evalE`, `evalEs`, `eval`, `evalRows`, `evalQ`), staged `Constraint`/`Satisfies`, and the three nested rewrite relations (`Guarantee`, `Outcomes.Rel`, `Rel`/`Equiv`/`Refines`/`RefinesRemoveErr` on `Plan`, `Expr`, `Exprs`, `Rows`, `Query`). **Trusted specification.**
- `ExecSound.lean` — proves bag-lifting permutation invariance (`evalBagMap_ofList`, `evalBagFilter_ofList`), agreement between `exec`/`execQ` and `eval`/`evalQ` (`exec_mem_eval`, `execQ_mem_evalQ`), and totality (`eval_nonempty`, `evalE_nonempty`, `evalQ_nonempty`).
