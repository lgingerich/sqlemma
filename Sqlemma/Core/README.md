# `Sqlemma/Core/`

Dialect-independent foundations of `sqlemma` (`SPEC.md` §4–§6). Everything here is polymorphic over any SQL `Dialect`.

## Compute layer (`SqlemmaRuntime`, Mathlib-free)

- `Dialect.lean` — defines the `Dialect` interface (types, values, grouping keys, ordering, SQL `=`, scalar operators) along with typed heterogeneous lists (`HList`), positional `Schema`s, `Row`s, row keys, and Kleene three-valued logic helpers with their algebra (`kleeneAnd_comm`, `kleeneAnd_assoc`, `not_kleeneAnd`, `kleeneAnd_eq_some_true_iff`, ...).
- `Ctx.lean` — defines scopes (`Ctx`), typed column pointers (`Col`, `Var`, `RelVar` using de Bruijn indices so out-of-scope or mistyped column lookups cannot compile), runtime `Valuation`s, and variable renamings (`Ren`, `PRen`); columns at the same position (`Col.ty_eq_of_sameAs`, `Col.eq_of_sameAs`, `Cols.eq_of_sameAs`).
- `Plan.lean` — defines the typed SQL intermediate representation: scalar expressions (`Expr`), relational operators (`Plan`: `scan`, `values`, `filter`, `project`, `distinct`, inner `join`, `union`), top-level `Query` (`ORDER BY`, `LIMIT`, `OFFSET`, output selection), and pure row-ordering/slicing helpers (`SortKey.cmpVal`, `cmpRows`, `sliceRows`).
- `Subst.lean` — defines renaming (`rename`), expression substitution (`subst`), and scope strengthening (`strengthen`), together with proved identity and composition theorems used when rewriting plans, and the column-list bridges `Exprs.ofCols_of_asCols` and `Exprs.ofCols_subst_ofExprs`.
- `Exec.lean` — the computable, deterministic SQL evaluator (`execE`, `exec`, `execQ`) implementing three-valued Kleene logic (`TRUE` / `FALSE` / `NULL`), strict error propagation, and stable sorting.

## Proof layer (`SqlemmaProofs`)

- `Lawful.lean` — defines `LawfulDialect D` (the Core semantic obligations on `ofBool`/`toBool`, `cmp`, `opStrict`, `opErrorFree`, `eqIsKeyEq`, `keyIsId`) and derived preorder lemmas (`cmp_refl`, `cmp_le_total`). **Trusted specification.**
- `Semantics.lean` — defines the trusted bag + choice + error SQL semantics (`Model`, `Bag`, `Outcomes`, `evalE`, `evalEs`, `eval`, `evalRows`, `evalQ`), staged `Constraint`/`Satisfies`, and the three nested rewrite relations (`Guarantee`, `Outcomes.Rel`, `Rel`/`Equiv`/`Refines`/`RefinesRemoveErr` on `Plan`, `Expr`, `Exprs`, `Rows`, `Query`). **Trusted specification.**
- `Truth.lean` — `truthOf` and `ofTruth` are inverse in a lawful dialect (`truthOf_ofTruth`, `ofTruth_truthOf`, `truthOf_ofBool`).
- `Outcomes.lean` — the algebra of the outcome-set combinators `Outcomes.map`, `bind` and `both`: which outcomes a combination has (`Outcomes.error_not_mem_bind`, `Outcomes.ok_mem_both`, ...), identities, distribution and nonemptiness (`Outcomes.map_bind`, `Outcomes.both_comm`, `Outcomes.both_const`, ...), at most one outcome (`Outcomes.subsingleton_bind`), and `Outcomes.Rel g` as a nested preorder preserved by each combinator (`Outcomes.Rel.refl`/`trans`/`of_equiv`/`to_removeErr`/`map`/`bind`/`both`, `Outcomes.Rel.both_assoc`), with both forms of a conditional law from one proof (`Outcomes.Rel.of_eq_of_err`).
- `Bag.lean` — the algebra of `evalBagMap` and `evalBagFilter`: independence of the list a bag is presented as (`evalBagMap_ofList`, `evalBagFilter_ofList`), `Outcomes.Rel` through them (`Outcomes.Rel.evalBagMap`, `Outcomes.Rel.evalBagFilter`), which rows a result holds and when it fails (`mem_of_ok_mem_evalBagFilter`, `error_not_mem_evalBagMap`, ...), identities (`evalBagMap_pure`, `evalBagFilter_map`, `evalBagFilter_and`, `evalBagFilter_add`), and deterministic predicates and functions (`evalBagFilter_singleton`, `evalBagFilter_bind_filter_rel`, `evalBagMap_singleton`).
- `ExecSound.lean` — proves agreement between `exec`/`execQ` and `eval`/`evalQ` (`exec_mem_eval`, `execQ_mem_evalQ`), and totality (`eval_nonempty`, `evalE_nonempty`, `evalQ_nonempty`).
