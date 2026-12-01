# `Sqlemma/Core/`

Dialect-independent foundations of `sqlemma` (`SPEC.md` §4–§6). Everything here is polymorphic over any SQL `Dialect`.

## Files

- `Dialect.lean` — defines the `Dialect` interface (types, values, grouping keys, ordering, SQL `=`, scalar operators) along with typed heterogeneous lists (`HList`), positional `Schema`s, and `Row`s.
- `Ctx.lean` — defines scopes (`Ctx`), typed column pointers (`Col`, `Var`, `RelVar` using de Bruijn indices so out-of-scope or mistyped column lookups cannot compile), runtime `Valuation`s, and variable renamings (`Ren`, `PRen`).
- `Plan.lean` — defines the typed SQL intermediate representation: scalar expressions (`Expr`), relational operators (`Plan`: `scan`, `values`, `filter`, `project`, `distinct`, inner `join`, `union`), and top-level `Query` (`ORDER BY`, `LIMIT`, `OFFSET`, output selection).
- `Subst.lean` — defines renaming (`rename`), expression substitution (`subst`), and scope strengthening (`strengthen`), together with proved identity and composition theorems used when rewriting plans.
- `Exec.lean` — the computable, deterministic SQL evaluator (`execE`, `exec`, `execQ`) implementing three-valued Kleene logic (`TRUE` / `FALSE` / `NULL`), strict error propagation, and stable sorting.
