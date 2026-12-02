# `Sqlemma/Dialects/`

Concrete SQL engine models implementing the [`Dialect`](../Core/Dialect.lean) interface and their [`LawfulDialect`](../Core/Lawful.lean) proofs (`SPEC.md` §5).

Dialect-specific rules — column types, overflow and division semantics, string collation, and scalar operators — live here rather than behind flags in `Core/`, so rewrite laws can be proved once for any lawful dialect.

## Files

- `Postgres.lean` — models PostgreSQL's Core (M1) subset (`SqlemmaRuntime`, Mathlib-free): 64-bit integers (`int8`/`bigint` with overflow and divide-by-zero errors), `text` (`C` collation), and `bool`, plus arithmetic, comparison, and concatenation operators.
- `PostgresLawful.lean` — proves `LawfulDialect Postgres` (`SqlemmaProofs`), and holds the non-vacuity examples of laws and analyses whose hypotheses are dialect flags (`keyIsId`, `eqIsKeyEq`), discharged at `Postgres` by `rfl`.
