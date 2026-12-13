# `Sqlemma/Dialects/`

Concrete SQL engine models implementing the [`Dialect`](../Core/Dialect.lean) interface and their [`LawfulDialect`](../Core/Lawful.lean) proofs (`SPEC.md` §5).

Dialect-specific rules — column types, overflow and division semantics, floating-point ordering, string collation, temporal arithmetic, and scalar/aggregate operators — live here rather than behind flags in `Core/`, so rewrite laws are proved once for any lawful dialect. Shared compute helpers and lawfulness lemmas live in `Common.lean` (`SqlemmaRuntime`) and `CommonLawful.lean` (`SqlemmaProofs`).

See [`SPEC.md`](../../SPEC.md) §11, [`SqlemmaRuntime.lean`](../../SqlemmaRuntime.lean), and [`SqlemmaProofs.lean`](../../SqlemmaProofs.lean) for the full module list.
