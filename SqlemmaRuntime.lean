module

public import Sqlemma.Core.Dialect
public import Sqlemma.Core.Ctx
public import Sqlemma.Core.Plan
public import Sqlemma.Core.Eq
public import Sqlemma.Core.Constraint
public import Sqlemma.Core.Guarantee
public import Sqlemma.Core.Subst
public import Sqlemma.Core.Exec
public import Sqlemma.Dialects.Common
public import Sqlemma.Dialects.Postgres.Numeric
public import Sqlemma.Dialects.Postgres.Temporal
public import Sqlemma.Dialects.Postgres.Like
public import Sqlemma.Dialects.Postgres
public import Sqlemma.Dialects.DataFusion
public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
public import Sqlemma.Rewrite.Rule
public import Sqlemma.Rewrite.Filter
public import Sqlemma.Rewrite.Join
public import Sqlemma.Rewrite.OuterJoin
public import Sqlemma.Rewrite.JoinElim
public import Sqlemma.Rewrite.Boolean
public import Sqlemma.Rewrite.Project
public import Sqlemma.Rewrite.Union
public import Sqlemma.Rewrite.SetOp
public import Sqlemma.Rewrite.Distinct
public import Sqlemma.Rewrite.Aggregate
public import Sqlemma.Rewrite.Limit
public import Sqlemma.Rewrite.Subquery
public import Sqlemma.Rewrite.DepJoin
public import Sqlemma.Rewrite.DepJoinPush
public import Sqlemma.Rewrite.Decorrelate
public import Sqlemma.Rewrite.LetRel
public import Sqlemma.Rewrite.LetRec
public import Sqlemma.Rewrite.Window
public import Sqlemma.Catalog
public import Sqlemma.Normalize
public import Sqlemma.EquivSearch

/-!
# The compute layer

Every compute module (`SPEC.md` §11): syntax, the `Postgres` and `DataFusion`
dialects, static analyses, rewrite rules and the evaluator. This file is the one list of them:
`lakefile.lean` builds the layer from it, `Tests/AxiomCheck.lean` imports it, and
`lake test` assigns each file under `Sqlemma/` to its layer by reading it and
`SqlemmaProofs.lean` (`SPEC.md` §13).

A compute module imports no Mathlib and no proof module. This file holds nothing
but imports.
-/
