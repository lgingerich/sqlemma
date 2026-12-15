module

public import Sqlemma.Core.Lawful
public import Sqlemma.Core.Semantics
public import Sqlemma.Core.Truth
public import Sqlemma.Core.Outcomes
public import Sqlemma.Core.OutcomesRel
public import Sqlemma.Core.Bag
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.ExecHoist
public import Sqlemma.Core.ExecSound
public import Sqlemma.Dialects.CommonLawful
public import Sqlemma.Dialects.PostgresLawful
public import Sqlemma.Dialects.DataFusionLawful
public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Laws.Congruence
public import Sqlemma.Laws.Eval
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Join
public import Sqlemma.Laws.JoinAssoc
public import Sqlemma.Laws.OuterJoin
public import Sqlemma.Laws.JoinElim
public import Sqlemma.Laws.Rule
public import Sqlemma.Laws.Boolean
public import Sqlemma.Laws.Subst
public import Sqlemma.Laws.FilterPush
public import Sqlemma.Laws.FilterPartition
public import Sqlemma.Laws.Project
public import Sqlemma.Laws.Union
public import Sqlemma.Laws.SetOp
public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Aggregate
public import Sqlemma.Laws.Limit
public import Sqlemma.Laws.Subquery
public import Sqlemma.Laws.DepJoin
public import Sqlemma.Laws.Decorrelate
public import Sqlemma.Laws.DepJoinPush
public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.DepJoinSetOp
public import Sqlemma.Laws.DepJoinInner
public import Sqlemma.Laws.LetRel
public import Sqlemma.Laws.LetRec
public import Sqlemma.Laws.Window
public import Sqlemma.CatalogSound
public import Sqlemma.NormalizeSound
public import Sqlemma.EquivSearchSound

/-!
# The proof layer

Every proof module (`SPEC.md` §11): dialect lawfulness, the trusted SQL
semantics, evaluator agreement and totality, analysis soundness and rewrite-law
proofs. This file is the one list of them: `lakefile.lean` builds the layer from
it, `Tests/AxiomCheck.lean` imports it, and `lake test` assigns each file under
`Sqlemma/` to its layer by reading it and `SqlemmaRuntime.lean` (`SPEC.md` §13).

A proof module may import compute modules and targeted Mathlib modules. This file
holds nothing but imports.
-/
