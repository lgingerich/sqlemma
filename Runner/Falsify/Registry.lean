import Runner.Falsify.Inputs
import Sqlemma.Normalize
import Sqlemma.Rewrite.Aggregate
import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.DepJoin
import Sqlemma.Rewrite.DepJoinPush
import Sqlemma.Rewrite.Decorrelate
import Sqlemma.Rewrite.Distinct
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.JoinElim
import Sqlemma.Rewrite.LetRec
import Sqlemma.Rewrite.LetRel
import Sqlemma.Rewrite.Limit
import Sqlemma.Rewrite.OuterJoin
import Sqlemma.Rewrite.Project
import Sqlemma.Rewrite.SetOp
import Sqlemma.Rewrite.Subquery
import Sqlemma.Rewrite.Union
import Sqlemma.Rewrite.Window

/-!
# Rule falsification: the registry

Every rule of `Rewrite/` (that can fire without schema constraints; `innerJoinElimFK`
requires a foreign-key constraint and is tested directly in `Tests/`) and every
deterministic law with no rule (`SPEC.md` §8.1), each paired with the guarantees
it certifies, as the probes `conformance falsify` runs over the corpus
(`SPEC.md` §9.4). A rule is one `RuleEntry`, which stands for its probes: the
rule at the corpus's own nodes, named by the rule's identifier, and, when the
corpus rarely contains its left-hand side, the rule on left-hand sides built
from each node (`Runner/Falsify/Inputs.lean`), named by the identifier and `@lhs`.
A law with no rule is a probe of its own, named by its theorem. So every probe
name is the identifier of what it checks.

Adding a rule is one entry in `rules`, adding a law with no rule one probe in
`laws`; nothing else derives from them by hand. `Tests/RegistrySound.lean`
proves that every probe in `probes` satisfies the guarantee it emits, and
`Tests/Falsify.lean` pins every pre-seeded `(probe, guarantee)` pair in one list
and requires every one to fire on one of its witness plans.
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- One registered rule: its identifier (the name of its `Rewrite/` definition),
the guarantees pre-seeded in falsify reports, the rule as a plan rule, and, for a
rule whose left-hand side the corpus rarely contains, the builders of left-hand
sides from each corpus node (none for the others). -/
structure RuleEntry (D : Dialect) where
  name : String
  guarantees : List Guarantee
  rule : Rule D
  lhs : List (LhsBuilder D) := []

/-- The entry of a plan rule. -/
def RuleEntry.plan (name : String) (guarantees : List Guarantee) (rule : Rule D)
    (lhs : List (LhsBuilder D) := []) : RuleEntry D :=
  { name, guarantees, rule, lhs }

/-- The entry of an expression rule, lifted to plans by `Plan.rewriteExpr`: at a
node, it rewrites the first position of the node's own expressions where the rule
fires (`SPEC.md` §8.1). Its left-hand sides, if any, are built from each `filter`
and `join` predicate (`atPredicates`). -/
def RuleEntry.expr (name : String) (guarantees : List Guarantee) (rule : ExprRule D)
    (lhs : List (PredicateBuilder D) := []) : RuleEntry D :=
  { name, guarantees, rule := Plan.rewriteExpr rule, lhs := lhs.map fun f => atPredicates f }

/-- The probes an entry stands for: the rule at every corpus node, named by the
rule; and, when the entry builds left-hand sides, the rule on all of them, named
by the rule and `@lhs`. -/
def RuleEntry.probes (e : RuleEntry D) : List (Probe D) :=
  Probe.ofRule e.name e.guarantees e.rule ::
    if e.lhs.isEmpty then []
    else [Probe.ofRuleOn (e.name ++ "@lhs") e.guarantees e.rule fun p => e.lhs.flatMap (· p)]

/-- Every registered rule of `Rewrite/`, with the guarantees it pre-seeds in
falsify reports. `filterPushDistinct` pre-seeds `[.equiv]`; on a dialect or
column type with non-injective grouping keys (such as `Postgres`'s `.real`), any
`.refines` emission is still checked and tallied dynamically.

Constraint-parameterized rules (`leftJoinElimUnique`, `distinctUnique`,
`aggKeysNoCalls`, `aggUniqueSimplify`) are registered at `C = []`, where they
fire on plans whose uniqueness comes from `distinct`, `limit 1`, `aggregate`, or
`values ≤ 1`; `innerJoinElimFK` requires a base-table foreign key in `C` and is
tested directly with explicit constraints in `Tests/`.

The rules whose left-hand side the smoke set rarely or never contains are also
run on left-hand sides built from each corpus node (`Runner/Falsify/Inputs.lean`). -/
def rules : List (RuleEntry D) :=
  [ .plan "filterSplit" [.equiv, .refinesRemoveErr] filterSplit
  , .plan "filterMerge" [.equiv] filterMerge [stackedFilters]
  , .plan "filterComm" [.equiv, .refinesRemoveErr] filterComm [stackedFilters]
  , .plan "filterTrue" [.equiv] filterTrue [trueFilters]
  , .plan "filterFalse" [.equiv, .refinesRemoveErr] filterFalse [rejectingFilters]
  , .plan "filterPushUnion" [.equiv] filterPushUnion [filteredUnions]
  , .plan "filterIntoJoin" [.equiv] filterIntoJoin [filteredJoins true, filteredJoins false]
  , .plan "filterPushJoinLeft" [.equiv, .refinesRemoveErr] filterPushJoinLeft [filteredJoins true]
  , .plan "filterPushJoinRight" [.equiv, .refinesRemoveErr] filterPushJoinRight [filteredJoins false]
  , .plan "filterPushDistinct" [.equiv] filterPushDistinct [filteredDistincts]
  , .plan "filterPushProject" [.equiv, .refinesRemoveErr] filterPushProject [filteredProjects]
  , .plan "joinComm" [.equiv] joinComm
  , .plan "joinAssocRight" [.equiv, .refinesRemoveErr] joinAssocRight
  , .plan "joinAssocLeft" [.equiv, .refinesRemoveErr] joinAssocLeft
  , .plan "joinFalse" [.equiv, .refinesRemoveErr] joinFalse [rejectingJoins]
  , .plan "joinCondSplit" [.equiv, .refinesRemoveErr] joinCondSplit [conjoinedJoins]
  , .plan "leftJoinToInner" [.equiv, .refinesRemoveErr] leftJoinToInner [filteredOuterJoins .left]
  , .plan "fullJoinToLeft" [.equiv, .refinesRemoveErr] fullJoinToLeft [filteredOuterJoins .full]
  , .plan "leftJoinElimUnique" [.equiv, .refinesRemoveErr] (leftJoinElimUnique []) [eliminableLeftJoins]
  , .plan "unionComm" [.equiv] unionComm [unionsOf]
  , .plan "unionAssoc" [.equiv] unionAssoc [leftNestedUnions]
  , .plan "unionEmpty" [.equiv] unionEmpty [unionsOf]
  , .plan "unionDistinctComm" [.equiv] unionDistinctComm [setOpsOf .union false]
  , .plan "unionDistinctAssoc" [.equiv] unionDistinctAssoc [leftNestedSetOps .union false]
  , .plan "unionDistinctEmpty" [.equiv] unionDistinctEmpty [setOpEmptyOf .union false]
  , .plan "unionDistinctSelf" [.equiv, .refines] unionDistinctSelf [selfSetOpsOf .union false]
  , .plan "intersectComm" [.equiv] intersectComm [setOpsOf .intersect true, setOpsOf .intersect false]
  , .plan "intersectAssoc" [.equiv] intersectAssoc [leftNestedSetOps .intersect true, leftNestedSetOps .intersect false]
  , .plan "intersectEmpty" [.equiv, .refinesRemoveErr] intersectEmpty [setOpEmptyOf .intersect true, setOpEmptyOf .intersect false]
  , .plan "intersectDistinctSelf" [.equiv, .refines] intersectDistinctSelf [selfSetOpsOf .intersect false]
  , .plan "exceptEmptyRight" [.equiv, .refines] exceptEmptyRight [exceptRightEmptyOf]
  , .plan "exceptEmptyLeft" [.equiv, .refinesRemoveErr] exceptEmptyLeft [exceptLeftEmptyOf]
  , .plan "exceptSelf" [.equiv, .refinesRemoveErr] exceptSelf [selfSetOpsOf .except true, selfSetOpsOf .except false]
  , .plan "distinctIdem" [.equiv] distinctIdem [doubleDistincts]
  , .plan "distinctValues" [.equiv] distinctValues [distinctOverValues]
  , .plan "distinctUnique" [.equiv] (distinctUnique []) [distinctOverUnique]
  , .plan "filterPushAggregate" [.equiv, .refinesRemoveErr] filterPushAggregate [filteredAggregates]
  , .plan "aggKeysNoCalls" [.equiv] (aggKeysNoCalls []) [keyOnlyAggregates]
  , .plan "aggUniqueSimplify" [.equiv] (aggUniqueSimplify []) [uniqueAggregates]
  , .plan "aggDupInsensitiveDrop" [.equiv] aggDupInsensitiveDrop [distinctAggregates]
  , .plan "limitZero" [.equiv, .refinesRemoveErr] limitZero [zeroLimits]
  , .plan "limitNoneZero" [.equiv] limitNoneZero [vacuousLimits]
  , .plan "limitProject" [.equiv, .refinesRemoveErr] limitProject [limitedProjects]
  , .plan "limitPushUnionAll" [.equiv] limitPushUnionAll [limitedUnions]
  , .plan "projectId" [.equiv] projectId [identityProjects]
  , .plan "projectFuse" [.equiv, .refinesRemoveErr] projectFuse [stackedProjects]
  , .plan "projectPrune" [.equiv, .refinesRemoveErr] projectPrune [stackedProjects]
  , .plan "projectPushUnion" [.equiv] projectPushUnion [projectedUnions]
  , .plan "projectPullJoinLeft" [.equiv] projectPullJoinLeft
  , .plan "projectPullJoinRight" [.equiv] projectPullJoinRight
  , .plan "filterQuantToDepJoin" [.equiv] filterQuantToDepJoin [quantFilters]
  , .plan "subqueryToDepJoin" [.equiv] subqueryToDepJoin [subqueryNodes]
  , .plan "depJoinToJoin" [.equiv, .refines] depJoinToJoin [dependentJoins]
  , .plan "singleToLeft" [.equiv, .refinesRemoveErr] (singleToLeft []) [dependentJoins]
  , .plan "antiNAToAnti" [.equiv] (antiNAToAnti []) [dependentJoins]
  , .plan "iteTrueFalseCond" [.equiv] iteTrueFalseCond
  , .plan "quantFilterToJoin" [.equiv, .refines] quantFilterToJoin [quantFilters]
  , .plan "depJoinFilter" [.equiv] depJoinFilter [pushableDepJoins]
  , .plan "depJoinProject" [.equiv] depJoinProject [pushableDepJoins]
  , .plan "depJoinDomain" [.equiv] (depJoinDomain []) [pushableDepJoins]
  , .plan "depJoinAggregate" [.equiv] (depJoinAggregate []) [domainDepJoins]
  , .plan "depJoinSetOp" [.equiv] (depJoinSetOp []) [setOpDepJoins]
  , .plan "depJoinDistinct" [.equiv] (depJoinDistinct []) [distinctDepJoins]
  , .plan "depJoinProjectExprs" [.equiv] depJoinProjectExprs [pushableDepJoins, innerDepJoins]
  , .plan "depJoinJoin" [.equiv, .refines] depJoinJoin [innerDepJoins]
  , .plan "depJoinValues" [.equiv] depJoinValues [innerDepJoins]
  , .plan "decorrelate" [.equiv] (decorrelate [] 20)
      [setOpQuantFilters, distinctSubFilters, innerSubFilters]
  , .plan "normalize" [.equiv] (normalizeRule [] .equiv 20)
  , .expr "andComm" [.equiv] andComm
  , .expr "orComm" [.equiv] orComm
  , .expr "andAssoc" [.equiv] andAssoc
  , .expr "orAssoc" [.equiv] orAssoc
  , .expr "andSwap" [.equiv] andSwap
  , .expr "orSwap" [.equiv] orSwap
  , .expr "eqComm" [.equiv] eqComm
  , .expr "notDistinctComm" [.equiv] notDistinctComm
  , .expr "notAnd" [.equiv] notAnd
  , .expr "notOr" [.equiv] notOr [negatedDisjunctions]
  , .expr "notNot" [.equiv] notNot
  , .expr "andTrue" [.equiv] andTrue [conjunctionsWith true]
  , .expr "orFalse" [.equiv] orFalse [disjunctionsWith false]
  , .expr "andFalse" [.equiv, .refinesRemoveErr] andFalse [conjunctionsWith false]
  , .expr "orTrue" [.equiv, .refinesRemoveErr] orTrue [disjunctionsWith true]
  , .expr "andSelf" [.equiv] andSelf
  , .expr "orSelf" [.equiv] orSelf
  , .expr "iteLit" [.equiv] iteLit [literalConditionals]
  , .expr "iteSelf" [.equiv, .refinesRemoveErr] iteSelf
  , .expr "coalesceNull" [.equiv] coalesceNull [nullCoalesces]
  , .expr "coalesceAssoc" [.equiv] coalesceAssoc [nestedCoalesces]
  , .expr "coalesceNotNull" [.equiv] coalesceNotNull
  , .expr "coalesceSelf" [.equiv] coalesceSelf
  , .expr "isNullNotNull" [.equiv, .refinesRemoveErr] isNullNotNull
  , .plan "letRelId" [.equiv] letRelId [letRelIds]
  , .plan "letRelUnused" [.equiv, .refinesRemoveErr] letRelUnused [letRelUnuseds]
  , .plan "letRelInline" [.equiv, .refinesRemoveErr] letRelInline [letRelInlines]
  , .plan "letRelAssoc" [.equiv] letRelAssoc [letRelAssocs]
  , .plan "filterPushLetRel" [.equiv] filterPushLetRel [filteredLetRels]
  , .plan "projectPushLetRel" [.equiv] projectPushLetRel [projectedLetRels]
  , .plan "windowNil" [.equiv] windowNil [nilWindows]
  , .plan "windowEmpty" [.equiv] windowEmpty [emptyWindows]
  , .plan "projectDropWindow" [.equiv, .refinesRemoveErr] projectDropWindow [projectedWindows]
  , .plan "filterPushWindow" [.equiv, .refinesRemoveErr] filterPushWindow [filteredWindows]
  , .plan "letRecUnused" [.equiv, .refinesRemoveErr] letRecUnused [letRecUnuseds]
  , .plan "letRecEmptyBase" [.equiv] letRecEmptyBase [letRecEmptyBases]
  , .plan "letRecEmptyStep" [.equiv] letRecEmptyStep [letRecEmptySteps]
  , .plan "filterPushLetRec" [.equiv] filterPushLetRec [filteredLetRecs]
  , .plan "projectPushLetRec" [.equiv] projectPushLetRec [projectedLetRecs]
  , .expr "constFold" [.equiv] constFold
  , .plan "filterIsNullNotNull" [.equiv] (filterIsNullNotNull [])
  , .plan "joinCondToFilter" [.equiv] joinCondToFilter
  , .plan "innerJoinUniqueToSemi" [.equiv] (innerJoinUniqueToSemi [])
  , .plan "leftJoinNullToAnti" [.equiv] (leftJoinNullToAnti [])
  , .plan "semiAntiDropDistinct" [.equiv] semiAntiDropDistinct [semiAntiDistincts]
  , .plan "semiAntiPullProjectRight" [.equiv] semiAntiPullProjectRight [semiAntiProjectRights]
  , .plan "semiAntiPullFilterRight" [.equiv] semiAntiPullFilterRight [semiAntiFilterRights]
  , .plan "aggInnerJoinUniqueToSemi" [.equiv] (aggInnerJoinUniqueToSemi [])
  , .plan "distinctSetOpAbsorb" [.equiv] distinctSetOpAbsorb
    -- Remaining catalogued rules (Wave 0B completeness parity with `Sqlemma.catalog`)
  , .plan "filterCommSubquery" [.equiv] filterCommSubquery
  , .plan "filterRedundantEq" [.equiv] filterRedundantEq
  , .plan "filterEqRewrite" [.equiv] filterEqRewrite
  , .plan "filterPullJoinLeft" [.equiv] filterPullJoinLeft
  , .plan "filterPullJoinRight" [.equiv] filterPullJoinRight
  , .plan "filterPushLeftJoinLeft" [.equiv, .refinesRemoveErr] filterPushLeftJoinLeft
  , .plan "filterPushSemiAntiLeft" [.equiv, .refinesRemoveErr] filterPushSemiAntiLeft [filteredSemiAntis]
  , .plan "semiAntiPullJoinLeft" [.equiv] semiAntiPullJoinLeft [semiAntiJoinLefts]
  , .plan "semiAntiPullJoinRight" [.equiv] semiAntiPullJoinRight [semiAntiJoinRights]
  , .plan "aggProjectCols" [.equiv] aggProjectCols
  , .plan "aggEmptyValues" [.equiv] aggEmptyValues
  , .plan "aggDistinctDrop" [.equiv] aggDistinctDrop
  , .plan "projectPullSemiAntiLeft" [.equiv] projectPullSemiAntiLeft [projectedSemiAntis]
  , .expr "iteIsNullToCoalesce" [.equiv] iteIsNullToCoalesce
  , .expr "iteNullIfSelf" [.equiv, .refinesRemoveErr] iteNullIfSelf
  , .expr "iteNestedSameCond" [.equiv] iteNestedSameCond
  , .expr "iteNotCond" [.equiv] iteNotCond
  , .expr "neToNotEq" [.equiv] neToNotEq
  , .plan "windowUniqueDropOrder" [.equiv] (windowUniqueDropOrder [])
  , .plan "windowUniqueDropPartition" [.equiv] (windowUniqueDropPartition [])
  ]

/-- The laws with no rule (`SPEC.md` §8.1), each named by its theorem with the
guarantee it proves. -/
def laws : List (Probe D) :=
  [ .ofLaw "filter_partition" .refinesRemoveErr (partitionPairs false false)
  , .ofLaw "filter_partition_refines" .refines (partitionPairs true false)
  , .ofLaw "filter_partition_equiv" .equiv (partitionPairs true true)
  ]

/-- Every registered probe: the probes of every rule entry, then the laws. -/
def probes : List (Probe D) :=
  rules.flatMap RuleEntry.probes ++ laws

end Sqlemma.Runner
