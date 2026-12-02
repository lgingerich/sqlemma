import Runner.Falsify.Inputs
import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.Project
import Sqlemma.Rewrite.Union
import Sqlemma.Rewrite.Distinct

/-!
# Rule falsification: the registry

Every rule of `Rewrite/` and every law with no rule (`SPEC.md` §8.1), each with
the relation its theorem proves, as the probes `conformance falsify` runs over the
corpus (`SPEC.md` §9.4). A rule is one `RuleEntry`, which states its relation
once and stands for its probes: the rule at the corpus's own nodes, named by the
rule's identifier, and, when the corpus rarely contains its left-hand side, the
rule on left-hand sides built from each node (`Runner/Falsify/Inputs.lean`),
named by the identifier and `@lhs`. A law with no rule is a probe of its own,
named by its theorem. So every probe name is the identifier of what it checks.

Adding a rule is one entry in `rules`, adding a law with no rule one probe in
`laws`; nothing else derives from them by hand. `Tests/Falsify.lean` pins every
probe's name and relation in one list, so a probe dropped or a relation changed
by accident fails there, and requires every probe to fire on one of its witness
plans: a new rule also adds its names to that list and, if no witness fires it,
a witness.
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- One registered rule: its identifier (the name of its `Rewrite/` definition),
the relation its soundness theorem proves (`Laws/`), the rule as a plan rule, and,
for a rule whose left-hand side the corpus rarely contains, the builders of
left-hand sides from each corpus node (none for the others). -/
structure RuleEntry (D : Dialect) where
  name : String
  relation : Relation
  rule : Rule D
  lhs : List (LhsBuilder D) := []

/-- The entry of a plan rule. -/
def RuleEntry.plan (name : String) (relation : Relation) (rule : Rule D)
    (lhs : List (LhsBuilder D) := []) : RuleEntry D :=
  { name, relation, rule, lhs }

/-- The entry of an expression rule, lifted to plans by `Plan.rewriteExpr`: at a
node, it rewrites the first position of the node's own expressions where the rule
fires (`SPEC.md` §8.1). Its left-hand sides, if any, are built from each `filter`
and `join` predicate (`atPredicates`). -/
def RuleEntry.expr (name : String) (relation : Relation) (rule : ExprRule D)
    (lhs : List (PredicateBuilder D) := []) : RuleEntry D :=
  { name, relation, rule := Plan.rewriteExpr rule, lhs := lhs.map fun f => atPredicates f }

/-- The probes an entry stands for: the rule at every corpus node, named by the
rule; and, when the entry builds left-hand sides, the rule on all of them, named
by the rule and `@lhs`. -/
def RuleEntry.probes (e : RuleEntry D) : List (Probe D) :=
  Probe.ofRule e.name e.relation e.rule ::
    if e.lhs.isEmpty then []
    else [Probe.ofRuleOn (e.name ++ "@lhs") e.relation e.rule fun p => e.lhs.flatMap (· p)]

/-- Every rule of `Rewrite/`, with the relation its soundness theorem proves.

The rules whose left-hand side the smoke set rarely or never contains are also
run on left-hand sides built from each corpus node: the filter rules
(commutation, `σ[TRUE]`, `σ[FALSE]`, through `UNION ALL`, into and below a join,
below `distinct` and `project`), the projection rules (the identity over every
node, fusion and pruning under the outer lists of `outerLists`, the push through
`UNION ALL`), the join condition rules, the `UNION ALL` and `distinct` rules, and
the Boolean rules for units, zeros, `NOT (a OR b)`, `CASE` on a literal and
`COALESCE` with `NULL` and its association, each from every `filter` and `join`
predicate. -/
def rules : List (RuleEntry D) :=
  [ .plan "filterSplit" .refinesRemoveErr filterSplit
  , .plan "filterSplitEquiv" .equiv filterSplitEquiv
  , .plan "filterMerge" .equiv filterMerge
  , .plan "filterComm" .refinesRemoveErr filterComm [stackedFilters]
  , .plan "filterCommEquiv" .equiv filterCommEquiv [stackedFilters]
  , .plan "filterTrue" .equiv filterTrue [trueFilters]
  , .plan "filterFalse" .refinesRemoveErr filterFalse [rejectingFilters]
  , .plan "filterFalseEquiv" .equiv filterFalseEquiv [rejectingFilters]
  , .plan "filterPushUnion" .equiv filterPushUnion [filteredUnions]
  , .plan "filterIntoJoin" .equiv filterIntoJoin [filteredJoins true, filteredJoins false]
  , .plan "filterPushJoinLeft" .refinesRemoveErr filterPushJoinLeft [filteredJoins true]
  , .plan "filterPushJoinLeftEquiv" .equiv filterPushJoinLeftEquiv [filteredJoins true]
  , .plan "filterPushJoinRight" .refinesRemoveErr filterPushJoinRight [filteredJoins false]
  , .plan "filterPushJoinRightEquiv" .equiv filterPushJoinRightEquiv [filteredJoins false]
  , .plan "filterPushDistinct" .refines filterPushDistinct [filteredDistincts]
  , .plan "filterPushDistinctEquiv" .equiv filterPushDistinctEquiv [filteredDistincts]
  , .plan "filterPushProject" .refinesRemoveErr filterPushProject [filteredProjects]
  , .plan "filterPushProjectEquiv" .equiv filterPushProjectEquiv [filteredProjects]
  , .plan "joinComm" .equiv joinComm
  , .plan "joinAssocRight" .refinesRemoveErr joinAssocRight
  , .plan "joinAssocRightEquiv" .equiv joinAssocRightEquiv
  , .plan "joinAssocLeft" .refinesRemoveErr joinAssocLeft
  , .plan "joinAssocLeftEquiv" .equiv joinAssocLeftEquiv
  , .plan "joinFalse" .refinesRemoveErr joinFalse [rejectingJoins]
  , .plan "joinFalseEquiv" .equiv joinFalseEquiv [rejectingJoins]
  , .plan "joinCondSplit" .refinesRemoveErr joinCondSplit [conjoinedJoins]
  , .plan "joinCondSplitEquiv" .equiv joinCondSplitEquiv [conjoinedJoins]
  , .plan "unionComm" .equiv unionComm [unionsOf]
  , .plan "unionAssoc" .equiv unionAssoc [leftNestedUnions]
  , .plan "unionEmpty" .equiv unionEmpty [unionsOf]
  , .plan "distinctIdem" .equiv distinctIdem [doubleDistincts]
  , .plan "distinctValues" .equiv distinctValues [distinctOverValues]
  , .plan "projectId" .equiv projectId [identityProjects]
  , .plan "projectFuse" .refinesRemoveErr projectFuse [stackedProjects]
  , .plan "projectFuseEquiv" .equiv projectFuseEquiv [stackedProjects]
  , .plan "projectPruneEquiv" .equiv projectPruneEquiv [stackedProjects]
  , .plan "projectPushUnion" .equiv projectPushUnion [projectedUnions]
  , .expr "andComm" .equiv andComm
  , .expr "orComm" .equiv orComm
  , .expr "andAssoc" .equiv andAssoc
  , .expr "orAssoc" .equiv orAssoc
  , .expr "notAnd" .equiv notAnd
  , .expr "notOr" .equiv notOr [negatedDisjunctions]
  , .expr "notNot" .equiv notNot
  , .expr "andTrue" .equiv andTrue [conjunctionsWith true]
  , .expr "orFalse" .equiv orFalse [disjunctionsWith false]
  , .expr "andFalse" .refinesRemoveErr andFalse [conjunctionsWith false]
  , .expr "andFalseEquiv" .equiv andFalseEquiv [conjunctionsWith false]
  , .expr "orTrue" .refinesRemoveErr orTrue [disjunctionsWith true]
  , .expr "orTrueEquiv" .equiv orTrueEquiv [disjunctionsWith true]
  , .expr "iteLit" .equiv iteLit [literalConditionals]
  , .expr "coalesceNull" .equiv coalesceNull [nullCoalesces]
  , .expr "coalesceAssoc" .equiv coalesceAssoc [nestedCoalesces]
  , .expr "coalesceNotNull" .equiv coalesceNotNull
  , .expr "isNullNotNull" .refinesRemoveErr isNullNotNull
  , .expr "isNullNotNullEquiv" .equiv isNullNotNullEquiv
  ]

/-- The laws with no rule (`SPEC.md` §8.1), each named by its theorem with the
relation it proves. The idempotence laws are instantiated at each corpus predicate
`e` (`e AND e`, `e OR e`, `COALESCE(e, e)` and `CASE WHEN e THEN e ELSE e END`
against `e`), the `Equiv` form of the last only where `e` is statically
error-free, its hypothesis. The ternary partition is instantiated at every
`filter p e`, its `Refines` form only where `e` is statically error-free. -/
def laws : List (Probe D) :=
  [ .ofPredicateLaw "and_self" .equiv fun e => [(.and e e, e)]
  , .ofPredicateLaw "or_self" .equiv fun e => [(.or e e, e)]
  , .ofPredicateLaw "coalesce_self" .equiv fun e => [(.coalesce e e, e)]
  , .ofPredicateLaw "ite_self" .refinesRemoveErr fun e => [(.ite e e e, e)]
  , .ofPredicateLaw "ite_self_equiv" .equiv fun e => if e.errorFree then [(.ite e e e, e)] else []
  , .ofLaw "filter_partition" .refinesRemoveErr (partitionPairs false)
  , .ofLaw "filter_partition_refines" .refines (partitionPairs true)
  ]

/-- Every registered probe: the probes of every rule entry, then the laws. -/
def probes : List (Probe D) :=
  rules.flatMap RuleEntry.probes ++ laws

end Sqlemma.Runner
