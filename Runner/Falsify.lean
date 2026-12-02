import Lean.Data.Json
import Sqlemma.Core.Exec
import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.Project
import Sqlemma.Rewrite.Union
import Sqlemma.Rewrite.Distinct

/-!
# Rule falsification

The checker of `SPEC.md` §9.4: for a query's plan, at every node, compare what a
registered rule or law makes of the node with the node itself, by evaluating both
with `exec`, and check the relation the rule's soundness theorem claims. It runs
on every query of the conformance corpus (`conformance falsify`) and on the
hand-written cases of `Tests/Falsify.lean`, so a false candidate rule is found
before anyone tries to prove it, and a rule already proved keeps being checked
against `exec`.

This is untrusted test tooling, like the rest of `Runner/`. Its relation tag is
its own: the proof layer's `Guarantee` stays in `Core/Semantics.lean`.

**Local comparison.** Each comparison is made at the node where the probe fires,
not through the query root, so a parent operator (a filter that rejects the rows
that differ, a projection that drops the column) cannot mask a difference. In M1
every node of a closed query lives in context `[]`, so each node is a closed plan
that evaluates on its own under the empty valuation.

**Ceiling.** `exec` resolves implementation-defined choice deterministically, so
for `refines` and `equiv` the checker demands equal bags, where the relations
only demand one outcome set inside, or equal to, the other. That is exact when
every plan has one outcome, which holds for a dialect whose `gkey` is injective
(`Postgres` in M1). With a non-injective `gkey`, `distinct` and the `DISTINCT`
set operations may legally pick different representatives on the two sides, and
the checker can report a violation that is not one. The upgrade path is the
verified result checker of `SPEC.md` §10, which decides membership of a result in
`eval`'s outcome set.

**Bag equality** compares the rendered rows: each row is rendered as JSON, the
encodings are sorted, and the sorted lists are compared, in `O(n log n)`. This is
row identity whenever the front end's rendering is injective, as `Postgres`'s is.
-/

namespace Sqlemma.Runner

open Lean (Json)

variable {D : Dialect}

/-- The relation a probe claims between the original and the rewritten plan: the
three relations of `SPEC.md` §6.5, as the tooling's own tag. -/
inductive Relation where
  | equiv
  | refines
  | refinesRemoveErr
  deriving DecidableEq, Repr

/-- The wire name of a relation. -/
def Relation.name : Relation → String
  | .equiv => "equiv"
  | .refines => "refines"
  | .refinesRemoveErr => "refinesRemoveErr"

/-- A candidate rule or law to falsify.

At each node `p` of a query's plan, `rewrites p` are plans to compare with `p`
itself, and `pairs p` are (original, rewritten) pairs of other plans to compare.
A rule fills `rewrites` (`Probe.ofRule`), so the node is evaluated once however
many rules fire there. A law that is not a rule fills `pairs`: at `filter p e`,
for instance, the ternary partition law compares `p` with the `UNION ALL` of its
rows where `e` is true, false and `NULL`. A pair may have another schema than
the node: an outer projection built over a `project` node, for the projection
fusion and pruning probes, selects other columns. -/
structure Probe (D : Dialect) where
  name : String
  relation : Relation
  rewrites : {s : Schema D} → Plan D [] s → List (Plan D [] s) := fun _ => []
  pairs : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u) := fun _ => []

/-- The probe of a plan rule: at a node `p` where `r p = some q`, compare `p`
with `q`. -/
def Probe.ofRule (name : String) (relation : Relation) (r : Rule D) : Probe D where
  name := name
  relation := relation
  rewrites p := (r p).toList

/-- The probe of an expression rule, lifted to plans by `Plan.rewriteExpr`. -/
def Probe.ofExprRule (name : String) (relation : Relation) (r : ExprRule D) : Probe D :=
  Probe.ofRule name relation (Plan.rewriteExpr r)

/-- The (original, rewritten) pairs of plans obtained at a `filter` or `join`
node by replacing its predicate `e` with each pair of expressions `f e`; none at
any other node. This instantiates an expression law from the corpus's own
predicates, so the law is checked on the corpus's data. -/
def predicatePairs
    (f : {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy × Expr D Γ D.boolTy)) :
    {s : Schema D} → Plan D [] s → List (Plan D [] s × Plan D [] s)
  | _, .filter p e => (f e).map fun (x, y) => (.filter p x, .filter p y)
  | _, .join k l r c => (f c).map fun (x, y) => (.join k l r x, .join k l r y)
  | _, _ => []

/-- The probe of an expression law instantiated at every `filter` and `join`
predicate by `f` (`predicatePairs`). -/
def Probe.ofPredicateLaw (name : String) (relation : Relation)
    (f : {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy × Expr D Γ D.boolTy)) :
    Probe D where
  name := name
  relation := relation
  pairs p := (predicatePairs f p).map (⟨_, ·⟩)

/-- The probe of a rule whose left-hand side the corpus rarely contains: at each
node `p`, `inst p` builds plans from `p` (and its predicate), of any schema, on
which `r` is meant to fire, and every such plan is compared with what `r` makes
of it. The rule itself, not a restatement of its law, is then checked on the
corpus's data. -/
def Probe.ofRuleAtAny (name : String) (relation : Relation) (r : Rule D)
    (inst : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u)) : Probe D where
  name := name
  relation := relation
  pairs p := (inst p).filterMap fun ⟨_, q⟩ => (r q).map fun q' => ⟨_, q, q'⟩

/-- `Probe.ofRuleAtAny` with left-hand sides of the node's own schema. -/
def Probe.ofRuleAt (name : String) (relation : Relation) (r : Rule D)
    (inst : {s : Schema D} → Plan D [] s → List (Plan D [] s)) : Probe D :=
  Probe.ofRuleAtAny name relation r fun p => (inst p).map (⟨_, ·⟩)

/-- Two predicates to stack from a corpus predicate `e`, for the filter
commutation probes: the two conjuncts of `e` in both orders when `e` is a
conjunction, and `e` with `e IS NOT NULL` in both orders. -/
def commPairs {Γ : Ctx D} (e : Expr D Γ D.boolTy) : List (Expr D Γ D.boolTy × Expr D Γ D.boolTy) :=
  (match e with
    | .and x y => [(x, y), (y, x)]
    | _ => []) ++ [(e, .not (.isNull e)), (.not (.isNull e), e)]

/-- At `filter p e`, `p` filtered by each pair of `commPairs e`, stacked. -/
def stackedFilters : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .filter p e => (commPairs e).map fun (a, b) => .filter (.filter p a) b
  | _, _ => []

/-- At `filter p e`, `e` over the `UNION ALL` of `p` with itself and of `p` with
its rows where `e` is not `TRUE`. -/
def filteredUnions : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .filter p e =>
    [.filter (.setOp .union true p p) e, .filter (.setOp .union true p (.filter p (.not e))) e]
  | _, _ => []

/-- Predicates over the rows of a plan of schema `s`, to stack above a join:
`c₀ IS NULL` and `NOT c₀ IS NULL` on its first column, and its own predicate when
the plan is a filter. -/
def sidePredicates : {s : Schema D} → Plan D [] s → List (Expr D [.row s] D.boolTy)
  | s, p =>
    let own : List (Expr D [.row s] D.boolTy) := match p with
      | .filter _ e => [e]
      | _ => []
    let first : List (Expr D [.row s] D.boolTy) := match s with
      | [] => []
      | _ :: _ => [.isNull (.var (.here .here)), .not (.isNull (.var (.here .here)))]
    first ++ own

/-- At an inner join `l ⋈[c] r`, the join filtered by each predicate of
`sidePredicates` of `l` (when `left`) or of `r` (otherwise), renamed to the
join's schema: the left-hand sides of the filter pushdown and filter-into-join
laws, from the corpus's own joins and data. -/
def filteredJoins (left : Bool) : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .join .inner (a := a) (b := b) l r c =>
    if left then
      (sidePredicates l).map fun e =>
        .filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inl (b := b))))
    else
      (sidePredicates r).map fun e =>
        .filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inr (a := a))))
  | _, _ => []

/-- At `filter p e`, the same filter over `distinct p`: the left-hand side of the
filter pushdown below `distinct`, from the corpus's own filters and data. -/
def filteredDistincts : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .filter p e => [.filter (.distinct p) e]
  | _, _ => []

/-- Predicates over a row of schema `s`, to stack above a `project`: `c₀ IS NULL`,
`NOT c₀ IS NULL`, `c₀ = c₀` and `c₀ IS NOT DISTINCT FROM c₀` on its first column.
Pushed below the `project`, each reads the first projected expression, so an
expression that can fail is evaluated on the rows the filter sees. -/
def projectedPredicates : (s : Schema D) → List (Expr D [.row s] D.boolTy)
  | [] => []
  | _ :: _ =>
    let c := Expr.var (.here .here)
    [.isNull c, .not (.isNull c), .eq c c, .notDistinct c c]

/-- At `project p es`, the projection filtered by each predicate of
`projectedPredicates`: the left-hand side of the filter pushdown below `project`,
from the corpus's own projections and data. -/
def filteredProjects : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .project p es => (projectedPredicates _).map (.filter (.project p es))
  | _, _ => []

/-- The ternary partition law at a node `filter p e` (`filter_partition`): the
`UNION ALL` of `p`'s rows where `e` is true, false and `NULL` (the original)
against `p` (the rewritten); none at any other node. With `errorFreeOnly`, only
where `e` is statically error-free, the hypothesis of `filter_partition_refines`. -/
def partitionPairs (errorFreeOnly : Bool) :
    {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u)
  | _, .filter p e =>
    if errorFreeOnly && !e.errorFree then []
    else [⟨_, .setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
      (.filter p (.isNull e)), p⟩]
  | _, _ => []

/-- Outer expression lists over a row of schema `s`, each with its own output
schema, to stack above a `project` node for the fusion and pruning probes: the
column lists `c₀, …, cₙ` (the identity), `c₁, …, cₙ` (the first column dropped),
`c₀` (only the first kept) and `c₀, c₀, …, cₙ` (the first duplicated), and the
non-column list `c₀ IS NULL, COALESCE(c₀, c₀)`, which reads `c₀` once in a lazy
position. A projected expression that can fail is then dropped, kept, read twice
or read lazily. -/
def outerLists : (s : Schema D) → List (Σ u, Exprs D [.row s] u)
  | [] => [⟨_, Exprs.ofCols (Cols.id [])⟩]
  | t :: s =>
    let c : Expr D [.row (t :: s)] t := .var (.here .here)
    [⟨_, Exprs.ofCols (Cols.id (t :: s))⟩,
      ⟨_, Exprs.ofCols ((Cols.id s).map .there)⟩,
      ⟨_, Exprs.ofCols (.cons .here .nil)⟩,
      ⟨_, Exprs.ofCols (.cons .here (Cols.id (t :: s)))⟩,
      ⟨_, .cons (.isNull c) (.cons (.coalesce c c) .nil)⟩]

/-- At `project p es`, the projection under each list of `outerLists`: the
left-hand sides of projection fusion and pruning, from the corpus's own
projections and data. -/
def stackedProjects : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u)
  | _, .project p es => (outerLists _).map fun ⟨_, es₂⟩ => ⟨_, .project (.project p es) es₂⟩
  | _, _ => []

/-- At an inner join `l ⋈[c] r`, the same join on `FALSE` and on `NULL`: the
left-hand sides of `join_false`, from the corpus's own joins and data. -/
def rejectingJoins : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .join .inner l r _ =>
    [.join .inner l r (.lit (some (D.ofBool false))), .join .inner l r (.lit none)]
  | _, _ => []

/-- At an inner join `l ⋈[c] r`, the same join on conditions with an extra
conjunct, in both orders: `c` itself, `c IS NULL`, and each input's own predicate
when it is a filter, read on the join's columns. These are the left-hand sides of
the condition split, from the corpus's own joins and data; with `c IS NULL` the
split-off conjunct is evaluated on pairs the other rejects. -/
def conjoinedJoins : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, .join .inner (a := a) (b := b) l r c =>
    let own : List (Expr D [.row (a ++ b)] D.boolTy) :=
      (match l with
        | .filter _ e => [e.rename (Ren.mapHead (Col.inl (b := b)))]
        | _ => []) ++
      (match r with
        | .filter _ e => [e.rename (Ren.mapHead (Col.inr (a := a)))]
        | _ => [])
    ([c, .isNull c] ++ own).flatMap fun e =>
      [.join .inner l r (.and c e), .join .inner l r (.and e c)]
  | _, _ => []

/-- At any node `p`, `UNION ALL`s built from it: `p ∪ ∅`, `∅ ∪ p`, `p ∪ p`, and,
at `filter q e`, `p ∪ q`, so that the two inputs differ. The left-hand sides of
the `UNION ALL` commutation and empty identity, from the corpus's own nodes and
data. -/
def unionsOf : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, p =>
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp .union true p q]
      | _ => []
    [.setOp .union true p (.values .nil), .setOp .union true (.values .nil) p,
      .setOp .union true p p] ++ own

/-- At any node `p`, a left-nested `UNION ALL` of three inputs: `(p ∪ ∅) ∪ p`, and,
at `filter q e`, `(p ∪ q) ∪ p`, and at `l ∪ r`, `(l ∪ r) ∪ l`. The left-hand sides
of `UNION ALL` reassociation, from the corpus's own nodes and data. -/
def leftNestedUnions : {s : Schema D} → Plan D [] s → List (Plan D [] s)
  | _, p =>
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp .union true (.setOp .union true p q) p]
      | .setOp .union true l _ => [.setOp .union true p l]
      | _ => []
    .setOp .union true (.setOp .union true p (.values .nil)) p :: own

/-- Every registered probe, each with the relation its soundness theorem proves
(`Laws/`). A new rule or law is registered by adding one line here.

The Boolean laws without a rule (idempotence, `SPEC.md` §8.1) are law probes on
each corpus predicate `e`: `e AND e`, `e OR e`, `COALESCE(e, e)` and
`CASE WHEN e THEN e ELSE e END` against `e`. So are the Boolean laws whose rule
the smoke set never fires (units, zeros, `NOT (a OR b)`, `CASE` on a literal,
`COALESCE` with `NULL` and its association), each with its left-hand side built
from `e`, so that every Boolean law is checked on corpus data.

The filter rules the smoke set never fires (commutation, `σ[TRUE]`, `σ[FALSE]`,
through `UNION ALL`, below `distinct` and below `project`) are also run on
left-hand sides built from each corpus node (`Probe.ofRuleAt`). The ternary partition, a law with no rule (`SPEC.md` §8.1),
is a law probe at every `filter p e`.

The projection rules are run the same way: the identity projection over every
node, the outer lists of `outerLists` over every `project` node for fusion and
pruning (`Probe.ofRuleAtAny`, since an outer list changes the schema), and every
`project p es` rebuilt over `p ∪ p` for the push through `UNION ALL`.

The join condition rules are run on every inner join rebuilt with its condition
replaced by `FALSE` and by `NULL` (`rejectingJoins`), and conjoined with another
predicate (`conjoinedJoins`). The `UNION ALL` rules are run on unions built at
every node (`unionsOf`, `leftNestedUnions`), `distinct` idempotence on `δ(δ(p))`
at every node `p`, and `distinct` over `values` on `δ` of every `values` node,
on which the rule fires when it has at most one row. -/
def probes : List (Probe D) :=
  [ .ofRule "filterSplit" .refinesRemoveErr filterSplit
  , .ofRule "filterSplitEquiv" .equiv filterSplitEquiv
  , .ofRule "filterMerge" .equiv filterMerge
  , .ofRule "filterComm" .refinesRemoveErr filterComm
  , .ofRule "filterCommEquiv" .equiv filterCommEquiv
  , .ofRule "filterTrue" .equiv filterTrue
  , .ofRule "filterFalse" .refinesRemoveErr filterFalse
  , .ofRule "filterFalseEquiv" .equiv filterFalseEquiv
  , .ofRule "filterPushUnion" .equiv filterPushUnion
  , .ofRule "filterIntoJoin" .equiv filterIntoJoin
  , .ofRule "filterPushJoinLeft" .refinesRemoveErr filterPushJoinLeft
  , .ofRule "filterPushJoinLeftEquiv" .equiv filterPushJoinLeftEquiv
  , .ofRule "filterPushJoinRight" .refinesRemoveErr filterPushJoinRight
  , .ofRule "filterPushJoinRightEquiv" .equiv filterPushJoinRightEquiv
  , .ofRule "filterPushDistinct" .refines filterPushDistinct
  , .ofRule "filterPushDistinctEquiv" .equiv filterPushDistinctEquiv
  , .ofRule "filterPushProject" .refinesRemoveErr filterPushProject
  , .ofRule "filterPushProjectEquiv" .equiv filterPushProjectEquiv
  , .ofRule "joinComm" .equiv joinComm
  , .ofRule "joinAssocRight" .refinesRemoveErr joinAssocRight
  , .ofRule "joinAssocRightEquiv" .equiv joinAssocRightEquiv
  , .ofRule "joinAssocLeft" .refinesRemoveErr joinAssocLeft
  , .ofRule "joinAssocLeftEquiv" .equiv joinAssocLeftEquiv
  , .ofRule "joinFalse" .refinesRemoveErr joinFalse
  , .ofRule "joinFalseEquiv" .equiv joinFalseEquiv
  , .ofRule "joinCondSplit" .refinesRemoveErr joinCondSplit
  , .ofRule "joinCondSplitEquiv" .equiv joinCondSplitEquiv
  , .ofRule "unionComm" .equiv unionComm
  , .ofRule "unionAssoc" .equiv unionAssoc
  , .ofRule "unionEmpty" .equiv unionEmpty
  , .ofRule "distinctIdem" .equiv distinctIdem
  , .ofRule "distinctValues" .equiv distinctValues
  , .ofRule "projectId" .equiv projectId
  , .ofRule "projectFuse" .refinesRemoveErr projectFuse
  , .ofRule "projectFuseEquiv" .equiv projectFuseEquiv
  , .ofRule "projectPruneEquiv" .equiv projectPruneEquiv
  , .ofRule "projectPushUnion" .equiv projectPushUnion
  , .ofExprRule "andComm" .equiv andComm
  , .ofExprRule "orComm" .equiv orComm
  , .ofExprRule "andAssoc" .equiv andAssoc
  , .ofExprRule "orAssoc" .equiv orAssoc
  , .ofExprRule "notAnd" .equiv notAnd
  , .ofExprRule "notOr" .equiv notOr
  , .ofExprRule "notNot" .equiv notNot
  , .ofExprRule "andTrue" .equiv andTrue
  , .ofExprRule "orFalse" .equiv orFalse
  , .ofExprRule "andFalse" .refinesRemoveErr andFalse
  , .ofExprRule "andFalseEquiv" .equiv andFalseEquiv
  , .ofExprRule "orTrue" .refinesRemoveErr orTrue
  , .ofExprRule "orTrueEquiv" .equiv orTrueEquiv
  , .ofExprRule "iteLit" .equiv iteLit
  , .ofExprRule "coalesceNull" .equiv coalesceNull
  , .ofExprRule "coalesceAssoc" .equiv coalesceAssoc
  , .ofExprRule "coalesceNotNull" .equiv coalesceNotNull
  , .ofExprRule "isNullNotNull" .refinesRemoveErr isNullNotNull
  , .ofExprRule "isNullNotNullEquiv" .equiv isNullNotNullEquiv
  , .ofPredicateLaw "and_self" .equiv fun e => [(.and e e, e)]
  , .ofPredicateLaw "or_self" .equiv fun e => [(.or e e, e)]
  , .ofPredicateLaw "coalesce_self" .equiv fun e => [(.coalesce e e, e)]
  , .ofPredicateLaw "ite_self" .refinesRemoveErr fun e => [(.ite e e e, e)]
  , .ofPredicateLaw "ite_self_equiv" .equiv fun e => if e.errorFree then [(.ite e e e, e)] else []
  , .ofPredicateLaw "and_true" .equiv fun e => [(.and e (lit true), e), (.and (lit true) e, e)]
  , .ofPredicateLaw "or_false" .equiv fun e => [(.or e (lit false), e), (.or (lit false) e, e)]
  , .ofPredicateLaw "and_false" .refinesRemoveErr fun e =>
      [(.and e (lit false), lit false), (.and (lit false) e, lit false)]
  , .ofPredicateLaw "and_false_equiv" .equiv fun e =>
      if e.errorFree then [(.and e (lit false), lit false), (.and (lit false) e, lit false)] else []
  , .ofPredicateLaw "or_true" .refinesRemoveErr fun e =>
      [(.or e (lit true), lit true), (.or (lit true) e, lit true)]
  , .ofPredicateLaw "or_true_equiv" .equiv fun e =>
      if e.errorFree then [(.or e (lit true), lit true), (.or (lit true) e, lit true)] else []
  , .ofPredicateLaw "not_or" .equiv fun e =>
      [(.not (.or e (.isNull e)), .and (.not e) (.not (.isNull e)))]
  , .ofPredicateLaw "ite_lit" .equiv fun e =>
      [(.ite (lit true) e (.not e), e), (.ite (lit false) (.not e) e, e), (.ite (.lit none) (.not e) e, e)]
  , .ofPredicateLaw "coalesce_null" .equiv fun e => [(.coalesce (.lit none) e, e), (.coalesce e (.lit none), e)]
  , .ofPredicateLaw "coalesce_assoc" .equiv fun e =>
      [(.coalesce (.coalesce e (.not e)) (.isNull e), .coalesce e (.coalesce (.not e) (.isNull e)))]
  , .ofRuleAt "filter_comm" .refinesRemoveErr filterComm stackedFilters
  , .ofRuleAt "filter_comm_equiv" .equiv filterCommEquiv stackedFilters
  , .ofRuleAt "filter_true" .equiv filterTrue fun p => [.filter p (lit true)]
  , .ofRuleAt "filter_false" .refinesRemoveErr filterFalse fun p =>
      [.filter p (lit false), .filter p (.lit none)]
  , .ofRuleAt "filter_false_equiv" .equiv filterFalseEquiv fun p =>
      [.filter p (lit false), .filter p (.lit none)]
  , .ofRuleAt "filter_union" .equiv filterPushUnion filteredUnions
  , .ofRuleAt "filter_join" .equiv filterIntoJoin fun p => filteredJoins true p ++ filteredJoins false p
  , .ofRuleAt "filter_join_left" .refinesRemoveErr filterPushJoinLeft (filteredJoins true)
  , .ofRuleAt "filter_join_left_equiv" .equiv filterPushJoinLeftEquiv (filteredJoins true)
  , .ofRuleAt "filter_join_right" .refinesRemoveErr filterPushJoinRight (filteredJoins false)
  , .ofRuleAt "filter_join_right_equiv" .equiv filterPushJoinRightEquiv (filteredJoins false)
  , .ofRuleAt "filter_distinct" .refines filterPushDistinct filteredDistincts
  , .ofRuleAt "filter_distinct_equiv" .equiv filterPushDistinctEquiv filteredDistincts
  , .ofRuleAt "filter_project" .refinesRemoveErr filterPushProject filteredProjects
  , .ofRuleAt "filter_project_equiv" .equiv filterPushProjectEquiv filteredProjects
  , { name := "filter_partition", relation := .refinesRemoveErr, pairs := partitionPairs false }
  , { name := "filter_partition_refines", relation := .refines, pairs := partitionPairs true }
  , .ofRuleAt "project_id" .equiv projectId fun p => [.project p (Exprs.ofCols (Cols.id _))]
  , .ofRuleAtAny "project_fuse" .refinesRemoveErr projectFuse stackedProjects
  , .ofRuleAtAny "project_fuse_equiv" .equiv projectFuseEquiv stackedProjects
  , .ofRuleAtAny "project_prune_equiv" .equiv projectPruneEquiv stackedProjects
  , .ofRuleAt "project_union" .equiv projectPushUnion fun
      | .project p es => [.project (.setOp .union true p p) es]
      | _ => []
  , .ofRuleAt "join_false" .refinesRemoveErr joinFalse rejectingJoins
  , .ofRuleAt "join_false_equiv" .equiv joinFalseEquiv rejectingJoins
  , .ofRuleAt "join_cond_split" .refinesRemoveErr joinCondSplit conjoinedJoins
  , .ofRuleAt "join_cond_split_equiv" .equiv joinCondSplitEquiv conjoinedJoins
  , .ofRuleAt "union_comm" .equiv unionComm unionsOf
  , .ofRuleAt "union_assoc" .equiv unionAssoc leftNestedUnions
  , .ofRuleAt "union_empty" .equiv unionEmpty unionsOf
  , .ofRuleAt "distinct_idem" .equiv distinctIdem fun p => [.distinct (.distinct p)]
  , .ofRuleAt "distinct_values" .equiv distinctValues fun
      | .values rs => [.distinct (.values rs)]
      | _ => []
  ]
where
  /-- The Boolean literal `b`. -/
  lit {Γ : Ctx D} (b : Bool) : Expr D Γ D.boolTy := .lit (some (D.ofBool b))

/-- Every node of a plan, in pre-order: the plan itself first, then the nodes of
its children from left to right. A node's position in this list is its index in
the report. -/
def Plan.nodes {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → List (Σ s, Plan D Γ s)
  | _, .scan t => [⟨_, .scan t⟩]
  | _, .values rs => [⟨_, .values rs⟩]
  | _, .filter p e => ⟨_, .filter p e⟩ :: Plan.nodes p
  | _, .project p es => ⟨_, .project p es⟩ :: Plan.nodes p
  | _, .distinct p => ⟨_, .distinct p⟩ :: Plan.nodes p
  | _, .join k l r c => ⟨_, .join k l r c⟩ :: (Plan.nodes l ++ Plan.nodes r)
  | _, .setOp op all l r => ⟨_, .setOp op all l r⟩ :: (Plan.nodes l ++ Plan.nodes r)

/-- The number of rows of a `values` plan. -/
def Rows.count {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Nat
  | .nil => 0
  | .cons _ rs => Rows.count rs + 1

/-- An upper bound on the row count of a plan's output, and the largest such bound
over its nodes: the rule of `RawPlan.bound` (`Runner/Handler.lean`) on the typed
plan, so that a rewritten plan, which has no raw form, is bounded the same way. A
scan has its table's size, `values` its row count, a join the product of its
inputs, a union the sum; `filter`, `project` and `distinct` have their input's
bound. -/
def Plan.rowBound (size : String → Nat) {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Nat × Nat
  | _, .scan t => (size t.name, size t.name)
  | _, .values rs => (Rows.count rs, Rows.count rs)
  | _, .filter p _ => Plan.rowBound size p
  | _, .project p _ => Plan.rowBound size p
  | _, .distinct p => Plan.rowBound size p
  | _, .join _ l r _ =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    (a * b, max (a * b) (max ma mb))
  | _, .setOp _ _ l r =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    (a + b, max (a + b) (max ma mb))

/-- A rendered row: its JSON encoding, which is what rows are compared by, and its
values. -/
abbrev RenderedRow := String × List Json

/-- A plan's outcome as the checker compares it: the runtime error, or the rows,
rendered and sorted by encoding, so that two bags are equal exactly when their
encodings are equal lists. -/
abbrev Outcome := Except Unit (List RenderedRow)

/-- The outcome of an evaluation, rendered by `render` and sorted. -/
def Outcome.of (render : {s : Schema D} → Row D s → List Json) {s : Schema D}
    (r : Except Unit (List (Row D s))) : Outcome :=
  r.map fun rows =>
    (rows.map fun row => let vals := render row; ((Json.arr vals.toArray).compress, vals)).mergeSort
      fun x y => decide (x.1 ≤ y.1)

/-- Whether the rewritten plan's outcome `b` is allowed by `rel` given the
original's outcome `a`: both errors hold; an error removed holds for
`refinesRemoveErr` only; an error introduced never holds; two results must be
equal as bags. -/
def Relation.holds : Relation → Outcome → Outcome → Bool
  | _, .error _, .error _ => true
  | .refinesRemoveErr, .error _, .ok _ => true
  | .refines, .error _, .ok _ => false
  | .equiv, .error _, .ok _ => false
  | _, .ok _, .error _ => false
  | _, .ok a, .ok b => a.map (·.1) == b.map (·.1)

/-- The two sides of a bag difference of sorted rendered rows: the rows of `a`
missing from `b`, and those of `b` missing from `a`, counting multiplicity.
`fuel` bounds the walk; the caller passes the sum of the lengths, which suffices. -/
def bagDiff : Nat → List RenderedRow → List RenderedRow → List (List Json) × List (List Json)
  | 0, a, b => (a.map (·.2), b.map (·.2))
  | _ + 1, [], b => ([], b.map (·.2))
  | _ + 1, a, [] => (a.map (·.2), [])
  | n + 1, x :: xs, y :: ys =>
    if x.1 < y.1 then
      let (l, r) := bagDiff n xs (y :: ys)
      (x.2 :: l, r)
    else if y.1 < x.1 then
      let (l, r) := bagDiff n (x :: xs) ys
      (l, y.2 :: r)
    else bagDiff n xs ys

/-- The most rows a violation shows of each side. -/
def sampleRows : Nat := 5

/-- The most violations listed for one query; every violation is counted. -/
def maxViolations : Nat := 10

/-- An outcome as JSON: `{"error":null}`, or the row count and up to
`sampleRows` rows of `sample`. -/
def Outcome.toJson (sample : List (List Json)) : Outcome → Json
  | .error _ => Json.mkObj [("error", .null)]
  | .ok rows => Json.mkObj [("rows", Json.mkObj [("count", .num rows.length),
      ("sample", .arr ((sample.take sampleRows).map fun r => Json.arr r.toArray).toArray)])]

/-- Both outcomes of a violation as JSON. When both are results, each side's
sample is the rows it has and the other side lacks, counting multiplicity, so the
difference is what is shown; otherwise a result's sample is its first rows. -/
def violationOutcomes (a b : Outcome) : Json × Json :=
  match a, b with
  | .ok ra, .ok rb =>
    let (da, db) := bagDiff (ra.length + rb.length) ra rb
    (a.toJson da, b.toJson db)
  | _, _ =>
    let rows : Outcome → List (List Json)
      | .ok r => r.map (·.2)
      | .error _ => []
    (a.toJson (rows a), b.toJson (rows b))

/-- What one probe did over one query: comparisons made, comparisons skipped by
the row limit, and comparisons that violated the probe's relation (a subset of
those made). -/
structure Tally where
  name : String
  relation : Relation
  checked : Nat
  skipped : Nat
  violated : Nat

/-- A comparison that violated its probe's relation, at the node of the given
pre-order index (`Plan.nodes`). -/
structure Violation where
  probe : String
  relation : Relation
  node : Nat
  original : Json
  rewritten : Json

/-- The result of falsifying one query: a tally for every probe, in registry order
(a probe that never fired has zero counts), and the first `maxViolations`
violations. -/
structure Report where
  tallies : Array Tally
  violations : Array Violation

/-- Falsify `probes` over every node of `plan`, evaluating with `exec` under
statement environment `env` and database `db`.

A comparison is skipped, and counted as skipped, when the largest intermediate row
count of either side, bounded by `Plan.rowBound` with table sizes `size`, exceeds
`maxRows`: `exec` materializes cross products, and a rewrite such as join
reassociation can enlarge an intermediate result. A node is evaluated at most
once, and only when some probe compares something with it within the limit. -/
def falsify (render : {s : Schema D} → Row D s → List Json) (env : D.Env) (db : DB D)
    (size : String → Nat) (maxRows : Nat) (probes : List (Probe D)) {s : Schema D}
    (plan : Plan D [] s) : Report := Id.run do
  let mut tallies : Array Tally := (probes.map fun pr =>
    { name := pr.name, relation := pr.relation, checked := 0, skipped := 0, violated := 0 }).toArray
  let mut violations : Array Violation := #[]
  for (⟨_, p⟩, node) in (Plan.nodes plan).zipIdx do
    let evalOf {s : Schema D} (q : Plan D [] s) : Outcome := Outcome.of render (exec env db .nil q)
    let within {s : Schema D} (q : Plan D [] s) : Bool := (Plan.rowBound size q).2 ≤ maxRows
    let here := Thunk.mk fun _ => evalOf p
    for (pr, k) in probes.zipIdx do
      -- Each comparison: whether both sides are within the limit, and how to evaluate
      -- them. A pair's sides may have another schema than the node, so they are kept as
      -- their bounds and evaluations rather than as plans.
      let comparisons : List (Bool × (Unit → Outcome) × (Unit → Outcome)) :=
        (pr.rewrites p).map (fun b =>
          (within p && within b, fun (_ : Unit) => here.get, fun (_ : Unit) => evalOf b)) ++
        (pr.pairs p).map fun ⟨_, a, b⟩ =>
          (within a && within b, fun (_ : Unit) => evalOf a, fun (_ : Unit) => evalOf b)
      for (ok, evalA, evalB) in comparisons do
        unless ok do
          tallies := tallies.modify k fun t => { t with skipped := t.skipped + 1 }
          continue
        let ra := evalA ()
        let rb := evalB ()
        let held := pr.relation.holds ra rb
        tallies := tallies.modify k fun t =>
          { t with checked := t.checked + 1, violated := t.violated + (if held then 0 else 1) }
        if !held && violations.size < maxViolations then
          let (original, rewritten) := violationOutcomes ra rb
          violations := violations.push
            { probe := pr.name, relation := pr.relation, node, original, rewritten }
  return { tallies, violations }

/-- A report as JSON: `{"probes": [...], "violations": [...]}`. -/
def Report.toJson (r : Report) : Json :=
  Json.mkObj
    [ ("probes", .arr (r.tallies.map fun t => Json.mkObj
        [ ("name", .str t.name), ("relation", .str t.relation.name), ("checked", .num t.checked)
        , ("skipped", .num t.skipped), ("violated", .num t.violated) ]))
    , ("violations", .arr (r.violations.map fun v => Json.mkObj
        [ ("probe", .str v.probe), ("relation", .str v.relation.name), ("node", .num v.node)
        , ("original", v.original), ("rewritten", v.rewritten) ])) ]

end Sqlemma.Runner
