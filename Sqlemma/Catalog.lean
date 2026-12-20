module

public import Sqlemma.Core.Eq
public import Sqlemma.Rewrite.Aggregate
public import Sqlemma.Rewrite.Boolean
public import Sqlemma.Rewrite.Decorrelate
public import Sqlemma.Rewrite.DepJoin
public import Sqlemma.Rewrite.DepJoinPush
public import Sqlemma.Rewrite.Distinct
public import Sqlemma.Rewrite.Filter
public import Sqlemma.Rewrite.Join
public import Sqlemma.Rewrite.JoinElim
public import Sqlemma.Rewrite.LetRec
public import Sqlemma.Rewrite.LetRel
public import Sqlemma.Rewrite.Limit
public import Sqlemma.Rewrite.OuterJoin
public import Sqlemma.Rewrite.Project
public import Sqlemma.Rewrite.SetOp
public import Sqlemma.Rewrite.Subquery
public import Sqlemma.Rewrite.Union
public import Sqlemma.Rewrite.Window

/-!
# Rule catalog and path application

Packages every verified rewrite rule in `Rewrite/` into a named catalog
(`SPEC.md` §8.3), together with `applyAt` for applying a rule at a specific
sub-plan node addressed by a `Path`.

`CatalogSound.lean` proves `applyAt_sound` (by congruence) and `catalog_sound`
(every entry in `catalog C` satisfies the `Guarantee` it emits under `C`).

**Ceiling of `Path`:** `Path` addresses child plan inputs (`input`, `left`,
`right`, `bound`, `step`, `body`, `child`), matching `Rule.below`; it does not descend into
`scalar` or `quant` subqueries inside expressions. *Upgrade path:* add
expression-position steps to `Step` and extend `applyAt` and `applyAt_sound`
via `scalar_congr` and `quant_congr`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Paths and targeted rule application -/

/-- One step down from a plan node to one of its child plans. -/
inductive Step where
  /-- The single input of `filter`, `project`, `distinct`, `limit`, `aggregate`, or `window`. -/
  | input
  /-- The left input of `join`, `setOp`, or `depJoin`. -/
  | left
  /-- The right input of `join`, `setOp`, or `depJoin`. -/
  | right
  /-- The bound plan of `letRel` or the base plan of `letRec`. -/
  | bound
  /-- The recursive step plan of `letRec`. -/
  | step
  /-- The body plan of `letRel` or `letRec`. -/
  | body
  /-- The `idx`-th child plan of `opaquePlan` (0-based). -/
  | child (idx : Nat)
  deriving DecidableEq, Repr

/-- A path from a plan's root to a descendant plan node (`[]` is the root). -/
abbrev Path := List Step

/-- The result of applying a rule at a `Path` in a plan (`SPEC.md` §8.3). -/
inductive ApplyResult (D : Dialect) (Γ : Ctx D) (s : Schema D) where
  /-- The path reached a node and the rule fired, returning `plan` certified at `guarantee`. -/
  | applied (plan : Plan D Γ s) (guarantee : Guarantee)
  /-- The path reached a node, but the rule returned `none`. -/
  | noMatch
  /-- The path did not match the structure of the plan. -/
  | badPath

/-- Map a plan-rebuilding function over an `ApplyResult`, preserving `noMatch` and `badPath`. -/
def ApplyResult.map {Γ₁ Γ₂ : Ctx D} {s₁ s₂ : Schema D}
    (f : Plan D Γ₁ s₁ → Plan D Γ₂ s₂) : ApplyResult D Γ₁ s₁ → ApplyResult D Γ₂ s₂
  | .applied q g => .applied (f q) g
  | .noMatch => .noMatch
  | .badPath => .badPath

/-- Apply `f` to the `idx`-th child plan of `ps`, rebuilding the enclosing plan
with `rebuild`. Returns `.badPath` when `idx` is out of range. -/
def applyAtPlans {Γ : Ctx D} {out : Schema D}
    (f : {s : Schema D} → Plan D Γ s → ApplyResult D Γ s) :
    Nat → {ss : List (Schema D)} → Plans D Γ ss → (Plans D Γ ss → Plan D Γ out) →
    ApplyResult D Γ out
  | _, _, .nil, _ => .badPath
  | 0, _, .cons p ps, rebuild => (f p).map fun p' => rebuild (.cons p' ps)
  | idx + 1, _, .cons p ps, rebuild =>
    applyAtPlans f idx ps fun ps' => rebuild (.cons p ps')

/-- Apply rule `r` at the descendant node addressed by `path` (`SPEC.md` §8.3).
Returns `.applied q g` when `path` is valid and `r` fires at that node,
`.noMatch` when `path` is valid and `r` returns `none`, and `.badPath` when
`path` does not match the plan's tree shape. Sound by congruence
(`applyAt_sound`). -/
def applyAt : Path → Rule D → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s → ApplyResult D Γ s
  | [], r, _, _, p =>
    match r p with
    | some (q, g) => .applied q g
    | none => .noMatch
  | .input :: rest, r, _, _, .filter p e => (applyAt rest r p).map fun p' => .filter p' e
  | .input :: rest, r, _, _, .project p es => (applyAt rest r p).map fun p' => .project p' es
  | .input :: rest, r, _, _, .distinct p => (applyAt rest r p).map fun p' => .distinct p'
  | .input :: rest, r, _, _, .limit p ks f o => (applyAt rest r p).map fun p' => .limit p' ks f o
  | .input :: rest, r, _, _, .aggregate p g aggs =>
    (applyAt rest r p).map fun p' => .aggregate p' g aggs
  | .input :: rest, r, _, _, .window p calls =>
    (applyAt rest r p).map fun p' => .window p' calls
  | .left :: rest, r, _, _, .join k l r' c => (applyAt rest r l).map fun l' => .join k l' r' c
  | .right :: rest, r, _, _, .join k l r' c => (applyAt rest r r').map fun r'' => .join k l r'' c
  | .left :: rest, r, _, _, .setOp op all l r' =>
    (applyAt rest r l).map fun l' => .setOp op all l' r'
  | .right :: rest, r, _, _, .setOp op all l r' =>
    (applyAt rest r r').map fun r'' => .setOp op all l r''
  | .left :: rest, r, _, _, .depJoin k l r' c =>
    (applyAt rest r l).map fun l' => .depJoin k l' r' c
  | .right :: rest, r, _, _, .depJoin k l r' c =>
    (applyAt rest r r').map fun r'' => .depJoin k l r'' c
  | .bound :: rest, r, _, _, .letRel b body => (applyAt rest r b).map fun b' => .letRel b' body
  | .body :: rest, r, _, _, .letRel b body => (applyAt rest r body).map fun body' => .letRel b body'
  | .bound :: rest, r, _, _, .letRec all base step body =>
    (applyAt rest r base).map fun base' => .letRec all base' step body
  | .step :: rest, r, _, _, .letRec all base step body =>
    (applyAt rest r step).map fun step' => .letRec all base step' body
  | .body :: rest, r, _, _, .letRec all base step body =>
    (applyAt rest r body).map fun body' => .letRec all base step body'
  | .child idx :: rest, r, _, _, .opaquePlan op ps =>
    applyAtPlans (applyAt rest r) idx ps (.opaquePlan op)
  | _ :: _, _, _, _, _ => .badPath

/-! ## Rule catalog -/

/-- Coarse category of a catalog rule for grouped exploration (`expandAt`). -/
inductive RuleGroup where
  | alwaysWin
  | joinReorder
  | filterPlacement
  | decorrelate
  | outerToInner
  | setOp
  | aggregate
  | limit
  deriving DecidableEq, Repr

/-- One entry in the verified rule catalog (`SPEC.md` §8.3): a rule's name,
its `RuleGroup`, and its schema-preserving rewrite function, which returns its
certified `Guarantee`. -/
structure CatalogEntry (D : Dialect) where
  name : String
  group : RuleGroup
  rule : Rule D

/-- Construct a catalog entry for an expression rule lifted to plans by
`Plan.rewriteExpr`. -/
def CatalogEntry.expr (name : String) (group : RuleGroup) (r : ExprRule D) : CatalogEntry D :=
  { name, group, rule := Plan.rewriteExpr r }

/-- The catalog of all verified rewrite rules in `Rewrite/`, parameterized by the
active integrity constraints `C` (`SPEC.md` §8.3). Every entry is proved sound
under `C` in `catalog_sound`. -/
def catalog (C : List (Constraint D)) : List (CatalogEntry D) :=
  [ -- Filter
    ⟨"filterSplit", .filterPlacement, filterSplit⟩
  , ⟨"filterMerge", .filterPlacement, filterMerge⟩
  , ⟨"filterComm", .filterPlacement, filterComm⟩
  , ⟨"filterCommSubquery", .alwaysWin, filterCommSubquery⟩
  , ⟨"filterTrue", .alwaysWin, filterTrue⟩
  , ⟨"filterFalse", .alwaysWin, filterFalse⟩
  , ⟨"filterIsNullNotNull", .alwaysWin, filterIsNullNotNull C⟩
  , ⟨"filterRedundantEq", .alwaysWin, filterRedundantEq⟩
  , ⟨"filterEqRewrite", .alwaysWin, filterEqRewrite⟩
  , ⟨"filterPushUnion", .filterPlacement, filterPushUnion⟩
  , ⟨"filterIntoJoin", .filterPlacement, filterIntoJoin⟩
  , ⟨"filterPushJoinLeft", .filterPlacement, filterPushJoinLeft⟩
  , ⟨"filterPushJoinRight", .filterPlacement, filterPushJoinRight⟩
  , ⟨"filterPullJoinLeft", .filterPlacement, filterPullJoinLeft⟩
  , ⟨"filterPullJoinRight", .filterPlacement, filterPullJoinRight⟩
  , ⟨"filterPushLeftJoinLeft", .filterPlacement, filterPushLeftJoinLeft⟩
  , ⟨"filterPushSemiAntiLeft", .filterPlacement, filterPushSemiAntiLeft⟩
  , ⟨"filterPushDistinct", .filterPlacement, filterPushDistinct⟩
  , ⟨"filterPushProject", .filterPlacement, filterPushProject⟩
    -- Join & outer join & join elimination
  , ⟨"joinComm", .joinReorder, joinComm⟩
  , ⟨"joinAssocRight", .joinReorder, joinAssocRight⟩
  , ⟨"joinAssocLeft", .joinReorder, joinAssocLeft⟩
  , ⟨"joinFalse", .alwaysWin, joinFalse⟩
  , ⟨"joinCondSplit", .filterPlacement, joinCondSplit⟩
  , ⟨"joinCondToFilter", .filterPlacement, joinCondToFilter⟩
  , ⟨"leftJoinToInner", .outerToInner, leftJoinToInner⟩
  , ⟨"fullJoinToLeft", .outerToInner, fullJoinToLeft⟩
  , ⟨"leftJoinElimUnique", .alwaysWin, leftJoinElimUnique C⟩
  , ⟨"innerJoinElimFK", .alwaysWin, innerJoinElimFK C⟩
  , ⟨"leftJoinToInnerFK", .outerToInner, leftJoinToInnerFK C⟩
  , ⟨"innerJoinUniqueToSemi", .decorrelate, innerJoinUniqueToSemi C⟩
  , ⟨"leftJoinNullToAnti", .decorrelate, leftJoinNullToAnti C⟩
  , ⟨"semiAntiDropDistinct", .decorrelate, semiAntiDropDistinct⟩
  , ⟨"semiAntiPullProjectRight", .decorrelate, semiAntiPullProjectRight⟩
  , ⟨"semiAntiPullFilterRight", .decorrelate, semiAntiPullFilterRight⟩
  , ⟨"semiAntiPullJoinLeft", .decorrelate, semiAntiPullJoinLeft⟩
  , ⟨"semiAntiPullJoinRight", .decorrelate, semiAntiPullJoinRight⟩
  , ⟨"aggInnerJoinUniqueToSemi", .decorrelate, aggInnerJoinUniqueToSemi C⟩
    -- Union & set operations
  , ⟨"unionComm", .setOp, unionComm⟩
  , ⟨"unionAssoc", .setOp, unionAssoc⟩
  , ⟨"unionEmpty", .setOp, unionEmpty⟩
  , ⟨"unionDistinctComm", .setOp, unionDistinctComm⟩
  , ⟨"unionDistinctAssoc", .setOp, unionDistinctAssoc⟩
  , ⟨"unionDistinctEmpty", .setOp, unionDistinctEmpty⟩
  , ⟨"unionDistinctSelf", .setOp, unionDistinctSelf⟩
  , ⟨"intersectComm", .setOp, intersectComm⟩
  , ⟨"intersectAssoc", .setOp, intersectAssoc⟩
  , ⟨"intersectEmpty", .setOp, intersectEmpty⟩
  , ⟨"intersectDistinctSelf", .setOp, intersectDistinctSelf⟩
  , ⟨"exceptEmptyRight", .setOp, exceptEmptyRight⟩
  , ⟨"exceptEmptyLeft", .setOp, exceptEmptyLeft⟩
  , ⟨"exceptSelf", .setOp, exceptSelf⟩
  , ⟨"distinctSetOpAbsorb", .setOp, distinctSetOpAbsorb⟩
    -- Distinct
  , ⟨"distinctIdem", .alwaysWin, distinctIdem⟩
  , ⟨"distinctValues", .alwaysWin, distinctValues⟩
  , ⟨"distinctUnique", .alwaysWin, distinctUnique C⟩
    -- Aggregate
  , ⟨"filterPushAggregate", .filterPlacement, filterPushAggregate⟩
  , ⟨"aggKeysNoCalls", .aggregate, aggKeysNoCalls C⟩
  , ⟨"aggUniqueSimplify", .aggregate, aggUniqueSimplify C⟩
  , ⟨"aggDupInsensitiveDrop", .aggregate, aggDupInsensitiveDrop⟩
  , ⟨"aggProjectCols", .aggregate, aggProjectCols⟩
  , ⟨"aggEmptyValues", .aggregate, aggEmptyValues⟩
  , ⟨"aggDistinctDrop", .aggregate, aggDistinctDrop⟩
    -- Limit
  , ⟨"limitZero", .limit, limitZero⟩
  , ⟨"limitNoneZero", .limit, limitNoneZero⟩
  , ⟨"limitProject", .limit, limitProject⟩
  , ⟨"limitPushUnionAll", .limit, limitPushUnionAll⟩
    -- Project
  , ⟨"projectId", .alwaysWin, projectId⟩
  , ⟨"projectFuse", .alwaysWin, projectFuse⟩
  , ⟨"projectPrune", .alwaysWin, projectPrune⟩
  , ⟨"projectPushUnion", .alwaysWin, projectPushUnion⟩
  , ⟨"projectPullJoinLeft", .joinReorder, projectPullJoinLeft⟩
  , ⟨"projectPullJoinRight", .joinReorder, projectPullJoinRight⟩
  , ⟨"projectPullSemiAntiLeft", .joinReorder, projectPullSemiAntiLeft⟩
    -- Subqueries, dependent joins & decorrelation
  , ⟨"filterQuantToDepJoin", .decorrelate, filterQuantToDepJoin⟩
  , ⟨"subqueryToDepJoin", .decorrelate, subqueryToDepJoin⟩
  , ⟨"depJoinToJoin", .decorrelate, depJoinToJoin⟩
  , ⟨"singleToLeft", .decorrelate, singleToLeft C⟩
  , ⟨"antiNAToAnti", .decorrelate, antiNAToAnti C⟩
  , ⟨"iteTrueFalseCond", .alwaysWin, iteTrueFalseCond⟩
  , ⟨"quantFilterToJoin", .decorrelate, quantFilterToJoin⟩
  , ⟨"depJoinFilter", .decorrelate, depJoinFilter⟩
  , ⟨"depJoinProject", .decorrelate, depJoinProject⟩
  , ⟨"depJoinDomain", .decorrelate, depJoinDomain C⟩
  , ⟨"depJoinAggregate", .decorrelate, depJoinAggregate C⟩
  , ⟨"depJoinSetOp", .decorrelate, depJoinSetOp C⟩
  , ⟨"depJoinDistinct", .decorrelate, depJoinDistinct C⟩
  , ⟨"depJoinProjectExprs", .decorrelate, depJoinProjectExprs⟩
  , ⟨"depJoinJoin", .decorrelate, depJoinJoin⟩
  , ⟨"depJoinValues", .decorrelate, depJoinValues⟩
  , ⟨"decorrelate", .decorrelate, decorrelate C 200⟩
    -- Boolean, CASE, COALESCE, IS NULL (lifted to plans)
  , .expr "andComm" .alwaysWin andComm
  , .expr "orComm" .alwaysWin orComm
  , .expr "andAssoc" .alwaysWin andAssoc
  , .expr "orAssoc" .alwaysWin orAssoc
  , .expr "andSwap" .alwaysWin andSwap
  , .expr "orSwap" .alwaysWin orSwap
  , .expr "eqComm" .alwaysWin eqComm
  , .expr "notDistinctComm" .alwaysWin notDistinctComm
  , .expr "notAnd" .alwaysWin notAnd
  , .expr "notOr" .alwaysWin notOr
  , .expr "notNot" .alwaysWin notNot
  , .expr "andTrue" .alwaysWin andTrue
  , .expr "orFalse" .alwaysWin orFalse
  , .expr "andFalse" .alwaysWin andFalse
  , .expr "orTrue" .alwaysWin orTrue
  , .expr "andSelf" .alwaysWin andSelf
  , .expr "orSelf" .alwaysWin orSelf
  , .expr "iteLit" .alwaysWin iteLit
  , .expr "iteSelf" .alwaysWin iteSelf
  , .expr "iteIsNullToCoalesce" .alwaysWin iteIsNullToCoalesce
  , .expr "iteNullIfSelf" .alwaysWin iteNullIfSelf
  , .expr "iteNestedSameCond" .alwaysWin iteNestedSameCond
  , .expr "iteNotCond" .alwaysWin iteNotCond
  , .expr "coalesceNull" .alwaysWin coalesceNull
  , .expr "coalesceAssoc" .alwaysWin coalesceAssoc
  , .expr "coalesceNotNull" .alwaysWin coalesceNotNull
  , .expr "coalesceSelf" .alwaysWin coalesceSelf
  , .expr "isNullNotNull" .alwaysWin isNullNotNull
  , .expr "constFold" .alwaysWin constFold
  , .expr "neToNotEq" .alwaysWin neToNotEq
    -- CTEs (`letRel`), window functions (`window`), and recursive CTEs (`letRec`)
  , ⟨"letRelId", .alwaysWin, letRelId⟩
  , ⟨"letRelUnused", .alwaysWin, letRelUnused⟩
  , ⟨"letRelInline", .alwaysWin, letRelInline⟩
  , ⟨"letRelAssoc", .alwaysWin, letRelAssoc⟩
  , ⟨"filterPushLetRel", .filterPlacement, filterPushLetRel⟩
  , ⟨"projectPushLetRel", .alwaysWin, projectPushLetRel⟩
  , ⟨"windowNil", .alwaysWin, windowNil⟩
  , ⟨"windowEmpty", .alwaysWin, windowEmpty⟩
  , ⟨"projectDropWindow", .alwaysWin, projectDropWindow⟩
  , ⟨"filterPushWindow", .filterPlacement, filterPushWindow⟩
  , ⟨"windowUniqueDropOrder", .alwaysWin, windowUniqueDropOrder C⟩
  , ⟨"windowUniqueDropPartition", .alwaysWin, windowUniqueDropPartition C⟩
  , ⟨"letRecUnused", .alwaysWin, letRecUnused⟩
  , ⟨"letRecEmptyBase", .alwaysWin, letRecEmptyBase⟩
  , ⟨"letRecEmptyStep", .alwaysWin, letRecEmptyStep⟩
  , ⟨"filterPushLetRec", .filterPlacement, filterPushLetRec⟩
  , ⟨"projectPushLetRec", .alwaysWin, projectPushLetRec⟩
  ]

/-- Look up a catalog entry by name. -/
def catalogLookup (C : List (Constraint D)) (name : String) : Option (CatalogEntry D) :=
  (catalog C).find? fun e => e.name == name

/-! ## Trace verification and 1-step expansion -/

/-- Outcome of replaying a rewrite trace from `before` to `after`. -/
inductive VerifyTraceResult where
  /-- Every step succeeded and the final plan matched `after`, certifying `g`. -/
  | certified (g : Guarantee)
  /-- Replay failed at 0-based `step` (or at the final equality check, where
  `step = steps.length`) with an explanatory `reason`. -/
  | failed (step : Nat) (reason : String)
  deriving DecidableEq, Repr

/-- Helper for `verifyTrace` tracking the 0-based step index, accumulated
weakest guarantee, and current plan against a precomputed catalog table. -/
def verifyTraceAux (table : List (CatalogEntry D)) {Γ : Ctx D} {s : Schema D}
    (after : Plan D Γ s) :
    Nat → Guarantee → Plan D Γ s → List (Path × String) → VerifyTraceResult
  | idx, accG, cur, [] =>
    if cur == after then .certified accG
    else .failed idx "final plan does not match target"
  | idx, accG, cur, (path, ruleName) :: rest =>
    match table.find? fun e => e.name == ruleName with
    | none => .failed idx s!"unknown rule `{ruleName}`"
    | some entry =>
      match applyAt path entry.rule cur with
      | .applied next g => verifyTraceAux table after (idx + 1) (accG.weaker g) next rest
      | .noMatch => .failed idx s!"rule `{ruleName}` did not match at path"
      | .badPath => .failed idx s!"invalid path for rule `{ruleName}`"

/-- Replay a sequence of `(path, ruleName)` rewrite steps starting from `before`
and check that the final plan equals `after`, returning the weakest certified
`Guarantee` across all steps (or `.failed step reason`). Sound by
`verifyTrace_sound`. -/
def verifyTrace (C : List (Constraint D)) (steps : List (Path × String))
    {Γ : Ctx D} {s : Schema D} (before after : Plan D Γ s) : VerifyTraceResult :=
  verifyTraceAux (catalog C) after 0 .equiv before steps

/-- One 1-step rewrite move produced by `expandAt`. -/
structure Move (D : Dialect) (Γ : Ctx D) (s : Schema D) where
  rule : String
  group : RuleGroup
  path : Path
  plan : Plan D Γ s
  guarantee : Guarantee

/-- Return all matching 1-step rewrites at `path` in `p` for catalog entries
whose `group ∈ groups` (or all catalog entries when `groups.isEmpty`).
Sound by `expandAt_sound`. -/
def expandAt (C : List (Constraint D)) (groups : List RuleGroup) (path : Path)
    {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : List (Move D Γ s) :=
  (catalog C).filterMap fun entry =>
    if groups.isEmpty || groups.contains entry.group then
      match applyAt path entry.rule p with
      | .applied q g =>
        some { rule := entry.name, group := entry.group, path, plan := q, guarantee := g }
      | .noMatch | .badPath => none
    else none

end Sqlemma
