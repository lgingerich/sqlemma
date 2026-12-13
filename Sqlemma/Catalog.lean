module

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
`right`, `bound`, `body`), matching `Rule.below`; it does not descend into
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

/-- One entry in the verified rule catalog (`SPEC.md` §8.3): a rule's name and
its schema-preserving rewrite function, which returns its certified `Guarantee`. -/
structure CatalogEntry (D : Dialect) where
  name : String
  rule : Rule D

/-- Construct a catalog entry for an expression rule lifted to plans by
`Plan.rewriteExpr`. -/
def CatalogEntry.expr (name : String) (r : ExprRule D) : CatalogEntry D :=
  { name, rule := Plan.rewriteExpr r }

/-- The catalog of all verified rewrite rules in `Rewrite/`, parameterized by the
active integrity constraints `C` (`SPEC.md` §8.3). Every entry is proved sound
under `C` in `catalog_sound`. -/
def catalog (C : List (Constraint D)) : List (CatalogEntry D) :=
  [ -- Filter
    ⟨"filterSplit", filterSplit⟩
  , ⟨"filterMerge", filterMerge⟩
  , ⟨"filterComm", filterComm⟩
  , ⟨"filterTrue", filterTrue⟩
  , ⟨"filterFalse", filterFalse⟩
  , ⟨"filterPushUnion", filterPushUnion⟩
  , ⟨"filterIntoJoin", filterIntoJoin⟩
  , ⟨"filterPushJoinLeft", filterPushJoinLeft⟩
  , ⟨"filterPushJoinRight", filterPushJoinRight⟩
  , ⟨"filterPushDistinct", filterPushDistinct⟩
  , ⟨"filterPushProject", filterPushProject⟩
    -- Join & outer join & join elimination
  , ⟨"joinComm", joinComm⟩
  , ⟨"joinAssocRight", joinAssocRight⟩
  , ⟨"joinAssocLeft", joinAssocLeft⟩
  , ⟨"joinFalse", joinFalse⟩
  , ⟨"joinCondSplit", joinCondSplit⟩
  , ⟨"leftJoinToInner", leftJoinToInner⟩
  , ⟨"fullJoinToLeft", fullJoinToLeft⟩
  , ⟨"leftJoinElimUnique", leftJoinElimUnique C⟩
  , ⟨"innerJoinElimFK", innerJoinElimFK C⟩
    -- Union & set operations
  , ⟨"unionComm", unionComm⟩
  , ⟨"unionAssoc", unionAssoc⟩
  , ⟨"unionEmpty", unionEmpty⟩
  , ⟨"unionDistinctComm", unionDistinctComm⟩
  , ⟨"unionDistinctAssoc", unionDistinctAssoc⟩
  , ⟨"unionDistinctEmpty", unionDistinctEmpty⟩
  , ⟨"unionDistinctSelf", unionDistinctSelf⟩
  , ⟨"intersectComm", intersectComm⟩
  , ⟨"intersectAssoc", intersectAssoc⟩
  , ⟨"intersectEmpty", intersectEmpty⟩
  , ⟨"intersectDistinctSelf", intersectDistinctSelf⟩
  , ⟨"exceptEmptyRight", exceptEmptyRight⟩
  , ⟨"exceptEmptyLeft", exceptEmptyLeft⟩
  , ⟨"exceptSelf", exceptSelf⟩
    -- Distinct
  , ⟨"distinctIdem", distinctIdem⟩
  , ⟨"distinctValues", distinctValues⟩
  , ⟨"distinctUnique", distinctUnique C⟩
    -- Aggregate
  , ⟨"filterPushAggregate", filterPushAggregate⟩
  , ⟨"aggKeysNoCalls", aggKeysNoCalls C⟩
  , ⟨"aggUniqueSimplify", aggUniqueSimplify C⟩
  , ⟨"aggDupInsensitiveDrop", aggDupInsensitiveDrop⟩
    -- Limit
  , ⟨"limitZero", limitZero⟩
  , ⟨"limitNoneZero", limitNoneZero⟩
  , ⟨"limitProject", limitProject⟩
  , ⟨"limitPushUnionAll", limitPushUnionAll⟩
    -- Project
  , ⟨"projectId", projectId⟩
  , ⟨"projectFuse", projectFuse⟩
  , ⟨"projectPrune", projectPrune⟩
  , ⟨"projectPushUnion", projectPushUnion⟩
    -- Subqueries, dependent joins & decorrelation
  , ⟨"filterQuantToDepJoin", filterQuantToDepJoin⟩
  , ⟨"subqueryToDepJoin", subqueryToDepJoin⟩
  , ⟨"depJoinToJoin", depJoinToJoin⟩
  , ⟨"singleToLeft", singleToLeft C⟩
  , ⟨"antiNAToAnti", antiNAToAnti⟩
  , ⟨"quantFilterToJoin", quantFilterToJoin⟩
  , ⟨"depJoinFilter", depJoinFilter⟩
  , ⟨"depJoinProject", depJoinProject⟩
  , ⟨"depJoinDomain", depJoinDomain C⟩
  , ⟨"depJoinAggregate", depJoinAggregate C⟩
  , ⟨"depJoinSetOp", depJoinSetOp C⟩
  , ⟨"depJoinDistinct", depJoinDistinct C⟩
  , ⟨"depJoinProjectExprs", depJoinProjectExprs⟩
  , ⟨"depJoinJoin", depJoinJoin⟩
  , ⟨"depJoinValues", depJoinValues⟩
  , ⟨"decorrelate", decorrelate C 20⟩
    -- Boolean, CASE, COALESCE, IS NULL (lifted to plans)
  , .expr "andComm" andComm
  , .expr "orComm" orComm
  , .expr "andAssoc" andAssoc
  , .expr "orAssoc" orAssoc
  , .expr "notAnd" notAnd
  , .expr "notOr" notOr
  , .expr "notNot" notNot
  , .expr "andTrue" andTrue
  , .expr "orFalse" orFalse
  , .expr "andFalse" andFalse
  , .expr "orTrue" orTrue
  , .expr "andSelf" andSelf
  , .expr "orSelf" orSelf
  , .expr "iteLit" iteLit
  , .expr "iteSelf" iteSelf
  , .expr "coalesceNull" coalesceNull
  , .expr "coalesceAssoc" coalesceAssoc
  , .expr "coalesceNotNull" coalesceNotNull
  , .expr "coalesceSelf" coalesceSelf
  , .expr "isNullNotNull" isNullNotNull
    -- CTEs (`letRel`), window functions (`window`), and recursive CTEs (`letRec`)
  , ⟨"letRelId", letRelId⟩
  , ⟨"letRelUnused", letRelUnused⟩
  , ⟨"letRelInline", letRelInline⟩
  , ⟨"letRelAssoc", letRelAssoc⟩
  , ⟨"filterPushLetRel", filterPushLetRel⟩
  , ⟨"projectPushLetRel", projectPushLetRel⟩
  , ⟨"windowNil", windowNil⟩
  , ⟨"windowEmpty", windowEmpty⟩
  , ⟨"projectDropWindow", projectDropWindow⟩
  , ⟨"filterPushWindow", filterPushWindow⟩
  , ⟨"letRecUnused", letRecUnused⟩
  , ⟨"letRecEmptyBase", letRecEmptyBase⟩
  , ⟨"letRecEmptyStep", letRecEmptyStep⟩
  , ⟨"filterPushLetRec", filterPushLetRec⟩
  , ⟨"projectPushLetRec", projectPushLetRec⟩
  ]

/-- Look up a catalog entry by name. -/
def catalogLookup (C : List (Constraint D)) (name : String) : Option (CatalogEntry D) :=
  (catalog C).find? fun e => e.name == name

end Sqlemma
