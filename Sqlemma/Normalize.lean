module

public import Sqlemma.Catalog
public import Sqlemma.Core.Eq

/-!
# Verified multi-phase normalizer and equivalence checker

Implements `normalize` and `checkEquiv` (`SPEC.md` §8.3):

* `Guarantee.atLeast g level` tests whether `g` is at or above `level` in the
  hierarchy `equiv ≥ refines ≥ refinesRemoveErr`.
* `normalize C level fuel p` applies catalog rules whose emitted guarantee is
  at or above `level` in five phases — simplify, decorrelate, split and push
  filters, merge and prune projections, simplify — returning the rewritten plan
  and the trace of `(rule, path, guarantee)` steps applied.
* `checkEquiv C fuel p q` normalizes both plans at `.equiv` and compares them
  syntactically with `DecidableEq`, returning `.equal` or `.unknown` (never
  `.different`).

Soundness (`normalize_sound`, `checkEquiv_sound`) is proved in
`Sqlemma/NormalizeSound.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Guarantee filtering and traces -/

/-- Whether guarantee `g` is at or above `level` in the hierarchy
`equiv ≥ refines ≥ refinesRemoveErr` (`SPEC.md` §6.5, §8.3). -/
def Guarantee.atLeast : Guarantee → Guarantee → Bool
  | .equiv, _ => true
  | .refines, .equiv => false
  | .refines, _ => true
  | .refinesRemoveErr, .refinesRemoveErr => true
  | .refinesRemoveErr, _ => false

/-- One rewrite step recorded by `normalize`: the catalog rule name, the `Path`
where it fired, and the `Guarantee` it certified. -/
structure TraceStep where
  rule : String
  path : Path
  guarantee : Guarantee
  deriving DecidableEq, Repr

/-! ## Phase runner -/

/-- Try the named catalog rules in order at the root of `p`, accepting the first
one that fires with a guarantee at or above `level`. -/
def tryRulesAtRoot (C : List (Constraint D)) (level : Guarantee) :
    List String → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × TraceStep)
  | [], _, _, _ => none
  | name :: rest, _, _, p =>
    match catalogLookup C name with
    | some entry =>
      match entry.rule p with
      | some (q, g) =>
        if g.atLeast level then some (q, ⟨entry.name, [], g⟩)
        else tryRulesAtRoot C level rest p
      | none => tryRulesAtRoot C level rest p
    | none => tryRulesAtRoot C level rest p

/-- Prepend a `Step` to a `TraceStep`'s path. -/
def TraceStep.consStep (st : Step) (t : TraceStep) : TraceStep :=
  { t with path := st :: t.path }

/-- Apply `f` to the first child plan in `ps` where it fires, tagging the trace
step with `Step.child idx`. -/
def stepPhasePlans {Γ : Ctx D}
    (f : {s : Schema D} → Plan D Γ s → Option (Plan D Γ s × TraceStep)) :
    Nat → {ss : List (Schema D)} → Plans D Γ ss → Option (Plans D Γ ss × TraceStep)
  | _, _, .nil => none
  | idx, _, .cons p ps =>
    ((f p).map fun (p', t) => (.cons p' ps, t.consStep (.child idx))).orElse fun _ =>
      (stepPhasePlans f (idx + 1) ps).map fun (ps', t) => (.cons p ps', t)

/-- Apply `tryRulesAtRoot C level names` at the first node in pre-order where a
rule fires with guarantee at or above `level`, descending at most `depth` levels
of plan inputs. -/
def stepPhase (C : List (Constraint D)) (level : Guarantee) (names : List String) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s → Option (Plan D Γ s × TraceStep)
  | 0, _, _, _ => none
  | depth + 1, _, _, p =>
    (tryRulesAtRoot C level names p).orElse fun _ =>
      match p with
      | .filter p' e =>
        (stepPhase C level names depth p').map fun (q, t) => (.filter q e, t.consStep .input)
      | .project p' es =>
        (stepPhase C level names depth p').map fun (q, t) => (.project q es, t.consStep .input)
      | .distinct p' =>
        (stepPhase C level names depth p').map fun (q, t) => (.distinct q, t.consStep .input)
      | .limit p' ks f o =>
        (stepPhase C level names depth p').map fun (q, t) => (.limit q ks f o, t.consStep .input)
      | .aggregate p' grp aggs =>
        (stepPhase C level names depth p').map fun (q, t) =>
          (.aggregate q grp aggs, t.consStep .input)
      | .window p' calls =>
        (stepPhase C level names depth p').map fun (q, t) =>
          (.window q calls, t.consStep .input)
      | .join k l r c =>
        ((stepPhase C level names depth l).map fun (l', t) =>
            (.join k l' r c, t.consStep .left)).orElse fun _ =>
          (stepPhase C level names depth r).map fun (r', t) =>
            (.join k l r' c, t.consStep .right)
      | .setOp op all l r =>
        ((stepPhase C level names depth l).map fun (l', t) =>
            (.setOp op all l' r, t.consStep .left)).orElse fun _ =>
          (stepPhase C level names depth r).map fun (r', t) =>
            (.setOp op all l r', t.consStep .right)
      | .depJoin k l r c =>
        ((stepPhase C level names depth l).map fun (l', t) =>
            (.depJoin k l' r c, t.consStep .left)).orElse fun _ =>
          (stepPhase C level names depth r).map fun (r', t) =>
            (.depJoin k l r' c, t.consStep .right)
      | .letRel b body =>
        ((stepPhase C level names depth b).map fun (b', t) =>
            (.letRel b' body, t.consStep .bound)).orElse fun _ =>
          (stepPhase C level names depth body).map fun (body', t) =>
            (.letRel b body', t.consStep .body)
      | .letRec all base step body =>
        ((stepPhase C level names depth base).map fun (base', t) =>
            (.letRec all base' step body, t.consStep .bound)).orElse fun _ =>
          ((stepPhase C level names depth step).map fun (step', t) =>
              (.letRec all base step' body, t.consStep .step)).orElse fun _ =>
            (stepPhase C level names depth body).map fun (body', t) =>
              (.letRec all base step body', t.consStep .body)
      | .opaquePlan op ps =>
        (stepPhasePlans (stepPhase C level names depth) 0 ps).map fun (ps', t) =>
          (.opaquePlan op ps', t)
      | .scan _ | .values _ | .relRef _ => none

/-- Iterate `stepPhase` up to `fuel` times (using `depth` for tree descent on
each step), accumulating the trace in application order. -/
def runPhase (C : List (Constraint D)) (level : Guarantee) (names : List String)
    (depth : Nat) : Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Plan D Γ s × List TraceStep
  | 0, _, _, p => (p, [])
  | fuel + 1, _, _, p =>
    match stepPhase C level names depth p with
    | none => (p, [])
    | some (q, step) =>
      let (r, rest) := runPhase C level names depth fuel q
      (r, step :: rest)

/-! ## Normalization phases (`SPEC.md` §8.3)

Each phase contains only rules that make strict structural progress (no
commutativity or idempotent wrapping rules that would cycle). -/

/-- Phase 1 and Phase 5: expression and operator simplifications. -/
def simplifyRules : List String :=
  [ "notNot"
  , "notAnd"
  , "notOr"
  , "andTrue"
  , "orFalse"
  , "andFalse"
  , "orTrue"
  , "andSelf"
  , "orSelf"
  , "iteLit"
  , "iteSelf"
  , "coalesceNull"
  , "coalesceNotNull"
  , "coalesceSelf"
  , "isNullNotNull"
  , "andAssoc"
  , "orAssoc"
  , "coalesceAssoc"
  , "filterTrue"
  , "filterFalse"
  , "iteTrueFalseCond"
  , "joinFalse"
  , "unionAssoc"
  , "unionEmpty"
  , "unionDistinctAssoc"
  , "unionDistinctEmpty"
  , "unionDistinctSelf"
  , "intersectAssoc"
  , "intersectEmpty"
  , "intersectDistinctSelf"
  , "exceptEmptyRight"
  , "exceptEmptyLeft"
  , "exceptSelf"
  , "distinctIdem"
  , "distinctValues"
  , "distinctUnique"
  , "aggKeysNoCalls"
  , "aggUniqueSimplify"
  , "aggDupInsensitiveDrop"
  , "limitZero"
  -- `limitNoneZero` is intentionally excluded from `normalize`: in PostgreSQL,
  -- an inner subquery `ORDER BY` (modeled as `Plan.limit p keys none 0`) is
  -- preserved under outer `LIMIT`, `DISTINCT ON`, and aggregates, so dropping
  -- it changes the returned rows.
  , "projectId"
  , "letRelId"
  , "letRelUnused"
  , "letRelInline"
  , "letRelAssoc"
  , "windowNil"
  , "windowEmpty"
  , "letRecUnused"
  , "letRecEmptyBase"
  , "letRecEmptyStep"
  ]

/-- Phase 2: atomic decorrelation. -/
def decorrelateRules : List String :=
  [ "decorrelate" ]

/-- Phase 3: split and push filters, convert outer joins under null-rejecting filters. -/
def filterPushRules : List String :=
  [ "filterSplit"
  , "joinCondSplit"
  , "leftJoinToInner"
  , "fullJoinToLeft"
  , "filterPushProject"
  , "filterPushUnion"
  , "filterPushDistinct"
  , "filterPushAggregate"
  , "filterPushJoinLeft"
  , "filterPushJoinRight"
  , "filterPushLetRel"
  , "filterPushWindow"
  , "filterPushLetRec"
  ]

/-- Phase 4: merge and prune projections, eliminate redundant joins, push limits. -/
def projectRules : List String :=
  [ "projectId"
  , "projectPrune"
  , "projectFuse"
  , "projectPushUnion"
  , "leftJoinElimUnique"
  , "innerJoinElimFK"
  , "limitProject"
  , "projectPushLetRel"
  , "projectDropWindow"
  , "projectPushLetRec"
  ]

/-- Normalize plan `p` under constraints `C`, applying only catalog rules whose
emitted guarantee is at or above `level`, in five phases (`SPEC.md` §8.3):
simplify, decorrelate, split and push filters, merge and prune projections,
simplify. `fuel` bounds both the steps per phase and the tree depth searched.
Returns the normalized plan and the trace of rules applied. Sound at `level`
(`normalize_sound`). -/
def normalize (C : List (Constraint D)) (level : Guarantee) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : Plan D Γ s × List TraceStep :=
  let (p₁, t₁) := runPhase C level simplifyRules fuel fuel p
  let (p₂, t₂) := runPhase C level decorrelateRules fuel fuel p₁
  let (p₃, t₃) := runPhase C level filterPushRules fuel fuel p₂
  let (p₄, t₄) := runPhase C level projectRules fuel fuel p₃
  let (p₅, t₅) := runPhase C level simplifyRules fuel fuel p₄
  (p₅, t₁ ++ t₂ ++ t₃ ++ t₄ ++ t₅)

/-- View `normalize C level fuel` as a `Rule D` (returning `none` when no step
fired), for registration in the falsification harness. -/
def normalizeRule (C : List (Constraint D)) (level : Guarantee) (fuel : Nat) : Rule D :=
  fun p =>
    let (q, trace) := normalize C level fuel p
    if trace.isEmpty then none else some (q, level)

/-! ## Equivalence checker (`SPEC.md` §8.3) -/

/-- Outcome of `checkEquiv`: either the two plans normalized to syntactically
equal plans (certifying `Equiv`), or equivalence could not be established.
Never claims two plans are different (`SPEC.md` §8.3). -/
inductive EquivResult where
  | equal
  | unknown
  deriving DecidableEq, Repr

/-- Check whether two plans `p` and `q` with the same context and schema are
equivalent by normalizing both at `.equiv` and comparing syntactically
(`SPEC.md` §8.3). Answers `.equal` or `.unknown`, never `.different`. Sound by
`checkEquiv_sound`. -/
def checkEquiv (C : List (Constraint D)) (fuel : Nat) {Γ : Ctx D} {s : Schema D}
    (p q : Plan D Γ s) : EquivResult :=
  if (normalize C .equiv fuel p).1 = (normalize C .equiv fuel q).1 then .equal else .unknown

end Sqlemma
