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

/-- The weaker of two guarantees in the hierarchy `equiv ≥ refines ≥ refinesRemoveErr`. -/
def Guarantee.min : Guarantee → Guarantee → Guarantee
  | .equiv, g => g
  | g, .equiv => g
  | .refines, .refines => .refines
  | .refinesRemoveErr, _ => .refinesRemoveErr
  | _, .refinesRemoveErr => .refinesRemoveErr

/-- One rewrite step recorded by `normalize`: the catalog rule name, the `Path`
where it fired, and the `Guarantee` it certified. -/
structure TraceStep where
  rule : String
  path : Path
  guarantee : Guarantee
  deriving DecidableEq, Repr

/-- The weakest guarantee across all steps in a trace (`.equiv` for an empty trace). -/
def traceGuarantee : List TraceStep → Guarantee
  | [] => .equiv
  | s :: rest => Guarantee.min s.guarantee (traceGuarantee rest)

/-! ## Phase runner -/

/-- Resolve a phase's rule names against a precomputed `catalog` list once per
phase, avoiding repeated `catalog C` reconstruction at every AST node. -/
def resolvePhaseRules (table : List (CatalogEntry D)) (names : List String) :
    List (CatalogEntry D) :=
  names.filterMap fun name => table.find? fun e => e.name == name

/-- Try pre-resolved catalog entries in order at the root of `p`, accepting the
first one that fires with a guarantee at or above `level`. -/
def tryEntriesAtRoot (level : Guarantee) :
    List (CatalogEntry D) → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × TraceStep)
  | [], _, _, _ => none
  | entry :: rest, _, _, p =>
    match entry.rule p with
    | some (q, g) =>
      if g.atLeast level then some (q, ⟨entry.name, [], g⟩)
      else tryEntriesAtRoot level rest p
    | none => tryEntriesAtRoot level rest p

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

/-- Apply `tryEntriesAtRoot level entries` at the first node in pre-order where a
rule fires with guarantee at or above `level`, descending at most `depth` levels
of plan inputs. -/
def stepEntries (level : Guarantee) (entries : List (CatalogEntry D)) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s → Option (Plan D Γ s × TraceStep)
  | 0, _, _, _ => none
  | depth + 1, _, _, p =>
    (tryEntriesAtRoot level entries p).orElse fun _ =>
      match p with
      | .filter p' e =>
        (stepEntries level entries depth p').map fun (q, t) => (.filter q e, t.consStep .input)
      | .project p' es =>
        (stepEntries level entries depth p').map fun (q, t) => (.project q es, t.consStep .input)
      | .distinct p' =>
        (stepEntries level entries depth p').map fun (q, t) => (.distinct q, t.consStep .input)
      | .limit p' ks f o =>
        (stepEntries level entries depth p').map fun (q, t) => (.limit q ks f o, t.consStep .input)
      | .aggregate p' grp aggs =>
        (stepEntries level entries depth p').map fun (q, t) =>
          (.aggregate q grp aggs, t.consStep .input)
      | .window p' calls =>
        (stepEntries level entries depth p').map fun (q, t) =>
          (.window q calls, t.consStep .input)
      | .join k l r c =>
        ((stepEntries level entries depth l).map fun (l', t) =>
            (.join k l' r c, t.consStep .left)).orElse fun _ =>
          (stepEntries level entries depth r).map fun (r', t) =>
            (.join k l r' c, t.consStep .right)
      | .setOp op all l r =>
        ((stepEntries level entries depth l).map fun (l', t) =>
            (.setOp op all l' r, t.consStep .left)).orElse fun _ =>
          (stepEntries level entries depth r).map fun (r', t) =>
            (.setOp op all l r', t.consStep .right)
      | .depJoin k l r c =>
        ((stepEntries level entries depth l).map fun (l', t) =>
            (.depJoin k l' r c, t.consStep .left)).orElse fun _ =>
          (stepEntries level entries depth r).map fun (r', t) =>
            (.depJoin k l r' c, t.consStep .right)
      | .letRel b body =>
        ((stepEntries level entries depth b).map fun (b', t) =>
            (.letRel b' body, t.consStep .bound)).orElse fun _ =>
          (stepEntries level entries depth body).map fun (body', t) =>
            (.letRel b body', t.consStep .body)
      | .letRec all base step body =>
        ((stepEntries level entries depth base).map fun (base', t) =>
            (.letRec all base' step body, t.consStep .bound)).orElse fun _ =>
          ((stepEntries level entries depth step).map fun (step', t) =>
              (.letRec all base step' body, t.consStep .step)).orElse fun _ =>
            (stepEntries level entries depth body).map fun (body', t) =>
              (.letRec all base step body', t.consStep .body)
      | .opaquePlan op ps =>
        (stepPhasePlans (stepEntries level entries depth) 0 ps).map fun (ps', t) =>
          (.opaquePlan op ps', t)
      | .scan _ | .values _ | .relRef _ => none

/-- Iterate `stepEntries` up to `fuel` times (using `depth` for tree descent on
each step), accumulating the trace in application order. -/
def runEntries (level : Guarantee) (entries : List (CatalogEntry D))
    (depth : Nat) : Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Plan D Γ s × List TraceStep
  | 0, _, _, p => (p, [])
  | fuel + 1, _, _, p =>
    match stepEntries level entries depth p with
    | none => (p, [])
    | some (q, step) =>
      let (r, rest) := runEntries level entries depth fuel q
      (r, step :: rest)

/-! ## Normalization phases (`SPEC.md` §8.3)

Each phase contains only rules that make strict structural progress (no
commutativity or idempotent wrapping rules that would cycle). -/

/-- Phase 1 and Phase 5: expression and operator simplifications. -/
def simplifyRules : List String :=
  [ "constFold"
  , "neToNotEq"
  , "notNot"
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
  , "iteIsNullToCoalesce"
  , "iteNullIfSelf"
  , "iteNestedSameCond"
  , "iteNotCond"
  , "coalesceNull"
  , "coalesceNotNull"
  , "coalesceSelf"
  , "isNullNotNull"
  , "andAssoc"
  , "orAssoc"
  , "coalesceAssoc"
  , "filterTrue"
  , "filterFalse"
  , "filterSplit"
  , "filterCommSubquery"
  , "filterIsNullNotNull"
  , "filterRedundantEq"
  , "filterEqRewrite"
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
  , "distinctSetOpAbsorb"
  , "distinctIdem"
  , "distinctValues"
  , "distinctUnique"
  , "aggKeysNoCalls"
  , "aggUniqueSimplify"
  , "aggDupInsensitiveDrop"
  , "aggEmptyValues"
  , "aggDistinctDrop"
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
  , "windowUniqueDropOrder"
  , "windowUniqueDropPartition"
  , "letRecUnused"
  , "letRecEmptyBase"
  , "letRecEmptyStep"
  ]

/-- Phase 2: atomic decorrelation. -/
def decorrelateRules : List String :=
  [ "decorrelate" ]

/-- Phase 3: eliminate redundant FK/unique joins before splitting composite join
conditions, convert outer joins under null-rejecting filters or FKs, and split
and push filters. -/
def filterPushRules : List String :=
  [ "filterSplit"
  , "leftJoinElimUnique"
  , "innerJoinElimFK"
  , "leftJoinToInner"
  , "leftJoinToInnerFK"
  , "joinCondSplit"
  , "fullJoinToLeft"
  , "filterPushProject"
  , "filterPushUnion"
  , "filterPushDistinct"
  , "filterPushAggregate"
  , "filterPushJoinLeft"
  , "filterPushJoinRight"
  , "filterPushLeftJoinLeft"
  , "filterPushSemiAntiLeft"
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
  , "leftJoinNullToAnti"
  , "semiAntiDropDistinct"
  , "semiAntiPullProjectRight"
  , "semiAntiPullFilterRight"
  , "aggProjectCols"
  , "limitProject"
  , "projectPushLetRel"
  , "projectDropWindow"
  , "projectPushLetRec"
  ]

/-- Pre-resolved catalog entries for the four distinct normalization phases. -/
structure NormPhases (D : Dialect) where
  simplify : List (CatalogEntry D)
  decorrelate : List (CatalogEntry D)
  filterPush : List (CatalogEntry D)
  project : List (CatalogEntry D)

/-- Pre-resolve the catalog entries for all normalization phases from an
already-constructed catalog `table`. -/
def mkNormPhasesFromTable (table : List (CatalogEntry D)) : NormPhases D :=
  { simplify := resolvePhaseRules table simplifyRules
    decorrelate := resolvePhaseRules table decorrelateRules
    filterPush := resolvePhaseRules table filterPushRules
    project := resolvePhaseRules table projectRules }

/-- Pre-resolve the catalog entries for all normalization phases once under `C`. -/
def mkNormPhases (C : List (Constraint D)) : NormPhases D :=
  mkNormPhasesFromTable (catalog C)

/-- Simplify `p` after decorrelation only when decorrelation fired (its trace is
non-empty), avoiding extra work when no subquery was rewritten. -/
def postDecorrelate (phases : NormPhases D) (level : Guarantee) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} : Plan D Γ s × List TraceStep → Plan D Γ s × List TraceStep
  | (p, []) => (p, [])
  | (p, t) =>
    let (p', t') := runEntries level phases.simplify fuel fuel p
    (p', t ++ t')

/-- Normalize plan `p` using pre-resolved `phases`, applying only rules whose
emitted guarantee is at or above `level`, in five phases (`SPEC.md` §8.3),
running `simplify` on `decorrelate`'s output when decorrelation fired so
`iteTrueFalseCond` and `letRelInline` clean it up before filter pushdown and
join elimination. -/
def normalizeWithPhases (phases : NormPhases D) (level : Guarantee) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : Plan D Γ s × List TraceStep :=
  let (p₁, t₁) := runEntries level phases.simplify fuel fuel p
  let (p₂, t₂) := postDecorrelate phases level fuel (runEntries level phases.decorrelate fuel fuel p₁)
  let (p₃, t₃) := runEntries level phases.filterPush fuel fuel p₂
  let (p₄, t₄) := runEntries level phases.project fuel fuel p₃
  let (p₅, t₅) := runEntries level phases.simplify fuel fuel p₄
  (p₅, t₁ ++ t₂ ++ t₃ ++ t₄ ++ t₅)

/-- Normalize plan `p` under constraints `C`, applying only catalog rules whose
emitted guarantee is at or above `level`, in five phases (`SPEC.md` §8.3):
simplify, decorrelate, split and push filters, merge and prune projections,
simplify. `fuel` bounds both the steps per phase and the tree depth searched.
Returns the normalized plan and the trace of rules applied. Sound at `level`
(`normalize_sound`). -/
def normalize (C : List (Constraint D)) (level : Guarantee) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : Plan D Γ s × List TraceStep :=
  normalizeWithPhases (mkNormPhases C) level fuel p

/-- View `normalize C level fuel` as a `Rule D` (returning `none` when no step
fired), emitting the weakest `Guarantee` actually certified across the trace
(at or above `level`), for registration in the falsification harness. -/
def normalizeRule (C : List (Constraint D)) (level : Guarantee) (fuel : Nat) : Rule D :=
  fun p =>
    let (q, trace) := normalize C level fuel p
    if trace.isEmpty then none else some (q, traceGuarantee trace)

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
