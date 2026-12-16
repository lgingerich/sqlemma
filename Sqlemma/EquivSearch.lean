module

public import Sqlemma.Normalize

/-!
# Verified bidirectional equivalence search

Extends single-pass normalization (`Normalize.lean`) with a bounded,
bidirectional (meet-in-the-middle) search over the `.equiv`-certifying
reordering and algebraic rules excluded from `normalize` (join commutation and
reassociation, column-projection pullout from inner joins, filter commutation,
`filterIntoJoin`, set-operation commutation, Boolean commutation and swap, and
vacuous/union `LIMIT` rules).

Soundness (`EquivSearchSound.lean`) does not trust the search loop at all:
before certifying `.equal`, `checkEquivWithTrace` replays both candidate traces
through the already-proved `verifyTrace` (`CatalogSound.lean`), certifying
`Equiv C p mid` and `Equiv C q mid` directly.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Path enumeration -/

mutual

/-- Enumerate every valid `Path` in a plan tree in pre-order (root first). -/
def Plan.allPaths {Γ : Ctx D} {s : Schema D} : Plan D Γ s → List Path
  | .scan _ | .values _ | .relRef _ => [[]]
  | .filter p _ | .project p _ | .distinct p | .limit p _ _ _
  | .aggregate p _ _ | .window p _ =>
    [] :: p.allPaths.map (Step.input :: ·)
  | .join _ l r _ | .setOp _ _ l r | .depJoin _ l r _ =>
    [] :: l.allPaths.map (Step.left :: ·) ++ r.allPaths.map (Step.right :: ·)
  | .letRel b body =>
    [] :: b.allPaths.map (Step.bound :: ·) ++ body.allPaths.map (Step.body :: ·)
  | .letRec _ base step body =>
    [] :: base.allPaths.map (Step.bound :: ·) ++
          step.allPaths.map (Step.step :: ·) ++
          body.allPaths.map (Step.body :: ·)
  | .opaquePlan _ ps =>
    [] :: Plans.allPaths 0 ps

/-- Enumerate every valid `Path` in a `Plans` list, tagging each child with `Step.child idx`. -/
def Plans.allPaths {Γ : Ctx D} (idx : Nat) : {ss : List (Schema D)} → Plans D Γ ss → List Path
  | _, .nil => []
  | _, .cons p ps => p.allPaths.map (Step.child idx :: ·) ++ Plans.allPaths (idx + 1) ps

end

/-! ## Search rules and frontier expansion -/

/-- Catalog rules explored during bidirectional equivalence search: commutative,
associative, and reordering rules that `normalize` excludes to guarantee
termination, plus `filterIntoJoin`, `limitNoneZero`, and `limitPushUnionAll`. -/
def equivSearchRules : List String :=
  [ "filterComm"
  , "filterIntoJoin"
  , "joinComm"
  , "joinAssocRight"
  , "joinAssocLeft"
  , "projectPullJoinLeft"
  , "projectPullJoinRight"
  , "unionComm"
  , "unionDistinctComm"
  , "intersectComm"
  , "andComm"
  , "orComm"
  , "andSwap"
  , "orSwap"
  , "eqComm"
  , "notDistinctComm"
  , "limitNoneZero"
  , "limitPushUnionAll"
  ]

/-- Rules whose output `normalize` would immediately undo (e.g. `filterIntoJoin`
is inverted by `joinCondSplit`), so their immediate result is enqueued as-is in
addition to normalized neighbors. -/
def skipPostNormalize (ruleName : String) : Bool :=
  ruleName == "filterIntoJoin"

/-- Look up a plan in a frontier's visited association list. -/
def findVisited {Γ : Ctx D} {s : Schema D}
    (visited : List (Plan D Γ s × List TraceStep)) (target : Plan D Γ s) :
    Option (List TraceStep) :=
  (visited.find? fun (p, _) => p == target).map Prod.snd

/-- Expand one plan `cur` (reached via `trace`) by trying every `(path, entry)`
in `entries` that certifies `.equiv`, normalizing each neighbor (except for
`skipPostNormalize` rules) using pre-resolved `phases`. -/
def expandEquivNeighbors (phases : NormPhases D) (entries : List (CatalogEntry D))
    (normFuel : Nat) {Γ : Ctx D} {s : Schema D} (cur : Plan D Γ s) (trace : List TraceStep) :
    List (Plan D Γ s × List TraceStep) :=
  cur.allPaths.flatMap fun path =>
    entries.filterMap fun entry =>
      match applyAt path entry.rule cur with
      | .applied next .equiv =>
        let step : TraceStep := ⟨entry.name, path, .equiv⟩
        if skipPostNormalize entry.name then
          some (next, trace ++ [step])
        else
          let (normNext, normTrace) := normalizeWithPhases phases .equiv normFuel next
          some (normNext, trace ++ [step] ++ normTrace)
      | _ => none

/-- Process newly generated neighbors for one side of the bidirectional search:
return immediately if any neighbor matches `visitedOther`, otherwise append
unseen neighbors (up to `maxStates`) to `visited` and `queue`. -/
def processNeighbors {Γ : Ctx D} {s : Schema D} (maxStates : Nat)
    (visitedOther : List (Plan D Γ s × List TraceStep))
    (visited queue : List (Plan D Γ s × List TraceStep)) :
    List (Plan D Γ s × List TraceStep) →
    Sum (Plan D Γ s × List TraceStep × List TraceStep)
        (List (Plan D Γ s × List TraceStep) × List (Plan D Γ s × List TraceStep))
  | [] => .inr (visited, queue)
  | (cand, candTrace) :: rest =>
    match findVisited visitedOther cand with
    | some otherTrace => .inl (cand, candTrace, otherTrace)
    | none =>
      if visited.length >= maxStates || (findVisited visited cand).isSome then
        processNeighbors maxStates visitedOther visited queue rest
      else
        processNeighbors maxStates visitedOther
          ((cand, candTrace) :: visited) (queue ++ [(cand, candTrace)]) rest

/-- Bounded bidirectional BFS from normalized roots `(p₀, tP₀)` and `(q₀, tQ₀)`.
Always expands the smaller non-empty frontier so the search meets in the middle.
Returns `some (mid, traceFromP, traceFromQ)` if the two frontiers meet. -/
def equivSearchLoop (phases : NormPhases D) (entries : List (CatalogEntry D))
    (normFuel maxStates : Nat) {Γ : Ctx D} {s : Schema D} :
    Nat →
    List (Plan D Γ s × List TraceStep) → List (Plan D Γ s × List TraceStep) →
    List (Plan D Γ s × List TraceStep) → List (Plan D Γ s × List TraceStep) →
    Option (Plan D Γ s × List TraceStep × List TraceStep)
  | 0, _, _, _, _ => none
  | budget + 1, visA, qA, visB, qB =>
    let expandA : Bool :=
      match qA, qB with
      | [], _ => false
      | _, [] => true
      | _, _ => qA.length <= qB.length
    if expandA then
      match qA with
      | [] => none
      | (cur, trace) :: restA =>
        let neighbors := expandEquivNeighbors phases entries normFuel cur trace
        match processNeighbors maxStates visB visA restA neighbors with
        | .inl (mid, tA, tB) => some (mid, tA, tB)
        | .inr (visA', qA') =>
          equivSearchLoop phases entries normFuel maxStates budget visA' qA' visB qB
    else
      match qB with
      | [] => none
      | (cur, trace) :: restB =>
        let neighbors := expandEquivNeighbors phases entries normFuel cur trace
        match processNeighbors maxStates visA visB restB neighbors with
        | .inl (mid, tB, tA) => some (mid, tA, tB)
        | .inr (visB', qB') =>
          equivSearchLoop phases entries normFuel maxStates budget visA qA visB' qB'

/-! ## Certified equivalence checking -/

/-- Result of `checkEquivWithTrace`: the equivalence verdict together with the
certified rewrite traces from each input plan to their common meeting plan (or
the normalization traces when the verdict is `.unknown`). -/
structure EquivCert where
  result : EquivResult
  traceA : List TraceStep
  traceB : List TraceStep
  deriving DecidableEq, Repr

/-- Project a `TraceStep` to the `(Path, ruleName)` pair `verifyTrace` replays. -/
def TraceStep.toVerifyStep (t : TraceStep) : Path × String :=
  (t.path, t.rule)

/-- Check whether `p` and `q` are semantically equivalent under `C`, returning
certified rewrite traces.

Fast path: normalize both plans at `.equiv`; if they agree syntactically, return
`.equal` immediately. Otherwise run bounded bidirectional search over
`equivSearchRules` and certify the discovered meeting plan by replaying both
traces through `verifyTrace` (`checkEquivWithTrace_sound`). -/
def checkEquivWithTrace (C : List (Constraint D)) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} (p q : Plan D Γ s) : EquivCert :=
  let (p₀, tP₀) := normalize C .equiv fuel p
  let (q₀, tQ₀) := normalize C .equiv fuel q
  if p₀ == q₀ then
    { result := .equal, traceA := tP₀, traceB := tQ₀ }
  else
    let table := catalog C
    let phases : NormPhases D :=
      { simplify := resolvePhaseRules table simplifyRules
        decorrelate := resolvePhaseRules table decorrelateRules
        filterPush := resolvePhaseRules table filterPushRules
        project := resolvePhaseRules table projectRules }
    let entries := resolvePhaseRules table equivSearchRules
    let planNodes := p₀.allPaths.length + q₀.allPaths.length
    let (budget, maxStates, stepNormFuel) :=
      if planNodes > 60 then
        (min (fuel * 2) 20, min (fuel * 3) 36, min fuel 8)
      else
        (min (fuel * 4) 80, min (fuel * 6) 120, min fuel 12)
    match equivSearchLoop phases entries stepNormFuel maxStates budget
        [(p₀, tP₀)] [(p₀, tP₀)] [(q₀, tQ₀)] [(q₀, tQ₀)] with
    | some (mid, traceA, traceB) =>
      if verifyTrace C (traceA.map TraceStep.toVerifyStep) p mid == .certified .equiv &&
         verifyTrace C (traceB.map TraceStep.toVerifyStep) q mid == .certified .equiv then
        { result := .equal, traceA, traceB }
      else
        { result := .unknown, traceA := tP₀, traceB := tQ₀ }
    | none =>
      { result := .unknown, traceA := tP₀, traceB := tQ₀ }

end Sqlemma
