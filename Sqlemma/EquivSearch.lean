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
  , "innerJoinUniqueToSemi"
  , "aggInnerJoinUniqueToSemi"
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

/-! ## Deterministic join-tree and filter-stack canonicalization -/

/-- Representative base-table name for a join leaf, invariant under single-table
filters and projections, used to sort multi-way inner join leaves canonically. -/
def Plan.leafKey {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → String
  | _, .scan t => t.name
  | _, .filter p _ | _, .project p _ | _, .distinct p | _, .limit p _ _ _
  | _, .aggregate p _ _ | _, .window p _ => p.leafKey
  | _, .join _ l _ _ | _, .setOp _ _ l _ | _, .depJoin _ l _ _ => l.leafKey
  | _, .letRel _ body | _, .letRec _ _ _ body => body.leafKey
  | _, .values _ => ""
  | _, .relRef _ => "#rel"
  | _, .opaquePlan op _ => op.name

/-- Whether predicate `e` references only one side of an inner join sitting
below zero or more filters on `p`. -/
def Plan.filterIsSingleSide {Γ : Ctx D} :
    {s : Schema D} → Plan D Γ s → Expr D (.row s :: Γ) D.boolTy → Bool
  | _, .filter p _, e => p.filterIsSingleSide e
  | _, .join .inner (a := a) (b := b) _ _ _, e =>
    (e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b)))).isSome ||
    (e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b)))).isSome
  | _, _, _ => false

/-- Whether `p` contains an inner join underneath zero or more filters or projections. -/
def Plan.hasInnerJoin {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Bool
  | _, .join .inner _ _ _ => true
  | _, .filter p _ | _, .project p _ => p.hasInnerJoin
  | _, _ => false

/-- Catalog rules applied eagerly during canonicalization to flatten inner joins,
lift column projections out of inner joins, split conjunctions, and eliminate
redundant/non-canonical transitive equalities. Single-table filter pushdown and
multi-table filter pullout are handled deterministically in `findCanonReorder`. -/
def canonFlatRuleNames : List String :=
  [ "constFold"
  , "neToNotEq"
  , "joinCondToFilter"
  , "projectPullJoinLeft"
  , "projectPullJoinRight"
  , "filterPushProject"
  , "filterSplit"
  , "projectFuse"
  , "projectId"
  , "aggProjectCols"
  , "leftJoinNullToAnti"
  , "semiAntiDropDistinct"
  , "semiAntiPullProjectRight"
  , "semiAntiPullFilterRight"
  , "andAssoc"
  , "andTrue"
  , "filterTrue"
  , "filterRedundantEq"
  , "filterEqRewrite"
  ]

/-- Prepend a path step to every action in a macro. -/
def prefixCanonActions (st : Step) (acts : List (Path × String)) : List (Path × String) :=
  acts.map fun (p, r) => (st :: p, r)

mutual

/-- Find the next canonicalization reordering macro (filter bubbling/sorting,
equality orientation, right-association, or leaf sorting on `⋈[TRUE]`) in
pre-order, descending at most `depth` levels. -/
def findCanonReorder : Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (List (Path × String))
  | 0, _, _, _ => none
  | depth + 1, _, _, p =>
    let rootAction : Option (List (Path × String)) :=
      match p with
      | .filter inner e =>
        let orientEq : Option (List (Path × String)) :=
          match e with
          | .eq (t := t) e₁ e₂ =>
            if D.eqIsKeyEq t && listNatLt e₂.sortKey e₁.sortKey then some [([], "eqComm")] else none
          | _ => none
        orientEq.orElse fun _ =>
          match inner with
          | .join .inner (a := a) (b := b) l r c =>
            if c.errorFree then
              match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
              | some e' =>
                if !l.hasInnerJoin && e'.errorFree && e'.deterministic then
                  some [([], "filterPushJoinLeft")]
                else none
              | none =>
                match e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b))) with
                | some e' =>
                  if !r.hasInnerJoin && e'.errorFree && e'.deterministic then
                    some [([], "filterPushJoinRight")]
                  else none
                | none => none
            else none
          | .filter base a =>
            if a.errorFree && e.errorFree then
              let pa : Nat := if base.filterIsSingleSide a then 0 else 1
              let pe : Nat := if base.filterIsSingleSide e then 0 else 1
              if pe < pa || (pe == pa && listNatLt e.sortKey a.sortKey) then
                some [([], "filterComm")]
              else none
            else none
          | _ => none
      | .join .inner l r c =>
        if c.boolLit? == some true then
          let leftAction : Option (List (Path × String)) :=
            match l with
            | .filter l' e =>
              if l'.hasInnerJoin && e.errorFree && e.deterministic then
                some [([], "filterPullJoinLeft")]
              else none
            | .join .inner _ _ c₁ =>
              if c₁.boolLit? == some true then some [([], "joinAssocRight")] else none
            | _ => none
          leftAction.orElse fun _ =>
            match r with
            | .filter r' e =>
              if r'.hasInnerJoin && e.errorFree && e.deterministic then
                some [([], "filterPullJoinRight")]
              else if r.leafKey < l.leafKey then some [([], "joinComm")] else none
            | .join .inner r₁ _ c₂ =>
              if c₂.boolLit? == some true && r₁.leafKey < l.leafKey then
                some
                  [ ([], "joinAssocLeft")
                  , ([.input, .left], "joinComm")
                  , ([.input], "projectPullJoinLeft")
                  , ([.input, .input], "joinAssocRight")
                  ]
              else none
            | _ =>
              if r.leafKey < l.leafKey then some [([], "joinComm")] else none
        else none
      | .join .semi _ _ (.eq (t := t) e₁ e₂) | .join .anti _ _ (.eq (t := t) e₁ e₂) =>
        if D.eqIsKeyEq t && listNatLt e₂.sortKey e₁.sortKey then some [([], "eqComm")] else none
      | _ => none
    rootAction.orElse fun _ =>
      match p with
      | .filter p' _ | .project p' _ | .distinct p' | .limit p' _ _ _
      | .aggregate p' _ _ | .window p' _ =>
        (findCanonReorder depth p').map (prefixCanonActions .input)
      | .join _ l r _ | .setOp _ _ l r | .depJoin _ l r _ =>
        ((findCanonReorder depth l).map (prefixCanonActions .left)).orElse fun _ =>
          (findCanonReorder depth r).map (prefixCanonActions .right)
      | .letRel b body =>
        ((findCanonReorder depth b).map (prefixCanonActions .bound)).orElse fun _ =>
          (findCanonReorder depth body).map (prefixCanonActions .body)
      | .letRec _ base step body =>
        ((findCanonReorder depth base).map (prefixCanonActions .bound)).orElse fun _ =>
          ((findCanonReorder depth step).map (prefixCanonActions .step)).orElse fun _ =>
            (findCanonReorder depth body).map (prefixCanonActions .body)
      | .opaquePlan _ ps => findCanonReorderPlans depth 0 ps
      | .scan _ | .values _ | .relRef _ => none

/-- Find the next canonicalization reordering macro in a `Plans` list, tagging
actions with `Step.child idx`. -/
def findCanonReorderPlans (depth : Nat) : Nat → {Γ : Ctx D} → {ss : List (Schema D)} →
    Plans D Γ ss → Option (List (Path × String))
  | _, _, _, .nil => none
  | idx, _, _, .cons p ps =>
    ((findCanonReorder depth p).map (prefixCanonActions (.child idx))).orElse fun _ =>
      findCanonReorderPlans depth (idx + 1) ps

end

/-- Apply a sequence of `(path, ruleName)` actions to `p`, stopping and returning
`none` if any step does not certify `.equiv`. -/
def applyCanonActions (table : List (CatalogEntry D)) :
    {Γ : Ctx D} → {s : Schema D} → Plan D Γ s → List (Path × String) →
    Option (Plan D Γ s × List TraceStep)
  | _, _, p, [] => some (p, [])
  | _, _, p, (path, name) :: rest =>
    match table.find? fun e => e.name == name with
    | none => none
    | some entry =>
      match applyAt path entry.rule p with
      | .applied next .equiv =>
        (applyCanonActions table next rest).map fun (fin, ts) =>
          (fin, ⟨entry.name, path, .equiv⟩ :: ts)
      | _ => none

/-- Iteratively flatten inner joins, push single-side filters, bubble-sort
stacked filters, orient equalities, and canonicalize multi-way `⋈[TRUE]` join
trees to right-deep leaf-sorted form, recording every `.equiv` trace step. -/
def canonicalizeLoop (table : List (CatalogEntry D)) (flatEntries : List (CatalogEntry D))
    (depth : Nat) : Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Plan D Γ s × List TraceStep
  | 0, _, _, p => (p, [])
  | fuel + 1, _, _, p =>
    match stepEntries .equiv flatEntries depth p with
    | some (next, step) =>
      let (fin, rest) := canonicalizeLoop table flatEntries depth fuel next
      (fin, step :: rest)
    | none =>
      match findCanonReorder depth p with
      | none => (p, [])
      | some acts =>
        match applyCanonActions table p acts with
        | none => (p, [])
        | some (next, steps) =>
          let (fin, rest) := canonicalizeLoop table flatEntries depth fuel next
          (fin, steps ++ rest)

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
`.equal` immediately. Otherwise run deterministic join-tree and filter-stack
canonicalization (certifying via `verifyTrace`), and if still distinct, run
bounded bidirectional search over `equivSearchRules` and certify the discovered
meeting plan by replaying both traces through `verifyTrace`
(`checkEquivWithTrace_sound`). -/
def checkEquivWithTrace (C : List (Constraint D)) (fuel : Nat)
    {Γ : Ctx D} {s : Schema D} (p q : Plan D Γ s) : EquivCert :=
  let (p₀, tP₀) := normalize C .equiv fuel p
  let (q₀, tQ₀) := normalize C .equiv fuel q
  if p₀ == q₀ then
    { result := .equal, traceA := tP₀, traceB := tQ₀ }
  else
    let table := catalog C
    let phases := mkNormPhasesFromTable table
    let flatEntries := resolvePhaseRules table canonFlatRuleNames
    let canonFuel := min (fuel * 24) 480
    let canonDepth := max fuel 32
    let (p₁, tP₁) := canonicalizeLoop table flatEntries canonDepth canonFuel p₀
    let (q₁, tQ₁) := canonicalizeLoop table flatEntries canonDepth canonFuel q₀
    let traceP₁ := tP₀ ++ tP₁
    let traceQ₁ := tQ₀ ++ tQ₁
    if p₁ == q₁ then
      if verifyTrace C (traceP₁.map TraceStep.toVerifyStep) p p₁ == .certified .equiv &&
         verifyTrace C (traceQ₁.map TraceStep.toVerifyStep) q q₁ == .certified .equiv then
        { result := .equal, traceA := traceP₁, traceB := traceQ₁ }
      else
        { result := .unknown, traceA := tP₀, traceB := tQ₀ }
    else
      let entries := resolvePhaseRules table equivSearchRules
      let planNodes := p₁.allPaths.length + q₁.allPaths.length
      let (budget, maxStates, stepNormFuel) :=
        if planNodes > 60 then
          (min (fuel * 2) 20, min (fuel * 3) 36, min fuel 8)
        else
          (min (fuel * 4) 80, min (fuel * 6) 120, min fuel 12)
      match equivSearchLoop phases entries stepNormFuel maxStates budget
          [(p₁, traceP₁)] [(p₁, traceP₁)] [(q₁, traceQ₁)] [(q₁, traceQ₁)] with
      | some (mid, traceA, traceB) =>
        if verifyTrace C (traceA.map TraceStep.toVerifyStep) p mid == .certified .equiv &&
           verifyTrace C (traceB.map TraceStep.toVerifyStep) q mid == .certified .equiv then
          { result := .equal, traceA, traceB }
        else
          { result := .unknown, traceA := tP₀, traceB := tQ₀ }
      | none =>
        { result := .unknown, traceA := tP₀, traceB := tQ₀ }

end Sqlemma
