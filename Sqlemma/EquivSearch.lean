module

public import Sqlemma.Normalize
public import Std.Data.HashMap.Basic

/-!
# Verified bidirectional equivalence search

Extends single-pass normalization (`Normalize.lean`) with a bounded,
bidirectional (meet-in-the-middle) search over the `.equiv`-certifying
reordering and algebraic rules excluded from `normalize` (join commutation and
reassociation, column-projection pullout from inner joins, filter commutation,
`filterIntoJoin`, set-operation commutation, Boolean commutation and swap, and
`limitPushUnionAll`).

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
termination, plus `filterIntoJoin` and `limitPushUnionAll`.
`limitNoneZero` is intentionally excluded (matching `normalize`): in PostgreSQL,
an inner subquery `ORDER BY` is observable under outer `LIMIT`, `DISTINCT ON`,
and aggregates. -/
def equivSearchRules : List String :=
  [ "filterComm"
  , "filterIntoJoin"
  , "joinComm"
  , "joinAssocRight"
  , "joinAssocLeft"
  , "projectPullJoinLeft"
  , "projectPullJoinRight"
  , "projectPullSemiAntiLeft"
  , "filterPushSemiAntiLeft"
  , "semiAntiPullJoinLeft"
  , "semiAntiPullJoinRight"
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
  , "limitPushUnionAll"
  ]

/-- Rules whose output `normalize` would immediately undo (e.g. `filterIntoJoin`
is inverted by `joinCondSplit`), so their immediate result is enqueued as-is in
addition to normalized neighbors. -/
def skipPostNormalize (ruleName : String) : Bool :=
  ruleName == "filterIntoJoin"

/-- Hashed visited table bucketed by `Plan.sortKey` for $O(1)$ average-case
membership checks in bidirectional equivalence search. -/
structure VisitedMap (D : Dialect) (Γ : Ctx D) (s : Schema D) where
  buckets : Std.HashMap (List Nat) (List (Plan D Γ s × List TraceStep))
  count : Nat

/-- Create a `VisitedMap` containing a single initial plan and trace. -/
def VisitedMap.singleton {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (trace : List TraceStep) : VisitedMap D Γ s :=
  { buckets := ({} : Std.HashMap _ _).insert p.sortKey [(p, trace)], count := 1 }

/-- Look up a plan in a frontier's visited map. -/
def VisitedMap.find? {Γ : Ctx D} {s : Schema D}
    (vis : VisitedMap D Γ s) (target : Plan D Γ s) : Option (List TraceStep) :=
  match vis.buckets.get? target.sortKey with
  | none => none
  | some bucket => (bucket.find? fun (p, _) => p == target).map Prod.snd

/-- Insert a new plan and trace into a frontier's visited map. -/
def VisitedMap.insert {Γ : Ctx D} {s : Schema D}
    (vis : VisitedMap D Γ s) (p : Plan D Γ s) (trace : List TraceStep) : VisitedMap D Γ s :=
  let key := p.sortKey
  let bucket := (vis.buckets.getD key [])
  { buckets := vis.buckets.insert key ((p, trace) :: bucket), count := vis.count + 1 }

/-- Amortized $O(1)$ two-list FIFO queue for BFS frontiers. -/
structure FrontierQueue (α : Type) where
  front : List α
  back : List α
  size : Nat

/-- A FIFO queue with a single element. -/
def FrontierQueue.singleton {α : Type} (x : α) : FrontierQueue α :=
  { front := [x], back := [], size := 1 }

/-- Push an element to the back of the FIFO queue in $O(1)$. -/
def FrontierQueue.push {α : Type} (q : FrontierQueue α) (x : α) : FrontierQueue α :=
  { q with back := x :: q.back, size := q.size + 1 }

/-- Pop the front element of the FIFO queue in amortized $O(1)$. -/
def FrontierQueue.pop? {α : Type} (q : FrontierQueue α) : Option (α × FrontierQueue α) :=
  match q.front with
  | x :: xs => some (x, { q with front := xs, size := q.size - 1 })
  | [] =>
    match q.back.reverse with
    | [] => none
    | x :: xs => some (x, { front := xs, back := [], size := q.size - 1 })

/-- Whether the FIFO queue is empty. -/
def FrontierQueue.isEmpty {α : Type} (q : FrontierQueue α) : Bool :=
  q.size == 0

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
return immediately if any neighbor matches `visitedOther`, otherwise push
unseen neighbors (up to `maxStates`) to `visited` and `queue`. -/
def processNeighbors {Γ : Ctx D} {s : Schema D} (maxStates : Nat)
    (visitedOther : VisitedMap D Γ s)
    (visited : VisitedMap D Γ s)
    (queue : FrontierQueue (Plan D Γ s × List TraceStep)) :
    List (Plan D Γ s × List TraceStep) →
    Sum (Plan D Γ s × List TraceStep × List TraceStep)
        (VisitedMap D Γ s × FrontierQueue (Plan D Γ s × List TraceStep))
  | [] => .inr (visited, queue)
  | (cand, candTrace) :: rest =>
    match visitedOther.find? cand with
    | some otherTrace => .inl (cand, candTrace, otherTrace)
    | none =>
      if visited.count >= maxStates || (visited.find? cand).isSome then
        processNeighbors maxStates visitedOther visited queue rest
      else
        processNeighbors maxStates visitedOther
          (visited.insert cand candTrace) (queue.push (cand, candTrace)) rest

/-- Bounded bidirectional BFS from normalized roots `(p₀, tP₀)` and `(q₀, tQ₀)`.
Always expands the smaller non-empty frontier so the search meets in the middle.
Returns `some (mid, traceFromP, traceFromQ)` if the two frontiers meet. -/
def equivSearchLoop (phases : NormPhases D) (entries : List (CatalogEntry D))
    (normFuel maxStates : Nat) {Γ : Ctx D} {s : Schema D} :
    Nat →
    VisitedMap D Γ s → FrontierQueue (Plan D Γ s × List TraceStep) →
    VisitedMap D Γ s → FrontierQueue (Plan D Γ s × List TraceStep) →
    Option (Plan D Γ s × List TraceStep × List TraceStep)
  | 0, _, _, _, _ => none
  | budget + 1, visA, qA, visB, qB =>
    let expandA : Bool :=
      if qA.isEmpty then false
      else if qB.isEmpty then true
      else qA.size <= qB.size
    if expandA then
      match qA.pop? with
      | none => none
      | some ((cur, trace), restA) =>
        let neighbors := expandEquivNeighbors phases entries normFuel cur trace
        match processNeighbors maxStates visB visA restA neighbors with
        | .inl (mid, tA, tB) => some (mid, tA, tB)
        | .inr (visA', qA') =>
          equivSearchLoop phases entries normFuel maxStates budget visA' qA' visB qB
    else
      match qB.pop? with
      | none => none
      | some ((cur, trace), restB) =>
        let neighbors := expandEquivNeighbors phases entries normFuel cur trace
        match processNeighbors maxStates visA visB restB neighbors with
        | .inl (mid, tB, tA) => some (mid, tA, tB)
        | .inr (visB', qB') =>
          equivSearchLoop phases entries normFuel maxStates budget visA qA visB' qB'

/-! ## Deterministic join-tree and filter-stack canonicalization -/

/-- Representative base-table name for a join leaf, invariant under single-table
filters and projections. -/
def Plan.leafName {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → String
  | _, .scan t => t.name
  | _, .filter p _ | _, .project p _ | _, .distinct p | _, .limit p _ _ _
  | _, .aggregate p _ _ | _, .window p _ => p.leafName
  | _, .join _ l _ _ | _, .setOp _ _ l _ | _, .depJoin _ l _ _ => l.leafName
  | _, .letRel _ body | _, .letRec _ _ _ body => body.leafName
  | _, .values _ => ""
  | _, .relRef _ => "#rel"
  | _, .opaquePlan op _ => op.name

/-- Canonical join-leaf sort key: base table name first (invariant under
single-table filters and projections), with `Plan.sortKey` as a deterministic
tie-breaker for self-joins, `values`, and `relRef`. -/
def Plan.leafKey {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : String × List Nat :=
  (p.leafName, p.sortKey)

/-- Strict comparison on `Plan.leafKey` pairs. -/
def leafKeyLt (a b : String × List Nat) : Bool :=
  if a.1 == b.1 then listNatLt a.2 b.2 else a.1 < b.1

/-- Catalog rules applied eagerly during canonicalization to flatten inner joins,
lift column projections out of inner/semi/anti joins, push filters below semi/anti
joins, split conjunctions, and eliminate redundant/non-canonical transitive
equalities. Filter pullout above inner joins and join-tree leaf sorting are handled
deterministically in `findCanonReorder`. -/
def canonFlatRuleNames : List String :=
  [ "constFold"
  , "neToNotEq"
  , "joinCondToFilter"
  , "projectPullJoinLeft"
  , "projectPullJoinRight"
  , "projectPullSemiAntiLeft"
  , "filterPushLeftJoinLeft"
  , "filterPushSemiAntiLeft"
  , "filterPushProject"
  , "filterSplit"
  , "projectFuse"
  , "projectId"
  , "aggProjectCols"
  , "leftJoinNullToAnti"
  , "semiAntiDropDistinct"
  , "semiAntiPullProjectRight"
  , "semiAntiPullFilterRight"
  , "semiAntiPullJoinLeft"
  , "semiAntiPullJoinRight"
  , "andAssoc"
  , "andTrue"
  , "filterTrue"
  ]

/-- Transitive equality simplification rules run after join-tree canonicalization
and unique-leaf extraction so join equalities are not rewritten before matching
against semi-join conditions. -/
def canonEqRuleNames : List String :=
  [ "filterRedundantEq"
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
          | .filter _ a =>
            if a.errorFree && e.errorFree then
              if listNatLt e.sortKey a.sortKey then
                some [([], "filterComm")]
              else none
            else none
          | _ => none
      | .join .inner l r c =>
        if c.boolLit? == some true then
          let leftAction : Option (List (Path × String)) :=
            match l with
            | .filter _ e =>
              if e.errorFree && e.deterministic then
                some [([], "filterPullJoinLeft")]
              else none
            | .join .inner _ _ c₁ =>
              if c₁.boolLit? == some true then some [([], "joinAssocRight")] else none
            | _ => none
          leftAction.orElse fun _ =>
            match r with
            | .filter _ e =>
              if e.errorFree && e.deterministic then
                some [([], "filterPullJoinRight")]
              else if leafKeyLt r.leafKey l.leafKey then some [([], "joinComm")] else none
            | .join .inner r₁ _ c₂ =>
              if c₂.boolLit? == some true && leafKeyLt r₁.leafKey l.leafKey then
                some
                  [ ([], "joinAssocLeft")
                  , ([.input, .left], "joinComm")
                  , ([.input], "projectPullJoinLeft")
                  , ([.input, .input], "joinAssocRight")
                  ]
              else none
            | _ =>
              if leafKeyLt r.leafKey l.leafKey then some [([], "joinComm")] else none
        else none
      | .join .semi _ _ (.eq (t := t) e₁ e₂) | .join .anti _ _ (.eq (t := t) e₁ e₂) =>
        if D.eqIsKeyEq t && listNatLt e₂.sortKey e₁.sortKey then some [([], "eqComm")] else none
      | .join .semi _ _ (.and e₁ (.and e₂ _)) | .join .anti _ _ (.and e₁ (.and e₂ _)) =>
        -- Use `andSwap` on right-associated conjunctions so we never produce a
        -- left-nested `.and` that `andAssoc` would undo in an infinite cycle.
        if listNatLt e₂.sortKey e₁.sortKey then some [([], "andSwap")] else none
      | .join .semi _ _ (.and e₁ e₂) | .join .anti _ _ (.and e₁ e₂) =>
        if listNatLt e₂.sortKey e₁.sortKey then some [([], "andComm")] else none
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
def colIdx {s : Schema D} {t : D.Ty} : Col s t → Nat
  | .here => 0
  | .there c => colIdx c + 1

/-- Whether `c`'s 0-based index lies in `[lo, hi)`. -/
def colInRange {s : Schema D} {t : D.Ty} (lo hi : Nat) (c : Col s t) : Bool :=
  let i := colIdx c
  lo ≤ i && i < hi

/-- Whether any column in `cs` has index in `[lo, hi)`. -/
def colsTouchRange {s : Schema D} (lo hi : Nat) : {ks : Schema D} → Cols s ks → Bool
  | _, .nil => false
  | _, .cons c cs => colInRange lo hi c || colsTouchRange lo hi cs

/-- Whether `Group` or `AggCalls` reads any column in `[lo, hi)`. -/
def aggTouchesRange {s ks as : Schema D} (lo hi : Nat)
    (grp : Group s ks) (aggs : AggCalls D s as) : Bool :=
  let grpHit : Bool :=
    match grp with
    | .scalar => false
    | .keys cs => colsTouchRange lo hi cs
  let rec callsHit {rs : Schema D} : AggCalls D s rs → Bool
    | .nil => false
    | .cons call rest =>
      colsTouchRange lo hi call.argCols ||
        (match call.filter with | some f => colInRange lo hi f | none => false) ||
        call.order.any (fun k => colInRange lo hi k.col) ||
        callsHit rest
  grpHit || callsHit aggs

mutual

/-- Whether an expression reads any head-frame column with index in `[lo, hi)` at
nesting depth `lvl` (where `lvl = 0` is the head frame). -/
def exprTouchesHeadRange {Γ : Ctx D} (lvl lo hi : Nat) : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var v => varTouchesHeadRange lvl lo hi v
  | _, .lit _ => false
  | _, .call _ es => exprsTouchesHeadRange lvl lo hi es
  | _, .and a b | _, .or a b | _, .coalesce a b | _, .eq a b | _, .notDistinct a b =>
    exprTouchesHeadRange lvl lo hi a || exprTouchesHeadRange lvl lo hi b
  | _, .not a | _, .isNull a => exprTouchesHeadRange lvl lo hi a
  | _, .ite c a b =>
    exprTouchesHeadRange lvl lo hi c || exprTouchesHeadRange lvl lo hi a ||
      exprTouchesHeadRange lvl lo hi b
  | _, .scalar _ _ | _, .quant _ _ _ => true
  | _, .opaqueOp _ es => exprsTouchesHeadRange lvl lo hi es

/-- Whether any expression in `es` reads a head-frame column in `[lo, hi)`. -/
def exprsTouchesHeadRange {Γ : Ctx D} (lvl lo hi : Nat) : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => false
  | _, .cons e es => exprTouchesHeadRange lvl lo hi e || exprsTouchesHeadRange lvl lo hi es

/-- Whether variable `v` refers to a column in `[lo, hi)` of the frame at depth `lvl`. -/
def varTouchesHeadRange : {Γ : Ctx D} → {t : D.Ty} → Nat → Nat → Nat → Var Γ t → Bool
  | _, _, 0, lo, hi, .here c => colInRange lo hi c
  | _, _, 0, _, _, .there _ => false
  | _, _, _ + 1, _, _, .here _ => false
  | _, _, lvl + 1, lo, hi, .there v => varTouchesHeadRange lvl lo hi v

end

/-- Collect `(offset, width)` spans for each leaf in a right-deep `⋈[TRUE]` join spine. -/
def rightDeepLeafSpans {Γ : Ctx D} (offset : Nat) :
    {s : Schema D} → Plan D Γ s → List (Nat × Nat)
  | _, .join .inner (a := a) (b := b) _ r c =>
    if c.boolLit? == some true then
      (offset, a.length) :: rightDeepLeafSpans (offset + a.length) r
    else [(offset, a.length + b.length)]
  | s, _ => [(offset, s.length)]

/-- Count stacked `.filter` wrappers above a right-deep `⋈[TRUE]` spine and return
`(filterCount, leafSpans)`. -/
def peelFiltersAndLeaves {Γ : Ctx D} :
    {s : Schema D} → Plan D Γ s → Nat × List (Nat × Nat)
  | _, .filter p _ =>
    let (k, spans) := peelFiltersAndLeaves p
    (k + 1, spans)
  | _, p => (0, rightDeepLeafSpans 0 p)

/-- Apply `acts`, then lift any introduced column-reordering projections up to the
enclosing `project`/`aggregate` using `projLiftEntries`. -/
def applyStepAndLift (table projLiftEntries : List (CatalogEntry D))
    (depth liftFuel : Nat) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (acts : List (Path × String)) :
    Option (Plan D Γ s × List TraceStep) :=
  match applyCanonActions table p acts with
  | none => none
  | some (next, ts) =>
    let (lifted, liftTs) := runEntries .equiv projLiftEntries depth liftFuel next
    some (lifted, ts ++ liftTs)

/-- Bubble leaf `idx` to the rightmost position `n - 1` of a right-deep `⋈[TRUE]`
spine rooted at `basePath`. -/
def bubbleLeafRight (table projLiftEntries : List (CatalogEntry D))
    (depth liftFuel n : Nat) (basePath : Path) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | j, _, _, p =>
    if j + 1 >= n then some (p, [])
    else
      let swapPath := basePath ++ List.replicate j Step.right
      let acts : List (Path × String) :=
        if j + 2 < n then
          [ (swapPath, "joinAssocLeft")
          , (swapPath ++ [.input, .left], "joinComm")
          , (swapPath ++ [.input], "projectPullJoinLeft")
          , (swapPath ++ [.input, .input], "joinAssocRight")
          ]
        else
          [(swapPath, "joinComm")]
      match applyStepAndLift table projLiftEntries depth liftFuel p acts with
      | none => none
      | some (next, ts) =>
        match bubbleLeafRight table projLiftEntries depth liftFuel n basePath (j + 1) next with
        | none => none
        | some (fin, rest) => some (fin, ts ++ rest)
termination_by j => n - j

/-- Left-associate the top `steps` joins of a right-deep spine at `basePath` so the
rightmost leaf becomes the direct right child of the root join. -/
def leftAssocSpine (table projLiftEntries : List (CatalogEntry D))
    (depth liftFuel : Nat) (basePath : Path) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | 0, _, _, p => some (p, [])
  | steps + 1, _, _, p =>
    match applyStepAndLift table projLiftEntries depth liftFuel p [(basePath, "joinAssocLeft")] with
    | none => none
    | some (next, ts) =>
      match leftAssocSpine table projLiftEntries depth liftFuel basePath steps next with
      | none => none
      | some (fin, rest) => some (fin, ts ++ rest)

/-- Push non-right-referencing filters into the left child of the root join and
fold right-referencing filters into its join condition, from bottom (`d`) up to `1`. -/
def partitionFiltersAboveJoin (table : List (CatalogEntry D)) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | 0, _, _, p => some (p, [])
  | d + 1, _, _, p =>
    let fPath := List.replicate (d + 1) Step.input
    let stepRes :=
      (applyCanonActions table p [(fPath, "filterPushJoinLeft")]).orElse fun _ =>
        applyCanonActions table p [(fPath, "filterIntoJoin")]
    match stepRes with
    | none => none
    | some (next, ts) =>
      match partitionFiltersAboveJoin table d next with
      | none => none
      | some (fin, rest) => some (fin, ts ++ rest)

/-- Try to convert leaf `idx` of a multi-way right-deep inner join under `p`
(`.aggregate` or `.project`) into a `.semi` join. -/
def tryConvertLeafToSemi (table projLiftEntries : List (CatalogEntry D))
    (depth filterCount n idx : Nat) (semiRule : String)
    {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Option (Plan D Γ s × List TraceStep) :=
  let basePath := List.replicate (filterCount + 1) Step.input
  let liftFuel := n * 6 + filterCount * 3 + 12
  match bubbleLeafRight table projLiftEntries depth liftFuel n basePath idx p with
  | none => none
  | some (p1, t1) =>
    match leftAssocSpine table projLiftEntries depth liftFuel basePath (n - 2) p1 with
    | none => none
    | some (p2, t2) =>
      match partitionFiltersAboveJoin table filterCount p2 with
      | none => none
      | some (p3, t3) =>
        match applyCanonActions table p3 [([], semiRule)] with
        | none => none
        | some (p4, t4) => some (p4, t1 ++ t2 ++ t3 ++ t4)

/-- Try each unused leaf index in `candidates` to convert an unused unique inner-join
leaf beneath an `aggregate` or `project` into a `.semi` join. -/
def tryCandidateLeaves (table projLiftEntries : List (CatalogEntry D))
    (depth filterCount n : Nat) (semiRule : String) :
    List Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | [], _, _, _ => none
  | idx :: rest, _, _, p =>
    (tryConvertLeafToSemi table projLiftEntries depth filterCount n idx semiRule p).orElse fun _ =>
      tryCandidateLeaves table projLiftEntries depth filterCount n semiRule rest p

/-- Try at the root of `p` to extract an unused unique inner-join leaf into a `.semi`
join when `p` is an `aggregate` or `project` over stacked filters and a multi-way
right-deep `⋈[TRUE]` join tree. -/
def tryExtractUniqueLeafAtRoot (table projLiftEntries : List (CatalogEntry D))
    (depth : Nat) {Γ : Ctx D} : {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | _, .aggregate body grp aggs =>
    let (filterCount, spans) := peelFiltersAndLeaves body
    if spans.length >= 2 then
      let candidates := (spans.zipIdx).filterMap fun ((lo, w), idx) =>
        if !aggTouchesRange lo (lo + w) grp aggs then some idx else none
      tryCandidateLeaves table projLiftEntries depth filterCount spans.length
        "aggInnerJoinUniqueToSemi" candidates (.aggregate body grp aggs)
    else none
  | _, .project body es =>
    let (filterCount, spans) := peelFiltersAndLeaves body
    if spans.length >= 2 then
      let candidates := (spans.zipIdx).filterMap fun ((lo, w), idx) =>
        if !exprsTouchesHeadRange 0 lo (lo + w) es then some idx else none
      tryCandidateLeaves table projLiftEntries depth filterCount spans.length
        "innerJoinUniqueToSemi" candidates (.project body es)
    else none
  | _, _ => none

mutual

/-- Descend into `p` to find the first `aggregate` or `project` where an unused
unique inner-join leaf can be extracted into a `.semi` join. -/
def stepExtractUniqueLeaf (table projLiftEntries : List (CatalogEntry D)) :
    Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Option (Plan D Γ s × List TraceStep)
  | 0, _, _, _ => none
  | depth + 1, _, _, p =>
    (tryExtractUniqueLeafAtRoot table projLiftEntries depth p).orElse fun _ =>
      match p with
      | .filter p' e =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.filter q e, ts.map (·.consStep .input))
      | .project p' es =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.project q es, ts.map (·.consStep .input))
      | .distinct p' =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.distinct q, ts.map (·.consStep .input))
      | .limit p' ks f o =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.limit q ks f o, ts.map (·.consStep .input))
      | .aggregate p' grp aggs =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.aggregate q grp aggs, ts.map (·.consStep .input))
      | .window p' calls =>
        (stepExtractUniqueLeaf table projLiftEntries depth p').map fun (q, ts) =>
          (.window q calls, ts.map (·.consStep .input))
      | .join k l r c =>
        ((stepExtractUniqueLeaf table projLiftEntries depth l).map fun (l', ts) =>
            (.join k l' r c, ts.map (·.consStep .left))).orElse fun _ =>
          (stepExtractUniqueLeaf table projLiftEntries depth r).map fun (r', ts) =>
            (.join k l r' c, ts.map (·.consStep .right))
      | .setOp op all l r =>
        ((stepExtractUniqueLeaf table projLiftEntries depth l).map fun (l', ts) =>
            (.setOp op all l' r, ts.map (·.consStep .left))).orElse fun _ =>
          (stepExtractUniqueLeaf table projLiftEntries depth r).map fun (r', ts) =>
            (.setOp op all l r', ts.map (·.consStep .right))
      | .depJoin k l r c =>
        ((stepExtractUniqueLeaf table projLiftEntries depth l).map fun (l', ts) =>
            (.depJoin k l' r c, ts.map (·.consStep .left))).orElse fun _ =>
          (stepExtractUniqueLeaf table projLiftEntries depth r).map fun (r', ts) =>
            (.depJoin k l r' c, ts.map (·.consStep .right))
      | .letRel b body =>
        ((stepExtractUniqueLeaf table projLiftEntries depth b).map fun (b', ts) =>
            (.letRel b' body, ts.map (·.consStep .bound))).orElse fun _ =>
          (stepExtractUniqueLeaf table projLiftEntries depth body).map fun (body', ts) =>
            (.letRel b body', ts.map (·.consStep .body))
      | .letRec all base step body =>
        ((stepExtractUniqueLeaf table projLiftEntries depth base).map fun (base', ts) =>
            (.letRec all base' step body, ts.map (·.consStep .bound))).orElse fun _ =>
          ((stepExtractUniqueLeaf table projLiftEntries depth step).map fun (step', ts) =>
              (.letRec all base step' body, ts.map (·.consStep .step))).orElse fun _ =>
            (stepExtractUniqueLeaf table projLiftEntries depth body).map fun (body', ts) =>
              (.letRec all base step body', ts.map (·.consStep .body))
      | .opaquePlan op ps =>
        (stepExtractUniqueLeafPlans table projLiftEntries depth 0 ps).map fun (ps', ts) =>
          (.opaquePlan op ps', ts)
      | .scan _ | .values _ | .relRef _ => none

/-- Walk a `Plans` child list for `stepExtractUniqueLeaf`, tagging trace steps
with `Step.child idx`. -/
def stepExtractUniqueLeafPlans (table projLiftEntries : List (CatalogEntry D)) (depth : Nat) :
    Nat → {Γ : Ctx D} → {ss : List (Schema D)} → Plans D Γ ss →
    Option (Plans D Γ ss × List TraceStep)
  | _, _, _, .nil => none
  | idx, _, _, .cons p ps =>
    ((stepExtractUniqueLeaf table projLiftEntries depth p).map fun (p', ts) =>
        (.cons p' ps, ts.map (·.consStep (.child idx)))).orElse fun _ =>
      (stepExtractUniqueLeafPlans table projLiftEntries depth (idx + 1) ps).map fun (ps', ts) =>
        (.cons p ps', ts)

end

/-- Projection-lifting rules used after join-tree rotations during unique-leaf
extraction. -/
def projLiftRuleNames : List String :=
  [ "projectPullJoinLeft"
  , "projectPullJoinRight"
  , "filterPushProject"
  , "projectFuse"
  , "projectId"
  , "aggProjectCols"
  ]

/-- Iteratively flatten inner joins, push single-side filters, bubble-sort
stacked filters, orient equalities, canonicalize multi-way `⋈[TRUE]` join trees
to right-deep leaf-sorted form, and extract unused unique inner-join leaves into
`.semi` joins, recording every `.equiv` trace step. -/
def canonicalizeLoop (table : List (CatalogEntry D))
    (flatEntries projLiftEntries eqEntries : List (CatalogEntry D))
    (depth : Nat) : Nat → {Γ : Ctx D} → {s : Schema D} → Plan D Γ s →
    Plan D Γ s × List TraceStep
  | 0, _, _, p => (p, [])
  | fuel + 1, _, _, p =>
    match stepEntries .equiv flatEntries depth p with
    | some (next, step) =>
      let (fin, rest) := canonicalizeLoop table flatEntries projLiftEntries eqEntries depth fuel next
      (fin, step :: rest)
    | none =>
      match findCanonReorder depth p with
      | some acts =>
        match applyCanonActions table p acts with
        | none => (p, [])
        | some (next, steps) =>
          let (fin, rest) := canonicalizeLoop table flatEntries projLiftEntries eqEntries depth fuel next
          (fin, steps ++ rest)
      | none =>
        match stepExtractUniqueLeaf table projLiftEntries depth p with
        | some (next, steps) =>
          let (fin, rest) := canonicalizeLoop table flatEntries projLiftEntries eqEntries depth fuel next
          (fin, steps ++ rest)
        | none =>
          match stepEntries .equiv eqEntries depth p with
          | none => (p, [])
          | some (next, step) =>
            let (fin, rest) := canonicalizeLoop table flatEntries projLiftEntries eqEntries depth fuel next
            (fin, step :: rest)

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
    let projLiftEntries := resolvePhaseRules table projLiftRuleNames
    let eqEntries := resolvePhaseRules table canonEqRuleNames
    let canonFuel := min (fuel * 48) 1200
    let canonDepth := max fuel 32
    let (p₁, tP₁) := canonicalizeLoop table flatEntries projLiftEntries eqEntries canonDepth canonFuel p₀
    let (q₁, tQ₁) := canonicalizeLoop table flatEntries projLiftEntries eqEntries canonDepth canonFuel q₀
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
          (VisitedMap.singleton p₁ traceP₁) (FrontierQueue.singleton (p₁, traceP₁))
          (VisitedMap.singleton q₁ traceQ₁) (FrontierQueue.singleton (q₁, traceQ₁)) with
      | some (mid, traceA, traceB) =>
        if verifyTrace C (traceA.map TraceStep.toVerifyStep) p mid == .certified .equiv &&
           verifyTrace C (traceB.map TraceStep.toVerifyStep) q mid == .certified .equiv then
          { result := .equal, traceA, traceB }
        else
          { result := .unknown, traceA := tP₀, traceB := tQ₀ }
      | none =>
        { result := .unknown, traceA := tP₀, traceB := tQ₀ }

end Sqlemma
