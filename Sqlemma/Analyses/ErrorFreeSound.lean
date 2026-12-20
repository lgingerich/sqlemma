module

public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Static
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.Lawful
public import Sqlemma.Core.OuterJoin

/-!
# Soundness of `errorFree`

The `errorFree` analysis of `Analyses/Static.lean` implies the semantic
properties of `Analyses/Property.lean` (`SPEC.md` §7): `Expr.errorFree_sound`,
`Exprs.errorFree_sound`, `Plan.errorFree_sound`, and `Exprs.errorFreeExcept_sound`
for the check projection pruning uses. Expressions hold subqueries, so the
proof is one induction over expressions and plans.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Soundness of `errorFree` -/

private theorem evalAggCall_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) (h : c.errorFree = true) :
    .err ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, heq⟩
  cases hagg : D.evalAgg env c.op xs with
  | ok _ => rw [hagg] at heq; cases heq
  | error u => cases u; exact LawfulDialect.aggErrorFree_spec c.op h env xs hagg

private theorem evalAggCalls_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    aggs.errorFree = true → .err ∉ evalAggCalls env aggs grp
  | _, .nil, _, _ => Outcomes.error_not_mem_pure _
  | _, .cons c cs, grp, h => by
    simp only [AggCalls.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both
      (evalAggCall_errorFree env c grp h.1)
      (evalAggCalls_errorFree env cs grp h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

private theorem evalWinFn_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    (frame : WinFrame) (part : List (Nat × Row D s)) (peerStart peerEnd groupIdx offset : Nat) :
    {ret : D.Ty} → (fn : WinFn D s ret) → fn.errorFree = true →
    evalWinFn env frame part peerStart peerEnd groupIdx offset fn ≠ .error ()
  | _, .rowNumber, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .rank, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .denseRank, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .agg op _ _, h => LawfulDialect.aggErrorFree_spec op h env _

private theorem evalWinPartition_evalRun_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    {ret : D.Ty} (call : WinCall D s ret) (part : List (Nat × Row D s))
    (h : call.errorFree = true) (peerStart peerEnd groupIdx : Nat) :
    ∀ (offset : Nat) (run : List (Nat × Row D s)),
      evalWinPartition.evalRun env call part peerStart peerEnd groupIdx offset run ≠ .error ()
  | _, [] => by simp only [evalWinPartition.evalRun, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | offset, (idx, r) :: rest => by
    simp only [evalWinPartition.evalRun, bind, Except.bind]
    have hfn := evalWinFn_errorFree env call.frame part peerStart peerEnd groupIdx offset call.fn h
    cases hv : evalWinFn env call.frame part peerStart peerEnd groupIdx offset call.fn with
    | error u => cases u; exact absurd hv hfn
    | ok v =>
      have htail := evalWinPartition_evalRun_errorFree env call part h peerStart peerEnd groupIdx
        (offset + 1) rest
      cases ht : evalWinPartition.evalRun env call part peerStart peerEnd groupIdx (offset + 1) rest with
      | error u => cases u; exact absurd ht htail
      | ok tail => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem evalWinPartition_evalRuns_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    {ret : D.Ty} (call : WinCall D s ret) (part : List (Nat × Row D s))
    (h : call.errorFree = true) :
    ∀ (startIdx groupIdx : Nat) (runs : List (List (Nat × Row D s))),
      evalWinPartition.evalRuns env call part startIdx groupIdx runs ≠ .error ()
  | _, _, [] => by simp only [evalWinPartition.evalRuns, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | startIdx, groupIdx, run :: rest => by
    simp only [evalWinPartition.evalRuns, bind, Except.bind]
    have hhead := evalWinPartition_evalRun_errorFree env call part h startIdx (startIdx + run.length)
      groupIdx startIdx run
    cases hh : evalWinPartition.evalRun env call part startIdx (startIdx + run.length) groupIdx startIdx run with
    | error u => cases u; exact absurd hh hhead
    | ok head =>
      have htail := evalWinPartition_evalRuns_errorFree env call part h (startIdx + run.length)
        (groupIdx + 1) rest
      cases ht : evalWinPartition.evalRuns env call part (startIdx + run.length) (groupIdx + 1) rest with
      | error u => cases u; exact absurd ht htail
      | ok tail => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem evalWinPart_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (h : call.errorFree = true) :
    .err ∉ evalWinPart env call part := by
  rintro ⟨sorted, _, _, heq⟩
  cases hrun : evalWinPartition env call sorted with
  | ok _ => rw [hrun] at heq; cases heq
  | error u => cases u; exact evalWinPartition_evalRuns_errorFree env call sorted h 0 0 _ hrun

private theorem evalWinCall_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) (h : call.errorFree = true) :
    .err ∉ evalWinCall env call indexed :=
  Outcomes.error_not_mem_map
    (error_not_mem_evalListMap (fun _ => evalWinPart_errorFree env call _ h) _)

private theorem evalWinCalls_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    calls.errorFree = true → .err ∉ evalWinCalls env indexed calls
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons c cs, h => by
    simp only [WinCalls.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both
      (evalWinCall_errorFree env c indexed h.1)
      (evalWinCalls_errorFree env indexed cs h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- A scalar subquery in `anyRow` mode never fails on its own. -/
private theorem error_not_mem_scalarOutcomes_anyRow {t : D.Ty} (b : Bag D [t]) :
    .err ∉ scalarOutcomes .anyRow b := by
  rintro ⟨xs, _, heq⟩
  match xs, heq with
  | [], h => cases h
  | [.cons _ .nil], h => cases h
  | .cons _ .nil :: _ :: _, h => cases h

/-- A scalar subquery in `errorOnMany` mode never fails when its input bag has
cardinality at most `1`. -/
private theorem error_not_mem_scalarOutcomes_of_card_le_one {t : D.Ty} {b : Bag D [t]}
    (hcard : b.card ≤ 1) : .err ∉ scalarOutcomes .errorOnMany b := by
  rintro ⟨xs, hxs, heq⟩
  have hlen : xs.length ≤ 1 := by
    rw [← Multiset.coe_card, hxs]; exact hcard
  match xs, hlen, heq with
  | [], _, h => cases h
  | [.cons _ .nil], _, h => cases h
  | _ :: _ :: _, hlen, _ => simp only [List.length_cons] at hlen; omega

/-- `DepKind.single.joinRows` never fails when given at most one matched pair. -/
private theorem joinRows_single_ne_error {a b : Schema D} (x : Row D a)
    {ms : List (Row D b × Option Bool)} (hlen : ms.length ≤ 1) :
    DepKind.single.joinRows x ms ≠ .error () := by
  have hflt : (ms.filter (·.2 == some true)).length ≤ 1 :=
    Nat.le_trans (List.length_filter_le _ _) hlen
  simp only [DepKind.joinRows]
  cases hm : ms.filter (·.2 == some true) with
  | nil => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | cons m rest =>
    cases rest with
    | nil => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
    | cons _ _ => rw [hm] at hflt; simp only [List.length_cons] at hflt; omega

/-- `evalPerLeftRow .single` never fails when the right side never fails, produces
bags of cardinality at most `1`, and the condition never fails. -/
private theorem error_not_mem_evalPerLeftRow_single {a b : Schema D} (bl : Bag D a)
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, .err ∉ right x)
    (hcard : ∀ x br, .ok br ∈ right x → br.card ≤ 1)
    (hp : ∀ x y, .err ∉ p x y) :
    .err ∉ evalPerLeftRow .single bl right p := by
  refine Outcomes.error_not_mem_map (error_not_mem_evalBagMap fun x => ?_)
  refine Outcomes.error_not_mem_bind (hr x) fun br hbr => ?_
  rintro ⟨ys, hys, herr⟩
  refine Outcomes.error_not_mem_bind
    (error_not_mem_evalListMap (fun y => Outcomes.error_not_mem_map (hp x y)) ys)
    (fun ms hms herr' => ?_) herr
  have hlen : ms.length ≤ 1 := by
    have hm : ms.length = ys.length := by
      clear hys hbr herr herr'
      induction ys generalizing ms with
      | nil =>
        cases Outcomes.ok_mem_pure.mp hms; rfl
      | cons y ys ih =>
        obtain ⟨_, _, _, hrest, hcons⟩ := Outcomes.ok_mem_both.mp hms
        cases Outcomes.ok_mem_pure.mp hcons
        simp only [List.length_cons, ih _ hrest]
    rw [hm, ← Multiset.coe_card, hys]
    exact hcard x br hbr
  simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr'
  cases h : DepKind.single.joinRows x ms with
  | error u => exact joinRows_single_ne_error x hlen (by cases u; exact h)
  | ok rs => rw [h] at herr'; cases herr'

/-- `evalBagMap` preserves cardinality on every `.ok` outcome. -/
private theorem card_eq_of_ok_mem_evalBagMap {α β : Type} {f : α → Outcomes β} :
    ∀ {b : Multiset α} {out : Multiset β}, .ok out ∈ evalBagMap b f → out.card = b.card := by
  intro b
  induction b using Multiset.induction_on with
  | empty =>
    intro out h
    rw [evalBagMap_zero] at h
    cases Outcomes.ok_mem_pure.mp h; rfl
  | @cons x xs ih =>
    intro out h
    rw [evalBagMap_cons] at h
    obtain ⟨_, rest, _, hrest, hcons⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hcons
    simp only [Multiset.card_cons, ih hrest]

/-- `evalBagFilter` does not increase cardinality on any `.ok` outcome. -/
private theorem card_le_of_ok_mem_evalBagFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ {b out : Multiset α}, .ok out ∈ evalBagFilter b p → out.card ≤ b.card := by
  intro b
  induction b using Multiset.induction_on with
  | empty =>
    intro out h
    rw [evalBagFilter_eq_join, evalBagMap_zero, Outcomes.map_pure] at h
    cases Outcomes.ok_mem_pure.mp h; exact Nat.le_refl 0
  | @cons x xs ih =>
    intro out h
    rw [evalBagFilter_eq_join, evalBagMap_cons] at h
    obtain ⟨bs, hboth, rfl⟩ := Outcomes.ok_mem_map.mp h
    obtain ⟨bx, rest, hbx, hrest, hcons⟩ := Outcomes.ok_mem_both.mp hboth
    cases Outcomes.ok_mem_pure.mp hcons
    obtain ⟨t, _, rfl⟩ := Outcomes.ok_mem_map.mp hbx
    have ih' : rest.join.card ≤ xs.card := ih (by
      rw [evalBagFilter_eq_join]
      exact ⟨.ok rest, hrest, rfl⟩)
    rw [Multiset.join_cons, Multiset.card_add, Multiset.card_cons]
    by_cases ht : t = some true
    · simp only [ht, ↓reduceIte, Multiset.card_singleton]; omega
    · simp only [ht, ↓reduceIte, Multiset.card_zero]; omega

/-- `IsDistinctRep` does not increase cardinality. -/
private theorem card_le_of_isDistinctRep_ef {s : Schema D} {b out : Bag D s}
    (hrep : IsDistinctRep b out) : out.card ≤ b.card := by
  have hnd : out.Nodup := Multiset.Nodup.of_map Row.key hrep.2.1
  have hsub : ∀ x, out.count x ≤ b.count x := fun x => by
    by_cases hx : x ∈ out
    · rw [Multiset.count_eq_one_of_mem hnd hx]
      exact Multiset.count_pos.mpr (hrep.1 x hx)
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  exact Multiset.card_le_card (Multiset.le_iff_count.mpr hsub)

/-- Soundness of `Plan.atMostOneRowSimple`: every bag returned by `eval M ρ p` has
cardinality at most `1`. -/
private theorem eval_atMostOneRowSimple (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.atMostOneRowSimple = true →
    ∀ b, .ok b ∈ eval M ρ p → b.card ≤ 1
  | _, .values .nil, _, b, hb => by
    cases Outcomes.ok_mem_pure.mp hb; simp only [Multiset.card_zero, Nat.zero_le]
  | _, .values (.cons _ .nil), _, b, hb => by
    obtain ⟨_, b', _, hb', hcons⟩ := Outcomes.ok_mem_both.mp hb
    cases Outcomes.ok_mem_pure.mp hb'
    cases Outcomes.ok_mem_pure.mp hcons
    rw [Multiset.card_cons, Multiset.card_zero]
  | _, .aggregate p .scalar aggs, _, b, hb => by
    simp only [eval] at hb
    obtain ⟨_, _, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨_, _, rfl⟩ := Outcomes.ok_mem_map.mp hmap
    simp only [Multiset.card_singleton, Nat.le_refl]
  | _, .aggregate p (.keys cols) aggs, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hrest⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨reps, hreps, hmap⟩ := Outcomes.ok_mem_bind.mp hrest
    obtain ⟨out, hrep, hout⟩ := hreps
    cases hout
    have hcard0 := eval_atMostOneRowSimple M ρ p h b₀ hb₀
    have hcard_reps : reps.card ≤ (b₀.map (·.select cols)).card := card_le_of_isDistinctRep_ef hrep
    rw [card_eq_of_ok_mem_evalBagMap hmap]
    exact Nat.le_trans hcard_reps (by rw [Multiset.card_map]; exact hcard0)
  | _, .limit p _ fetch off, h, b, hb => by
    simp only [Plan.atMostOneRowSimple, Bool.or_eq_true] at h
    obtain ⟨b₀, hb₀, xs, hxs, _, heq⟩ := Outcomes.ok_mem_bind.mp hb
    cases heq
    simp only [Multiset.coe_card, sliceRows]
    rcases h with hf | hp
    · cases fetch with
      | none => cases hf
      | some n =>
        cases n with
        | zero => simp only [List.take_zero, List.length_nil, Nat.zero_le]
        | succ m =>
          cases m with
          | zero => exact List.length_take_le 1 _
          | succ _ => cases hf
    · have hcard0 := eval_atMostOneRowSimple M ρ p hp b₀ hb₀
      have hlen : xs.length ≤ 1 := by rw [← Multiset.coe_card, hxs]; exact hcard0
      have hdrop : (xs.drop off).length ≤ 1 := Nat.le_trans (by simp only [List.length_drop]; omega) hlen
      cases fetch with
      | none => exact hdrop
      | some n => exact Nat.le_trans (List.length_take_le' n _) hdrop
  | _, .filter p _, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨b₀, hb₀, hflt⟩ := Outcomes.ok_mem_bind.mp hb
    exact Nat.le_trans (card_le_of_ok_mem_evalBagFilter hflt)
      (eval_atMostOneRowSimple M ρ p h b₀ hb₀)
  | _, .project p _, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨b₀, hb₀, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    rw [card_eq_of_ok_mem_evalBagMap hmap]
    exact eval_atMostOneRowSimple M ρ p h b₀ hb₀
  | _, .distinct p, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    exact Nat.le_trans (card_le_of_isDistinctRep_ef hrep)
      (eval_atMostOneRowSimple M ρ p h b₀ hb₀)
  | _, .window p _, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨b₀, hb₀, xs, hxs, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨cols, _, rfl⟩ := Outcomes.ok_mem_map.mp hmap
    have hcard0 := eval_atMostOneRowSimple M ρ p h b₀ hb₀
    have hlen : xs.length ≤ 1 := by rw [← Multiset.coe_card, hxs]; exact hcard0
    simpa only [Multiset.coe_card, List.length_zipWith] using Nat.le_trans (Nat.min_le_left _ _) hlen
  | _, .letRel _ body, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨_, _, xs, _, hb'⟩ := Outcomes.ok_mem_bind.mp hb
    exact eval_atMostOneRowSimple M (.rel xs ρ) body h b hb'
  | _, .letRec _ _ _ body, h, b, hb => by
    simp only [Plan.atMostOneRowSimple] at h
    obtain ⟨_, _, xs, _, hb'⟩ := Outcomes.ok_mem_bind.mp hb
    exact eval_atMostOneRowSimple M (.rel xs ρ) body h b hb'

/-- Every row produced by `evalEs M ρ es` agrees with `es.asLitOpts`. -/
private theorem evalEs_matchesLitOpts (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → {xs : Row D ts} →
    .ok xs ∈ evalEs M ρ es → Row.matchesLitOpts es.asLitOpts xs
  | _, .nil, .nil, _ => trivial
  | _, .cons e es, .cons x xs, h => by
    simp only [evalEs] at h
    obtain ⟨ra, hra, rb, hrb, hr⟩ := h
    cases ra with
    | err => cases rb <;> (rcases hr with h | h <;> cases h)
    | diverge => cases rb <;> (rcases hr with h | h <;> cases h)
    | ok a =>
      cases rb with
      | err => cases hr
      | diverge => cases hr
      | ok b =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr
        cases hr
        have htail := evalEs_matchesLitOpts M ρ es hrb
        cases e with
        | lit v =>
          simp only [evalE, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hra
          exact ⟨hra, htail⟩
        | var _ | call _ _ | and _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _
        | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
          exact htail

mutual

/-- If `e.errorFree = true`, then `evalE M ρ e` never contains `.err`. -/
theorem evalE_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.errorFree = true → .err ∉ evalE M ρ e
  | _, .var _, _ => Outcomes.error_not_mem_pure _
  | _, .lit _, _ => Outcomes.error_not_mem_pure _
  | _, .call f es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true, Bool.or_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs hxs herr => by
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
      cases hop : D.evalOp M.env f xs with
      | ok _ => rw [hop] at herr; cases herr
      | error u =>
        cases u
        rcases h.1 with hf | hfa
        · exact LawfulDialect.opErrorFree_spec f hf M.env xs hop
        · exact LawfulDialect.opErrorFreeArgs_spec f es.asLitOpts hfa M.env xs
            (evalEs_matchesLitOpts M ρ es hxs) hop
  | _, .and a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .or a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .not a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .ite c a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ c h.1.1) fun x _ => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h.1) fun x _ => ?_
    cases x with
    | some _ => exact Outcomes.error_not_mem_pure _
    | none => exact evalE_errorFree M ρ b h.2
  | _, .isNull a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .eq (t := t) a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1.2) (evalE_errorFree M ρ b h.2)
      fun x y _ _ => ?_
    cases x with
    | none => exact Outcomes.error_not_mem_pure _
    | some vx =>
      cases y with
      | none => exact Outcomes.error_not_mem_pure _
      | some vy =>
        simp only [LawfulDialect.eqIsKeyEq_spec t h.1.1 vx vy, Except.map, Outcomes.ofExcept,
          Outcome.ofExcept, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
  | _, .notDistinct a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .scalar .errorOnMany q, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ q h.2) fun b hb =>
      error_not_mem_scalarOutcomes_of_card_le_one (eval_atMostOneRowSimple M ρ q h.1 b hb)
  | _, .scalar .anyRow q, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ q h) fun b _ =>
      error_not_mem_scalarOutcomes_anyRow b
  | _, .quant k q e, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ q h.1) fun b _ =>
      Outcomes.error_not_mem_map (error_not_mem_evalQuant k b fun r =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2))
  | _, .opaqueOp op es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs _ =>
      M.interpOp_errorFree op xs h.1

/-- If `es.errorFree = true`, then `evalEs M ρ es` never contains `.err`. -/
theorem evalEs_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.errorFree = true → .err ∉ evalEs M ρ es
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons e es, h => by
    simp only [Exprs.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ e h.1) (evalEs_errorFree M ρ es h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- If `p.errorFree = true`, then `eval M ρ p` never contains `.err`. -/
theorem eval_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.errorFree = true → .err ∉ eval M ρ p
  | _, .scan _, _ => Outcomes.error_not_mem_pure _
  | _, .values rs, h => evalRows_errorFree M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagFilter fun r =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2)
  | _, .project p es, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagMap fun r => evalEs_errorFree M (.row r ρ) es h.2
  | _, .distinct p, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun b _ =>
      error_not_mem_distinctOutcomes b
  | _, .join .inner l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun _ _ _ _ => error_not_mem_evalBagFilter fun xy =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row xy ρ) c h.2)
  | _, .join .left l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin false bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .full l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin true bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .semi l r c, h | _, .join .anti l r c, h | _, .join .antiNA l r c, h
  | _, .join .mark l r c, h | _, .join .mark2 l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl _ _ _ => error_not_mem_evalPerLeftRow (by decide) bl
        (fun _ => Outcomes.error_not_mem_pure _) fun x y =>
          Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .single l r c, h => by
    simp only [Plan.errorFree, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl br _ hbr => error_not_mem_evalPerLeftRow_single bl
        (fun _ => Outcomes.error_not_mem_pure _)
        (fun _ br' hbr' => by
          cases Outcomes.ok_mem_pure.mp hbr'
          exact eval_atMostOneRowSimple M ρ r h.1.1.1 br hbr)
        fun x y => Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .depJoin k l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    rcases h.1.1.1 with hk | hr1
    · exact Outcomes.error_not_mem_bind (eval_errorFree M ρ l h.1.1.2) fun bl _ =>
        error_not_mem_evalPerLeftRow hk bl (fun x => eval_errorFree M (.row x ρ) r h.1.2)
          fun x y => Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
    · cases k with
      | single =>
        exact Outcomes.error_not_mem_bind (eval_errorFree M ρ l h.1.1.2) fun bl _ =>
          error_not_mem_evalPerLeftRow_single bl (fun x => eval_errorFree M (.row x ρ) r h.1.2)
            (fun x br hbr => eval_atMostOneRowSimple M (.row x ρ) r hr1 br hbr)
            fun x y => Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
      | inner | left | semi | anti | antiNA | mark | mark2 =>
        exact Outcomes.error_not_mem_bind (eval_errorFree M ρ l h.1.1.2) fun bl _ =>
          error_not_mem_evalPerLeftRow (by decide) bl (fun x => eval_errorFree M (.row x ρ) r h.1.2)
            fun x y => Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .letRel b body, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ b h.1) fun _ _ =>
      error_not_mem_overLists fun xs => eval_errorFree M (.rel xs ρ) body h.2
  | _, .letRec _ _ _ _, h => by cases h
  | _, .relRef _, _ => Outcomes.error_not_mem_pure _
  | _, .setOp .union all l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun bl br _ _ => ?_
    cases all with
    | true => exact Outcomes.error_not_mem_pure _
    | false => exact error_not_mem_distinctOutcomes _
  | _, .setOp .intersect _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .setOp .except _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .limit p _ _ _, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun _ _ ⟨_, _, _, heq⟩ => by cases heq
  | _, .window p calls, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_overLists fun xs =>
        Outcomes.error_not_mem_map (evalWinCalls_errorFree M.env (enumRows xs) calls h.2)
  | _, .aggregate p .scalar aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs b h.2)
  | _, .aggregate p (.keys cols) aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    simp only [eval]
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_bind (error_not_mem_distinctOutcomes _) fun reps _ =>
        error_not_mem_evalBagMap fun kv =>
          Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs _ h.2)
  | _, .opaquePlan op ps, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalPlans_errorFree M ρ ps h.2) fun bs _ =>
      M.interpPlan_errorFree op bs h.1

/-- If `ps.errorFree = true`, then `evalPlans M ρ ps` never contains `.err`. -/
theorem evalPlans_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.errorFree = true → .err ∉ evalPlans M ρ ps
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons p ps, h => by
    simp only [Plans.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ p h.1) (evalPlans_errorFree M ρ ps h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- If `rs.errorFree = true`, then `evalRows M ρ rs` never contains `.err`. -/
theorem evalRows_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.errorFree = true → .err ∉ evalRows M ρ rs
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons es rs, h => by
    simp only [Rows.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalEs_errorFree M ρ es h.1)
      (evalRows_errorFree M ρ rs h.2) (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

end

/-- Soundness of `Expr.errorFree`: statically error-free expressions satisfy
`Expr.ErrorFree C e` under any constraints `C` (`SPEC.md` §7). -/
theorem Expr.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e : Expr D Γ t} (h : e.errorFree = true) : Expr.ErrorFree C e :=
  fun M _ ρ => evalE_errorFree M ρ e h

/-- Soundness of `Exprs.errorFree`: statically error-free expression lists
satisfy `Exprs.ErrorFree C es`. -/
theorem Exprs.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.errorFree = true) : Exprs.ErrorFree C es :=
  fun M _ ρ => evalEs_errorFree M ρ es h

/-- Soundness of `AggCalls.errorFree`: an aggregate call list that is
statically error-free satisfies `AggCalls.ErrorFree` (`SPEC.md` §7). -/
theorem AggCalls.errorFree_sound [LawfulDialect D] {s as : Schema D}
    {aggs : AggCalls D s as} (h : aggs.errorFree = true) : AggCalls.ErrorFree aggs :=
  fun env grp => evalAggCalls_errorFree env aggs grp h

/-- Soundness of `WinCalls.errorFree`: a window call list that is statically
error-free satisfies `WinCalls.ErrorFree` (`SPEC.md` §7). -/
theorem WinCalls.errorFree_sound [LawfulDialect D] {s ws : Schema D}
    {calls : WinCalls D s ws} (h : calls.errorFree = true) : WinCalls.ErrorFree calls :=
  fun env indexed => evalWinCalls_errorFree env indexed calls h

/-- Soundness of `Plan.errorFree`: no evaluation of a statically error-free plan
yields `Outcome.err`, under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.errorFree = true) : Plan.ErrorFree C p :=
  fun M _ ρ => eval_errorFree M ρ p h

/-- `Exprs.errorFreeExcept` reads true only if every expression at a column `keep`
rejects is statically error-free. -/
private theorem Exprs.errorFree_get_of_errorFreeExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.errorFreeExcept keep = true → {t : D.Ty} → (c : Col ts t) → keep c = false →
    (es.get c).errorFree = true
  | _, .cons e _, _, h, _, .here, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true,
      false_or] at h
    exact h.1
  | _, .cons _ es, _, h, _, .there c, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true] at h
    exact Exprs.errorFree_get_of_errorFreeExcept es h.2 c hc

/-- Soundness of `Exprs.errorFreeExcept`: every expression at a column `keep`
rejects cannot fail. -/
theorem Exprs.errorFreeExcept_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} {keep : {t : D.Ty} → Col ts t → Bool}
    (h : es.errorFreeExcept keep = true) {t : D.Ty} (c : Col ts t) (hc : keep c = false) :
    Expr.ErrorFree C (es.get c) :=
  Expr.errorFree_sound (Exprs.errorFree_get_of_errorFreeExcept es h c hc)

/-! ## Soundness of `terminates` -/

private theorem evalAggCall_terminates (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) : .diverge ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, heq⟩
  exact Outcomes.diverge_not_mem_ofExcept (D.evalAgg env c.op xs) heq

private theorem evalAggCalls_terminates (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    .diverge ∉ evalAggCalls env aggs grp
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons c cs, grp =>
    Outcomes.diverge_not_mem_both
      (evalAggCall_terminates env c grp)
      (evalAggCalls_terminates env cs grp)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

private theorem evalWinPart_terminates (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    .diverge ∉ evalWinPart env call part := by
  rintro ⟨sorted, _, _, heq⟩
  exact Outcomes.diverge_not_mem_ofExcept (evalWinPartition env call sorted) heq

private theorem evalWinCalls_terminates (env : D.Env) {s : Schema D}
    (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    .diverge ∉ evalWinCalls env indexed calls
  | _, .nil => Outcomes.diverge_not_mem_pure _
  | _, .cons c cs =>
    Outcomes.diverge_not_mem_both
      (Outcomes.diverge_not_mem_map
        (diverge_not_mem_evalListMap (fun _ => evalWinPart_terminates env c _) _))
      (evalWinCalls_terminates env indexed cs)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

private theorem diverge_not_mem_scalarOutcomes {t : D.Ty} (m : ScalarMode) (b : Bag D [t]) :
    .diverge ∉ scalarOutcomes m b := by
  rintro ⟨xs, _, heq⟩
  exact Outcomes.diverge_not_mem_ofExcept (m.ofRows xs) heq

private theorem evalRecSteps_terminates_of_work_zero (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) (n : Nat) :
    .diverge ∉ evalRecSteps all step n 0 0 := by
  cases n <;> simp only [evalRecSteps, ↓reduceIte, Outcomes.diverge_not_mem_pure, not_false_eq_true]

private theorem not_diverges_of_work_zero (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) (acc₀ : Bag D s) :
    ¬ Diverges all step acc₀ 0 := by
  rintro ⟨_, work, _, hw0, hstep⟩
  exact (hstep 0).1 hw0

private theorem evalRecSteps_terminates_of_step_zero (all : Bool) {s : Schema D} :
    ∀ (n : Nat) (acc work : Bag D s),
      .diverge ∉ evalRecSteps all (fun _ => Outcomes.pure 0) n acc work
  | 0, acc, work => by
    simp only [evalRecSteps]
    split
    · exact Outcomes.diverge_not_mem_pure _
    · exact Set.notMem_empty _
  | n + 1, acc, work => by
    simp only [evalRecSteps]
    split
    · exact Outcomes.diverge_not_mem_pure _
    · refine Outcomes.diverge_not_mem_bind (Outcomes.diverge_not_mem_pure _) fun next hnext => ?_
      cases Outcomes.ok_mem_pure.mp hnext
      cases all with
      | true =>
        simp only [↓reduceIte]
        exact evalRecSteps_terminates_of_step_zero true n (acc + 0) 0
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Outcomes.diverge_not_mem_bind (fun ⟨_, _, heq⟩ => by cases heq) fun fresh _ => ?_
        exact evalRecSteps_terminates_of_step_zero false n (acc + fresh) fresh

private theorem not_diverges_of_step_zero (all : Bool) {s : Schema D} (acc₀ work₀ : Bag D s) :
    ¬ Diverges all (fun _ => Outcomes.pure 0) acc₀ work₀ := by
  rintro ⟨acc, work, _, _, hstep⟩
  obtain ⟨_, next, hnext, htrans⟩ := hstep 0
  cases Outcomes.ok_mem_pure.mp hnext
  have hw1 := (hstep 1).1
  cases all with
  | true =>
    simp only [↓reduceIte] at htrans
    exact hw1 htrans.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htrans
    obtain ⟨fresh, hrep, _, hwf⟩ := htrans
    have hfresh0 : fresh = 0 := Multiset.le_zero.mp hrep.1
    exact hw1 (hwf.trans hfresh0)

mutual

/-- If `e.terminates = true`, then `evalE M ρ e` never contains `.diverge`. -/
theorem evalE_terminates (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.terminates = true → .diverge ∉ evalE M ρ e
  | _, .var _, _ => Outcomes.diverge_not_mem_pure _
  | _, .lit _, _ => Outcomes.diverge_not_mem_pure _
  | _, .call _ es, h =>
    Outcomes.diverge_not_mem_bind (evalEs_terminates M ρ es h) fun _ _ =>
      Outcomes.diverge_not_mem_ofExcept _
  | _, .and a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (evalE_terminates M ρ a h.1) (evalE_terminates M ρ b h.2)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)
  | _, .or a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (evalE_terminates M ρ a h.1) (evalE_terminates M ρ b h.2)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)
  | _, .not a, h =>
    Outcomes.diverge_not_mem_bind (evalE_terminates M ρ a h)
      (fun _ _ => Outcomes.diverge_not_mem_pure _)
  | _, .ite c a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    refine Outcomes.diverge_not_mem_bind (evalE_terminates M ρ c h.1.1) fun x _ => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_terminates M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_terminates M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    refine Outcomes.diverge_not_mem_bind (evalE_terminates M ρ a h.1) fun x _ => ?_
    cases x with
    | some _ => exact Outcomes.diverge_not_mem_pure _
    | none => exact evalE_terminates M ρ b h.2
  | _, .isNull a, h =>
    Outcomes.diverge_not_mem_bind (evalE_terminates M ρ a h)
      (fun _ _ => Outcomes.diverge_not_mem_pure _)
  | _, .eq a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    refine Outcomes.diverge_not_mem_both (evalE_terminates M ρ a h.1) (evalE_terminates M ρ b h.2)
      fun x y _ _ => ?_
    cases x with
    | none => exact Outcomes.diverge_not_mem_pure _
    | some _ =>
      cases y with
      | none => exact Outcomes.diverge_not_mem_pure _
      | some _ => exact Outcomes.diverge_not_mem_ofExcept _
  | _, .notDistinct a b, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (evalE_terminates M ρ a h.1) (evalE_terminates M ρ b h.2)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)
  | _, .scalar m q, h =>
    Outcomes.diverge_not_mem_bind (eval_terminates M ρ q h) fun b _ =>
      diverge_not_mem_scalarOutcomes m b
  | _, .quant k q e, h => by
    simp only [Expr.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ q h.1) fun b _ =>
      Outcomes.diverge_not_mem_map (diverge_not_mem_evalQuant k b fun r =>
        Outcomes.diverge_not_mem_map (evalE_terminates M (.row r ρ) e h.2))
  | _, .opaqueOp op es, h =>
    Outcomes.diverge_not_mem_bind (evalEs_terminates M ρ es h) fun xs _ =>
      M.interpOp_terminates op xs

/-- If `es.terminates = true`, then `evalEs M ρ es` never contains `.diverge`. -/
theorem evalEs_terminates (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.terminates = true → .diverge ∉ evalEs M ρ es
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons e es, h => by
    simp only [Exprs.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (evalE_terminates M ρ e h.1) (evalEs_terminates M ρ es h.2)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- If `p.terminates = true`, then `eval M ρ p` never contains `.diverge`. -/
theorem eval_terminates (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.terminates = true → .diverge ∉ eval M ρ p
  | _, .scan _, _ => Outcomes.diverge_not_mem_pure _
  | _, .values rs, h => evalRows_terminates M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h.1) fun _ _ =>
      diverge_not_mem_evalBagFilter fun r =>
        Outcomes.diverge_not_mem_map (evalE_terminates M (.row r ρ) e h.2)
  | _, .project p es, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h.1) fun _ _ =>
      diverge_not_mem_evalBagMap fun r => evalEs_terminates M (.row r ρ) es h.2
  | _, .distinct p, h =>
    Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h) fun b _ =>
      diverge_not_mem_distinctOutcomes b
  | _, .join .inner l r c, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1.1) (eval_terminates M ρ r h.1.2)
      fun _ _ _ _ => diverge_not_mem_evalBagFilter fun xy =>
        Outcomes.diverge_not_mem_map (evalE_terminates M (.row xy ρ) c h.2)
  | _, .join .left l r c, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1.1) (eval_terminates M ρ r h.1.2)
      fun bl br _ _ => diverge_not_mem_evalOuterJoin false bl br fun x y =>
        Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c h.2)
  | _, .join .full l r c, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1.1) (eval_terminates M ρ r h.1.2)
      fun bl br _ _ => diverge_not_mem_evalOuterJoin true bl br fun x y =>
        Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c h.2)
  | _, .join .semi l r c, h | _, .join .anti l r c, h | _, .join .antiNA l r c, h
  | _, .join .mark l r c, h | _, .join .mark2 l r c, h | _, .join .single l r c, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1.1) (eval_terminates M ρ r h.1.2)
      fun bl _ _ _ => diverge_not_mem_evalPerLeftRow _ bl
        (fun _ => Outcomes.diverge_not_mem_pure _) fun x y =>
          Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c h.2)
  | _, .depJoin k l r c, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ l h.1.1) fun bl _ =>
      diverge_not_mem_evalPerLeftRow k bl (fun x => eval_terminates M (.row x ρ) r h.1.2)
        fun x y => Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c h.2)
  | _, .letRel b body, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ b h.1) fun _ _ =>
      diverge_not_mem_overLists fun xs => eval_terminates M (.rel xs ρ) body h.2
  | _, .letRec (a := a) all base step body, h => by
    simp only [Plan.terminates] at h
    have hbaseZero : ∀ (hb : base = .values .nil) (hbody : body.terminates = true),
        .diverge ∉ eval M ρ (.letRec all base step body) := by
      intro hb hbody
      subst hb
      refine Outcomes.diverge_not_mem_bind ?_ fun _ _ =>
        diverge_not_mem_overLists fun xs => eval_terminates M (.rel xs ρ) body hbody
      refine Outcomes.diverge_not_mem_bind (Outcomes.diverge_not_mem_pure _) fun b₀ hb₀ => ?_
      cases Outcomes.ok_mem_pure.mp hb₀
      refine Outcomes.diverge_not_mem_bind ?_ fun r₀ hr₀ => ?_
      · cases all with
        | true => exact Outcomes.diverge_not_mem_pure _
        | false => exact diverge_not_mem_distinctOutcomes _
      · have hr0 : r₀ = 0 := by
          cases all with
          | true => exact Outcomes.ok_mem_pure.mp hr₀
          | false =>
            obtain ⟨out, hrep, hout⟩ := hr₀
            cases hout
            exact Multiset.eq_zero_of_forall_notMem fun x hx =>
              Multiset.notMem_zero x (hrep.1 x hx)
        subst hr0
        rintro (⟨n, hn⟩ | ⟨_, hdiv⟩)
        · exact evalRecSteps_terminates_of_work_zero all _ n hn
        · exact not_diverges_of_work_zero all _ 0 hdiv
    have hstepZero : ∀ (hs : step = .values .nil)
        (hb : .diverge ∉ eval M ρ base) (hbody : body.terminates = true),
        .diverge ∉ eval M ρ (.letRec all base step body) := by
      intro hs hb hbody
      subst hs
      refine Outcomes.diverge_not_mem_bind ?_ fun _ _ =>
        diverge_not_mem_overLists fun xs => eval_terminates M (.rel xs ρ) body hbody
      refine Outcomes.diverge_not_mem_bind hb fun b₀ _ => ?_
      refine Outcomes.diverge_not_mem_bind ?_ fun r₀ _ => ?_
      · cases all with
        | true => exact Outcomes.diverge_not_mem_pure _
        | false => exact diverge_not_mem_distinctOutcomes _
      · have hstepEq : (fun (work : Bag D a) => overLists work fun xs =>
            eval M (.rel xs ρ) (.values (.nil : Rows D (.rel a :: Γ) a))) =
            (fun (_ : Bag D a) => Outcomes.pure (0 : Bag D a)) := by
          funext work
          ext r
          simp only [overLists, eval, evalRows, Outcomes.pure, Set.mem_ofPred_eq,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => by
            obtain ⟨xs, hxs⟩ := Quotient.exists_rep work; exact ⟨xs, hxs, hr⟩⟩
        rw [hstepEq]
        rintro (⟨n, hn⟩ | ⟨_, hdiv⟩)
        · exact evalRecSteps_terminates_of_step_zero all n r₀ r₀ hn
        · exact not_diverges_of_step_zero all r₀ r₀ hdiv
    split at h
    · exact hbaseZero rfl h
    · simp only [Bool.and_eq_true] at h
      exact hstepZero rfl (eval_terminates M ρ base h.1) h.2
    · cases h
  | _, .relRef _, _ => Outcomes.diverge_not_mem_pure _
  | _, .setOp .union all l r, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    refine Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1) (eval_terminates M ρ r h.2)
      fun bl br _ _ => ?_
    cases all with
    | true => exact Outcomes.diverge_not_mem_pure _
    | false => exact diverge_not_mem_distinctOutcomes _
  | _, .setOp .intersect _ l r, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1) (eval_terminates M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .setOp .except _ l r, h => by
    simp only [Plan.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ l h.1) (eval_terminates M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .limit p _ _ _, h =>
    Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h) fun _ _ ⟨_, _, _, heq⟩ => by cases heq
  | _, .window p calls, h =>
    Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h) fun _ _ =>
      diverge_not_mem_overLists fun xs =>
        Outcomes.diverge_not_mem_map (evalWinCalls_terminates M.env (enumRows xs) calls)
  | _, .aggregate p .scalar aggs, h =>
    Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h) fun b _ =>
      Outcomes.diverge_not_mem_map (evalAggCalls_terminates M.env aggs b)
  | _, .aggregate p (.keys _) aggs, h => by
    simp only [eval]
    exact Outcomes.diverge_not_mem_bind (eval_terminates M ρ p h) fun b _ =>
      Outcomes.diverge_not_mem_bind (diverge_not_mem_distinctOutcomes _) fun _ _ =>
        diverge_not_mem_evalBagMap fun _ =>
          Outcomes.diverge_not_mem_map (evalAggCalls_terminates M.env aggs _)
  | _, .opaquePlan op ps, h =>
    Outcomes.diverge_not_mem_bind (evalPlans_terminates M ρ ps h) fun bs _ =>
      M.interpPlan_terminates op bs

/-- If `ps.terminates = true`, then `evalPlans M ρ ps` never contains `.diverge`. -/
theorem evalPlans_terminates (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.terminates = true → .diverge ∉ evalPlans M ρ ps
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons p ps, h => by
    simp only [Plans.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (eval_terminates M ρ p h.1) (evalPlans_terminates M ρ ps h.2)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- If `rs.terminates = true`, then `evalRows M ρ rs` never contains `.diverge`. -/
theorem evalRows_terminates (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.terminates = true → .diverge ∉ evalRows M ρ rs
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons es rs, h => by
    simp only [Rows.terminates, Bool.and_eq_true] at h
    exact Outcomes.diverge_not_mem_both (evalEs_terminates M ρ es h.1)
      (evalRows_terminates M ρ rs h.2) (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

end

/-- Soundness of `Expr.terminates`: statically terminating expressions satisfy
`Expr.Terminates C e` under any constraints `C`. -/
theorem Expr.terminates_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e : Expr D Γ t} (h : e.terminates = true) : Expr.Terminates C e :=
  fun M _ ρ => evalE_terminates M ρ e h

/-- Soundness of `Exprs.terminates`: statically terminating expression lists
satisfy `Exprs.Terminates C es`. -/
theorem Exprs.terminates_sound {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.terminates = true) : Exprs.Terminates C es :=
  fun M _ ρ => evalEs_terminates M ρ es h

/-- Soundness of `Plan.terminates`: no evaluation of a statically terminating plan
yields `.diverge`, under any constraints `C`. -/
theorem Plan.terminates_sound {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.terminates = true) : Plan.Terminates C p :=
  fun M _ ρ => eval_terminates M ρ p h

private theorem Exprs.terminates_get_of_terminatesExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.terminatesExcept keep = true → {t : D.Ty} → (c : Col ts t) → keep c = false →
    (es.get c).terminates = true
  | _, .cons e _, _, h, _, .here, hc => by
    simp only [Exprs.terminatesExcept, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true,
      false_or] at h
    exact h.1
  | _, .cons _ es, _, h, _, .there c, hc => by
    simp only [Exprs.terminatesExcept, Bool.and_eq_true] at h
    exact Exprs.terminates_get_of_terminatesExcept es h.2 c hc

/-- Soundness of `Exprs.terminatesExcept`: every expression at a column `keep`
rejects cannot diverge. -/
theorem Exprs.terminatesExcept_sound {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} {keep : {t : D.Ty} → Col ts t → Bool}
    (h : es.terminatesExcept keep = true) {t : D.Ty} (c : Col ts t) (hc : keep c = false) :
    Expr.Terminates C (es.get c) :=
  Expr.terminates_sound (Exprs.terminates_get_of_terminatesExcept es h c hc)

mutual

/-- Every statically error-free expression is statically terminating. -/
theorem Expr.errorFree_terminates {Γ : Ctx D} :
    {t : D.Ty} → (e : Expr D Γ t) → e.errorFree = true → e.terminates = true
  | _, .var _, _ => rfl
  | _, .lit _, _ => rfl
  | _, .call _ es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact es.errorFree_terminates h.2
  | _, .and a b, h | _, .or a b, h | _, .coalesce a b, h | _, .notDistinct a b, h => by
    simp only [Expr.errorFree, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨a.errorFree_terminates h.1, b.errorFree_terminates h.2⟩
  | _, .not a, h | _, .isNull a, h => a.errorFree_terminates h
  | _, .ite c a b, h => by
    simp only [Expr.errorFree, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨c.errorFree_terminates h.1.1, a.errorFree_terminates h.1.2⟩, b.errorFree_terminates h.2⟩
  | _, .eq a b, h => by
    simp only [Expr.errorFree, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨a.errorFree_terminates h.1.2, b.errorFree_terminates h.2⟩
  | _, .scalar .errorOnMany q, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact q.errorFree_terminates h.2
  | _, .scalar .anyRow q, h => q.errorFree_terminates h
  | _, .quant _ q e, h => by
    simp only [Expr.errorFree, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨q.errorFree_terminates h.1, e.errorFree_terminates h.2⟩
  | _, .opaqueOp _ es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact es.errorFree_terminates h.2

/-- Every statically error-free expression list is statically terminating. -/
theorem Exprs.errorFree_terminates {Γ : Ctx D} :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.errorFree = true → es.terminates = true
  | _, .nil, _ => rfl
  | _, .cons e es, h => by
    simp only [Exprs.errorFree, Exprs.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨e.errorFree_terminates h.1, es.errorFree_terminates h.2⟩

/-- Every statically error-free plan is statically terminating. -/
theorem Plan.errorFree_terminates {Γ : Ctx D} :
    {s : Schema D} → (p : Plan D Γ s) → p.errorFree = true → p.terminates = true
  | _, .scan _, _ => rfl
  | _, .values rs, h => rs.errorFree_terminates h
  | _, .filter p e, h => by
    simp only [Plan.errorFree, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.errorFree_terminates h.1, e.errorFree_terminates h.2⟩
  | _, .project p es, h => by
    simp only [Plan.errorFree, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.errorFree_terminates h.1, es.errorFree_terminates h.2⟩
  | _, .distinct p, h | _, .limit p _ _ _, h => p.errorFree_terminates h
  | _, .join _ l r c, h | _, .depJoin _ l r c, h => by
    simp only [Plan.errorFree, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨l.errorFree_terminates h.1.1.2, r.errorFree_terminates h.1.2⟩,
      c.errorFree_terminates h.2⟩
  | _, .setOp _ _ l r, h => by
    simp only [Plan.errorFree, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨l.errorFree_terminates h.1, r.errorFree_terminates h.2⟩
  | _, .aggregate p _ _, h | _, .window p _, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact p.errorFree_terminates h.1
  | _, .letRel b body, h => by
    simp only [Plan.errorFree, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨b.errorFree_terminates h.1, body.errorFree_terminates h.2⟩
  | _, .letRec _ _ _ _, h => by cases h
  | _, .relRef _, _ => rfl
  | _, .opaquePlan _ ps, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact ps.errorFree_terminates h.2

/-- Every statically error-free plan list is statically terminating. -/
theorem Plans.errorFree_terminates {Γ : Ctx D} :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.errorFree = true → ps.terminates = true
  | _, .nil, _ => rfl
  | _, .cons p ps, h => by
    simp only [Plans.errorFree, Plans.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.errorFree_terminates h.1, ps.errorFree_terminates h.2⟩

/-- Every statically error-free row list is statically terminating. -/
theorem Rows.errorFree_terminates {Γ : Ctx D} :
    {s : Schema D} → (rs : Rows D Γ s) → rs.errorFree = true → rs.terminates = true
  | _, .nil, _ => rfl
  | _, .cons es rs, h => by
    simp only [Rows.errorFree, Rows.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨es.errorFree_terminates h.1, rs.errorFree_terminates h.2⟩

end

/-- `Exprs.errorFreeExcept` implies `Exprs.terminatesExcept`. -/
theorem Exprs.errorFreeExcept_terminatesExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.errorFreeExcept keep = true → es.terminatesExcept keep = true
  | _, .nil, _, _ => rfl
  | _, .cons e es, keep, h => by
    simp only [Exprs.errorFreeExcept, Exprs.terminatesExcept, Bool.and_eq_true,
      Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp id (e.errorFree_terminates), es.errorFreeExcept_terminatesExcept h.2⟩

mutual

/-- Every statically deterministic expression is statically terminating. -/
theorem Expr.deterministic_terminates {Γ : Ctx D} :
    {t : D.Ty} → (e : Expr D Γ t) → e.deterministic = true → e.terminates = true
  | _, .var _, _ => rfl
  | _, .lit _, _ => rfl
  | _, .call _ es, h => es.deterministic_terminates h
  | _, .and a b, h | _, .or a b, h | _, .coalesce a b, h | _, .eq a b, h
  | _, .notDistinct a b, h => by
    simp only [Expr.deterministic, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨a.deterministic_terminates h.1, b.deterministic_terminates h.2⟩
  | _, .not a, h | _, .isNull a, h => a.deterministic_terminates h
  | _, .ite c a b, h => by
    simp only [Expr.deterministic, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨c.deterministic_terminates h.1.1, a.deterministic_terminates h.1.2⟩,
      b.deterministic_terminates h.2⟩
  | _, .scalar .errorOnMany q, h => q.deterministic_terminates h
  | _, .scalar .anyRow _, h => by cases h
  | _, .quant _ q e, h => by
    simp only [Expr.deterministic, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨q.deterministic_terminates h.1, e.deterministic_terminates h.2⟩
  | _, .opaqueOp _ es, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact es.deterministic_terminates h.2

/-- Every statically deterministic expression list is statically terminating. -/
theorem Exprs.deterministic_terminates {Γ : Ctx D} :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.deterministic = true → es.terminates = true
  | _, .nil, _ => rfl
  | _, .cons e es, h => by
    simp only [Exprs.deterministic, Exprs.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨e.deterministic_terminates h.1, es.deterministic_terminates h.2⟩

/-- Every statically deterministic plan is statically terminating. -/
theorem Plan.deterministic_terminates {Γ : Ctx D} :
    {s : Schema D} → (p : Plan D Γ s) → p.deterministic = true → p.terminates = true
  | _, .scan _, _ => rfl
  | _, .values rs, h => rs.deterministic_terminates h
  | _, .filter p e, h => by
    simp only [Plan.deterministic, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.deterministic_terminates h.1, e.deterministic_terminates h.2⟩
  | _, .project p es, h => by
    simp only [Plan.deterministic, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.deterministic_terminates h.1, es.deterministic_terminates h.2⟩
  | _, .distinct p, h | _, .limit p _ _ _, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact p.deterministic_terminates h.2
  | _, .join _ l r c, h | _, .depJoin _ l r c, h => by
    simp only [Plan.deterministic, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨l.deterministic_terminates h.1.1, r.deterministic_terminates h.1.2⟩,
      c.deterministic_terminates h.2⟩
  | _, .setOp op _ l r, h => by
    cases op <;> simp only [Plan.deterministic, Plan.terminates, Bool.and_eq_true] at h ⊢ <;>
      exact ⟨l.deterministic_terminates h.1.2, r.deterministic_terminates h.2⟩
  | _, .aggregate p _ _, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact p.deterministic_terminates h.1.1
  | _, .window _ _, h => by cases h
  | _, .letRel b body, h => by
    simp only [Plan.deterministic, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨b.deterministic_terminates h.1, body.deterministic_terminates h.2⟩
  | _, .letRec _ _ _ _, h => by cases h
  | _, .relRef _, _ => rfl
  | _, .opaquePlan _ ps, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact ps.deterministic_terminates h.2

/-- Every statically deterministic plan list is statically terminating. -/
theorem Plans.deterministic_terminates {Γ : Ctx D} :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.deterministic = true → ps.terminates = true
  | _, .nil, _ => rfl
  | _, .cons p ps, h => by
    simp only [Plans.deterministic, Plans.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨p.deterministic_terminates h.1, ps.deterministic_terminates h.2⟩

/-- Every statically deterministic row list is statically terminating. -/
theorem Rows.deterministic_terminates {Γ : Ctx D} :
    {s : Schema D} → (rs : Rows D Γ s) → rs.deterministic = true → rs.terminates = true
  | _, .nil, _ => rfl
  | _, .cons es rs, h => by
    simp only [Rows.deterministic, Rows.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨es.deterministic_terminates h.1, rs.deterministic_terminates h.2⟩

end

/-! ## Non-vacuity examples

The example of a column equality, which is error-free only at a type with
`eqIsKeyEq`, is in `Dialects/PostgresLawful.lean`, where a concrete dialect
discharges the flag. -/

/-- Concrete example: `EXISTS (SELECT * FROM t WHERE c IS NULL)` cannot fail. -/
example [LawfulDialect D] (u : D.Ty) :
    Expr.ErrorFree (D := D) (Γ := []) []
      (.quant .any (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))
        (.lit (some (D.ofBool true)))) :=
  Expr.errorFree_sound rfl

/-- Concrete example: a `DISTINCT` over a filter with an `IS NULL` predicate on a
base table cannot fail. -/
example [LawfulDialect D] (u : D.Ty) :
    Plan.ErrorFree (D := D) (Γ := []) []
      (.distinct (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))) :=
  Plan.errorFree_sound rfl

end Sqlemma
