module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.JoinRows
public import Sqlemma.Laws.LetRel
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.LetRec

/-!
# Rewrite laws for `Plan.letRec`

Semantic laws and soundness proofs for the `letRec` rules of
`Rewrite/LetRec.lean` (`SPEC.md` §12 M6.3):

* `letRec_unused` (`RefinesRemoveErr`): dropping a recursive binding that the
  body does not mention. Never `Equiv`, because the recursive fixpoint may
  diverge even when `base` and `step` are error-free.
* `letRec_empty_base` (`Equiv`): collapsing `letRec all (values .nil) step body`
  to `letRel (values .nil) body`.
* `letRec_empty_step` (`Equiv`): collapsing `letRec all base (values .nil) body`
  to `letRel (if all then base else distinct base) body`.
* `filter_push_letRec` (`Equiv`): pushing a `filter` into a `letRec` body.
* `project_push_letRec` (`Equiv`): pushing a `project` into a `letRec` body.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- `exceptOutcomes false 0 b = Outcomes.pure 0`. -/
private theorem exceptOutcomes_distinct_zero_left {s : Schema D} (b : Bag D s) :
    exceptOutcomes false 0 b = Outcomes.pure 0 := by
  ext r
  simp only [exceptOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, ⟨hsub, _⟩, rfl⟩
    rw [Multiset.le_zero.mp hsub]
  · rintro rfl
    refine ⟨0, ⟨le_rfl, fun k => ?_⟩, rfl⟩
    simp only [Multiset.map_zero, Multiset.count_zero, gt_iff_lt, lt_self_iff_false, false_and,
      Bool.false_eq_true, ↓reduceIte]

/-- Bounded recursive iteration with an empty working table immediately returns
the accumulator. -/
private theorem evalRecSteps_zero_work (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) (n : Nat) (acc : Bag D s) :
    evalRecSteps all step n acc 0 = Outcomes.pure acc := by
  cases n <;> simp only [evalRecSteps, ↓reduceIte]

/-- No diverging trace can start from an empty working table. -/
private theorem not_diverges_zero_work (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) (acc : Bag D s) :
    ¬ Diverges all step acc 0 := by
  rintro ⟨_, work, _, hw0, hstep⟩
  exact (hstep 0).1 hw0

/-- With a constant empty step `fun _ => Outcomes.pure 0`, every bounded
iteration yields a subset of `Outcomes.pure r₀`. -/
private theorem evalRecSteps_empty_step_subset (all : Bool) {s : Schema D} (r₀ : Bag D s) :
    ∀ n : Nat, evalRecSteps all (fun _ => Outcomes.pure 0) n r₀ r₀ ⊆ Outcomes.pure r₀
  | 0 => by
    simp only [evalRecSteps]
    split
    · exact Set.Subset.rfl
    · exact Set.empty_subset _
  | n + 1 => by
    simp only [evalRecSteps]
    split
    · exact Set.Subset.rfl
    · rw [Outcomes.bind_pure]
      cases all with
      | true =>
        simp only [↓reduceIte, add_zero, evalRecSteps_zero_work]
        exact Set.Subset.rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, exceptOutcomes_distinct_zero_left,
          Outcomes.bind_pure, add_zero, evalRecSteps_zero_work]
        exact Set.Subset.rfl

/-- With a constant empty step `fun _ => Outcomes.pure 0`, one iteration suffices
to yield `Outcomes.pure r₀`. -/
private theorem evalRecSteps_empty_step_one (all : Bool) {s : Schema D} (r₀ : Bag D s) :
    evalRecSteps all (fun _ => Outcomes.pure 0) 1 r₀ r₀ = Outcomes.pure r₀ := by
  simp only [evalRecSteps]
  split
  · rfl
  · rw [Outcomes.bind_pure]
    cases all with
    | true => simp only [↓reduceIte, add_zero]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, exceptOutcomes_distinct_zero_left,
        Outcomes.bind_pure, add_zero]

/-- A constant empty step cannot diverge. -/
private theorem not_diverges_empty_step (all : Bool) {s : Schema D} (r₀ : Bag D s) :
    ¬ Diverges all (fun _ => Outcomes.pure 0) r₀ r₀ := by
  rintro ⟨acc, work, _, _, hstep⟩
  obtain ⟨_, next, hnext, htrans⟩ := hstep 0
  have hnext0 : next = 0 := Outcomes.ok_mem_pure.mp hnext
  subst hnext0
  have hw1 : work 1 = 0 := by
    cases all with
    | true => exact htrans.2
    | false =>
      obtain ⟨fresh, ⟨hsub, _⟩, _, hfw⟩ := htrans
      exact hfw.trans (Multiset.le_zero.mp hsub)
  exact (hstep 1).1 hw1

/-! ## Dead `letRec` elimination -/

/-- Dropping a terminating `letRec` binding that the body does not mention
refines the original up to error removal (the recursive fixpoint is no longer
evaluated and may have failed). -/
theorem letRec_unused [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (all : Bool) (base : Plan D Γ a) (step : Plan D (.rel a :: Γ) a) (body : Plan D Γ s)
    (ht : Plan.Terminates C (.letRec all base step (.relRef .here))) :
    RefinesRemoveErr C (.letRec all base step (body.rename (Ren.weaken Γ (.rel a)))) body := by
  intro M hM ρ
  have heval : eval M ρ (.letRec all base step (body.rename (Ren.weaken Γ (.rel a)))) =
      (evalRec all (eval M ρ base) (fun w => overLists w fun xs => eval M (.rel xs ρ) step)).bind
        fun _ => eval M ρ body := by
    simp only [eval]
    congr 1; funext res
    have hfun : (fun xs : List (Row D a) =>
        eval M (.rel xs ρ) (body.rename (Ren.weaken Γ (.rel a)))) = fun _ => eval M ρ body := by
      funext xs
      exact eval_rename M (RenAgrees.weaken_rel ρ xs) body
    rw [hfun]
    exact overLists_eq res fun _ => eval M ρ body
  have hrec_eq : evalRec all (eval M ρ base)
      (fun w => overLists w fun xs => eval M (.rel xs ρ) step) =
      eval M ρ (.letRec all base step (.relRef .here)) := by
    simp only [eval, Valuation.lookupRel, overLists_eq, Outcomes.bind_pure_self]
  have hrec_ne : (evalRec all (eval M ρ base)
      (fun w => overLists w fun xs => eval M (.rel xs ρ) step)).Nonempty :=
    hrec_eq ▸ eval_nonempty M ρ (.letRec all base step (.relRef .here))
  have hrec_nd : .diverge ∉ evalRec all (eval M ρ base)
      (fun w => overLists w fun xs => eval M (.rel xs ρ) step) :=
    hrec_eq ▸ ht M hM ρ
  intro hnoerr
  rw [heval] at hnoerr ⊢
  have hrec_noerr : .err ∉ evalRec all (eval M ρ base)
      (fun w => overLists w fun xs => eval M (.rel xs ρ) step) :=
    fun herr => hnoerr (Or.inl ⟨rfl, herr⟩)
  rw [Outcomes.bind_const hrec_ne hrec_noerr hrec_nd]

/-! ## Empty base case -/

/-- A recursive CTE whose base term is `values .nil` has an empty initial
working table, so the recursive step never runs and the binding is equivalent
to `letRel (values .nil) body`. -/
theorem letRec_empty_base (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (all : Bool) (step : Plan D (.rel a :: Γ) a) (body : Plan D (.rel a :: Γ) s) :
    Equiv C (.letRec all (.values .nil) step body) (.letRel (.values .nil) body) := by
  intro M _ ρ
  change eval M ρ (.letRel (.values .nil) body) = eval M ρ (.letRec all (.values .nil) step body)
  simp only [eval, evalRows]
  congr 1
  symm
  let S : Bag D a → Outcomes (Bag D a) := fun w => overLists w fun xs => eval M (.rel xs ρ) step
  change evalRec all (Outcomes.pure 0) S = Outcomes.pure 0
  have hinit : (if all then Outcomes.pure (0 : Bag D a) else distinctOutcomes 0) =
      Outcomes.pure 0 := by
    cases all with
    | true => rfl
    | false => exact distinctOutcomes_of_nodup (by simp only [Multiset.map_zero, Multiset.nodup_zero])
  simp only [evalRec, Outcomes.bind_pure, hinit]
  ext r
  simp only [Set.mem_union, Set.mem_ofPred_eq, evalRecSteps_zero_work, not_diverges_zero_work,
    and_false, or_false, exists_const]

/-- `letRecEmptyBase` is sound (`letRec_empty_base`). -/
theorem letRecEmptyBase_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : letRecEmptyBase p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRec all base step body =>
    cases base with
    | values rs =>
      cases rs with
      | nil =>
        simp only [letRecEmptyBase, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact letRec_empty_base C all step body
      | cons _ _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## Empty recursive step -/

/-- A recursive CTE whose recursive term is `values .nil` produces no new rows
after the base term, so it is equivalent to `letRel base body` (when
`all = true`) or `letRel (distinct base) body` (when `all = false`). -/
theorem letRec_empty_step (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (all : Bool) (base : Plan D Γ a) (body : Plan D (.rel a :: Γ) s) :
    Equiv C (.letRec all base (.values .nil) body)
      (.letRel (if all then base else .distinct base) body) := by
  intro M _ ρ
  change eval M ρ (.letRel (if all then base else .distinct base) body) =
    eval M ρ (.letRec all base (.values .nil) body)
  simp only [eval, evalRows]
  congr 1
  symm
  have hstep : (fun w : Bag D a => overLists w fun _ => Outcomes.pure (0 : Bag D a)) =
      fun _ => Outcomes.pure 0 := by
    funext w
    exact overLists_eq w fun _ => Outcomes.pure 0
  rw [hstep]
  have hinner : ∀ r₀ : Bag D a,
      ({ r | ∃ n : Nat, r ∈ evalRecSteps all (fun _ => Outcomes.pure 0) n r₀ r₀ } ∪
       { r | r = .diverge ∧ Diverges all (fun _ => Outcomes.pure 0) r₀ r₀ }) =
      Outcomes.pure r₀ := by
    intro r₀
    ext r
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_diverges_empty_step, and_false, or_false]
    constructor
    · rintro ⟨n, hn⟩
      exact evalRecSteps_empty_step_subset all r₀ n hn
    · intro hr
      exact ⟨1, by rw [evalRecSteps_empty_step_one]; exact hr⟩
  have hrec : evalRec all (eval M ρ base) (fun _ => Outcomes.pure 0) =
      (eval M ρ base).bind fun b₀ => if all then Outcomes.pure b₀ else distinctOutcomes b₀ := by
    simp only [evalRec, hinner, Outcomes.bind_pure_self]
  rw [hrec]
  cases all with
  | true =>
    simp only [↓reduceIte, Outcomes.bind_pure_self]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, eval]

/-- `letRecEmptyStep` is sound (`letRec_empty_step`). -/
theorem letRecEmptyStep_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : letRecEmptyStep p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRec all base step body =>
    cases step with
    | values rs =>
      cases rs with
      | nil =>
        simp only [letRecEmptyStep, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact letRec_empty_step C all base body
      | cons _ _ => cases h
    | _ => cases h
  | _ => cases h

/-- `letRecUnused` is sound (`letRec_empty_base`, `letRec_empty_step`,
`letRel_unused`, `letRel_unused_equiv`). -/
theorem letRecUnused_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : letRecUnused p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRec all base step body =>
    simp only [letRecUnused] at h
    split at h
    · rename_i body' hs
      rw [← Plan.rename_weaken_of_strengthen hs]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Rel.trans (letRec_empty_base C all step _)
          (letRel_unused_equiv C (.values .nil) body'
            (fun _ _ _ => Outcomes.error_not_mem_pure _)
            (fun _ _ _ => Outcomes.diverge_not_mem_pure _))
      · split at h
        · rename_i hbf
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hef : (if all then base else .distinct base).errorFree = true := by
            cases all <;> exact hbf
          exact Rel.trans (letRec_empty_step C all base _)
            (letRel_unused_equiv C (if all then base else .distinct base) body'
              (Plan.errorFree_sound hef)
              (Plan.terminates_sound ((if all then base else .distinct base).errorFree_terminates hef)))
        · split at h
          · rename_i hterm
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ht : (if all then base else .distinct base).terminates = true := by
              cases all <;> exact hterm
            have heq := letRec_empty_step C all base (body'.rename (Ren.weaken Γ (.rel _)))
            have href := letRel_unused C (if all then base else .distinct base) body'
              (Plan.terminates_sound ht)
            intro M hM ρ
            have h1 := heq M hM ρ
            have h2 := href M hM ρ
            exact h1 ▸ h2
          · cases h
      · cases h
    · cases h
  | _ => cases h

/-! ## Pushing `filter` and `project` into `letRec` -/

/-- Pushing a `filter` inside a `letRec` body is equivalent to the original. -/
theorem filter_push_letRec (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (all : Bool) (base : Plan D Γ a) (step : Plan D (.rel a :: Γ) a)
    (body : Plan D (.rel a :: Γ) s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter (.letRec all base step body) e)
      (.letRec all base step (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) := by
  intro M _ ρ
  change eval M ρ (.letRec all base step
      (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) =
    eval M ρ (.filter (.letRec all base step body) e)
  simp only [eval, Outcomes.bind_assoc, bind_overLists]
  congr 1; funext res; congr 1; funext xs; congr 1; funext bs; congr 1; funext r
  exact congrArg (Outcomes.map truthOf) (evalE_rename M ((RenAgrees.weaken_rel ρ xs).lift_row r) e)

/-- `filterPushLetRec` is sound (`filter_push_letRec`). -/
theorem filterPushLetRec_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterPushLetRec p = some (q, g)) : Rel g C p q := by
  cases p with
  | filter inp e =>
    cases inp with
    | letRec all base step body =>
      simp only [filterPushLetRec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact filter_push_letRec C all base step body e
    | _ => cases h
  | _ => cases h

/-- Pushing a `project` inside a `letRec` body is equivalent to the original. -/
theorem project_push_letRec (C : List (Constraint D)) {Γ : Ctx D} {a s s' : Schema D}
    (all : Bool) (base : Plan D Γ a) (step : Plan D (.rel a :: Γ) a)
    (body : Plan D (.rel a :: Γ) s) (es : Exprs D (.row s :: Γ) s') :
    Equiv C (.project (.letRec all base step body) es)
      (.letRec all base step (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) := by
  intro M _ ρ
  change eval M ρ (.letRec all base step
      (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) =
    eval M ρ (.project (.letRec all base step body) es)
  simp only [eval, Outcomes.bind_assoc, bind_overLists]
  congr 1; funext res; congr 1; funext xs; congr 1; funext bs; congr 1; funext r
  exact evalEs_rename M ((RenAgrees.weaken_rel ρ xs).lift_row r) es

/-- `projectPushLetRec` is sound (`project_push_letRec`). -/
theorem projectPushLetRec_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPushLetRec p = some (q, g)) : Rel g C p q := by
  cases p with
  | project inp es =>
    cases inp with
    | letRec all base step body =>
      simp only [projectPushLetRec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact project_push_letRec C all base step body es
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

/-- Non-vacuity of `letRec_unused`. -/
example [LawfulDialect D] (u : D.Ty) :
    RefinesRemoveErr (D := D) (Γ := []) []
      (.letRec true (.values .nil) (.relRef .here)
        ((.scan ⟨"b", [u]⟩ : Plan D [] [u]).rename (Ren.weaken [] (.rel [u]))))
      (.scan ⟨"b", [u]⟩) :=
  letRec_unused [] true (.values .nil) (.relRef .here) (.scan ⟨"b", [u]⟩) fun M _ ρ => by
    rw [← letRec_empty_base (D := D) [] true (.relRef .here) (.relRef .here) M (fun _ h => nomatch h) ρ]
    exact Plan.terminates_sound (C := ([] : List (Constraint D))) rfl M (fun _ h => nomatch h) ρ

/-- Non-vacuity of `letRec_empty_base`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) (s := [u]) []
      (.letRec false (.values .nil) (.relRef .here) (.relRef .here))
      (.letRel (.values .nil) (.relRef .here)) :=
  letRec_empty_base [] false (.relRef .here) (.relRef .here)

/-- Non-vacuity of `letRec_empty_step` (`all = true`). -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRec true (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here))
      (.letRel (.scan ⟨"t", [u]⟩) (.relRef .here)) :=
  letRec_empty_step [] true (.scan ⟨"t", [u]⟩) (.relRef .here)

/-- Non-vacuity of `letRec_empty_step` (`all = false`). -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRec false (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here))
      (.letRel (.distinct (.scan ⟨"t", [u]⟩)) (.relRef .here)) :=
  letRec_empty_step [] false (.scan ⟨"t", [u]⟩) (.relRef .here)

/-- Non-vacuity of `filter_push_letRec`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.filter (.letRec true (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here))
        (.isNull (.var (.here .here))))
      (.letRec true (.scan ⟨"t", [u]⟩) (.values .nil)
        (.filter (.relRef .here)
          ((.isNull (.var (.here .here)) : Expr D [.row [u]] D.boolTy).rename
            ((Ren.weaken [] (.rel [u])).lift (.row [u]))))) :=
  filter_push_letRec [] true (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here)
    (.isNull (.var (.here .here)))

/-- Non-vacuity of `project_push_letRec`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.project (.letRec true (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here))
        (.cons (.var (.here .here)) .nil))
      (.letRec true (.scan ⟨"t", [u]⟩) (.values .nil)
        (.project (.relRef .here)
          ((.cons (.var (.here .here)) .nil : Exprs D [.row [u]] [u]).rename
            ((Ren.weaken [] (.rel [u])).lift (.row [u]))))) :=
  project_push_letRec [] true (.scan ⟨"t", [u]⟩) (.values .nil) (.relRef .here)
    (.cons (.var (.here .here)) .nil)

end Sqlemma
