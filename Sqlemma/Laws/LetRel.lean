module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Core.JoinRows
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.LetRel

/-!
# Rewrite laws for `Plan.letRel`

Semantic laws and soundness proofs for the `letRel` rules of
`Rewrite/LetRel.lean` (`SPEC.md` §12 M6.1):

* `letRel_id` (`Equiv`): `letRel b (relRef .here) ≈ b`.
* `letRel_unused` (`RefinesRemoveErr`) and `letRel_unused_equiv` (`Equiv` given
  `Plan.ErrorFree`): dropping a binding that the body does not mention.
* `letRel_inline` (`RefinesRemoveErr` given `Plan.Deterministic`) and
  `letRel_inline_equiv` (`Equiv` given `Plan.Deterministic` and `Plan.ErrorFree`):
  substituting a bound plan for every reference to it in the body.
* `letRel_assoc` (`Equiv`): flattening a nested `letRel` in binding position.
* `filter_push_letRel` (`Equiv`): pushing a `filter` into a `letRel` body.
* `project_push_letRel` (`Equiv`): pushing a `project` into a `letRel` body.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## `letRel` identity -/

/-- Binding a plan `b` and immediately referencing it is equivalent to `b`. -/
theorem letRel_id (C : List (Constraint D)) {Γ : Ctx D} {a : Schema D} (b : Plan D Γ a) :
    Equiv C (.letRel b (.relRef .here)) b := by
  intro M _ ρ
  change eval M ρ b = (eval M ρ b).bind fun bb => overLists bb fun xs => Outcomes.pure (xs : Bag D a)
  simp only [overLists_eq, Outcomes.bind_pure_self]

/-- `letRelId` is sound (`letRel_id`). -/
theorem letRelId_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : letRelId p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRel b body =>
    cases body with
    | relRef v =>
      cases v with
      | here =>
        simp only [letRelId, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact letRel_id C b
      | there _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## Dead `letRel` elimination -/

/-- Shared proof for `letRel_unused` and `letRel_unused_equiv`. -/
private theorem letRel_unused_rel [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a s : Schema D} {g : Guarantee} (b : Plan D Γ a) (body : Plan D Γ s)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ Plan.ErrorFree C b)) :
    Rel g C (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) body := by
  intro M hM ρ
  have heval : eval M ρ (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) =
      (eval M ρ b).bind fun _ => eval M ρ body := by
    simp only [eval]
    congr 1; funext bb
    have hfun : (fun xs : List (Row D a) =>
        eval M (.rel xs ρ) (body.rename (Ren.weaken Γ (.rel a)))) = fun _ => eval M ρ body := by
      funext xs
      exact eval_rename M (RenAgrees.weaken_rel ρ xs) body
    rw [hfun]
    exact overLists_eq bb fun _ => eval M ρ body
  rw [heval]
  refine Outcomes.Rel.of_eq_of_err (F := .error () ∈ eval M ρ b) ?_ ?_ ?_
  · intro hne
    exact (Outcomes.bind_const (eval_nonempty M ρ b) hne).symm
  · intro herr
    exact Or.inl ⟨rfl, herr⟩
  · rcases hg with rfl | ⟨rfl, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hb M hM ρ⟩

/-- Dropping a `letRel` binding that the body does not mention refines the
original up to error removal (the bound plan is no longer evaluated). -/
theorem letRel_unused [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (b : Plan D Γ a) (body : Plan D Γ s) :
    RefinesRemoveErr C (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) body :=
  letRel_unused_rel b body (Or.inl rfl)

/-- Dropping a `letRel` binding that the body does not mention is equivalent to
the original when the bound plan cannot fail. -/
theorem letRel_unused_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D Γ s) (hb : Plan.ErrorFree C b) :
    Equiv C (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) body :=
  letRel_unused_rel b body (Or.inr ⟨rfl, hb⟩)

/-- `letRelUnused` is sound (`letRel_unused`, `letRel_unused_equiv`). -/
theorem letRelUnused_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : letRelUnused p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRel b body =>
    simp only [letRelUnused] at h
    split at h
    · rename_i body' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← Plan.rename_weaken_of_strengthen hs]
      split
      · rename_i hbf
        exact letRel_unused_equiv C b body' (Plan.errorFree_sound hbf)
      · exact letRel_unused C b body'
    · cases h
  | _ => cases h

/-! ## `letRel` inlining -/

/-- Shared proof for `letRel_inline` and `letRel_inline_equiv`. -/
private theorem letRel_inline_rel [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a s : Schema D} {g : Guarantee} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ Plan.ErrorFree C b)) :
    Rel g C (.letRel b body) (body.substRel (RelSub.single b)) := by
  intro M hM ρ
  refine Outcomes.Rel.of_eq_of_err (F := .error () ∈ eval M ρ b) ?_ ?_ ?_
  · intro hne
    obtain ⟨r₀, hr₀⟩ :=
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
    cases r₀ with
    | error u =>
      cases u
      exact absurd (hr₀ ▸ rfl : .error () ∈ eval M ρ b) hne
    | ok bb =>
      have hpure : eval M ρ b = Outcomes.pure bb := hr₀
      simp only [eval, hpure, Outcomes.bind_pure]
      have hbody : (overLists bb fun xs => eval M (.rel xs ρ) body) =
          overLists bb fun _ => eval M ρ (body.substRel (RelSub.single b)) := by
        ext r
        simp only [overLists, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨xs, hxs, hr⟩
          refine ⟨xs, hxs, ?_⟩
          rw [eval_substRel M (RelSubAgrees.single (hxs.symm ▸ hpure)) body]
          exact hr
        · rintro ⟨xs, hxs, hr⟩
          refine ⟨xs, hxs, ?_⟩
          rw [← eval_substRel M (RelSubAgrees.single (hxs.symm ▸ hpure)) body]
          exact hr
      rw [hbody, overLists_eq bb fun _ => eval M ρ (body.substRel (RelSub.single b))]
  · intro herr
    exact Or.inl ⟨rfl, herr⟩
  · rcases hg with rfl | ⟨rfl, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hb M hM ρ⟩

/-- Inlining a deterministic `letRel` binding into its body refines the original
up to error removal (errors in `b` may disappear if `b` is unused or only in a
lazy position). -/
theorem letRel_inline [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s) (hd : Plan.Deterministic C b) :
    RefinesRemoveErr C (.letRel b body) (body.substRel (RelSub.single b)) :=
  letRel_inline_rel b body hd (Or.inl rfl)

/-- Inlining a deterministic, error-free `letRel` binding into its body is
equivalent to the original. -/
theorem letRel_inline_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (hb : Plan.ErrorFree C b) :
    Equiv C (.letRel b body) (body.substRel (RelSub.single b)) :=
  letRel_inline_rel b body hd (Or.inr ⟨rfl, hb⟩)

private theorem outcomes_bind_error_singleton {α β : Type} (f : α → Outcomes β) :
    ({.error ()} : Outcomes α).bind f = {.error ()} := by
  ext r
  simp only [Outcomes.bind, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, h, _⟩)
    · rfl
    · cases h
  · rintro rfl
    exact Or.inl ⟨rfl, trivial⟩

private theorem outcomes_both_error_singleton_left {α β γ : Type} {ry : Outcomes β}
    (hry : ry.Nonempty) (f : α → β → Outcomes γ) :
    Outcomes.both ({.error ()} : Outcomes α) ry f = {.error ()} := by
  ext r
  simp only [Outcomes.both, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ra, rfl, rb, _, hr⟩
    cases rb <;> exact hr
  · rintro rfl
    obtain ⟨rb, hrb⟩ := hry
    exact ⟨.error (), rfl, rb, hrb, by cases rb <;> rfl⟩

private theorem outcomes_both_error_singleton_right {α β γ : Type} {rx : Outcomes α}
    (hrx : rx.Nonempty) (f : α → β → Outcomes γ) :
    Outcomes.both rx ({.error ()} : Outcomes β) f = {.error ()} := by
  ext r
  simp only [Outcomes.both, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ra, _, rb, rfl, hr⟩
    cases ra <;> exact hr
  · rintro rfl
    obtain ⟨ra, hra⟩ := hrx
    exact ⟨ra, hra, .error (), rfl, by cases ra <;> rfl⟩

private theorem overLists_error_singleton {a : Schema D} {α : Type} (b : Bag D a) :
    overLists b (fun _ => ({.error ()} : Outcomes α)) = {.error ()} := by
  rw [overLists_eq b (fun _ => ({.error ()} : Outcomes α))]

private theorem eval_substRel_eq_error_of_usesRelStrictly [LawfulDialect D]
    (M : Model D) {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a)
    {s : Schema D} (p : Plan D Γ s) (hp : p.usesRelStrictly x = true)
    {Δ : Ctx D} (ρ : Valuation D Δ) (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), v.sameAs x = true → eval M ρ (σ.rel v) = {.error ()}) :
    eval M ρ (p.substRel σ) = {.error ()} := by
  match p with
  | .scan _ | .values _ | .letRec _ _ _ _ | .opaquePlan _ _ =>
    cases hp
  | .relRef v =>
    exact hσ v hp
  | .filter p e =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .project p es =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .distinct p =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .limit p ks f o =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .aggregate p g aggs =>
    cases g <;>
      simp only [Plan.substRel, eval,
        eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .window p calls =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσ, outcomes_bind_error_singleton]
  | .join k l r c =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true] at hp
    rcases hp with hl | hr
    · cases k <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x l hl ρ σ hσ] <;>
        exact outcomes_both_error_singleton_left (eval_nonempty M ρ _) _
    · cases k <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x r hr ρ σ hσ] <;>
        exact outcomes_both_error_singleton_right (eval_nonempty M ρ _) _
  | .setOp op all l r =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true] at hp
    rcases hp with hl | hr
    · cases op <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x l hl ρ σ hσ] <;>
        exact outcomes_both_error_singleton_left (eval_nonempty M ρ _) _
    · cases op <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x r hr ρ σ hσ] <;>
        exact outcomes_both_error_singleton_right (eval_nonempty M ρ _) _
  | .depJoin k l r c =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x l hp ρ σ hσ, outcomes_bind_error_singleton]
  | .letRel b body =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true] at hp
    simp only [Plan.substRel, eval]
    rcases hp with hb | hbody
    · rw [eval_substRel_eq_error_of_usesRelStrictly M x b hb ρ σ hσ, outcomes_bind_error_singleton]
    · have hbody_err : ∀ bb,
          overLists bb (fun xs => eval M (.rel xs ρ) (body.substRel (σ.lift (.rel _)))) =
            {.error ()} := by
        intro bb
        have hfun : (fun xs => eval M (.rel xs ρ) (body.substRel (σ.lift (.rel _)))) =
            fun _ => {.error ()} := by
          funext xs
          refine eval_substRel_eq_error_of_usesRelStrictly M (.there x) body hbody (.rel xs ρ)
            (σ.lift (.rel _)) fun v hv => ?_
          cases v with
          | here => cases hv
          | there v' =>
            simp only [RelSub.lift, RelSub.liftRel, eval_rename M (RenAgrees.weaken_rel ρ xs)]
            exact hσ v' hv
        rw [hfun, overLists_error_singleton]
      simp only [hbody_err]
      ext r
      simp only [Outcomes.bind, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, _, rfl⟩) <;> rfl
      · rintro rfl
        obtain ⟨rb, hrb⟩ := eval_nonempty M ρ (b.substRel σ)
        cases rb with
        | error u => cases u; exact Or.inl ⟨rfl, hrb⟩
        | ok bb => exact Or.inr ⟨bb, hrb, rfl⟩

/-- Inlining a deterministic `letRel` binding into a body that evaluates `.here`
strictly is equivalent to the original even when `b` may fail. -/
theorem letRel_inline_strict_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (hstrict : body.usesRelStrictly .here = true) :
    Equiv C (.letRel b body) (body.substRel (RelSub.single b)) := by
  intro M hM ρ
  by_cases herr : .error () ∈ eval M ρ b
  · have hbeq : eval M ρ b = {.error ()} := by
      obtain ⟨r₀, hr₀⟩ :=
        outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
      rw [hr₀, Set.mem_singleton_iff] at herr
      exact herr ▸ hr₀
    show eval M ρ (body.substRel (RelSub.single b)) = eval M ρ (.letRel b body)
    simp only [eval, hbeq, outcomes_bind_error_singleton]
    refine eval_substRel_eq_error_of_usesRelStrictly M .here body hstrict ρ (RelSub.single b)
      fun v hv => ?_
    cases v with
    | here => exact hbeq
    | there _ => cases hv
  · obtain ⟨r₀, hr₀⟩ :=
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
    cases r₀ with
    | error u =>
      cases u
      exact absurd (hr₀ ▸ rfl : .error () ∈ eval M ρ b) herr
    | ok bb =>
      have hpure : eval M ρ b = Outcomes.pure bb := hr₀
      show eval M ρ (body.substRel (RelSub.single b)) = eval M ρ (.letRel b body)
      simp only [eval, hpure, Outcomes.bind_pure]
      have hbody : (overLists bb fun xs => eval M (.rel xs ρ) body) =
          overLists bb fun _ => eval M ρ (body.substRel (RelSub.single b)) := by
        ext r
        simp only [overLists, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨xs, hxs, hr⟩
          refine ⟨xs, hxs, ?_⟩
          rw [eval_substRel M (RelSubAgrees.single (hxs.symm ▸ hpure)) body]
          exact hr
        · rintro ⟨xs, hxs, hr⟩
          refine ⟨xs, hxs, ?_⟩
          rw [← eval_substRel M (RelSubAgrees.single (hxs.symm ▸ hpure)) body]
          exact hr
      rw [hbody, overLists_eq bb fun _ => eval M ρ (body.substRel (RelSub.single b))]

/-- Concrete non-vacuity example for `letRel_inline_strict_equiv`: inlining a
deterministic CTE that is strictly referenced by the body. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) []
      (.letRel (.scan t) (.filter (.relRef .here) (.lit (some (D.ofBool true)))))
      (.filter (.scan t) (.lit (some (D.ofBool true)))) :=
  letRel_inline_strict_equiv [] (.scan t) (.filter (.relRef .here) (.lit (some (D.ofBool true))))
    (Plan.deterministic_sound rfl) rfl

/-- `letRelInline` is sound (`letRel_inline`, `letRel_inline_equiv`, `letRel_inline_strict_equiv`). -/
theorem letRelInline_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : letRelInline p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRel b body =>
    simp only [letRelInline] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · rename_i hor
        rcases Bool.or_eq_true_iff.mp hor with hbf | hstrict
        · exact letRel_inline_equiv C b body (Plan.deterministic_sound hcond.1)
            (Plan.errorFree_sound hbf)
        · exact letRel_inline_strict_equiv C b body (Plan.deterministic_sound hcond.1) hstrict
      · exact letRel_inline C b body (Plan.deterministic_sound hcond.1)
    · cases h
  | _ => cases h

/-! ## `letRel` associativity -/

/-- Flattening a nested `letRel` in binding position into two sequential
`letRel` bindings is equivalent to the original. -/
theorem letRel_assoc (C : List (Constraint D)) {Γ : Ctx D} {a₁ a₂ s : Schema D}
    (b₁ : Plan D Γ a₁) (b₂ : Plan D (.rel a₁ :: Γ) a₂) (body : Plan D (.rel a₂ :: Γ) s) :
    Equiv C (.letRel (.letRel b₁ b₂) body)
      (.letRel b₁ (.letRel b₂ (body.rename ((Ren.weaken Γ (.rel a₁)).lift (.rel a₂))))) := by
  intro M _ ρ
  change eval M ρ (.letRel b₁ (.letRel b₂ (body.rename ((Ren.weaken Γ (.rel a₁)).lift (.rel a₂))))) =
    eval M ρ (.letRel (.letRel b₁ b₂) body)
  simp only [eval, Outcomes.bind_assoc, bind_overLists]
  congr 1; funext bb₁; congr 1; funext xs₁; congr 1; funext bb₂; congr 1; funext xs₂
  exact eval_rename M ((RenAgrees.weaken_rel ρ xs₁).lift_rel xs₂) body

/-- `letRelAssoc` is sound (`letRel_assoc`). -/
theorem letRelAssoc_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : letRelAssoc p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRel b body =>
    cases b with
    | letRel b₁ b₂ =>
      simp only [letRelAssoc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact letRel_assoc C b₁ b₂ body
    | _ => cases h
  | _ => cases h

/-! ## Pushing `filter` and `project` into `letRel` -/

/-- Pushing a `filter` inside a `letRel` body is equivalent to the original. -/
theorem filter_push_letRel (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter (.letRel b body) e)
      (.letRel b (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) := by
  intro M _ ρ
  change eval M ρ (.letRel b (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) =
    eval M ρ (.filter (.letRel b body) e)
  simp only [eval, Outcomes.bind_assoc, bind_overLists]
  congr 1; funext bb; congr 1; funext xs; congr 1; funext bs; congr 1; funext r
  exact congrArg (Outcomes.map truthOf) (evalE_rename M ((RenAgrees.weaken_rel ρ xs).lift_row r) e)

/-- `filterPushLetRel` is sound (`filter_push_letRel`). -/
theorem filterPushLetRel_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterPushLetRel p = some (q, g)) : Rel g C p q := by
  cases p with
  | filter inp e =>
    cases inp with
    | letRel b body =>
      simp only [filterPushLetRel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact filter_push_letRel C b body e
    | _ => cases h
  | _ => cases h

/-- Pushing a `project` inside a `letRel` body is equivalent to the original. -/
theorem project_push_letRel (C : List (Constraint D)) {Γ : Ctx D} {a s s' : Schema D}
    (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s) (es : Exprs D (.row s :: Γ) s') :
    Equiv C (.project (.letRel b body) es)
      (.letRel b (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) := by
  intro M _ ρ
  change eval M ρ (.letRel b (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift (.row s))))) =
    eval M ρ (.project (.letRel b body) es)
  simp only [eval, Outcomes.bind_assoc, bind_overLists]
  congr 1; funext bb; congr 1; funext xs; congr 1; funext bs; congr 1; funext r
  exact evalEs_rename M ((RenAgrees.weaken_rel ρ xs).lift_row r) es

/-- `projectPushLetRel` is sound (`project_push_letRel`). -/
theorem projectPushLetRel_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPushLetRel p = some (q, g)) : Rel g C p q := by
  cases p with
  | project inp es =>
    cases inp with
    | letRel b body =>
      simp only [projectPushLetRel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact project_push_letRel C b body es
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

/-- Non-vacuity of `letRel_id`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) [] (.letRel (.scan ⟨"t", [u]⟩) (.relRef .here)) (.scan ⟨"t", [u]⟩) :=
  letRel_id [] (.scan ⟨"t", [u]⟩)

/-- Non-vacuity of `letRel_unused` and `letRel_unused_equiv`. -/
example [LawfulDialect D] (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRel (.scan ⟨"a", [u]⟩) ((.scan ⟨"b", [u]⟩ : Plan D [] [u]).rename (Ren.weaken [] (.rel [u]))))
      (.scan ⟨"b", [u]⟩) :=
  letRel_unused_equiv [] (.scan ⟨"a", [u]⟩) (.scan ⟨"b", [u]⟩) (Plan.errorFree_sound rfl)

/-- Non-vacuity of `letRel_unused` (error-removal form). -/
example [LawfulDialect D] (u : D.Ty) :
    RefinesRemoveErr (D := D) (Γ := []) []
      (.letRel (.scan ⟨"a", [u]⟩) ((.scan ⟨"b", [u]⟩ : Plan D [] [u]).rename (Ren.weaken [] (.rel [u]))))
      (.scan ⟨"b", [u]⟩) :=
  letRel_unused [] (.scan ⟨"a", [u]⟩) (.scan ⟨"b", [u]⟩)

/-- Non-vacuity of `letRel_inline` and `letRel_inline_equiv`. -/
example [LawfulDialect D] (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRel (.scan ⟨"t", [u]⟩) (.filter (.relRef .here) (.isNull (.var (.here .here)))))
      ((.filter (.relRef .here) (.isNull (.var (.here .here))) : Plan D [.rel [u]] [u]).substRel
        (RelSub.single (.scan ⟨"t", [u]⟩))) :=
  letRel_inline_equiv [] (.scan ⟨"t", [u]⟩)
    (.filter (.relRef .here) (.isNull (.var (.here .here))))
    (Plan.deterministic_sound rfl) (Plan.errorFree_sound rfl)

/-- Non-vacuity of `letRel_inline` (error-removal form). -/
example [LawfulDialect D] (u : D.Ty) :
    RefinesRemoveErr (D := D) (Γ := []) []
      (.letRel (.scan ⟨"t", [u]⟩) (.filter (.relRef .here) (.isNull (.var (.here .here)))))
      ((.filter (.relRef .here) (.isNull (.var (.here .here))) : Plan D [.rel [u]] [u]).substRel
        (RelSub.single (.scan ⟨"t", [u]⟩))) :=
  letRel_inline [] (.scan ⟨"t", [u]⟩)
    (.filter (.relRef .here) (.isNull (.var (.here .here))))
    (Plan.deterministic_sound rfl)

/-- Non-vacuity of `letRel_assoc`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRel (.letRel (.scan ⟨"a", [u]⟩) (.relRef .here)) (.relRef .here))
      (.letRel (.scan ⟨"a", [u]⟩)
        (.letRel (.relRef .here)
          ((.relRef .here : Plan D [.rel [u]] [u]).rename
            ((Ren.weaken [] (.rel [u])).lift (.rel [u]))))) :=
  letRel_assoc [] (.scan ⟨"a", [u]⟩) (.relRef .here) (.relRef .here)

/-- Non-vacuity of `filter_push_letRel`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.filter (.letRel (.scan ⟨"t", [u]⟩) (.relRef .here)) (.isNull (.var (.here .here))))
      (.letRel (.scan ⟨"t", [u]⟩)
        (.filter (.relRef .here)
          ((.isNull (.var (.here .here)) : Expr D [.row [u]] D.boolTy).rename
            ((Ren.weaken [] (.rel [u])).lift (.row [u]))))) :=
  filter_push_letRel [] (.scan ⟨"t", [u]⟩) (.relRef .here) (.isNull (.var (.here .here)))

/-- Non-vacuity of `project_push_letRel`. -/
example (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.project (.letRel (.scan ⟨"t", [u]⟩) (.relRef .here))
        (.cons (.var (.here .here)) .nil))
      (.letRel (.scan ⟨"t", [u]⟩)
        (.project (.relRef .here)
          ((.cons (.var (.here .here)) .nil : Exprs D [.row [u]] [u]).rename
            ((Ren.weaken [] (.rel [u])).lift (.row [u]))))) :=
  project_push_letRel [] (.scan ⟨"t", [u]⟩) (.relRef .here) (.cons (.var (.here .here)) .nil)

end Sqlemma
