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
    (ht : Plan.Terminates C b)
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
  refine Outcomes.Rel.of_eq_of_err (F := .err ∈ eval M ρ b) ?_ ?_ ?_
  · intro hne
    exact (Outcomes.bind_const (eval_nonempty M ρ b) hne (ht M hM ρ)).symm
  · intro herr
    exact Or.inl ⟨rfl, herr⟩
  · rcases hg with rfl | ⟨rfl, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hb M hM ρ⟩

/-- Dropping a terminating `letRel` binding that the body does not mention refines
the original up to error removal (the bound plan is no longer evaluated). -/
theorem letRel_unused [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (b : Plan D Γ a) (body : Plan D Γ s) (ht : Plan.Terminates C b) :
    RefinesRemoveErr C (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) body :=
  letRel_unused_rel b body ht (Or.inl rfl)

/-- Dropping a terminating `letRel` binding that the body does not mention is
equivalent to the original when the bound plan cannot fail. -/
theorem letRel_unused_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D Γ s)
    (hb : Plan.ErrorFree C b) (ht : Plan.Terminates C b) :
    Equiv C (.letRel b (body.rename (Ren.weaken Γ (.rel a)))) body :=
  letRel_unused_rel b body ht (Or.inr ⟨rfl, hb⟩)

/-- `letRelUnused` is sound (`letRel_unused`, `letRel_unused_equiv`). -/
theorem letRelUnused_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : letRelUnused p = some (q, g)) : Rel g C p q := by
  cases p with
  | letRel b body =>
    simp only [letRelUnused] at h
    split at h
    · rename_i body' hs
      split at h
      · rename_i hbf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← Plan.rename_weaken_of_strengthen hs]
        exact letRel_unused_equiv C b body' (Plan.errorFree_sound hbf)
          (Plan.terminates_sound (b.errorFree_terminates hbf))
      · split at h
        · rename_i hterm
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← Plan.rename_weaken_of_strengthen hs]
          exact letRel_unused C b body' (Plan.terminates_sound hterm)
        · cases h
    · cases h
  | _ => cases h

/-! ## `letRel` inlining -/

/-- Shared proof for `letRel_inline` and `letRel_inline_equiv`. -/
private theorem letRel_inline_rel [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a s : Schema D} {g : Guarantee} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (ht : Plan.Terminates C b)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ Plan.ErrorFree C b)) :
    Rel g C (.letRel b body) (body.substRel (RelSub.single b)) := by
  intro M hM ρ
  refine Outcomes.Rel.of_eq_of_err (F := .err ∈ eval M ρ b) ?_ ?_ ?_
  · intro hne
    obtain ⟨r₀, hr₀⟩ :=
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
    cases r₀ with
    | err =>
      exact absurd (hr₀ ▸ rfl : .err ∈ eval M ρ b) hne
    | diverge =>
      exact absurd (hr₀ ▸ rfl : .diverge ∈ eval M ρ b) (ht M hM ρ)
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

/-- Inlining a deterministic, terminating `letRel` binding into its body refines
the original up to error removal (errors in `b` may disappear if `b` is unused
or only in a lazy position). -/
theorem letRel_inline [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a s : Schema D}
    (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (ht : Plan.Terminates C b) :
    RefinesRemoveErr C (.letRel b body) (body.substRel (RelSub.single b)) :=
  letRel_inline_rel b body hd ht (Or.inl rfl)

/-- Inlining a deterministic, terminating, error-free `letRel` binding into its
body is equivalent to the original. -/
theorem letRel_inline_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (hb : Plan.ErrorFree C b) (ht : Plan.Terminates C b) :
    Equiv C (.letRel b body) (body.substRel (RelSub.single b)) :=
  letRel_inline_rel b body hd ht (Or.inr ⟨rfl, hb⟩)

private theorem outcomes_bind_error_singleton {α β : Type} (f : α → Outcomes β) :
    ({.err} : Outcomes α).bind f = {.err} := by
  ext r
  simp only [Outcomes.bind, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩)
    · rfl
    · cases h
    · cases h
  · rintro rfl
    exact Or.inl ⟨rfl, trivial⟩

private theorem outcomes_both_error_singleton_left {α β γ : Type} {ry : Outcomes β}
    (hry : ry.Nonempty) (hnd : .diverge ∉ ry) (f : α → β → Outcomes γ) :
    Outcomes.both ({.err} : Outcomes α) ry f = {.err} :=
  Outcomes.both_err_left hry hnd f

private theorem outcomes_both_error_singleton_right {α β γ : Type} {rx : Outcomes α}
    (hrx : rx.Nonempty) (hnd : .diverge ∉ rx) (f : α → β → Outcomes γ) :
    Outcomes.both rx ({.err} : Outcomes β) f = {.err} := by
  rw [Outcomes.both_comm]
  exact Outcomes.both_err_left hrx hnd _

private theorem overLists_error_singleton {a : Schema D} {α : Type} (b : Bag D a) :
    overLists b (fun _ => ({.err} : Outcomes α)) = {.err} := by
  rw [overLists_eq b (fun _ => ({.err} : Outcomes α))]

mutual

private theorem expr_terminates_rename {Γ Δ : Ctx D} (f : Ren Γ Δ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.terminates = true → (e.rename f).terminates = true
  | _, .var _, _ => rfl
  | _, .lit _, _ => rfl
  | _, .call _ es, h => exprs_terminates_rename f es h
  | _, .and a b, h | _, .or a b, h | _, .coalesce a b, h | _, .eq a b, h
  | _, .notDistinct a b, h => by
    simp only [Expr.rename, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨expr_terminates_rename f a h.1, expr_terminates_rename f b h.2⟩
  | _, .not a, h | _, .isNull a, h => expr_terminates_rename f a h
  | _, .ite c a b, h => by
    simp only [Expr.rename, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨expr_terminates_rename f c h.1.1, expr_terminates_rename f a h.1.2⟩,
      expr_terminates_rename f b h.2⟩
  | _, .scalar _ q, h => plan_terminates_rename f q h
  | _, .quant _ q e, h => by
    simp only [Expr.rename, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f q h.1, expr_terminates_rename (f.lift _) e h.2⟩
  | _, .opaqueOp _ es, h => exprs_terminates_rename f es h

private theorem exprs_terminates_rename {Γ Δ : Ctx D} (f : Ren Γ Δ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.terminates = true → (es.rename f).terminates = true
  | _, .nil, _ => rfl
  | _, .cons e es, h => by
    simp only [Exprs.rename, Exprs.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨expr_terminates_rename f e h.1, exprs_terminates_rename f es h.2⟩

private theorem plan_terminates_rename {Γ Δ : Ctx D} (f : Ren Γ Δ) :
    {s : Schema D} → (p : Plan D Γ s) → p.terminates = true → (p.rename f).terminates = true
  | _, .scan _, _ => rfl
  | _, .values rs, h => rows_terminates_rename f rs h
  | _, .filter p e, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f p h.1, expr_terminates_rename (f.lift _) e h.2⟩
  | _, .project p es, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f p h.1, exprs_terminates_rename (f.lift _) es h.2⟩
  | _, .distinct p, h | _, .limit p _ _ _, h | _, .aggregate p _ _, h | _, .window p _, h =>
    plan_terminates_rename f p h
  | _, .join _ l r c, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨plan_terminates_rename f l h.1.1, plan_terminates_rename f r h.1.2⟩,
      expr_terminates_rename (f.lift _) c h.2⟩
  | _, .depJoin _ l r c, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨plan_terminates_rename f l h.1.1, plan_terminates_rename (f.lift _) r h.1.2⟩,
      expr_terminates_rename (f.lift _) c h.2⟩
  | _, .setOp _ _ l r, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f l h.1, plan_terminates_rename f r h.2⟩
  | _, .letRel b body, h => by
    simp only [Plan.rename, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f b h.1, plan_terminates_rename (f.lift _) body h.2⟩
  | _, .letRec _ base step body, h => by
    simp only [Plan.terminates] at h
    split at h
    · exact plan_terminates_rename (f.lift _) body h
    · simp only [Bool.and_eq_true] at h
      have h1 := plan_terminates_rename f base h.1
      have h2 := plan_terminates_rename (f.lift _) body h.2
      simp only [Plan.rename, Rows.rename, Plan.terminates]
      split
      · exact h2
      · simp only [h1, h2, Bool.and_self]
      · rename_i heq; exact False.elim (heq rfl)
    · cases h
  | _, .relRef _, _ => rfl
  | _, .opaquePlan _ ps, h => plans_terminates_rename f ps h

private theorem plans_terminates_rename {Γ Δ : Ctx D} (f : Ren Γ Δ) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.terminates = true →
    (ps.rename f).terminates = true
  | _, .nil, _ => rfl
  | _, .cons p ps, h => by
    simp only [Plans.rename, Plans.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_rename f p h.1, plans_terminates_rename f ps h.2⟩

private theorem rows_terminates_rename {Γ Δ : Ctx D} (f : Ren Γ Δ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.terminates = true → (rs.rename f).terminates = true
  | _, .nil, _ => rfl
  | _, .cons es rs, h => by
    simp only [Rows.rename, Rows.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨exprs_terminates_rename f es h.1, rows_terminates_rename f rs h.2⟩

end

private theorem relSub_lift_terminates {Γ Δ : Ctx D} {σ : RelSub D Γ Δ}
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) (entry : Binding D) :
    ∀ {a'} (v : RelVar (entry :: Γ) a'), ((σ.lift entry).rel v).terminates = true := by
  intro a' v
  cases entry with
  | row _ =>
    cases v with
    | there v' => exact plan_terminates_rename _ _ (hσ v')
  | rel _ =>
    cases v with
    | here => rfl
    | there v' => exact plan_terminates_rename _ _ (hσ v')

mutual

private theorem expr_terminates_substRel {Γ Δ : Ctx D} (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) :
    {t : D.Ty} → (e : Expr D Γ t) → e.terminates = true → (e.substRel σ).terminates = true
  | _, .var _, _ => rfl
  | _, .lit _, _ => rfl
  | _, .call _ es, h => exprs_terminates_substRel σ hσ es h
  | _, .and a b, h | _, .or a b, h | _, .coalesce a b, h | _, .eq a b, h
  | _, .notDistinct a b, h => by
    simp only [Expr.substRel, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨expr_terminates_substRel σ hσ a h.1, expr_terminates_substRel σ hσ b h.2⟩
  | _, .not a, h | _, .isNull a, h => expr_terminates_substRel σ hσ a h
  | _, .ite c a b, h => by
    simp only [Expr.substRel, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨expr_terminates_substRel σ hσ c h.1.1, expr_terminates_substRel σ hσ a h.1.2⟩,
      expr_terminates_substRel σ hσ b h.2⟩
  | _, .scalar _ q, h => plan_terminates_substRel σ hσ q h
  | _, .quant _ q e, h => by
    simp only [Expr.substRel, Expr.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ q h.1,
      expr_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) e h.2⟩
  | _, .opaqueOp _ es, h => exprs_terminates_substRel σ hσ es h

private theorem exprs_terminates_substRel {Γ Δ : Ctx D} (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.terminates = true →
    (es.substRel σ).terminates = true
  | _, .nil, _ => rfl
  | _, .cons e es, h => by
    simp only [Exprs.substRel, Exprs.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨expr_terminates_substRel σ hσ e h.1, exprs_terminates_substRel σ hσ es h.2⟩

private theorem plan_terminates_substRel {Γ Δ : Ctx D} (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) :
    {s : Schema D} → (p : Plan D Γ s) → p.terminates = true →
    (p.substRel σ).terminates = true
  | _, .scan _, _ => rfl
  | _, .values rs, h => rows_terminates_substRel σ hσ rs h
  | _, .filter p e, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ p h.1,
      expr_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) e h.2⟩
  | _, .project p es, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ p h.1,
      exprs_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) es h.2⟩
  | _, .distinct p, h | _, .limit p _ _ _, h | _, .aggregate p _ _, h | _, .window p _, h =>
    plan_terminates_substRel σ hσ p h
  | _, .join _ l r c, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨plan_terminates_substRel σ hσ l h.1.1, plan_terminates_substRel σ hσ r h.1.2⟩,
      expr_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) c h.2⟩
  | _, .depJoin _ l r c, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨⟨plan_terminates_substRel σ hσ l h.1.1,
      plan_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) r h.1.2⟩,
      expr_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) c h.2⟩
  | _, .setOp _ _ l r, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ l h.1, plan_terminates_substRel σ hσ r h.2⟩
  | _, .letRel b body, h => by
    simp only [Plan.substRel, Plan.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ b h.1,
      plan_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) body h.2⟩
  | _, .letRec _ base step body, h => by
    simp only [Plan.terminates] at h
    split at h
    · exact plan_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) body h
    · simp only [Bool.and_eq_true] at h
      have h1 := plan_terminates_substRel σ hσ base h.1
      have h2 := plan_terminates_substRel (σ.lift _) (relSub_lift_terminates hσ _) body h.2
      simp only [Plan.substRel, Rows.substRel, Plan.terminates]
      split
      · exact h2
      · simp only [h1, h2, Bool.and_self]
      · rename_i heq; exact False.elim (heq rfl)
    · cases h
  | _, .relRef v, _ => hσ v
  | _, .opaquePlan _ ps, h => plans_terminates_substRel σ hσ ps h

private theorem plans_terminates_substRel {Γ Δ : Ctx D} (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.terminates = true →
    (ps.substRel σ).terminates = true
  | _, .nil, _ => rfl
  | _, .cons p ps, h => by
    simp only [Plans.substRel, Plans.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨plan_terminates_substRel σ hσ p h.1, plans_terminates_substRel σ hσ ps h.2⟩

private theorem rows_terminates_substRel {Γ Δ : Ctx D} (σ : RelSub D Γ Δ)
    (hσ : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.terminates = true →
    (rs.substRel σ).terminates = true
  | _, .nil, _ => rfl
  | _, .cons es rs, h => by
    simp only [Rows.substRel, Rows.terminates, Bool.and_eq_true] at h ⊢
    exact ⟨exprs_terminates_substRel σ hσ es h.1, rows_terminates_substRel σ hσ rs h.2⟩

end

private theorem eval_substRel_eq_error_of_usesRelStrictly [LawfulDialect D]
    (M : Model D) {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a)
    {s : Schema D} (p : Plan D Γ s) (hp : p.usesRelStrictly x = true)
    {Δ : Ctx D} (ρ : Valuation D Δ) (σ : RelSub D Γ Δ)
    (hσt : ∀ {a'} (v : RelVar Γ a'), (σ.rel v).terminates = true)
    (hσ : ∀ {a'} (v : RelVar Γ a'), v.sameAs x = true → eval M ρ (σ.rel v) = {.err}) :
    eval M ρ (p.substRel σ) = {.err} := by
  match p with
  | .scan _ | .values _ | .letRec _ _ _ _ | .opaquePlan _ _ =>
    cases hp
  | .relRef v =>
    exact hσ v hp
  | .filter p e =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .project p es =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .distinct p =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .limit p ks f o =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .aggregate p g aggs =>
    cases g <;>
      simp only [Plan.substRel, eval,
        eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ,
        outcomes_bind_error_singleton]
  | .window p calls =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x p hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .join k l r c =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with ⟨hl, hrt⟩ | ⟨hr, hlt⟩
    · have hr_nd : .diverge ∉ eval M ρ (r.substRel σ) :=
        Plan.terminates_sound (C := ([] : List (Constraint D)))
          (plan_terminates_substRel σ hσt r hrt) M (fun _ h => nomatch h) ρ
      cases k <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x l hl ρ σ hσt hσ] <;>
        exact outcomes_both_error_singleton_left (eval_nonempty M ρ _) hr_nd _
    · have hl_nd : .diverge ∉ eval M ρ (l.substRel σ) :=
        Plan.terminates_sound (C := ([] : List (Constraint D)))
          (plan_terminates_substRel σ hσt l hlt) M (fun _ h => nomatch h) ρ
      cases k <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x r hr ρ σ hσt hσ] <;>
        exact outcomes_both_error_singleton_right (eval_nonempty M ρ _) hl_nd _
  | .setOp op all l r =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with ⟨hl, hrt⟩ | ⟨hr, hlt⟩
    · have hr_nd : .diverge ∉ eval M ρ (r.substRel σ) :=
        Plan.terminates_sound (C := ([] : List (Constraint D)))
          (plan_terminates_substRel σ hσt r hrt) M (fun _ h => nomatch h) ρ
      cases op <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x l hl ρ σ hσt hσ] <;>
        exact outcomes_both_error_singleton_left (eval_nonempty M ρ _) hr_nd _
    · have hl_nd : .diverge ∉ eval M ρ (l.substRel σ) :=
        Plan.terminates_sound (C := ([] : List (Constraint D)))
          (plan_terminates_substRel σ hσt l hlt) M (fun _ h => nomatch h) ρ
      cases op <;> simp only [Plan.substRel, eval] <;>
        rw [eval_substRel_eq_error_of_usesRelStrictly M x r hr ρ σ hσt hσ] <;>
        exact outcomes_both_error_singleton_right (eval_nonempty M ρ _) hl_nd _
  | .depJoin k l r c =>
    simp only [Plan.substRel, eval,
      eval_substRel_eq_error_of_usesRelStrictly M x l hp ρ σ hσt hσ, outcomes_bind_error_singleton]
  | .letRel b body =>
    simp only [Plan.usesRelStrictly, Bool.or_eq_true, Bool.and_eq_true] at hp
    simp only [Plan.substRel, eval]
    rcases hp with hb | ⟨hbterm, hbody⟩
    · rw [eval_substRel_eq_error_of_usesRelStrictly M x b hb ρ σ hσt hσ,
        outcomes_bind_error_singleton]
    · have hb_nd : .diverge ∉ eval M ρ (b.substRel σ) :=
        Plan.terminates_sound (C := ([] : List (Constraint D)))
          (plan_terminates_substRel σ hσt b hbterm) M (fun _ h => nomatch h) ρ
      have hbody_err : ∀ bb,
          overLists bb (fun xs => eval M (.rel xs ρ) (body.substRel (σ.lift (.rel _)))) =
            {.err} := by
        intro bb
        have hfun : (fun xs => eval M (.rel xs ρ) (body.substRel (σ.lift (.rel _)))) =
            fun _ => {.err} := by
          funext xs
          refine eval_substRel_eq_error_of_usesRelStrictly M (.there x) body hbody (.rel xs ρ)
            (σ.lift (.rel _)) (relSub_lift_terminates hσt _) fun v hv => ?_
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
      · rintro (⟨rfl, _⟩ | ⟨_, hdiv⟩ | ⟨_, _, rfl⟩)
        · rfl
        · exact absurd hdiv hb_nd
        · rfl
      · rintro rfl
        obtain ⟨rb, hrb⟩ := eval_nonempty M ρ (b.substRel σ)
        cases rb with
        | err => exact Or.inl ⟨rfl, hrb⟩
        | diverge => exact absurd hrb hb_nd
        | ok bb => exact Or.inr (Or.inr ⟨bb, hrb, rfl⟩)

/-- Inlining a deterministic, statically terminating `letRel` binding into a
body that evaluates `.here` strictly is equivalent to the original even when
`b` may fail. -/
theorem letRel_inline_strict_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a s : Schema D} (b : Plan D Γ a) (body : Plan D (.rel a :: Γ) s)
    (hd : Plan.Deterministic C b) (ht : b.terminates = true)
    (hstrict : body.usesRelStrictly .here = true) :
    Equiv C (.letRel b body) (body.substRel (RelSub.single b)) := by
  intro M hM ρ
  have hbt : .diverge ∉ eval M ρ b := Plan.terminates_sound ht M hM ρ
  by_cases herr : .err ∈ eval M ρ b
  · have hbeq : eval M ρ b = {.err} := by
      obtain ⟨r₀, hr₀⟩ :=
        outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
      rw [hr₀, Set.mem_singleton_iff] at herr
      exact herr ▸ hr₀
    show eval M ρ (body.substRel (RelSub.single b)) = eval M ρ (.letRel b body)
    simp only [eval, hbeq, outcomes_bind_error_singleton]
    refine eval_substRel_eq_error_of_usesRelStrictly M .here body hstrict ρ (RelSub.single b)
      (fun v => by cases v with | here => exact ht | there _ => rfl)
      fun v hv => ?_
    cases v with
    | here => exact hbeq
    | there _ => cases hv
  · obtain ⟨r₀, hr₀⟩ :=
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ b) (hd M hM ρ)
    cases r₀ with
    | err =>
      exact absurd (hr₀ ▸ rfl : .err ∈ eval M ρ b) herr
    | diverge =>
      exact absurd (hr₀ ▸ rfl : .diverge ∈ eval M ρ b) hbt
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
    (Plan.deterministic_sound rfl) rfl rfl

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
      have hterm : b.terminates = true := b.deterministic_terminates hcond.1
      split
      · rename_i hor
        rcases Bool.or_eq_true_iff.mp hor with hbf | hstrict
        · exact letRel_inline_equiv C b body (Plan.deterministic_sound hcond.1)
            (Plan.errorFree_sound hbf) (Plan.terminates_sound hterm)
        · exact letRel_inline_strict_equiv C b body (Plan.deterministic_sound hcond.1)
            hterm hstrict
      · exact letRel_inline C b body (Plan.deterministic_sound hcond.1)
          (Plan.terminates_sound hterm)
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
  letRel_unused_equiv [] (.scan ⟨"a", [u]⟩) (.scan ⟨"b", [u]⟩)
    (Plan.errorFree_sound rfl) (Plan.terminates_sound rfl)

/-- Non-vacuity of `letRel_unused` (error-removal form). -/
example [LawfulDialect D] (u : D.Ty) :
    RefinesRemoveErr (D := D) (Γ := []) []
      (.letRel (.scan ⟨"a", [u]⟩) ((.scan ⟨"b", [u]⟩ : Plan D [] [u]).rename (Ren.weaken [] (.rel [u]))))
      (.scan ⟨"b", [u]⟩) :=
  letRel_unused [] (.scan ⟨"a", [u]⟩) (.scan ⟨"b", [u]⟩) (Plan.terminates_sound rfl)

/-- Non-vacuity of `letRel_inline` and `letRel_inline_equiv`. -/
example [LawfulDialect D] (u : D.Ty) :
    Equiv (D := D) (Γ := []) []
      (.letRel (.scan ⟨"t", [u]⟩) (.filter (.relRef .here) (.isNull (.var (.here .here)))))
      ((.filter (.relRef .here) (.isNull (.var (.here .here))) : Plan D [.rel [u]] [u]).substRel
        (RelSub.single (.scan ⟨"t", [u]⟩))) :=
  letRel_inline_equiv [] (.scan ⟨"t", [u]⟩)
    (.filter (.relRef .here) (.isNull (.var (.here .here))))
    (Plan.deterministic_sound rfl) (Plan.errorFree_sound rfl) (Plan.terminates_sound rfl)

/-- Non-vacuity of `letRel_inline` (error-removal form). -/
example [LawfulDialect D] (u : D.Ty) :
    RefinesRemoveErr (D := D) (Γ := []) []
      (.letRel (.scan ⟨"t", [u]⟩) (.filter (.relRef .here) (.isNull (.var (.here .here)))))
      ((.filter (.relRef .here) (.isNull (.var (.here .here))) : Plan D [.rel [u]] [u]).substRel
        (RelSub.single (.scan ⟨"t", [u]⟩))) :=
  letRel_inline [] (.scan ⟨"t", [u]⟩)
    (.filter (.relRef .here) (.isNull (.var (.here .here))))
    (Plan.deterministic_sound rfl) (Plan.terminates_sound rfl)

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
