module

public import Sqlemma.Core.ExecSound

/-!
# Congruence and relation properties

Proves that each of the three semantic relations of `SPEC.md` §6.5 — `Equiv`,
`Refines` and `RefinesRemoveErr` — is reflexive, transitive, nested
(`Equiv → Refines → RefinesRemoveErr`), and a congruence for every Core
constructor of `Expr`, `Exprs`, `Plan`, `Rows` and `Query`.

All proofs are stated polymorphically over `g : Guarantee`, so a single theorem
covers all three relations at once.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Outcome-level relation properties -/

namespace Outcomes

namespace Rel

variable {α β γ : Type}

/-- `Outcomes.Rel g` is reflexive for every guarantee `g`. -/
theorem refl (g : Guarantee) (o : Outcomes α) : Outcomes.Rel g o o := by
  cases g with
  | equiv => rfl
  | refines => exact Set.Subset.refl o
  | refinesRemoveErr => intro _; exact Set.Subset.refl o

/-- `Outcomes.Rel g` is transitive for every guarantee `g`. -/
theorem trans {g : Guarantee} {o₁ o₂ o₃ : Outcomes α}
    (h₁ : Outcomes.Rel g o₁ o₂) (h₂ : Outcomes.Rel g o₂ o₃) : Outcomes.Rel g o₁ o₃ := by
  cases g with
  | equiv => exact Eq.trans h₂ h₁
  | refines => exact Set.Subset.trans h₂ h₁
  | refinesRemoveErr =>
    intro hne
    have h₁' := h₁ hne
    have hne₂ : .error () ∉ o₂ := fun h => hne (h₁' h)
    exact Set.Subset.trans (h₂ hne₂) h₁'

/-- Equivalence of outcome sets is symmetric. -/
theorem symm {o₁ o₂ : Outcomes α} (h : Outcomes.Rel .equiv o₁ o₂) :
    Outcomes.Rel .equiv o₂ o₁ :=
  Eq.symm h

/-- `Equiv` implies `Refines`. -/
theorem refines_of_equiv {o₁ o₂ : Outcomes α} (h : Outcomes.Rel .equiv o₁ o₂) :
    Outcomes.Rel .refines o₁ o₂ := by
  simp only [Outcomes.Rel] at h ⊢
  rw [h]

/-- `Refines` implies `RefinesRemoveErr`. -/
theorem removeErr_of_refines {o₁ o₂ : Outcomes α} (h : Outcomes.Rel .refines o₁ o₂) :
    Outcomes.Rel .refinesRemoveErr o₁ o₂ :=
  fun _ => h

/-- `Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {o₁ o₂ : Outcomes α} (h : Outcomes.Rel .equiv o₁ o₂) :
    Outcomes.Rel g o₁ o₂ := by
  cases g with
  | equiv => exact h
  | refines => exact refines_of_equiv h
  | refinesRemoveErr => exact removeErr_of_refines (refines_of_equiv h)

/-- Every guarantee `g` implies `RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {o₁ o₂ : Outcomes α} (h : Outcomes.Rel g o₁ o₂) :
    Outcomes.Rel .refinesRemoveErr o₁ o₂ := by
  cases g with
  | equiv => exact removeErr_of_refines (refines_of_equiv h)
  | refines => exact removeErr_of_refines h
  | refinesRemoveErr => exact h

/-- `Outcomes.map` preserves `Outcomes.Rel g`. -/
theorem map {g : Guarantee} (f : α → β) {o₁ o₂ : Outcomes α} (h : Outcomes.Rel g o₁ o₂) :
    Outcomes.Rel g (o₁.map f) (o₂.map f) := by
  cases g with
  | equiv =>
    simp only [Outcomes.Rel] at h ⊢
    rw [h]
  | refines =>
    rintro r ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩
  | refinesRemoveErr =>
    intro hne
    have hne₁ : .error () ∉ o₁ := fun herr => hne ⟨.error (), herr, rfl⟩
    have hsub := h hne₁
    rintro r ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, rfl⟩

/-- `Outcomes.bind` preserves `Outcomes.Rel g` in both arguments. -/
theorem bind {g : Guarantee} {o₁ o₂ : Outcomes α} {f₁ f₂ : α → Outcomes β}
    (ho : Outcomes.Rel g o₁ o₂) (hf : ∀ a, Outcomes.Rel g (f₁ a) (f₂ a)) :
    Outcomes.Rel g (o₁.bind f₁) (o₂.bind f₂) := by
  cases g with
  | equiv =>
    simp only [Outcomes.Rel] at ho hf ⊢
    ext r
    simp only [Outcomes.bind, Set.mem_ofPred_eq, ho, hf]
  | refines =>
    rintro r (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, ho herr⟩
    · exact Or.inr ⟨a, ho ha, hf a hr⟩
  | refinesRemoveErr =>
    intro hne
    have hne₁ : .error () ∉ o₁ := fun herr => hne (Or.inl ⟨rfl, herr⟩)
    have hosub := ho hne₁
    rintro r (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, hosub herr⟩
    · have ha₁ : .ok a ∈ o₁ := hosub ha
      have hne_f : .error () ∉ f₁ a := fun herr => hne (Or.inr ⟨a, ha₁, herr⟩)
      exact Or.inr ⟨a, ha₁, hf a hne_f hr⟩

/-- `Outcomes.both` preserves `Outcomes.Rel g` when the original operands are nonempty. -/
theorem both {g : Guarantee} {ox₁ ox₂ : Outcomes α} {oy₁ oy₂ : Outcomes β}
    {f₁ f₂ : α → β → Outcomes γ}
    (hox_ne : ox₁.Nonempty) (hoy_ne : oy₁.Nonempty)
    (hox : Outcomes.Rel g ox₁ ox₂) (hoy : Outcomes.Rel g oy₁ oy₂)
    (hf : ∀ a b, Outcomes.Rel g (f₁ a b) (f₂ a b)) :
    Outcomes.Rel g (Outcomes.both ox₁ oy₁ f₁) (Outcomes.both ox₂ oy₂ f₂) := by
  cases g with
  | equiv =>
    simp only [Outcomes.Rel] at hox hoy hf ⊢
    ext r
    simp only [Outcomes.both, Set.mem_ofPred_eq, hox, hoy]
    constructor <;> rintro ⟨rx, hrx, ry, hry, hm⟩ <;> refine ⟨rx, hrx, ry, hry, ?_⟩
    · cases rx <;> cases ry <;> simp only [hf] at hm ⊢ <;> exact hm
    · cases rx <;> cases ry <;> simp only [hf] at hm ⊢ <;> exact hm
  | refines =>
    rintro r ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hox hrx, ry, hoy hry, ?_⟩
    cases rx <;> cases ry
    · exact hm
    · exact hm
    · exact hm
    · exact hf _ _ hm
  | refinesRemoveErr =>
    intro hne
    have hne_x : .error () ∉ ox₁ := by
      intro herr
      obtain ⟨ry, hry⟩ := hoy_ne
      exact hne ⟨.error (), herr, ry, hry, rfl⟩
    have hne_y : .error () ∉ oy₁ := by
      intro herr
      obtain ⟨rx, hrx⟩ := hox_ne
      exact hne ⟨rx, hrx, .error (), herr, by cases rx <;> rfl⟩
    have hxsub := hox hne_x
    have hysub := hoy hne_y
    rintro r ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hxsub hrx, ry, hysub hry, ?_⟩
    cases rx with
    | error u => cases u; exact hm
    | ok a =>
      cases ry with
      | error u => cases u; exact hm
      | ok b =>
        have hne_f : .error () ∉ f₁ a b :=
          fun herr => hne ⟨.ok a, hxsub hrx, .ok b, hysub hry, herr⟩
        exact hf a b hne_f hm

private theorem evalListMap_nonempty {f : α → Outcomes β} (hf : ∀ x, (f x).Nonempty) :
    ∀ xs : List α, (evalListMap xs f).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs => by
    obtain ⟨rx, hrx⟩ := hf x
    obtain ⟨rxs, hrxs⟩ := evalListMap_nonempty hf xs
    cases rx with
    | error u => cases u; exact ⟨.error (), .error (), hrx, rxs, hrxs, rfl⟩
    | ok a =>
      cases rxs with
      | error u => cases u; exact ⟨.error (), .ok a, hrx, .error (), hrxs, rfl⟩
      | ok bs => exact ⟨.ok (a :: bs), .ok a, hrx, .ok bs, hrxs, rfl⟩

/-- `evalListMap` preserves `Outcomes.Rel g` when the original mapper is total. -/
theorem evalListMap {g : Guarantee} {f₁ f₂ : α → Outcomes β}
    (hne : ∀ x, (f₁ x).Nonempty) (hf : ∀ x, Outcomes.Rel g (f₁ x) (f₂ x)) :
    ∀ xs : List α, Outcomes.Rel g (Sqlemma.evalListMap xs f₁) (Sqlemma.evalListMap xs f₂)
  | [] => refl g _
  | x :: xs =>
    both (hne x) (evalListMap_nonempty hne xs) (hf x) (evalListMap hne hf xs)
      (fun _ _ => refl g _)

/-- `evalBagMap` preserves `Outcomes.Rel g` when the original mapper is total. -/
theorem evalBagMap {g : Guarantee} (b : Multiset α) {f₁ f₂ : α → Outcomes β}
    (hne : ∀ x, (f₁ x).Nonempty) (hf : ∀ x, Outcomes.Rel g (f₁ x) (f₂ x)) :
    Outcomes.Rel g (Sqlemma.evalBagMap b f₁) (Sqlemma.evalBagMap b f₂) := by
  refine Quotient.inductionOn b fun xs => ?_
  change Outcomes.Rel g (Sqlemma.evalBagMap (xs : Multiset α) f₁)
    (Sqlemma.evalBagMap (xs : Multiset α) f₂)
  rw [evalBagMap_ofList, evalBagMap_ofList]
  exact map Multiset.ofList (evalListMap hne hf xs)

private theorem evalListFilter_nonempty {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ xs : List α, (evalListFilter xs p).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs => by
    obtain ⟨rx, hrx⟩ := hp x
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty hp xs
    cases rx with
    | error u => cases u; exact ⟨.error (), .error (), hrx, rxs, hrxs, rfl⟩
    | ok v =>
      cases rxs with
      | error u => cases u; exact ⟨.error (), .ok v, hrx, .error (), hrxs, rfl⟩
      | ok bs => exact ⟨.ok (if v = some true then x :: bs else bs), .ok v, hrx, .ok bs, hrxs, rfl⟩

/-- `evalListFilter` preserves `Outcomes.Rel g` when the original predicate is total. -/
theorem evalListFilter {g : Guarantee} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p₁ x).Nonempty) (hp : ∀ x, Outcomes.Rel g (p₁ x) (p₂ x)) :
    ∀ xs : List α, Outcomes.Rel g (Sqlemma.evalListFilter xs p₁) (Sqlemma.evalListFilter xs p₂)
  | [] => refl g _
  | x :: xs =>
    both (hne x) (evalListFilter_nonempty hne xs) (hp x) (evalListFilter hne hp xs)
      (fun _ _ => refl g _)

/-- `evalBagFilter` preserves `Outcomes.Rel g` when the original predicate is total. -/
theorem evalBagFilter {g : Guarantee} (b : Multiset α) {p₁ p₂ : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p₁ x).Nonempty) (hp : ∀ x, Outcomes.Rel g (p₁ x) (p₂ x)) :
    Outcomes.Rel g (Sqlemma.evalBagFilter b p₁) (Sqlemma.evalBagFilter b p₂) := by
  refine Quotient.inductionOn b fun xs => ?_
  change Outcomes.Rel g (Sqlemma.evalBagFilter (xs : Multiset α) p₁)
    (Sqlemma.evalBagFilter (xs : Multiset α) p₂)
  rw [evalBagFilter_ofList, evalBagFilter_ofList]
  exact map Multiset.ofList (evalListFilter hne hp xs)

end Rel

end Outcomes

/-! ## Preorder and hierarchy for plan, expression and query relations -/

namespace Rel

/-- `Rel g C` is reflexive on plans. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Rel g C p p :=
  fun M _ ρ => Outcomes.Rel.refl g (eval M ρ p)

/-- `Rel g C` is transitive on plans. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q r : Plan D Γ s} (h₁ : Rel g C p q) (h₂ : Rel g C q r) : Rel g C p r :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Plan equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Equiv C p q) : Equiv C q p :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Equiv` implies `Refines` on plans. -/
theorem refines_of_equiv {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Equiv C p q) : Refines C p q :=
  fun M hM ρ => Outcomes.Rel.refines_of_equiv (h M hM ρ)

/-- `Refines` implies `RefinesRemoveErr` on plans. -/
theorem removeErr_of_refines {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Refines C p q) : RefinesRemoveErr C p q :=
  fun M hM ρ => Outcomes.Rel.removeErr_of_refines (h M hM ρ)

/-- `Equiv` implies every guarantee `g` on plans. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Equiv C p q) : Rel g C p q :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `RefinesRemoveErr` on plans. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Rel g C p q) : RefinesRemoveErr C p q :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Rel

namespace Expr.Rel

/-- `Expr.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Expr.Rel g C e e :=
  fun M _ ρ => Outcomes.Rel.refl g (evalE M ρ e)

/-- `Expr.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ e₃ : Expr D Γ t} (h₁ : Expr.Rel g C e₁ e₂) (h₂ : Expr.Rel g C e₂ e₃) :
    Expr.Rel g C e₁ e₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Scalar expression equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Equiv C e₁ e₂) : Expr.Equiv C e₂ e₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Expr.Equiv` implies `Expr.Refines`. -/
theorem refines_of_equiv {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Equiv C e₁ e₂) : Expr.Refines C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.refines_of_equiv (h M hM ρ)

/-- `Expr.Refines` implies `Expr.RefinesRemoveErr`. -/
theorem removeErr_of_refines {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Refines C e₁ e₂) : Expr.RefinesRemoveErr C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.removeErr_of_refines (h M hM ρ)

/-- `Expr.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Equiv C e₁ e₂) : Expr.Rel g C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Expr.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Rel g C e₁ e₂) : Expr.RefinesRemoveErr C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Expr.Rel

namespace Exprs.Rel

/-- `Exprs.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Exprs.Rel g C es es :=
  fun M _ ρ => Outcomes.Rel.refl g (evalEs M ρ es)

/-- `Exprs.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ es₃ : Exprs D Γ ts} (h₁ : Exprs.Rel g C es₁ es₂) (h₂ : Exprs.Rel g C es₂ es₃) :
    Exprs.Rel g C es₁ es₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Expression list equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Equiv C es₁ es₂) : Exprs.Equiv C es₂ es₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Exprs.Equiv` implies `Exprs.Refines`. -/
theorem refines_of_equiv {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Equiv C es₁ es₂) : Exprs.Refines C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.refines_of_equiv (h M hM ρ)

/-- `Exprs.Refines` implies `Exprs.RefinesRemoveErr`. -/
theorem removeErr_of_refines {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Refines C es₁ es₂) : Exprs.RefinesRemoveErr C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.removeErr_of_refines (h M hM ρ)

/-- `Exprs.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Equiv C es₁ es₂) : Exprs.Rel g C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Exprs.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Rel g C es₁ es₂) : Exprs.RefinesRemoveErr C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Exprs.Rel

namespace Rows.Rel

/-- `Rows.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs : Rows D Γ s) : Rows.Rel g C rs rs :=
  fun M _ ρ => Outcomes.Rel.refl g (evalRows M ρ rs)

/-- `Rows.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ rs₃ : Rows D Γ s} (h₁ : Rows.Rel g C rs₁ rs₂) (h₂ : Rows.Rel g C rs₂ rs₃) :
    Rows.Rel g C rs₁ rs₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Row list equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Equiv C rs₁ rs₂) : Rows.Equiv C rs₂ rs₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Rows.Equiv` implies `Rows.Refines`. -/
theorem refines_of_equiv {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Equiv C rs₁ rs₂) : Rows.Refines C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.refines_of_equiv (h M hM ρ)

/-- `Rows.Refines` implies `Rows.RefinesRemoveErr`. -/
theorem removeErr_of_refines {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Refines C rs₁ rs₂) : Rows.RefinesRemoveErr C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.removeErr_of_refines (h M hM ρ)

/-- `Rows.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Equiv C rs₁ rs₂) : Rows.Rel g C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Rows.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Rel g C rs₁ rs₂) : Rows.RefinesRemoveErr C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Rows.Rel

namespace Query.Rel

/-- `Query.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {out : Schema D}
    (q : Query D out) : Query.Rel g C q q :=
  fun M _ => Outcomes.Rel.refl g (evalQ M q)

/-- `Query.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ q₃ : Query D out} (h₁ : Query.Rel g C q₁ q₂) (h₂ : Query.Rel g C q₂ q₃) :
    Query.Rel g C q₁ q₃ :=
  fun M hM => Outcomes.Rel.trans (h₁ M hM) (h₂ M hM)

/-- Query equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ : Query D out} (h : Query.Equiv C q₁ q₂) : Query.Equiv C q₂ q₁ :=
  fun M hM => Outcomes.Rel.symm (h M hM)

/-- `Query.Equiv` implies `Query.Refines`. -/
theorem refines_of_equiv {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ : Query D out} (h : Query.Equiv C q₁ q₂) : Query.Refines C q₁ q₂ :=
  fun M hM => Outcomes.Rel.refines_of_equiv (h M hM)

/-- `Query.Refines` implies `Query.RefinesRemoveErr`. -/
theorem removeErr_of_refines {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ : Query D out} (h : Query.Refines C q₁ q₂) : Query.RefinesRemoveErr C q₁ q₂ :=
  fun M hM => Outcomes.Rel.removeErr_of_refines (h M hM)

/-- `Query.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ : Query D out} (h : Query.Equiv C q₁ q₂) : Query.Rel g C q₁ q₂ :=
  fun M hM => Outcomes.Rel.of_equiv g (h M hM)

/-- Every guarantee `g` implies `Query.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {out : Schema D}
    {q₁ q₂ : Query D out} (h : Query.Rel g C q₁ q₂) : Query.RefinesRemoveErr C q₁ q₂ :=
  fun M hM => Outcomes.Rel.to_removeErr (h M hM)

end Query.Rel

/-! ## Congruence for every Core `Expr` constructor -/

/-- Congruence of `Expr.call` in its argument list. -/
theorem call_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {t : D.Ty} (f : D.Op ts t) {es₁ es₂ : Exprs D Γ ts}
    (h : Exprs.Rel g C es₁ es₂) :
    Expr.Rel g C (.call f es₁) (.call f es₂) :=
  fun M hM ρ => Outcomes.Rel.bind (h M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.and` in both operands. -/
theorem and_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ b₁ b₂ : Expr D Γ D.boolTy}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.and a₁ b₁) (.and a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalE_nonempty M ρ a₁) (evalE_nonempty M ρ b₁)
      (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.or` in both operands. -/
theorem or_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ b₁ b₂ : Expr D Γ D.boolTy}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.or a₁ b₁) (.or a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalE_nonempty M ρ a₁) (evalE_nonempty M ρ b₁)
      (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.not` in its operand. -/
theorem not_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ : Expr D Γ D.boolTy} (ha : Expr.Rel g C a₁ a₂) :
    Expr.Rel g C (.not a₁) (.not a₂) :=
  fun M hM ρ => Outcomes.Rel.bind (ha M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.ite` in its condition and both branches. -/
theorem ite_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {c₁ c₂ : Expr D Γ D.boolTy} {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (hc : Expr.Rel g C c₁ c₂) (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.ite c₁ a₁ b₁) (.ite c₂ a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hc M hM ρ) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact ha M hM ρ
      · simp only [hx, ↓reduceIte]; exact hb M hM ρ

/-- Congruence of `Expr.coalesce` in both arguments. -/
theorem coalesce_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.coalesce a₁ b₁) (.coalesce a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (ha M hM ρ) fun x => by
      cases x with
      | some _ => exact Outcomes.Rel.refl g _
      | none => exact hb M hM ρ

/-- Congruence of `Expr.isNull` in its operand. -/
theorem isNull_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ : Expr D Γ t} (ha : Expr.Rel g C a₁ a₂) :
    Expr.Rel g C (.isNull a₁) (.isNull a₂) :=
  fun M hM ρ => Outcomes.Rel.bind (ha M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.eq` in both operands. -/
theorem eq_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.eq a₁ b₁) (.eq a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalE_nonempty M ρ a₁) (evalE_nonempty M ρ b₁)
      (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.notDistinct` in both operands. -/
theorem notDistinct_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.notDistinct a₁ b₁) (.notDistinct a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalE_nonempty M ρ a₁) (evalE_nonempty M ρ b₁)
      (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-! ## Congruence for `Exprs` and `Rows` -/

/-- Congruence of `Exprs.cons` in its head expression and tail list. -/
theorem exprs_cons_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {ts : Schema D} {e₁ e₂ : Expr D Γ t} {es₁ es₂ : Exprs D Γ ts}
    (he : Expr.Rel g C e₁ e₂) (hes : Exprs.Rel g C es₁ es₂) :
    Exprs.Rel g C (.cons e₁ es₁) (.cons e₂ es₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalE_nonempty M ρ e₁) (evalEs_nonempty M ρ es₁)
      (he M hM ρ) (hes M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Rows.cons` in its head row and tail rows. -/
theorem rows_cons_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {es₁ es₂ : Exprs D Γ s} {rs₁ rs₂ : Rows D Γ s}
    (hes : Exprs.Rel g C es₁ es₂) (hrs : Rows.Rel g C rs₁ rs₂) :
    Rows.Rel g C (.cons es₁ rs₁) (.cons es₂ rs₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (evalEs_nonempty M ρ es₁) (evalRows_nonempty M ρ rs₁)
      (hes M hM ρ) (hrs M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-! ## Congruence for every Core `Plan` constructor and `Query` -/

/-- Congruence of `Plan.values` in its row list. -/
theorem values_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Rel g C rs₁ rs₂) :
    Rel g C (.values rs₁) (.values rs₂) :=
  h

/-- Congruence of `Plan.filter` in its input plan and predicate. -/
theorem filter_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p₁ p₂ : Plan D Γ s} {e₁ e₂ : Expr D (.row s :: Γ) D.boolTy}
    (hp : Rel g C p₁ p₂) (he : Expr.Rel g C e₁ e₂) :
    Rel g C (.filter p₁ e₁) (.filter p₂ e₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hp M hM ρ) fun b =>
      Outcomes.Rel.evalBagFilter b
        (fun r => by
          obtain ⟨x, hx⟩ := evalE_nonempty M (.row r ρ) e₁
          exact ⟨x.map truthOf, x, hx, rfl⟩)
        (fun r => Outcomes.Rel.map truthOf (he M hM (.row r ρ)))

/-- Congruence of `Plan.project` in its input plan and projection expressions. -/
theorem project_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    {p₁ p₂ : Plan D Γ s} {es₁ es₂ : Exprs D (.row s :: Γ) s'}
    (hp : Rel g C p₁ p₂) (hes : Exprs.Rel g C es₁ es₂) :
    Rel g C (.project p₁ es₁) (.project p₂ es₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hp M hM ρ) fun b =>
      Outcomes.Rel.evalBagMap b
        (fun r => evalEs_nonempty M (.row r ρ) es₁)
        (fun r => hes M hM (.row r ρ))

/-- Congruence of `Plan.distinct` in its input plan. -/
theorem distinct_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p₁ p₂ : Plan D Γ s} (hp : Rel g C p₁ p₂) :
    Rel g C (.distinct p₁) (.distinct p₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.join` in both input plans and its join condition. -/
theorem join_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (k : JoinKind) {l₁ l₂ : Plan D Γ a} {r₁ r₂ : Plan D Γ b}
    {c₁ c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy}
    (hl : Rel g C l₁ l₂) (hr : Rel g C r₁ r₂) (hc : Expr.Rel g C c₁ c₂) :
    Rel g C (.join k l₁ r₁ c₁) (.join k l₂ r₂ c₂) := by
  cases k with
  | inner =>
    intro M hM ρ
    exact Outcomes.Rel.both (eval_nonempty M ρ l₁) (eval_nonempty M ρ r₁)
      (hl M hM ρ) (hr M hM ρ) fun bl br =>
        Outcomes.Rel.evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
          (fun xy => by
            obtain ⟨x, hx⟩ := evalE_nonempty M (.row xy ρ) c₁
            exact ⟨x.map truthOf, x, hx, rfl⟩)
          (fun xy => Outcomes.Rel.map truthOf (hc M hM (.row xy ρ)))

/-- Congruence of `Plan.setOp` in both input plans. -/
theorem setOp_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (op : SetOp) (all : Bool) {l₁ l₂ r₁ r₂ : Plan D Γ s}
    (hl : Rel g C l₁ l₂) (hr : Rel g C r₁ r₂) :
    Rel g C (.setOp op all l₁ r₁) (.setOp op all l₂ r₂) := by
  cases op with
  | union =>
    intro M hM ρ
    exact Outcomes.Rel.both (eval_nonempty M ρ l₁) (eval_nonempty M ρ r₁)
      (hl M hM ρ) (hr M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Query` in its underlying plan. -/
theorem query_congr {g : Guarantee} {C : List (Constraint D)} {full out : Schema D}
    {p₁ p₂ : Plan D [] full} (order : List (SortKey full)) (fetch : Option Nat) (offset : Nat)
    (output : Cols full out) (hp : Rel g C p₁ p₂) :
    Query.Rel g C ⟨full, p₁, order, fetch, offset, output⟩
      ⟨full, p₂, order, fetch, offset, output⟩ :=
  fun M hM => Outcomes.Rel.bind (hp M hM .nil) (fun _ => Outcomes.Rel.refl g _)

/-! ## Non-vacuity examples -/

/-- Concrete example: congruence lifts a filter-predicate rewrite through
`distinct` and `filter` at any guarantee `g`. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) (g : Guarantee) :
    Rel g [] (.distinct (.filter (.scan t) (.and e (.lit (some (D.ofBool true))))))
      (.distinct (.filter (.scan t) (.and e (.lit (some (D.ofBool true)))))) :=
  distinct_congr (filter_congr (Rel.refl g [] (.scan t))
    (and_congr (Expr.Rel.refl g [] e) (Expr.Rel.refl g [] _)))

/-- Concrete example: congruence lifts a plan rewrite into a top-level `Query`. -/
example (t : Table D) (output : Cols t.schema t.schema) :
    Query.Equiv []
      ⟨t.schema, .scan t, [], none, 0, output⟩
      ⟨t.schema, .scan t, [], none, 0, output⟩ :=
  query_congr [] none 0 output (Rel.refl .equiv [] (.scan t))

end Sqlemma
