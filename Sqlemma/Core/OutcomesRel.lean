module

public import Sqlemma.Core.Outcomes

/-!
# Relations on outcome sets

Properties of `Outcomes.Rel g` (`Core/Semantics.lean`), polymorphic over
`g : Guarantee` (`SPEC.md` §6.5):

* `Outcomes.Rel g` is reflexive, transitive and nested
  (`Equiv → Refines → RefinesRemoveErr`);
* `Outcomes.Rel.of_eq_of_err` derives both the `Equiv` and `RefinesRemoveErr`
  forms of a law from a single proof;
* `map`, `bind`, `both`, and three-way reassociation of `both` (`both_assoc`,
  `both_assoc_left`) preserve `Outcomes.Rel g`.

The lifts of `Outcomes.Rel` through the bag combinators are in `Core/Bag.lean`
and `Core/BagFilter.lean`.
-/

@[expose] public section

namespace Sqlemma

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

/-- `Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {o₁ o₂ : Outcomes α} (h : Outcomes.Rel .equiv o₁ o₂) :
    Outcomes.Rel g o₁ o₂ := by
  change o₂ = o₁ at h
  subst h
  exact refl g _

/-- Every guarantee `g` implies `RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {o₁ o₂ : Outcomes α} (h : Outcomes.Rel g o₁ o₂) :
    Outcomes.Rel .refinesRemoveErr o₁ o₂ := by
  cases g with
  | equiv => exact of_equiv _ h
  | refines => exact fun _ => h
  | refinesRemoveErr => exact h

/-- Both forms of a law that is `Equiv` under a side condition and
`RefinesRemoveErr` without it (`SPEC.md` §6.5), from one proof: the rewritten
outcomes `o₂` are the original `o₁` unless `F` holds, and `F` makes the original
fail. So `o₂` is related to `o₁` by `g` when `g` removes errors, or when `g` is
`Equiv` and `F` is ruled out. -/
theorem of_eq_of_err {F : Prop} {g : Guarantee} {o₁ o₂ : Outcomes α}
    (heq : ¬ F → o₂ = o₁) (hfail : F → .error () ∈ o₁)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ¬ F)) : Outcomes.Rel g o₁ o₂ := by
  rcases hg with rfl | ⟨rfl, hF⟩
  · intro hne
    rw [heq fun hF => hne (hfail hF)]
  · exact heq hF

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

/-- `Outcomes.both` preserves `Outcomes.Rel g` in both operands and the combiner.

No operand needs to be nonempty: when an original operand has no outcome, the
original pair has none either, and so (having no error) it bounds the rewritten
operand to no outcome as well. -/
theorem both {g : Guarantee} {ox₁ ox₂ : Outcomes α} {oy₁ oy₂ : Outcomes β}
    {f₁ f₂ : α → β → Outcomes γ}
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
    rintro r ⟨rx, hrx, ry, hry, hm⟩
    -- An original error on one side would pair with any original outcome on the other.
    have hne_x : ∀ ry' ∈ oy₁, .error () ∉ ox₁ :=
      fun ry' hry' herr => hne ⟨.error (), herr, ry', hry', rfl⟩
    have hne_y : ∀ rx' ∈ ox₁, .error () ∉ oy₁ :=
      fun rx' hrx' herr => hne ⟨rx', hrx', .error (), herr, by cases rx' <;> rfl⟩
    -- If `ox₁` had an error, `oy₁` would be empty and error-free, so `ry` could not exist.
    have hxsub := hox fun herr => hne_x ry (hoy (fun hey => hne_x _ hey herr) hry) herr
    have hysub := hoy (hne_y rx (hxsub hrx))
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

/-! ### Reassociating three-way `both` -/

/-- Left-nested `Outcomes.both` simplifies to a 3-way product with `bind`. -/
private theorem mem_both_left_iff {α β γ δ ε : Type}
    {ox : Outcomes α} {oy : Outcomes β} {oz : Outcomes γ}
    {f₁ : α → β → Outcomes δ} {f₂ : δ → γ → Outcomes ε}
    (hf₁ : ∀ a b, (f₁ a b).Nonempty) {r : Except Unit ε} :
    r ∈ Outcomes.both (Outcomes.both ox oy f₁) oz f₂ ↔
      ∃ rx ∈ ox, ∃ ry ∈ oy, ∃ rz ∈ oz,
        match rx, ry, rz with
        | .ok a, .ok b, .ok c => r ∈ (f₁ a b).bind fun ab => f₂ ab c
        | _, _, _ => r = .error () := by
  constructor
  · rintro ⟨rab, ⟨rx, hrx, ry, hry, h₁⟩, rz, hrz, h₂⟩
    refine ⟨rx, hrx, ry, hry, rz, hrz, ?_⟩
    cases rx with
    | error u =>
      cases u; subst h₁
      cases ry <;> cases rz <;> exact h₂
    | ok a =>
      cases ry with
      | error u =>
        cases u; subst h₁
        cases rz <;> exact h₂
      | ok b =>
        cases rz with
        | error u => cases u; cases rab <;> exact h₂
        | ok c =>
          cases rab with
          | error u => cases u; exact Or.inl ⟨h₂, h₁⟩
          | ok ab => exact Or.inr ⟨ab, h₁, h₂⟩
  · rintro ⟨rx, hrx, ry, hry, rz, hrz, h⟩
    cases rx with
    | error u =>
      cases u
      refine ⟨.error (), ⟨.error (), hrx, ry, hry, rfl⟩, rz, hrz, ?_⟩
      cases ry <;> cases rz <;> exact h
    | ok a =>
      cases ry with
      | error u =>
        cases u
        refine ⟨.error (), ⟨.ok a, hrx, .error (), hry, rfl⟩, rz, hrz, ?_⟩
        cases rz <;> exact h
      | ok b =>
        cases rz with
        | error u =>
          cases u
          obtain ⟨rab, hrab⟩ := hf₁ a b
          refine ⟨rab, ⟨.ok a, hrx, .ok b, hry, hrab⟩, .error (), hrz, ?_⟩
          cases rab <;> exact h
        | ok c =>
          rcases h with ⟨rfl, herr⟩ | ⟨ab, hab, h₂⟩
          · exact ⟨.error (), ⟨.ok a, hrx, .ok b, hry, herr⟩, .ok c, hrz, rfl⟩
          · exact ⟨.ok ab, ⟨.ok a, hrx, .ok b, hry, hab⟩, .ok c, hrz, h₂⟩

/-- Right-nested `Outcomes.both` simplifies to a 3-way product with `bind`. -/
private theorem mem_both_right_iff {α β γ δ ε : Type}
    {ox : Outcomes α} {oy : Outcomes β} {oz : Outcomes γ}
    {g₁ : β → γ → Outcomes δ} {g₂ : α → δ → Outcomes ε}
    (hg₁ : ∀ b c, (g₁ b c).Nonempty) {r : Except Unit ε} :
    r ∈ Outcomes.both ox (Outcomes.both oy oz g₁) g₂ ↔
      ∃ rx ∈ ox, ∃ ry ∈ oy, ∃ rz ∈ oz,
        match rx, ry, rz with
        | .ok a, .ok b, .ok c => r ∈ (g₁ b c).bind fun bc => g₂ a bc
        | _, _, _ => r = .error () := by
  constructor
  · rintro ⟨rx, hrx, rbc, ⟨ry, hry, rz, hrz, h₁⟩, h₂⟩
    refine ⟨rx, hrx, ry, hry, rz, hrz, ?_⟩
    cases rx with
    | error u => cases u; cases ry <;> cases rz <;> exact h₂
    | ok a =>
      cases ry with
      | error u => cases u; subst h₁; cases rz <;> exact h₂
      | ok b =>
        cases rz with
        | error u => cases u; subst h₁; exact h₂
        | ok c =>
          cases rbc with
          | error u => cases u; exact Or.inl ⟨h₂, h₁⟩
          | ok bc => exact Or.inr ⟨bc, h₁, h₂⟩
  · rintro ⟨rx, hrx, ry, hry, rz, hrz, h⟩
    cases rx with
    | error u =>
      cases u
      cases ry with
      | error u' =>
        cases u'
        refine ⟨.error (), hrx, .error (), ⟨.error (), hry, rz, hrz, rfl⟩, ?_⟩
        cases rz <;> exact h
      | ok b =>
        cases rz with
        | error u' =>
          cases u'
          exact ⟨.error (), hrx, .error (), ⟨.ok b, hry, .error (), hrz, rfl⟩, h⟩
        | ok c =>
          obtain ⟨rbc, hrbc⟩ := hg₁ b c
          exact ⟨.error (), hrx, rbc, ⟨.ok b, hry, .ok c, hrz, hrbc⟩, h⟩
    | ok a =>
      cases ry with
      | error u =>
        cases u
        refine ⟨.ok a, hrx, .error (), ⟨.error (), hry, rz, hrz, rfl⟩, ?_⟩
        cases rz <;> exact h
      | ok b =>
        cases rz with
        | error u =>
          cases u
          exact ⟨.ok a, hrx, .error (), ⟨.ok b, hry, .error (), hrz, rfl⟩, h⟩
        | ok c =>
          rcases h with ⟨rfl, herr⟩ | ⟨bc, hbc, h₂⟩
          · exact ⟨.ok a, hrx, .error (), ⟨.ok b, hry, .ok c, hrz, herr⟩, rfl⟩
          · exact ⟨.ok a, hrx, .ok bc, ⟨.ok b, hry, .ok c, hrz, hbc⟩, h₂⟩

/-- Shared 3-way `Outcomes.Rel` lifting lemma for any pair of 3-way outcome sets
characterized by the `match rx, ry, rz` triple predicate. -/
private theorem rel_triple {α β γ ε : Type} {g : Guarantee}
    {ox : Outcomes α} {oy : Outcomes β} {oz : Outcomes γ}
    {P Q : α → β → γ → Outcomes ε} {L R : Outcomes ε}
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hoz : oz.Nonempty)
    (hL : ∀ r, r ∈ L ↔ ∃ rx ∈ ox, ∃ ry ∈ oy, ∃ rz ∈ oz,
      match rx, ry, rz with | .ok a, .ok b, .ok c => r ∈ P a b c | _, _, _ => r = .error ())
    (hR : ∀ r, r ∈ R ↔ ∃ rx ∈ ox, ∃ ry ∈ oy, ∃ rz ∈ oz,
      match rx, ry, rz with | .ok a, .ok b, .ok c => r ∈ Q a b c | _, _, _ => r = .error ())
    (hstep : ∀ a b c, Outcomes.Rel g (P a b c) (Q a b c)) :
    Outcomes.Rel g L R := by
  cases g with
  | equiv =>
    ext r; rw [hR, hL]
    constructor <;> rintro ⟨rx, hrx, ry, hry, rz, hrz, h⟩ <;>
      refine ⟨rx, hrx, ry, hry, rz, hrz, ?_⟩
    · cases rx with
      | error _ => exact h
      | ok a => cases ry with
        | error _ => exact h
        | ok b => cases rz with
          | error _ => exact h
          | ok c =>
            have heq : Q a b c = P a b c := hstep a b c
            dsimp only at h ⊢; rw [← heq]; exact h
    · cases rx with
      | error _ => exact h
      | ok a => cases ry with
        | error _ => exact h
        | ok b => cases rz with
          | error _ => exact h
          | ok c =>
            have heq : Q a b c = P a b c := hstep a b c
            dsimp only at h ⊢; rw [heq]; exact h
  | refines =>
    intro r hr; rw [hR] at hr; rw [hL]
    rcases hr with ⟨rx, hrx, ry, hry, rz, hrz, h⟩
    refine ⟨rx, hrx, ry, hry, rz, hrz, ?_⟩
    cases rx with
    | error _ => exact h
    | ok a => cases ry with
      | error _ => exact h
      | ok b => cases rz with
        | error _ => exact h
        | ok c => exact hstep a b c h
  | refinesRemoveErr =>
    intro hne r hr; rw [hR] at hr; rw [hL]
    rcases hr with ⟨rx, hrx, ry, hry, rz, hrz, h⟩
    cases rx with
    | error u =>
      cases u; obtain ⟨ry₀, hry₀⟩ := hoy; obtain ⟨rz₀, hrz₀⟩ := hoz
      exact absurd ((hL _).mpr ⟨.error (), hrx, ry₀, hry₀, rz₀, hrz₀,
        by cases ry₀ <;> cases rz₀ <;> rfl⟩) hne
    | ok a =>
      cases ry with
      | error u =>
        cases u; obtain ⟨rx₀, hrx₀⟩ := hox; obtain ⟨rz₀, hrz₀⟩ := hoz
        exact absurd ((hL _).mpr ⟨rx₀, hrx₀, .error (), hry, rz₀, hrz₀,
          by cases rx₀ <;> cases rz₀ <;> rfl⟩) hne
      | ok b =>
        cases rz with
        | error u =>
          cases u; obtain ⟨rx₀, hrx₀⟩ := hox; obtain ⟨ry₀, hry₀⟩ := hoy
          exact absurd ((hL _).mpr ⟨rx₀, hrx₀, ry₀, hry₀, .error (), hrz,
            by cases rx₀ <;> cases ry₀ <;> rfl⟩) hne
        | ok c =>
          have hne_abc : .error () ∉ P a b c := fun herr =>
            hne ((hL _).mpr ⟨.ok a, hrx, .ok b, hry, .ok c, hrz, herr⟩)
          exact ⟨.ok a, hrx, .ok b, hry, .ok c, hrz, hstep a b c hne_abc h⟩

/-- Reassociation of three-way `Outcomes.both` from left-nested to right-nested
under any guarantee `g`. -/
theorem both_assoc {α β γ δ₁ δ₂ ε : Type} {g : Guarantee}
    {ox : Outcomes α} {oy : Outcomes β} {oz : Outcomes γ}
    {f₁ : α → β → Outcomes δ₁} {f₂ : δ₁ → γ → Outcomes ε}
    {g₁ : β → γ → Outcomes δ₂} {g₂ : α → δ₂ → Outcomes ε}
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hoz : oz.Nonempty)
    (hf₁ : ∀ a b, (f₁ a b).Nonempty) (hg₁ : ∀ b c, (g₁ b c).Nonempty)
    (hstep : ∀ a b c,
      Outcomes.Rel g ((f₁ a b).bind fun ab => f₂ ab c) ((g₁ b c).bind fun bc => g₂ a bc)) :
    Outcomes.Rel g
      (Outcomes.both (Outcomes.both ox oy f₁) oz f₂)
      (Outcomes.both ox (Outcomes.both oy oz g₁) g₂) :=
  rel_triple hox hoy hoz (fun _ => mem_both_left_iff hf₁) (fun _ => mem_both_right_iff hg₁) hstep

/-- Reassociation of three-way `Outcomes.both` from right-nested to left-nested
under any guarantee `g`. -/
theorem both_assoc_left {α β γ δ₁ δ₂ ε : Type} {g : Guarantee}
    {ox : Outcomes α} {oy : Outcomes β} {oz : Outcomes γ}
    {g₁ : β → γ → Outcomes δ₂} {g₂ : α → δ₂ → Outcomes ε}
    {f₁ : α → β → Outcomes δ₁} {f₂ : δ₁ → γ → Outcomes ε}
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hoz : oz.Nonempty)
    (hg₁ : ∀ b c, (g₁ b c).Nonempty) (hf₁ : ∀ a b, (f₁ a b).Nonempty)
    (hstep : ∀ a b c,
      Outcomes.Rel g ((g₁ b c).bind fun bc => g₂ a bc) ((f₁ a b).bind fun ab => f₂ ab c)) :
    Outcomes.Rel g
      (Outcomes.both ox (Outcomes.both oy oz g₁) g₂)
      (Outcomes.both (Outcomes.both ox oy f₁) oz f₂) :=
  rel_triple hox hoy hoz (fun _ => mem_both_right_iff hg₁) (fun _ => mem_both_left_iff hf₁) hstep

end Rel

end Outcomes

end Sqlemma
