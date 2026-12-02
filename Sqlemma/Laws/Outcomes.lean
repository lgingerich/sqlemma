module

public import Sqlemma.Core.Semantics

/-!
# `Outcomes` combinator algebra

Algebraic laws for the outcome-set combinators of `Core/Semantics.lean`
(`Outcomes.map`, `bind`, `both`), and the three-way reassociation of
`Outcomes.both` under any guarantee (`Outcomes.Rel.both_assoc`,
`Outcomes.Rel.both_assoc_left`), shared by the rewrite laws in `Laws/`
(`SPEC.md` §6).
-/

@[expose] public section

namespace Sqlemma

/-! ## `Outcomes` combinator algebra -/

namespace Outcomes

variable {α β γ δ : Type}

/-- Mapping a pure function over `Outcomes.pure` applies the function directly. -/
theorem map_pure (f : α → β) (a : α) :
    (Outcomes.pure a).map f = Outcomes.pure (f a) := by
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.ok a, rfl, rfl⟩

/-- Mapping a function over `Outcomes.err` leaves `.error ()` unchanged. -/
theorem map_err (f : α → β) :
    (Outcomes.err : Outcomes α).map f = Outcomes.err := by
  ext r
  simp only [Outcomes.map, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.error (), rfl, rfl⟩

/-- Mapping over `Outcomes.bind` distributes into the continuation. -/
theorem map_bind (ox : Outcomes α) (f : α → Outcomes β) (g : β → γ) :
    (ox.bind f).map g = ox.bind fun a => (f a).map g := by
  ext r
  constructor
  · rintro ⟨r₀, ⟨rfl, herr⟩ | ⟨a, ha, hr₀⟩, rfl⟩
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr ⟨a, ha, r₀, hr₀, rfl⟩
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, r₀, hr₀, rfl⟩)
    · exact ⟨.error (), Or.inl ⟨rfl, herr⟩, rfl⟩
    · exact ⟨r₀, Or.inr ⟨a, ha, hr₀⟩, rfl⟩

/-- Binding after `Outcomes.map` composes the mapped function into the continuation. -/
theorem bind_map (ox : Outcomes α) (f : α → β) (g : β → Outcomes γ) :
    (ox.map f).bind g = ox.bind fun a => g (f a) := by
  ext r
  constructor
  · rintro (⟨rfl, x, hx, hxe⟩ | ⟨b, ⟨x, hx, hxb⟩, hr⟩)
    · cases x with
      | error u => cases u; exact Or.inl ⟨rfl, hx⟩
      | ok _ => cases hxe
    · cases x with
      | error _ => cases hxb
      | ok a =>
        simp only [Except.map, Except.ok.injEq] at hxb
        subst hxb
        exact Or.inr ⟨a, hx, hr⟩
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, .error (), herr, rfl⟩
    · exact Or.inr ⟨f a, ⟨.ok a, ha, rfl⟩, hr⟩

/-- `Outcomes.bind` is associative. -/
theorem bind_assoc (ox : Outcomes α) (f : α → Outcomes β) (g : β → Outcomes γ) :
    (ox.bind f).bind g = ox.bind fun a => (f a).bind g := by
  ext r
  constructor
  · rintro (⟨rfl, ⟨_, herr⟩ | ⟨a, ha, herr⟩⟩ | ⟨b, ⟨hbad, _⟩ | ⟨a, ha, hb⟩, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr ⟨a, ha, Or.inl ⟨rfl, herr⟩⟩
    · cases hbad
    · exact Or.inr ⟨a, ha, Or.inr ⟨b, hb, hr⟩⟩
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, ⟨rfl, herr⟩ | ⟨b, hb, hr⟩⟩)
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, herr⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨a, ha, herr⟩⟩
    · exact Or.inr ⟨b, Or.inr ⟨a, ha, hb⟩, hr⟩

/-- Binding after `Outcomes.pure` evaluates the continuation directly. -/
theorem bind_pure (a : α) (f : α → Outcomes β) :
    (Outcomes.pure a).bind f = f a := by
  ext r
  constructor
  · rintro (⟨_, herr⟩ | ⟨a', ha', hr⟩)
    · simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at herr
    · simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at ha'
      subst ha'; exact hr
  · intro hr
    exact Or.inr ⟨a, rfl, hr⟩

/-- Binding after `Outcomes.err` yields `Outcomes.err`. -/
theorem bind_err (f : α → Outcomes β) :
    (Outcomes.err : Outcomes α).bind f = Outcomes.err := by
  ext r
  constructor
  · rintro (⟨rfl, _⟩ | ⟨a, ha, _⟩)
    · rfl
    · simp only [Outcomes.err, Set.mem_singleton_iff, reduceCtorEq] at ha
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- `Outcomes.map` distributes over `Outcomes.both`. -/
theorem map_both (ox : Outcomes α) (oy : Outcomes β)
    (g : α → β → Outcomes γ) (f : γ → δ) :
    (Outcomes.both ox oy g).map f = Outcomes.both ox oy fun a b => (g a b).map f := by
  ext r
  constructor
  · rintro ⟨r₀, ⟨rx, hrx, ry, hry, hm⟩, rfl⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry
    · rw [hm]; rfl
    · rw [hm]; rfl
    · rw [hm]; rfl
    · exact ⟨r₀, hm, rfl⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error u =>
      cases u; rw [hm]
      exact ⟨.error (), ⟨.error (), hrx, ry, hry, rfl⟩, rfl⟩
    | ok a =>
      cases ry with
      | error u =>
        cases u; rw [hm]
        exact ⟨.error (), ⟨.ok a, hrx, .error (), hry, rfl⟩, rfl⟩
      | ok b =>
        obtain ⟨r₀, hr₀, rfl⟩ := hm
        exact ⟨r₀, ⟨.ok a, hrx, .ok b, hry, hr₀⟩, rfl⟩

/-- `Outcomes.both` is symmetric in its two operand sets. -/
theorem both_comm (ox : Outcomes α) (oy : Outcomes β) (g : α → β → Outcomes γ) :
    Outcomes.both ox oy g = Outcomes.both oy ox fun b a => g a b := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨ry, hry, rx, hrx, ?_⟩
    cases rx <;> cases ry <;> exact hm
  · rintro ⟨ry, hry, rx, hrx, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> exact hm

/-- `Outcomes.both` with a mapped right operand composes the map into the combiner. -/
theorem both_map_right (ox : Outcomes α) (oy : Outcomes β) (h : β → δ)
    (g : α → δ → Outcomes γ) :
    Outcomes.both ox (oy.map h) g = Outcomes.both ox oy fun a b => g a (h b) := by
  ext r
  constructor
  · rintro ⟨rx, hrx, _, ⟨ry, hry, rfl⟩, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> exact hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry.map h, ⟨ry, hry, rfl⟩, ?_⟩
    cases rx <;> cases ry <;> exact hm

/-- `Outcomes.both` with a mapped left operand composes the map into the combiner. -/
theorem both_map_left (ox : Outcomes α) (oy : Outcomes β) (h : α → δ)
    (g : δ → β → Outcomes γ) :
    Outcomes.both (ox.map h) oy g = Outcomes.both ox oy fun a b => g (h a) b := by
  rw [both_comm, both_map_right, both_comm]

/-- Binding to a pure function is mapping it. -/
theorem bind_pure_comp (ox : Outcomes α) (f : α → β) :
    ox.bind (fun a => Outcomes.pure (f a)) = ox.map f := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact ⟨.error (), herr, rfl⟩
    · exact ⟨.ok a, ha, hr⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => cases u; exact Or.inl ⟨rfl, hx⟩
    | ok a => exact Or.inr ⟨a, hx, rfl⟩

/-- Binding each successful outcome to itself leaves the outcome set unchanged. -/
theorem bind_eq_self {ox : Outcomes α} {f : α → Outcomes α}
    (h : ∀ a, .ok a ∈ ox → f a = Outcomes.pure a) : ox.bind f = ox := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact herr
    · rw [h a ha, Outcomes.pure, Set.mem_singleton_iff] at hr
      rw [hr]; exact ha
  · intro hr
    cases r with
    | error u => cases u; exact Or.inl ⟨rfl, hr⟩
    | ok a => exact Or.inr ⟨a, hr, by rw [h a hr]; rfl⟩

/-- Binding a nonempty outcome set that cannot fail to a constant continuation
gives the continuation. -/
theorem bind_const {ox : Outcomes α} {oy : Outcomes β} (hox : ox.Nonempty)
    (hne : .error () ∉ ox) : ox.bind (fun _ => oy) = oy := by
  obtain ⟨r, hr⟩ := hox
  ext r'
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨_, _, hr'⟩)
    · exact absurd herr hne
    · exact hr'
  · intro hr'
    cases r with
    | error u => cases u; exact absurd hr hne
    | ok a => exact Or.inr ⟨a, hr, hr'⟩

/-- `Outcomes.both` with a single successful right operand binds the left one. -/
theorem both_pure_right (ox : Outcomes α) (b : β) (g : α → β → Outcomes γ) :
    Outcomes.both ox (Outcomes.pure b) g = ox.bind fun a => g a b := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    rw [Outcomes.pure, Set.mem_singleton_iff] at hry
    subst hry
    cases rx with
    | error u => cases u; exact Or.inl ⟨hm, hrx⟩
    | ok a => exact Or.inr ⟨a, hrx, hm⟩
  · rintro (⟨rfl, herr⟩ | ⟨a, ha, hr⟩)
    · exact ⟨.error (), herr, .ok b, rfl, rfl⟩
    · exact ⟨.ok a, ha, .ok b, rfl, hr⟩

/-- `Outcomes.both` with a single successful left operand binds the right one. -/
theorem both_pure_left (a : α) (oy : Outcomes β) (g : α → β → Outcomes γ) :
    Outcomes.both (Outcomes.pure a) oy g = oy.bind fun b => g a b := by
  rw [both_comm, both_pure_right]

/-- Combining an outcome set with itself by a function that returns one of its
two arguments, and `x` on `x, x`, gives the set back. The two operands are not
assumed to take the same outcome, so this holds for sets of any size. -/
theorem both_self (ox : Outcomes α) (f : α → α → α)
    (hsel : ∀ x y, f x y = x ∨ f x y = y) (hidem : ∀ x, f x x = x) :
    Outcomes.both ox ox (fun x y => Outcomes.pure (f x y)) = ox := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error u => cases u; cases ry <;> (cases hm; exact hrx)
    | ok x =>
      cases ry with
      | error u => cases u; cases hm; exact hry
      | ok y =>
        change r = .ok (f x y) at hm
        subst hm
        rcases hsel x y with h | h <;> rw [h] <;> assumption
  · intro hr
    cases r with
    | error u => cases u; exact ⟨.error (), hr, .error (), hr, rfl⟩
    | ok x => exact ⟨.ok x, hr, .ok x, hr, show .ok x ∈ Outcomes.pure (f x x) by rw [hidem]; rfl⟩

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
theorem Rel.both_assoc {α β γ δ₁ δ₂ ε : Type} {g : Guarantee}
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
theorem Rel.both_assoc_left {α β γ δ₁ δ₂ ε : Type} {g : Guarantee}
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

/-! ## Mapping, binding and pairing, continued -/

/-- Mapping twice is mapping the composite. -/
theorem map_map {α β γ : Type} (ox : Outcomes α) (f : α → β) (g : β → γ) :
    (ox.map f).map g = ox.map (g ∘ f) := by
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    cases x <;> rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.map f, ⟨x, hx, rfl⟩, ?_⟩
    cases x <;> rfl

/-- Mapping over a single outcome maps that outcome. -/
theorem map_singleton {α β : Type} (x : Except Unit α) (f : α → β) :
    ({x} : Outcomes α).map f = {x.map f} := by
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨x, rfl, rfl⟩

/-- Binding each outcome to itself leaves the set unchanged. -/
theorem bind_pure_self {α : Type} (ox : Outcomes α) : ox.bind Outcomes.pure = ox :=
  bind_eq_self fun _ _ => rfl

/-- Binding after `Outcomes.both` binds each combined outcome. -/
theorem bind_both {α β γ δ : Type} (ox : Outcomes α) (oy : Outcomes β) (g : α → β → Outcomes γ)
    (h : γ → Outcomes δ) :
    (Outcomes.both ox oy g).bind h = Outcomes.both ox oy fun a b => (g a b).bind h := by
  ext r
  constructor
  · rintro (⟨rfl, rx, hrx, ry, hry, hm⟩ | ⟨c, ⟨rx, hrx, ry, hry, hm⟩, hr⟩)
    · refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | rfl | exact Or.inl ⟨rfl, hm⟩
    · refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | cases hm | exact Or.inr ⟨c, hm, hr⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error u => cases u; subst hm; exact Or.inl ⟨rfl, .error (), hrx, ry, hry, rfl⟩
    | ok a =>
      cases ry with
      | error u => cases u; subst hm; exact Or.inl ⟨rfl, .ok a, hrx, .error (), hry, rfl⟩
      | ok b =>
        rcases hm with ⟨rfl, herr⟩ | ⟨c, hc, hr⟩
        · exact Or.inl ⟨rfl, .ok a, hrx, .ok b, hry, herr⟩
        · exact Or.inr ⟨c, ⟨.ok a, hrx, .ok b, hry, hc⟩, hr⟩

/-- Binding a nonempty set to a total continuation gives a nonempty set. -/
theorem bind_nonempty {α β : Type} {ox : Outcomes α} {f : α → Outcomes β} (hox : ox.Nonempty)
    (hf : ∀ a, (f a).Nonempty) : (ox.bind f).Nonempty := by
  obtain ⟨rx, hrx⟩ := hox
  cases rx with
  | error u => cases u; exact ⟨_, Or.inl ⟨rfl, hrx⟩⟩
  | ok a => obtain ⟨r, hr⟩ := hf a; exact ⟨r, Or.inr ⟨a, hrx, hr⟩⟩

/-- Pairing two nonempty sets by a total combiner gives a nonempty set. -/
theorem both_nonempty {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β} {g : α → β → Outcomes γ}
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hg : ∀ a b, (g a b).Nonempty) :
    (Outcomes.both ox oy g).Nonempty := by
  obtain ⟨rx, hrx⟩ := hox
  obtain ⟨ry, hry⟩ := hoy
  cases rx with
  | error u => cases u; exact ⟨_, .error (), hrx, ry, hry, rfl⟩
  | ok a =>
    cases ry with
    | error u => cases u; exact ⟨_, .ok a, hrx, .error (), hry, rfl⟩
    | ok b => obtain ⟨r, hr⟩ := hg a b; exact ⟨r, .ok a, hrx, .ok b, hry, hr⟩

/-- Pairing two bound outcome sets is pairing the sets and then the two
continuations, when `oy` is nonempty and both continuations are total (an error
of `ox` must meet some outcome of `oy.bind g`, and an error of `oy` some outcome
of `f a`). -/
theorem both_bind_bind {α β α' β' γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {f : α → Outcomes α'} {g : β → Outcomes β'} (k : α' → β' → Outcomes γ)
    (hoy : oy.Nonempty) (hf : ∀ a, (f a).Nonempty) (hg : ∀ b, (g b).Nonempty) :
    Outcomes.both (ox.bind f) (oy.bind g) k =
      Outcomes.both ox oy fun a b => Outcomes.both (f a) (g b) k := by
  have hbg : (oy.bind g).Nonempty := bind_nonempty hoy hg
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    rcases hrx with ⟨rfl, hex⟩ | ⟨a, ha, hfa⟩
    · obtain ⟨ry₀, hry₀⟩ := hoy
      exact ⟨.error (), hex, ry₀, hry₀, by cases ry₀ <;> exact hm⟩
    · rcases hry with ⟨rfl, hey⟩ | ⟨b, hb, hgb⟩
      · exact ⟨.ok a, ha, .error (), hey, by cases rx <;> exact hm⟩
      · exact ⟨.ok a, ha, .ok b, hb, rx, hfa, ry, hgb, hm⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error u =>
      cases u
      obtain ⟨ry₀, hry₀⟩ := hbg
      exact ⟨.error (), Or.inl ⟨rfl, hrx⟩, ry₀, hry₀, by cases ry₀ <;> exact hm⟩
    | ok a =>
      cases ry with
      | error u =>
        cases u
        obtain ⟨rx₀, hrx₀⟩ := hf a
        exact ⟨rx₀, Or.inr ⟨a, hrx, hrx₀⟩, .error (), Or.inl ⟨rfl, hry⟩, by cases rx₀ <;> exact hm⟩
      | ok b =>
        obtain ⟨rx', hrx', ry', hry', hm'⟩ := hm
        exact ⟨rx', Or.inr ⟨a, hrx, hrx'⟩, ry', Or.inr ⟨b, hry, hry'⟩, hm'⟩

/-- `Outcomes.both` with a left operand that only fails fails. -/
theorem both_err_left {α β γ : Type} {oy : Outcomes β} (hoy : oy.Nonempty)
    (g : α → β → Outcomes γ) : Outcomes.both Outcomes.err oy g = Outcomes.err := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, _, hm⟩
    rw [Outcomes.err, Set.mem_singleton_iff] at hrx
    subst hrx
    exact hm
  · rintro rfl
    obtain ⟨ry, hry⟩ := hoy
    exact ⟨.error (), rfl, ry, hry, rfl⟩

end Outcomes

end Sqlemma
