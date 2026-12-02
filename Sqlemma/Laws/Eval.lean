module

public import Sqlemma.Analyses.Sound
public import Sqlemma.Core.Subst
public import Sqlemma.Laws.Congruence

/-!
# Shared semantic lemmas for rewrite laws

Provides reusable semantic infrastructure for proving SQL rewrite laws in
`Laws/` (`SPEC.md` §6, §12):

* Algebraic laws for `Outcomes` combinators (`map`, `bind`, `both`, and 3-way
  `Outcomes.Rel.both_assoc`).
* Semantic renaming (`RenAgrees`, `evalE_rename`, `evalEs_rename`,
  `eval_rename`, `evalRows_rename`, and `evalE_renameOpt`), with one case per
  constructor.
* `evalEs_ofCols` and `eval_project_ofCols` for schema-restoring projections.
* `evalBagFilter` laws: mapping, sequential composition (filter split/merge),
  error propagation, and the deterministic singleton characterization.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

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

end Outcomes

/-! ## Semantic renaming -/

/-- Valuation `v'` agrees with valuation `v` along renaming `ρ`: looking up
`ρ.var x` in `v'` returns the same value as looking up `x` in `v`. -/
structure RenAgrees {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (v : Valuation D Γ) (v' : Valuation D Γ') :
    Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), v'.lookup (ρ.var x) = v.lookup x

namespace RenAgrees

/-- Extending both valuations with the same row preserves agreement under `Ren.lift`. -/
theorem lift_row {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'} {v : Valuation D Γ} {v' : Valuation D Γ'}
    (h : RenAgrees ρ v v') {s : Schema D} (r : Row D s) :
    RenAgrees (ρ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x => exact h.var x

/-- Mapping the head row frame with `Ren.mapHead f` agrees whenever `r'` reads
the same column values through `f` as `r`. -/
theorem mapHead {s s' : Schema D} {Γ : Ctx D} (f : {t : D.Ty} → Col s t → Col s' t)
    {r : Row D s} {r' : Row D s'} (v : Valuation D Γ)
    (h : ∀ {t : D.Ty} (c : Col s t), r'.get (f c) = r.get c) :
    RenAgrees (Ren.mapHead (Γ := Γ) f) (.row r v) (.row r' v) where
  var x := by
    cases x with
    | here c => exact h c
    | there _ => rfl

end RenAgrees

mutual

/-- Evaluating a renamed expression under an agreeing valuation gives the same
outcomes. Extends to a new constructor by adding one case. -/
theorem evalE_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M v' (e.rename ρ) = evalE M v e
  | _, .var x => by simp only [Expr.rename, evalE, h.var x]
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, evalE, evalEs_rename M h es]
  | _, .and a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .or a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .not a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .ite c a b => by
    simp only [Expr.rename, evalE, evalE_rename M h c, evalE_rename M h a, evalE_rename M h b]
  | _, .coalesce a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .isNull a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .eq a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]

/-- Evaluating a renamed expression list under an agreeing valuation gives the
same outcomes. -/
theorem evalEs_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M v' (es.rename ρ) = evalEs M v es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, evalEs, evalE_rename M h e, evalEs_rename M h es]

/-- Evaluating a renamed plan under an agreeing valuation gives the same outcomes.
Extends to a new constructor by adding one case. -/
theorem eval_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (p : Plan D Γ s) → eval M v' (p.rename ρ) = eval M v p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_rename M h rs
  | _, .filter p e => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row r) e)
  | _, .project p es => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_rename M (h.lift_row r) es
  | _, .distinct p => by simp only [Plan.rename, eval, eval_rename M h p]
  | _, .join .inner l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext xy
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row xy) c)
  | _, .setOp .union _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]

/-- Evaluating renamed `VALUES` rows under an agreeing valuation gives the same
outcomes. -/
theorem evalRows_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.rename ρ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, evalRows, evalEs_rename M h es, evalRows_rename M h rs]

end

/-- Evaluating a partially renamed expression agrees with the original expression
whenever the partial renaming's right inverse agrees on valuations. -/
theorem evalE_renameOpt (M : Model D) {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'}
    (hinv : ρ.RightInv ι) (hag : RenAgrees ι v v')
    {t : D.Ty} {e : Expr D Γ' t} {e' : Expr D Γ t} (h : e.renameOpt ρ = some e') :
    evalE M v e' = evalE M v' e := by
  rw [← Expr.rename_renameOpt hinv e h, evalE_rename M hag e']

/-! ## `Exprs.ofCols` and schema-restoring `project` -/

/-- Evaluating `Exprs.ofCols cs` on a row `r` deterministically returns `r.select cs`. -/
theorem evalEs_ofCols (M : Model D) {Γ : Ctx D} {s : Schema D} (r : Row D s) (ρ : Valuation D Γ) :
    {ts : Schema D} → (cs : Cols s ts) →
    evalEs M (.row r ρ) (Exprs.ofCols cs) = Outcomes.pure (r.select cs)
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Exprs.ofCols, evalEs, evalE, Valuation.lookup, evalEs_ofCols M r ρ cs]
    ext res
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.ok (r.get c), rfl, .ok (r.select cs), rfl, rfl⟩

private theorem evalListMap_pure {α β : Type} (f : α → β) :
    ∀ xs : List α, evalListMap xs (fun x => Outcomes.pure (f x)) = Outcomes.pure (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [evalListMap, evalListMap_pure f xs, List.map_cons]
    ext r
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.ok (f x), rfl, .ok (xs.map f), rfl, rfl⟩

/-- `evalBagMap` with a pure deterministic function maps the bag directly. -/
theorem evalBagMap_pure {α β : Type} (b : Multiset α) (f : α → β) :
    evalBagMap b (fun x => Outcomes.pure (f x)) = Outcomes.pure (b.map f) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => Outcomes.pure (f x)) =
    Outcomes.pure ((xs : Multiset α).map f)
  rw [evalBagMap_ofList, evalListMap_pure, Outcomes.map_pure, Multiset.map_coe]

/-- A column-selecting `project` simply maps `Row.select cs` over the input
plan's outcomes. -/
theorem eval_project_ofCols (M : Model D) {Γ : Ctx D} {s ts : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) (cs : Cols s ts) :
    eval M ρ (.project p (Exprs.ofCols cs)) =
      (eval M ρ p).map (Multiset.map fun r => r.select cs) := by
  simp only [eval]
  have hfun : (fun b : Bag D s => evalBagMap b fun r => evalEs M (.row r ρ) (Exprs.ofCols cs)) =
      (fun b : Bag D s => Outcomes.pure (b.map fun r => r.select cs)) := by
    funext b
    simp only [evalEs_ofCols, evalBagMap_pure]
  rw [hfun]
  ext res
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨b, hb, hr⟩)
    · exact ⟨.error (), herr, rfl⟩
    · simp only [Outcomes.pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨.ok b, hb, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => cases u; exact Or.inl ⟨rfl, hx⟩
    | ok b => exact Or.inr ⟨b, hx, rfl⟩

/-! ## `evalBagFilter` algebra -/

private theorem evalListFilter_map {α β : Type} (f : α → β) (p : β → Outcomes (Option Bool)) :
    ∀ xs : List α,
      evalListFilter (xs.map f) p =
        (evalListFilter xs fun x => p (f x)).map (List.map f)
  | [] => by simp only [List.map_nil, evalListFilter, Outcomes.map_pure]
  | x :: xs => by
    simp only [List.map_cons, evalListFilter, evalListFilter_map f p xs, Outcomes.map_both,
      Outcomes.both_map_right]
    congr 1; funext v ys
    rw [Outcomes.map_pure]
    by_cases hv : v = some true <;> simp only [hv, ↓reduceIte, List.map_cons]

/-- Filtering a mapped bag equals mapping the filtered bag under the pulled-back
predicate. -/
theorem evalBagFilter_map {α β : Type} (b : Multiset α) (f : α → β)
    (p : β → Outcomes (Option Bool)) :
    evalBagFilter (b.map f) p =
      (evalBagFilter b fun x => p (f x)).map (Multiset.map f) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter ((xs : Multiset α).map f) p =
    (evalBagFilter (xs : Multiset α) fun x => p (f x)).map (Multiset.map f)
  rw [Multiset.map_coe, evalBagFilter_ofList, evalBagFilter_ofList, evalListFilter_map]
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨ys.map Multiset.ofList, ⟨ys, hys, rfl⟩, ?_⟩
    cases ys <;> simp only [Except.map, Multiset.map_coe]
  · rintro ⟨_, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨ys.map (List.map f), ⟨ys, hys, rfl⟩, ?_⟩
    cases ys <;> simp only [Except.map, Multiset.map_coe]

/-- `kleeneAnd` yields `some true` if and only if both operands are `some true`. -/
theorem kleeneAnd_eq_some_true_iff (a b : Option Bool) :
    kleeneAnd a b = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => cases b with
    | none => decide
    | some b => cases b <;> decide
  | some a => cases a <;> cases b with
    | none => decide
    | some b => cases b <;> decide

private theorem evalListFilter_nonempty' {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ xs : List α, (evalListFilter xs p).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs => by
    obtain ⟨rx, hrx⟩ := hp x
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty' hp xs
    cases rx with
    | error u => cases u; exact ⟨.error (), .error (), hrx, rxs, hrxs, rfl⟩
    | ok v =>
      cases rxs with
      | error u => cases u; exact ⟨.error (), .ok v, hrx, .error (), hrxs, rfl⟩
      | ok bs => exact ⟨.ok (if v = some true then x :: bs else bs), .ok v, hrx, .ok bs, hrxs, rfl⟩

/-- `evalBagFilter` is total whenever the row predicate is total. -/
theorem evalBagFilter_nonempty {α : Type} (b : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) : (evalBagFilter b p).Nonempty := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagFilter (xs : Multiset α) p).Nonempty
  rw [evalBagFilter_ofList]
  obtain ⟨r, hr⟩ := evalListFilter_nonempty' hp xs
  exact ⟨r.map Multiset.ofList, r, hr, rfl⟩

private theorem evalListFilter_congr {α : Type} {q₁ q₂ : α → Outcomes (Option Bool)} :
    ∀ (ys : List α), (∀ y ∈ ys, q₁ y = q₂ y) → evalListFilter ys q₁ = evalListFilter ys q₂
  | [], _ => rfl
  | y :: ys, hq => by
    simp only [evalListFilter]
    rw [hq y List.mem_cons_self,
      evalListFilter_congr ys (fun z hz => hq z (List.mem_cons_of_mem y hz))]

private theorem evalListFilter_and_cons_mp {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hne₂ : ∀ x, .error () ∉ p₂ x)
    (x : α) (xs : List α) {r : Except Unit (List α)}
    (hr : r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys)) :
    r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂ := by
  rcases hr with ⟨rv, ⟨r₁, hr₁, r₂, hr₂, hrv⟩, rys, hrys, hr⟩
  cases r₁ with
  | error u =>
    cases u; subst hrv
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty' hp₁ xs
    exact Or.inl ⟨hr, .error (), hr₁, rxs, hrxs, rfl⟩
  | ok v₁ =>
    cases r₂ with
    | error u => cases u; exact absurd hr₂ (hne₂ x)
    | ok v₂ =>
      simp only [Outcomes.pure, Set.mem_singleton_iff] at hrv; subst hrv
      rcases hrys with ⟨rfl, herr₁⟩ | ⟨ys₁, hys₁, hys₂⟩
      · exact Or.inl ⟨hr, .ok v₁, hr₁, .error (), herr₁, rfl⟩
      · refine Or.inr ⟨if v₁ = some true then x :: ys₁ else ys₁,
          ⟨.ok v₁, hr₁, .ok ys₁, hys₁, rfl⟩, ?_⟩
        by_cases hv₁ : v₁ = some true
        · simp only [hv₁, ↓reduceIte, evalListFilter]
          refine ⟨.ok v₂, hr₂, rys, hys₂, ?_⟩
          cases rys with
          | error u => cases u; exact hr
          | ok ys₂ =>
            simp only [Outcomes.pure, Set.mem_singleton_iff] at hr ⊢
            by_cases hv₂ : v₂ = some true
            · simp only [hv₁, hv₂, kleeneAnd, ↓reduceIte] at hr ⊢; exact hr
            · have hk' : kleeneAnd v₁ v₂ ≠ some true := fun h =>
                hv₂ ((kleeneAnd_eq_some_true_iff _ _).mp h).2
              simp only [hk', hv₂, ↓reduceIte] at hr ⊢; exact hr
        · have hk : kleeneAnd v₁ v₂ ≠ some true := fun h =>
            hv₁ ((kleeneAnd_eq_some_true_iff _ _).mp h).1
          simp only [hv₁, ↓reduceIte] at hr ⊢
          cases rys with
          | error u => cases u; rw [hr]; exact hys₂
          | ok ys₂ =>
            simp only [Outcomes.pure, Set.mem_singleton_iff, hk, ↓reduceIte] at hr
            rw [hr]; exact hys₂

private theorem evalListFilter_and_cons_mpr {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₂ : ∀ x, (p₂ x).Nonempty) (hne₂ : ∀ x, .error () ∉ p₂ x)
    (x : α) (xs : List α) {r : Except Unit (List α)}
    (hr : r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂) :
    r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys) := by
  rcases hr with ⟨rfl, r₁, hr₁, rxs, hrxs, herr⟩ | ⟨ys, ⟨r₁, hr₁, rxs, hrxs, hys⟩, hr⟩
  · cases r₁ with
    | error u =>
      cases u
      obtain ⟨r₂, hr₂⟩ := hp₂ x
      obtain ⟨rys, hrys⟩ : ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂).Nonempty := by
        cases rxs with
        | error u' => cases u'; exact ⟨.error (), Or.inl ⟨rfl, hrxs⟩⟩
        | ok ys₁ =>
          obtain ⟨rys, hrys⟩ := evalListFilter_nonempty' hp₂ ys₁
          exact ⟨rys, Or.inr ⟨ys₁, hrxs, hrys⟩⟩
      exact ⟨.error (), ⟨.error (), hr₁, r₂, hr₂, rfl⟩, rys, hrys, rfl⟩
    | ok v₁ =>
      cases rxs with
      | error u =>
        cases u
        obtain ⟨r₂, hr₂⟩ := hp₂ x
        cases r₂ with
        | error u' => cases u'; exact absurd hr₂ (hne₂ x)
        | ok v₂ =>
          exact ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
            .error (), Or.inl ⟨rfl, hrxs⟩, rfl⟩
      | ok ys₁ => simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at herr
  · cases r₁ with
    | error _ => simp only [reduceCtorEq] at hys
    | ok v₁ =>
      cases rxs with
      | error _ => simp only [reduceCtorEq] at hys
      | ok ys₁ =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hys; subst hys
        by_cases hv₁ : v₁ = some true
        · simp only [hv₁, ↓reduceIte, evalListFilter] at hr
          rcases hr with ⟨r₂, hr₂, rys, hrys, hm⟩
          cases r₂ with
          | error u => cases u; exact absurd hr₂ (hne₂ x)
          | ok v₂ =>
            refine ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
              rys, Or.inr ⟨ys₁, hrxs, hrys⟩, ?_⟩
            cases rys with
            | error u => cases u; exact hm
            | ok ys₂ =>
              simp only [Outcomes.pure, Set.mem_singleton_iff] at hm ⊢
              by_cases hv₂ : v₂ = some true
              · simp only [hv₁, hv₂, kleeneAnd, ↓reduceIte] at hm ⊢; exact hm
              · have hk' : kleeneAnd v₁ v₂ ≠ some true := fun h =>
                  hv₂ ((kleeneAnd_eq_some_true_iff _ _).mp h).2
                simp only [hk', hv₂, ↓reduceIte] at hm ⊢; exact hm
        · simp only [hv₁, ↓reduceIte] at hr
          obtain ⟨r₂, hr₂⟩ := hp₂ x
          cases r₂ with
          | error u => cases u; exact absurd hr₂ (hne₂ x)
          | ok v₂ =>
            have hk : kleeneAnd v₁ v₂ ≠ some true := fun h =>
              hv₁ ((kleeneAnd_eq_some_true_iff _ _).mp h).1
            refine ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
              r, Or.inr ⟨ys₁, hrxs, hr⟩, ?_⟩
            cases r with
            | error u => cases u; rfl
            | ok ys₂ => simp only [hk, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff]

/-- `evalListFilter` of a Kleene conjunction equals two sequential filters when
the second predicate is total and never errors. -/
private theorem evalListFilter_and {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x, .error () ∉ p₂ x) :
    ∀ xs : List α,
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      (evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂
  | [] => by simp only [evalListFilter, Outcomes.bind_pure]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_and hp₁ hp₂ hne₂ xs]
    ext r
    exact ⟨evalListFilter_and_cons_mp hp₁ hne₂ x xs, evalListFilter_and_cons_mpr hp₂ hne₂ x xs⟩

/-- Filtering a bag by a Kleene conjunction equals filtering sequentially when
the second predicate is total and error-free on every element. -/
theorem evalBagFilter_and {α : Type} (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x ∈ b, .error () ∉ p₂ x) :
    evalBagFilter b (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
      Outcomes.pure (kleeneAnd v₁ v₂)) =
    (evalBagFilter b p₁).bind fun b' => evalBagFilter b' p₂ := by
  refine Quotient.inductionOn b (fun xs hne₂ => ?_) hne₂
  -- Restrict `p₂` outside `xs` to a dummy error-free predicate so `evalListFilter_and` applies.
  let p₂' : α → Outcomes (Option Bool) := fun x =>
    if x ∈ xs then p₂ x else Outcomes.pure none
  have hp₂' : ∀ x, (p₂' x).Nonempty := fun x => by
    dsimp only [p₂']; split
    · exact hp₂ x
    · exact ⟨.ok none, rfl⟩
  have hne₂' : ∀ x, .error () ∉ p₂' x := fun x => by
    dsimp only [p₂']; split
    · rename_i hx; exact hne₂ x (Multiset.mem_coe.mpr hx)
    · intro h; simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h
  change evalBagFilter (xs : Multiset α) _ = (evalBagFilter (xs : Multiset α) p₁).bind _
  rw [evalBagFilter_ofList, evalBagFilter_ofList, Outcomes.bind_map]
  have h1 : evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂' x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) :=
    evalListFilter_congr xs fun y hy => by simp only [p₂', hy, ↓reduceIte]
  rw [h1, evalListFilter_and hp₁ hp₂' hne₂' xs, Outcomes.map_bind]
  ext r
  constructor <;> rintro (⟨rfl, herr⟩ | ⟨ys, hys, hr⟩)
  · exact Or.inl ⟨rfl, herr⟩
  · refine Or.inr ⟨ys, hys, ?_⟩
    dsimp only at hr ⊢
    rw [evalBagFilter_ofList]
    have h2 : evalListFilter ys p₂' = evalListFilter ys p₂ :=
      evalListFilter_congr ys fun z hz => by
        have hzx : z ∈ xs := (mem_of_ok_mem_evalListFilter xs hys z hz).1
        simp only [p₂', hzx, ↓reduceIte]
    rw [← h2]; exact hr
  · exact Or.inl ⟨rfl, herr⟩
  · refine Or.inr ⟨ys, hys, ?_⟩
    dsimp only at hr ⊢
    rw [evalBagFilter_ofList] at hr
    have h2 : evalListFilter ys p₂' = evalListFilter ys p₂ :=
      evalListFilter_congr ys fun z hz => by
        have hzx : z ∈ xs := (mem_of_ok_mem_evalListFilter xs hys z hz).1
        simp only [p₂', hzx, ↓reduceIte]
    rw [h2]; exact hr

/-- If a total predicate can error on some element of a list, `evalListFilter`
contains `.error ()`. -/
private theorem error_mem_evalListFilter_of_mem {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ {xs : List α} {x : α}, x ∈ xs → .error () ∈ p x → .error () ∈ evalListFilter xs p
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, herr => by
    simp only [evalListFilter]
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨rys, hrys⟩ := evalListFilter_nonempty' hp ys
      exact ⟨.error (), herr, rys, hrys, rfl⟩
    · obtain ⟨ry, hry⟩ := hp y
      have hrec := error_mem_evalListFilter_of_mem hp hx' herr
      cases ry with
      | error u => cases u; exact ⟨.error (), hry, .error (), hrec, rfl⟩
      | ok v => exact ⟨.ok v, hry, .error (), hrec, rfl⟩

/-- If a total predicate can error on some element of a bag, `evalBagFilter`
contains `.error ()`. -/
theorem error_mem_evalBagFilter_of_mem {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, (p x).Nonempty)
    {x : α} (hx : x ∈ b) (herr : .error () ∈ p x) :
    .error () ∈ evalBagFilter b p := by
  refine Quotient.inductionOn b (fun xs hx => ?_) hx
  change .error () ∈ evalBagFilter (xs : Multiset α) p
  rw [evalBagFilter_ofList]
  exact ⟨.error (), error_mem_evalListFilter_of_mem hp (Multiset.mem_coe.mp hx) herr, rfl⟩

/-! ## Deterministic `evalBagFilter` characterization -/

/-- Whether a deterministic three-valued evaluation succeeded with `TRUE`. -/
def isOkTrue : Except Unit (Option Bool) → Bool
  | .ok (some true) => true
  | _ => false

/-- On a deterministic (singleton) predicate, `evalListFilter` either fails if
any element fails, or succeeds with `List.filter`. -/
private theorem evalListFilter_singleton {α : Type} (f : α → Except Unit (Option Bool)) :
    ∀ xs : List α,
      evalListFilter xs (fun x => {f x}) =
        if ∃ x ∈ xs, f x = .error () then Outcomes.err
        else Outcomes.pure (xs.filter fun x => isOkTrue (f x))
  | [] => by
    simp only [evalListFilter, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
      List.filter_nil]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_singleton f xs]
    cases hfx : f x with
    | error u =>
      cases u
      have hex : ∃ y ∈ x :: xs, f y = .error () := ⟨x, List.mem_cons_self, hfx⟩
      simp only [hex, ↓reduceIte]
      ext r
      simp only [Outcomes.both, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl, _, _, rfl⟩; rfl
      · rintro rfl
        split
        · exact ⟨.error (), rfl, .error (), rfl, rfl⟩
        · exact ⟨.error (), rfl, .ok (xs.filter fun y => isOkTrue (f y)), rfl, rfl⟩
    | ok v =>
      by_cases hxs : ∃ y ∈ xs, f y = .error ()
      · have hex : ∃ y ∈ x :: xs, f y = .error () := by
          obtain ⟨y, hy, hfy⟩ := hxs; exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
        simp only [hxs, hex, ↓reduceIte]
        ext r
        simp only [Outcomes.both, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.ok v, rfl, .error (), rfl, rfl⟩
      · have hno : ¬ ∃ y ∈ x :: xs, f y = .error () := by
          rintro ⟨y, hy, hfy⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · rw [hfx] at hfy; cases hfy
          · exact hxs ⟨y, hy', hfy⟩
        simp only [hxs, hno, ↓reduceIte, List.filter_cons, hfx]
        ext r
        simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hok : isOkTrue (.ok v) = true ↔ v = some true := by
          cases v with
          | none => decide
          | some b => cases b <;> decide
        have hbranch : (if v = some true then x :: xs.filter (fun y => isOkTrue (f y))
              else xs.filter (fun y => isOkTrue (f y))) =
            (if isOkTrue (.ok v) = true then x :: xs.filter (fun y => isOkTrue (f y))
              else xs.filter (fun y => isOkTrue (f y))) := by
          by_cases hv : v = some true
          · simp only [hv, isOkTrue, ↓reduceIte]
          · have hok' : isOkTrue (.ok v) = false := by
              cases h : isOkTrue (.ok v)
              · rfl
              · exact absurd (hok.mp h) hv
            simp only [hv, hok', ↓reduceIte, Bool.false_eq_true]
        constructor
        · rintro ⟨_, rfl, _, rfl, rfl⟩; exact congrArg Except.ok hbranch
        · rintro rfl
          exact ⟨.ok v, rfl, .ok (xs.filter fun y => isOkTrue (f y)), rfl,
            congrArg Except.ok hbranch.symm⟩

/-- On a deterministic (singleton) predicate, `evalBagFilter` either fails if
any element in the bag fails, or deterministically returns `b.filter`. -/
theorem evalBagFilter_singleton {α : Type} (b : Multiset α)
    (f : α → Except Unit (Option Bool)) :
    evalBagFilter b (fun x => {f x}) =
      if ∃ x ∈ b, f x = .error () then Outcomes.err
      else Outcomes.pure (b.filter fun x => isOkTrue (f x) = true) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter (xs : Multiset α) (fun x => {f x}) =
    if ∃ x ∈ (xs : Multiset α), f x = .error () then Outcomes.err
    else Outcomes.pure ((xs : Multiset α).filter fun x => isOkTrue (f x) = true)
  rw [evalBagFilter_ofList, evalListFilter_singleton]
  have hiff : (∃ x ∈ xs, f x = .error ()) ↔ (∃ x ∈ (xs : Multiset α), f x = .error ()) := by
    simp only [Multiset.mem_coe]
  by_cases h : ∃ x ∈ xs, f x = .error ()
  · simp only [h, hiff.mp h, ↓reduceIte, Outcomes.map_err]
  · have h' : ¬ ∃ x ∈ (xs : Multiset α), f x = .error () := fun hx => h (hiff.mpr hx)
    simp only [h, h', ↓reduceIte, Outcomes.map_pure, Multiset.filter_coe, Bool.decide_eq_true]

/-- A total, subsingleton outcome set is a singleton `{r}`. -/
theorem outcomes_eq_singleton_of_nonempty_subsingleton {α : Type} {o : Outcomes α}
    (hne : o.Nonempty) (hsub : o.Subsingleton) :
    ∃ r : Except Unit α, o = {r} := by
  obtain ⟨r, hr⟩ := hne
  refine ⟨r, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hx => hsub hx hr, fun hx => hx ▸ hr⟩

/-- Extract a deterministic function `f` from a total, subsingleton family of
three-valued outcomes. -/
theorem exists_det_of_nonempty_subsingleton {α : Type} {p : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p x).Nonempty) (hsub : ∀ x, (p x).Subsingleton) :
    ∃ f : α → Except Unit (Option Bool), ∀ x, p x = {f x} :=
  Classical.axiomOfChoice fun x =>
    outcomes_eq_singleton_of_nonempty_subsingleton (hne x) (hsub x)

end Sqlemma
