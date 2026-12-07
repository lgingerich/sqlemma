module

public import Sqlemma.Core.Semantics

/-!
# The algebra of outcome sets

Facts about the outcome-set combinators of `Core/Semantics.lean`
(`Outcomes.pure`, `err`, `map`, `bind`, `both`), shared by the agreement proof,
the analysis soundness proofs and the rewrite laws (`SPEC.md` §6):

* which outcomes a combination can have (`Outcomes.error_not_mem_bind`,
  `Outcomes.ok_mem_both`, ...);
* identities, distribution and nonemptiness of the combinators
  (`Outcomes.map_bind`, `Outcomes.both_comm`, `Outcomes.both_nonempty`,
  `Outcomes.both_nested_swap`, ...);
* combinations with at most one outcome (`Outcomes.subsingleton_bind`,
  `Outcomes.subsingleton_both`).

Properties of the semantic relation `Outcomes.Rel g` live in
`Core/OutcomesRel.lean`; lifts through the bag combinators live in
`Core/Bag.lean` and `Core/BagFilter.lean`.
-/

@[expose] public section

namespace Sqlemma

namespace Outcomes

variable {α β γ δ : Type}

/-! ## Which outcomes a combination has -/

/-- A single successful outcome is not an error. -/
theorem error_not_mem_pure {α : Type} (a : α) :
    .error () ∉ Outcomes.pure a := by
  intro h
  simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h

/-- Mapping an outcome set that cannot fail gives one that cannot fail. -/
theorem error_not_mem_map {α β : Type} {f : α → β} {ox : Outcomes α}
    (hox : .error () ∉ ox) : .error () ∉ ox.map f := by
  rintro ⟨r, hr, he⟩
  cases r with
  | error u => cases u; exact hox hr
  | ok _ => cases he

/-- Binding an outcome set that cannot fail to a continuation that cannot fail on
any of its values gives one that cannot fail. -/
theorem error_not_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : .error () ∉ ox) (hf : ∀ a, .ok a ∈ ox → .error () ∉ f a) :
    .error () ∉ ox.bind f := by
  rintro (⟨_, herr⟩ | ⟨a, ha, herr⟩)
  · exact hox herr
  · exact hf a ha herr

/-- Pairing two outcome sets that cannot fail by a combiner that cannot fail on
any of their values gives one that cannot fail. -/
theorem error_not_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : .error () ∉ ox) (hoy : .error () ∉ oy)
    (hg : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → .error () ∉ g a b) :
    .error () ∉ Outcomes.both ox oy g := by
  rintro ⟨rx, hrx, ry, hry, hm⟩
  cases rx with
  | error u => cases u; exact hox hrx
  | ok a =>
    cases ry with
    | error u => cases u; exact hoy hry
    | ok b => exact hg a b hrx hry hm

/-- An error of the left operand of a strict binary combination is an error of
the combination. -/
theorem error_mem_both_left {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hoy : oy.Nonempty) (h : .error () ∈ ox) :
    .error () ∈ Outcomes.both ox oy g := by
  obtain ⟨ry, hry⟩ := hoy
  exact ⟨.error (), h, ry, hry, by cases ry <;> rfl⟩

/-- An error of the right operand of a strict binary combination is an error of
the combination. -/
theorem error_mem_both_right {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hox : ox.Nonempty) (h : .error () ∈ oy) :
    .error () ∈ Outcomes.both ox oy g := by
  obtain ⟨rx, hrx⟩ := hox
  exact ⟨rx, hrx, .error (), h, by cases rx <;> rfl⟩

/-- The value of a single successful outcome is the one it holds. -/
theorem ok_mem_pure {α : Type} {a b : α} : .ok b ∈ Outcomes.pure a ↔ b = a := by
  simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq]

/-- The values of a mapped outcome set are the images of its values. -/
theorem ok_mem_map {α β : Type} {f : α → β} {ox : Outcomes α} {b : β} :
    .ok b ∈ ox.map f ↔ ∃ a, .ok a ∈ ox ∧ b = f a := by
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, hr, Except.ok.inj h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.ok a, ha, rfl⟩

/-- The values of a bind are the values of the continuation at the values of the
first outcome set. -/
theorem ok_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β} {b : β} :
    .ok b ∈ ox.bind f ↔ ∃ a, .ok a ∈ ox ∧ .ok b ∈ f a := by
  constructor
  · rintro (⟨h, _⟩ | h)
    · cases h
    · exact h
  · exact fun h => Or.inr h

/-- The values of a pairing are the values of the combiner at a value of each
operand. -/
theorem ok_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} {c : γ} :
    .ok c ∈ Outcomes.both ox oy g ↔ ∃ a b, .ok a ∈ ox ∧ .ok b ∈ oy ∧ .ok c ∈ g a b := by
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error _ => cases ry <;> cases hm
    | ok a =>
      cases ry with
      | error _ => cases hm
      | ok b => exact ⟨a, b, hrx, hry, hm⟩
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨.ok a, ha, .ok b, hb, hc⟩

/-! ## Combinator algebra -/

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

/-- Swapping two commuting pure combiners nested inside `Outcomes.both`. -/
theorem both_nested_swap {α β γ : Type} (ox : Outcomes α) (oy : Outcomes β)
    (oz : Outcomes γ) (g₁ : α → γ → γ) (g₂ : β → γ → γ)
    (hcomm : ∀ a b c, g₁ a (g₂ b c) = g₂ b (g₁ a c)) :
    Outcomes.both ox (Outcomes.both oy oz fun b c => Outcomes.pure (g₂ b c))
      (fun a c => Outcomes.pure (g₁ a c)) =
    Outcomes.both oy (Outcomes.both ox oz fun a c => Outcomes.pure (g₁ a c))
      (fun b c => Outcomes.pure (g₂ b c)) := by
  have hsub : ∀ {α β : Type} (ox : Outcomes α) (oy : Outcomes β)
      (g₁ : α → γ → γ) (g₂ : β → γ → γ)
      (_ : ∀ a b c, g₁ a (g₂ b c) = g₂ b (g₁ a c)),
      Outcomes.both ox (Outcomes.both oy oz fun b c => Outcomes.pure (g₂ b c))
        (fun a c => Outcomes.pure (g₁ a c)) ⊆
      Outcomes.both oy (Outcomes.both ox oz fun a c => Outcomes.pure (g₁ a c))
        (fun b c => Outcomes.pure (g₂ b c)) := by
    intro α β ox oy g₁ g₂ hc r hr
    rcases hr with ⟨rx, hrx, ryz, ⟨ry, hry, rz, hrz, h1⟩, h2⟩
    cases rx with
    | error u =>
      cases u
      refine ⟨ry, hry, .error (), ⟨.error (), hrx, rz, hrz, rfl⟩, ?_⟩
      cases ry <;> exact h2
    | ok a =>
      cases ry with
      | error u =>
        cases u
        rw [h1] at h2
        cases rz with
        | error u =>
          cases u
          exact ⟨.error (), hry, .error (), ⟨.ok a, hrx, .error (), hrz, rfl⟩, h2⟩
        | ok c =>
          exact ⟨.error (), hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, h2⟩
      | ok b =>
        cases rz with
        | error u =>
          cases u
          rw [h1] at h2
          exact ⟨.ok b, hry, .error (), ⟨.ok a, hrx, .error (), hrz, rfl⟩, h2⟩
        | ok c =>
          rw [h1] at h2
          refine ⟨.ok b, hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, ?_⟩
          simp only [Outcomes.pure, Set.mem_singleton_iff] at h2 ⊢
          rw [h2, hc a b c]
  exact Set.Subset.antisymm (hsub ox oy g₁ g₂ hcomm)
    (hsub oy ox g₂ g₁ fun b a c => (hcomm a b c).symm)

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

/-- Mapping the identity leaves an outcome set unchanged. -/
theorem map_id (ox : Outcomes α) : ox.map id = ox := by
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x <;> exact hx
  · intro hr
    exact ⟨r, hr, by cases r <;> rfl⟩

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

/-- Pairing two outcome sets that are nonempty and cannot fail by a constant
combiner gives the constant: pair them as `Unit`s (`Outcomes.both_bind_bind`),
each of which is then `Outcomes.pure ()` (`Outcomes.bind_const`). -/
theorem both_const {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β} (oz : Outcomes γ)
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hx : .error () ∉ ox) (hy : .error () ∉ oy) :
    Outcomes.both ox oy (fun _ _ => oz) = oz := by
  have h := Outcomes.both_bind_bind (ox := ox) (f := fun _ => Outcomes.pure ())
    (g := fun _ => Outcomes.pure ()) (fun (_ _ : Unit) => oz) hoy (fun _ => ⟨_, rfl⟩)
    (fun _ => ⟨_, rfl⟩)
  simp only [Outcomes.bind_const hox hx, Outcomes.bind_const hoy hy, Outcomes.both_pure_left,
    Outcomes.bind_pure] at h
  exact h.symm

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

/-! ## At most one outcome -/

/-- Binding an outcome set with at most one outcome to continuations with at most
one outcome gives at most one outcome. -/
theorem subsingleton_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : ox.Subsingleton) (hf : ∀ a, (f a).Subsingleton) :
    (ox.bind f).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rfl, he₁⟩ | ⟨a₁, ha₁, h₁⟩
  · rcases hr₂ with ⟨rfl, _⟩ | ⟨a₂, ha₂, _⟩
    · rfl
    · exact absurd (hox he₁ ha₂) (by simp only [reduceCtorEq, not_false_eq_true])
  · rcases hr₂ with ⟨rfl, he₂⟩ | ⟨a₂, ha₂, h₂⟩
    · exact absurd (hox ha₁ he₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · have ha : a₁ = a₂ := Except.ok.inj (hox ha₁ ha₂)
      subst ha
      exact hf a₁ h₁ h₂

/-- Pairing two outcome sets with at most one outcome by combiners with at most
one outcome gives at most one outcome. -/
theorem subsingleton_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : ox.Subsingleton) (hoy : oy.Subsingleton)
    (hg : ∀ a b, (g a b).Subsingleton) :
    (Outcomes.both ox oy g).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rx₁, hrx₁, ry₁, hry₁, hm₁⟩
  rcases hr₂ with ⟨rx₂, hrx₂, ry₂, hry₂, hm₂⟩
  have hx := hox hrx₁ hrx₂
  have hy := hoy hry₁ hry₂
  subst hx; subst hy
  cases rx₁ with
  | error _ => exact hm₁.trans hm₂.symm
  | ok a =>
    cases ry₁ with
    | error _ => exact hm₁.trans hm₂.symm
    | ok b => exact hg a b hm₁ hm₂

/-- Pairing a bound outcome set with a nonempty one binds the pairing. -/
theorem both_bind_left {α β γ δ : Type} (ox : Outcomes α) (f : α → Outcomes β) {oy : Outcomes γ}
    (g : β → γ → Outcomes δ) (hoy : oy.Nonempty) :
    Outcomes.both (ox.bind f) oy g = ox.bind fun a => Outcomes.both (f a) oy g := by
  ext r
  constructor
  · rintro ⟨rx, (⟨rfl, hex⟩ | ⟨a, ha, hfa⟩), ry, hry, hm⟩
    · exact Or.inl ⟨hm, hex⟩
    · exact Or.inr ⟨a, ha, rx, hfa, ry, hry, hm⟩
  · rintro (⟨rfl, hex⟩ | ⟨a, ha, rx, hfa, ry, hry, hm⟩)
    · obtain ⟨ry, hry⟩ := hoy
      exact ⟨.error (), Or.inl ⟨rfl, hex⟩, ry, hry, rfl⟩
    · exact ⟨rx, Or.inr ⟨a, ha, hfa⟩, ry, hry, hm⟩

/-- Pairing a nonempty outcome set with a bound one binds the pairing. -/
theorem both_bind_right {α β γ δ : Type} {ox : Outcomes α} (oy : Outcomes β) (f : β → Outcomes γ)
    (g : α → γ → Outcomes δ) (hox : ox.Nonempty) :
    Outcomes.both ox (oy.bind f) g = oy.bind fun b => Outcomes.both ox (f b) g := by
  rw [both_comm, both_bind_left _ _ _ hox]
  congr 1; funext b
  rw [both_comm]

/-- Mapping depends on the function only at successful outcomes. -/
theorem map_congr_mem {α β : Type} {ox : Outcomes α} {f₁ f₂ : α → β}
    (h : ∀ a, .ok a ∈ ox → f₁ a = f₂ a) : ox.map f₁ = ox.map f₂ := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => exact ⟨.error u, hx, rfl⟩
    | ok a => exact ⟨.ok a, hx, congrArg Except.ok (h a hx)⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => exact ⟨.error u, hx, rfl⟩
    | ok a => exact ⟨.ok a, hx, congrArg Except.ok (h a hx).symm⟩

/-- Binding depends on the continuation only at successful outcomes. -/
theorem bind_congr_mem {α β : Type} {ox : Outcomes α} {f₁ f₂ : α → Outcomes β}
    (h : ∀ a, .ok a ∈ ox → f₁ a = f₂ a) : ox.bind f₁ = ox.bind f₂ := by
  ext r
  constructor
  · rintro (⟨rfl, he⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, he⟩
    · exact Or.inr ⟨a, ha, h a ha ▸ hr⟩
  · rintro (⟨rfl, he⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, he⟩
    · exact Or.inr ⟨a, ha, (h a ha).symm ▸ hr⟩

/-- Pairing depends on the combiner only at pairs of successful outcomes. -/
theorem both_congr_mem {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g₁ g₂ : α → β → Outcomes γ} (h : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → g₁ a b = g₂ a b) :
    Outcomes.both ox oy g₁ = Outcomes.both ox oy g₂ := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx with
    | error => cases ry <;> exact hm
    | ok a => cases ry with
      | error => exact hm
      | ok b =>
        change r ∈ g₂ a b
        exact h a b hrx hry ▸ hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx with
    | error => cases ry <;> exact hm
    | ok a => cases ry with
      | error => exact hm
      | ok b =>
        change r ∈ g₁ a b
        exact (h a b hrx hry).symm ▸ hm

/-- Pairing with a nonempty outcome set that cannot fail is binding both in turn. -/
theorem both_eq_bind_bind {α β γ : Type} (ox : Outcomes α) {oy : Outcomes β}
    (g : α → β → Outcomes γ) (hoy : oy.Nonempty) (hne : .error () ∉ oy) :
    Outcomes.both ox oy g = ox.bind fun a => oy.bind (g a) := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases ry with
    | error u => cases u; exact absurd hry hne
    | ok b =>
      cases rx with
      | error u => cases u; exact Or.inl ⟨hm, hrx⟩
      | ok a => exact Or.inr ⟨a, hrx, Or.inr ⟨b, hry, hm⟩⟩
  · rintro (⟨rfl, hex⟩ | ⟨a, ha, (⟨rfl, hey⟩ | ⟨b, hb, hr⟩)⟩)
    · obtain ⟨ry, hry⟩ := hoy
      exact ⟨.error (), hex, ry, hry, rfl⟩
    · exact absurd hey hne
    · exact ⟨.ok a, ha, .ok b, hb, hr⟩

end Outcomes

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
