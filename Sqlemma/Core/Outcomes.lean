module

public import Sqlemma.Core.Semantics

/-!
# The algebra of outcome sets

Facts about the outcome-set combinators of `Core/Semantics.lean`
(`Outcomes.pure`, `err`, `diverge`, `ofExcept`, `map`, `bind`, `both`), shared
by the agreement proof, the analysis soundness proofs and the rewrite laws
(`SPEC.md` §6):

* which outcomes a combination can have (`Outcomes.error_not_mem_bind`,
  `Outcomes.diverge_not_mem_bind`, `Outcomes.ok_mem_both`, ...);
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
    .err ∉ Outcomes.pure a := by
  intro h
  simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h

/-- A single diverging outcome is not an error. -/
theorem error_not_mem_diverge {α : Type} :
    .err ∉ (Outcomes.diverge : Outcomes α) := by
  intro h
  simp only [Outcomes.diverge, Set.mem_singleton_iff, reduceCtorEq] at h

/-- A single successful outcome does not diverge. -/
theorem diverge_not_mem_pure {α : Type} (a : α) :
    .diverge ∉ Outcomes.pure a := by
  intro h
  simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h

/-- A single error outcome does not diverge. -/
theorem diverge_not_mem_err {α : Type} :
    .diverge ∉ (Outcomes.err : Outcomes α) := by
  intro h
  simp only [Outcomes.err, Set.mem_singleton_iff, reduceCtorEq] at h

/-- A deterministic `Except` outcome never diverges. -/
theorem diverge_not_mem_ofExcept {α : Type} (r : Except Unit α) :
    .diverge ∉ Outcomes.ofExcept r := by
  intro h
  simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at h
  cases r <;> cases h

/-- Mapping an outcome set that cannot fail gives one that cannot fail. -/
theorem error_not_mem_map {α β : Type} {f : α → β} {ox : Outcomes α}
    (hox : .err ∉ ox) : .err ∉ ox.map f := by
  rintro ⟨r, hr, he⟩
  cases r with
  | err => exact hox hr
  | ok _ => cases he
  | diverge => cases he

/-- Mapping an outcome set that cannot diverge gives one that cannot diverge. -/
theorem diverge_not_mem_map {α β : Type} {f : α → β} {ox : Outcomes α}
    (hox : .diverge ∉ ox) : .diverge ∉ ox.map f := by
  rintro ⟨r, hr, he⟩
  cases r with
  | diverge => exact hox hr
  | ok _ => cases he
  | err => cases he

/-- Binding an outcome set that cannot fail to a continuation that cannot fail on
any of its values gives one that cannot fail. -/
theorem error_not_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : .err ∉ ox) (hf : ∀ a, .ok a ∈ ox → .err ∉ f a) :
    .err ∉ ox.bind f := by
  rintro (⟨_, herr⟩ | ⟨hbad, _⟩ | ⟨a, ha, herr⟩)
  · exact hox herr
  · cases hbad
  · exact hf a ha herr

/-- Binding an outcome set that cannot diverge to a continuation that cannot
diverge on any of its values gives one that cannot diverge. -/
theorem diverge_not_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : .diverge ∉ ox) (hf : ∀ a, .ok a ∈ ox → .diverge ∉ f a) :
    .diverge ∉ ox.bind f := by
  rintro (⟨hbad, _⟩ | ⟨_, hdiv⟩ | ⟨a, ha, hdiv⟩)
  · cases hbad
  · exact hox hdiv
  · exact hf a ha hdiv

/-- Pairing two outcome sets that cannot fail by a combiner that cannot fail on
any of their values gives one that cannot fail. -/
theorem error_not_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : .err ∉ ox) (hoy : .err ∉ oy)
    (hg : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → .err ∉ g a b) :
    .err ∉ Outcomes.both ox oy g := by
  rintro ⟨rx, hrx, ry, hry, hm⟩
  cases rx with
  | err => exact hox hrx
  | diverge =>
    cases ry with
    | err => exact hoy hry
    | ok _ => cases hm
    | diverge => cases hm
  | ok a =>
    cases ry with
    | err => exact hoy hry
    | diverge => cases hm
    | ok b => exact hg a b hrx hry hm

/-- Pairing two outcome sets that cannot diverge by a combiner that cannot
diverge on any of their values gives one that cannot diverge. -/
theorem diverge_not_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : .diverge ∉ ox) (hoy : .diverge ∉ oy)
    (hg : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → .diverge ∉ g a b) :
    .diverge ∉ Outcomes.both ox oy g := by
  rintro ⟨rx, hrx, ry, hry, hm⟩
  cases rx with
  | err =>
    cases ry with
    | diverge => exact hoy hry
    | err => cases hm
    | ok _ => cases hm
  | diverge => exact hox hrx
  | ok a =>
    cases ry with
    | err => cases hm
    | diverge => exact hoy hry
    | ok b => exact hg a b hrx hry hm

/-- An error of the left operand of a strict binary combination is an error of
the combination. -/
theorem error_mem_both_left {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hoy : oy.Nonempty) (h : .err ∈ ox) :
    .err ∈ Outcomes.both ox oy g := by
  obtain ⟨ry, hry⟩ := hoy
  exact ⟨.err, h, ry, hry, by cases ry <;> first | rfl | exact Or.inl rfl⟩

/-- An error of the right operand of a strict binary combination is an error of
the combination. -/
theorem error_mem_both_right {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hox : ox.Nonempty) (h : .err ∈ oy) :
    .err ∈ Outcomes.both ox oy g := by
  obtain ⟨rx, hrx⟩ := hox
  exact ⟨rx, hrx, .err, h, by cases rx <;> first | rfl | exact Or.inl rfl⟩

/-- Divergence of the left operand of a strict binary combination is divergence
of the combination. -/
theorem diverge_mem_both_left {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hoy : oy.Nonempty) (h : .diverge ∈ ox) :
    .diverge ∈ Outcomes.both ox oy g := by
  obtain ⟨ry, hry⟩ := hoy
  exact ⟨.diverge, h, ry, hry, by cases ry <;> first | rfl | exact Or.inr rfl⟩

/-- Divergence of the right operand of a strict binary combination is divergence
of the combination. -/
theorem diverge_mem_both_right {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hox : ox.Nonempty) (h : .diverge ∈ oy) :
    .diverge ∈ Outcomes.both ox oy g := by
  obtain ⟨rx, hrx⟩ := hox
  exact ⟨rx, hrx, .diverge, h, by cases rx <;> first | rfl | exact Or.inr rfl⟩

/-- The value of a single successful outcome is the one it holds. -/
theorem ok_mem_pure {α : Type} {a b : α} : .ok b ∈ Outcomes.pure a ↔ b = a := by
  simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq]

/-- The values of a mapped outcome set are the images of its values. -/
theorem ok_mem_map {α β : Type} {f : α → β} {ox : Outcomes α} {b : β} :
    .ok b ∈ ox.map f ↔ ∃ a, .ok a ∈ ox ∧ b = f a := by
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | err => cases h
    | diverge => cases h
    | ok a => exact ⟨a, hr, Outcome.ok.inj h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.ok a, ha, rfl⟩

/-- The values of a bind are the values of the continuation at the values of the
first outcome set. -/
theorem ok_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β} {b : β} :
    .ok b ∈ ox.bind f ↔ ∃ a, .ok a ∈ ox ∧ .ok b ∈ f a := by
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | h)
    · cases h
    · cases h
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-- The values of a pairing are the values of the combiner at a value of each
operand. -/
theorem ok_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} {c : γ} :
    .ok c ∈ Outcomes.both ox oy g ↔ ∃ a b, .ok a ∈ ox ∧ .ok b ∈ oy ∧ .ok c ∈ g a b := by
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | err => cases ry <;> (rcases hm with h | h <;> cases h)
    | diverge => cases ry <;> (rcases hm with h | h <;> cases h)
    | ok a =>
      cases ry with
      | err => cases hm
      | diverge => cases hm
      | ok b => exact ⟨a, b, hrx, hry, hm⟩
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨.ok a, ha, .ok b, hb, hc⟩

/-- Lifting `.ok` via `Outcomes.ofExcept` gives `Outcomes.pure`. -/
@[simp] theorem ofExcept_ok {α : Type} (a : α) :
    Outcomes.ofExcept (.ok a : Except Unit α) = Outcomes.pure a := rfl

/-- Lifting `.error ()` via `Outcomes.ofExcept` gives `Outcomes.err`. -/
@[simp] theorem ofExcept_error {α : Type} :
    Outcomes.ofExcept (.error () : Except Unit α) = Outcomes.err := rfl

/-! ## Combinator algebra -/

/-- Mapping a pure function over `Outcomes.pure` applies the function directly. -/
theorem map_pure (f : α → β) (a : α) :
    (Outcomes.pure a).map f = Outcomes.pure (f a) := by
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.ok a, rfl, rfl⟩

/-- Mapping a function over `Outcomes.err` leaves `.err` unchanged. -/
theorem map_err (f : α → β) :
    (Outcomes.err : Outcomes α).map f = Outcomes.err := by
  ext r
  simp only [Outcomes.map, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.err, rfl, rfl⟩

/-- Mapping a function over `Outcomes.diverge` leaves `.diverge` unchanged. -/
theorem map_diverge (f : α → β) :
    (Outcomes.diverge : Outcomes α).map f = Outcomes.diverge := by
  ext r
  simp only [Outcomes.map, Outcomes.diverge, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.diverge, rfl, rfl⟩

/-- Mapping over `Outcomes.bind` distributes into the continuation. -/
theorem map_bind (ox : Outcomes α) (f : α → Outcomes β) (g : β → γ) :
    (ox.bind f).map g = ox.bind fun a => (f a).map g := by
  ext r
  constructor
  · rintro ⟨r₀, ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hr₀⟩, rfl⟩
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · exact Or.inr (Or.inr ⟨a, ha, r₀, hr₀, rfl⟩)
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, r₀, hr₀, rfl⟩)
    · exact ⟨.err, Or.inl ⟨rfl, herr⟩, rfl⟩
    · exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hdiv⟩), rfl⟩
    · exact ⟨r₀, Or.inr (Or.inr ⟨a, ha, hr₀⟩), rfl⟩

/-- Binding after `Outcomes.map` composes the mapped function into the continuation. -/
theorem bind_map (ox : Outcomes α) (f : α → β) (g : β → Outcomes γ) :
    (ox.map f).bind g = ox.bind fun a => g (f a) := by
  ext r
  constructor
  · rintro (⟨rfl, x, hx, hxe⟩ | ⟨rfl, x, hx, hxd⟩ | ⟨b, ⟨x, hx, hxb⟩, hr⟩)
    · cases x with
      | err => exact Or.inl ⟨rfl, hx⟩
      | ok _ => cases hxe
      | diverge => cases hxe
    · cases x with
      | diverge => exact Or.inr (Or.inl ⟨rfl, hx⟩)
      | ok _ => cases hxd
      | err => cases hxd
    · cases x with
      | err => cases hxb
      | diverge => cases hxb
      | ok a =>
        simp only [Outcome.map, Outcome.ok.injEq] at hxb
        subst hxb
        exact Or.inr (Or.inr ⟨a, hx, hr⟩)
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, .err, herr, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, .diverge, hdiv, rfl⟩)
    · exact Or.inr (Or.inr ⟨f a, ⟨.ok a, ha, rfl⟩, hr⟩)

/-- `Outcomes.bind` is associative. -/
theorem bind_assoc (ox : Outcomes α) (f : α → Outcomes β) (g : β → Outcomes γ) :
    (ox.bind f).bind g = ox.bind fun a => (f a).bind g := by
  ext r
  constructor
  · rintro (⟨rfl, ⟨_, herr⟩ | ⟨hbad, _⟩ | ⟨a, ha, herr⟩⟩ |
            ⟨rfl, ⟨hbad, _⟩ | ⟨_, hdiv⟩ | ⟨a, ha, hdiv⟩⟩ |
            ⟨b, ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨a, ha, hb⟩, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · cases hbad
    · exact Or.inr (Or.inr ⟨a, ha, Or.inl ⟨rfl, herr⟩⟩)
    · cases hbad
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · exact Or.inr (Or.inr ⟨a, ha, Or.inr (Or.inl ⟨rfl, hdiv⟩)⟩)
    · cases hbad
    · cases hbad
    · exact Or.inr (Or.inr ⟨a, ha, Or.inr (Or.inr ⟨b, hb, hr⟩)⟩)
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩⟩)
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, herr⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, hdiv⟩)⟩)
    · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨a, ha, herr⟩)⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨a, ha, hdiv⟩)⟩)
    · exact Or.inr (Or.inr ⟨b, Or.inr (Or.inr ⟨a, ha, hb⟩), hr⟩)

/-- Binding after `Outcomes.pure` evaluates the continuation directly. -/
theorem bind_pure (a : α) (f : α → Outcomes β) :
    (Outcomes.pure a).bind f = f a := by
  ext r
  constructor
  · rintro (⟨_, herr⟩ | ⟨_, hdiv⟩ | ⟨a', ha', hr⟩)
    · simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at herr
    · simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at hdiv
    · simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at ha'
      subst ha'; exact hr
  · intro hr
    exact Or.inr (Or.inr ⟨a, rfl, hr⟩)

/-- Binding after `Outcomes.err` yields `Outcomes.err`. -/
theorem bind_err (f : α → Outcomes β) :
    (Outcomes.err : Outcomes α).bind f = Outcomes.err := by
  ext r
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, hdiv⟩ | ⟨a, ha, _⟩)
    · rfl
    · simp only [Outcomes.err, Set.mem_singleton_iff, reduceCtorEq] at hdiv
    · simp only [Outcomes.err, Set.mem_singleton_iff, reduceCtorEq] at ha
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- Binding after `Outcomes.diverge` yields `Outcomes.diverge`. -/
theorem bind_diverge (f : α → Outcomes β) :
    (Outcomes.diverge : Outcomes α).bind f = Outcomes.diverge := by
  ext r
  constructor
  · rintro (⟨_, herr⟩ | ⟨rfl, _⟩ | ⟨a, ha, _⟩)
    · simp only [Outcomes.diverge, Set.mem_singleton_iff, reduceCtorEq] at herr
    · rfl
    · simp only [Outcomes.diverge, Set.mem_singleton_iff, reduceCtorEq] at ha
  · rintro rfl
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- `Outcomes.map` distributes over `Outcomes.both`. -/
theorem map_both (ox : Outcomes α) (oy : Outcomes β)
    (g : α → β → Outcomes γ) (f : γ → δ) :
    (Outcomes.both ox oy g).map f = Outcomes.both ox oy fun a b => (g a b).map f := by
  ext r
  constructor
  · rintro ⟨r₀, ⟨rx, hrx, ry, hry, hm⟩, rfl⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> first
      | (rw [hm]; rfl)
      | (rcases hm with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
      | exact ⟨r₀, hm, rfl⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | err =>
      cases ry with
      | diverge =>
        rcases hm with rfl | rfl
        · exact ⟨.err, ⟨.err, hrx, .diverge, hry, Or.inl rfl⟩, rfl⟩
        · exact ⟨.diverge, ⟨.err, hrx, .diverge, hry, Or.inr rfl⟩, rfl⟩
      | err => rw [hm]; exact ⟨.err, ⟨.err, hrx, .err, hry, rfl⟩, rfl⟩
      | ok b => rw [hm]; exact ⟨.err, ⟨.err, hrx, .ok b, hry, rfl⟩, rfl⟩
    | diverge =>
      cases ry with
      | err =>
        rcases hm with rfl | rfl
        · exact ⟨.err, ⟨.diverge, hrx, .err, hry, Or.inl rfl⟩, rfl⟩
        · exact ⟨.diverge, ⟨.diverge, hrx, .err, hry, Or.inr rfl⟩, rfl⟩
      | ok b => rw [hm]; exact ⟨.diverge, ⟨.diverge, hrx, .ok b, hry, rfl⟩, rfl⟩
      | diverge => rw [hm]; exact ⟨.diverge, ⟨.diverge, hrx, .diverge, hry, rfl⟩, rfl⟩
    | ok a =>
      cases ry with
      | err => rw [hm]; exact ⟨.err, ⟨.ok a, hrx, .err, hry, rfl⟩, rfl⟩
      | diverge => rw [hm]; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hry, rfl⟩, rfl⟩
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
    | err =>
      cases ry with
      | err =>
        cases rz with
        | err => subst h1; exact ⟨.err, hry, .err, ⟨.err, hrx, .err, hrz, rfl⟩, h2⟩
        | diverge =>
          rcases h1 with rfl | rfl
          · exact ⟨.err, hry, .err, ⟨.err, hrx, .diverge, hrz, Or.inl rfl⟩, h2⟩
          · exact ⟨.err, hry, .diverge, ⟨.err, hrx, .diverge, hrz, Or.inr rfl⟩, h2⟩
        | ok c => subst h1; exact ⟨.err, hry, .err, ⟨.err, hrx, .ok c, hrz, rfl⟩, h2⟩
      | diverge =>
        cases rz with
        | err =>
          rcases h1 with rfl | rfl
          · exact ⟨.diverge, hry, .err, ⟨.err, hrx, .err, hrz, rfl⟩, Or.inl h2⟩
          · exact ⟨.diverge, hry, .err, ⟨.err, hrx, .err, hrz, rfl⟩, h2⟩
        | diverge =>
          subst h1
          rcases h2 with rfl | rfl
          · exact ⟨.diverge, hry, .err, ⟨.err, hrx, .diverge, hrz, Or.inl rfl⟩, Or.inl rfl⟩
          · exact ⟨.diverge, hry, .diverge, ⟨.err, hrx, .diverge, hrz, Or.inr rfl⟩, rfl⟩
        | ok c =>
          subst h1
          exact ⟨.diverge, hry, .err, ⟨.err, hrx, .ok c, hrz, rfl⟩, h2⟩
      | ok b =>
        cases rz with
        | err => subst h1; exact ⟨.ok b, hry, .err, ⟨.err, hrx, .err, hrz, rfl⟩, h2⟩
        | diverge =>
          subst h1
          exact ⟨.ok b, hry, r, ⟨.err, hrx, .diverge, hrz, h2⟩, by rcases h2 with rfl | rfl <;> rfl⟩
        | ok c =>
          change ryz = .ok (g₂ b c) at h1; subst h1
          exact ⟨.ok b, hry, .err, ⟨.err, hrx, .ok c, hrz, rfl⟩, h2⟩
    | diverge =>
      cases ry with
      | err =>
        cases rz with
        | err => subst h1; exact ⟨.err, hry, .diverge, ⟨.diverge, hrx, .err, hrz, Or.inr rfl⟩, h2⟩
        | diverge =>
          rcases h1 with rfl | rfl
          · exact ⟨.err, hry, .diverge, ⟨.diverge, hrx, .diverge, hrz, rfl⟩, h2⟩
          · exact ⟨.err, hry, .diverge, ⟨.diverge, hrx, .diverge, hrz, rfl⟩, Or.inr h2⟩
        | ok c => subst h1; exact ⟨.err, hry, .diverge, ⟨.diverge, hrx, .ok c, hrz, rfl⟩, h2⟩
      | diverge =>
        cases rz with
        | err =>
          rcases h1 with rfl | rfl
          · exact ⟨.diverge, hry, .err, ⟨.diverge, hrx, .err, hrz, Or.inl rfl⟩, h2⟩
          · exact ⟨.diverge, hry, .diverge, ⟨.diverge, hrx, .err, hrz, Or.inr rfl⟩, h2⟩
        | ok c => subst h1; exact ⟨.diverge, hry, .diverge, ⟨.diverge, hrx, .ok c, hrz, rfl⟩, h2⟩
        | diverge => subst h1; exact ⟨.diverge, hry, .diverge, ⟨.diverge, hrx, .diverge, hrz, rfl⟩, h2⟩
      | ok b =>
        cases rz with
        | err =>
          subst h1
          exact ⟨.ok b, hry, r, ⟨.diverge, hrx, .err, hrz, h2⟩, by rcases h2 with rfl | rfl <;> rfl⟩
        | ok c =>
          change ryz = .ok (g₂ b c) at h1; subst h1
          exact ⟨.ok b, hry, .diverge, ⟨.diverge, hrx, .ok c, hrz, rfl⟩, h2⟩
        | diverge =>
          subst h1
          exact ⟨.ok b, hry, .diverge, ⟨.diverge, hrx, .diverge, hrz, rfl⟩, h2⟩
    | ok a =>
      cases ry with
      | err =>
        cases rz with
        | err => subst h1; exact ⟨.err, hry, .err, ⟨.ok a, hrx, .err, hrz, rfl⟩, h2⟩
        | diverge =>
          rcases h1 with rfl | rfl
          · exact ⟨.err, hry, .diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, Or.inl h2⟩
          · exact ⟨.err, hry, .diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, Or.inr h2⟩
        | ok c => subst h1; exact ⟨.err, hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, h2⟩
      | diverge =>
        cases rz with
        | err =>
          rcases h1 with rfl | rfl
          · exact ⟨.diverge, hry, .err, ⟨.ok a, hrx, .err, hrz, rfl⟩, Or.inl h2⟩
          · exact ⟨.diverge, hry, .err, ⟨.ok a, hrx, .err, hrz, rfl⟩, Or.inr h2⟩
        | diverge => subst h1; exact ⟨.diverge, hry, .diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, h2⟩
        | ok c => subst h1; exact ⟨.diverge, hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, h2⟩
      | ok b =>
        cases rz with
        | err => subst h1; exact ⟨.ok b, hry, .err, ⟨.ok a, hrx, .err, hrz, rfl⟩, h2⟩
        | diverge => subst h1; exact ⟨.ok b, hry, .diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, h2⟩
        | ok c =>
          change ryz = .ok (g₂ b c) at h1; subst h1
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
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hr⟩)
    · exact ⟨.err, herr, rfl⟩
    · exact ⟨.diverge, hdiv, rfl⟩
    · exact ⟨.ok a, ha, hr⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | err => exact Or.inl ⟨rfl, hx⟩
    | diverge => exact Or.inr (Or.inl ⟨rfl, hx⟩)
    | ok a => exact Or.inr (Or.inr ⟨a, hx, rfl⟩)

/-- Binding each successful outcome to itself leaves the outcome set unchanged. -/
theorem bind_eq_self {ox : Outcomes α} {f : α → Outcomes α}
    (h : ∀ a, .ok a ∈ ox → f a = Outcomes.pure a) : ox.bind f = ox := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hr⟩)
    · exact herr
    · exact hdiv
    · rw [h a ha, Outcomes.pure, Set.mem_singleton_iff] at hr
      rw [hr]; exact ha
  · intro hr
    cases r with
    | err => exact Or.inl ⟨rfl, hr⟩
    | diverge => exact Or.inr (Or.inl ⟨rfl, hr⟩)
    | ok a => exact Or.inr (Or.inr ⟨a, hr, by rw [h a hr]; rfl⟩)

/-- Binding a nonempty outcome set that neither fails nor diverges to a constant
continuation gives the continuation. -/
theorem bind_const {ox : Outcomes α} {oy : Outcomes β} (hox : ox.Nonempty)
    (hne : .err ∉ ox) (hnd : .diverge ∉ ox) : ox.bind (fun _ => oy) = oy := by
  obtain ⟨r, hr⟩ := hox
  ext r'
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨_, _, hr'⟩)
    · exact absurd herr hne
    · exact absurd hdiv hnd
    · exact hr'
  · intro hr'
    cases r with
    | err => exact absurd hr hne
    | diverge => exact absurd hr hnd
    | ok a => exact Or.inr (Or.inr ⟨a, hr, hr'⟩)

/-- `Outcomes.both` with a single successful right operand binds the left one. -/
theorem both_pure_right (ox : Outcomes α) (b : β) (g : α → β → Outcomes γ) :
    Outcomes.both ox (Outcomes.pure b) g = ox.bind fun a => g a b := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    rw [Outcomes.pure, Set.mem_singleton_iff] at hry
    subst hry
    cases rx with
    | err => exact Or.inl ⟨hm, hrx⟩
    | diverge => exact Or.inr (Or.inl ⟨hm, hrx⟩)
    | ok a => exact Or.inr (Or.inr ⟨a, hrx, hm⟩)
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hr⟩)
    · exact ⟨.err, herr, .ok b, rfl, rfl⟩
    · exact ⟨.diverge, hdiv, .ok b, rfl, rfl⟩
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
    | err =>
      cases ry with
      | diverge => rcases hm with rfl | rfl <;> assumption
      | err => cases hm; exact hrx
      | ok _ => cases hm; exact hrx
    | diverge =>
      cases ry with
      | err => rcases hm with rfl | rfl <;> assumption
      | diverge => cases hm; exact hrx
      | ok _ => cases hm; exact hrx
    | ok x =>
      cases ry with
      | err => cases hm; exact hry
      | diverge => cases hm; exact hry
      | ok y =>
        change r = .ok (f x y) at hm
        subst hm
        rcases hsel x y with h | h <;> rw [h] <;> assumption
  · intro hr
    cases r with
    | err => exact ⟨.err, hr, .err, hr, rfl⟩
    | diverge => exact ⟨.diverge, hr, .diverge, hr, rfl⟩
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
theorem map_singleton {α β : Type} (x : Outcome α) (f : α → β) :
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
  · rintro (⟨rfl, rx, hrx, ry, hry, hm⟩ | ⟨rfl, rx, hrx, ry, hry, hm⟩ | ⟨c, ⟨rx, hrx, ry, hry, hm⟩, hr⟩)
    · refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | rfl | exact Or.inl rfl | cases hm | exact Or.inl ⟨rfl, hm⟩
    · refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | rfl | exact Or.inr rfl | cases hm | exact Or.inr (Or.inl ⟨rfl, hm⟩)
    · refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first
        | (rcases hm with h' | h' <;> cases h')
        | exact Or.inr (Or.inr ⟨c, hm, hr⟩)
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | err =>
      cases ry with
      | diverge =>
        rcases hm with rfl | rfl
        · exact Or.inl ⟨rfl, .err, hrx, .diverge, hry, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .err, hrx, .diverge, hry, Or.inr rfl⟩)
      | err => subst hm; exact Or.inl ⟨rfl, .err, hrx, .err, hry, rfl⟩
      | ok b => subst hm; exact Or.inl ⟨rfl, .err, hrx, .ok b, hry, rfl⟩
    | diverge =>
      cases ry with
      | err =>
        rcases hm with rfl | rfl
        · exact Or.inl ⟨rfl, .diverge, hrx, .err, hry, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .diverge, hrx, .err, hry, Or.inr rfl⟩)
      | ok b => subst hm; exact Or.inr (Or.inl ⟨rfl, .diverge, hrx, .ok b, hry, rfl⟩)
      | diverge => subst hm; exact Or.inr (Or.inl ⟨rfl, .diverge, hrx, .diverge, hry, rfl⟩)
    | ok a =>
      cases ry with
      | err => subst hm; exact Or.inl ⟨rfl, .ok a, hrx, .err, hry, rfl⟩
      | diverge => subst hm; exact Or.inr (Or.inl ⟨rfl, .ok a, hrx, .diverge, hry, rfl⟩)
      | ok b =>
        rcases hm with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨c, hc, hr⟩
        · exact Or.inl ⟨rfl, .ok a, hrx, .ok b, hry, herr⟩
        · exact Or.inr (Or.inl ⟨rfl, .ok a, hrx, .ok b, hry, hdiv⟩)
        · exact Or.inr (Or.inr ⟨c, ⟨.ok a, hrx, .ok b, hry, hc⟩, hr⟩)

/-- Binding a nonempty set to a total continuation gives a nonempty set. -/
theorem bind_nonempty {α β : Type} {ox : Outcomes α} {f : α → Outcomes β} (hox : ox.Nonempty)
    (hf : ∀ a, (f a).Nonempty) : (ox.bind f).Nonempty := by
  obtain ⟨rx, hrx⟩ := hox
  cases rx with
  | err => exact ⟨_, Or.inl ⟨rfl, hrx⟩⟩
  | diverge => exact ⟨_, Or.inr (Or.inl ⟨rfl, hrx⟩)⟩
  | ok a => obtain ⟨r, hr⟩ := hf a; exact ⟨r, Or.inr (Or.inr ⟨a, hrx, hr⟩)⟩

/-- Pairing two nonempty sets by a total combiner gives a nonempty set. -/
theorem both_nonempty {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β} {g : α → β → Outcomes γ}
    (hox : ox.Nonempty) (hoy : oy.Nonempty) (hg : ∀ a b, (g a b).Nonempty) :
    (Outcomes.both ox oy g).Nonempty := by
  obtain ⟨rx, hrx⟩ := hox
  obtain ⟨ry, hry⟩ := hoy
  cases rx with
  | err => exact ⟨.err, .err, hrx, ry, hry, by cases ry <;> first | rfl | exact Or.inl rfl⟩
  | diverge =>
    cases ry with
    | err => exact ⟨.err, .diverge, hrx, .err, hry, Or.inl rfl⟩
    | ok b => exact ⟨.diverge, .diverge, hrx, .ok b, hry, rfl⟩
    | diverge => exact ⟨.diverge, .diverge, hrx, .diverge, hry, rfl⟩
  | ok a =>
    cases ry with
    | err => exact ⟨.err, .ok a, hrx, .err, hry, rfl⟩
    | diverge => exact ⟨.diverge, .ok a, hrx, .diverge, hry, rfl⟩
    | ok b => obtain ⟨r, hr⟩ := hg a b; exact ⟨r, .ok a, hrx, .ok b, hry, hr⟩

/-- Pairing two bound outcome sets is pairing the sets and then the two
continuations, when `oy` is nonempty, both continuations are total, and neither
side raises `.err`/`.diverge` while the other side's continuation raises the
opposite non-normal outcome. -/
theorem both_bind_bind {α β α' β' γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {f : α → Outcomes α'} {g : β → Outcomes β'} (k : α' → β' → Outcomes γ)
    (hf : ∀ a, (f a).Nonempty) (hg : ∀ b, (g b).Nonempty)
    (hxd : .diverge ∈ ox → ∀ b, .ok b ∈ oy → .err ∉ g b)
    (hxe : .err ∈ ox → ∀ b, .ok b ∈ oy → .diverge ∉ g b)
    (hyd : .diverge ∈ oy → ∀ a, .ok a ∈ ox → .err ∉ f a)
    (hye : .err ∈ oy → ∀ a, .ok a ∈ ox → .diverge ∉ f a) :
    Outcomes.both (ox.bind f) (oy.bind g) k =
      Outcomes.both ox oy fun a b => Outcomes.both (f a) (g b) k := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    rcases hrx with ⟨rfl, hex⟩ | ⟨rfl, hdx⟩ | ⟨a, ha, hfa⟩
    · rcases hry with ⟨rfl, hey⟩ | ⟨rfl, hdy⟩ | ⟨b, hb, hgb⟩
      · exact ⟨.err, hex, .err, hey, hm⟩
      · exact ⟨.err, hex, .diverge, hdy, hm⟩
      · cases ry with
        | diverge => exact absurd hgb (hxe hex b hb)
        | err => exact ⟨.err, hex, .ok b, hb, hm⟩
        | ok _ => exact ⟨.err, hex, .ok b, hb, hm⟩
    · rcases hry with ⟨rfl, hey⟩ | ⟨rfl, hdy⟩ | ⟨b, hb, hgb⟩
      · exact ⟨.diverge, hdx, .err, hey, hm⟩
      · exact ⟨.diverge, hdx, .diverge, hdy, hm⟩
      · cases ry with
        | err => exact absurd hgb (hxd hdx b hb)
        | ok _ => exact ⟨.diverge, hdx, .ok b, hb, hm⟩
        | diverge => exact ⟨.diverge, hdx, .ok b, hb, hm⟩
    · rcases hry with ⟨rfl, hey⟩ | ⟨rfl, hdy⟩ | ⟨b, hb, hgb⟩
      · cases rx with
        | diverge => exact absurd hfa (hye hey a ha)
        | err => exact ⟨.ok a, ha, .err, hey, hm⟩
        | ok _ => exact ⟨.ok a, ha, .err, hey, hm⟩
      · cases rx with
        | err => exact absurd hfa (hyd hdy a ha)
        | ok _ => exact ⟨.ok a, ha, .diverge, hdy, hm⟩
        | diverge => exact ⟨.ok a, ha, .diverge, hdy, hm⟩
      · exact ⟨.ok a, ha, .ok b, hb, rx, hfa, ry, hgb, hm⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | err =>
      cases ry with
      | err => exact ⟨.err, Or.inl ⟨rfl, hrx⟩, .err, Or.inl ⟨rfl, hry⟩, hm⟩
      | diverge => exact ⟨.err, Or.inl ⟨rfl, hrx⟩, .diverge, Or.inr (Or.inl ⟨rfl, hry⟩), hm⟩
      | ok b =>
        obtain ⟨ry₀, hry₀⟩ := hg b
        have hnd : ry₀ ≠ .diverge := fun h => hxe hrx b hry (h ▸ hry₀)
        exact ⟨.err, Or.inl ⟨rfl, hrx⟩, ry₀, Or.inr (Or.inr ⟨b, hry, hry₀⟩), by
          cases ry₀ with
          | diverge => exact absurd rfl hnd
          | err => exact hm
          | ok _ => exact hm⟩
    | diverge =>
      cases ry with
      | err =>
        exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hrx⟩), .err, Or.inl ⟨rfl, hry⟩, hm⟩
      | diverge =>
        exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hrx⟩), .diverge, Or.inr (Or.inl ⟨rfl, hry⟩), hm⟩
      | ok b =>
        obtain ⟨ry₀, hry₀⟩ := hg b
        have hnoterr : ry₀ ≠ .err := fun h => hxd hrx b hry (h ▸ hry₀)
        exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hrx⟩), ry₀, Or.inr (Or.inr ⟨b, hry, hry₀⟩), by
          cases ry₀ with
          | err => exact absurd rfl hnoterr
          | ok _ => exact hm
          | diverge => exact hm⟩
    | ok a =>
      cases ry with
      | err =>
        obtain ⟨rx₀, hrx₀⟩ := hf a
        have hnd : rx₀ ≠ .diverge := fun h => hye hry a hrx (h ▸ hrx₀)
        exact ⟨rx₀, Or.inr (Or.inr ⟨a, hrx, hrx₀⟩), .err, Or.inl ⟨rfl, hry⟩, by
          cases rx₀ with
          | diverge => exact absurd rfl hnd
          | err => exact hm
          | ok _ => exact hm⟩
      | diverge =>
        obtain ⟨rx₀, hrx₀⟩ := hf a
        have hnoterr : rx₀ ≠ .err := fun h => hyd hry a hrx (h ▸ hrx₀)
        exact ⟨rx₀, Or.inr (Or.inr ⟨a, hrx, hrx₀⟩), .diverge, Or.inr (Or.inl ⟨rfl, hry⟩), by
          cases rx₀ with
          | err => exact absurd rfl hnoterr
          | ok _ => exact hm
          | diverge => exact hm⟩
      | ok b =>
        obtain ⟨rx', hrx', ry', hry', hm'⟩ := hm
        exact ⟨rx', Or.inr (Or.inr ⟨a, hrx, hrx'⟩), ry', Or.inr (Or.inr ⟨b, hry, hry'⟩), hm'⟩

/-- Pairing two outcome sets that are nonempty, cannot fail, and cannot diverge
by a constant combiner gives the constant. -/
theorem both_const {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β} (oz : Outcomes γ)
    (hox : ox.Nonempty) (hoy : oy.Nonempty)
    (hx : .err ∉ ox) (hxd : .diverge ∉ ox) (hy : .err ∉ oy) (hyd : .diverge ∉ oy) :
    Outcomes.both ox oy (fun _ _ => oz) = oz := by
  have h := Outcomes.both_bind_bind (ox := ox) (f := fun _ => Outcomes.pure ())
    (g := fun _ => Outcomes.pure ()) (fun (_ _ : Unit) => oz) (fun _ => ⟨_, rfl⟩)
    (fun _ => ⟨_, rfl⟩) (fun hd => absurd hd hxd) (fun he => absurd he hx)
    (fun hd => absurd hd hyd) (fun he => absurd he hy)
  simp only [Outcomes.bind_const hox hx hxd, Outcomes.bind_const hoy hy hyd,
    Outcomes.both_pure_left, Outcomes.bind_pure] at h
  exact h.symm

/-- `Outcomes.both` with a left operand that only fails and a terminating nonempty
right operand only fails. -/
theorem both_err_left {α β γ : Type} {oy : Outcomes β} (hoy : oy.Nonempty)
    (hnd : .diverge ∉ oy) (g : α → β → Outcomes γ) :
    Outcomes.both Outcomes.err oy g = Outcomes.err := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    rw [Outcomes.err, Set.mem_singleton_iff] at hrx
    subst hrx
    cases ry with
    | diverge => exact absurd hry hnd
    | err => exact hm
    | ok _ => exact hm
  · rintro rfl
    obtain ⟨ry, hry⟩ := hoy
    exact ⟨.err, rfl, ry, hry, by cases ry <;> first | rfl | exact Or.inl rfl⟩

/-! ## At most one outcome -/

/-- Binding an outcome set with at most one outcome to continuations with at most
one outcome gives at most one outcome. -/
theorem subsingleton_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : ox.Subsingleton) (hf : ∀ a, (f a).Subsingleton) :
    (ox.bind f).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rfl, he₁⟩ | ⟨rfl, hd₁⟩ | ⟨a₁, ha₁, h₁⟩
  · rcases hr₂ with ⟨rfl, _⟩ | ⟨rfl, hd₂⟩ | ⟨a₂, ha₂, _⟩
    · rfl
    · exact absurd (hox he₁ hd₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · exact absurd (hox he₁ ha₂) (by simp only [reduceCtorEq, not_false_eq_true])
  · rcases hr₂ with ⟨rfl, he₂⟩ | ⟨rfl, _⟩ | ⟨a₂, ha₂, _⟩
    · exact absurd (hox hd₁ he₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · rfl
    · exact absurd (hox hd₁ ha₂) (by simp only [reduceCtorEq, not_false_eq_true])
  · rcases hr₂ with ⟨rfl, he₂⟩ | ⟨rfl, hd₂⟩ | ⟨a₂, ha₂, h₂⟩
    · exact absurd (hox ha₁ he₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · exact absurd (hox ha₁ hd₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · have ha : a₁ = a₂ := Outcome.ok.inj (hox ha₁ ha₂)
      subst ha
      exact hf a₁ h₁ h₂

/-- Pairing two outcome sets with at most one outcome by combiners with at most
one outcome gives at most one outcome, provided they do not mix `.err` with
`.diverge`. -/
theorem subsingleton_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : ox.Subsingleton) (hoy : oy.Subsingleton)
    (hnoED : .err ∈ ox → .diverge ∉ oy) (hnoDE : .diverge ∈ ox → .err ∉ oy)
    (hg : ∀ a b, (g a b).Subsingleton) :
    (Outcomes.both ox oy g).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rx₁, hrx₁, ry₁, hry₁, hm₁⟩
  rcases hr₂ with ⟨rx₂, hrx₂, ry₂, hry₂, hm₂⟩
  have hx := hox hrx₁ hrx₂
  have hy := hoy hry₁ hry₂
  subst hx; subst hy
  cases rx₁ with
  | err =>
    cases ry₁ with
    | diverge => exact absurd hry₁ (hnoED hrx₁)
    | err => exact hm₁.trans hm₂.symm
    | ok _ => exact hm₁.trans hm₂.symm
  | diverge =>
    cases ry₁ with
    | err => exact absurd hry₁ (hnoDE hrx₁)
    | diverge => exact hm₁.trans hm₂.symm
    | ok _ => exact hm₁.trans hm₂.symm
  | ok a =>
    cases ry₁ with
    | err => exact hm₁.trans hm₂.symm
    | diverge => exact hm₁.trans hm₂.symm
    | ok b => exact hg a b hm₁ hm₂

/-- Pairing a bound outcome set with a nonempty one binds the pairing, provided
`ox` and `oy` do not mix `.err` with `.diverge`. -/
theorem both_bind_left {α β γ δ : Type} (ox : Outcomes α) (f : α → Outcomes β) {oy : Outcomes γ}
    (g : β → γ → Outcomes δ) (hoy : oy.Nonempty)
    (hcond₁ : .diverge ∈ ox → .err ∉ oy) (hcond₂ : .err ∈ ox → .diverge ∉ oy) :
    Outcomes.both (ox.bind f) oy g = ox.bind fun a => Outcomes.both (f a) oy g := by
  ext r
  constructor
  · rintro ⟨rx, (⟨rfl, hex⟩ | ⟨rfl, hdx⟩ | ⟨a, ha, hfa⟩), ry, hry, hm⟩
    · cases ry with
      | diverge => exact absurd hry (hcond₂ hex)
      | err => exact Or.inl ⟨hm, hex⟩
      | ok _ => exact Or.inl ⟨hm, hex⟩
    · cases ry with
      | err => exact absurd hry (hcond₁ hdx)
      | ok _ => exact Or.inr (Or.inl ⟨hm, hdx⟩)
      | diverge => exact Or.inr (Or.inl ⟨hm, hdx⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rx, hfa, ry, hry, hm⟩)
  · rintro (⟨rfl, hex⟩ | ⟨rfl, hdx⟩ | ⟨a, ha, rx, hfa, ry, hry, hm⟩)
    · obtain ⟨ry, hry⟩ := hoy
      have hnd : ry ≠ .diverge := fun h => hcond₂ hex (h ▸ hry)
      exact ⟨.err, Or.inl ⟨rfl, hex⟩, ry, hry, by
        cases ry with
        | diverge => exact absurd rfl hnd
        | err => rfl
        | ok _ => rfl⟩
    · obtain ⟨ry, hry⟩ := hoy
      have hne : ry ≠ .err := fun h => hcond₁ hdx (h ▸ hry)
      exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hdx⟩), ry, hry, by
        cases ry with
        | err => exact absurd rfl hne
        | ok _ => rfl
        | diverge => rfl⟩
    · exact ⟨rx, Or.inr (Or.inr ⟨a, ha, hfa⟩), ry, hry, hm⟩

/-- Pairing a nonempty outcome set with a bound one binds the pairing, provided
`oy` and `ox` do not mix `.err` with `.diverge`. -/
theorem both_bind_right {α β γ δ : Type} {ox : Outcomes α} (oy : Outcomes β) (f : β → Outcomes γ)
    (g : α → γ → Outcomes δ) (hox : ox.Nonempty)
    (hcond₁ : .diverge ∈ oy → .err ∉ ox) (hcond₂ : .err ∈ oy → .diverge ∉ ox) :
    Outcomes.both ox (oy.bind f) g = oy.bind fun b => Outcomes.both ox (f b) g := by
  rw [both_comm, both_bind_left _ _ _ hox hcond₁ hcond₂]
  congr 1; funext b
  rw [both_comm]

/-- Mapping depends on the function only at successful outcomes. -/
theorem map_congr_mem {α β : Type} {ox : Outcomes α} {f₁ f₂ : α → β}
    (h : ∀ a, .ok a ∈ ox → f₁ a = f₂ a) : ox.map f₁ = ox.map f₂ := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | err => exact ⟨.err, hx, rfl⟩
    | diverge => exact ⟨.diverge, hx, rfl⟩
    | ok a => exact ⟨.ok a, hx, congrArg Outcome.ok (h a hx)⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | err => exact ⟨.err, hx, rfl⟩
    | diverge => exact ⟨.diverge, hx, rfl⟩
    | ok a => exact ⟨.ok a, hx, congrArg Outcome.ok (h a hx).symm⟩

/-- Binding depends on the continuation only at successful outcomes. -/
theorem bind_congr_mem {α β : Type} {ox : Outcomes α} {f₁ f₂ : α → Outcomes β}
    (h : ∀ a, .ok a ∈ ox → f₁ a = f₂ a) : ox.bind f₁ = ox.bind f₂ := by
  ext r
  constructor
  · rintro (⟨rfl, he⟩ | ⟨rfl, hd⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, he⟩
    · exact Or.inr (Or.inl ⟨rfl, hd⟩)
    · exact Or.inr (Or.inr ⟨a, ha, h a ha ▸ hr⟩)
  · rintro (⟨rfl, he⟩ | ⟨rfl, hd⟩ | ⟨a, ha, hr⟩)
    · exact Or.inl ⟨rfl, he⟩
    · exact Or.inr (Or.inl ⟨rfl, hd⟩)
    · exact Or.inr (Or.inr ⟨a, ha, (h a ha).symm ▸ hr⟩)

/-- Pairing depends on the combiner only at pairs of successful outcomes. -/
theorem both_congr_mem {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g₁ g₂ : α → β → Outcomes γ} (h : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → g₁ a b = g₂ a b) :
    Outcomes.both ox oy g₁ = Outcomes.both ox oy g₂ := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx with
    | err => cases ry <;> exact hm
    | diverge => cases ry <;> exact hm
    | ok a => cases ry with
      | err => exact hm
      | diverge => exact hm
      | ok b =>
        change r ∈ g₂ a b
        exact h a b hrx hry ▸ hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx with
    | err => cases ry <;> exact hm
    | diverge => cases ry <;> exact hm
    | ok a => cases ry with
      | err => exact hm
      | diverge => exact hm
      | ok b =>
        change r ∈ g₁ a b
        exact (h a b hrx hry).symm ▸ hm

/-- Pairing with a nonempty outcome set that neither fails nor diverges is
binding both in turn. -/
theorem both_eq_bind_bind {α β γ : Type} (ox : Outcomes α) {oy : Outcomes β}
    (g : α → β → Outcomes γ) (hoy : oy.Nonempty) (hne : .err ∉ oy) (hnd : .diverge ∉ oy) :
    Outcomes.both ox oy g = ox.bind fun a => oy.bind (g a) := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases ry with
    | err => exact absurd hry hne
    | diverge => exact absurd hry hnd
    | ok b =>
      cases rx with
      | err => exact Or.inl ⟨hm, hrx⟩
      | diverge => exact Or.inr (Or.inl ⟨hm, hrx⟩)
      | ok a => exact Or.inr (Or.inr ⟨a, hrx, Or.inr (Or.inr ⟨b, hry, hm⟩)⟩)
  · rintro (⟨rfl, hex⟩ | ⟨rfl, hdx⟩ | ⟨a, ha, (⟨rfl, hey⟩ | ⟨rfl, hdy⟩ | ⟨b, hb, hr⟩)⟩)
    · obtain ⟨ry, hry⟩ := hoy
      exact ⟨.err, hex, ry, hry, by cases ry <;> first | rfl | exact Or.inl rfl⟩
    · obtain ⟨ry, hry⟩ := hoy
      have hne' : ry ≠ .err := fun h => hne (h ▸ hry)
      exact ⟨.diverge, hdx, ry, hry, by
        cases ry with
        | err => exact absurd rfl hne'
        | ok _ => rfl
        | diverge => rfl⟩
    · exact absurd hey hne
    · exact absurd hdy hnd
    · exact ⟨.ok a, ha, .ok b, hb, hr⟩

end Outcomes

/-- A total, subsingleton outcome set is a singleton `{r}`. -/
theorem outcomes_eq_singleton_of_nonempty_subsingleton {α : Type} {o : Outcomes α}
    (hne : o.Nonempty) (hsub : o.Subsingleton) :
    ∃ r : Outcome α, o = {r} := by
  obtain ⟨r, hr⟩ := hne
  refine ⟨r, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hx => hsub hx hr, fun hx => hx ▸ hr⟩

/-- Extract a deterministic function `f` from a total, subsingleton family of
three-valued outcomes. -/
theorem exists_det_of_nonempty_subsingleton {α : Type} {p : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p x).Nonempty) (hsub : ∀ x, (p x).Subsingleton) :
    ∃ f : α → Outcome (Option Bool), ∀ x, p x = {f x} :=
  Classical.axiomOfChoice fun x =>
    outcomes_eq_singleton_of_nonempty_subsingleton (hne x) (hsub x)

end Sqlemma
