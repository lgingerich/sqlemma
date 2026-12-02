module

public import Sqlemma.Core.Outcomes

/-!
# The algebra of bag combinators

Facts about `evalBagMap` and `evalBagFilter` (`Core/Semantics.lean`), the lifts of
a per-row evaluation to a bag, and about the list combinators `evalListMap` and
`evalListFilter` they are defined from (`SPEC.md` §6):

* the outcome set does not depend on the list a bag is presented as
  (`evalBagMap_ofList`, `evalBagFilter_ofList`), so each bag fact is proved on a
  list and transported;
* totality, and `Outcomes.Rel g` lifted through both combinators
  (`Outcomes.Rel.evalBagMap`, `Outcomes.Rel.evalBagFilter`);
* which rows a result holds and when it can fail (`mem_of_ok_mem_evalBagFilter`,
  `error_not_mem_evalBagMap`, ...);
* identities: a pure map, a mapped bag, a conjunction, a sum of bags
  (`evalBagMap_pure`, `evalBagFilter_map`, `evalBagFilter_and`, `evalBagFilter_add`);
* a deterministic (singleton) predicate or function as `Multiset.filter` or
  `Multiset.map` unless it fails (`evalBagFilter_singleton`, `evalBagMap_singleton`).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Independence of the list presentation -/

private theorem outcomes_both_nested_swap {α β γ : Type} (ox : Outcomes α) (oy : Outcomes β)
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

private theorem evalListMap_cons_bag {α β : Type} (x : α) (xs : List α) (f : α → Outcomes β) :
    (evalListMap (x :: xs) f).map Multiset.ofList =
      Outcomes.both (f x) ((evalListMap xs f).map Multiset.ofList)
        (fun y b => Outcomes.pure (y ::ₘ b)) := by
  simp only [evalListMap]
  rw [Outcomes.map_both, Outcomes.both_map_right]
  congr 1; funext y ys
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.ok (y :: ys), rfl, rfl⟩

private theorem evalListMap_perm {α β : Type} {f : α → Outcomes β} {xs ys : List α}
    (h : xs.Perm ys) :
    (evalListMap xs f).map Multiset.ofList = (evalListMap ys f).map Multiset.ofList := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    rw [evalListMap_cons_bag, evalListMap_cons_bag, ih]
  | swap x y l =>
    rw [evalListMap_cons_bag, evalListMap_cons_bag, evalListMap_cons_bag, evalListMap_cons_bag]
    exact outcomes_both_nested_swap _ _ _ _ _ fun a b c => Multiset.cons_swap a b c
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a bag presented as a list, `evalBagMap` coincides with `evalListMap` read as a bag. -/
theorem evalBagMap_ofList {α β : Type} (xs : List α) (f : α → Outcomes β) :
    evalBagMap (xs : Multiset α) f = (evalListMap xs f).map Multiset.ofList := by
  ext r
  constructor
  · rintro ⟨ys, hys, hr⟩
    rw [evalListMap_perm (Multiset.coe_eq_coe.mp hys)] at hr
    exact hr
  · intro hr
    exact ⟨xs, rfl, hr⟩

private theorem evalListFilter_cons_bag {α : Type} (x : α) (xs : List α)
    (p : α → Outcomes (Option Bool)) :
    (evalListFilter (x :: xs) p).map Multiset.ofList =
      Outcomes.both (p x) ((evalListFilter xs p).map Multiset.ofList)
        (fun v b => Outcomes.pure (if v = some true then x ::ₘ b else b)) := by
  simp only [evalListFilter]
  rw [Outcomes.map_both, Outcomes.both_map_right]
  congr 1; funext v ys
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Except.map]; rfl
    · simp only [hv, ↓reduceIte, Except.map]
  · rintro rfl
    refine ⟨.ok (if v = some true then x :: ys else ys), rfl, ?_⟩
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Except.map]; rfl
    · simp only [hv, ↓reduceIte, Except.map]

private theorem evalListFilter_perm {α : Type} {p : α → Outcomes (Option Bool)} {xs ys : List α}
    (h : xs.Perm ys) :
    (evalListFilter xs p).map Multiset.ofList = (evalListFilter ys p).map Multiset.ofList := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    rw [evalListFilter_cons_bag, evalListFilter_cons_bag, ih]
  | swap x y l =>
    rw [evalListFilter_cons_bag, evalListFilter_cons_bag, evalListFilter_cons_bag,
      evalListFilter_cons_bag]
    exact outcomes_both_nested_swap _ _ _ _ _ fun a b c => by
      by_cases ha : a = some true <;> by_cases hb : b = some true <;>
        simp only [ha, hb, ↓reduceIte, Multiset.cons_swap]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a bag presented as a list, `evalBagFilter` coincides with `evalListFilter` read as a bag. -/
theorem evalBagFilter_ofList {α : Type} (xs : List α) (p : α → Outcomes (Option Bool)) :
    evalBagFilter (xs : Multiset α) p = (evalListFilter xs p).map Multiset.ofList := by
  ext r
  constructor
  · rintro ⟨ys, hys, hr⟩
    rw [evalListFilter_perm (Multiset.coe_eq_coe.mp hys)] at hr
    exact hr
  · intro hr
    exact ⟨xs, rfl, hr⟩

/-! ## Totality -/

private theorem evalListMap_nonempty {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) : ∀ xs : List α, (evalListMap xs f).Nonempty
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

private theorem evalListFilter_nonempty {α : Type} {p : α → Outcomes (Option Bool)}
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

/-- `evalBagFilter` is total whenever the row predicate is total. -/
theorem evalBagFilter_nonempty {α : Type} (b : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) : (evalBagFilter b p).Nonempty := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagFilter (xs : Multiset α) p).Nonempty
  rw [evalBagFilter_ofList]
  obtain ⟨r, hr⟩ := evalListFilter_nonempty hp xs
  exact ⟨r.map Multiset.ofList, r, hr, rfl⟩

/-! ## Relations through the bag combinators -/

namespace Outcomes.Rel

variable {α β : Type}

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

end Outcomes.Rel

/-! ## The rows of a result -/

/-- Every element that `evalListFilter` keeps comes from the input, and the
predicate can be `TRUE` on it. -/
theorem mem_of_ok_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ (xs : List α) {ys : List α}, .ok ys ∈ evalListFilter xs p →
      ∀ y ∈ ys, y ∈ xs ∧ .ok (some true) ∈ p y
  | [], ys, h, y, hy => by
    cases Outcomes.ok_mem_pure.mp h
    cases hy
  | x :: xs, ys, h, y, hy => by
    obtain ⟨v, zs, hv, hzs, h⟩ := Outcomes.ok_mem_both.mp h
    have ih := mem_of_ok_mem_evalListFilter xs hzs
    by_cases hvt : v = some true
    · subst hvt
      simp only [↓reduceIte] at h
      cases Outcomes.ok_mem_pure.mp h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨List.mem_cons_self, hv⟩
      · exact ⟨List.mem_cons_of_mem _ (ih y hy').1, (ih y hy').2⟩
    · simp only [hvt, ↓reduceIte] at h
      cases Outcomes.ok_mem_pure.mp h
      exact ⟨List.mem_cons_of_mem _ (ih y hy).1, (ih y hy).2⟩

/-- Every element that `evalBagFilter` keeps comes from the input, and the
predicate can be `TRUE` on it. -/
theorem mem_of_ok_mem_evalBagFilter {α : Type} {b b' : Multiset α}
    {p : α → Outcomes (Option Bool)} (h : .ok b' ∈ evalBagFilter b p) :
    ∀ y ∈ b', y ∈ b ∧ .ok (some true) ∈ p y := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp h
  intro y hy
  have hmem := mem_of_ok_mem_evalListFilter xs hys y (Multiset.mem_coe.mp hy)
  exact ⟨Multiset.mem_coe.mpr hmem.1, hmem.2⟩

/-- Every element that `evalListMap` returns is an outcome of the function on
some element of the input. -/
theorem exists_of_ok_mem_evalListMap {α β : Type} {f : α → Outcomes β} :
    ∀ (xs : List α) {ys : List β}, .ok ys ∈ evalListMap xs f → ∀ y ∈ ys, ∃ x ∈ xs, .ok y ∈ f x
  | [], ys, h, y, hy => by
    cases Outcomes.ok_mem_pure.mp h
    cases hy
  | x :: xs, ys, h, y, hy => by
    obtain ⟨z, zs, hz, hzs, h⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', hy''⟩ := exists_of_ok_mem_evalListMap xs hzs y hy'
      exact ⟨x', List.mem_cons_of_mem _ hx', hy''⟩

/-- Every element that `evalBagMap` returns is an outcome of the function on
some element of the input. -/
theorem exists_of_ok_mem_evalBagMap {α β : Type} {b : Multiset α} {b' : Multiset β}
    {f : α → Outcomes β} (h : .ok b' ∈ evalBagMap b f) : ∀ y ∈ b', ∃ x ∈ b, .ok y ∈ f x := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp h
  intro y hy
  obtain ⟨x, hx, hxy⟩ := exists_of_ok_mem_evalListMap xs hys y (Multiset.mem_coe.mp hy)
  exact ⟨x, Multiset.mem_coe.mpr hx, hxy⟩

/-! ## Errors -/

/-- Filtering a list by a predicate that cannot fail cannot fail. -/
theorem error_not_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, .error () ∉ p x) : ∀ xs : List α, .error () ∉ evalListFilter xs p
  | [] => Outcomes.error_not_mem_pure _
  | x :: xs =>
    Outcomes.error_not_mem_both (hp x) (error_not_mem_evalListFilter hp xs)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- Filtering a bag by a predicate that cannot fail cannot fail. -/
theorem error_not_mem_evalBagFilter {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .error () ∉ p x) :
    .error () ∉ evalBagFilter b p := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.error_not_mem_map (error_not_mem_evalListFilter hp xs) h

/-- Mapping a list by a function that cannot fail cannot fail. -/
theorem error_not_mem_evalListMap {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, .error () ∉ f x) : ∀ xs : List α, .error () ∉ evalListMap xs f
  | [] => Outcomes.error_not_mem_pure _
  | x :: xs =>
    Outcomes.error_not_mem_both (hf x) (error_not_mem_evalListMap hf xs)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- Mapping a bag by a function that cannot fail cannot fail. -/
theorem error_not_mem_evalBagMap {α β : Type} {b : Multiset α} {f : α → Outcomes β}
    (hf : ∀ x, .error () ∉ f x) : .error () ∉ evalBagMap b f := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.error_not_mem_map (error_not_mem_evalListMap hf xs) h

/-- `DISTINCT` cannot fail. -/
theorem error_not_mem_distinctOutcomes {s : Schema D} (b : Bag D s) :
    .error () ∉ distinctOutcomes b := by
  rintro ⟨_, _, h⟩
  cases h

/-- If a total predicate can error on some element of a list, `evalListFilter`
contains `.error ()`. -/
private theorem error_mem_evalListFilter_of_mem {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ {xs : List α} {x : α}, x ∈ xs → .error () ∈ p x → .error () ∈ evalListFilter xs p
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, herr => by
    simp only [evalListFilter]
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨rys, hrys⟩ := evalListFilter_nonempty hp ys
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

/-! ## Identities -/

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
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty hp₁ xs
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
          obtain ⟨rys, hrys⟩ := evalListFilter_nonempty hp₂ ys₁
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

/-- Filtering a concatenation filters both parts, evaluating the predicate on
every element of each, when the predicate is total. -/
private theorem evalListFilter_append {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) (ys : List α) :
    ∀ xs : List α, evalListFilter (xs ++ ys) p =
      Outcomes.both (evalListFilter xs p) (evalListFilter ys p) fun a b => Outcomes.pure (a ++ b)
  | [] => by
    simp only [List.nil_append, evalListFilter, Outcomes.both_pure_left]
    exact (Outcomes.bind_pure_self _).symm
  | x :: xs => by
    simp only [List.cons_append, evalListFilter, evalListFilter_append hp ys xs]
    refine (Outcomes.Rel.both_assoc_left (g := .equiv) (hp x) (evalListFilter_nonempty hp xs)
      (evalListFilter_nonempty hp ys) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
      fun v a b => ?_).symm
    simp only [Outcomes.Rel, Outcomes.bind_pure]
    by_cases hv : v = some true <;> simp only [hv, ↓reduceIte, List.cons_append]

/-- Filtering the sum of two bags filters each, when the predicate is total
(`UNION ALL` under a filter). -/
theorem evalBagFilter_add {α : Type} (b₁ b₂ : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    evalBagFilter (b₁ + b₂) p =
      Outcomes.both (evalBagFilter b₁ p) (evalBagFilter b₂ p) fun x y => Outcomes.pure (x + y) := by
  refine Quotient.inductionOn₂ b₁ b₂ fun xs ys => ?_
  change evalBagFilter ((xs : Multiset α) + (ys : Multiset α)) p =
    Outcomes.both (evalBagFilter (xs : Multiset α) p) (evalBagFilter (ys : Multiset α) p) _
  rw [Multiset.coe_add, evalBagFilter_ofList, evalBagFilter_ofList, evalBagFilter_ofList,
    evalListFilter_append hp, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext a b
  rw [Outcomes.map_pure, Multiset.coe_add]

/-! ## A deterministic predicate or function -/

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

/-- A filter whose predicate has the same single successful truth value on every
element keeps every element or none. -/
theorem evalBagFilter_const {α : Type} (b : Multiset α) (v : Option Bool) :
    evalBagFilter b (fun _ => Outcomes.pure v) =
      Outcomes.pure (if v = some true then b else 0) := by
  have h := evalBagFilter_singleton b fun _ => .ok v
  have hno : ¬ ∃ x ∈ b, (Except.ok v : Except Unit (Option Bool)) = .error () :=
    fun ⟨_, _, h⟩ => nomatch h
  simp only [hno, ↓reduceIte] at h
  refine h.trans ?_
  by_cases hv : v = some true
  · simp only [hv, isOkTrue, ↓reduceIte, Multiset.filter_true]
  · have hok : isOkTrue (.ok v) = false := by
      rcases v with _ | _ | _ <;> first | rfl | exact absurd rfl hv
    simp only [hok, hv, ↓reduceIte, Bool.false_eq_true, Multiset.filter_false]

/-- Binding after a filter whose deterministic reading never fails passes the
filtered bag on. -/
theorem evalBagFilter_bind_ne_error {α β : Type} (b : Multiset α)
    {f : α → Except Unit (Option Bool)} (hf : ∀ x, f x ≠ .error ()) (k : Multiset α → Outcomes β) :
    (evalBagFilter b fun x => {f x}).bind k = k (b.filter fun x => isOkTrue (f x) = true) := by
  have hno : ¬ ∃ x ∈ b, f x = .error () := fun ⟨x, _, h⟩ => hf x h
  simp only [evalBagFilter_singleton, hno, ↓reduceIte, Outcomes.bind_pure]

/-- Filtering a bag `b` by a deterministic `fc` and then by a deterministic `fe`
of each element's `side`, where `fe` never fails, is filtering by `fc` the bag
`b'` of the elements `fe` keeps, unless `fc` fails on an element of `b`. This is
a filter pushed below the side of a join it reads. -/
theorem evalBagFilter_bind_filter {α σ : Type} (b b' : Multiset α)
    (fc : α → Except Unit (Option Bool)) (fe : σ → Except Unit (Option Bool))
    (side : α → σ) (hfe : ∀ x, fe x ≠ .error ())
    (hb' : b' = b.filter fun x => isOkTrue (fe (side x)) = true)
    (hc : ¬ ∃ x ∈ b, fc x = .error ()) :
    ((evalBagFilter b fun x => {fc x}).bind fun b₁ => evalBagFilter b₁ fun x => {fe (side x)}) =
      evalBagFilter b' fun x => {fc x} := by
  subst hb'
  have hc' : ¬ ∃ x ∈ b.filter fun x => isOkTrue (fe (side x)) = true, fc x = .error () :=
    fun ⟨x, hx, herr⟩ => hc ⟨x, (Multiset.mem_filter.mp hx).1, herr⟩
  have he : ∀ b₁ : Multiset α, ¬ ∃ x ∈ b₁, fe (side x) = .error () :=
    fun _ ⟨x, _, herr⟩ => hfe _ herr
  simp only [evalBagFilter_singleton, hc, hc', he, ↓reduceIte, Outcomes.bind_pure,
    Multiset.filter_filter]
  exact congrArg Outcomes.pure (Multiset.filter_congr fun _ _ => and_comm)

/-- `evalBagFilter_bind_filter` as a relation: the two sides are related by `g`
when either `g` removes errors (an `fc` failure on `b` makes the left side fail)
or `fc` never fails. -/
theorem evalBagFilter_bind_filter_rel {α σ : Type} {g : Guarantee} (b b' : Multiset α)
    (fc : α → Except Unit (Option Bool)) (fe : σ → Except Unit (Option Bool))
    (side : α → σ) (hfe : ∀ x, fe x ≠ .error ())
    (hb' : b' = b.filter fun x => isOkTrue (fe (side x)) = true)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ x, fc x ≠ .error ())) :
    Outcomes.Rel g
      ((evalBagFilter b fun x => {fc x}).bind fun b₁ => evalBagFilter b₁ fun x => {fe (side x)})
      (evalBagFilter b' fun x => {fc x}) := by
  rcases hg with rfl | ⟨rfl, hc⟩
  · intro hne
    have hc : ¬ ∃ x ∈ b, fc x = .error () := fun h => hne (by
      simp only [evalBagFilter_singleton, h, ↓reduceIte, Outcomes.bind_err]; rfl)
    rw [evalBagFilter_bind_filter b b' fc fe side hfe hb' hc]
  · exact (evalBagFilter_bind_filter b b' fc fe side hfe hb' fun ⟨x, _, h⟩ => hc x h).symm

/-- On a deterministic (singleton) function, `evalListMap` either fails if the
function fails on an element, or maps the list by `k`, the function's value
where it succeeds. -/
private theorem evalListMap_singleton {α β : Type} (g : α → Except Unit β) (k : α → β)
    (hk : ∀ x, g x ≠ .error () → g x = .ok (k x)) :
    ∀ xs : List α, evalListMap xs (fun x => {g x}) =
      if ∃ x ∈ xs, g x = .error () then Outcomes.err else Outcomes.pure (xs.map k)
  | [] => by
    simp only [evalListMap, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.map_nil]
  | x :: xs => by
    have hrec := evalListMap_singleton g k hk xs
    have hne : (evalListMap xs fun x => {g x}).Nonempty := by
      rw [hrec]; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    simp only [evalListMap]
    by_cases hx : g x = .error ()
    · have hex : ∃ y ∈ x :: xs, g y = .error () := ⟨x, List.mem_cons_self, hx⟩
      simp only [hex, ↓reduceIte, hx]
      exact Outcomes.both_err_left hne _
    · have hgx : ({g x} : Outcomes β) = Outcomes.pure (k x) := by rw [hk x hx]; rfl
      have hiff : (∃ y ∈ x :: xs, g y = .error ()) ↔ ∃ y ∈ xs, g y = .error () := by
        simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]
      rw [hgx, Outcomes.both_pure_left, hrec, if_congr hiff rfl rfl]
      split
      · exact Outcomes.bind_err _
      · rw [Outcomes.bind_pure, List.map_cons]

/-- On a deterministic (singleton) function `g`, `evalBagMap` either fails if `g`
fails on an element of the bag, or maps the bag by `k`, the value of `g` where
it succeeds. -/
theorem evalBagMap_singleton {α β : Type} (b : Multiset α) (g : α → Except Unit β) (k : α → β)
    (hk : ∀ x, g x ≠ .error () → g x = .ok (k x)) :
    evalBagMap b (fun x => {g x}) =
      if ∃ x ∈ b, g x = .error () then Outcomes.err else Outcomes.pure (b.map k) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => {g x}) =
    if ∃ x ∈ (xs : Multiset α), g x = .error () then Outcomes.err
    else Outcomes.pure ((xs : Multiset α).map k)
  rw [evalBagMap_ofList, evalListMap_singleton g k hk]
  simp only [Multiset.mem_coe, Multiset.map_coe]
  split
  · exact Outcomes.map_err _
  · exact Outcomes.map_pure _ _

end Sqlemma
