module

public import Sqlemma.Core.OutcomesRel

/-!
# The algebra of bag mapping and `DISTINCT`

Facts about `evalBagMap`, `evalListMap` and `distinctOutcomes`
(`Core/Semantics.lean`, `SPEC.md` §6):

* the outcome set does not depend on the list a bag is presented as
  (`evalBagMap_ofList`);
* totality (`evalBagMap_nonempty`) and `Outcomes.Rel g` lifted through
  `evalBagMap` (`Outcomes.Rel.evalBagMap`);
* which rows a result holds and when it can fail
  (`exists_of_ok_mem_evalBagMap`, `error_not_mem_evalBagMap`,
  `evalBagMap_eq_err_of_mem`, `error_not_mem_distinctOutcomes`,
  `isDistinctRep_iff_eq`, `distinctOutcomes_of_nodup`);
* identities: a pure map (`evalBagMap_pure`), mapping a mapped bag
  (`evalBagMap_map`), congruence on bag elements (`evalBagMap_congr`), a sum of
  bags (`evalBagMap_add`), and a deterministic (singleton) function
  (`evalBagMap_singleton`).

The companion file `Core/BagFilter.lean` covers `evalBagFilter` and
`evalListFilter`.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Independence of the list presentation -/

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
    exact Outcomes.both_nested_swap _ _ _ _ _ fun a b c => Multiset.cons_swap a b c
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

/-! ## Totality -/

/-- `evalListMap` is total whenever the element mapper is total. -/
theorem evalListMap_nonempty {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) : ∀ xs : List α, (evalListMap xs f).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs =>
    Outcomes.both_nonempty (hf x) (evalListMap_nonempty hf xs) (fun _ _ => ⟨_, rfl⟩)

/-- `evalBagMap` is total whenever the row mapper is total. -/
theorem evalBagMap_nonempty {α β : Type} (b : Multiset α) {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) : (evalBagMap b f).Nonempty := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagMap (xs : Multiset α) f).Nonempty
  rw [evalBagMap_ofList]
  obtain ⟨r, hr⟩ := evalListMap_nonempty hf xs
  exact ⟨r.map Multiset.ofList, r, hr, rfl⟩

/-! ## Relations through `evalBagMap` -/

namespace Outcomes.Rel

variable {α β : Type}

/-- `evalListMap` preserves `Outcomes.Rel g`. -/
theorem evalListMap {g : Guarantee} {f₁ f₂ : α → Outcomes β}
    (hf : ∀ x, Outcomes.Rel g (f₁ x) (f₂ x)) :
    ∀ xs : List α, Outcomes.Rel g (Sqlemma.evalListMap xs f₁) (Sqlemma.evalListMap xs f₂)
  | [] => refl g _
  | x :: xs => both (hf x) (evalListMap hf xs) (fun _ _ => refl g _)

/-- `evalBagMap` preserves `Outcomes.Rel g`. -/
theorem evalBagMap {g : Guarantee} (b : Multiset α) {f₁ f₂ : α → Outcomes β}
    (hf : ∀ x, Outcomes.Rel g (f₁ x) (f₂ x)) :
    Outcomes.Rel g (Sqlemma.evalBagMap b f₁) (Sqlemma.evalBagMap b f₂) := by
  refine Quotient.inductionOn b fun xs => ?_
  change Outcomes.Rel g (Sqlemma.evalBagMap (xs : Multiset α) f₁)
    (Sqlemma.evalBagMap (xs : Multiset α) f₂)
  rw [evalBagMap_ofList, evalBagMap_ofList]
  exact map Multiset.ofList (evalListMap hf xs)

end Outcomes.Rel

/-! ## The rows of a result and errors -/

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

/-- `evalListMap` returns one element per element of its input. -/
theorem length_of_ok_mem_evalListMap {α β : Type} {f : α → Outcomes β} :
    ∀ {xs : List α} {ys : List β}, .ok ys ∈ evalListMap xs f → ys.length = xs.length
  | [], _, h => by cases Outcomes.ok_mem_pure.mp h; rfl
  | _ :: xs, _, h => by
    obtain ⟨_, ys', _, hys', hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    simp only [List.length_cons, length_of_ok_mem_evalListMap hys']

/-- `evalBagMap` preserves cardinality. -/
theorem card_of_ok_mem_evalBagMap {α β : Type} {b : Multiset α} {b' : Multiset β}
    {f : α → Outcomes β} (h : .ok b' ∈ evalBagMap b f) : b'.card = b.card := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp h
  simpa only [Multiset.coe_card] using length_of_ok_mem_evalListMap hys

/-- Mapping a list by a function that cannot fail cannot fail. -/
theorem error_not_mem_evalListMap {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, .err ∉ f x) : ∀ xs : List α, .err ∉ evalListMap xs f
  | [] => Outcomes.error_not_mem_pure _
  | x :: xs =>
    Outcomes.error_not_mem_both (hf x) (error_not_mem_evalListMap hf xs)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- Mapping a list by a function that cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalListMap {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, .diverge ∉ f x) : ∀ xs : List α, .diverge ∉ evalListMap xs f
  | [] => Outcomes.diverge_not_mem_pure _
  | x :: xs =>
    Outcomes.diverge_not_mem_both (hf x) (diverge_not_mem_evalListMap hf xs)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- Mapping a bag by a function that cannot fail cannot fail. -/
theorem error_not_mem_evalBagMap {α β : Type} {b : Multiset α} {f : α → Outcomes β}
    (hf : ∀ x, .err ∉ f x) : .err ∉ evalBagMap b f := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.error_not_mem_map (error_not_mem_evalListMap hf xs) h

/-- Mapping a bag by a function that cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalBagMap {α β : Type} {b : Multiset α} {f : α → Outcomes β}
    (hf : ∀ x, .diverge ∉ f x) : .diverge ∉ evalBagMap b f := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.diverge_not_mem_map (diverge_not_mem_evalListMap hf xs) h

/-- If a total non-diverging mapper only fails on some element of a list,
`evalListMap` only fails. -/
private theorem evalListMap_eq_err_of_mem {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) (hnd : ∀ x, .diverge ∉ f x) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x = Outcomes.err → evalListMap xs f = Outcomes.err
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, herr => by
    simp only [evalListMap]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [herr]
      exact Outcomes.both_err_left (evalListMap_nonempty hf ys)
        (diverge_not_mem_evalListMap hnd ys) _
    · rw [evalListMap_eq_err_of_mem hf hnd hx' herr, Outcomes.both_comm]
      exact Outcomes.both_err_left (hf y) (hnd y) _

/-- If a total non-diverging mapper only fails on some element of a bag,
`evalBagMap` only fails. -/
theorem evalBagMap_eq_err_of_mem {α β : Type} {b : Multiset α} {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) (hnd : ∀ x, .diverge ∉ f x) {x : α} (hx : x ∈ b)
    (herr : f x = Outcomes.err) :
    evalBagMap b f = Outcomes.err := by
  refine Quotient.inductionOn b (fun xs hx => ?_) hx
  change evalBagMap (xs : Multiset α) f = Outcomes.err
  rw [evalBagMap_ofList, evalListMap_eq_err_of_mem hf hnd (Multiset.mem_coe.mp hx) herr,
    Outcomes.map_err]

/-- `DISTINCT` cannot fail. -/
theorem error_not_mem_distinctOutcomes {s : Schema D} (b : Bag D s) :
    .err ∉ distinctOutcomes b := by
  rintro ⟨_, _, h⟩
  cases h

/-- `DISTINCT` cannot diverge. -/
theorem diverge_not_mem_distinctOutcomes {s : Schema D} (b : Bag D s) :
    .diverge ∉ distinctOutcomes b := by
  rintro ⟨_, _, h⟩
  cases h

/-- A bag whose rows have pairwise distinct grouping keys is its own only
`DISTINCT` representative: a representative is a sub-bag of it without repeated
keys (so at most as large), and represents each of its keys (so at least as
large). -/
theorem isDistinctRep_iff_eq {s : Schema D} {b out : Bag D s} (hb : (b.map Row.key).Nodup) :
    IsDistinctRep b out ↔ out = b := by
  constructor
  · rintro ⟨hsub, hnd, hcov⟩
    refine Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset (Multiset.Nodup.of_map _ hnd)).mpr hsub) ?_
    have hkeys : b.map Row.key ≤ out.map Row.key := (Multiset.le_iff_subset hb).mpr fun k hk => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
      exact hcov r hr
    simpa only [Multiset.card_map] using Multiset.card_le_card hkeys
  · rintro rfl
    exact ⟨fun _ h => h, hb, fun r hr => Multiset.mem_map_of_mem _ hr⟩

/-- `DISTINCT` of a bag whose rows have pairwise distinct grouping keys has one
outcome, the bag itself. -/
theorem distinctOutcomes_of_nodup {s : Schema D} {b : Bag D s} (hb : (b.map Row.key).Nodup) :
    distinctOutcomes b = Outcomes.pure b := by
  ext r
  simp only [distinctOutcomes, isDistinctRep_iff_eq hb, Outcomes.pure, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, exists_eq_left]

/-! ## Identities -/

/-- Mapping a list by an element mapper with exactly one successful outcome is
the plain map. -/
theorem evalListMap_pure {α β : Type} (f : α → β) :
    ∀ xs : List α, evalListMap xs (fun x => Outcomes.pure (f x)) = Outcomes.pure (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [evalListMap, evalListMap_pure f xs, Outcomes.both_pure_right,
      Outcomes.bind_pure, List.map_cons]

/-- `evalBagMap` with a pure deterministic function maps the bag directly. -/
theorem evalBagMap_pure {α β : Type} (b : Multiset α) (f : α → β) :
    evalBagMap b (fun x => Outcomes.pure (f x)) = Outcomes.pure (b.map f) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => Outcomes.pure (f x)) =
    Outcomes.pure ((xs : Multiset α).map f)
  rw [evalBagMap_ofList, evalListMap_pure, Outcomes.map_pure, Multiset.map_coe]

private theorem evalListMap_map {α β γ : Type} (k : α → β) (f : β → Outcomes γ) :
    ∀ xs : List α, evalListMap (xs.map k) f = evalListMap xs fun x => f (k x)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, evalListMap, evalListMap_map k f xs]

/-- Mapping a bag that was already mapped by a pure function composes `k` into
the mapper. -/
theorem evalBagMap_map {α β γ : Type} (b : Multiset α) (k : α → β) (f : β → Outcomes γ) :
    evalBagMap (b.map k) f = evalBagMap b fun x => f (k x) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap ((xs : Multiset α).map k) f = evalBagMap (xs : Multiset α) fun x => f (k x)
  rw [Multiset.map_coe, evalBagMap_ofList, evalBagMap_ofList, evalListMap_map]

private theorem evalListMap_congr {α β : Type} {f₁ f₂ : α → Outcomes β} :
    ∀ (xs : List α), (∀ x ∈ xs, f₁ x = f₂ x) → evalListMap xs f₁ = evalListMap xs f₂
  | [], _ => rfl
  | x :: xs, hf => by
    simp only [evalListMap]
    rw [hf x List.mem_cons_self,
      evalListMap_congr xs (fun y hy => hf y (List.mem_cons_of_mem x hy))]

/-- Bag mapping depends on the mapper only on elements of the bag. -/
theorem evalBagMap_congr {α β : Type} {b : Multiset α} {f₁ f₂ : α → Outcomes β}
    (h : ∀ x ∈ b, f₁ x = f₂ x) : evalBagMap b f₁ = evalBagMap b f₂ := by
  refine Quotient.inductionOn b (fun xs h => ?_) h
  change evalBagMap (xs : Multiset α) f₁ = evalBagMap (xs : Multiset α) f₂
  rw [evalBagMap_ofList, evalBagMap_ofList,
    evalListMap_congr xs fun x hx => h x (Multiset.mem_coe.mpr hx)]

/-- Mapping a concatenation maps both parts, evaluating the mapper on every
element of each, when the mapper is total. -/
private theorem evalListMap_append {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) (ys : List α) :
    ∀ xs : List α, evalListMap (xs ++ ys) f =
      Outcomes.both (evalListMap xs f) (evalListMap ys f) fun a b => Outcomes.pure (a ++ b)
  | [] => by
    simp only [List.nil_append, evalListMap, Outcomes.both_pure_left]
    exact (Outcomes.bind_pure_self _).symm
  | x :: xs => by
    simp only [List.cons_append, evalListMap, evalListMap_append hf ys xs]
    refine (Outcomes.Rel.both_assoc_left (g := .equiv) (hf x) (evalListMap_nonempty hf xs)
      (evalListMap_nonempty hf ys) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
      (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
      fun v a b => ?_).symm
    simp only [Outcomes.Rel, Outcomes.bind_pure, List.cons_append]

/-- Mapping the sum of two bags maps each, when the mapper is total
(`UNION ALL` under a projection). -/
theorem evalBagMap_add {α β : Type} (b₁ b₂ : Multiset α) {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) :
    evalBagMap (b₁ + b₂) f =
      Outcomes.both (evalBagMap b₁ f) (evalBagMap b₂ f) fun x y => Outcomes.pure (x + y) := by
  refine Quotient.inductionOn₂ b₁ b₂ fun xs ys => ?_
  change evalBagMap ((xs : Multiset α) + (ys : Multiset α)) f =
    Outcomes.both (evalBagMap (xs : Multiset α) f) (evalBagMap (ys : Multiset α) f) _
  rw [Multiset.coe_add, evalBagMap_ofList, evalBagMap_ofList, evalBagMap_ofList,
    evalListMap_append hf, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext a b
  rw [Outcomes.map_pure, Multiset.coe_add]

/-- Mapping the empty bag returns the empty bag. -/
theorem evalBagMap_zero {α β : Type} (f : α → Outcomes β) :
    evalBagMap (0 : Multiset α) f = Outcomes.pure 0 := by
  rw [← Multiset.coe_nil, evalBagMap_ofList, evalListMap, Outcomes.map_pure, Multiset.coe_nil]

/-- Mapping a bag with one more element maps that element and the rest. -/
theorem evalBagMap_cons {α β : Type} (x : α) (b : Multiset α) (f : α → Outcomes β) :
    evalBagMap (x ::ₘ b) f =
      Outcomes.both (f x) (evalBagMap b f) fun y ys => Outcomes.pure (y ::ₘ ys) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (x ::ₘ (xs : Multiset α)) f = Outcomes.both (f x) (evalBagMap (xs : Multiset α) f) _
  rw [Multiset.cons_coe, evalBagMap_ofList, evalBagMap_ofList, evalListMap, Outcomes.map_both,
    Outcomes.both_map_right]
  congr 1; funext y ys
  rw [Outcomes.map_pure, Multiset.cons_coe]

/-- Mapping a one-element bag maps its element. -/
theorem evalBagMap_single {α β : Type} (x : α) (f : α → Outcomes β) :
    evalBagMap ({x} : Multiset α) f = (f x).map fun y => ({y} : Multiset β) := by
  rw [← Multiset.cons_zero, evalBagMap_cons, evalBagMap_zero, Outcomes.both_pure_right,
    Outcomes.bind_pure_comp]
  rfl

/-- Mapping a sum of bags maps each and sums the results, when the mapper is
total. -/
theorem evalBagMap_join {α β : Type} (bs : Multiset (Multiset α)) {f : α → Outcomes β}
    (hf : ∀ x, (f x).Nonempty) :
    evalBagMap bs.join f = (evalBagMap bs fun b => evalBagMap b f).map Multiset.join := by
  induction bs using Multiset.induction_on with
  | empty => rw [Multiset.join_zero, evalBagMap_zero, evalBagMap_zero, Outcomes.map_pure,
      Multiset.join_zero]
  | cons b bs ih =>
    rw [Multiset.join_cons, evalBagMap_add _ _ hf, ih, evalBagMap_cons, Outcomes.map_both,
      Outcomes.both_map_right]
    congr 1; funext y ys
    rw [Outcomes.map_pure, Multiset.join_cons]

/-! ## A deterministic function -/

/-- On a deterministic (singleton) function, `evalListMap` returns `{.err, .diverge}`
if some element fails and some diverges, `Outcomes.err` if only failures occur,
`Outcomes.diverge` if only divergence occurs, or maps the list by `k`. -/
private theorem evalListMap_singleton {α β : Type} (g : α → Outcome β) (k : α → β)
    (hk : ∀ x, g x ≠ .err → g x ≠ .diverge → g x = .ok (k x)) :
    ∀ xs : List α, evalListMap xs (fun x => {g x}) =
      if ∃ x ∈ xs, g x = .err then
        if ∃ x ∈ xs, g x = .diverge then {.err, .diverge} else Outcomes.err
      else if ∃ x ∈ xs, g x = .diverge then Outcomes.diverge
      else Outcomes.pure (xs.map k)
  | [] => by
    simp only [evalListMap, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.map_nil]
  | x :: xs => by
    have hrec := evalListMap_singleton g k hk xs
    simp only [evalListMap, hrec]
    by_cases hx : g x = .err
    · have hex : ∃ y ∈ x :: xs, g y = .err := ⟨x, List.mem_cons_self, hx⟩
      have hiff_d : (∃ y ∈ x :: xs, g y = .diverge) ↔ ∃ y ∈ xs, g y = .diverge := by
        simp only [List.mem_cons, exists_eq_or_imp, hx, reduceCtorEq, false_or]
      simp only [hex, ↓reduceIte, hx, hiff_d]
      by_cases hxe : ∃ y ∈ xs, g y = .err <;> by_cases hxd : ∃ y ∈ xs, g y = .diverge
      · simp only [hxe, hxd, ↓reduceIte]
        ext r; constructor
        · rintro ⟨_, rfl, ry, (rfl | rfl), hm⟩
          · exact Or.inl hm
          · exact hm
        · rintro (rfl | rfl)
          · exact ⟨.err, rfl, .err, Or.inl rfl, rfl⟩
          · exact ⟨.err, rfl, .diverge, Or.inr rfl, Or.inr rfl⟩
      · simp only [hxe, hxd, ↓reduceIte]
        exact Outcomes.both_err_left ⟨.err, rfl⟩ Outcomes.diverge_not_mem_err _
      · simp only [hxe, hxd, ↓reduceIte]
        ext r; constructor
        · rintro ⟨_, rfl, _, rfl, hm⟩; exact hm
        · rintro (rfl | rfl)
          · exact ⟨.err, rfl, .diverge, rfl, Or.inl rfl⟩
          · exact ⟨.err, rfl, .diverge, rfl, Or.inr rfl⟩
      · simp only [hxe, hxd, ↓reduceIte]
        exact Outcomes.both_err_left ⟨_, rfl⟩ (Outcomes.diverge_not_mem_pure _) _
    · by_cases hxd : g x = .diverge
      · have hiff_e : (∃ y ∈ x :: xs, g y = .err) ↔ ∃ y ∈ xs, g y = .err := by
          simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]
        have hdiv : ∃ y ∈ x :: xs, g y = .diverge := ⟨x, List.mem_cons_self, hxd⟩
        simp only [hiff_e, hdiv, ↓reduceIte, hxd]
        by_cases hxe : ∃ y ∈ xs, g y = .err <;> by_cases hxsd : ∃ y ∈ xs, g y = .diverge
        · simp only [hxe, hxsd, ↓reduceIte]
          ext r; constructor
          · rintro ⟨_, rfl, ry, (rfl | rfl), hm⟩
            · exact hm
            · exact Or.inr hm
          · rintro (rfl | rfl)
            · exact ⟨.diverge, rfl, .err, Or.inl rfl, Or.inl rfl⟩
            · exact ⟨.diverge, rfl, .diverge, Or.inr rfl, rfl⟩
        · simp only [hxe, hxsd, ↓reduceIte]
          ext r; constructor
          · rintro ⟨_, rfl, _, rfl, hm⟩; exact hm
          · rintro (rfl | rfl)
            · exact ⟨.diverge, rfl, .err, rfl, Or.inl rfl⟩
            · exact ⟨.diverge, rfl, .err, rfl, Or.inr rfl⟩
        · simp only [hxe, hxsd, ↓reduceIte]
          ext r; constructor
          · rintro ⟨_, rfl, _, rfl, hm⟩; exact hm
          · rintro rfl; exact ⟨.diverge, rfl, .diverge, rfl, rfl⟩
        · simp only [hxe, hxsd, ↓reduceIte]
          rw [Outcomes.both_pure_right]
          exact Outcomes.bind_diverge _
      · have hgx : ({g x} : Outcomes β) = Outcomes.pure (k x) := by rw [hk x hx hxd]; rfl
        have hiff_e : (∃ y ∈ x :: xs, g y = .err) ↔ ∃ y ∈ xs, g y = .err := by
          simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]
        have hiff_d : (∃ y ∈ x :: xs, g y = .diverge) ↔ ∃ y ∈ xs, g y = .diverge := by
          simp only [List.mem_cons, exists_eq_or_imp, hxd, false_or]
        rw [hgx, Outcomes.both_pure_left]
        simp only [hiff_e, hiff_d]
        by_cases hxe : ∃ y ∈ xs, g y = .err <;> by_cases hxsd : ∃ y ∈ xs, g y = .diverge
        · simp only [hxe, hxsd, ↓reduceIte]
          ext r; constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h, _⟩)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases h with h | h <;> cases h
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · simp only [hxe, hxsd, ↓reduceIte, Outcomes.bind_err]
        · simp only [hxe, hxsd, ↓reduceIte, Outcomes.bind_diverge]
        · simp only [hxe, hxsd, ↓reduceIte, Outcomes.bind_pure, List.map_cons]

/-- On a deterministic (singleton) function `g`, `evalBagMap` returns
`{.err, .diverge}` if `g` both fails and diverges on elements of the bag,
`Outcomes.err` if it only fails, `Outcomes.diverge` if it only diverges, or
maps the bag by `k`. -/
theorem evalBagMap_singleton {α β : Type} (b : Multiset α) (g : α → Outcome β) (k : α → β)
    (hk : ∀ x, g x ≠ .err → g x ≠ .diverge → g x = .ok (k x)) :
    evalBagMap b (fun x => {g x}) =
      if ∃ x ∈ b, g x = .err then
        if ∃ x ∈ b, g x = .diverge then {.err, .diverge} else Outcomes.err
      else if ∃ x ∈ b, g x = .diverge then Outcomes.diverge
      else Outcomes.pure (b.map k) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => {g x}) =
    if ∃ x ∈ (xs : Multiset α), g x = .err then
      if ∃ x ∈ (xs : Multiset α), g x = .diverge then {.err, .diverge} else Outcomes.err
    else if ∃ x ∈ (xs : Multiset α), g x = .diverge then Outcomes.diverge
    else Outcomes.pure ((xs : Multiset α).map k)
  rw [evalBagMap_ofList, evalListMap_singleton g k hk]
  simp only [Multiset.mem_coe, Multiset.map_coe]
  split
  · split
    · ext r; constructor
      · rintro ⟨x, (rfl | rfl), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨.err, Or.inl rfl, rfl⟩
        · exact ⟨.diverge, Or.inr rfl, rfl⟩
    · exact Outcomes.map_err _
  · split
    · exact Outcomes.map_diverge _
    · exact Outcomes.map_pure _ _

/-! ## Quantified subqueries -/

/-- `Quant.truth` does not depend on the order of the truth values: Kleene `OR`
and `AND` are commutative and associative. -/
theorem Quant.truth_perm (k : Quant) {ts ts' : List (Option Bool)} (h : ts.Perm ts') :
    k.truth ts = k.truth ts' := by
  cases k with
  | any =>
    exact h.foldr_eq' (fun x _ y _ z => by
      rw [← kleeneOr_assoc, kleeneOr_comm y x, kleeneOr_assoc]) _
  | all =>
    exact h.foldr_eq' (fun x _ y _ z => by
      rw [← kleeneAnd_assoc, kleeneAnd_comm y x, kleeneAnd_assoc]) _

/-- On a bag presented as a list, `evalQuant` evaluates the predicate along that
list: the outcome set does not depend on the presentation. -/
theorem evalQuant_ofList {α : Type} (k : Quant) (xs : List α) (p : α → Outcomes (Option Bool)) :
    evalQuant k (xs : Multiset α) p = (evalListMap xs p).map k.truth := by
  ext r
  constructor
  · rintro ⟨ys, hys, o, ho, rfl⟩
    have hbag : o.map Multiset.ofList ∈ (evalListMap xs p).map Multiset.ofList := by
      rw [← evalBagMap_ofList, ← hys, evalBagMap_ofList]
      exact ⟨o, ho, rfl⟩
    obtain ⟨o', ho', heq⟩ := hbag
    refine ⟨o', ho', ?_⟩
    cases o with
    | err => cases o' with
      | err => rfl
      | diverge => cases heq
      | ok _ => cases heq
    | diverge => cases o' with
      | err => cases heq
      | diverge => rfl
      | ok _ => cases heq
    | ok ts => cases o' with
      | err => cases heq
      | diverge => cases heq
      | ok ts' =>
        have hperm : ts.Perm ts' := Multiset.coe_eq_coe.mp (Outcome.ok.inj heq)
        exact congrArg Outcome.ok (k.truth_perm hperm)
  · intro hr
    exact ⟨xs, rfl, hr⟩

/-- A quantifier over a predicate that cannot fail cannot fail. -/
theorem error_not_mem_evalQuant {α : Type} (k : Quant) (b : Multiset α)
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .err ∉ p x) : .err ∉ evalQuant k b p := by
  rintro ⟨xs, _, o, ho, heq⟩
  cases o with
  | err => exact error_not_mem_evalListMap hp xs ho
  | diverge => cases heq
  | ok _ => cases heq

/-- A quantifier over a predicate that cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalQuant {α : Type} (k : Quant) (b : Multiset α)
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .diverge ∉ p x) : .diverge ∉ evalQuant k b p := by
  rintro ⟨xs, _, o, ho, heq⟩
  cases o with
  | diverge => exact diverge_not_mem_evalListMap hp xs ho
  | err => cases heq
  | ok _ => cases heq

/-- `evalQuant` preserves `Outcomes.Rel g` in its predicate. -/
theorem Outcomes.Rel.evalQuant {α : Type} {g : Guarantee} (k : Quant) (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)} (hp : ∀ x, Outcomes.Rel g (p₁ x) (p₂ x)) :
    Outcomes.Rel g (Sqlemma.evalQuant k b p₁) (Sqlemma.evalQuant k b p₂) := by
  refine Quotient.inductionOn b fun xs => ?_
  change Outcomes.Rel g (Sqlemma.evalQuant k (xs : Multiset α) p₁)
    (Sqlemma.evalQuant k (xs : Multiset α) p₂)
  rw [evalQuant_ofList, evalQuant_ofList]
  exact map k.truth (evalListMap hp xs)

/-! ## Mapping outcomes and composing maps -/

/-- Mapping the outcomes of every element maps the list of outcomes. -/
theorem map_evalListMap {α β γ : Type} (f : α → Outcomes β) (k : β → γ) :
    ∀ xs : List α, (evalListMap xs f).map (List.map k) = evalListMap xs (fun x => (f x).map k)
  | [] => by simp only [evalListMap, Outcomes.map_pure, List.map_nil]
  | x :: xs => by
    simp only [evalListMap, ← map_evalListMap f k xs, Outcomes.map_both,
      Outcomes.both_map_left, Outcomes.both_map_right, Outcomes.map_pure, List.map_cons]

/-- Mapping the outcomes of every element maps the bag of outcomes. -/
theorem map_evalBagMap {α β γ : Type} (b : Multiset α) (f : α → Outcomes β) (k : β → γ) :
    (evalBagMap b f).map (Multiset.map k) = evalBagMap b (fun x => (f x).map k) := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagMap (xs : Multiset α) f).map _ = evalBagMap (xs : Multiset α) _
  rw [evalBagMap_ofList, evalBagMap_ofList, ← map_evalListMap, Outcomes.map_map,
    Outcomes.map_map]
  rfl

/-- Mapping a list and then each result is mapping each element by the composite,
when both maps are total and `f` and `g` do not mix `.err` with `.diverge`. -/
theorem evalListMap_bind {α β γ : Type} {f : α → Outcomes β} {g : β → Outcomes γ}
    (hf : ∀ x, (f x).Nonempty) (hg : ∀ y, (g y).Nonempty)
    (hcond₁ : (∃ x, .diverge ∈ f x) → ∀ y, .err ∉ g y)
    (hcond₂ : (∃ x, .err ∈ f x) → ∀ y, .diverge ∉ g y) :
    ∀ xs : List α, (evalListMap xs f).bind (fun ys => evalListMap ys g) =
      evalListMap xs fun x => (f x).bind g
  | [] => by simp only [evalListMap, Outcomes.bind_pure]
  | x :: xs => by
    simp only [evalListMap, Outcomes.bind_both, Outcomes.bind_pure,
      ← evalListMap_bind hf hg hcond₁ hcond₂ xs]
    exact (Outcomes.both_bind_bind _ hg
      (evalListMap_nonempty hg)
      (fun hdx ys _ => error_not_mem_evalListMap (hcond₁ ⟨x, hdx⟩) ys)
      (fun hex ys _ => diverge_not_mem_evalListMap (hcond₂ ⟨x, hex⟩) ys)
      (fun hdxs a _ => by
        have hex : ∃ y, .diverge ∈ f y := by
          by_contra hno
          exact diverge_not_mem_evalListMap (fun y hy => hno ⟨y, hy⟩) xs hdxs
        exact hcond₁ hex a)
      (fun hexs a _ => by
        have hex : ∃ y, .err ∈ f y := by
          by_contra hno
          exact error_not_mem_evalListMap (fun y hy => hno ⟨y, hy⟩) xs hexs
        exact hcond₂ hex a)).symm

/-- Mapping a bag and then each result is mapping each element by the composite,
when both maps are total and `f` and `g` do not mix `.err` with `.diverge`. -/
theorem evalBagMap_bind {α β γ : Type} (b : Multiset α) {f : α → Outcomes β}
    {g : β → Outcomes γ} (hf : ∀ x, (f x).Nonempty) (hg : ∀ y, (g y).Nonempty)
    (hcond₁ : (∃ x, .diverge ∈ f x) → ∀ y, .err ∉ g y)
    (hcond₂ : (∃ x, .err ∈ f x) → ∀ y, .diverge ∉ g y) :
    (evalBagMap b f).bind (fun m => evalBagMap m g) = evalBagMap b fun x => (f x).bind g := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagMap (xs : Multiset α) f).bind _ = evalBagMap (xs : Multiset α) _
  rw [evalBagMap_ofList, evalBagMap_ofList, Outcomes.bind_map,
    ← evalListMap_bind hf hg hcond₁ hcond₂, Outcomes.map_bind]
  congr 1; funext ys
  exact evalBagMap_ofList ys g

/-- Pairing each element with its outcome and keeping the outcomes is the plain
list of outcomes. -/
theorem map_snd_evalListMap {α β : Type} (f : α → Outcomes β) (xs : List α) :
    (evalListMap xs fun x => (f x).map (x, ·)).map (List.map Prod.snd) = evalListMap xs f := by
  rw [map_evalListMap]
  congr 1; funext x
  rw [Outcomes.map_map]
  exact Outcomes.map_id (f x)

end Sqlemma
