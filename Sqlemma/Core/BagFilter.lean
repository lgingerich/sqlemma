module

public import Sqlemma.Core.Bag

/-!
# The algebra of bag filtering

Facts about `evalBagFilter` and `evalListFilter` (`Core/Semantics.lean`,
`SPEC.md` §6):

* the outcome set does not depend on the list a bag is presented as
  (`evalBagFilter_ofList`);
* totality (`evalBagFilter_nonempty`) and `Outcomes.Rel g` lifted through
  `evalBagFilter` (`Outcomes.Rel.evalBagFilter`);
* exact membership and error characterizations (`ok_mem_evalBagFilter_iff`,
  `error_mem_evalBagFilter_iff`, `mem_of_ok_mem_evalBagFilter`,
  `error_not_mem_evalBagFilter`, `error_mem_evalBagFilter_of_mem`);
* identities: a mapped bag, congruence on bag elements, a conjunction, a sum of
  bags (`evalBagFilter_map`, `evalBagFilter_congr`, `evalBagFilter_and`,
  `evalBagFilter_add`);
* a deterministic (singleton) predicate as `Multiset.filter` unless it fails
  (`evalBagFilter_singleton`, `evalBagFilter_const`).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

/-! ## Independence of the list presentation -/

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
    · simp only [hv, ↓reduceIte, Outcome.map]; rfl
    · simp only [hv, ↓reduceIte, Outcome.map]
  · rintro rfl
    refine ⟨.ok (if v = some true then x :: ys else ys), rfl, ?_⟩
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Outcome.map]; rfl
    · simp only [hv, ↓reduceIte, Outcome.map]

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
    exact Outcomes.both_nested_swap _ _ _ _ _ fun a b c => by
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

private theorem evalListFilter_nonempty {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ xs : List α, (evalListFilter xs p).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs => by
    obtain ⟨rx, hrx⟩ := hp x
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty hp xs
    cases rx with
    | err => exact ⟨.err, .err, hrx, rxs, hrxs, by cases rxs <;> first | rfl | exact Or.inl rfl⟩
    | diverge =>
      cases rxs with
      | err => exact ⟨.err, .diverge, hrx, .err, hrxs, Or.inl rfl⟩
      | diverge => exact ⟨.diverge, .diverge, hrx, .diverge, hrxs, rfl⟩
      | ok bs => exact ⟨.diverge, .diverge, hrx, .ok bs, hrxs, rfl⟩
    | ok v =>
      cases rxs with
      | err => exact ⟨.err, .ok v, hrx, .err, hrxs, rfl⟩
      | diverge => exact ⟨.diverge, .ok v, hrx, .diverge, hrxs, rfl⟩
      | ok bs => exact ⟨.ok (if v = some true then x :: bs else bs), .ok v, hrx, .ok bs, hrxs, rfl⟩

/-- `evalBagFilter` is total whenever the row predicate is total. -/
theorem evalBagFilter_nonempty {α : Type} (b : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) : (evalBagFilter b p).Nonempty := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagFilter (xs : Multiset α) p).Nonempty
  rw [evalBagFilter_ofList]
  obtain ⟨r, hr⟩ := evalListFilter_nonempty hp xs
  exact ⟨r.map Multiset.ofList, r, hr, rfl⟩

/-! ## Relations through `evalBagFilter` -/

namespace Outcomes.Rel

variable {α : Type}

/-- `evalListFilter` preserves `Outcomes.Rel g`. -/
theorem evalListFilter {g : Guarantee} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp : ∀ x, Outcomes.Rel g (p₁ x) (p₂ x)) :
    ∀ xs : List α, Outcomes.Rel g (Sqlemma.evalListFilter xs p₁) (Sqlemma.evalListFilter xs p₂)
  | [] => refl g _
  | x :: xs => both (hp x) (evalListFilter hp xs) (fun _ _ => refl g _)

/-- `evalBagFilter` preserves `Outcomes.Rel g`. -/
theorem evalBagFilter {g : Guarantee} (b : Multiset α) {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp : ∀ x, Outcomes.Rel g (p₁ x) (p₂ x)) :
    Outcomes.Rel g (Sqlemma.evalBagFilter b p₁) (Sqlemma.evalBagFilter b p₂) := by
  refine Quotient.inductionOn b fun xs => ?_
  change Outcomes.Rel g (Sqlemma.evalBagFilter (xs : Multiset α) p₁)
    (Sqlemma.evalBagFilter (xs : Multiset α) p₂)
  rw [evalBagFilter_ofList, evalBagFilter_ofList]
  exact map Multiset.ofList (evalListFilter hp xs)

end Outcomes.Rel

/-! ## The rows of a result and errors -/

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

/-- Forward direction of `ok_mem_evalBagFilter_iff` on a list: any kept result
splits the input bag into kept elements (`p` can be `TRUE`) and dropped elements
(`p` can be non-`TRUE`). -/
private theorem ok_mem_evalListFilter_split {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ (xs : List α) {ys : List α}, .ok ys ∈ evalListFilter xs p →
      ∃ bDrop : Multiset α, (xs : Multiset α) = (ys : Multiset α) + bDrop ∧
        (∀ y ∈ (ys : Multiset α), .ok (some true) ∈ p y) ∧
        (∀ y ∈ bDrop, ∃ v, v ≠ some true ∧ .ok v ∈ p y)
  | [], ys, h => by
    obtain rfl := Outcomes.ok_mem_pure.mp h
    exact ⟨0, rfl, (fun _ hy => nomatch Multiset.mem_coe.mp hy),
      fun y hy => absurd hy (Multiset.notMem_zero y)⟩
  | x :: xs, ys, h => by
    obtain ⟨v, zs, hv, hzs, h⟩ := Outcomes.ok_mem_both.mp h
    obtain ⟨bDrop, hsplit, hkeep, hdrop⟩ := ok_mem_evalListFilter_split xs hzs
    by_cases hvt : v = some true
    · subst hvt
      simp only [↓reduceIte] at h
      obtain rfl := Outcomes.ok_mem_pure.mp h
      refine ⟨bDrop, ?_, fun y hy => ?_, hdrop⟩
      · rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_add, hsplit]
      · rcases List.mem_cons.mp (Multiset.mem_coe.mp hy) with rfl | hy'
        · exact hv
        · exact hkeep y (Multiset.mem_coe.mpr hy')
    · simp only [hvt, ↓reduceIte] at h
      obtain rfl := Outcomes.ok_mem_pure.mp h
      refine ⟨x ::ₘ bDrop, ?_, hkeep, fun y hy => ?_⟩
      · rw [← Multiset.cons_coe, Multiset.add_cons, hsplit]
      · rcases Multiset.mem_cons.mp hy with rfl | hy'
        · exact ⟨v, hvt, hv⟩
        · exact hdrop y hy'

/-- If `p` can evaluate to `TRUE` on every element of `ys`, keeping all of `ys`
is a valid outcome of `evalListFilter ys p`. -/
private theorem ok_self_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ (ys : List α), (∀ y ∈ ys, .ok (some true) ∈ p y) → .ok ys ∈ evalListFilter ys p
  | [], _ => rfl
  | y :: ys, h =>
    Outcomes.ok_mem_both.mpr ⟨some true, ys, h y List.mem_cons_self,
      ok_self_mem_evalListFilter ys (fun z hz => h z (List.mem_cons_of_mem y hz)),
      by simp only [↓reduceIte, Outcomes.ok_mem_pure]⟩

/-- If `p` can evaluate to a non-`TRUE` value on every element of `zs`, keeping
nothing is a valid outcome of `evalListFilter zs p`. -/
private theorem ok_nil_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ (zs : List α), (∀ z ∈ zs, ∃ v, v ≠ some true ∧ .ok v ∈ p z) → .ok [] ∈ evalListFilter zs p
  | [], _ => rfl
  | z :: zs, h => by
    obtain ⟨v, hv, hvp⟩ := h z List.mem_cons_self
    exact Outcomes.ok_mem_both.mpr ⟨v, [], hvp,
      ok_nil_mem_evalListFilter zs (fun w hw => h w (List.mem_cons_of_mem z hw)),
      by simp only [hv, ↓reduceIte, Outcomes.ok_mem_pure]⟩

/-- Exact characterization of successful outcomes of `evalBagFilter`: `b'` is a
valid filtered bag iff `b` splits as `b' + bDrop` where `p` can accept every
element of `b'` and reject every element of `bDrop`. -/
theorem ok_mem_evalBagFilter_iff {α : Type} {b b' : Multiset α}
    {p : α → Outcomes (Option Bool)} :
    .ok b' ∈ evalBagFilter b p ↔
      ∃ bDrop : Multiset α, b = b' + bDrop ∧
        (∀ y ∈ b', .ok (some true) ∈ p y) ∧
        (∀ y ∈ bDrop, ∃ v, v ≠ some true ∧ .ok v ∈ p y) := by
  constructor
  · rintro ⟨xs, rfl, h⟩
    obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp h
    exact ok_mem_evalListFilter_split xs hys
  · rintro ⟨bDrop, rfl, hkeep, hdrop⟩
    refine ⟨b'.toList ++ bDrop.toList, ?_, ?_⟩
    · rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
    · have hys : .ok b'.toList ∈ evalListFilter b'.toList p :=
        ok_self_mem_evalListFilter _ fun y hy => hkeep y (Multiset.mem_toList.mp hy)
      have hzs : .ok [] ∈ evalListFilter bDrop.toList p :=
        ok_nil_mem_evalListFilter _ fun z hz => hdrop z (Multiset.mem_toList.mp hz)
      have hcat : ∀ (xs₁ xs₂ : List α) {ys₁ ys₂ : List α},
          .ok ys₁ ∈ evalListFilter xs₁ p → .ok ys₂ ∈ evalListFilter xs₂ p →
          .ok (ys₁ ++ ys₂) ∈ evalListFilter (xs₁ ++ xs₂) p := by
        intro xs₁ xs₂
        induction xs₁ with
        | nil =>
          intro ys₁ ys₂ h₁ h₂
          cases Outcomes.ok_mem_pure.mp h₁
          exact h₂
        | cons x xs₁ ih =>
          intro ys₁ ys₂ h₁ h₂
          obtain ⟨v, rs, hv, hrs, h1⟩ := Outcomes.ok_mem_both.mp h₁
          cases Outcomes.ok_mem_pure.mp h1
          exact Outcomes.ok_mem_both.mpr ⟨v, rs ++ ys₂, hv, ih hrs h₂, by
            by_cases hvt : v = some true <;>
              simp only [hvt, ↓reduceIte, List.cons_append, Outcomes.ok_mem_pure]⟩
      exact Outcomes.ok_mem_map.mpr ⟨b'.toList ++ [], hcat _ _ hys hzs, by
        simp only [List.append_nil, Multiset.coe_toList]⟩

/-- Filtering a list by a predicate that cannot fail cannot fail. -/
theorem error_not_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, .err ∉ p x) : ∀ xs : List α, .err ∉ evalListFilter xs p
  | [] => Outcomes.error_not_mem_pure _
  | x :: xs =>
    Outcomes.error_not_mem_both (hp x) (error_not_mem_evalListFilter hp xs)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- Filtering a list by a predicate that cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, .diverge ∉ p x) : ∀ xs : List α, .diverge ∉ evalListFilter xs p
  | [] => Outcomes.diverge_not_mem_pure _
  | x :: xs =>
    Outcomes.diverge_not_mem_both (hp x) (diverge_not_mem_evalListFilter hp xs)
      (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- Filtering a bag by a predicate that cannot fail cannot fail. -/
theorem error_not_mem_evalBagFilter {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .err ∉ p x) :
    .err ∉ evalBagFilter b p := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.error_not_mem_map (error_not_mem_evalListFilter hp xs) h

/-- Filtering a bag by a predicate that cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalBagFilter {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .diverge ∉ p x) :
    .diverge ∉ evalBagFilter b p := by
  rintro ⟨xs, _, h⟩
  exact Outcomes.diverge_not_mem_map (diverge_not_mem_evalListFilter hp xs) h

/-- If a total predicate can error on some element of a list, `evalListFilter`
contains `.err`. -/
private theorem error_mem_evalListFilter_of_mem {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ {xs : List α} {x : α}, x ∈ xs → .err ∈ p x → .err ∈ evalListFilter xs p
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, herr => by
    simp only [evalListFilter]
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨rys, hrys⟩ := evalListFilter_nonempty hp ys
      exact ⟨.err, herr, rys, hrys, by cases rys <;> first | rfl | exact Or.inl rfl⟩
    · obtain ⟨ry, hry⟩ := hp y
      have hrec := error_mem_evalListFilter_of_mem hp hx' herr
      exact ⟨ry, hry, .err, hrec, by cases ry <;> first | rfl | exact Or.inl rfl⟩

/-- If `evalListFilter` can fail, the predicate can fail on some element of the list. -/
private theorem exists_error_of_error_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ {xs : List α}, .err ∈ evalListFilter xs p → ∃ x ∈ xs, .err ∈ p x
  | [], h => absurd h (Outcomes.error_not_mem_pure _)
  | x :: xs, h => by
    obtain ⟨rx, hrx, rxs, hrxs, hm⟩ := h
    cases rx with
    | err => exact ⟨x, List.mem_cons_self, hrx⟩
    | diverge =>
      cases rxs with
      | err =>
        obtain ⟨y, hy, hye⟩ := exists_error_of_error_mem_evalListFilter hrxs
        exact ⟨y, List.mem_cons_of_mem x hy, hye⟩
      | diverge => cases hm
      | ok _ => cases hm
    | ok _ =>
      cases rxs with
      | err =>
        obtain ⟨y, hy, hye⟩ := exists_error_of_error_mem_evalListFilter hrxs
        exact ⟨y, List.mem_cons_of_mem x hy, hye⟩
      | diverge => cases hm
      | ok _ => cases hm

/-- If a total predicate can error on some element of a bag, `evalBagFilter`
contains `.err`. -/
theorem error_mem_evalBagFilter_of_mem {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, (p x).Nonempty)
    {x : α} (hx : x ∈ b) (herr : .err ∈ p x) :
    .err ∈ evalBagFilter b p := by
  refine Quotient.inductionOn b (fun xs hx => ?_) hx
  change .err ∈ evalBagFilter (xs : Multiset α) p
  rw [evalBagFilter_ofList]
  exact ⟨.err, error_mem_evalListFilter_of_mem hp (Multiset.mem_coe.mp hx) herr, rfl⟩

/-- A total bag filter can fail iff the predicate can fail on some element of the bag. -/
theorem error_mem_evalBagFilter_iff {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, (p x).Nonempty) :
    .err ∈ evalBagFilter b p ↔ ∃ x ∈ b, .err ∈ p x := by
  constructor
  · rintro ⟨xs, rfl, r, hr, hre⟩
    cases r with
    | err =>
      obtain ⟨x, hx, hxe⟩ := exists_error_of_error_mem_evalListFilter hr
      exact ⟨x, Multiset.mem_coe.mpr hx, hxe⟩
    | diverge => cases hre
    | ok _ => cases hre
  · rintro ⟨x, hx, hxe⟩
    exact error_mem_evalBagFilter_of_mem hp hx hxe

/-! ## Identities -/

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
    cases ys <;> simp only [Outcome.map, Multiset.map_coe]
  · rintro ⟨_, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨ys.map (List.map f), ⟨ys, hys, rfl⟩, ?_⟩
    cases ys <;> simp only [Outcome.map, Multiset.map_coe]

private theorem evalListFilter_congr {α : Type} {q₁ q₂ : α → Outcomes (Option Bool)} :
    ∀ (ys : List α), (∀ y ∈ ys, q₁ y = q₂ y) → evalListFilter ys q₁ = evalListFilter ys q₂
  | [], _ => rfl
  | y :: ys, hq => by
    simp only [evalListFilter]
    rw [hq y List.mem_cons_self,
      evalListFilter_congr ys (fun z hz => hq z (List.mem_cons_of_mem y hz))]

/-- Bag filtering depends on the predicate only on elements of the bag. -/
theorem evalBagFilter_congr {α : Type} {b : Multiset α} {p₁ p₂ : α → Outcomes (Option Bool)}
    (h : ∀ x ∈ b, p₁ x = p₂ x) : evalBagFilter b p₁ = evalBagFilter b p₂ := by
  refine Quotient.inductionOn b (fun xs h => ?_) h
  change evalBagFilter (xs : Multiset α) p₁ = evalBagFilter (xs : Multiset α) p₂
  rw [evalBagFilter_ofList, evalBagFilter_ofList,
    evalListFilter_congr xs fun x hx => h x (Multiset.mem_coe.mpr hx)]

private theorem evalListFilter_and_cons_mp {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hne₂ : ∀ x, .err ∉ p₂ x) (hnd₂ : ∀ x, .diverge ∉ p₂ x)
    (x : α) (xs : List α) {r : Outcome (List α)}
    (hr : r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys)) :
    r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂ := by
  rcases hr with ⟨rv, ⟨r₁, hr₁, r₂, hr₂, hrv⟩, rys, hrys, hr⟩
  cases r₂ with
  | err => exact absurd hr₂ (hne₂ x)
  | diverge => exact absurd hr₂ (hnd₂ x)
  | ok v₂ =>
    cases r₁ with
    | err =>
      subst hrv
      rcases hrys with ⟨rfl, herr₁⟩ | ⟨rfl, hdiv₁⟩ | ⟨ys₁, hys₁, hys₂⟩
      · exact Or.inl ⟨hr, .err, hr₁, .err, herr₁, rfl⟩
      · rcases hr with rfl | rfl
        · exact Or.inl ⟨rfl, .err, hr₁, .diverge, hdiv₁, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .err, hr₁, .diverge, hdiv₁, Or.inr rfl⟩)
      · cases rys with
        | err => exact absurd hys₂ (error_not_mem_evalListFilter hne₂ ys₁)
        | diverge => exact absurd hys₂ (diverge_not_mem_evalListFilter hnd₂ ys₁)
        | ok _ => exact Or.inl ⟨hr, .err, hr₁, .ok ys₁, hys₁, rfl⟩
    | diverge =>
      subst hrv
      rcases hrys with ⟨rfl, herr₁⟩ | ⟨rfl, hdiv₁⟩ | ⟨ys₁, hys₁, hys₂⟩
      · rcases hr with rfl | rfl
        · exact Or.inl ⟨rfl, .diverge, hr₁, .err, herr₁, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .diverge, hr₁, .err, herr₁, Or.inr rfl⟩)
      · exact Or.inr (Or.inl ⟨hr, .diverge, hr₁, .diverge, hdiv₁, rfl⟩)
      · cases rys with
        | err => exact absurd hys₂ (error_not_mem_evalListFilter hne₂ ys₁)
        | diverge => exact absurd hys₂ (diverge_not_mem_evalListFilter hnd₂ ys₁)
        | ok _ => exact Or.inr (Or.inl ⟨hr, .diverge, hr₁, .ok ys₁, hys₁, rfl⟩)
    | ok v₁ =>
      simp only [Outcomes.pure, Set.mem_singleton_iff] at hrv; subst hrv
      rcases hrys with ⟨rfl, herr₁⟩ | ⟨rfl, hdiv₁⟩ | ⟨ys₁, hys₁, hys₂⟩
      · exact Or.inl ⟨hr, .ok v₁, hr₁, .err, herr₁, rfl⟩
      · exact Or.inr (Or.inl ⟨hr, .ok v₁, hr₁, .diverge, hdiv₁, rfl⟩)
      · refine Or.inr (Or.inr ⟨if v₁ = some true then x :: ys₁ else ys₁,
          ⟨.ok v₁, hr₁, .ok ys₁, hys₁, rfl⟩, ?_⟩)
        by_cases hv₁ : v₁ = some true
        · simp only [hv₁, ↓reduceIte, evalListFilter]
          refine ⟨.ok v₂, hr₂, rys, hys₂, ?_⟩
          cases rys with
          | err => exact hr
          | diverge => exact hr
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
          | err => rw [hr]; exact hys₂
          | diverge => rw [hr]; exact hys₂
          | ok ys₂ =>
            simp only [Outcomes.pure, Set.mem_singleton_iff, hk, ↓reduceIte] at hr
            rw [hr]; exact hys₂

private theorem evalListFilter_and_cons_mpr {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₂ : ∀ x, (p₂ x).Nonempty) (hne₂ : ∀ x, .err ∉ p₂ x) (hnd₂ : ∀ x, .diverge ∉ p₂ x)
    (x : α) (xs : List α) {r : Outcome (List α)}
    (hr : r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂) :
    r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys) := by
  obtain ⟨r₂, hr₂⟩ := hp₂ x
  cases r₂ with
  | err => exact absurd hr₂ (hne₂ x)
  | diverge => exact absurd hr₂ (hnd₂ x)
  | ok v₂ =>
    rcases hr with ⟨rfl, r₁, hr₁, rxs, hrxs, herr⟩ |
                   ⟨rfl, r₁, hr₁, rxs, hrxs, hdiv⟩ |
                   ⟨ys, ⟨r₁, hr₁, rxs, hrxs, hys⟩, hr⟩
    · cases r₁ with
      | err =>
        obtain ⟨rys, hrys⟩ : ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂).Nonempty :=
          Outcomes.bind_nonempty ⟨rxs, hrxs⟩ (evalListFilter_nonempty hp₂)
        exact ⟨.err, ⟨.err, hr₁, .ok v₂, hr₂, rfl⟩, rys, hrys, by
          cases rys <;> first | rfl | exact Or.inl rfl⟩
      | diverge =>
        cases rxs with
        | err => exact ⟨.diverge, ⟨.diverge, hr₁, .ok v₂, hr₂, rfl⟩, .err, Or.inl ⟨rfl, hrxs⟩, Or.inl rfl⟩
        | diverge => cases herr
        | ok _ => cases herr
      | ok v₁ =>
        cases rxs with
        | err =>
          exact ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
            .err, Or.inl ⟨rfl, hrxs⟩, rfl⟩
        | diverge => cases herr
        | ok _ => simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at herr
    · cases r₁ with
      | err =>
        cases rxs with
        | diverge => exact ⟨.err, ⟨.err, hr₁, .ok v₂, hr₂, rfl⟩, .diverge, Or.inr (Or.inl ⟨rfl, hrxs⟩), Or.inr rfl⟩
        | err => cases hdiv
        | ok _ => cases hdiv
      | diverge =>
        cases rxs with
        | err => exact ⟨.diverge, ⟨.diverge, hr₁, .ok v₂, hr₂, rfl⟩, .err, Or.inl ⟨rfl, hrxs⟩, Or.inr rfl⟩
        | diverge =>
          exact ⟨.diverge, ⟨.diverge, hr₁, .ok v₂, hr₂, rfl⟩, .diverge, Or.inr (Or.inl ⟨rfl, hrxs⟩), rfl⟩
        | ok ys₁ =>
          obtain ⟨rys, hrys⟩ := evalListFilter_nonempty hp₂ ys₁
          have hne_rys : rys ≠ .err := fun he => error_not_mem_evalListFilter hne₂ ys₁ (he ▸ hrys)
          exact ⟨.diverge, ⟨.diverge, hr₁, .ok v₂, hr₂, rfl⟩,
            rys, Or.inr (Or.inr ⟨ys₁, hrxs, hrys⟩), by
            cases rys with
            | err => exact absurd rfl hne_rys
            | diverge => rfl
            | ok _ => rfl⟩
      | ok v₁ =>
        cases rxs with
        | err => cases hdiv
        | diverge =>
          exact ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
            .diverge, Or.inr (Or.inl ⟨rfl, hrxs⟩), rfl⟩
        | ok _ => simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at hdiv
    · cases r₁ with
      | err => cases rxs <;> (rcases hys with h | h <;> cases h)
      | diverge => cases rxs <;> (rcases hys with h | h <;> cases h)
      | ok v₁ =>
        cases rxs with
        | err => cases hys
        | diverge => cases hys
        | ok ys₁ =>
          simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hys; subst hys
          by_cases hv₁ : v₁ = some true
          · simp only [hv₁, ↓reduceIte, evalListFilter] at hr
            rcases hr with ⟨r₂', hr₂', rys, hrys, hm⟩
            cases r₂' with
            | err => exact absurd hr₂' (hne₂ x)
            | diverge => exact absurd hr₂' (hnd₂ x)
            | ok v₂' =>
              refine ⟨.ok (kleeneAnd v₁ v₂'), ⟨.ok v₁, hr₁, .ok v₂', hr₂', rfl⟩,
                rys, Or.inr (Or.inr ⟨ys₁, hrxs, hrys⟩), ?_⟩
              cases rys with
              | err => exact hm
              | diverge => exact hm
              | ok ys₂ =>
                simp only [Outcomes.pure, Set.mem_singleton_iff] at hm ⊢
                by_cases hv₂ : v₂' = some true
                · simp only [hv₁, hv₂, kleeneAnd, ↓reduceIte] at hm ⊢; exact hm
                · have hk' : kleeneAnd v₁ v₂' ≠ some true := fun h =>
                    hv₂ ((kleeneAnd_eq_some_true_iff _ _).mp h).2
                  simp only [hk', hv₂, ↓reduceIte] at hm ⊢; exact hm
          · simp only [hv₁, ↓reduceIte] at hr
            have hk : kleeneAnd v₁ v₂ ≠ some true := fun h =>
              hv₁ ((kleeneAnd_eq_some_true_iff _ _).mp h).1
            refine ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
              r, Or.inr (Or.inr ⟨ys₁, hrxs, hr⟩), ?_⟩
            cases r with
            | err => rfl
            | diverge => rfl
            | ok ys₂ => simp only [hk, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff]

/-- `evalListFilter` of a Kleene conjunction equals two sequential filters when
the second predicate is total, error-free, and terminating. -/
private theorem evalListFilter_and {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x, .err ∉ p₂ x) (hnd₂ : ∀ x, .diverge ∉ p₂ x) :
    ∀ xs : List α,
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      (evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂
  | [] => by simp only [evalListFilter, Outcomes.bind_pure]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_and hp₂ hne₂ hnd₂ xs]
    ext r
    exact ⟨evalListFilter_and_cons_mp hne₂ hnd₂ x xs,
      evalListFilter_and_cons_mpr hp₂ hne₂ hnd₂ x xs⟩

/-- Filtering a bag by a Kleene conjunction equals filtering sequentially when
the second predicate is total, error-free, and terminating on every element. -/
theorem evalBagFilter_and {α : Type} (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)}
    (_hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x ∈ b, .err ∉ p₂ x) (hnd₂ : ∀ x ∈ b, .diverge ∉ p₂ x) :
    evalBagFilter b (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
      Outcomes.pure (kleeneAnd v₁ v₂)) =
    (evalBagFilter b p₁).bind fun b' => evalBagFilter b' p₂ := by
  refine Quotient.inductionOn b (fun xs hne₂ hnd₂ => ?_) hne₂ hnd₂
  -- Restrict `p₂` outside `xs` to a dummy error-free terminating predicate.
  let p₂' : α → Outcomes (Option Bool) := fun x =>
    if x ∈ xs then p₂ x else Outcomes.pure none
  have hp₂' : ∀ x, (p₂' x).Nonempty := fun x => by
    dsimp only [p₂']; split
    · exact hp₂ x
    · exact ⟨.ok none, rfl⟩
  have hne₂' : ∀ x, .err ∉ p₂' x := fun x => by
    dsimp only [p₂']; split
    · rename_i hx; exact hne₂ x (Multiset.mem_coe.mpr hx)
    · exact Outcomes.error_not_mem_pure _
  have hnd₂' : ∀ x, .diverge ∉ p₂' x := fun x => by
    dsimp only [p₂']; split
    · rename_i hx; exact hnd₂ x (Multiset.mem_coe.mpr hx)
    · exact Outcomes.diverge_not_mem_pure _
  change evalBagFilter (xs : Multiset α) _ = (evalBagFilter (xs : Multiset α) p₁).bind _
  rw [evalBagFilter_ofList, evalBagFilter_ofList, Outcomes.bind_map]
  have h1 : evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂' x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) :=
    evalListFilter_congr xs fun y hy => by simp only [p₂', hy, ↓reduceIte]
  rw [h1, evalListFilter_and hp₂' hne₂' hnd₂' xs, Outcomes.map_bind]
  ext r
  constructor <;> rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨ys, hys, hr⟩)
  · exact Or.inl ⟨rfl, herr⟩
  · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
  · refine Or.inr (Or.inr ⟨ys, hys, ?_⟩)
    dsimp only at hr ⊢
    rw [evalBagFilter_ofList]
    have h2 : evalListFilter ys p₂' = evalListFilter ys p₂ :=
      evalListFilter_congr ys fun z hz => by
        have hzx : z ∈ xs := (mem_of_ok_mem_evalListFilter xs hys z hz).1
        simp only [p₂', hzx, ↓reduceIte]
    rw [← h2]; exact hr
  · exact Or.inl ⟨rfl, herr⟩
  · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
  · refine Or.inr (Or.inr ⟨ys, hys, ?_⟩)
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
      (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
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

/-! ## A deterministic predicate -/

/-- Whether a deterministic three-valued evaluation succeeded with `TRUE`. -/
def isOkTrue : Outcome (Option Bool) → Bool
  | .ok (some true) => true
  | _ => false

/-- On a deterministic (singleton) predicate, `evalListFilter` returns
`{.err, .diverge}` if some element fails and some diverges, `Outcomes.err` if
only failures occur, `Outcomes.diverge` if only divergence occurs, or succeeds
with `List.filter`. -/
private theorem evalListFilter_singleton {α : Type} (f : α → Outcome (Option Bool)) :
    ∀ xs : List α,
      evalListFilter xs (fun x => {f x}) =
        if ∃ x ∈ xs, f x = .err then
          if ∃ x ∈ xs, f x = .diverge then {.err, .diverge} else Outcomes.err
        else if ∃ x ∈ xs, f x = .diverge then Outcomes.diverge
        else Outcomes.pure (xs.filter fun x => isOkTrue (f x))
  | [] => by
    simp only [evalListFilter, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
      List.filter_nil]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_singleton f xs]
    cases hfx : f x with
    | err =>
      have hex : ∃ y ∈ x :: xs, f y = .err := ⟨x, List.mem_cons_self, hfx⟩
      have hiff_d : (∃ y ∈ x :: xs, f y = .diverge) ↔ ∃ y ∈ xs, f y = .diverge := by
        simp only [List.mem_cons, exists_eq_or_imp, hfx, reduceCtorEq, false_or]
      simp only [hex, ↓reduceIte, hiff_d]
      by_cases hxe : ∃ y ∈ xs, f y = .err <;> by_cases hxd : ∃ y ∈ xs, f y = .diverge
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
    | diverge =>
      have hiff_e : (∃ y ∈ x :: xs, f y = .err) ↔ ∃ y ∈ xs, f y = .err := by
        simp only [List.mem_cons, exists_eq_or_imp, hfx, reduceCtorEq, false_or]
      have hdiv : ∃ y ∈ x :: xs, f y = .diverge := ⟨x, List.mem_cons_self, hfx⟩
      simp only [hiff_e, hdiv, ↓reduceIte]
      by_cases hxe : ∃ y ∈ xs, f y = .err <;> by_cases hxsd : ∃ y ∈ xs, f y = .diverge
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
    | ok v =>
      have hiff_e : (∃ y ∈ x :: xs, f y = .err) ↔ ∃ y ∈ xs, f y = .err := by
        simp only [List.mem_cons, exists_eq_or_imp, hfx, reduceCtorEq, false_or]
      have hiff_d : (∃ y ∈ x :: xs, f y = .diverge) ↔ ∃ y ∈ xs, f y = .diverge := by
        simp only [List.mem_cons, exists_eq_or_imp, hfx, reduceCtorEq, false_or]
      simp only [hiff_e, hiff_d]
      by_cases hxe : ∃ y ∈ xs, f y = .err <;> by_cases hxsd : ∃ y ∈ xs, f y = .diverge
      · simp only [hxe, hxsd, ↓reduceIte]
        change Outcomes.both (Outcomes.pure v) {.err, .diverge} _ = {.err, .diverge}
        rw [Outcomes.both_pure_left]
        ext r; constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rcases h with h | h <;> cases h
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · simp only [hxe, hxsd, ↓reduceIte]
        change Outcomes.both (Outcomes.pure v) Outcomes.err _ = Outcomes.err
        rw [Outcomes.both_pure_left, Outcomes.bind_err]
      · simp only [hxe, hxsd, ↓reduceIte]
        change Outcomes.both (Outcomes.pure v) Outcomes.diverge _ = Outcomes.diverge
        rw [Outcomes.both_pure_left, Outcomes.bind_diverge]
      · simp only [hxe, hxsd, ↓reduceIte, List.filter_cons, hfx]
        change Outcomes.both (Outcomes.pure v)
          (Outcomes.pure (xs.filter fun y => isOkTrue (f y))) _ = _
        rw [Outcomes.both_pure_left, Outcomes.bind_pure]
        by_cases hv : v = some true
        · simp only [hv, isOkTrue, ↓reduceIte]
        · have hok' : isOkTrue (.ok v) = false := by
            rcases v with _ | _ | _ <;> first | rfl | exact absurd rfl hv
          simp only [hv, hok', ↓reduceIte, Bool.false_eq_true]

/-- On a deterministic (singleton) predicate, `evalBagFilter` returns
`{.err, .diverge}` if some element fails and some diverges, `Outcomes.err` if
only failures occur, `Outcomes.diverge` if only divergence occurs, or
deterministically returns `b.filter`. -/
theorem evalBagFilter_singleton {α : Type} (b : Multiset α)
    (f : α → Outcome (Option Bool)) :
    evalBagFilter b (fun x => {f x}) =
      if ∃ x ∈ b, f x = .err then
        if ∃ x ∈ b, f x = .diverge then {.err, .diverge} else Outcomes.err
      else if ∃ x ∈ b, f x = .diverge then Outcomes.diverge
      else Outcomes.pure (b.filter fun x => isOkTrue (f x) = true) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter (xs : Multiset α) (fun x => {f x}) =
    if ∃ x ∈ (xs : Multiset α), f x = .err then
      if ∃ x ∈ (xs : Multiset α), f x = .diverge then {.err, .diverge} else Outcomes.err
    else if ∃ x ∈ (xs : Multiset α), f x = .diverge then Outcomes.diverge
    else Outcomes.pure ((xs : Multiset α).filter fun x => isOkTrue (f x) = true)
  rw [evalBagFilter_ofList, evalListFilter_singleton]
  simp only [Multiset.mem_coe]
  by_cases h : ∃ x ∈ xs, f x = .err <;> by_cases hd : ∃ x ∈ xs, f x = .diverge
  · simp only [h, hd, ↓reduceIte]
    ext r; constructor
    · rintro ⟨x, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨.err, Or.inl rfl, rfl⟩
      · exact ⟨.diverge, Or.inr rfl, rfl⟩
  · simp only [h, hd, ↓reduceIte, Outcomes.map_err]
  · simp only [h, hd, ↓reduceIte, Outcomes.map_diverge]
  · simp only [h, hd, ↓reduceIte, Outcomes.map_pure, Multiset.filter_coe, Bool.decide_eq_true]

/-- A filter whose predicate has the same single successful truth value on every
element keeps every element or none. -/
theorem evalBagFilter_const {α : Type} (b : Multiset α) (v : Option Bool) :
    evalBagFilter b (fun _ => Outcomes.pure v) =
      Outcomes.pure (if v = some true then b else 0) := by
  have h := evalBagFilter_singleton b fun _ => .ok v
  have hno : ¬ ∃ x ∈ b, (Outcome.ok v : Outcome (Option Bool)) = .err :=
    fun ⟨_, _, h⟩ => nomatch h
  have hnod : ¬ ∃ x ∈ b, (Outcome.ok v : Outcome (Option Bool)) = .diverge :=
    fun ⟨_, _, h⟩ => nomatch h
  simp only [hno, hnod, ↓reduceIte] at h
  refine h.trans ?_
  by_cases hv : v = some true
  · simp only [hv, isOkTrue, ↓reduceIte, Multiset.filter_true]
  · have hok : isOkTrue (.ok v) = false := by
      rcases v with _ | _ | _ <;> first | rfl | exact absurd rfl hv
    simp only [hok, hv, ↓reduceIte, Bool.false_eq_true, Multiset.filter_false]

/-! ## A filter as a map -/

private theorem evalListFilter_eq_join {α : Type} (F : α → Outcomes (Option Bool)) :
    ∀ xs : List α, (evalListFilter xs F).map Multiset.ofList =
      (evalListMap xs fun x => (F x).map fun t =>
        if t = some true then ({x} : Multiset α) else 0).map
        fun (l : List (Multiset α)) => Multiset.join (l : Multiset (Multiset α))
  | [] => by
    simp only [evalListFilter, evalListMap, Outcomes.map_pure, Multiset.coe_nil,
      Multiset.join_zero]
  | x :: xs => by
    rw [evalListFilter_cons_bag, evalListFilter_eq_join F xs, Outcomes.both_map_right]
    simp only [evalListMap, Outcomes.map_both, Outcomes.both_map_left, Outcomes.map_pure]
    congr 1; funext v l
    rw [← Multiset.cons_coe, Multiset.join_cons]
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Multiset.singleton_add]
    · simp only [hv, ↓reduceIte, zero_add]

/-- Filtering a bag is mapping each element to itself, once where the predicate
is `TRUE` and not at all elsewhere, and summing the results. This is how a join
that keeps or drops each left row (`semi`, `antiNA`) is read as a filter. -/
theorem evalBagFilter_eq_join {α : Type} (b : Multiset α) (F : α → Outcomes (Option Bool)) :
    evalBagFilter b F =
      (evalBagMap b fun x => (F x).map fun t =>
        if t = some true then ({x} : Multiset α) else 0).map Multiset.join := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter (xs : Multiset α) F = (evalBagMap (xs : Multiset α) _).map _
  rw [evalBagFilter_ofList, evalListFilter_eq_join, evalBagMap_ofList, Outcomes.map_map]
  rfl
