module

public import Sqlemma.Core.Bag

/-!
# Per-left-row joins

Facts about `DepKind.joinRows` (`Core/Plan.lean`) and the two combinators built
on it in `Core/Semantics.lean`, `overLists` and `evalPerLeftRow` (`SPEC.md` §6.3,
§6.4):

* `joinRows` reads its pairs only as a bag (`DepKind.joinRows_perm`), so it is a
  function of a bag (`DepKind.joinBag`), and the list a right bag is read through
  does not matter (`perLeftRow_eq_bag`);
* `Outcomes.Rel g` lifted through `overLists` and `evalPerLeftRow`;
* when they cannot fail (`error_not_mem_overLists`, `error_not_mem_evalPerLeftRow`);
* which rows a result holds and how many (`exists_of_ok_mem_perLeftRow`,
  `mem_of_ok_mem_evalPerLeftRow`, `card_le_one_of_ok_mem_evalPerLeftRow`,
  `le_of_ok_mem_evalPerLeftRow_semi` and its `anti` and `antiNA` twins).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## `joinRows` reads a bag -/

private theorem perm_any_eq {α : Type} {f : α → Bool} {l l' : List α} (h : l.Perm l') :
    l.any f = l'.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  simp only [h.mem_iff]

private theorem perm_all_eq {α : Type} {f : α → Bool} {l l' : List α} (h : l.Perm l') :
    l.all f = l'.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [h.mem_iff]

/-- `joinRows` depends on its pairs only as a bag: permuting them permutes its
output rows (or leaves its failure). -/
theorem DepKind.joinRows_perm {a b : Schema D} (k : DepKind) (x : Row D a)
    {ms ms' : List (Row D b × Option Bool)} (h : ms.Perm ms') :
    (k.joinRows x ms).map Multiset.ofList = (k.joinRows x ms').map Multiset.ofList := by
  have hf := h.filter (·.2 == some true)
  cases k with
  | inner =>
    exact congrArg Except.ok (Multiset.coe_eq_coe.mpr (hf.map _))
  | left =>
    simp only [DepKind.joinRows]
    generalize ms.filter (·.2 == some true) = A at hf ⊢
    generalize ms'.filter (·.2 == some true) = B at hf ⊢
    match A, B, hf with
    | [], [], _ => rfl
    | [], _ :: _, h => exact absurd h.length_eq (by simp only [List.length_nil,
        List.length_cons, Nat.right_eq_add, Nat.add_one_ne_zero, not_false_eq_true])
    | _ :: _, [], h => exact absurd h.length_eq (by simp only [List.length_nil,
        List.length_cons, Nat.add_one_ne_zero, not_false_eq_true])
    | _ :: _, _ :: _, h => exact congrArg Except.ok (Multiset.coe_eq_coe.mpr (h.map _))
  | semi => simp only [DepKind.joinRows, perm_any_eq h]
  | anti => simp only [DepKind.joinRows, perm_any_eq h]
  | antiNA => simp only [DepKind.joinRows, perm_all_eq h]
  | mark => simp only [DepKind.joinRows, Quant.truth_perm .any (h.map _)]
  | mark2 => simp only [DepKind.joinRows, perm_any_eq h]
  | single =>
    simp only [DepKind.joinRows]
    generalize ms.filter (·.2 == some true) = A at hf ⊢
    generalize ms'.filter (·.2 == some true) = B at hf ⊢
    match A, B, hf with
    | [], [], _ => rfl
    | [_], [_], h => rw [List.perm_singleton.mp h]
    | _ :: _ :: _, _ :: _ :: _, _ => rfl
    | [], _ :: _, h | _ :: _, [], h | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h =>
      exact absurd h.length_eq (by simp only [List.length_nil, List.length_cons]; omega)

/-- `joinRows` as a function of a bag of pairs (well defined by
`DepKind.joinRows_perm`), with its output read as a bag. -/
def DepKind.joinBag {a b : Schema D} (k : DepKind) (x : Row D a)
    (mb : Multiset (Row D b × Option Bool)) : Outcomes (Bag D (k.toJoin.out D a b)) :=
  Quotient.liftOn mb (fun ms => Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList))
    fun _ _ h => congrArg Outcomes.ofExcept (k.joinRows_perm x h)

/-- The outcomes of one left row `x` in `evalPerLeftRow`: its output rows, as a
bag. -/
def perLeftRow {a b : Schema D} (k : DepKind) (right : Row D a → Outcomes (Bag D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) (x : Row D a) :
    Outcomes (Bag D (k.toJoin.out D a b)) :=
  (right x).bind fun br =>
    overLists br fun ys =>
      (evalListMap ys fun y => (p x y).map ((y, ·))).bind fun ms =>
        Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList)

/-- `evalPerLeftRow` sums the outcomes of each left row. -/
theorem evalPerLeftRow_eq {a b : Schema D} (k : DepKind) (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalPerLeftRow k bl right p = (evalBagMap bl (perLeftRow k right p)).map Multiset.join :=
  rfl

/-- `overLists` of a function that reads its list only as a bag is that function
of the bag. -/
theorem overLists_eq {α β : Type} (b : Multiset α) (g : Multiset α → Outcomes β) :
    overLists b (fun xs => g xs) = g b := by
  ext r
  constructor
  · rintro ⟨xs, rfl, hr⟩
    exact hr
  · intro hr
    refine Quotient.inductionOn b (fun xs hr => ⟨xs, rfl, hr⟩) hr

/-- One left row's outcomes do not depend on the list its right bag is read
through: they are a function of the bag of right rows with their truth values. -/
theorem perLeftRow_eq_bag {a b : Schema D} (k : DepKind) (right : Row D a → Outcomes (Bag D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) (x : Row D a) :
    perLeftRow k right p x =
      (right x).bind fun br =>
        (evalBagMap br fun y => (p x y).map ((y, ·))).bind (k.joinBag x) := by
  simp only [perLeftRow]
  congr 1
  funext br
  have hlist : ∀ ys : List (Row D b),
      ((evalListMap ys fun y => (p x y).map ((y, ·))).bind fun ms =>
        Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList)) =
      (evalBagMap (ys : Multiset (Row D b)) fun y => (p x y).map ((y, ·))).bind (k.joinBag x) := by
    intro ys
    rw [evalBagMap_ofList, Outcomes.bind_map]
    rfl
  simp only [hlist]
  exact overLists_eq br fun mb => (evalBagMap mb fun y => (p x y).map ((y, ·))).bind (k.joinBag x)

/-! ## Relations -/

namespace Outcomes.Rel

/-- `overLists` preserves `Outcomes.Rel g`. -/
theorem overLists {α β : Type} {g : Guarantee} (b : Multiset α) {f₁ f₂ : List α → Outcomes β}
    (hf : ∀ xs, Outcomes.Rel g (f₁ xs) (f₂ xs)) :
    Outcomes.Rel g (Sqlemma.overLists b f₁) (Sqlemma.overLists b f₂) := by
  cases g with
  | equiv =>
    change Sqlemma.overLists b f₂ = Sqlemma.overLists b f₁
    simp only [Sqlemma.overLists, fun xs => (show f₂ xs = f₁ xs from hf xs)]
  | refines =>
    rintro r ⟨xs, hxs, hr⟩
    exact ⟨xs, hxs, hf xs hr⟩
  | refinesRemoveErr =>
    rintro hne r ⟨xs, hxs, hr⟩
    exact ⟨xs, hxs, hf xs (fun herr => hne ⟨xs, hxs, herr⟩) hr⟩

/-- `evalPerLeftRow` preserves `Outcomes.Rel g` in its right side and its
condition. -/
theorem evalPerLeftRow {a b : Schema D} {g : Guarantee} (k : DepKind) (bl : Bag D a)
    {right₁ right₂ : Row D a → Outcomes (Bag D b)}
    {p₁ p₂ : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, Outcomes.Rel g (right₁ x) (right₂ x))
    (hp : ∀ x y, Outcomes.Rel g (p₁ x y) (p₂ x y)) :
    Outcomes.Rel g (Sqlemma.evalPerLeftRow k bl right₁ p₁)
      (Sqlemma.evalPerLeftRow k bl right₂ p₂) :=
  map _ (evalBagMap bl fun x => bind (hr x) fun br => overLists br fun ys =>
    bind (evalListMap (fun y => map _ (hp x y)) ys) fun _ => refl g _)

end Outcomes.Rel

/-! ## Errors -/

/-- `overLists` of a function that cannot fail cannot fail. -/
theorem error_not_mem_overLists {α β : Type} {b : Multiset α} {f : List α → Outcomes β}
    (hf : ∀ xs, .error () ∉ f xs) : .error () ∉ overLists b f :=
  fun ⟨xs, _, herr⟩ => hf xs herr

/-- Only a `single` join fails on its own: on a left row with two matches. -/
theorem DepKind.joinRows_ne_error {a b : Schema D} {k : DepKind} (hk : k ≠ .single)
    (x : Row D a) (ms : List (Row D b × Option Bool)) : k.joinRows x ms ≠ .error () := by
  cases k with
  | left =>
    simp only [DepKind.joinRows]
    split <;> nofun
  | single => exact absurd rfl hk
  | _ => nofun

/-- A per-left-row join other than `single`, whose right side and condition cannot
fail, cannot fail. -/
theorem error_not_mem_evalPerLeftRow {a b : Schema D} {k : DepKind} (hk : k ≠ .single)
    (bl : Bag D a) {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, .error () ∉ right x) (hp : ∀ x y, .error () ∉ p x y) :
    .error () ∉ evalPerLeftRow k bl right p :=
  Outcomes.error_not_mem_map (error_not_mem_evalBagMap fun x =>
    Outcomes.error_not_mem_bind (hr x) fun _ _ => error_not_mem_overLists fun ys =>
      Outcomes.error_not_mem_bind
        (error_not_mem_evalListMap (fun y => Outcomes.error_not_mem_map (hp x y)) ys)
        fun ms _ herr => by
          simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
          cases hj : k.joinRows x ms with
          | error u => exact DepKind.joinRows_ne_error hk x ms hj
          | ok _ => rw [hj] at herr; cases herr)

/-! ## The rows of a result -/

/-- Each left row's output is `joinRows` on some outcome of the right side, read
through a list of pairs with one entry per right row. -/
theorem exists_of_ok_mem_perLeftRow {a b : Schema D} {k : DepKind}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {x : Row D a} {mi : Bag D (k.toJoin.out D a b)} (h : .ok mi ∈ perLeftRow k right p x) :
    ∃ br, .ok br ∈ right x ∧ ∃ ms : List (Row D b × Option Bool), ms.length = br.card ∧
      ∃ out, k.joinRows x ms = .ok out ∧ mi = (out : Multiset _) := by
  obtain ⟨br, hbr, ys, rfl, hms⟩ := Outcomes.ok_mem_bind.mp h
  obtain ⟨ms, hms, hout⟩ := Outcomes.ok_mem_bind.mp hms
  simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at hout
  refine ⟨_, hbr, ms, by rw [Multiset.coe_card, length_of_ok_mem_evalListMap hms], ?_⟩
  cases hj : k.joinRows x ms with
  | error u => rw [hj] at hout; cases hout
  | ok out =>
    rw [hj] at hout
    exact ⟨out, rfl, Except.ok.inj hout⟩

/-- Every output row of a per-left-row join is `joinRows` output for some left
row. -/
theorem mem_of_ok_mem_evalPerLeftRow {a b : Schema D} {k : DepKind} {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {bo : Bag D (k.toJoin.out D a b)} (h : .ok bo ∈ evalPerLeftRow k bl right p)
    {r : Row D (k.toJoin.out D a b)} (hr : r ∈ bo) :
    ∃ x ∈ bl, ∃ ms : List (Row D b × Option Bool), ∃ out, k.joinRows x ms = .ok out ∧ r ∈ out := by
  obtain ⟨m, hm, rfl⟩ := Outcomes.ok_mem_map.mp h
  obtain ⟨mi, hmi, hr⟩ := Multiset.mem_join.mp hr
  obtain ⟨x, hx, hxmi⟩ := exists_of_ok_mem_evalBagMap hm mi hmi
  obtain ⟨_, _, ms, _, out, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hxmi
  exact ⟨x, hx, ms, out, hj, Multiset.mem_coe.mp hr⟩

/-- A per-left-row join over at most one left row, each of whose outputs has at
most one row, has at most one row. -/
theorem card_le_one_of_ok_mem_evalPerLeftRow {a b : Schema D} {k : DepKind} {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {bo : Bag D (k.toJoin.out D a b)} (h : .ok bo ∈ evalPerLeftRow k bl right p)
    (hbl : bl.card ≤ 1)
    (hrow : ∀ x ∈ bl, ∀ mi, .ok mi ∈ perLeftRow k right p x → mi.card ≤ 1) : bo.card ≤ 1 := by
  obtain ⟨m, hm, rfl⟩ := Outcomes.ok_mem_map.mp h
  have hcard := card_of_ok_mem_evalBagMap hm
  rw [Multiset.card_join]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcard ▸ hbl : m.card ≤ 1) with h0 | h1
  · rw [Multiset.card_eq_zero.mp h0]
    simp only [Multiset.map_zero, Multiset.sum_zero, Nat.zero_le]
  · obtain ⟨mi, rfl⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨x, hx, hxmi⟩ := exists_of_ok_mem_evalBagMap hm mi (Multiset.mem_singleton_self mi)
    simpa only [Multiset.map_singleton, Multiset.sum_singleton] using hrow x hx mi hxmi

/-- A bag summed from per-element bags, each at most its element, is at most the
input bag. -/
private theorem join_le_of_ok_mem_evalBagMap {α : Type} {b : Multiset α}
    {f : α → Outcomes (Multiset α)} {m : Multiset (Multiset α)} (h : .ok m ∈ evalBagMap b f)
    (hf : ∀ x mi, .ok mi ∈ f x → mi ≤ {x}) : m.join ≤ b := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨l, hl, rfl⟩ := Outcomes.ok_mem_map.mp h
  clear h
  induction xs generalizing l with
  | nil =>
    cases Outcomes.ok_mem_pure.mp hl
    simp only [Multiset.coe_nil, Multiset.join_zero, le_refl]
  | cons x xs ih =>
    obtain ⟨mi, l', hmi, hl', hc⟩ := Outcomes.ok_mem_both.mp hl
    cases Outcomes.ok_mem_pure.mp hc
    rw [← Multiset.cons_coe, Multiset.join_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
    exact add_le_add (hf x mi hmi) (ih l' hl')

/-- The output of a `semi`, `anti` or `antiNA` join for one left row is that row or
nothing. -/
private theorem coe_le_singleton {α : Type} {x : α} {out : List α} (h : out = [x] ∨ out = []) :
    (out : Multiset α) ≤ {x} := by
  rcases h with rfl | rfl
  · exact le_refl _
  · exact Multiset.zero_le _

/-- A `semi` join outputs a sub-bag of its left input. -/
theorem le_of_ok_mem_evalPerLeftRow_semi {a b : Schema D} {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {bo : Bag D a} (h : .ok bo ∈ evalPerLeftRow .semi bl right p) : bo ≤ bl := by
  obtain ⟨m, hm, rfl⟩ := Outcomes.ok_mem_map.mp h
  refine join_le_of_ok_mem_evalBagMap hm fun x mi hmi => ?_
  obtain ⟨_, _, ms, _, out, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hmi
  refine coe_le_singleton ?_
  have hout := (Except.ok.inj hj).symm
  split at hout
  · exact .inl hout
  · exact .inr hout

/-- An `anti` join outputs a sub-bag of its left input. -/
theorem le_of_ok_mem_evalPerLeftRow_anti {a b : Schema D} {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {bo : Bag D a} (h : .ok bo ∈ evalPerLeftRow .anti bl right p) : bo ≤ bl := by
  obtain ⟨m, hm, rfl⟩ := Outcomes.ok_mem_map.mp h
  refine join_le_of_ok_mem_evalBagMap hm fun x mi hmi => ?_
  obtain ⟨_, _, ms, _, out, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hmi
  refine coe_le_singleton ?_
  have hout := (Except.ok.inj hj).symm
  split at hout
  · exact .inr hout
  · exact .inl hout

/-- An `antiNA` join outputs a sub-bag of its left input. -/
theorem le_of_ok_mem_evalPerLeftRow_antiNA {a b : Schema D} {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    {bo : Bag D a} (h : .ok bo ∈ evalPerLeftRow .antiNA bl right p) : bo ≤ bl := by
  obtain ⟨m, hm, rfl⟩ := Outcomes.ok_mem_map.mp h
  refine join_le_of_ok_mem_evalBagMap hm fun x mi hmi => ?_
  obtain ⟨_, _, ms, _, out, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hmi
  refine coe_le_singleton ?_
  have hout := (Except.ok.inj hj).symm
  split at hout
  · exact .inl hout
  · exact .inr hout

end Sqlemma
