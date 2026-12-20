module

public import Sqlemma.Core.BagFilter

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
    (hf : ∀ xs, .err ∉ f xs) : .err ∉ overLists b f :=
  fun ⟨xs, _, herr⟩ => hf xs herr

/-- `overLists` of a function that cannot diverge cannot diverge. -/
theorem diverge_not_mem_overLists {α β : Type} {b : Multiset α} {f : List α → Outcomes β}
    (hf : ∀ xs, .diverge ∉ f xs) : .diverge ∉ overLists b f :=
  fun ⟨xs, _, hdiv⟩ => hf xs hdiv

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
    (hr : ∀ x, .err ∉ right x) (hp : ∀ x y, .err ∉ p x y) :
    .err ∉ evalPerLeftRow k bl right p :=
  Outcomes.error_not_mem_map (error_not_mem_evalBagMap fun x =>
    Outcomes.error_not_mem_bind (hr x) fun _ _ => error_not_mem_overLists fun ys =>
      Outcomes.error_not_mem_bind
        (error_not_mem_evalListMap (fun y => Outcomes.error_not_mem_map (hp x y)) ys)
        fun ms _ herr => by
          simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
          cases hj : k.joinRows x ms with
          | error u => exact DepKind.joinRows_ne_error hk x ms hj
          | ok _ => rw [hj] at herr; cases herr)

/-- A per-left-row join (any kind, including `single`) whose right side and
condition cannot diverge cannot diverge. -/
theorem diverge_not_mem_evalPerLeftRow {a b : Schema D} (k : DepKind)
    (bl : Bag D a) {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, .diverge ∉ right x) (hp : ∀ x y, .diverge ∉ p x y) :
    .diverge ∉ evalPerLeftRow k bl right p :=
  Outcomes.diverge_not_mem_map (diverge_not_mem_evalBagMap fun x =>
    Outcomes.diverge_not_mem_bind (hr x) fun _ _ => diverge_not_mem_overLists fun ys =>
      Outcomes.diverge_not_mem_bind
        (diverge_not_mem_evalListMap (fun y => Outcomes.diverge_not_mem_map (hp x y)) ys)
        fun _ms _ => Outcomes.diverge_not_mem_ofExcept _)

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
    exact ⟨out, rfl, Outcome.ok.inj hout⟩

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

/-! ## Joins read through the truth values of their condition

A `semi`, `antiNA` or `mark` join's output for a left row depends only on the
list of its condition's truth values over the right rows, so it is a map of
those truth values' outcomes (`perLeftRow_eq_map`); and those are what a
quantified subquery combines (`evalQuant_eq_map`). This is how a filter on a
quantified subquery is read as a dependent join (`Laws/Subquery.lean`). -/

/-- Mapping `overLists` maps each of its branches. -/
theorem map_overLists {α β γ : Type} (b : Multiset α) (f : List α → Outcomes β) (g : β → γ) :
    (overLists b f).map g = overLists b fun xs => (f xs).map g := by
  ext r
  constructor
  · rintro ⟨o, ⟨xs, hxs, ho⟩, rfl⟩
    exact ⟨xs, hxs, o, ho, rfl⟩
  · rintro ⟨xs, hxs, o, ho, rfl⟩
    exact ⟨o, ⟨xs, hxs, ho⟩, rfl⟩

/-- Binding over `overLists` binds each list presentation's outcome set. -/
theorem bind_overLists {α β γ : Type} (b : Multiset α) (f : List α → Outcomes β)
    (g : β → Outcomes γ) :
    (overLists b f).bind g = overLists b fun xs => (f xs).bind g := by
  ext r
  constructor
  · rintro (⟨rfl, xs, hxs, herr⟩ | ⟨rfl, xs, hxs, hdiv⟩ | ⟨y, ⟨xs, hxs, hy⟩, hr⟩)
    · exact ⟨xs, hxs, Or.inl ⟨rfl, herr⟩⟩
    · exact ⟨xs, hxs, Or.inr (Or.inl ⟨rfl, hdiv⟩)⟩
    · exact ⟨xs, hxs, Or.inr (Or.inr ⟨y, hy, hr⟩)⟩
  · rintro ⟨xs, hxs, ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨y, hy, hr⟩⟩
    · exact Or.inl ⟨rfl, xs, hxs, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, xs, hxs, hdiv⟩)
    · exact Or.inr (Or.inr ⟨y, ⟨xs, hxs, hy⟩, hr⟩)

/-- A quantifier combines the list of its predicate's truth values over the
subquery's rows. -/
theorem evalQuant_eq_map {α : Type} (k : Quant) (b : Multiset α) (p : α → Outcomes (Option Bool)) :
    evalQuant k b p = (overLists b fun xs => evalListMap xs p).map k.truth := by
  rw [map_overLists]
  rfl

/-- One left row's outcomes, for a kind whose output depends only on the truth
values of the condition (through `Φ`), are `Φ` of the outcomes of that list of
truth values. -/
theorem perLeftRow_eq_map {a b : Schema D} (k : DepKind) (right : Row D a → Outcomes (Bag D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) (x : Row D a)
    (Φ : List (Option Bool) → Bag D (k.toJoin.out D a b))
    (hk : ∀ ms : List (Row D b × Option Bool),
      (k.joinRows x ms).map Multiset.ofList = .ok (Φ (ms.map (·.2)))) :
    perLeftRow k right p x =
      ((right x).bind fun br => overLists br fun ys => evalListMap ys (p x)).map Φ := by
  simp only [perLeftRow, Outcomes.map_bind, map_overLists]
  congr 1; funext br; congr 1; funext ys
  have hpure : ∀ ms : List (Row D b × Option Bool),
      Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList) =
        Outcomes.pure (Φ (ms.map (·.2))) := fun ms => by
    rw [hk]; rfl
  simp only [hpure, Outcomes.bind_pure_comp]
  rw [← map_snd_evalListMap (p x) ys, Outcomes.map_map]
  rfl

/-- `ANY` is `TRUE` exactly when some truth value is `TRUE`. -/
theorem Quant.truth_any_eq_some_true :
    ∀ ts : List (Option Bool), Quant.truth .any ts = some true ↔ ts.any (· == some true) = true
  | [] => by decide
  | t :: ts => by
    have ih := Quant.truth_any_eq_some_true ts
    simp only [Quant.truth, List.foldr_cons, List.any_cons, Bool.or_eq_true] at ih ⊢
    rw [← ih]
    generalize List.foldr kleeneOr (some false) ts = r
    rcases t with _ | _ | _ <;> rcases r with _ | _ | _ <;> decide

/-- `ANY` is `FALSE` exactly when every truth value is `FALSE`. -/
theorem Quant.truth_any_eq_some_false :
    ∀ ts : List (Option Bool), Quant.truth .any ts = some false ↔ ts.all (· == some false) = true
  | [] => by decide
  | t :: ts => by
    have ih := Quant.truth_any_eq_some_false ts
    simp only [Quant.truth, List.foldr_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [← ih]
    generalize List.foldr kleeneOr (some false) ts = r
    rcases t with _ | _ | _ <;> rcases r with _ | _ | _ <;> decide

/-- De Morgan for quantifiers: `ALL` of the truth values is the negation of `ANY`
of their negations. -/
theorem Quant.truth_all_eq :
    ∀ ts : List (Option Bool),
      Quant.truth .all ts = (Quant.truth .any (ts.map (Option.map (!·)))).map (!·)
  | [] => rfl
  | t :: ts => by
    have ih := Quant.truth_all_eq ts
    simp only [Quant.truth, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih]
    generalize List.foldr kleeneOr (some false) (List.map (Option.map (!·)) ts) = r
    rcases t with _ | _ | _ <;> rcases r with _ | _ | _ <;> decide

/-- A `semi` join keeps a left row exactly when its condition's `ANY` over the
right rows is `TRUE`: it is a filter on that quantifier. -/
theorem evalPerLeftRow_semi {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalPerLeftRow .semi bl right p =
      evalBagFilter bl fun x =>
        ((right x).bind fun br => overLists br fun ys => evalListMap ys (p x)).map
          (Quant.truth .any) := by
  rw [evalPerLeftRow_eq, evalBagFilter_eq_join]
  congr 2; funext x
  rw [Outcomes.map_map]
  refine perLeftRow_eq_map .semi right p x _ fun ms => ?_
  have h := Quant.truth_any_eq_some_true (ms.map (·.2))
  simp only [List.any_map] at h
  simp only [DepKind.joinRows, Function.comp_apply]
  by_cases hm : ms.any (fun m => m.2 == some true) = true
  · simp only [hm, ↓reduceIte, h.mpr hm]; rfl
  · simp only [hm, ↓reduceIte, Bool.false_eq_true, mt h.mp hm]; rfl

/-- An `antiNA` join keeps a left row exactly when its condition's `ANY` over the
right rows is `FALSE`: it is a filter on the negated quantifier. -/
theorem evalPerLeftRow_antiNA {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalPerLeftRow .antiNA bl right p =
      evalBagFilter bl fun x =>
        ((right x).bind fun br => overLists br fun ys => evalListMap ys (p x)).map
          fun ts => (Quant.truth .any ts).map (!·) := by
  rw [evalPerLeftRow_eq, evalBagFilter_eq_join]
  congr 2; funext x
  rw [Outcomes.map_map]
  refine perLeftRow_eq_map .antiNA right p x _ fun ms => ?_
  have h := Quant.truth_any_eq_some_false (ms.map (·.2))
  simp only [List.all_map] at h
  have hn : ∀ t : Option Bool, t.map (!·) = some true ↔ t = some false := by
    intro t; rcases t with _ | _ | _ <;> decide
  simp only [DepKind.joinRows, Function.comp_apply, hn]
  by_cases hm : ms.all (fun m => m.2 == some false) = true
  · simp only [hm, ↓reduceIte, h.mpr hm]; rfl
  · simp only [hm, ↓reduceIte, Bool.false_eq_true, mt h.mp hm]; rfl

/-- A `mark` join appends to each left row its condition's `ANY` over the right
rows. -/
theorem perLeftRow_mark {a b : Schema D} (right : Row D a → Outcomes (Bag D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) (x : Row D a) :
    perLeftRow .mark right p x =
      ((right x).bind fun br => overLists br fun ys => evalListMap ys (p x)).map
        fun ts => {Row.append x (.cons (ofTruth (Quant.truth .any ts)) .nil)} :=
  perLeftRow_eq_map .mark right p x _ fun _ => rfl

/-! ## Joins that evaluate their right side once

A `join` passes the same right bag to every left row. For `inner` and `left`,
whose `eval` clauses are a filtered product and `evalOuterJoin`, these lemmas show
that this is the per-left-row reading (`evalPerLeftRow`) too; the `left` case is
`evalOuterJoin_false_eq` in `Core/OuterJoin.lean`. -/

/-- Pairing each element with its outcome is zipping the list with its outcomes. -/
theorem map_zip_evalListMap {α β : Type} (f : α → Outcomes β) :
    ∀ xs : List α, (evalListMap xs f).map xs.zip = evalListMap xs fun x => (f x).map (x, ·)
  | [] => by simp only [evalListMap, Outcomes.map_pure, List.zip_nil_left]
  | x :: xs => by
    simp only [evalListMap, ← map_zip_evalListMap f xs, Outcomes.map_both, Outcomes.both_map_left,
      Outcomes.both_map_right, Outcomes.map_pure, List.zip_cons_cons]

/-- One left row of a join, as a function of the list of right rows with their
truth values, when its output never fails. -/
theorem perLeftRow_pure_eq {a b : Schema D} (k : DepKind) (rs : List (Row D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) (x : Row D a)
    (Φ : List (Row D b × Option Bool) → Bag D (k.toJoin.out D a b))
    (hk : ∀ ms, (k.joinRows x ms).map Multiset.ofList = .ok (Φ ms)) :
    perLeftRow k (fun _ => Outcomes.pure (rs : Bag D b)) p x =
      (evalListMap rs (p x)).map fun ts => Φ (rs.zip ts) := by
  rw [perLeftRow_eq_bag, Outcomes.bind_pure, evalBagMap_ofList, Outcomes.bind_map]
  have hpure : ∀ ms : List (Row D b × Option Bool),
      k.joinBag x (ms : Multiset _) = Outcomes.pure (Φ ms) := fun ms => by
    change Outcomes.ofExcept _ = _
    rw [hk]; rfl
  simp only [hpure, Outcomes.bind_pure_comp]
  rw [← map_zip_evalListMap, Outcomes.map_map]
  rfl

private theorem coe_filter_map_eq_join {a b : Schema D} (x : Row D a) :
    ∀ ms : List (Row D b × Option Bool),
      (((ms.filter (·.2 == some true)).map fun m => Row.append x m.1 : List _) :
          Bag D (a ++ b)) =
        Multiset.join ((ms.map fun m =>
          if m.2 = some true then ({Row.append x m.1} : Bag D (a ++ b)) else 0 : List _) :
            Multiset (Bag D (a ++ b)))
  | [] => rfl
  | m :: ms => by
    have ih := coe_filter_map_eq_join x ms
    by_cases hm : m.2 = some true
    · simp only [List.filter_cons, hm, beq_self_eq_true, ↓reduceIte, List.map_cons,
        ← Multiset.cons_coe, Multiset.join_cons, ih, Multiset.singleton_add]
    · have hm' : (m.2 == some true) = false := by
        rcases m with ⟨_, _ | _ | _⟩ <;> first | rfl | exact absurd rfl hm
      simp only [List.filter_cons, hm', hm, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        ← Multiset.cons_coe, Multiset.join_cons, ih, zero_add]

/-- One left row of an `inner` join over a right bag evaluated once is the filter
of the row joined with every right row. -/
theorem perLeftRow_inner {a b : Schema D} (br : Bag D b)
    (Q : Row D (a ++ b) → Outcomes (Option Bool)) (x : Row D a) :
    perLeftRow .inner (fun _ => Outcomes.pure br) (fun x y => Q (Row.append x y)) x =
      evalBagFilter (br.map (Row.append x)) Q := by
  refine Quotient.inductionOn br fun rs => ?_
  change perLeftRow .inner (fun _ => Outcomes.pure (rs : Bag D b)) _ x =
    evalBagFilter ((rs : Bag D b).map (Row.append x)) Q
  have hR : (evalListMap rs fun y => (Q (Row.append x y)).map fun t =>
        if t = some true then ({Row.append x y} : Bag D (a ++ b)) else 0) =
      ((evalListMap rs fun y => Q (Row.append x y)).map rs.zip).map (List.map fun m =>
        if m.2 = some true then ({Row.append x m.1} : Bag D (a ++ b)) else 0) := by
    rw [map_zip_evalListMap, map_evalListMap]
    simp only [Outcomes.map_map]
    rfl
  rw [perLeftRow_pure_eq .inner rs _ x _ fun _ => rfl, evalBagFilter_eq_join, evalBagMap_map,
    evalBagMap_ofList, hR]
  simp only [Outcomes.map_map]
  congr 1; funext ts
  exact coe_filter_map_eq_join x (rs.zip ts)

/-- Filtering a sum of bags indexed by a bag is summing the filters, when the
predicate is total. -/
theorem evalBagFilter_bind {α β : Type} (bl : Multiset α) (g : α → Multiset β)
    {Q : β → Outcomes (Option Bool)} (hQ : ∀ z, (Q z).Nonempty) :
    evalBagFilter (bl.bind g) Q =
      (evalBagMap bl fun x => evalBagFilter (g x) Q).map Multiset.join := by
  refine Quotient.inductionOn bl fun ls => ?_
  change evalBagFilter ((ls : Multiset α).bind g) Q = (evalBagMap (ls : Multiset α) _).map _
  rw [evalBagMap_ofList]
  induction ls with
  | nil =>
    rw [Multiset.coe_nil, Multiset.zero_bind, ← Multiset.coe_nil, evalBagFilter_ofList]
    simp only [evalListFilter, evalListMap, Outcomes.map_pure]
    rfl
  | cons x ls ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, evalBagFilter_add _ _ hQ, ih]
    simp only [evalListMap, Outcomes.map_both, Outcomes.map_map, Outcomes.map_pure,
      Outcomes.both_map_right, Function.comp_apply, ← Multiset.cons_coe, Multiset.join_cons]

/-- An `inner` join over a right bag evaluated once, read one left row at a time,
is the filtered product of its `eval` clause. -/
theorem evalBagFilter_product_eq {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    {Q : Row D (a ++ b) → Outcomes (Option Bool)} (hQ : ∀ z, (Q z).Nonempty) :
    evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) Q =
      evalPerLeftRow .inner bl (fun _ => Outcomes.pure br) fun x y => Q (Row.append x y) := by
  have hprod : ((bl.product br).map fun xy => Row.append xy.1 xy.2) =
      bl.bind fun x => br.map (Row.append x) := by
    simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [hprod, evalBagFilter_bind _ _ hQ, evalPerLeftRow_eq]
  congr 2; funext x
  exact (perLeftRow_inner br Q x).symm

end Sqlemma
