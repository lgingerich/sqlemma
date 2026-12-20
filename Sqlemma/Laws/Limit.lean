module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Core.Bag
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.Outcomes
public import Sqlemma.Core.OutcomesRel
public import Sqlemma.Rewrite.Limit

/-!
# `LIMIT` laws and rule soundness

Proves the `Plan.limit` rewrite laws (`SPEC.md` §6.5, §8.1, §12) and the
soundness of `Rewrite/Limit.lean`:

* `limit_zero` / `limit_zero_equiv`: `limit p keys (some 0) offset → ∅`
  (`Equiv` when `p.ErrorFree`, `RefinesRemoveErr` otherwise).
* `limit_none_zero`: `limit p keys none 0 → p` (`Equiv`).
* `limit_project` / `limit_project_equiv`:
  `limit (π[es](p)) keys fetch offset → π[es](limit p keys' fetch offset)` when
  `pullSortKeys es keys = some keys'` (`Equiv` when `es.ErrorFree`,
  `RefinesRemoveErr` otherwise).
* `limit_push_union_all`: pushes `LIMIT n OFFSET k` into both branches of
  `UNION ALL` as `LIMIT (n + k) OFFSET 0` (`Equiv`).
* `limit_tiebreak`: refining the sort keys by appending tie-breakers
  `keys ++ extra` refines the outcome set (`Refines`).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Sorting and outcome helpers -/

private def limitSortRows {s : Schema D} (keys : List (SortKey s))
    (xs : List (Row D s)) : List (Row D s) :=
  xs.mergeSort (fun x y => cmpRows keys x y != .gt)

private theorem limitSortRows_perm {s : Schema D} (keys : List (SortKey s))
    (xs : List (Row D s)) : (limitSortRows keys xs).Perm xs :=
  List.mergeSort_perm xs _

private theorem limitSortRows_pairwise [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (xs : List (Row D s)) :
    (limitSortRows keys xs).Pairwise (fun x y => cmpRows keys x y ≠ .gt) := by
  have h := List.pairwise_mergeSort (le := fun x y => cmpRows keys x y != .gt)
    (fun a b c hab hbc => by
      simp only [bne_iff_ne, ne_eq] at hab hbc ⊢
      exact cmpRows_le_trans keys a b c hab hbc)
    (fun a b => cmpRows_le_total keys a b)
    xs
  exact h.imp fun hxy => by
    simp only [bne_iff_ne, ne_eq] at hxy
    exact hxy

private theorem limitOutcomes_nonempty [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (fetch : Option Nat) (offset : Nat) (b : Bag D s) :
    (limitOutcomes keys fetch offset b).Nonempty := by
  let xs := limitSortRows keys b.toList
  have hbag : (xs : Bag D s) = b := by
    rw [Multiset.coe_eq_coe.mpr (limitSortRows_perm keys b.toList), Multiset.coe_toList]
  exact ⟨.ok (sliceRows offset fetch xs : Bag D s),
    xs, hbag, limitSortRows_pairwise keys b.toList, rfl⟩

private theorem error_not_mem_limitOutcomes {s : Schema D}
    (keys : List (SortKey s)) (fetch : Option Nat) (offset : Nat) (b : Bag D s) :
    .err ∉ limitOutcomes keys fetch offset b := by
  rintro ⟨_, _, _, h⟩
  cases h

private theorem diverge_not_mem_limitOutcomes {s : Schema D}
    (keys : List (SortKey s)) (fetch : Option Nat) (offset : Nat) (b : Bag D s) :
    .diverge ∉ limitOutcomes keys fetch offset b := by
  rintro ⟨_, _, _, h⟩
  cases h

private theorem sliceRows_some_zero {α : Type} (offset : Nat) (xs : List α) :
    sliceRows offset (some 0) xs = [] := by
  simp only [sliceRows, List.take_zero]

private theorem sliceRows_none_zero {α : Type} (xs : List α) :
    sliceRows 0 none xs = xs := by
  simp only [sliceRows, List.drop_zero]

private theorem sliceRows_map {α β : Type} (offset : Nat) (fetch : Option Nat)
    (f : α → β) (xs : List α) :
    sliceRows offset fetch (xs.map f) = (sliceRows offset fetch xs).map f := by
  simp only [sliceRows]
  cases fetch with
  | none => exact (List.map_drop (f := f) (i := offset) (l := xs)).symm
  | some n => simp only [List.map_take, List.map_drop]

private theorem sliceRows_take_eq {α : Type} (offset n : Nat) (xs : List α) :
    sliceRows offset (some n) xs = (xs.take (n + offset)).drop offset := by
  simp only [sliceRows, List.drop_take, Nat.add_sub_cancel]

private theorem outcomes_both_bind_left {α β γ δ : Type}
    (ox : Outcomes α) (f : α → Outcomes β) (oy : Outcomes γ)
    (g : β → γ → Outcomes δ) (hf : ∀ a, (f a).Nonempty)
    (hfe : ∀ a, .err ∉ f a) (hfd : ∀ a, .diverge ∉ f a) :
    Outcomes.both (ox.bind f) oy g =
      Outcomes.both ox oy fun a c => (f a).bind fun b => g b c := by
  ext o
  constructor
  · rintro ⟨rb, hrb, rc, hrc, ho⟩
    rcases hrb with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨a, ha, hfa⟩
    · exact ⟨.err, herr, rc, hrc, by cases rc <;> exact ho⟩
    · exact ⟨.diverge, hdiv, rc, hrc, by cases rc <;> exact ho⟩
    · cases rb with
      | err => exact absurd hfa (hfe a)
      | diverge => exact absurd hfa (hfd a)
      | ok b =>
        cases rc with
        | err => exact ⟨.ok a, ha, .err, hrc, ho⟩
        | diverge => exact ⟨.ok a, ha, .diverge, hrc, ho⟩
        | ok c => exact ⟨.ok a, ha, .ok c, hrc, Or.inr (Or.inr ⟨b, hfa, ho⟩)⟩
  · rintro ⟨ra, hra, rc, hrc, ho⟩
    cases ra with
    | err =>
      exact ⟨.err, Or.inl ⟨rfl, hra⟩, rc, hrc, by cases rc <;> exact ho⟩
    | diverge =>
      exact ⟨.diverge, Or.inr (Or.inl ⟨rfl, hra⟩), rc, hrc, by cases rc <;> exact ho⟩
    | ok a =>
      cases rc with
      | err =>
        obtain ⟨rb, hrb⟩ := hf a
        cases rb with
        | err => exact absurd hrb (hfe a)
        | diverge => exact absurd hrb (hfd a)
        | ok b => exact ⟨.ok b, Or.inr (Or.inr ⟨a, hra, hrb⟩), .err, hrc, ho⟩
      | diverge =>
        obtain ⟨rb, hrb⟩ := hf a
        cases rb with
        | err => exact absurd hrb (hfe a)
        | diverge => exact absurd hrb (hfd a)
        | ok b => exact ⟨.ok b, Or.inr (Or.inr ⟨a, hra, hrb⟩), .diverge, hrc, ho⟩
      | ok c =>
        rcases ho with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hgb⟩
        · exact absurd herr (hfe a)
        · exact absurd hdiv (hfd a)
        · exact ⟨.ok b, Or.inr (Or.inr ⟨a, hra, hb⟩), .ok c, hrc, hgb⟩

private theorem outcomes_both_bind_right {α β γ δ : Type}
    (ox : Outcomes α) (oy : Outcomes β) (f : β → Outcomes γ)
    (g : α → γ → Outcomes δ) (hf : ∀ b, (f b).Nonempty)
    (hfe : ∀ b, .err ∉ f b) (hfd : ∀ b, .diverge ∉ f b) :
    Outcomes.both ox (oy.bind f) g =
      Outcomes.both ox oy fun a b => (f b).bind fun c => g a c := by
  rw [Outcomes.both_comm, outcomes_both_bind_left oy f ox (fun c a => g a c) hf hfe hfd,
    Outcomes.both_comm]

/-! ## `limit_zero` and `limit_none_zero` -/

private theorem limitOutcomes_some_zero [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (offset : Nat) (b : Bag D s) :
    limitOutcomes keys (some 0) offset b = Outcomes.pure 0 := by
  ext o
  simp only [Outcomes.pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨xs, _, _, rfl⟩
    simp only [sliceRows_some_zero, Multiset.coe_nil]
  · rintro rfl
    obtain ⟨_, xs, hbag, hpw, rfl⟩ := limitOutcomes_nonempty keys (some 0) offset b
    exact ⟨xs, hbag, hpw, by simp only [sliceRows_some_zero, Multiset.coe_nil]⟩

/-- `LIMIT 0` is `RefinesRemoveErr` with the empty `values` plan when `p` terminates. -/
theorem limit_zero [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (keys : List (SortKey s)) (offset : Nat) (hterm : p.Terminates C) :
    RefinesRemoveErr C (.limit p keys (some 0) offset) (.values .nil) := by
  intro M hM ρ hnoerr o ho
  simp only [eval, evalRows, Outcomes.pure, Set.mem_singleton_iff] at ho
  subst ho
  simp only [eval] at hnoerr ⊢
  obtain ⟨x, hx⟩ := eval_nonempty M ρ p
  cases x with
  | err => exact absurd (Or.inl ⟨rfl, hx⟩) hnoerr
  | diverge => exact absurd hx (hterm M hM ρ)
  | ok b =>
    refine Or.inr (Or.inr ⟨b, hx, ?_⟩)
    rw [limitOutcomes_some_zero]
    rfl

/-- When `p` is `ErrorFree` and terminates, `LIMIT 0` is `Equiv` to the empty `values` plan. -/
theorem limit_zero_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (keys : List (SortKey s)) (offset : Nat)
    (hef : p.ErrorFree C) (hterm : p.Terminates C) :
    Equiv C (.limit p keys (some 0) offset) (.values .nil) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, evalRows]
  have hno : .err ∉ eval M ρ p := hef M hM ρ
  have hnd : .diverge ∉ eval M ρ p := hterm M hM ρ
  ext o
  simp only [Outcomes.pure, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    obtain ⟨x, hx⟩ := eval_nonempty M ρ p
    cases x with
    | err => exact absurd hx hno
    | diverge => exact absurd hx hnd
    | ok b =>
      refine Or.inr (Or.inr ⟨b, hx, ?_⟩)
      rw [limitOutcomes_some_zero]
      rfl
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, _, hb⟩)
    · exact absurd herr hno
    · exact absurd hdiv hnd
    · rw [limitOutcomes_some_zero] at hb
      exact hb

/-- Soundness of `limitZero`. -/
theorem limitZero_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : limitZero p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | limit p' keys fetch offset =>
    cases fetch with
    | none => cases h
    | some n =>
      cases n with
      | zero =>
        simp only [limitZero] at h
        split at h
        · rename_i hef
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact limit_zero_equiv p' keys offset (Plan.errorFree_sound hef)
            (Plan.terminates_sound (p'.errorFree_terminates hef))
        · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          exact limit_zero p' keys offset (Plan.terminates_sound ht)
      | succ _ => cases h
  | _ => cases h

private theorem limitOutcomes_none_zero [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (b : Bag D s) :
    limitOutcomes keys none 0 b = Outcomes.pure b := by
  ext o
  simp only [Outcomes.pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨xs, hbag, _, rfl⟩
    rw [sliceRows_none_zero, hbag]
  · rintro rfl
    obtain ⟨_, xs, hbag, hpw, rfl⟩ := limitOutcomes_nonempty keys none 0 b
    exact ⟨xs, hbag, hpw, by rw [sliceRows_none_zero, hbag]⟩

/-- Dropping a vacuous inner `limit` (`fetch = none`, `offset = 0`) is `Equiv`. -/
theorem limit_none_zero [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (keys : List (SortKey s)) :
    Equiv C (.limit p keys none 0) p := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval]
  have hcongr : limitOutcomes keys none 0 = Outcomes.pure := by
    funext b; exact limitOutcomes_none_zero keys b
  rw [hcongr, Outcomes.bind_pure_self]

/-- Soundness of `limitNoneZero`. -/
theorem limitNoneZero_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : limitNoneZero p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | limit p' keys fetch offset =>
    cases fetch with
    | some _ => cases h
    | none =>
      cases offset with
      | zero =>
        simp only [limitNoneZero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact limit_none_zero p' keys
      | succ _ => cases h
  | _ => cases h

/-! ## `limit_project` -/

private theorem evalEs_get_mem {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {ts : Schema D} {t : D.Ty} (es : Exprs D Γ ts) (c : Col ts t)
    {out : Row D ts} (h : .ok out ∈ evalEs M ρ es) :
    .ok (out.get c) ∈ evalE M ρ (es.get c) := by
  induction c with
  | here =>
    cases es with
    | cons e es' =>
      obtain ⟨x, xs, hx, _, heq⟩ := Outcomes.ok_mem_both.mp h
      cases Outcomes.ok_mem_pure.mp heq
      exact hx
  | there c' ih =>
    cases es with
    | cons e es' =>
      obtain ⟨x, xs, _, hxs, heq⟩ := Outcomes.ok_mem_both.mp h
      cases Outcomes.ok_mem_pure.mp heq
      exact ih es' hxs

private theorem pullThroughExprs_cmpVal {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {s ts : Schema D} (es : Exprs D (.row s :: Γ) ts) (k : SortKey ts) (k' : SortKey s)
    (hp : k.pullThroughExprs es = some k') {x y : Row D s} {ox oy : Row D ts}
    (hx : .ok ox ∈ evalEs M (.row x ρ) es) (hy : .ok oy ∈ evalEs M (.row y ρ) es) :
    k.cmpVal (ox.get k.col) (oy.get k.col) = k'.cmpVal (x.get k'.col) (y.get k'.col) := by
  rcases k with ⟨ty, col, desc, nf⟩
  simp only [SortKey.pullThroughExprs] at hp
  generalize he : es.get col = e at hp
  cases e with
  | var v =>
    cases v with
    | here orig =>
      simp only [Option.some.injEq] at hp
      subst hp
      have hmx := evalEs_get_mem es col hx
      have hmy := evalEs_get_mem es col hy
      rw [he] at hmx hmy
      simp only [evalE, Valuation.lookup, Outcomes.pure, Set.mem_singleton_iff,
        Outcome.ok.injEq] at hmx hmy
      rw [← hmx, ← hmy]; simp only [SortKey.cmpVal]; cases ox.get col <;> cases oy.get col <;> rfl
    | there _ => cases hp
  | lit _ => cases hp
  | call _ _ => cases hp
  | and _ _ => cases hp
  | or _ _ => cases hp
  | not _ => cases hp
  | ite _ _ _ => cases hp
  | coalesce _ _ => cases hp
  | isNull _ => cases hp
  | eq _ _ => cases hp
  | notDistinct _ _ => cases hp
  | scalar _ _ => cases hp
  | quant _ _ _ => cases hp
  | opaqueOp _ _ => cases hp

private theorem pullSortKeys_cmpRows {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {s ts : Schema D} (es : Exprs D (.row s :: Γ) ts) :
    ∀ (keys : List (SortKey ts)) (keys' : List (SortKey s)),
      pullSortKeys es keys = some keys' →
      ∀ {x y : Row D s} {ox oy : Row D ts},
        .ok ox ∈ evalEs M (.row x ρ) es → .ok oy ∈ evalEs M (.row y ρ) es →
        cmpRows keys ox oy = cmpRows keys' x y
  | [], keys', hp, _, _, _, _, _, _ => by
    simp only [pullSortKeys, Option.some.injEq] at hp
    subst hp
    rfl
  | k :: ks, keys', hp, x, y, ox, oy, hx, hy => by
    simp only [pullSortKeys] at hp
    cases hk : k.pullThroughExprs es with
    | none => simp only [hk] at hp; cases hp
    | some k' =>
      cases hks : pullSortKeys es ks with
      | none => simp only [hk, hks] at hp; cases hp
      | some ks' =>
        simp only [hk, hks, Option.some.injEq] at hp
        subst hp
        simp only [cmpRows]
        rw [pullThroughExprs_cmpVal es k k' hk hx hy,
          pullSortKeys_cmpRows es ks ks' hks hx hy]

/-- Lift a sorted list `ys` of `b.map k` back to a sorted list `xs` of `b`
with `xs.map k = ys`, when `k` preserves the comparator on elements of `b`. -/
private theorem lift_sorted_map {α β : Type} {Rα : α → α → Prop} {Rβ : β → β → Prop}
    (k : α → β) :
    ∀ (ys : List β) (b : Multiset α),
      (ys : Multiset β) = b.map k →
      ys.Pairwise Rβ →
      (∀ x ∈ b, ∀ y ∈ b, Rβ (k x) (k y) → Rα x y) →
      ∃ xs : List α, (xs : Multiset α) = b ∧ xs.map k = ys ∧ xs.Pairwise Rα
  | [], b, hbag, _, _ => by
    have hb : b = 0 := by
      rw [← Multiset.map_eq_zero (f := k), ← hbag]
      rfl
    subst hb
    exact ⟨[], rfl, rfl, List.Pairwise.nil⟩
  | y :: ys, b, hbag, hpw, hcmp => by
    have hymem : y ∈ b.map k := by
      rw [← hbag]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨x, hxb, rfl⟩ := Multiset.mem_map.mp hymem
    let b' := b.erase x
    have hb_eq : b = x ::ₘ b' := (Multiset.cons_erase hxb).symm
    have hbag' : (ys : Multiset β) = b'.map k := by
      have h1 : k x ::ₘ (ys : Multiset β) = k x ::ₘ b'.map k := by
        calc k x ::ₘ (ys : Multiset β) = ((k x :: ys : List β) : Multiset β) := rfl
          _ = b.map k := hbag
          _ = (x ::ₘ b').map k := by rw [hb_eq]
          _ = k x ::ₘ b'.map k := Multiset.map_cons k x b'
      exact Multiset.cons_inj_right (k x) |>.mp h1
    rw [List.pairwise_cons] at hpw
    have hsub : ∀ z ∈ b', z ∈ b := fun z hz => by
      rw [hb_eq]; exact Multiset.mem_cons_of_mem hz
    obtain ⟨xs', hxs'_bag, hxs'_map, hxs'_pw⟩ :=
      lift_sorted_map k ys b' hbag' hpw.2 (fun u hu v hv => hcmp u (hsub u hu) v (hsub v hv))
    refine ⟨x :: xs', ?_, ?_, ?_⟩
    · change x ::ₘ (xs' : Multiset α) = b
      rw [hxs'_bag, ← hb_eq]
    · simp only [List.map_cons, hxs'_map]
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hxs'_pw⟩
      have hzb' : z ∈ b' := by rw [← hxs'_bag]; exact Multiset.mem_coe.mpr hz
      have hkz : k z ∈ ys := by rw [← hxs'_map]; exact List.mem_map_of_mem hz
      exact hcmp x hxb z (hsub z hzb') (hpw.1 (k z) hkz)

/-- A list of values is an outcome of `evalListMap xs f` exactly when it pairs up
with `xs`, each value an outcome of `f` on its element. -/
private theorem ok_mem_evalListMap_iff {α β : Type} {f : α → Outcomes β} :
    ∀ (xs : List α) (ys : List β), .ok ys ∈ evalListMap xs f ↔
      ∃ ps : List (α × β), ps.map Prod.fst = xs ∧ ps.map Prod.snd = ys ∧
        ∀ p ∈ ps, .ok p.2 ∈ f p.1
  | [], ys => by
    simp only [evalListMap, Outcomes.ok_mem_pure]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, fun _ h => nomatch h⟩
    · rintro ⟨ps, h1, rfl, _⟩
      rw [List.map_eq_nil_iff.mp h1]; rfl
  | x :: xs, ys => by
    simp only [evalListMap, Outcomes.ok_mem_both, Outcomes.ok_mem_pure]
    constructor
    · rintro ⟨y, ys', hy, hys', rfl⟩
      obtain ⟨ps, h1, h2, h3⟩ := (ok_mem_evalListMap_iff xs ys').mp hys'
      refine ⟨(x, y) :: ps, by rw [List.map_cons, h1], by rw [List.map_cons, h2], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hy
      · exact h3 p hp
    · rintro ⟨_ | ⟨p, ps⟩, h1, h2, h3⟩
      · cases h1
      · simp only [List.map_cons, List.cons.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨p.2, ps.map Prod.snd, h3 p List.mem_cons_self,
          (ok_mem_evalListMap_iff _ _).mpr
            ⟨ps, rfl, rfl, fun q hq => h3 q (List.mem_cons_of_mem _ hq)⟩, rfl⟩

/-- A bag of values is an outcome of `evalBagMap b f` exactly when it pairs up
with `b`, each value an outcome of `f` on its element. -/
private theorem ok_mem_evalBagMap_iff {α β : Type} {f : α → Outcomes β}
    {b : Multiset α} {c : Multiset β} :
    .ok c ∈ evalBagMap b f ↔ ∃ ps : List (α × β),
      ((ps.map Prod.fst : List α) : Multiset α) = b ∧
      ((ps.map Prod.snd : List β) : Multiset β) = c ∧ ∀ p ∈ ps, .ok p.2 ∈ f p.1 := by
  constructor
  · rintro ⟨xs, rfl, h⟩
    obtain ⟨ys, hys, h⟩ := Outcomes.ok_mem_map.mp h
    obtain ⟨ps, h1, h2, h3⟩ := (ok_mem_evalListMap_iff xs ys).mp hys
    exact ⟨ps, by rw [h1], by rw [h2, h], h3⟩
  · rintro ⟨ps, rfl, rfl, h3⟩
    exact ⟨ps.map Prod.fst, rfl, Outcomes.ok_mem_map.mpr
      ⟨ps.map Prod.snd, (ok_mem_evalListMap_iff _ _).mpr ⟨ps, rfl, rfl, h3⟩, rfl⟩⟩

/-- `evalListMap` fails only where its function fails on some element. -/
private theorem exists_error_of_error_mem_evalListMap {α β : Type} {f : α → Outcomes β} :
    ∀ xs : List α, .err ∈ evalListMap xs f → ∃ x ∈ xs, .err ∈ f x
  | [], h => absurd h (Outcomes.error_not_mem_pure _)
  | x :: xs, h => by
    obtain ⟨rx, hrx, ry, hry, hm⟩ := h
    cases rx with
    | err => exact ⟨x, List.mem_cons_self, hrx⟩
    | diverge =>
      cases ry with
      | err =>
        obtain ⟨x', hx', he⟩ := exists_error_of_error_mem_evalListMap xs hry
        exact ⟨x', List.mem_cons_of_mem _ hx', he⟩
      | diverge => cases hm
      | ok _ => cases hm
    | ok a =>
      cases ry with
      | err =>
        obtain ⟨x', hx', he⟩ := exists_error_of_error_mem_evalListMap xs hry
        exact ⟨x', List.mem_cons_of_mem _ hx', he⟩
      | diverge => cases hm
      | ok _ => exact absurd hm (Outcomes.error_not_mem_pure _)

/-- `evalListMap` of a function with an outcome everywhere fails wherever the
function can fail on an element. -/
private theorem error_mem_evalListMap {α β : Type} {f : α → Outcomes β}
    (hne : ∀ x, (f x).Nonempty) {x : α} (hx : .err ∈ f x) :
    ∀ xs : List α, x ∈ xs → .err ∈ evalListMap xs f
  | [], h => nomatch h
  | a :: as, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Outcomes.error_mem_both_left (evalListMap_nonempty hne as) hx
    · exact Outcomes.error_mem_both_right (hne a) (error_mem_evalListMap hne hx as h')

/-- Values chosen for every element of a list, as pairs in the list's order. -/
private theorem exists_pairs {α β : Type} {G : α → β → Prop} :
    ∀ l : List α, (∀ x ∈ l, ∃ y, G x y) →
      ∃ ps : List (α × β), ps.map Prod.fst = l ∧ ∀ p ∈ ps, G p.1 p.2
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ps, h1, h2⟩ := exists_pairs l fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨(x, y) :: ps, by rw [List.map_cons, h1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hy
    · exact h2 p hp

/-- The window of `A ++ W ++ Z`, where `A` and `W` are as long as the part of a
list before its window and the window itself and the three as long as the list,
is `W`. -/
private theorem sliceRows_append {α β : Type} (offset : Nat) (fetch : Option Nat)
    (xs : List α) (A W Z : List β) (hA : A.length = (xs.take offset).length)
    (hW : W.length = (sliceRows offset fetch xs).length)
    (hlen : A.length + W.length + Z.length = xs.length) :
    sliceRows offset fetch (A ++ W ++ Z) = W := by
  cases fetch with
  | none =>
    simp only [sliceRows, List.length_drop, List.length_take] at hA hW ⊢
    rw [List.length_eq_zero_iff.mp (show Z.length = 0 by omega), List.append_nil,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    by_cases h : offset ≤ xs.length
    · rw [show offset - A.length = 0 by omega, List.drop_zero]
    · rw [List.length_eq_zero_iff.mp (show W.length = 0 by omega), List.drop_nil]
  | some n =>
    simp only [sliceRows, List.length_drop, List.length_take] at hA hW ⊢
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    by_cases h : offset ≤ xs.length
    · rw [show offset - A.length = 0 by omega, List.drop_zero, List.take_append,
        List.take_of_length_le (by omega)]
      by_cases h' : n ≤ xs.length - offset
      · rw [show n - W.length = 0 by omega, List.take_zero, List.append_nil]
      · rw [List.length_eq_zero_iff.mp (show Z.length = 0 by omega), List.take_nil,
          List.append_nil]
    · rw [List.length_eq_zero_iff.mp (show W.length = 0 by omega),
        List.length_eq_zero_iff.mp (show Z.length = 0 by omega), List.append_nil, List.drop_nil,
        List.take_nil]

/-- A list split at the edges of its window. -/
private theorem take_append_sliceRows_append {α : Type} (offset : Nat) (fetch : Option Nat)
    (xs : List α) :
    xs.take offset ++ sliceRows offset fetch xs ++
      xs.drop (offset + (sliceRows offset fetch xs).length) = xs := by
  cases fetch with
  | none =>
    simp only [sliceRows]
    have h : xs.drop (offset + (xs.drop offset).length) = [] :=
      List.drop_eq_nil_of_le (by simp only [List.length_drop]; omega)
    rw [h, List.append_nil, List.take_append_drop]
  | some n =>
    simp only [sliceRows]
    have h : xs.drop (offset + ((xs.drop offset).take n).length) =
        (xs.drop offset).drop n := by
      rw [List.drop_drop, List.length_take]
      rcases Nat.le_total n (xs.drop offset).length with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h,
          List.drop_eq_nil_of_le (by simp only [List.length_drop] at h ⊢; omega),
          List.drop_eq_nil_of_le (by simp only [List.length_drop] at h ⊢; omega)]
    rw [h, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- On one bag `b`, pushing `limit` below `project es` (when `pullSortKeys es keys = some keys'`)
satisfies `RefinesRemoveErr`, and `Equiv` when `es` is error-free. No determinism is
needed: an outcome of either side pairs each row with one value of `es` on it, and
the sort keys read only columns that `es` copies. -/
private theorem limit_project_bag [LawfulDialect D] {C : List (Constraint D)}
    {M : Model D} (hM : M ⊨ C) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s ts : Schema D} (es : Exprs D (.row s :: Γ) ts)
    (keys : List (SortKey ts)) (keys' : List (SortKey s))
    (hp : pullSortKeys es keys = some keys') (fetch : Option Nat) (offset : Nat)
    (hterm : es.Terminates C) (b : Bag D s) :
    let lhs := (evalBagMap b fun r => evalEs M (.row r ρ) es).bind
      (limitOutcomes keys fetch offset)
    let rhs := (limitOutcomes keys' fetch offset b).bind fun b' =>
      evalBagMap b' fun r => evalEs M (.row r ρ) es
    Outcomes.Rel .refinesRemoveErr lhs rhs ∧
    (es.ErrorFree C → lhs = rhs) := by
  dsimp only
  have hne : ∀ r, (evalEs M (.row r ρ) es).Nonempty := fun r => evalEs_nonempty M _ es
  have hnd : ∀ r, .diverge ∉ evalEs M (.row r ρ) es := fun r => hterm M hM (.row r ρ)
  -- The sort keys compare the values of `es` as they compare the rows.
  have hcmp : ∀ p q : Row D s × Row D ts, .ok p.2 ∈ evalEs M (.row p.1 ρ) es →
      .ok q.2 ∈ evalEs M (.row q.1 ρ) es → cmpRows keys p.2 q.2 = cmpRows keys' p.1 q.1 :=
    fun _ _ hp' hq' => pullSortKeys_cmpRows es keys keys' hp hp' hq'
  -- Every successful outcome of the original is one of the rewrite.
  have hsub : ∀ c, .ok c ∈ (evalBagMap b fun r => evalEs M (.row r ρ) es).bind
      (limitOutcomes keys fetch offset) → .ok c ∈ (limitOutcomes keys' fetch offset b).bind
      fun b' => evalBagMap b' fun r => evalEs M (.row r ρ) es := by
    intro c hc
    obtain ⟨c₀, hc₀, ys, hys, hpw, hcs⟩ := Outcomes.ok_mem_bind.mp hc
    cases hcs
    obtain ⟨ps, hfst, hsnd, hgood⟩ := ok_mem_evalBagMap_iff.mp hc₀
    obtain ⟨qs, hqs, hqsnd, hqpw⟩ :=
      lift_sorted_map (Rα := fun p q => cmpRows keys' p.1 q.1 ≠ .gt) Prod.snd ys ps
        (by rw [hys, ← hsnd, Multiset.map_coe]) hpw
        (fun p hp' q hq' h => by
          rwa [← hcmp p q (hgood p (Multiset.mem_coe.mp hp')) (hgood q (Multiset.mem_coe.mp hq'))])
    have hqgood : ∀ p ∈ qs, .ok p.2 ∈ evalEs M (.row p.1 ρ) es := fun p hp' =>
      hgood p (Multiset.mem_coe.mp (hqs ▸ Multiset.mem_coe.mpr hp'))
    refine Outcomes.ok_mem_bind.mpr ⟨(sliceRows offset fetch (qs.map Prod.fst) : Bag D s),
      ⟨qs.map Prod.fst, ?_, List.pairwise_map.mpr hqpw, rfl⟩, ?_⟩
    · rw [← hfst, ← Multiset.map_coe, ← Multiset.map_coe, hqs]
    · refine ok_mem_evalBagMap_iff.mpr ⟨sliceRows offset fetch qs, by rw [sliceRows_map],
        by rw [← hqsnd, sliceRows_map], fun p hp' => hqgood p ?_⟩
      simp only [sliceRows] at hp'
      cases fetch with
      | none => exact List.mem_of_mem_drop hp'
      | some _ => exact List.mem_of_mem_drop (List.mem_of_mem_take hp')
  -- Where `es` cannot fail on `b`, every outcome of the rewrite is one of the original.
  have hsup : (∀ r ∈ b, .err ∉ evalEs M (.row r ρ) es) → ∀ o,
      o ∈ ((limitOutcomes keys' fetch offset b).bind
        fun b' => evalBagMap b' fun r => evalEs M (.row r ρ) es) →
      o ∈ (evalBagMap b fun r => evalEs M (.row r ρ) es).bind
        (limitOutcomes keys fetch offset) := by
    intro hno o ho
    rcases ho with ⟨_, herr⟩ | ⟨_, hdiv⟩ | ⟨b', ⟨xs, hxs, hpw, hb'⟩, ho⟩
    · exact absurd herr (error_not_mem_limitOutcomes keys' fetch offset b)
    · exact absurd hdiv (diverge_not_mem_limitOutcomes keys' fetch offset b)
    cases hb'
    have hxb : ∀ r ∈ xs, r ∈ b := fun r hr => hxs ▸ Multiset.mem_coe.mpr hr
    have hslice : ∀ r ∈ sliceRows offset fetch xs, r ∈ xs := fun r hr => by
      simp only [sliceRows] at hr
      cases fetch with
      | none => exact List.mem_of_mem_drop hr
      | some _ => exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
    cases o with
    | err =>
      obtain ⟨ys, hys, herr⟩ := ho
      obtain ⟨r, hr, herr'⟩ := exists_error_of_error_mem_evalListMap ys (by
        obtain ⟨e, he, he'⟩ := herr
        cases e with
        | err => exact he
        | diverge => cases he'
        | ok _ => cases he')
      exact absurd herr' (hno r (hxb r (hslice r (Multiset.mem_coe.mp (hys ▸ Multiset.mem_coe.mpr hr)))))
    | diverge =>
      exact absurd ho (diverge_not_mem_evalBagMap hnd)
    | ok c =>
      obtain ⟨ps, hfst, hsnd, hgood⟩ := ok_mem_evalBagMap_iff.mp ho
      -- The values of the window, in the window's order.
      obtain ⟨W, hW, hWfst, -⟩ :=
        lift_sorted_map (Rα := fun _ _ => True) (Rβ := fun _ _ => True) Prod.fst
          (sliceRows offset fetch xs) (ps : Multiset (Row D s × Row D ts))
          (by rw [Multiset.map_coe, hfst])
          (List.pairwise_of_forall fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      -- Values for every row, from which the parts outside the window are taken.
      obtain ⟨qs₀, hq₀fst, hq₀good⟩ := exists_pairs (G := fun r v =>
          Outcome.ok v ∈ evalEs M (.row r ρ) es) xs fun r hr => by
        obtain ⟨o, ho'⟩ := hne r
        cases o with
        | err => exact absurd ho' (hno r (hxb r hr))
        | diverge => exact absurd ho' (hnd r)
        | ok v => exact ⟨v, ho'⟩
      let n := (sliceRows offset fetch xs).length
      let qs := qs₀.take offset ++ W ++ qs₀.drop (offset + n)
      have hqfst : qs.map Prod.fst = xs := by
        simp only [qs, List.map_append, List.map_take, List.map_drop, hq₀fst, hWfst]
        exact take_append_sliceRows_append offset fetch xs
      have hWlen : W.length = n := by
        change W.length = (sliceRows offset fetch xs).length
        rw [← hWfst, List.length_map]
      have hqgood : ∀ p ∈ qs, .ok p.2 ∈ evalEs M (.row p.1 ρ) es := by
        intro p hp'
        rcases List.mem_append.mp hp' with hp' | hp'
        · rcases List.mem_append.mp hp' with hp' | hp'
          · exact hq₀good p (List.mem_of_mem_take hp')
          · exact hgood p (Multiset.mem_coe.mp (hW ▸ Multiset.mem_coe.mpr hp'))
        · exact hq₀good p (List.mem_of_mem_drop hp')
      have hqslice : sliceRows offset fetch qs = W := by
        refine sliceRows_append offset fetch xs _ W _ ?_ hWlen ?_
        · rw [List.length_take, List.length_take, ← hq₀fst, List.length_map]
        · have h := congrArg List.length hqfst
          simp only [qs, List.map_append, List.length_append, List.length_map] at h
          exact h
      refine Outcomes.ok_mem_bind.mpr ⟨((qs.map Prod.snd : List (Row D ts)) : Bag D ts), ?_, ?_⟩
      · exact ok_mem_evalBagMap_iff.mpr ⟨qs, by rw [hqfst, hxs], rfl, hqgood⟩
      · refine ⟨qs.map Prod.snd, rfl, ?_, ?_⟩
        · rw [List.pairwise_map]
          have hpw' : qs.Pairwise fun p q => cmpRows keys' p.1 q.1 ≠ .gt := by
            have h := hqfst ▸ hpw
            exact List.pairwise_map.mp h
          exact hpw'.imp_of_mem fun hp' hq' h => by
            rwa [hcmp _ _ (hqgood _ hp') (hqgood _ hq')]
        · rw [sliceRows_map, hqslice, ← hsnd, ← Multiset.map_coe, ← Multiset.map_coe, hW]
  -- The original fails exactly when `es` can fail on a row of `b`.
  have herr : .err ∈ (evalBagMap b fun r => evalEs M (.row r ρ) es).bind
      (limitOutcomes keys fetch offset) → ∃ r ∈ b, .err ∈ evalEs M (.row r ρ) es := by
    rintro (⟨-, ⟨xs, rfl, e, he, he'⟩⟩ | ⟨hbad, -⟩ | ⟨c, -, hc⟩)
    · cases e with
      | err =>
        obtain ⟨r, hr, h⟩ := exists_error_of_error_mem_evalListMap xs he
        exact ⟨r, Multiset.mem_coe.mpr hr, h⟩
      | diverge => cases he'
      | ok _ => cases he'
    · cases hbad
    · exact absurd hc (error_not_mem_limitOutcomes keys fetch offset c)
  have herr' : ∀ r ∈ b, .err ∈ evalEs M (.row r ρ) es →
      .err ∈ (evalBagMap b fun r => evalEs M (.row r ρ) es).bind
        (limitOutcomes keys fetch offset) := by
    intro r hr h
    refine Or.inl ⟨rfl, b.toList, Multiset.coe_toList b, .err,
      error_mem_evalListMap hne h _ (Multiset.mem_toList.mpr hr), rfl⟩
  refine ⟨fun hnerr o ho => hsup (fun r hr h => hnerr (herr' r hr h)) o ho, fun hef => ?_⟩
  ext o
  constructor
  · intro ho
    cases o with
    | err =>
      obtain ⟨r, _, h⟩ := herr ho
      exact absurd h (hef M hM (.row r ρ))
    | diverge =>
      rcases ho with ⟨hbad, _⟩ | ⟨_, hdiv⟩ | ⟨c, _, hc⟩
      · cases hbad
      · exact absurd hdiv (diverge_not_mem_evalBagMap hnd)
      · exact absurd hc (diverge_not_mem_limitOutcomes keys fetch offset c)
    | ok c => exact hsub c ho
  · exact hsup (fun r _ => hef M hM (.row r ρ)) o

/-- Pushing an inner `limit` below `project es` when `pullSortKeys es keys = some keys'`
is `RefinesRemoveErr` when `es` terminates. -/
theorem limit_project [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ts : Schema D} (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts)
    (keys : List (SortKey ts)) (keys' : List (SortKey s))
    (hp : pullSortKeys es keys = some keys') (fetch : Option Nat) (offset : Nat)
    (hterm : es.Terminates C) :
    RefinesRemoveErr C (.limit (.project p es) keys fetch offset)
      (.project (.limit p keys' fetch offset) es) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_assoc]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b =>
    (limit_project_bag hM ρ es keys keys' hp fetch offset hterm b).1

/-- When `es` is `Exprs.ErrorFree` and terminates, `limit_project` upgrades to `Equiv`. -/
theorem limit_project_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ts : Schema D} (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts)
    (keys : List (SortKey ts)) (keys' : List (SortKey s))
    (hp : pullSortKeys es keys = some keys') (fetch : Option Nat) (offset : Nat)
    (hef : es.ErrorFree C) (hterm : es.Terminates C) :
    Equiv C (.limit (.project p es) keys fetch offset)
      (.project (.limit p keys' fetch offset) es) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_assoc]
  congr 1; funext b
  exact ((limit_project_bag hM ρ es keys keys' hp fetch offset hterm b).2 hef).symm

/-- Soundness of `limitProject`. -/
theorem limitProject_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : limitProject p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | limit p' keys fetch offset =>
    cases p' with
    | project p'' es =>
      simp only [limitProject] at h
      cases hp : pullSortKeys es keys with
      | none => simp only [hp] at h; cases h
      | some keys' =>
        simp only [hp] at h
        split at h
        · rename_i hef
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact limit_project_equiv p'' es keys keys' hp fetch offset
            (Exprs.errorFree_sound hef) (Exprs.terminates_sound (es.errorFree_terminates hef))
        · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          exact limit_project p'' es keys keys' hp fetch offset (Exprs.terminates_sound ht)
    | _ => cases h
  | _ => cases h

/-! ## `limit_push_union_all` -/

/-- Tag every element of a list `xs` with `true` (from `bl`) or `false` (from `br`)
when `(xs : Multiset α) = bl + br`. -/
private theorem tag_list_of_add {α : Type} :
    ∀ (xs : List α) (bl br : Multiset α), (xs : Multiset α) = bl + br →
      ∃ ts : List (α × Bool),
        ts.map Prod.fst = xs ∧
        ((ts.filter (·.2 = true)).map Prod.fst : Multiset α) = bl ∧
        ((ts.filter (·.2 = false)).map Prod.fst : Multiset α) = br
  | [], bl, br, h => by
    have h0 : bl + br = 0 := h.symm
    have hbl : bl = 0 := Multiset.le_zero.mp (by rw [← h0]; exact Multiset.le_add_right bl br)
    have hbr : br = 0 := Multiset.le_zero.mp (by rw [← h0]; exact Multiset.le_add_left br bl)
    subst hbl; subst hbr
    exact ⟨[], rfl, rfl, rfl⟩
  | x :: xs, bl, br, h => by
    have hx : x ∈ bl + br := by rw [← h]; exact Multiset.mem_coe.mpr List.mem_cons_self
    rcases Multiset.mem_add.mp hx with hbl | hbr
    · let bl' := bl.erase x
      have hbl_eq : bl = x ::ₘ bl' := (Multiset.cons_erase hbl).symm
      have h' : (xs : Multiset α) = bl' + br := by
        have h1 : x ::ₘ (xs : Multiset α) = x ::ₘ (bl' + br) := by
          calc x ::ₘ (xs : Multiset α) = ((x :: xs : List α) : Multiset α) := rfl
            _ = bl + br := h
            _ = (x ::ₘ bl') + br := by rw [hbl_eq]
            _ = x ::ₘ (bl' + br) := Multiset.cons_add x bl' br
        exact Multiset.cons_inj_right x |>.mp h1
      obtain ⟨ts, hmap, hl, hr⟩ := tag_list_of_add xs bl' br h'
      refine ⟨(x, true) :: ts, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hmap]
      · simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons]
        change x ::ₘ ((ts.filter (·.2 = true)).map Prod.fst : Multiset α) = bl
        rw [hl, ← hbl_eq]
      · simp only [List.filter_cons, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hr
    · let br' := br.erase x
      have hbr_eq : br = x ::ₘ br' := (Multiset.cons_erase hbr).symm
      have h' : (xs : Multiset α) = bl + br' := by
        have h1 : x ::ₘ (xs : Multiset α) = x ::ₘ (bl + br') := by
          calc x ::ₘ (xs : Multiset α) = ((x :: xs : List α) : Multiset α) := rfl
            _ = bl + br := h
            _ = bl + (x ::ₘ br') := by rw [hbr_eq]
            _ = x ::ₘ (bl + br') := Multiset.add_cons x bl br'
        exact Multiset.cons_inj_right x |>.mp h1
      obtain ⟨ts, hmap, hl, hr⟩ := tag_list_of_add xs bl br' h'
      refine ⟨(x, false) :: ts, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hmap]
      · simp only [List.filter_cons, Bool.false_eq_true, decide_false, ↓reduceIte]
        exact hl
      · simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons]
        change x ::ₘ ((ts.filter (·.2 = false)).map Prod.fst : Multiset α) = br
        rw [hr, ← hbr_eq]

/-- Taking `m` elements of a filtered list decomposes into the filtered prefix of
length `m` followed by a tail drawn from the dropped suffix. -/
private theorem take_filter_decomp {α : Type} (p : α → Bool) (m : Nat) (ts : List α) :
    ∃ rem : List α,
      (ts.filter p).take m = (ts.take m).filter p ++ rem ∧
      ∀ x ∈ rem, x ∈ ts.drop m := by
  have hsplit : ts.filter p = (ts.take m).filter p ++ (ts.drop m).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [hsplit, List.take_append]
  have hlen : ((ts.take m).filter p).length ≤ m :=
    Nat.le_trans (List.length_filter_le p (ts.take m)) (List.length_take_le m ts)
  rw [List.take_of_length_le hlen]
  refine ⟨((ts.drop m).filter p).take (m - ((ts.take m).filter p).length), rfl, fun x hx => ?_⟩
  exact (List.mem_filter.mp (List.mem_of_mem_take hx)).1

/-- Partitioning a list by a Boolean predicate preserves the multiset sum. -/
private theorem filter_bool_add_eq {α : Type} (ts : List (α × Bool)) :
    (((ts.filter (·.2 = true)).map Prod.fst : Multiset α) +
      ((ts.filter (·.2 = false)).map Prod.fst : Multiset α)) =
    (ts.map Prod.fst : Multiset α) := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | true =>
      simp only [List.filter_cons, decide_true, ↓reduceIte, Bool.true_eq_false, decide_false,
        Bool.false_eq_true, List.map_cons]
      change (a ::ₘ ((ps.filter (·.2 = true)).map Prod.fst : Multiset α)) +
        ((ps.filter (·.2 = false)).map Prod.fst : Multiset α) = a ::ₘ (ps.map Prod.fst : Multiset α)
      rw [Multiset.cons_add, ih]
    | false =>
      simp only [List.filter_cons, decide_true, ↓reduceIte, Bool.false_eq_true, decide_false,
        List.map_cons]
      change ((ps.filter (·.2 = true)).map Prod.fst : Multiset α) +
        (a ::ₘ ((ps.filter (·.2 = false)).map Prod.fst : Multiset α)) = a ::ₘ (ps.map Prod.fst : Multiset α)
      rw [Multiset.add_cons, ih]

/-- Bag-level equivalence for pushing `LIMIT n OFFSET offset` into `UNION ALL`. -/
private theorem limitOutcomes_union_all [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (n offset : Nat) (bl br : Bag D s) :
    limitOutcomes keys (some n) offset (bl + br) =
      Outcomes.both
        (limitOutcomes keys (some (n + offset)) 0 bl)
        (limitOutcomes keys (some (n + offset)) 0 br)
        (fun bl' br' => limitOutcomes keys (some n) offset (bl' + br')) := by
  let m := n + offset
  let R : Row D s → Row D s → Prop := fun x y => cmpRows keys x y ≠ .gt
  ext o
  constructor
  -- Forward: split `xs` into `ls` (from `bl`) and `rs` (from `br`).
  · rintro ⟨xs, hxs_bag, hxs_pw, rfl⟩
    obtain ⟨ts, hts_map, hts_l, hts_r⟩ := tag_list_of_add xs bl br hxs_bag
    let ls := (ts.filter (·.2 = true)).map Prod.fst
    let rs := (ts.filter (·.2 = false)).map Prod.fst
    have hls_sub : ls.Sublist xs := by
      rw [← hts_map]
      exact (List.filter_sublist).map Prod.fst
    have hrs_sub : rs.Sublist xs := by
      rw [← hts_map]
      exact (List.filter_sublist).map Prod.fst
    have hls_pw : ls.Pairwise R := hxs_pw.sublist hls_sub
    have hrs_pw : rs.Pairwise R := hxs_pw.sublist hrs_sub
    refine ⟨.ok (sliceRows 0 (some m) ls : Bag D s),
      ⟨ls, hts_l, hls_pw, rfl⟩,
      .ok (sliceRows 0 (some m) rs : Bag D s),
      ⟨rs, hts_r, hrs_pw, rfl⟩, ?_⟩
    dsimp only
    simp only [sliceRows, List.drop_zero]
    -- Decompose `ls.take m` and `rs.take m` into the `ts.take m` parts plus tails from `ts.drop m`.
    obtain ⟨remL, hremL_eq, hremL_mem⟩ := take_filter_decomp (·.2 = true) m ts
    obtain ⟨remR, hremR_eq, hremR_mem⟩ := take_filter_decomp (·.2 = false) m ts
    let tail := remL.map Prod.fst ++ remR.map Prod.fst
    let merged := xs.take m ++ limitSortRows keys tail
    have hls_take : ls.take m = ((ts.take m).filter (·.2 = true)).map Prod.fst ++ remL.map Prod.fst := by
      dsimp only [ls]; rw [← List.map_take, hremL_eq, List.map_append]
    have hrs_take : rs.take m = ((ts.take m).filter (·.2 = false)).map Prod.fst ++ remR.map Prod.fst := by
      dsimp only [rs]; rw [← List.map_take, hremR_eq, List.map_append]
    have hxs_take_eq : xs.take m = (ts.take m).map Prod.fst := by
      rw [← hts_map, ← List.map_take]
    have hmerged_bag : (merged : Bag D s) = (ls.take m : Bag D s) + (rs.take m : Bag D s) := by
      have hsort : (limitSortRows keys tail : Bag D s) = (tail : Bag D s) :=
        Multiset.coe_eq_coe.mpr (limitSortRows_perm keys tail)
      calc (merged : Bag D s)
          = (xs.take m : Bag D s) + (limitSortRows keys tail : Bag D s) := by
              simp only [merged, Multiset.coe_add]
        _ = (xs.take m : Bag D s) + (tail : Bag D s) := by rw [hsort]
        _ = (((ts.take m).filter (·.2 = true)).map Prod.fst : Bag D s) +
            (((ts.take m).filter (·.2 = false)).map Prod.fst : Bag D s) +
            ((remL.map Prod.fst : Bag D s) + (remR.map Prod.fst : Bag D s)) := by
              rw [hxs_take_eq, ← filter_bool_add_eq (ts.take m)]
              simp only [tail, Multiset.coe_add]
        _ = ((((ts.take m).filter (·.2 = true)).map Prod.fst : Bag D s) + (remL.map Prod.fst : Bag D s)) +
            ((((ts.take m).filter (·.2 = false)).map Prod.fst : Bag D s) + (remR.map Prod.fst : Bag D s)) := by
              ac_rfl
        _ = (ls.take m : Bag D s) + (rs.take m : Bag D s) := by
              rw [hls_take, hrs_take, Multiset.coe_add, Multiset.coe_add]
    have hxs_split_pw : (xs.take m ++ xs.drop m).Pairwise R := by
      rw [List.take_append_drop]; exact hxs_pw
    have hpw_parts := List.pairwise_append.mp hxs_split_pw
    have hmerged_pw : merged.Pairwise R := by
      refine List.pairwise_append.mpr ⟨hpw_parts.1, limitSortRows_pairwise keys tail, fun x hx y hy => ?_⟩
      have hy_tail : y ∈ tail := (limitSortRows_perm keys tail).subset hy
      have hy_drop : y ∈ xs.drop m := by
        rw [← hts_map, ← List.map_drop]
        rcases List.mem_append.mp hy_tail with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          exact List.mem_map_of_mem (hremL_mem p hp)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
          exact List.mem_map_of_mem (hremR_mem p hp)
      exact hpw_parts.2.2 x hx y hy_drop
    have hmerged_slice : sliceRows offset (some n) merged = sliceRows offset (some n) xs := by
      rw [sliceRows_take_eq, sliceRows_take_eq]
      congr 1
      change (xs.take m ++ limitSortRows keys tail).take m = xs.take m
      by_cases hlen : m ≤ xs.length
      · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
          Nat.min_self]
      · have hts_len : ts.length < m := by rw [← hts_map, List.length_map] at hlen; omega
        have hdrop_nil : ts.drop m = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hts_len)
        have hremL_nil : remL = [] := by
          cases remL with
          | nil => rfl
          | cons a _ =>
            have hmem := hremL_mem a List.mem_cons_self
            rw [hdrop_nil] at hmem; cases hmem
        have hremR_nil : remR = [] := by
          cases remR with
          | nil => rfl
          | cons a _ =>
            have hmem := hremR_mem a List.mem_cons_self
            rw [hdrop_nil] at hmem; cases hmem
        have htail_nil : tail = [] := by simp [tail, hremL_nil, hremR_nil]
        have hsort_nil : limitSortRows keys tail = [] := by
          rw [htail_nil]; simp [limitSortRows]
        rw [hsort_nil, List.append_nil, List.take_take, Nat.min_self]
    exact ⟨merged, hmerged_bag, hmerged_pw, by rw [hmerged_slice]; rfl⟩
  -- Backward: extend `merged.take m` with `merged.drop m ++ ls.drop m ++ rs.drop m`.
  · rintro ⟨ol, hol, or_, hor, ho⟩
    obtain ⟨ls, hls_bag, hls_pw, rfl⟩ := hol
    obtain ⟨rs, hrs_bag, hrs_pw, rfl⟩ := hor
    dsimp only at ho
    obtain ⟨merged, hm_bag, hm_pw, rfl⟩ := ho
    simp only [sliceRows, List.drop_zero] at hm_bag
    let rest := merged.drop m ++ ls.drop m ++ rs.drop m
    let xs := merged.take m ++ limitSortRows keys rest
    have hxs_bag : (xs : Bag D s) = bl + br := by
      have hsort : (limitSortRows keys rest : Bag D s) = (rest : Bag D s) :=
        Multiset.coe_eq_coe.mpr (limitSortRows_perm keys rest)
      have hm_all : (merged.take m : Bag D s) + (merged.drop m : Bag D s) = (merged : Bag D s) := by
        rw [Multiset.coe_add, List.take_append_drop]
      have hls_all : (ls.take m : Bag D s) + (ls.drop m : Bag D s) = (ls : Bag D s) := by
        rw [Multiset.coe_add, List.take_append_drop]
      have hrs_all : (rs.take m : Bag D s) + (rs.drop m : Bag D s) = (rs : Bag D s) := by
        rw [Multiset.coe_add, List.take_append_drop]
      calc (xs : Bag D s)
          = (merged.take m : Bag D s) + (limitSortRows keys rest : Bag D s) := by
              simp only [xs, Multiset.coe_add]
        _ = (merged.take m : Bag D s) + ((merged.drop m : Bag D s) +
            (ls.drop m : Bag D s) + (rs.drop m : Bag D s)) := by
              rw [hsort]; simp only [rest, Multiset.coe_add]
        _ = ((merged.take m : Bag D s) + (merged.drop m : Bag D s)) +
            (ls.drop m : Bag D s) + (rs.drop m : Bag D s) := by ac_rfl
        _ = (merged : Bag D s) + (ls.drop m : Bag D s) + (rs.drop m : Bag D s) := by rw [hm_all]
        _ = ((ls.take m : Bag D s) + (rs.take m : Bag D s)) +
            (ls.drop m : Bag D s) + (rs.drop m : Bag D s) := by rw [hm_bag]
        _ = ((ls.take m : Bag D s) + (ls.drop m : Bag D s)) +
            ((rs.take m : Bag D s) + (rs.drop m : Bag D s)) := by ac_rfl
        _ = (ls : Bag D s) + (rs : Bag D s) := by rw [hls_all, hrs_all]
        _ = bl + br := by rw [hls_bag, hrs_bag]
    have hm_split_pw : (merged.take m ++ merged.drop m).Pairwise R := by
      rw [List.take_append_drop]; exact hm_pw
    have hm_parts := List.pairwise_append.mp hm_split_pw
    have hside : ∀ (side : List (Row D s)),
        side.Pairwise R →
        (side.take m : Bag D s) ≤ (merged : Bag D s) →
        ∀ x ∈ merged.take m, ∀ y ∈ side.drop m, R x y := by
      intro side hside_pw hle x hx y hy
      have hside_split : (side.take m ++ side.drop m).Pairwise R := by
        rw [List.take_append_drop]; exact hside_pw
      have hside_parts := List.pairwise_append.mp hside_split
      by_cases hex : ∃ z ∈ side.take m, z ∈ merged.drop m
      · obtain ⟨z, hz_take, hz_drop⟩ := hex
        exact cmpRows_le_trans keys x z y (hm_parts.2.2 x hx z hz_drop)
          (hside_parts.2.2 z hz_take y hy)
      · push Not at hex
        have hle_take : (side.take m : Bag D s) ≤ (merged.take m : Bag D s) := by
          rw [Multiset.le_iff_count]
          intro a
          have h1 := Multiset.le_iff_count.mp hle a
          have hm_sum : (merged : Bag D s) = (merged.take m : Bag D s) + (merged.drop m : Bag D s) := by
            rw [Multiset.coe_add, List.take_append_drop]
          rw [hm_sum, Multiset.count_add] at h1
          by_cases ha : a ∈ side.take m
          · have h0 : Multiset.count a (merged.drop m : Bag D s) = 0 :=
              Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_coe] using hex a ha)
            omega
          · have h0 : Multiset.count a (side.take m : Bag D s) = 0 :=
              Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_coe] using ha)
            omega
        have hside_len : m ≤ side.length := by
          by_contra hlt
          have hnil : side.drop m = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil] at hy; cases hy
        have hcard_eq : (side.take m : Bag D s).card = (merged.take m : Bag D s).card := by
          have h1 : (side.take m : Bag D s).card ≤ (merged.take m : Bag D s).card :=
            Multiset.card_le_card hle_take
          have h2 : (side.take m : Bag D s).card = m := by
            simp only [Multiset.coe_card, List.length_take]; omega
          have h3 : (merged.take m : Bag D s).card ≤ m := by
            simp only [Multiset.coe_card]; exact List.length_take_le m merged
          omega
        have heq_take : (side.take m : Bag D s) = (merged.take m : Bag D s) :=
          Multiset.eq_of_le_of_card_le hle_take (Nat.le_of_eq hcard_eq.symm)
        have hx_side : x ∈ side.take m := by
          rw [← Multiset.mem_coe, heq_take, Multiset.mem_coe]
          exact hx
        exact hside_parts.2.2 x hx_side y hy
    have hxs_pw : xs.Pairwise R := by
      refine List.pairwise_append.mpr ⟨hm_parts.1, limitSortRows_pairwise keys rest, fun x hx y hy => ?_⟩
      have hy_rest : y ∈ rest := (limitSortRows_perm keys rest).subset hy
      rcases List.mem_append.mp hy_rest with h12 | hr_drop
      · rcases List.mem_append.mp h12 with hm_drop | hl_drop
        · exact hm_parts.2.2 x hx y hm_drop
        · exact hside ls hls_pw (by rw [hm_bag]; exact Multiset.le_add_right _ _) x hx y hl_drop
      · exact hside rs hrs_pw (by rw [hm_bag]; exact Multiset.le_add_left _ _) x hx y hr_drop
    have hxs_slice : sliceRows offset (some n) xs = sliceRows offset (some n) merged := by
      rw [sliceRows_take_eq, sliceRows_take_eq]
      congr 1
      change (merged.take m ++ limitSortRows keys rest).take m = merged.take m
      by_cases hlen : m ≤ merged.length
      · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
          Nat.min_self]
      · have hcard : merged.length = (ls.take m).length + (rs.take m).length := by
          have := congrArg Multiset.card hm_bag
          simpa only [Multiset.coe_card, Multiset.card_add] using this
        have hls_lt : ls.length < m := by
          have : (ls.take m).length < m := by omega
          rw [List.length_take] at this; omega
        have hrs_lt : rs.length < m := by
          have : (rs.take m).length < m := by omega
          rw [List.length_take] at this; omega
        have hrest_nil : rest = [] := by
          simp only [rest, List.drop_eq_nil_of_le (by omega : merged.length ≤ m),
            List.drop_eq_nil_of_le (by omega : ls.length ≤ m),
            List.drop_eq_nil_of_le (by omega : rs.length ≤ m), List.append_nil]
        have hsort_nil : limitSortRows keys rest = [] := by rw [hrest_nil]; simp [limitSortRows]
        rw [hsort_nil, List.append_nil, List.take_take, Nat.min_self]
    exact ⟨xs, hxs_bag, hxs_pw, by rw [hxs_slice]⟩

/-- Pushing `LIMIT n OFFSET k` into both branches of `UNION ALL` as
`LIMIT (n + k) OFFSET 0` is `Equiv`. -/
theorem limit_push_union_all [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (l r : Plan D Γ s) (keys : List (SortKey s)) (n offset : Nat) :
    Equiv C
      (.limit (.setOp .union true l r) keys (some n) offset)
      (.limit (.setOp .union true (.limit l keys (some (n + offset)) 0)
          (.limit r keys (some (n + offset)) 0))
        keys (some n) offset) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, ↓reduceIte, Outcomes.bind_both, Outcomes.bind_pure]
  rw [outcomes_both_bind_left _ _ _ _ (limitOutcomes_nonempty keys (some (n + offset)) 0)
        (error_not_mem_limitOutcomes keys (some (n + offset)) 0)
        (diverge_not_mem_limitOutcomes keys (some (n + offset)) 0),
    outcomes_both_bind_right _ _ _ _ (limitOutcomes_nonempty keys (some (n + offset)) 0)
        (error_not_mem_limitOutcomes keys (some (n + offset)) 0)
        (diverge_not_mem_limitOutcomes keys (some (n + offset)) 0)]
  congr 1; funext bl; funext br
  rw [limitOutcomes_union_all keys n offset bl br]
  ext o
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨br', hbr', ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bl', hbl', ho⟩⟩)
    · exact absurd herr (error_not_mem_limitOutcomes _ _ _ _)
    · exact absurd hdiv (diverge_not_mem_limitOutcomes _ _ _ _)
    · exact absurd herr (error_not_mem_limitOutcomes _ _ _ _)
    · exact absurd hdiv (diverge_not_mem_limitOutcomes _ _ _ _)
    · exact ⟨.ok bl', hbl', .ok br', hbr', ho⟩
  · rintro ⟨ol, hol, or_, hor, ho⟩
    obtain ⟨ls, hls_bag, hls_pw, rfl⟩ := hol
    obtain ⟨rs, hrs_bag, hrs_pw, rfl⟩ := hor
    exact Or.inr (Or.inr ⟨_, ⟨rs, hrs_bag, hrs_pw, rfl⟩,
      Or.inr (Or.inr ⟨_, ⟨ls, hls_bag, hls_pw, rfl⟩, ho⟩)⟩)

/-- Soundness of `limitPushUnionAll`. -/
theorem limitPushUnionAll_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : limitPushUnionAll p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | limit p' keys fetch offset =>
    cases p' with
    | setOp op all l r =>
      cases op with
      | union =>
        cases all with
        | false => cases h
        | true =>
          cases fetch with
          | none => cases h
          | some n =>
            simp only [limitPushUnionAll] at h
            split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact limit_push_union_all l r keys n offset
      | intersect => cases h
      | except => cases h
    | _ => cases h
  | _ => cases h

/-! ## `limit_tiebreak` -/

private theorem cmpRows_append_le {s : Schema D} :
    ∀ (keys extra : List (SortKey s)) (x y : Row D s),
      cmpRows (keys ++ extra) x y ≠ .gt → cmpRows keys x y ≠ .gt
  | [], _, _, _, _ => by intro h; cases h
  | k :: ks, extra, x, y, h => by
    simp only [List.cons_append, cmpRows] at h ⊢
    cases hc : k.cmpVal (x.get k.col) (y.get k.col) with
    | lt => simp only [Ordering.then]; intro h'; cases h'
    | gt =>
      rw [hc] at h
      exact absurd rfl h
    | eq =>
      rw [hc] at h
      simp only [Ordering.then] at h ⊢
      exact cmpRows_append_le ks extra x y h

/-- Appending tie-breaking sort keys to `Plan.limit` refines the outcome set
(`SPEC.md` §6.5, §12). -/
theorem limit_tiebreak {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (keys extra : List (SortKey s)) (fetch : Option Nat) (offset : Nat) :
    Refines C (.limit p keys fetch offset) (.limit p (keys ++ extra) fetch offset) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval]
  refine Outcomes.Rel.bind (g := .refines) (Outcomes.Rel.refl _ _) fun b o ho => ?_
  obtain ⟨xs, hbag, hpw, rfl⟩ := ho
  exact ⟨xs, hbag, hpw.imp (fun {x y} => cmpRows_append_le keys extra x y), rfl⟩

end Sqlemma
