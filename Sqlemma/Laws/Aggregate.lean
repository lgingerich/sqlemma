module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Core.ExecSound
public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Eval
public import Sqlemma.Laws.JoinElim
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Aggregate

/-!
# Aggregate laws and rule soundness

Proves the aggregate rewrite laws (`SPEC.md` §6.5, §8.1, §12) and the soundness
of `Rewrite/Aggregate.lean`:

* `filter_push_aggregate` / `filter_push_aggregate_equiv`:
  `σ[e](γ[cols; aggs](p)) → γ[cols; aggs](σ[e'](p))` when `e` reads only
  grouping-key columns, `e` respects keys, and `D.keyIsId D.boolTy = true`.
  `Equiv` when `aggs.ErrorFree`, `RefinesRemoveErr` otherwise.
* `agg_keys_no_calls`: `γ[cols; []](p) → π[cols](p)` when `p.UniqueKeys C cols`
  (`Equiv`).
* `agg_unique_simplify`: drops `DISTINCT` and `ORDER BY` inside every aggregate
  call of `γ[cols; aggs](p)` when `p.UniqueKeys C cols` (`Equiv`).
* `agg_dup_insensitive_drop`: drops `DISTINCT` and `ORDER BY` inside any
  aggregate call whose operator satisfies `D.aggDupInsensitive` and whose
  argument types satisfy `D.keyIsId` (`Equiv`).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Common helpers -/

/-- Extract the left half `ks` of a row over `ks ++ as`. -/
private def aggRowLeft : {ks as : Schema D} → Row D (ks ++ as) → Row D ks
  | [], _, _ => .nil
  | _ :: _, _, .cons x xs => .cons x (aggRowLeft xs)

private theorem aggRowLeft_append : {ks as : Schema D} → (kv : Row D ks) → (av : Row D as) →
    aggRowLeft (Row.append kv av) = kv
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons _ xs, av => congrArg (HList.cons _) (aggRowLeft_append xs av)

private theorem aggRowLeft_get : {ks as : Schema D} → (row : Row D (ks ++ as)) →
    {t : D.Ty} → (c : Col ks t) → (aggRowLeft row).get c = row.get (Col.inl c)
  | _ :: _, _, .cons _ _, _, .here => rfl
  | _ :: _, _, .cons _ xs, _, .there c => aggRowLeft_get xs c

private theorem pren_dropRight_rightInv' {Γ : Ctx D} {a b : Schema D} :
    (PRen.mapHead (Γ := Γ) (Col.dropRight (a := a) (b := b))).RightInv
      (Ren.mapHead (Γ := Γ) (Col.inl (a := a) (b := b))) where
  var x y hx := by
    cases x with
    | here c =>
      simp only [PRen.mapHead, Option.map_eq_some_iff] at hx
      obtain ⟨ca, hca, rfl⟩ := hx
      simp only [Ren.mapHead]
      exact congrArg Var.here (Col.inl_of_dropRight c hca)
    | there x =>
      simp only [PRen.mapHead, Option.some.injEq] at hx
      subst hx
      rfl
  rel r q hr := by
    cases r with
    | there r =>
      simp only [PRen.mapHead, Option.some.injEq] at hr
      subst hr
      rfl

/-- `Row.key` is injective when every column type has `D.keyIsId t = true`. -/
private theorem agg_row_key_injective [LawfulDialect D] {s : Schema D}
    (h : s.all D.keyIsId = true) {r₁ r₂ : Row D s} (hk : Row.key r₁ = Row.key r₂) :
    r₁ = r₂ := by
  induction s with
  | nil => cases r₁; cases r₂; rfl
  | cons t ts ih =>
    cases r₁ with
    | cons x₁ xs₁ =>
      cases r₂ with
      | cons x₂ xs₂ =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        simp only [Row.key, HList.cons.injEq] at hk
        have hx : x₁ = x₂ := by
          cases x₁ with
          | none =>
            cases x₂ with
            | none => rfl
            | some _ => cases hk.1
          | some v₁ =>
            cases x₂ with
            | none => cases hk.1
            | some v₂ =>
              simp only [Option.map_some, Option.some.injEq] at hk
              exact congrArg some (LawfulDialect.keyIsId_spec t h.1 v₁ v₂ hk.1)
        exact congrArg₂ HList.cons hx (ih h.2 hk.2)

private def aggDedupByFrom {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : List (Row D s) → List (Row D s)
  | [] => []
  | r :: rs =>
    if seen.any (Row.keyEq · (f r)) then aggDedupByFrom f seen rs
    else r :: aggDedupByFrom f (f r :: seen) rs

private theorem aggDedupByFrom_sublist {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : ∀ xs : List (Row D s), (aggDedupByFrom f seen xs).Sublist xs
  | [] => .slnil
  | r :: rs => by
    simp only [aggDedupByFrom]
    split
    · exact List.Sublist.cons r (aggDedupByFrom_sublist f seen rs)
    · exact List.Sublist.cons_cons r (aggDedupByFrom_sublist f (f r :: seen) rs)

private theorem map_aggDedupByFrom {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : ∀ xs : List (Row D s),
    (aggDedupByFrom f seen xs).map f = dedupKeyFrom seen (xs.map f)
  | [] => rfl
  | r :: rs => by
    simp only [aggDedupByFrom, List.map_cons, dedupKeyFrom]
    split
    · exact map_aggDedupByFrom f seen rs
    · simp only [List.map_cons, map_aggDedupByFrom f (f r :: seen) rs]

/-- `aggArgLists c fg` is nonempty for every call `c` and filtered bag `fg`. -/
private theorem aggArgLists_nonempty [LawfulDialect D] {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (fg : Bag D s) : (aggArgLists c fg).Nonempty := by
  let le : Row D s → Row D s → Bool := fun x y => cmpRows c.order x y != .gt
  let sorted := fg.toList.mergeSort le
  have hperm : sorted.Perm fg.toList := List.mergeSort_perm fg.toList le
  have hpw : sorted.Pairwise (fun x y => cmpRows c.order x y ≠ .gt) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c' hab hbc => by
        simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
        exact cmpRows_le_trans c.order a b c' hab hbc)
      (fun a b => cmpRows_le_total c.order a b)
      fg.toList
    exact h.imp fun hxy => by
      simp only [le, bne_iff_ne, ne_eq] at hxy
      exact hxy
  have hbag : (sorted : Bag D s) = fg := by
    rw [Multiset.coe_eq_coe.mpr hperm, Multiset.coe_toList]
  cases hd : c.distinct with
  | false =>
    refine ⟨sorted.map (·.select c.argCols), ?_⟩
    simp only [aggArgLists, hd, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨sorted, hbag, hpw, rfl⟩
  | true =>
    let l := aggDedupByFrom (·.select c.argCols) [] sorted
    have hsub : l.Sublist sorted := aggDedupByFrom_sublist (·.select c.argCols) [] sorted
    have hmap : l.map (·.select c.argCols) = dedupKey (sorted.map (·.select c.argCols)) :=
      map_aggDedupByFrom (·.select c.argCols) [] sorted
    refine ⟨l.map (·.select c.argCols), ?_⟩
    simp only [aggArgLists, hd, ↓reduceIte, Set.mem_ofPred_eq]
    refine ⟨l, fun row hrow => ?_, hpw.sublist hsub, ?_, rfl⟩
    · rw [← hbag]
      exact Multiset.mem_coe.mpr (hsub.subset hrow)
    · rw [hmap, ← hbag]
      simpa only [Multiset.map_coe] using dedupKey_isDistinctRep (sorted.map (·.select c.argCols))

/-- `evalAggCall` is nonempty on every group bag. -/
theorem evalAggCall_nonempty [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) : (evalAggCall env c grp).Nonempty := by
  obtain ⟨xs, hxs⟩ := aggArgLists_nonempty c (aggFilterBag c.filter grp)
  exact ⟨Outcome.ofExcept (D.evalAgg env c.op xs), xs, hxs, rfl⟩

/-- `evalAggCall` never diverges. -/
private theorem diverge_not_mem_evalAggCall (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) : .diverge ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, h⟩
  cases h1 : D.evalAgg env c.op xs <;> simp only [Outcome.ofExcept, h1, reduceCtorEq] at h

/-- `evalAggCalls` never diverges. -/
theorem diverge_not_mem_evalAggCalls (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    .diverge ∉ evalAggCalls env aggs grp
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons c cs, grp =>
    Outcomes.diverge_not_mem_both (diverge_not_mem_evalAggCall env c grp)
      (diverge_not_mem_evalAggCalls env cs grp) (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- `evalAggCalls` is nonempty on every group bag. -/
theorem evalAggCalls_nonempty [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    (evalAggCalls env aggs grp).Nonempty
  | _, .nil, _ => ⟨.ok .nil, rfl⟩
  | _, .cons c cs, grp =>
    Outcomes.both_nonempty (evalAggCall_nonempty env c grp)
      (evalAggCalls_nonempty env cs grp) fun _ _ => ⟨_, rfl⟩

private theorem exists_target_of_ok_mem_evalListMap {α β : Type} {f : α → Outcomes β} :
    ∀ {xs : List α} {ys : List β}, .ok ys ∈ evalListMap xs f →
      ∀ x ∈ xs, ∃ y ∈ ys, .ok y ∈ f x
  | [], _, _, _, hx => nomatch hx
  | a :: xs, ys, h, x, hx => by
    obtain ⟨b, bs, hb, hbs, hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hxy⟩ := exists_target_of_ok_mem_evalListMap hbs x hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem exists_target_of_ok_mem_evalBagMap {α β : Type} {b : Multiset α} {b' : Multiset β}
    {f : α → Outcomes β} (h : .ok b' ∈ evalBagMap b f) :
    ∀ x ∈ b, ∃ y ∈ b', .ok y ∈ f x := by
  obtain ⟨xs, rfl, hxs⟩ := h
  obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp hxs
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_target_of_ok_mem_evalListMap hys x (Multiset.mem_coe.mp hx)
  exact ⟨y, Multiset.mem_coe.mpr hy, hxy⟩

/-! ## `agg_dup_insensitive_drop` -/

/-- On a duplicate-insensitive aggregate call whose argument types have injective
grouping keys, dropping `distinct` and `order` leaves `evalAggCall` unchanged. -/
private theorem evalAggCall_dropDupInsensitive [LawfulDialect D] (env : D.Env)
    {s : Schema D} {r : D.Ty} (c : AggCall D s r) (grp : Bag D s)
    (hdup : D.aggDupInsensitive c.op = true) (hkey : c.args.all D.keyIsId = true) :
    evalAggCall env c grp = evalAggCall env { c with distinct := false, order := [] } grp := by
  let fg := aggFilterBag c.filter grp
  have hmem_eq : ∀ xs ∈ aggArgLists c fg, ∀ x : Row D c.args,
      x ∈ xs ↔ x ∈ fg.map (·.select c.argCols) := by
    intro xs hxs x
    simp only [aggArgLists] at hxs
    cases hd : c.distinct with
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxs
      obtain ⟨l, hbag, _, rfl⟩ := hxs
      rw [← Multiset.mem_coe, ← Multiset.map_coe, hbag]
    | true =>
      simp only [hd, ↓reduceIte, Set.mem_ofPred_eq] at hxs
      obtain ⟨l, _, _, hrep, rfl⟩ := hxs
      constructor
      · intro hx
        exact hrep.1 x (Multiset.mem_coe.mpr hx)
      · intro hx
        obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (hrep.2.2 x hx)
        have heq := agg_row_key_injective hkey hky
        subst heq
        exact Multiset.mem_coe.mp hy
  have hmem_eq' : ∀ ys ∈ aggArgLists { c with distinct := false, order := [] } fg,
      ∀ x : Row D c.args, x ∈ ys ↔ x ∈ fg.map (·.select c.argCols) := by
    intro ys hys x
    simp only [aggArgLists, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hys
    obtain ⟨l, hbag, _, rfl⟩ := hys
    rw [← Multiset.mem_coe, ← Multiset.map_coe, hbag]
  obtain ⟨xs₀, hxs₀⟩ := aggArgLists_nonempty c fg
  obtain ⟨ys₀, hys₀⟩ := aggArgLists_nonempty { c with distinct := false, order := [] } fg
  ext o
  simp only [evalAggCall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    refine ⟨ys₀, hys₀, ?_⟩
    exact congrArg Outcome.ofExcept (LawfulDialect.aggDupInsensitive_spec c.op hdup env xs ys₀ fun x =>
      (hmem_eq xs hxs x).trans (hmem_eq' ys₀ hys₀ x).symm)
  · rintro ⟨ys, hys, rfl⟩
    refine ⟨xs₀, hxs₀, ?_⟩
    exact congrArg Outcome.ofExcept (LawfulDialect.aggDupInsensitive_spec c.op hdup env ys xs₀ fun x =>
      (hmem_eq' ys hys x).trans (hmem_eq xs₀ hxs₀ x).symm)

private theorem evalAggCalls_dropDupInsensitive [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    evalAggCalls env aggs grp = evalAggCalls env aggs.dropDupInsensitive grp
  | _, .nil, _ => rfl
  | _, .cons c cs, grp => by
    simp only [AggCalls.dropDupInsensitive, evalAggCalls,
      evalAggCalls_dropDupInsensitive env cs grp]
    cases hc : c.canDropDupInsensitive with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      simp only [AggCall.canDropDupInsensitive, Bool.and_eq_true] at hc
      rw [evalAggCall_dropDupInsensitive env c grp hc.1.2 hc.2]

/-- Dropping `DISTINCT` and `ORDER BY` on duplicate-insensitive aggregate calls
whose argument types have injective grouping keys is unconditionally `Equiv`. -/
theorem agg_dup_insensitive_drop [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} (p : Plan D Γ s) (g : Group s ks) (aggs : AggCalls D s as) :
    Equiv C (.aggregate p g aggs) (.aggregate p g aggs.dropDupInsensitive) := by
  intro M _ ρ
  cases g with
  | scalar =>
    simp only [Outcomes.Rel, eval]
    congr 1; funext b; congr 1
    exact (evalAggCalls_dropDupInsensitive M.env aggs b).symm
  | keys cols =>
    simp only [Outcomes.Rel, eval]
    congr 1; funext b
    simp only [evalGroupKeys]
    congr 1; funext reps; congr 1; funext kv; congr 1
    exact (evalAggCalls_dropDupInsensitive M.env aggs _).symm

/-- Soundness of `aggDupInsensitiveDrop`. -/
theorem aggDupInsensitiveDrop_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggDupInsensitiveDrop p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    simp only [aggDupInsensitiveDrop] at h
    cases hd : aggs.hasDroppableDupInsensitive with
    | false => simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true =>
      simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact agg_dup_insensitive_drop p' grp aggs
  | _ => cases h

/-! ## `agg_unique_simplify` -/

/-- On a bag of cardinality at most `1`, `aggArgLists c fg` is independent of
`c.distinct` and `c.order`. -/
private theorem aggArgLists_of_card_le_one {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) {fg : Bag D s} (hcard : fg.card ≤ 1) :
    aggArgLists c fg = aggArgLists { c with distinct := false, order := [] } fg := by
  have hcases : fg = 0 ∨ ∃ r₀, fg = {r₀} := by
    induction fg using Multiset.induction_on with
    | empty => exact Or.inl rfl
    | @cons x t _ =>
      rw [Multiset.card_cons] at hcard
      have ht : t = 0 := Multiset.card_eq_zero.mp (by omega)
      subst ht
      exact Or.inr ⟨x, rfl⟩
  rcases hcases with rfl | ⟨r₀, rfl⟩
  · ext xs
    simp only [aggArgLists, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    cases hd : c.distinct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> rintro ⟨l, hbag, _, rfl⟩
      · have hl : l = [] := by simpa using hbag
        subst hl
        exact ⟨[], rfl, List.Pairwise.nil, rfl⟩
      · have hl : l = [] := by simpa using hbag
        subst hl
        exact ⟨[], rfl, List.Pairwise.nil, rfl⟩
    | true =>
      simp only [↓reduceIte]
      constructor
      · rintro ⟨l, hsub, _, _, rfl⟩
        have hl : l = [] := by
          cases l with
          | nil => rfl
          | cons a _ => exact False.elim (Multiset.notMem_zero _ (hsub a List.mem_cons_self))
        subst hl
        exact ⟨[], rfl, List.Pairwise.nil, rfl⟩
      · rintro ⟨l, hbag, _, rfl⟩
        have hl : l = [] := by simpa using hbag
        subst hl
        refine ⟨[], (fun _ h => nomatch h), List.Pairwise.nil, ?_, rfl⟩
        exact ⟨fun _ h => False.elim (Multiset.notMem_zero _ h), Multiset.nodup_zero,
          fun _ h => False.elim (Multiset.notMem_zero _ h)⟩
  · ext xs
    simp only [aggArgLists, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    cases hd : c.distinct with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> rintro ⟨l, hbag, _, rfl⟩
      · have hl : l = [r₀] := Multiset.coe_eq_singleton.mp hbag
        subst hl
        exact ⟨[r₀], rfl, List.pairwise_singleton _ _, rfl⟩
      · have hl : l = [r₀] := Multiset.coe_eq_singleton.mp hbag
        subst hl
        exact ⟨[r₀], rfl, List.pairwise_singleton _ _, rfl⟩
    | true =>
      simp only [↓reduceIte]
      constructor
      · rintro ⟨l, hsub, _, hrep, rfl⟩
        have hl : l = [r₀] := by
          cases l with
          | nil =>
            have hcov := hrep.2.2 (r₀.select c.argCols) (by simp)
            simp at hcov
          | cons a rest =>
            have ha : a = r₀ := Multiset.mem_singleton.mp (hsub a List.mem_cons_self)
            subst ha
            cases rest with
            | nil => rfl
            | cons b rest' =>
              have hb : b = a :=
                Multiset.mem_singleton.mp (hsub b (List.mem_cons_of_mem _ List.mem_cons_self))
              subst hb
              have hnd := hrep.2.1
              simp only [List.map_cons, Multiset.map_coe, Multiset.coe_nodup, List.nodup_cons,
                List.mem_cons] at hnd
              exact absurd (Or.inl trivial) hnd.1
        subst hl
        exact ⟨[r₀], rfl, List.pairwise_singleton _ _, rfl⟩
      · rintro ⟨l, hbag, _, rfl⟩
        have hl : l = [r₀] := Multiset.coe_eq_singleton.mp hbag
        subst hl
        refine ⟨[r₀], (fun row hrow => by simp [List.mem_singleton.mp hrow]),
          List.pairwise_singleton _ _, ?_, rfl⟩
        refine ⟨fun x hx => by simpa using hx, ?_, fun x hx => ?_⟩
        · simp only [List.map_cons, List.map_nil, Multiset.map_coe, Multiset.coe_nodup]
          exact List.nodup_singleton _
        · simp only [Multiset.mem_map, Multiset.mem_singleton] at hx
          obtain ⟨y, rfl, rfl⟩ := hx
          simp

/-- If `(b.map (fun r => Row.key (r.select cols))).Nodup`, then for any `kv`,
the group of rows in `b` matching `Row.key kv` has cardinality at most `1`. -/
private theorem group_card_le_one_of_nodup {s ks : Schema D} {b : Bag D s} {cols : Cols s ks}
    (hnd : (b.map fun r => Row.key (r.select cols)).Nodup) (kv : Row D ks) :
    (b.filter fun r => Row.key (r.select cols) == Row.key kv).card ≤ 1 := by
  let grp := b.filter fun r => Row.key (r.select cols) == Row.key kv
  have hnd_grp : (grp.map fun r => Row.key (r.select cols)).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ b)) hnd
  have hconst : (grp.map fun r => Row.key (r.select cols)) = grp.map (fun _ => Row.key kv) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    exact beq_iff_eq.mp (Multiset.mem_filter.mp hr).2
  rw [hconst] at hnd_grp
  have hgen : ∀ (g : Bag D s), (g.map fun _ => Row.key kv).Nodup → g.card ≤ 1 := by
    intro g hg
    induction g using Multiset.induction_on with
    | empty => simp
    | @cons x t _ =>
      rw [Multiset.map_cons, Multiset.nodup_cons] at hg
      have ht : t = 0 := by
        cases ht' : t using Multiset.induction_on with
        | empty => rfl
        | cons y u =>
          exfalso
          exact hg.1 (Multiset.mem_map.mpr ⟨y, ht' ▸ Multiset.mem_cons_self y u, rfl⟩)
      subst ht
      simp
  exact hgen grp hnd_grp

private theorem evalAggCalls_dropDistinctOrder_of_card_le_one (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → {grp : Bag D s} → grp.card ≤ 1 →
    evalAggCalls env aggs grp = evalAggCalls env aggs.dropDistinctOrder grp
  | _, .nil, _, _ => rfl
  | _, .cons c cs, grp, hcard => by
    have hfg : (aggFilterBag c.filter grp).card ≤ 1 := by
      unfold aggFilterBag
      cases c.filter with
      | none => exact hcard
      | some _ => exact Nat.le_trans (Multiset.card_le_card (Multiset.filter_le _ grp)) hcard
    simp only [AggCalls.dropDistinctOrder, evalAggCalls,
      evalAggCalls_dropDistinctOrder_of_card_le_one env cs hcard]
    congr 1
    simp only [evalAggCall]
    rw [aggArgLists_of_card_le_one c hfg]

/-- Dropping `DISTINCT` and `ORDER BY` from all aggregate calls when the grouping
keys are a unique key of `p` is `Equiv`. -/
theorem agg_unique_simplify {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} (p : Plan D Γ s) (cols : Cols s ks) (aggs : AggCalls D s as)
    (huniq : Plan.UniqueKeys C p cols) :
    Equiv C (.aggregate p (.keys cols) aggs)
      (.aggregate p (.keys cols) aggs.dropDistinctOrder) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · have hnd := huniq M hM ρ b hb
      refine Or.inr (Or.inr ⟨b, hb, ?_⟩)
      simp only [evalGroupKeys] at hr ⊢
      have heq : (fun kv => Outcomes.map (Row.append kv) (evalAggCalls M.env aggs.dropDistinctOrder
            (b.filter fun r => Row.key (r.select cols) == Row.key kv))) =
          (fun kv => Outcomes.map (Row.append kv) (evalAggCalls M.env aggs
            (b.filter fun r => Row.key (r.select cols) == Row.key kv))) := by
        funext kv
        rw [evalAggCalls_dropDistinctOrder_of_card_le_one M.env aggs (group_card_le_one_of_nodup hnd kv)]
      rw [heq] at hr
      exact hr
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · have hnd := huniq M hM ρ b hb
      refine Or.inr (Or.inr ⟨b, hb, ?_⟩)
      simp only [evalGroupKeys] at hr ⊢
      have heq : (fun kv => Outcomes.map (Row.append kv) (evalAggCalls M.env aggs.dropDistinctOrder
            (b.filter fun r => Row.key (r.select cols) == Row.key kv))) =
          (fun kv => Outcomes.map (Row.append kv) (evalAggCalls M.env aggs
            (b.filter fun r => Row.key (r.select cols) == Row.key kv))) := by
        funext kv
        rw [evalAggCalls_dropDistinctOrder_of_card_le_one M.env aggs (group_card_le_one_of_nodup hnd kv)]
      rw [heq]
      exact hr

/-- Soundness of `aggUniqueSimplify`. -/
theorem aggUniqueSimplify_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggUniqueSimplify C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases grp with
    | scalar => cases h
    | keys cols =>
      simp only [aggUniqueSimplify] at h
      cases hc : (p'.uniqueKeys C cols && aggs.hasDistinctOrOrder) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Bool.and_eq_true] at hc
        exact agg_unique_simplify p' cols aggs (Plan.uniqueKeys_sound hc.1)
  | _ => cases h

/-! ## `agg_keys_no_calls` -/

/-- Eliminating a grouped aggregate with no aggregate calls when the grouping keys
are already a unique key of `p` is `Equiv`. -/
theorem agg_keys_no_calls {C : List (Constraint D)} {Γ : Ctx D}
    {s ks : Schema D} (p : Plan D Γ s) (cols : Cols s ks)
    (huniq : Plan.UniqueKeys C p cols) :
    Equiv C (.aggregate p (.keys cols) .nil) (.project p cols.toExprsNil) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  ext r
  have hbag : ∀ b : Bag D s, (b.map fun row => Row.key (row.select cols)).Nodup →
      evalGroupKeys M.env cols .nil b =
        evalBagMap b fun row => evalEs M (.row row ρ) cols.toExprsNil := by
    intro b hnd
    have hnd' : ((b.map (·.select cols)).map Row.key).Nodup := by
      simpa only [Multiset.map_map, Function.comp_def] using hnd
    simp only [evalGroupKeys, evalAggCalls, Outcomes.map_pure,
      distinctOutcomes_of_nodup hnd', Outcomes.bind_pure]
    rw [evalBagMap_pure, Multiset.map_map]
    have hcongr : (fun row => evalEs M (.row row ρ) cols.toExprsNil) =
        (fun row => Outcomes.pure (Row.append (row.select cols) .nil)) := by
      funext row; exact evalEs_toExprsNil M row ρ cols
    rw [hcongr, evalBagMap_pure]
    rfl
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · refine Or.inr (Or.inr ⟨b, hb, ?_⟩)
      dsimp only at hr ⊢
      rw [hbag b (huniq M hM ρ b hb)]
      exact hr
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · refine Or.inr (Or.inr ⟨b, hb, ?_⟩)
      dsimp only at hr ⊢
      rw [← hbag b (huniq M hM ρ b hb)]
      exact hr

/-- Soundness of `aggKeysNoCalls`. -/
theorem aggKeysNoCalls_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggKeysNoCalls C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases grp with
    | scalar => cases h
    | keys cols =>
      cases aggs with
      | nil =>
        simp only [aggKeysNoCalls] at h
        cases hu : p'.uniqueKeys C cols with
        | false => simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact agg_keys_no_calls p' cols (Plan.uniqueKeys_sound hu)
      | cons _ _ => cases h
  | _ => cases h

/-! ## `filter_push_aggregate` -/

/-- Renaming `eKeys` along `Ren.mapHead Col.inl` evaluates under `Row.append kv av`
the same as `eKeys` under `kv`. -/
private theorem evalE_rename_inl_agg (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ks as : Schema D} {t : D.Ty} (eKeys : Expr D (.row ks :: Γ) t)
    (row : Row D (ks ++ as)) :
    evalE M (.row row ρ) (eKeys.rename (Ren.mapHead Col.inl)) =
      evalE M (.row (aggRowLeft row) ρ) eKeys :=
  evalE_rename M (RenAgrees.mapHead Col.inl ρ fun c => (aggRowLeft_get row c).symm) eKeys

/-- Renaming `eKeys` along `Ren.mapHead cols.get` evaluates under `r` the same as
`eKeys` under `r.select cols`. -/
private theorem evalE_rename_cols (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s ks : Schema D} {t : D.Ty} (cols : Cols s ks) (eKeys : Expr D (.row ks :: Γ) t)
    (r : Row D s) :
    evalE M (.row r ρ) (eKeys.rename (Ren.mapHead fun c => cols.get c)) =
      evalE M (.row (r.select cols) ρ) eKeys :=
  evalE_rename M (RenAgrees.mapHead (fun c => cols.get c) ρ fun c => (Row.get_select r cols c).symm) eKeys

private theorem row_key_append_nulls {ks as : Schema D} {u v : Row D ks}
    (huv : Row.key u = Row.key v) :
    Row.key (Row.append u (Row.nulls as)) = Row.key (Row.append v (Row.nulls as)) := by
  induction ks with
  | nil => cases u; cases v; rfl
  | cons t ts ih =>
    cases u with
    | cons x xs =>
      cases v with
      | cons y ys =>
        simp only [Row.key, HList.cons.injEq] at huv
        exact congrArg₂ HList.cons huv.1 (ih huv.2)

/-- If `eKeys.rename (Ren.mapHead Col.inl)` respects keys and `D.keyIsId D.boolTy = true`,
then `(evalE M (.row kv ρ) eKeys).map truthOf` depends only on `Row.key kv`. -/
private theorem evalE_eKeys_map_truthOf_eq_of_key_eq [LawfulDialect D] {C : List (Constraint D)}
    {M : Model D} (hM : M ⊨ C) {Γ : Ctx D} {ks as : Schema D} (ρ : Valuation D Γ)
    (eKeys : Expr D (.row ks :: Γ) D.boolTy)
    (hrk : Expr.RespectsKeys C (eKeys.rename (Ren.mapHead (Col.inl (b := as)))))
    (hb : D.keyIsId D.boolTy = true) {kv₁ kv₂ : Row D ks} (hkv : Row.key kv₁ = Row.key kv₂) :
    (evalE M (.row kv₁ ρ) eKeys).map truthOf = (evalE M (.row kv₂ ρ) eKeys).map truthOf := by
  have hsub : ∀ {u v : Row D ks}, Row.key u = Row.key v →
      (evalE M (.row u ρ) eKeys).map truthOf ⊆ (evalE M (.row v ρ) eKeys).map truthOf := by
    intro u v huv o ho
    have hrkey : Row.key (Row.append u (Row.nulls as)) = Row.key (Row.append v (Row.nulls as)) :=
      row_key_append_nulls huv
    have hag := hrk M hM (.row (Row.append u (Row.nulls as)) ρ)
      (.row (Row.append v (Row.nulls as)) ρ) (.row hrkey (Valuation.KeyEq.refl ρ))
    have hu_eq : evalE M (.row (Row.append u (Row.nulls as)) ρ) (eKeys.rename (Ren.mapHead Col.inl)) =
        evalE M (.row u ρ) eKeys := by
      rw [evalE_rename_inl_agg, aggRowLeft_append]
    have hv_eq : evalE M (.row (Row.append v (Row.nulls as)) ρ) (eKeys.rename (Ren.mapHead Col.inl)) =
        evalE M (.row v ρ) eKeys := by
      rw [evalE_rename_inl_agg, aggRowLeft_append]
    rw [hu_eq, hv_eq] at hag
    rcases ho with ⟨w, hw, rfl⟩
    cases w with
    | err => exact ⟨.err, hag.1 hw, rfl⟩
    | diverge => exact ⟨.diverge, hag.2.1 hw, rfl⟩
    | ok x =>
      obtain ⟨y, hy, hxy⟩ := hag.2.2 x hw
      have heq : x = y := by
        cases x with
        | none => cases y with | none => rfl | some _ => cases hxy
        | some vx => cases y with
          | none => cases hxy
          | some vy =>
            simp only [Option.map_some, Option.some.injEq] at hxy
            exact congrArg some (LawfulDialect.keyIsId_spec D.boolTy hb vx vy hxy)
      subst heq
      exact ⟨.ok x, hy, rfl⟩
  exact Set.Subset.antisymm (hsub hkv) (hsub hkv.symm)

/-- On one bag `b` and a deterministic predicate `f : Row D ks → Outcome (Option Bool)`
that depends only on `Row.key`, pushing the filter into `evalGroupKeys` satisfies
`RefinesRemoveErr` unconditionally, and `Equiv` when `aggs` is error-free. -/
private theorem filter_push_evalGroupKeys_bag [LawfulDialect D] (env : D.Env)
    {s ks as : Schema D} (cols : Cols s ks) (aggs : AggCalls D s as) (b : Bag D s)
    (f : Row D ks → Outcome (Option Bool))
    (hf_key : ∀ kv₁ kv₂, Row.key kv₁ = Row.key kv₂ → f kv₁ = f kv₂) :
    let lhs := (evalGroupKeys env cols aggs b).bind fun out =>
      evalBagFilter out fun row => {f (aggRowLeft row)}
    let rhs := (evalBagFilter b fun r => {f (r.select cols)}).bind
      (evalGroupKeys env cols aggs)
    Outcomes.Rel .refinesRemoveErr lhs rhs ∧
    (aggs.ErrorFree → lhs = rhs) := by
  dsimp only
  have hne_agg : ∀ kv, (Outcomes.map (Row.append kv)
      (evalAggCalls env aggs (b.filter fun r => Row.key (r.select cols) == Row.key kv))).Nonempty := by
    intro kv
    obtain ⟨o, ho⟩ := evalAggCalls_nonempty env aggs _
    exact ⟨o.map (Row.append kv), o, ho, rfl⟩
  have hnd_agg : ∀ kv, .diverge ∉ Outcomes.map (Row.append kv)
      (evalAggCalls env aggs (b.filter fun r => Row.key (r.select cols) == Row.key kv)) := fun kv =>
    Outcomes.diverge_not_mem_map (diverge_not_mem_evalAggCalls env aggs _)
  have hne_gk : (evalGroupKeys env cols aggs b).Nonempty := by
    obtain ⟨reps, hreps⟩ := exists_isDistinctRep (b.map (·.select cols))
    obtain ⟨o, ho⟩ := evalBagMap_nonempty reps hne_agg
    exact ⟨o, Or.inr (Or.inr ⟨reps, ⟨reps, hreps, rfl⟩, ho⟩)⟩
  have hnd_gk : .diverge ∉ evalGroupKeys env cols aggs b := by
    rintro (⟨hbad, _⟩ | ⟨_, hdiv⟩ | ⟨reps, _, hmap⟩)
    · cases hbad
    · exact diverge_not_mem_distinctOutcomes _ hdiv
    · exact diverge_not_mem_evalBagMap hnd_agg hmap
  have hmem_row_of : ∀ r₀ ∈ b, ∀ out, .ok out ∈ evalGroupKeys env cols aggs b →
      ∃ row ∈ out, f (aggRowLeft row) = f (r₀.select cols) := by
    intro r₀ hr₀ out hout
    obtain ⟨reps, hreps_mem, hmap⟩ := Outcomes.ok_mem_bind.mp hout
    obtain ⟨reps', hrep, hreps_eq⟩ := hreps_mem
    cases hreps_eq
    have hcov : Row.key (r₀.select cols) ∈ reps.map Row.key :=
      hrep.2.2 (r₀.select cols) (Multiset.mem_map.mpr ⟨r₀, hr₀, rfl⟩)
    obtain ⟨kv, hkv_mem, hkv_key⟩ := Multiset.mem_map.mp hcov
    obtain ⟨row, hrow_mem, hrow_ok⟩ := exists_target_of_ok_mem_evalBagMap hmap kv hkv_mem
    obtain ⟨av, _, hrow_eq⟩ := hrow_ok
    cases av with
    | err => cases hrow_eq
    | diverge => cases hrow_eq
    | ok av' =>
      simp only [Outcome.map, Outcome.ok.injEq] at hrow_eq
      subst hrow_eq
      refine ⟨Row.append kv av', hrow_mem, ?_⟩
      rw [aggRowLeft_append, hf_key kv (r₀.select cols) hkv_key]
  -- Case 1: some row of `b` errors under `f`.
  by_cases herr : ∃ r ∈ b, f (r.select cols) = .err
  · have ⟨r₀, hr₀, hfr₀⟩ := herr
    have hexOut_of : ∀ out, .ok out ∈ evalGroupKeys env cols aggs b →
        ∃ row ∈ out, f (aggRowLeft row) = .err := fun out hout => by
      obtain ⟨row, hrow, heq⟩ := hmem_row_of r₀ hr₀ out hout
      exact ⟨row, hrow, heq.trans hfr₀⟩
    have herr_lhs : .err ∈ (evalGroupKeys env cols aggs b).bind
        (fun out => evalBagFilter out fun row => {f (aggRowLeft row)}) := by
      obtain ⟨x, hx⟩ := hne_gk
      cases x with
      | err => exact Or.inl ⟨rfl, hx⟩
      | diverge => exact absurd hx hnd_gk
      | ok out =>
        refine Or.inr (Or.inr ⟨out, hx, ?_⟩)
        dsimp only
        rw [evalBagFilter_singleton]
        have hex := hexOut_of out hx
        by_cases hdo : ∃ row ∈ out, f (aggRowLeft row) = .diverge
        · simp only [hex, hdo, ↓reduceIte]; exact Or.inl rfl
        · simp only [hex, hdo, ↓reduceIte]; rfl
    by_cases hdiv : ∃ r ∈ b, f (r.select cols) = .diverge
    · -- Both `.err` and `.diverge` occur in `f` on `b`.
      have hrhs : (evalBagFilter b fun r => {f (r.select cols)}).bind
          (evalGroupKeys env cols aggs) = ({.err, .diverge} : Outcomes _) := by
        rw [evalBagFilter_singleton]
        simp only [herr, hdiv, ↓reduceIte]
        ext o
        simp only [Outcomes.bind, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h | h, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · cases h
          · cases h
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, Or.inl trivial⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr trivial⟩)
      obtain ⟨r₁, hr₁, hfr₁⟩ := hdiv
      refine ⟨fun hne => absurd herr_lhs hne, fun haggs_ef => ?_⟩
      have hgk_noerr : .err ∉ evalGroupKeys env cols aggs b := by
        rintro (⟨_, he⟩ | ⟨hbad, _⟩ | ⟨reps, _, hmap⟩)
        · exact error_not_mem_distinctOutcomes _ he
        · cases hbad
        · exact error_not_mem_evalBagMap (fun kv =>
            Outcomes.error_not_mem_map (haggs_ef env _)) hmap
      rw [hrhs]
      ext o
      constructor
      · rintro (⟨rfl, herr'⟩ | ⟨rfl, hdiv'⟩ | ⟨out, hout, hflt⟩)
        · exact absurd herr' hgk_noerr
        · exact absurd hdiv' hnd_gk
        · dsimp only at hflt
          rw [evalBagFilter_singleton] at hflt
          have hex := hexOut_of out hout
          have hd_out : ∃ row ∈ out, f (aggRowLeft row) = .diverge := by
            obtain ⟨row, hrow, heq⟩ := hmem_row_of r₁ hr₁ out hout
            exact ⟨row, hrow, heq.trans hfr₁⟩
          simp only [hex, hd_out, ↓reduceIte] at hflt
          exact hflt
      · intro ho
        obtain ⟨x, hx⟩ := hne_gk
        cases x with
        | err => exact absurd hx hgk_noerr
        | diverge => exact absurd hx hnd_gk
        | ok out =>
          refine Or.inr (Or.inr ⟨out, hx, ?_⟩)
          dsimp only
          rw [evalBagFilter_singleton]
          have hex := hexOut_of out hx
          have hd_out : ∃ row ∈ out, f (aggRowLeft row) = .diverge := by
            obtain ⟨row, hrow, heq⟩ := hmem_row_of r₁ hr₁ out hx
            exact ⟨row, hrow, heq.trans hfr₁⟩
          simp only [hex, hd_out, ↓reduceIte]
          exact ho
    · -- Only `.err`, no `.diverge` in `f` on `b`.
      have hrhs : (evalBagFilter b fun r => {f (r.select cols)}).bind
          (evalGroupKeys env cols aggs) = Outcomes.err := by
        rw [evalBagFilter_singleton]
        simp only [herr, hdiv, ↓reduceIte, Outcomes.bind_err]
      have hno_div_out : ∀ out, .ok out ∈ evalGroupKeys env cols aggs b →
          ¬ ∃ row ∈ out, f (aggRowLeft row) = .diverge := by
        intro out hout
        obtain ⟨reps, hreps_mem, hmap⟩ := Outcomes.ok_mem_bind.mp hout
        obtain ⟨reps', hrep, hreps_eq⟩ := hreps_mem
        cases hreps_eq
        rintro ⟨row, hrow, hfd⟩
        obtain ⟨kv, hkv, hFkv⟩ := exists_of_ok_mem_evalBagMap hmap row hrow
        obtain ⟨av, _, hav⟩ := hFkv
        cases av with
        | err => cases hav
        | diverge => cases hav
        | ok av' =>
          simp only [Outcome.map, Outcome.ok.injEq] at hav
          subst hav
          rw [aggRowLeft_append] at hfd
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep.1 kv hkv)
          exact hdiv ⟨r, hr, hfd⟩
      have hlhs : (evalGroupKeys env cols aggs b).bind
          (fun out => evalBagFilter out fun row => {f (aggRowLeft row)}) = Outcomes.err := by
        ext o
        simp only [Outcomes.err, Set.mem_singleton_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, hdiv'⟩ | ⟨out, hout, hflt⟩)
          · rfl
          · exact absurd hdiv' hnd_gk
          · dsimp only at hflt
            rw [evalBagFilter_singleton] at hflt
            have hex := hexOut_of out hout
            have hnod := hno_div_out out hout
            simp only [hex, hnod, ↓reduceIte] at hflt
            exact hflt
        · rintro rfl
          exact herr_lhs
      rw [hlhs, hrhs]
      exact ⟨fun h => absurd rfl h, fun _ => rfl⟩
  -- Case 2: no row errors under `f`, but some row diverges under `f`.
  · by_cases hdiv : ∃ r ∈ b, f (r.select cols) = .diverge
    · have hrhs : (evalBagFilter b fun r => {f (r.select cols)}).bind
          (evalGroupKeys env cols aggs) = Outcomes.diverge := by
        rw [evalBagFilter_singleton]
        simp only [herr, hdiv, ↓reduceIte, Outcomes.bind_diverge]
      obtain ⟨r₀, hr₀, hfr₀⟩ := hdiv
      have hflt_div : ∀ out, .ok out ∈ evalGroupKeys env cols aggs b →
          evalBagFilter out (fun row => {f (aggRowLeft row)}) = Outcomes.diverge := by
        intro out hout
        obtain ⟨reps, hreps_mem, hmap⟩ := Outcomes.ok_mem_bind.mp hout
        obtain ⟨reps', hrep, hreps_eq⟩ := hreps_mem
        cases hreps_eq
        have hno : ¬ ∃ row ∈ out, f (aggRowLeft row) = .err := by
          rintro ⟨row, hrow, hfe⟩
          obtain ⟨kv, hkv, hFkv⟩ := exists_of_ok_mem_evalBagMap hmap row hrow
          obtain ⟨av, _, hav⟩ := hFkv
          cases av with
          | err => cases hav
          | diverge => cases hav
          | ok av' =>
            simp only [Outcome.map, Outcome.ok.injEq] at hav
            subst hav
            rw [aggRowLeft_append] at hfe
            obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep.1 kv hkv)
            exact herr ⟨r, hr, hfe⟩
        have hd_out : ∃ row ∈ out, f (aggRowLeft row) = .diverge := by
          obtain ⟨row, hrow, heq⟩ := hmem_row_of r₀ hr₀ out hout
          exact ⟨row, hrow, heq.trans hfr₀⟩
        rw [evalBagFilter_singleton]
        simp only [hno, hd_out, ↓reduceIte]
      rw [hrhs]
      constructor
      · intro hnoerr o ho
        rw [Outcomes.diverge, Set.mem_singleton_iff] at ho; subst ho
        obtain ⟨x, hx⟩ := hne_gk
        cases x with
        | err => exact absurd (Or.inl ⟨rfl, hx⟩) hnoerr
        | diverge => exact absurd hx hnd_gk
        | ok out =>
          refine Or.inr (Or.inr ⟨out, hx, ?_⟩)
          dsimp only; rw [hflt_div out hx]; rfl
      · intro haggs_ef
        have hgk_noerr : .err ∉ evalGroupKeys env cols aggs b := by
          rintro (⟨_, he⟩ | ⟨hbad, _⟩ | ⟨reps, _, hmap⟩)
          · exact error_not_mem_distinctOutcomes _ he
          · cases hbad
          · exact error_not_mem_evalBagMap (fun kv => Outcomes.error_not_mem_map (haggs_ef env _)) hmap
        ext o
        simp only [Outcomes.diverge, Set.mem_singleton_iff]
        constructor
        · rintro (⟨rfl, he⟩ | ⟨rfl, hd⟩ | ⟨out, hout, hflt⟩)
          · exact absurd he hgk_noerr
          · exact absurd hd hnd_gk
          · dsimp only at hflt; rw [hflt_div out hout] at hflt; exact hflt
        · rintro rfl
          obtain ⟨x, hx⟩ := hne_gk
          cases x with
          | err => exact absurd hx hgk_noerr
          | diverge => exact absurd hx hnd_gk
          | ok out =>
            refine Or.inr (Or.inr ⟨out, hx, ?_⟩)
            dsimp only; rw [hflt_div out hx]; rfl
    -- Case 3: `f` never errors and never diverges on any row of `b`.
    · let keep : Row D ks → Bool := fun kv => isOkTrue (f kv)
      have hkeep_key : ∀ kv₁ kv₂, Row.key kv₁ = Row.key kv₂ → keep kv₁ = keep kv₂ :=
        fun kv₁ kv₂ hk => congrArg isOkTrue (hf_key kv₁ kv₂ hk)
      let b' : Bag D s := b.filter fun r => keep (r.select cols) = true
      have hflt_b : evalBagFilter b (fun r => {f (r.select cols)}) = Outcomes.pure b' := by
        rw [evalBagFilter_singleton]
        simp only [herr, hdiv, ↓reduceIte]
        rfl
      rw [hflt_b, Outcomes.bind_pure]
      have hgrp_eq : ∀ kv, keep kv = true →
          (b'.filter fun r => Row.key (r.select cols) == Row.key kv) =
          (b.filter fun r => Row.key (r.select cols) == Row.key kv) := by
        intro kv hkv
        ext r
        simp only [b', Multiset.count_filter]
        by_cases hkey : (Row.key (r.select cols) == Row.key kv) = true
        · have hk' : keep (r.select cols) = true := by
            rw [hkeep_key (r.select cols) kv (beq_iff_eq.mp hkey), hkv]
          simp only [hkey, hk', ↓reduceIte]
        · simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      let F : Row D ks → Outcomes (Row D (ks ++ as)) := fun kv =>
        Outcomes.map (Row.append kv) (evalAggCalls env aggs
          (b.filter fun r => Row.key (r.select cols) == Row.key kv))
      let F' : Row D ks → Outcomes (Row D (ks ++ as)) := fun kv =>
        Outcomes.map (Row.append kv) (evalAggCalls env aggs
          (b'.filter fun r => Row.key (r.select cols) == Row.key kv))
      have hF_ne : ∀ kv, (F kv).Nonempty := hne_agg
      have hF_nd : ∀ kv, .diverge ∉ F kv := hnd_agg
      have hF_left : ∀ kv row, .ok row ∈ F kv → aggRowLeft row = kv := by
        intro kv row hrow
        obtain ⟨o, _, hoeq⟩ := hrow
        cases o with
        | err => cases hoeq
        | diverge => cases hoeq
        | ok av =>
          simp only [Outcome.map, Outcome.ok.injEq] at hoeq
          subst hoeq
          exact aggRowLeft_append kv av
      have hF_eq_F' : ∀ kv, keep kv = true → F' kv = F kv := fun kv hkv => by
        simp only [F, F', hgrp_eq kv hkv]
      -- For any `reps` covering `b`, filtering `evalBagMap reps F` by `f ∘ aggRowLeft`
      -- yields `Outcomes.both (evalBagMap repsKeep F) (evalBagMap repsDrop F) (fun ok _ => pure ok)`.
      have hrep_split : ∀ reps : Bag D ks,
          IsDistinctRep (b.map (·.select cols)) reps →
          let repsKeep := reps.filter fun kv => keep kv = true
          let repsDrop := reps.filter fun kv => keep kv ≠ true
          IsDistinctRep (b'.map (·.select cols)) repsKeep ∧
          (evalBagMap reps F).bind (fun out => evalBagFilter out fun row => {f (aggRowLeft row)}) =
            Outcomes.both (evalBagMap repsKeep F) (evalBagMap repsDrop F) fun outKeep _ =>
              Outcomes.pure outKeep := by
        intro reps hrep
        dsimp only
        set repsKeep := reps.filter fun kv => keep kv = true
        set repsDrop := reps.filter fun kv => keep kv ≠ true
        have hsplit : reps = repsKeep + repsDrop := (Multiset.filter_add_not _ reps).symm
        have hnoerr_reps : ∀ kv ∈ reps, f kv ≠ .err := fun kv hkv => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep.1 kv hkv)
          exact fun hfe => herr ⟨r, hr, hfe⟩
        have hnodiv_reps : ∀ kv ∈ reps, f kv ≠ .diverge := fun kv hkv => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep.1 kv hkv)
          exact fun hfd => hdiv ⟨r, hr, hfd⟩
        have hfilt_pair : ∀ outKeep outDrop,
            .ok outKeep ∈ evalBagMap repsKeep F →
            .ok outDrop ∈ evalBagMap repsDrop F →
            evalBagFilter (outKeep + outDrop) (fun row => {f (aggRowLeft row)}) =
              Outcomes.pure outKeep := by
          intro outKeep outDrop hokK hokD
          have hkeep_rows : ∀ row ∈ outKeep,
              f (aggRowLeft row) ≠ .err ∧ f (aggRowLeft row) ≠ .diverge ∧ keep (aggRowLeft row) = true := by
            intro row hrow
            obtain ⟨kv, hkv, hFkv⟩ := exists_of_ok_mem_evalBagMap hokK row hrow
            have hl := hF_left kv row hFkv
            rw [hl]
            obtain ⟨hkv_reps, hkv_keep⟩ := Multiset.mem_filter.mp hkv
            exact ⟨hnoerr_reps kv hkv_reps, hnodiv_reps kv hkv_reps, hkv_keep⟩
          have hdrop_rows : ∀ row ∈ outDrop,
              f (aggRowLeft row) ≠ .err ∧ f (aggRowLeft row) ≠ .diverge ∧ keep (aggRowLeft row) ≠ true := by
            intro row hrow
            obtain ⟨kv, hkv, hFkv⟩ := exists_of_ok_mem_evalBagMap hokD row hrow
            have hl := hF_left kv row hFkv
            rw [hl]
            obtain ⟨hkv_reps, hkv_drop⟩ := Multiset.mem_filter.mp hkv
            exact ⟨hnoerr_reps kv hkv_reps, hnodiv_reps kv hkv_reps, hkv_drop⟩
          rw [evalBagFilter_singleton]
          have hno : ¬ ∃ row ∈ outKeep + outDrop, f (aggRowLeft row) = .err := by
            rintro ⟨row, hrow, hfe⟩
            rcases Multiset.mem_add.mp hrow with h1 | h2
            · exact (hkeep_rows row h1).1 hfe
            · exact (hdrop_rows row h2).1 hfe
          have hnd : ¬ ∃ row ∈ outKeep + outDrop, f (aggRowLeft row) = .diverge := by
            rintro ⟨row, hrow, hfd⟩
            rcases Multiset.mem_add.mp hrow with h1 | h2
            · exact (hkeep_rows row h1).2.1 hfd
            · exact (hdrop_rows row h2).2.1 hfd
          simp only [hno, hnd, ↓reduceIte]
          congr 1
          rw [Multiset.filter_add]
          have hfK : outKeep.filter (fun row => isOkTrue (f (aggRowLeft row)) = true) = outKeep :=
            Multiset.filter_eq_self.mpr fun row hrow => (hkeep_rows row hrow).2.2
          have hfD : outDrop.filter (fun row => isOkTrue (f (aggRowLeft row)) = true) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun row hrow =>
              (hdrop_rows row (Multiset.mem_filter.mp hrow).1).2.2 (Multiset.mem_filter.mp hrow).2
          rw [hfK, hfD, add_zero]
        constructor
        · refine ⟨fun kv hkv => ?_, ?_, fun kv hkv => ?_⟩
          · obtain ⟨hkv_reps, hkv_keep⟩ := Multiset.mem_filter.mp hkv
            obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep.1 kv hkv_reps)
            exact Multiset.mem_map.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, hkv_keep⟩, rfl⟩
          · exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ reps)) hrep.2.1
          · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hkv
            obtain ⟨hrb, hrk⟩ := Multiset.mem_filter.mp hr
            obtain ⟨kv', hkv', hkey⟩ :=
              Multiset.mem_map.mp (hrep.2.2 (r.select cols) (Multiset.mem_map.mpr ⟨r, hrb, rfl⟩))
            have hkv'_keep : keep kv' = true := by
              rw [hkeep_key kv' (r.select cols) hkey, hrk]
            exact Multiset.mem_map.mpr ⟨kv', Multiset.mem_filter.mpr ⟨hkv', hkv'_keep⟩, hkey⟩
        · rw [hsplit, evalBagMap_add repsKeep repsDrop hF_ne, Outcomes.bind_both]
          ext o
          constructor
          · rintro ⟨oK, hoK, oD, hoD, ho⟩
            cases oK with
            | err => exact ⟨.err, hoK, oD, hoD, by cases oD <;> exact ho⟩
            | diverge => exact absurd hoK (diverge_not_mem_evalBagMap hF_nd)
            | ok outK =>
              cases oD with
              | err => exact ⟨.ok outK, hoK, .err, hoD, ho⟩
              | diverge => exact absurd hoD (diverge_not_mem_evalBagMap hF_nd)
              | ok outD =>
                dsimp only at ho ⊢
                rw [Outcomes.bind_pure, hfilt_pair outK outD hoK hoD] at ho
                exact ⟨.ok outK, hoK, .ok outD, hoD, ho⟩
          · rintro ⟨oK, hoK, oD, hoD, ho⟩
            cases oK with
            | err => exact ⟨.err, hoK, oD, hoD, by cases oD <;> exact ho⟩
            | diverge => exact absurd hoK (diverge_not_mem_evalBagMap hF_nd)
            | ok outK =>
              cases oD with
              | err => exact ⟨.ok outK, hoK, .err, hoD, ho⟩
              | diverge => exact absurd hoD (diverge_not_mem_evalBagMap hF_nd)
              | ok outD =>
                refine ⟨.ok outK, hoK, .ok outD, hoD, ?_⟩
                dsimp only at ho ⊢
                rw [Outcomes.bind_pure, hfilt_pair outK outD hoK hoD]
                exact ho
      -- Conversely, every `reps'` of `b'` extends to a `reps = reps' + repsDrop` of `b`.
      have hrep_extend : ∀ reps' : Bag D ks,
          IsDistinctRep (b'.map (·.select cols)) reps' →
          ∃ repsDrop : Bag D ks,
            IsDistinctRep (b.map (·.select cols)) (reps' + repsDrop) ∧
            (reps' + repsDrop).filter (fun kv => keep kv = true) = reps' ∧
            (reps' + repsDrop).filter (fun kv => keep kv ≠ true) = repsDrop := by
        intro reps' hrep'
        let bDrop : Bag D s := b.filter fun r => keep (r.select cols) ≠ true
        obtain ⟨repsDrop, hrepDrop⟩ := exists_isDistinctRep (bDrop.map (·.select cols))
        have hK_all : ∀ kv ∈ reps', keep kv = true := fun kv hkv => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep'.1 kv hkv)
          exact (Multiset.mem_filter.mp hr).2
        have hD_all : ∀ kv ∈ repsDrop, keep kv ≠ true := fun kv hkv => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrepDrop.1 kv hkv)
          exact (Multiset.mem_filter.mp hr).2
        have hrep_sum : IsDistinctRep (b.map (·.select cols)) (reps' + repsDrop) := by
          refine ⟨fun kv hkv => ?_, ?_, fun kv hkv => ?_⟩
          · rcases Multiset.mem_add.mp hkv with h1 | h2
            · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep'.1 kv h1)
              exact Multiset.mem_map.mpr ⟨r, (Multiset.mem_filter.mp hr).1, rfl⟩
            · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrepDrop.1 kv h2)
              exact Multiset.mem_map.mpr ⟨r, (Multiset.mem_filter.mp hr).1, rfl⟩
          · rw [Multiset.map_add, Multiset.nodup_add]
            refine ⟨hrep'.2.1, hrepDrop.2.1, Multiset.disjoint_left.mpr fun {k} hk1 hk2 => ?_⟩
            obtain ⟨kv1, hkv1, rfl⟩ := Multiset.mem_map.mp hk1
            obtain ⟨kv2, hkv2, hkey⟩ := Multiset.mem_map.mp hk2
            have h1 := hK_all kv1 hkv1
            have h2 := hD_all kv2 hkv2
            rw [hkeep_key kv2 kv1 hkey, h1] at h2
            exact h2 rfl
          · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hkv
            rw [Multiset.map_add, Multiset.mem_add]
            by_cases hk : keep (r.select cols) = true
            · exact Or.inl (hrep'.2.2 (r.select cols)
                (Multiset.mem_map.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, hk⟩, rfl⟩))
            · exact Or.inr (hrepDrop.2.2 (r.select cols)
                (Multiset.mem_map.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, hk⟩, rfl⟩))
        refine ⟨repsDrop, hrep_sum, ?_, ?_⟩
        · have hD0 : repsDrop.filter (fun kv => keep kv = true) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun kv hkv =>
              hD_all kv (Multiset.mem_filter.mp hkv).1 (Multiset.mem_filter.mp hkv).2
          rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hK_all, hD0, add_zero]
        · have hK0 : reps'.filter (fun kv => keep kv ≠ true) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun kv hkv =>
              (Multiset.mem_filter.mp hkv).2 (hK_all kv (Multiset.mem_filter.mp hkv).1)
          rw [Multiset.filter_add, hK0, Multiset.filter_eq_self.mpr hD_all, zero_add]
      -- Now prove both `RefinesRemoveErr` and `aggs.ErrorFree → Equiv`!
      constructor
      · intro hnoerr o ho
        simp only [evalGroupKeys] at hnoerr ho ⊢
        rw [Outcomes.bind_assoc] at hnoerr ⊢
        rcases ho with ⟨rfl, herr'⟩ | ⟨rfl, hdiv'⟩ | ⟨reps', hreps'_mem, hmap'⟩
        · exact absurd herr' (error_not_mem_distinctOutcomes _)
        · exact absurd hdiv' (diverge_not_mem_distinctOutcomes _)
        · obtain ⟨reps'', hrep', hreps'_eq⟩ := hreps'_mem
          cases hreps'_eq
          obtain ⟨repsDrop, hrep_sum, hfiltK, hfiltD⟩ := hrep_extend reps' hrep'
          have hsp := (hrep_split (reps' + repsDrop) hrep_sum).2
          rw [hfiltK, hfiltD] at hsp
          have hF'_eq : evalBagMap reps' F' = evalBagMap reps' F :=
            evalBagMap_congr fun kv hkv => by
              obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep'.1 kv hkv)
              exact hF_eq_F' _ (Multiset.mem_filter.mp hr).2
          have hmap_ok : o ∈ evalBagMap reps' F := hF'_eq ▸ hmap'
          have hdrop_noerr : .err ∉ evalBagMap repsDrop F := fun hde => by
            apply hnoerr
            refine Or.inr (Or.inr ⟨reps' + repsDrop, ⟨reps' + repsDrop, hrep_sum, rfl⟩, ?_⟩)
            dsimp only
            change .err ∈ (evalBagMap (reps' + repsDrop) F).bind
              (fun out => evalBagFilter out fun row => {f (aggRowLeft row)})
            rw [hsp]
            exact Outcomes.error_mem_both_right (evalBagMap_nonempty reps' hF_ne) hde
          obtain ⟨od, hod⟩ := evalBagMap_nonempty repsDrop hF_ne
          cases od with
          | err => exact absurd hod hdrop_noerr
          | diverge => exact absurd hod (diverge_not_mem_evalBagMap hF_nd)
          | ok outD =>
            refine Or.inr (Or.inr ⟨reps' + repsDrop, ⟨reps' + repsDrop, hrep_sum, rfl⟩, ?_⟩)
            dsimp only
            change o ∈ (evalBagMap (reps' + repsDrop) F).bind
              (fun out => evalBagFilter out fun row => {f (aggRowLeft row)})
            rw [hsp]
            cases o with
            | err => exact ⟨.err, hmap_ok, .ok outD, hod, rfl⟩
            | diverge => exact absurd hmap_ok (diverge_not_mem_evalBagMap hF_nd)
            | ok outK => exact ⟨.ok outK, hmap_ok, .ok outD, hod, rfl⟩
      · intro haggs_ef
        have hF_noerr : ∀ kv, .err ∉ F kv := fun kv =>
          Outcomes.error_not_mem_map (haggs_ef env _)
        simp only [evalGroupKeys]
        rw [Outcomes.bind_assoc]
        ext o
        constructor
        · rintro (⟨rfl, herr'⟩ | ⟨rfl, hdiv'⟩ | ⟨reps, hreps_mem, ho⟩)
          · exact absurd herr' (error_not_mem_distinctOutcomes _)
          · exact absurd hdiv' (diverge_not_mem_distinctOutcomes _)
          · obtain ⟨reps'', hrep, hreps_eq⟩ := hreps_mem
            cases hreps_eq
            obtain ⟨hrepK, hsp⟩ := hrep_split reps hrep
            set repsKeep := reps.filter fun kv => keep kv = true
            set repsDrop := reps.filter fun kv => keep kv ≠ true
            dsimp only at ho
            change o ∈ (evalBagMap reps F).bind
              (fun out => evalBagFilter out fun row => {f (aggRowLeft row)}) at ho
            rw [hsp] at ho
            obtain ⟨oK, hoK, oD, hoD, hoo⟩ := ho
            cases oD with
            | err => exact absurd hoD (error_not_mem_evalBagMap hF_noerr)
            | diverge => exact absurd hoD (diverge_not_mem_evalBagMap hF_nd)
            | ok outD =>
              cases oK with
              | err => exact absurd hoK (error_not_mem_evalBagMap hF_noerr)
              | diverge => exact absurd hoK (diverge_not_mem_evalBagMap hF_nd)
              | ok outK =>
                dsimp only at hoo
                cases hoo
                have hF'_eq : evalBagMap repsKeep F' = evalBagMap repsKeep F :=
                  evalBagMap_congr fun kv hkv => hF_eq_F' kv (Multiset.mem_filter.mp hkv).2
                refine Or.inr (Or.inr ⟨repsKeep, ⟨repsKeep, hrepK, rfl⟩, ?_⟩)
                dsimp only
                change .ok outK ∈ evalBagMap repsKeep F'
                rw [hF'_eq]
                exact hoK
        · rintro (⟨rfl, herr'⟩ | ⟨rfl, hdiv'⟩ | ⟨reps', hreps'_mem, hmap'⟩)
          · exact absurd herr' (error_not_mem_distinctOutcomes _)
          · exact absurd hdiv' (diverge_not_mem_distinctOutcomes _)
          · obtain ⟨reps'', hrep', hreps'_eq⟩ := hreps'_mem
            cases hreps'_eq
            obtain ⟨repsDrop, hrep_sum, hfiltK, hfiltD⟩ := hrep_extend reps' hrep'
            have hsp := (hrep_split (reps' + repsDrop) hrep_sum).2
            rw [hfiltK, hfiltD] at hsp
            have hF'_eq : evalBagMap reps' F' = evalBagMap reps' F :=
              evalBagMap_congr fun kv hkv => by
                obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (hrep'.1 kv hkv)
                exact hF_eq_F' _ (Multiset.mem_filter.mp hr).2
            have hmap_ok : o ∈ evalBagMap reps' F := hF'_eq ▸ hmap'
            obtain ⟨od, hod⟩ := evalBagMap_nonempty repsDrop hF_ne
            cases od with
            | err => exact absurd hod (error_not_mem_evalBagMap hF_noerr)
            | diverge => exact absurd hod (diverge_not_mem_evalBagMap hF_nd)
            | ok outD =>
              refine Or.inr (Or.inr ⟨reps' + repsDrop, ⟨reps' + repsDrop, hrep_sum, rfl⟩, ?_⟩)
              dsimp only
              change o ∈ (evalBagMap (reps' + repsDrop) F).bind
                (fun out => evalBagFilter out fun row => {f (aggRowLeft row)})
              rw [hsp]
              cases o with
              | err => exact ⟨.err, hmap_ok, .ok outD, hod, rfl⟩
              | diverge => exact absurd hmap_ok (diverge_not_mem_evalBagMap hF_nd)
              | ok outK => exact ⟨.ok outK, hmap_ok, .ok outD, hod, rfl⟩

/-- Pushing a filter on grouping keys below `Plan.aggregate` is unconditionally
`RefinesRemoveErr` when the filter respects keys and is deterministic, and
Boolean grouping keys are injective. Determinism is needed: the original
evaluates the filter once per group and the rewrite once per input row, so a
filter that may answer differently on two rows of one group (a subquery that
returns any of its rows) can split a group, and its aggregate then has a value
no original outcome has. -/
theorem filter_push_aggregate [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} (p : Plan D Γ s) (cols : Cols s ks) (aggs : AggCalls D s as)
    (eKeys : Expr D (.row ks :: Γ) D.boolTy)
    (hrk : Expr.RespectsKeys C (eKeys.rename (Ren.mapHead (Col.inl (b := as)))))
    (hdet : Expr.Deterministic C eKeys) (hb : D.keyIsId D.boolTy = true) :
    RefinesRemoveErr C
      (.filter (.aggregate p (.keys cols) aggs) (eKeys.rename (Ren.mapHead (Col.inl (b := as)))))
      (.aggregate (.filter p (eKeys.rename (Ren.mapHead fun c => cols.get c))) (.keys cols) aggs) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_assoc]
  obtain ⟨f, hf⟩ : ∃ f : Row D ks → Outcome (Option Bool),
      ∀ kv, (evalE M (.row kv ρ) eKeys).map truthOf = {f kv} :=
    Classical.axiomOfChoice fun kv => outcomes_eq_singleton_of_nonempty_subsingleton
      (evalE_map_truthOf_nonempty M (.row kv ρ) eKeys)
      (evalE_map_truthOf_subsingleton M (.row kv ρ) (hdet M hM (.row kv ρ)))
  have hf_key : ∀ kv₁ kv₂, Row.key kv₁ = Row.key kv₂ → f kv₁ = f kv₂ := fun kv₁ kv₂ hkv => by
    have h := evalE_eKeys_map_truthOf_eq_of_key_eq hM ρ eKeys hrk hb hkv
    rw [hf kv₁, hf kv₂] at h
    exact Set.singleton_eq_singleton_iff.mp h
  refine Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b => ?_
  have h1 : (fun row : Row D (ks ++ as) =>
      (evalE M (.row row ρ) (eKeys.rename (Ren.mapHead (Col.inl (b := as))))).map truthOf) =
      (fun row : Row D (ks ++ as) => {f (aggRowLeft row)}) := by
    funext row; rw [evalE_rename_inl_agg, hf]
  have h2 : (fun r : Row D s =>
      (evalE M (.row r ρ) (eKeys.rename (Ren.mapHead fun c => cols.get c))).map truthOf) =
      (fun r : Row D s => {f (r.select cols)}) := by
    funext r; rw [evalE_rename_cols, hf]
  simp only [h1, h2]
  exact (filter_push_evalGroupKeys_bag M.env cols aggs b f hf_key).1

/-- When `aggs` is `AggCalls.ErrorFree`, `filter_push_aggregate` upgrades to `Equiv`. -/
theorem filter_push_aggregate_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} (p : Plan D Γ s) (cols : Cols s ks) (aggs : AggCalls D s as)
    (eKeys : Expr D (.row ks :: Γ) D.boolTy)
    (hrk : Expr.RespectsKeys C (eKeys.rename (Ren.mapHead (Col.inl (b := as)))))
    (hdet : Expr.Deterministic C eKeys) (hb : D.keyIsId D.boolTy = true)
    (hef : aggs.ErrorFree) :
    Equiv C
      (.filter (.aggregate p (.keys cols) aggs) (eKeys.rename (Ren.mapHead (Col.inl (b := as)))))
      (.aggregate (.filter p (eKeys.rename (Ren.mapHead fun c => cols.get c))) (.keys cols) aggs) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_assoc]
  obtain ⟨f, hf⟩ : ∃ f : Row D ks → Outcome (Option Bool),
      ∀ kv, (evalE M (.row kv ρ) eKeys).map truthOf = {f kv} :=
    Classical.axiomOfChoice fun kv => outcomes_eq_singleton_of_nonempty_subsingleton
      (evalE_map_truthOf_nonempty M (.row kv ρ) eKeys)
      (evalE_map_truthOf_subsingleton M (.row kv ρ) (hdet M hM (.row kv ρ)))
  have hf_key : ∀ kv₁ kv₂, Row.key kv₁ = Row.key kv₂ → f kv₁ = f kv₂ := fun kv₁ kv₂ hkv => by
    have h := evalE_eKeys_map_truthOf_eq_of_key_eq hM ρ eKeys hrk hb hkv
    rw [hf kv₁, hf kv₂] at h
    exact Set.singleton_eq_singleton_iff.mp h
  congr 1; funext b
  have h1 : (fun row : Row D (ks ++ as) =>
      (evalE M (.row row ρ) (eKeys.rename (Ren.mapHead (Col.inl (b := as))))).map truthOf) =
      (fun row : Row D (ks ++ as) => {f (aggRowLeft row)}) := by
    funext row; rw [evalE_rename_inl_agg, hf]
  have h2 : (fun r : Row D s =>
      (evalE M (.row r ρ) (eKeys.rename (Ren.mapHead fun c => cols.get c))).map truthOf) =
      (fun r : Row D s => {f (r.select cols)}) := by
    funext r; rw [evalE_rename_cols, hf]
  simp only [h1, h2]
  exact ((filter_push_evalGroupKeys_bag M.env cols aggs b f hf_key).2 hef).symm

/-- Soundness of `filterPushAggregate`. -/
theorem filterPushAggregate_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPushAggregate p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | aggregate p'' grp aggs =>
      rename_i s' ks' as'
      cases grp with
      | scalar => cases h
      | keys cols =>
        simp only [filterPushAggregate] at h
        cases hcond : (e.respectsKeys && D.keyIsId D.boolTy) with
        | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hcond, ↓reduceIte] at h
          cases hren : e.renameOpt (PRen.mapHead Col.dropRight) with
          | none => simp only [hren] at h; cases h
          | some eKeys =>
            simp only [hren] at h
            obtain ⟨hdet, h⟩ := Option.ite_none_right_eq_some.mp h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hd := Expr.deterministic_sound (C := C) hdet
            rw [Bool.and_eq_true] at hcond
            have he : eKeys.rename (Ren.mapHead (Col.inl (b := as'))) = e :=
              Expr.rename_renameOpt pren_dropRight_rightInv' e hren
            have hrk : Expr.RespectsKeys C (eKeys.rename (Ren.mapHead (Col.inl (b := as')))) := by
              rw [he]; exact Expr.respectsKeys_sound hcond.1
            rw [← he]
            cases hef : aggs.errorFree with
            | true =>
              simp only [↓reduceIte]
              exact filter_push_aggregate_equiv p'' cols aggs eKeys hrk hd hcond.2
                (AggCalls.errorFree_sound hef)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact filter_push_aggregate p'' cols aggs eKeys hrk hd hcond.2
    | _ => cases h
  | _ => cases h

/-! ## `aggProjectCols`: fusing a column projection below an aggregate -/

/-- Reading column `c` from `r.select proj` equals reading `proj.get c` from `r`. -/
private theorem row_get_select {s : Schema D} :
    {s' : Schema D} → (proj : Cols s s') → {t : D.Ty} → (c : Col s' t) → (r : Row D s) →
    (r.select proj).get c = r.get (proj.get c)
  | [], .nil, _, c, _ => by cases c
  | _ :: _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ ps, _, .there c', r => row_get_select ps c' r

/-- Selecting `cs` from `r.select proj` equals selecting `cs.map proj.get` from `r`. -/
private theorem row_select_select {s s' : Schema D} (proj : Cols s s') :
    {ks : Schema D} → (cs : Cols s' ks) → (r : Row D s) →
    (r.select proj).select cs = r.select (cs.map proj.get)
  | [], .nil, _ => rfl
  | _ :: _, .cons c cs, r => by
    simp only [Row.select, Cols.map, row_get_select proj c r, row_select_select proj cs r]

/-- Comparing projected rows with `ks` equals comparing original rows with `ks.map (SortKey.mapCols proj)`. -/
private theorem cmpRows_mapCols {s s' : Schema D} (proj : Cols s s') :
    (ks : List (SortKey s')) → (x y : Row D s) →
    cmpRows ks (x.select proj) (y.select proj) = cmpRows (ks.map (SortKey.mapCols proj)) x y
  | [], _, _ => rfl
  | k :: ks, x, y => by
    simp only [List.map_cons, cmpRows, SortKey.mapCols, row_get_select proj k.col x,
      row_get_select proj k.col y, cmpRows_mapCols proj ks x y, SortKey.cmpVal]
    cases x.get (proj.get k.col) <;> cases y.get (proj.get k.col) <;> rfl

/-- `aggFilterBag` commutes with `Multiset.map (·.select proj)`. -/
private theorem aggFilterBag_mapCols {s s' : Schema D} (proj : Cols s s')
    (f : Option (Col s' D.boolTy)) (b : Bag D s) :
    aggFilterBag f (b.map (·.select proj)) = (aggFilterBag (f.map proj.get) b).map (·.select proj) := by
  cases f with
  | none => rfl
  | some c =>
    simp only [aggFilterBag, Option.map_some, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r _ => by simp only [Function.comp_apply, row_get_select proj c r]

/-- `evalAggCall` on `b.map (·.select proj)` equals `evalAggCall` of `c.mapCols proj` on `b`. -/
private theorem evalAggCall_mapCols (env : D.Env) {s s' : Schema D} {r : D.Ty}
    (proj : Cols s s') (c : AggCall D s' r) (b : Bag D s) :
    evalAggCall env c (b.map (·.select proj)) = evalAggCall env (c.mapCols proj) b :=
  (evalAggCall_map env (·.select proj) c.op c.distinct (c.argCols.map proj.get) c.argCols
    (c.filter.map proj.get) c.filter (c.order.map (SortKey.mapCols proj)) c.order b
    (aggFilterBag_mapCols proj c.filter b).symm
    (fun row => (row_select_select proj c.argCols row).symm)
    (fun x y => (cmpRows_mapCols proj c.order x y).symm)).symm

/-- `evalAggCalls` on `b.map (·.select proj)` equals `evalAggCalls` of `aggs.mapCols proj` on `b`. -/
private theorem evalAggCalls_mapCols (env : D.Env) {s s' : Schema D} (proj : Cols s s') :
    {as : Schema D} → (aggs : AggCalls D s' as) → (b : Bag D s) →
    evalAggCalls env aggs (b.map (·.select proj)) = evalAggCalls env (aggs.mapCols proj) b
  | [], .nil, _ => rfl
  | _ :: _, .cons c cs, b => by
    simp only [AggCalls.mapCols, evalAggCalls, evalAggCall_mapCols env proj c b,
      evalAggCalls_mapCols env proj cs b]

/-- Fusing a column-selection projection directly beneath an `aggregate` into the
aggregate's grouping keys and calls is unconditionally `Equiv`:
`γ[grp; aggs](π[cols](p)) ≡ γ[grp'; aggs'](p)`. -/
theorem agg_project_cols {C : List (Constraint D)} {Γ : Ctx D} {s s' ks as : Schema D}
    (p : Plan D Γ s) (proj : Cols s s') (grp : Group s' ks) (aggs : AggCalls D s' as) :
    Equiv C
      (.aggregate (.project p (Exprs.ofCols proj)) grp aggs)
      (.aggregate p (grp.mapCols proj) (aggs.mapCols proj)) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  cases grp with
  | scalar =>
    show (eval M ρ p).bind (fun b => Outcomes.map (fun av => ({av} : Bag D as))
          (evalAggCalls M.env (aggs.mapCols proj) b)) =
        (eval M ρ (.project p (Exprs.ofCols proj))).bind (fun b =>
          Outcomes.map (fun av => ({av} : Bag D as)) (evalAggCalls M.env aggs b))
    rw [eval_project_ofCols, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun b _ => ?_
    rw [evalAggCalls_mapCols M.env proj aggs b]
  | keys cols =>
    simp only [Group.mapCols]
    rw [eval, eval, eval_project_ofCols, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun b _ => ?_
    simp only [evalGroupKeys]
    have hmap : (b.map (·.select proj)).map (·.select cols) = b.map (·.select (cols.map proj.get)) := by
      rw [Multiset.map_map]; congr 1; funext r; exact row_select_select proj cols r
    rw [hmap]
    refine Outcomes.bind_congr_mem fun reps _ => ?_
    refine evalBagMap_congr fun kv _ => ?_
    congr 1
    have hflt : (b.map (·.select proj)).filter (fun r => Row.key (r.select cols) == Row.key kv) =
        (b.filter fun r => Row.key (r.select (cols.map proj.get)) == Row.key kv).map (·.select proj) := by
      rw [Multiset.filter_map]; congr 1
      refine Multiset.filter_congr fun r _ => by
        simp only [Function.comp_apply, row_select_select proj cols r]
    rw [hflt, evalAggCalls_mapCols M.env proj aggs]

/-- Soundness of `aggProjectCols`. -/
theorem aggProjectCols_sound {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggProjectCols p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases p' with
    | project p'' es =>
      simp only [aggProjectCols, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨proj, hproj, rfl, rfl⟩ := h
      rw [← Exprs.ofCols_of_asCols es hproj]
      exact agg_project_cols p'' proj grp aggs
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `agg_project_cols`. -/
example {t : D.Ty} :
    let tbl : Table D := ⟨"t", [t, t]⟩
    let proj : Cols [t, t] [t] := .cons (.there .here) .nil
    Equiv (D := D) (Γ := []) []
      (.aggregate (.project (.scan tbl) (Exprs.ofCols proj)) (.keys (.cons .here .nil)) .nil)
      (.aggregate (.scan tbl) (.keys (.cons (.there .here) .nil)) .nil) :=
  agg_project_cols (D := D) (.scan ⟨"t", [t, t]⟩) (.cons (.there .here) .nil)
    (.keys (.cons .here .nil)) .nil

/-! ## `agg_empty_values` -/

/-- A grouped aggregate over an empty `VALUES` plan is unconditionally `Equiv` to
empty `VALUES`: `γ[cols; aggs](∅) ≡ ∅`. -/
theorem agg_empty_values {C : List (Constraint D)} {Γ : Ctx D} {s ks as : Schema D}
    (cols : Cols s ks) (aggs : AggCalls D s as) :
    Equiv C (Γ := Γ) (.aggregate (.values .nil) (.keys cols) aggs) (.values .nil) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.bind_pure, evalGroupKeys,
    Multiset.map_zero]
  have h0 : ((0 : Bag D ks).map Row.key).Nodup := by simp only [Multiset.map_zero, Multiset.nodup_zero]
  rw [distinctOutcomes_of_nodup h0, Outcomes.bind_pure, evalBagMap_zero]

/-- Soundness of `aggEmptyValues`. -/
theorem aggEmptyValues_sound {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggEmptyValues p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases p' with
    | values rows =>
      cases rows with
      | nil =>
        cases grp with
        | keys cols =>
          simp only [aggEmptyValues, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact agg_empty_values cols aggs
        | scalar => cases h
      | cons _ _ => cases h
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `agg_empty_values`. -/
example {t : D.Ty} :
    Equiv (D := D) (Γ := []) []
      (.aggregate (.values (s := [t]) .nil) (.keys (.cons .here .nil)) .nil)
      (.values .nil) :=
  agg_empty_values (D := D) (.cons .here .nil) .nil

/-! ## `agg_distinct_drop` -/

private theorem row_key_get_of_row_key_eq {s : Schema D} {r₁ r₂ : Row D s}
    (h : Row.key r₁ = Row.key r₂) :
    ∀ {t : D.Ty} (c : Col s t),
      (r₁.get c).map (D.gkey t) = (r₂.get c).map (D.gkey t) := by
  intro t c
  induction c with
  | here =>
    cases r₁; cases r₂
    simp only [Row.key, HList.cons.injEq] at h
    exact h.1
  | there c ih =>
    cases r₁; cases r₂
    simp only [Row.key, HList.cons.injEq] at h
    exact ih h.2

private theorem row_key_select_of_row_key_eq {s : Schema D} {r₁ r₂ : Row D s}
    (h : Row.key r₁ = Row.key r₂) :
    {ts : Schema D} → (cols : Cols s ts) →
    Row.key (r₁.select cols) = Row.key (r₂.select cols)
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Row.select, Row.key, HList.cons.injEq]
    exact ⟨row_key_get_of_row_key_eq h c, row_key_select_of_row_key_eq h cs⟩

private theorem row_select_eq_of_row_key_eq [LawfulDialect D] {s : Schema D}
    {r₁ r₂ : Row D s} (h : Row.key r₁ = Row.key r₂) :
    {ts : Schema D} → (cols : Cols s ts) → ts.all D.keyIsId = true →
    r₁.select cols = r₂.select cols
  | [], .nil, _ => rfl
  | t :: ts, .cons c cs, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [Row.select, HList.cons.injEq]
    refine ⟨?_, row_select_eq_of_row_key_eq h cs hall.2⟩
    have hget := row_key_get_of_row_key_eq h c
    cases hx : r₁.get c <;> cases hy : r₂.get c <;>
      simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at hget
    · rfl
    · cases hget
    · cases hget
    · exact congrArg some (LawfulDialect.keyIsId_spec t hall.1 _ _ hget)

private theorem evalAggCall_of_same_keys [LawfulDialect D] (env : D.Env)
    {s : Schema D} {r : D.Ty} (c : AggCall D s r) (g₁ g₂ : Bag D s)
    (hc : c.inputDupInsensitive = true)
    (hkeys : ∀ k, k ∈ g₁.map Row.key ↔ k ∈ g₂.map Row.key) :
    evalAggCall env c g₁ = evalAggCall env c g₂ := by
  simp only [AggCall.inputDupInsensitive, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨hdup, hkey⟩, hflt⟩ := hc
  have hflt_eq : ∀ {r₁ r₂ : Row D s}, Row.key r₁ = Row.key r₂ →
      (match c.filter with
       | none => true
       | some col => truthOf (r₁.get col) == some true) =
      (match c.filter with
       | none => true
       | some col => truthOf (r₂.get col) == some true) := by
    intro r₁ r₂ hrk
    cases hf : c.filter with
    | none => rfl
    | some col =>
      simp only [hf, Option.isNone_some, Bool.false_eq_true, false_or] at hflt
      have hget := row_key_get_of_row_key_eq hrk col
      have hval : r₁.get col = r₂.get col := by
        cases hx : r₁.get col <;> cases hy : r₂.get col <;>
          simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at hget
        · rfl
        · cases hget
        · cases hget
        · exact congrArg some (LawfulDialect.keyIsId_spec D.boolTy hflt _ _ hget)
      dsimp only
      rw [hval]
  have hfg_mem : ∀ x : Row D c.args,
      x ∈ (aggFilterBag c.filter g₁).map (·.select c.argCols) ↔
      x ∈ (aggFilterBag c.filter g₂).map (·.select c.argCols) := by
    intro x
    constructor <;> intro hx
    · obtain ⟨row, hrow, rfl⟩ := Multiset.mem_map.mp hx
      have hrow1 : row ∈ g₁ ∧ (match c.filter with | none => true | some col => truthOf (row.get col) == some true) = true := by
        cases hf : c.filter with
        | none => simp only [aggFilterBag, hf] at hrow; exact ⟨hrow, rfl⟩
        | some col => simp only [aggFilterBag, hf, Multiset.mem_filter] at hrow; exact hrow
      have hk2 : Row.key row ∈ g₂.map Row.key := (hkeys _).mp (Multiset.mem_map_of_mem _ hrow1.1)
      obtain ⟨row', hrow', hrk⟩ := Multiset.mem_map.mp hk2
      refine Multiset.mem_map.mpr ⟨row', ?_, row_select_eq_of_row_key_eq hrk c.argCols hkey⟩
      cases hf : c.filter with
      | none => simp only [aggFilterBag]; exact hrow'
      | some col =>
        simp only [aggFilterBag, Multiset.mem_filter]
        refine ⟨hrow', ?_⟩
        have heq := hflt_eq hrk
        simp only [hf] at heq hrow1
        exact heq.trans hrow1.2
    · obtain ⟨row, hrow, rfl⟩ := Multiset.mem_map.mp hx
      have hrow2 : row ∈ g₂ ∧ (match c.filter with | none => true | some col => truthOf (row.get col) == some true) = true := by
        cases hf : c.filter with
        | none => simp only [aggFilterBag, hf] at hrow; exact ⟨hrow, rfl⟩
        | some col => simp only [aggFilterBag, hf, Multiset.mem_filter] at hrow; exact hrow
      have hk1 : Row.key row ∈ g₁.map Row.key := (hkeys _).mpr (Multiset.mem_map_of_mem _ hrow2.1)
      obtain ⟨row', hrow', hrk⟩ := Multiset.mem_map.mp hk1
      refine Multiset.mem_map.mpr ⟨row', ?_, row_select_eq_of_row_key_eq hrk c.argCols hkey⟩
      cases hf : c.filter with
      | none => simp only [aggFilterBag]; exact hrow'
      | some col =>
        simp only [aggFilterBag, Multiset.mem_filter]
        refine ⟨hrow', ?_⟩
        have heq := hflt_eq hrk
        simp only [hf] at heq hrow2
        exact heq.trans hrow2.2
  have hmem_arg : ∀ (fg : Bag D s) (xs : List (Row D c.args)),
      xs ∈ aggArgLists c fg →
      ∀ x : Row D c.args, x ∈ xs ↔ x ∈ fg.map (·.select c.argCols) := by
    intro fg xs hxs x
    simp only [aggArgLists] at hxs
    cases hd : c.distinct with
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxs
      obtain ⟨l, hbag, _, rfl⟩ := hxs
      rw [← Multiset.mem_coe, ← Multiset.map_coe, hbag]
    | true =>
      simp only [hd, ↓reduceIte, Set.mem_ofPred_eq] at hxs
      obtain ⟨l, _, _, hrep, rfl⟩ := hxs
      constructor
      · intro hx; exact hrep.1 x (Multiset.mem_coe.mpr hx)
      · intro hx
        obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (hrep.2.2 x hx)
        have heq := agg_row_key_injective hkey hky
        subst heq
        exact Multiset.mem_coe.mp hy
  obtain ⟨xs₀, hxs₀⟩ := aggArgLists_nonempty c (aggFilterBag c.filter g₁)
  obtain ⟨ys₀, hys₀⟩ := aggArgLists_nonempty c (aggFilterBag c.filter g₂)
  ext o
  simp only [evalAggCall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    refine ⟨ys₀, hys₀, ?_⟩
    exact congrArg Outcome.ofExcept (LawfulDialect.aggDupInsensitive_spec c.op hdup env xs ys₀ fun x =>
      ((hmem_arg _ xs hxs x).trans (hfg_mem x)).trans (hmem_arg _ ys₀ hys₀ x).symm)
  · rintro ⟨ys, hys, rfl⟩
    refine ⟨xs₀, hxs₀, ?_⟩
    exact congrArg Outcome.ofExcept (LawfulDialect.aggDupInsensitive_spec c.op hdup env ys xs₀ fun x =>
      ((hmem_arg _ ys hys x).trans (hfg_mem x).symm).trans (hmem_arg _ xs₀ hxs₀ x).symm)

private theorem evalAggCalls_of_same_keys [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (g₁ g₂ : Bag D s) →
    aggs.allInputDupInsensitive = true →
    (∀ k, k ∈ g₁.map Row.key ↔ k ∈ g₂.map Row.key) →
    evalAggCalls env aggs g₁ = evalAggCalls env aggs g₂
  | _, .nil, _, _, _, _ => rfl
  | _, .cons c cs, g₁, g₂, hall, hkeys => by
    simp only [AggCalls.allInputDupInsensitive, Bool.and_eq_true] at hall
    simp only [evalAggCalls,
      evalAggCall_of_same_keys env c g₁ g₂ hall.1 hkeys,
      evalAggCalls_of_same_keys env cs g₁ g₂ hall.2 hkeys]

private theorem isDistinctRep_same_keys {s : Schema D} {b b' : Bag D s}
    (hrep : IsDistinctRep b b') :
    ∀ k, k ∈ b'.map Row.key ↔ k ∈ b.map Row.key := by
  intro k
  constructor
  · intro hk
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    exact Multiset.mem_map_of_mem _ (hrep.1 r hr)
  · intro hk
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    exact hrep.2.2 r hr

private theorem isDistinctRep_filter_same_keys {s ks : Schema D} {b b' : Bag D s}
    (hrep : IsDistinctRep b b') (cols : Cols s ks) (kv : Row D ks) :
    ∀ k, k ∈ (b'.filter fun r => Row.key (r.select cols) == Row.key kv).map Row.key ↔
         k ∈ (b.filter fun r => Row.key (r.select cols) == Row.key kv).map Row.key := by
  intro k
  constructor
  · intro hk
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    obtain ⟨hr', hpred⟩ := Multiset.mem_filter.mp hr
    exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hrep.1 r hr', hpred⟩)
  · intro hk
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    obtain ⟨hrb, hpred⟩ := Multiset.mem_filter.mp hr
    obtain ⟨r', hr', hrk⟩ := Multiset.mem_map.mp (hrep.2.2 r hrb)
    refine Multiset.mem_map.mpr ⟨r', Multiset.mem_filter.mpr ⟨hr', ?_⟩, hrk⟩
    rw [row_key_select_of_row_key_eq hrk cols]
    exact hpred

private theorem distinctOutcomes_bind_map_select {s ks : Schema D} (b : Bag D s)
    (cols : Cols s ks) :
    (distinctOutcomes b).bind (fun b' => distinctOutcomes (b'.map (·.select cols))) =
      distinctOutcomes (b.map (·.select cols)) := by
  ext o
  constructor
  · intro ho
    rcases ho with ⟨_, herr⟩ | ⟨_, hdiv⟩ | ⟨b', hb', hreps⟩
    · exact absurd herr (error_not_mem_distinctOutcomes b)
    · exact absurd hdiv (diverge_not_mem_distinctOutcomes b)
    · obtain ⟨r, hr, heq⟩ := hb'
      cases heq
      simp only [distinctOutcomes, Set.mem_ofPred_eq] at hreps
      obtain ⟨reps, hrep2, rfl⟩ := hreps
      refine ⟨reps, ?_, rfl⟩
      refine ⟨?_, hrep2.2.1, ?_⟩
      · intro kv hkv
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (hrep2.1 kv hkv)
        exact Multiset.mem_map_of_mem _ (hr.1 x hx)
      · intro kv hkv
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hkv
        obtain ⟨y, hy, hyk⟩ := Multiset.mem_map.mp (hr.2.2 x hx)
        rw [← row_key_select_of_row_key_eq hyk cols]
        exact hrep2.2.2 (y.select cols) (Multiset.mem_map_of_mem _ hy)
  · intro ho
    simp only [distinctOutcomes, Set.mem_ofPred_eq] at ho
    obtain ⟨reps, hreps, rfl⟩ := ho
    -- Pick one witness row in `b` for each representative key row in `reps`.
    have hw : ∀ kv : Row D ks, ∃ r : Row D s, kv ∈ reps → r ∈ b ∧ r.select cols = kv := by
      intro kv
      by_cases hkv : kv ∈ reps
      · obtain ⟨r, hr, hsel⟩ := Multiset.mem_map.mp (hreps.1 kv hkv)
        exact ⟨r, fun _ => ⟨hr, hsel⟩⟩
      · exact ⟨Row.nulls s, fun h => absurd h hkv⟩
    choose w hw using hw
    let ws : Bag D s := reps.map w
    have hws_sub : ∀ r ∈ ws, r ∈ b := by
      intro r hr
      obtain ⟨kv, hkv, rfl⟩ := Multiset.mem_map.mp hr
      exact (hw kv hkv).1
    have hws_nodup : (ws.map Row.key).Nodup := by
      rw [Multiset.map_map]
      have hinj : ∀ kv₁ ∈ reps, ∀ kv₂ ∈ reps,
          Row.key (w kv₁) = Row.key (w kv₂) → Row.key kv₁ = Row.key kv₂ := by
        intro kv₁ h₁ kv₂ h₂ heq
        have hsel := row_key_select_of_row_key_eq heq cols
        rw [(hw kv₁ h₁).2, (hw kv₂ h₂).2] at hsel
        exact hsel
      obtain ⟨l, rfl⟩ := Quotient.exists_rep reps
      change (Multiset.map (Row.key ∘ w) (l : Bag D ks)).Nodup
      have hnd : (l.map Row.key).Nodup := by
        have h := hreps.2.1
        change (Multiset.map Row.key (l : Bag D ks)).Nodup at h
        rwa [Multiset.map_coe, Multiset.coe_nodup] at h
      have hinj' : ∀ kv₁ ∈ l, ∀ kv₂ ∈ l,
          Row.key (w kv₁) = Row.key (w kv₂) → Row.key kv₁ = Row.key kv₂ :=
        fun kv₁ h₁ kv₂ h₂ => hinj kv₁ (Multiset.mem_coe.mpr h₁) kv₂ (Multiset.mem_coe.mpr h₂)
      rw [Multiset.map_coe, Multiset.coe_nodup]
      clear hreps hw hws_sub hinj ws
      induction l with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih hnd.2 (fun x hx y hy =>
          hinj' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
        intro hmem
        obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hmem
        have hkeq := hinj' y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hyk
        exact hnd.1 (List.mem_map.mpr ⟨y, hy, hkeq⟩)
    let P : Row D s → Prop := fun r => Row.key r ∉ ws.map Row.key
    obtain ⟨rest, hrest⟩ := exists_isDistinctRep (b.filter P)
    let b' : Bag D s := ws + rest
    have hb'_rep : IsDistinctRep b b' := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rcases Multiset.mem_add.mp hr with h1 | h2
        · exact hws_sub r h1
        · exact (Multiset.mem_filter.mp (hrest.1 r h2)).1
      · rw [Multiset.map_add, Multiset.nodup_add]
        refine ⟨hws_nodup, hrest.2.1, Multiset.disjoint_left.mpr ?_⟩
        intro k hk1 hk2
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk2
        exact (Multiset.mem_filter.mp (hrest.1 r hr)).2 hk1
      · intro r hr
        by_cases hkr : Row.key r ∈ ws.map Row.key
        · exact Multiset.mem_add.mpr (Or.inl hkr) |> fun h => by rwa [Multiset.map_add]
        · have hmem : r ∈ b.filter P := Multiset.mem_filter.mpr ⟨hr, hkr⟩
          rw [Multiset.map_add]
          exact Multiset.mem_add.mpr (Or.inr (hrest.2.2 r hmem))
    have hreps' : IsDistinctRep (b'.map (·.select cols)) reps := by
      refine ⟨?_, hreps.2.1, ?_⟩
      · intro kv hkv
        refine Multiset.mem_map.mpr ⟨w kv, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hkv)), (hw kv hkv).2⟩
      · intro kv hkv
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hkv
        exact hreps.2.2 (r.select cols) (Multiset.mem_map_of_mem _ (hb'_rep.1 r hr))
    exact Or.inr (Or.inr ⟨b', ⟨b', hb'_rep, rfl⟩, ⟨reps, hreps', rfl⟩⟩)

/-- Dropping `DISTINCT` beneath an `aggregate` when every aggregate call is
duplicate-insensitive with injective argument (and filter) keys is
unconditionally `Equiv`: `γ[grp; aggs](δ(p)) ≡ γ[grp; aggs](p)`. -/
theorem agg_distinct_drop [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} (p : Plan D Γ s) (grp : Group s ks) (aggs : AggCalls D s as)
    (hall : aggs.allInputDupInsensitive = true) :
    Equiv C (.aggregate (.distinct p) grp aggs) (.aggregate p grp aggs) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  cases grp with
  | scalar =>
    simp only [eval, Outcomes.bind_assoc]
    refine Outcomes.bind_congr_mem fun b _ => ?_
    have hconst : ∀ b', .ok b' ∈ distinctOutcomes b →
        Outcomes.map (fun av => ({av} : Bag D as)) (evalAggCalls M.env aggs b') =
        Outcomes.map (fun av => ({av} : Bag D as)) (evalAggCalls M.env aggs b) := by
      intro b' hb'
      obtain ⟨_, hrep, heq⟩ := hb'
      cases heq
      rw [evalAggCalls_of_same_keys M.env aggs b' b hall (isDistinctRep_same_keys hrep)]
    symm
    obtain ⟨b₀, hb₀⟩ := exists_isDistinctRep b
    exact (Outcomes.bind_congr_mem hconst).trans
      (Outcomes.bind_const ⟨.ok b₀, ⟨b₀, hb₀, rfl⟩⟩ (error_not_mem_distinctOutcomes b)
        (diverge_not_mem_distinctOutcomes b))
  | keys cols =>
    simp only [eval, Outcomes.bind_assoc]
    refine Outcomes.bind_congr_mem fun b _ => ?_
    symm
    have hstep : ∀ b', .ok b' ∈ distinctOutcomes b →
        evalGroupKeys M.env cols aggs b' =
        (distinctOutcomes (b'.map (·.select cols))).bind
          (fun reps => evalBagMap reps fun kv =>
            Outcomes.map (Row.append kv) (evalAggCalls M.env aggs
              (b.filter fun r => Row.key (r.select cols) == Row.key kv))) := by
      intro b' hb'
      obtain ⟨_, hrep, heq⟩ := hb'
      cases heq
      simp only [evalGroupKeys]
      refine Outcomes.bind_congr_mem fun reps _ => ?_
      refine evalBagMap_congr fun kv _ => ?_
      congr 1
      exact evalAggCalls_of_same_keys M.env aggs _ _ hall
        (isDistinctRep_filter_same_keys hrep cols kv)
    calc (distinctOutcomes b).bind (evalGroupKeys M.env cols aggs)
        = (distinctOutcomes b).bind (fun b' =>
            (distinctOutcomes (b'.map (·.select cols))).bind
              (fun reps => evalBagMap reps fun kv =>
                Outcomes.map (Row.append kv) (evalAggCalls M.env aggs
                  (b.filter fun r => Row.key (r.select cols) == Row.key kv)))) :=
          Outcomes.bind_congr_mem hstep
      _ = ((distinctOutcomes b).bind (fun b' => distinctOutcomes (b'.map (·.select cols)))).bind
            (fun reps => evalBagMap reps fun kv =>
              Outcomes.map (Row.append kv) (evalAggCalls M.env aggs
                (b.filter fun r => Row.key (r.select cols) == Row.key kv))) := by
          rw [Outcomes.bind_assoc]
      _ = evalGroupKeys M.env cols aggs b := by
          rw [distinctOutcomes_bind_map_select b cols]; rfl

/-- Soundness of `aggDistinctDrop`. -/
theorem aggDistinctDrop_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggDistinctDrop p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases p' with
    | distinct p'' =>
      simp only [aggDistinctDrop] at h
      cases hall : aggs.allInputDupInsensitive with
      | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact agg_distinct_drop p'' grp aggs hall
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `agg_distinct_drop`. -/
example [LawfulDialect D] {t : D.Ty} :
    let tbl : Table D := ⟨"t", [t]⟩
    Equiv (D := D) (Γ := []) []
      (.aggregate (.distinct (.scan tbl)) (.keys (.cons .here .nil)) .nil)
      (.aggregate (.scan tbl) (.keys (.cons .here .nil)) .nil) :=
  agg_distinct_drop (D := D) (.scan ⟨"t", [t]⟩) (.keys (.cons .here .nil)) .nil rfl

end Sqlemma
