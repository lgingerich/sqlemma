module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.SetOp

/-!
# Set-operation laws and rule soundness

Proves the set-operation algebra laws (`SPEC.md` §6.5, §8.1, §12) and the
soundness of `Rewrite/SetOp.lean`:

* `UNION DISTINCT`: commutativity (`union_distinct_comm`), associativity
  (`union_distinct_assoc`), empty identities (`union_distinct_empty_right`,
  `union_distinct_empty_left`), and idempotence (`union_distinct_self`,
  `union_distinct_self_equiv`).
* `INTERSECT [ALL]`: commutativity (`intersect_comm`), associativity
  (`intersect_assoc`), empty annihilators (`intersect_empty_right`,
  `intersect_empty_right_equiv`, `intersect_empty_left`,
  `intersect_empty_left_equiv`), and `DISTINCT` idempotence
  (`intersect_distinct_self`, `intersect_distinct_self_equiv`).
* `EXCEPT [ALL]`: empty right identity (`except_empty_right_all_refines`,
  `except_empty_right_all_equiv`, `except_empty_right_distinct`), empty left
  annihilator (`except_empty_left`, `except_empty_left_equiv`), and
  self-cancellation (`except_self`, `except_self_equiv`).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Helpers on `distinctOutcomes`, `intersectOutcomes` and `exceptOutcomes` -/

/-- `distinctOutcomes` is nonempty for every bag. -/
private theorem distinctOutcomes_nonempty {s : Schema D} (b : Bag D s) :
    (distinctOutcomes b).Nonempty := by
  obtain ⟨out, hout⟩ := exists_isDistinctRep b
  exact ⟨.ok out, out, hout, rfl⟩

/-- A bag `out` whose every grouping key has count `0` is empty. -/
private theorem bag_eq_zero_of_count_key_zero {s : Schema D} {out : Bag D s}
    (h : ∀ k : RowKey D s, (out.map Row.key).count k = 0) : out = 0 := by
  refine Multiset.eq_zero_iff_forall_notMem.mpr fun r hr => ?_
  have hpos : 0 < (out.map Row.key).count (Row.key r) :=
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hr)
  rw [h (Row.key r)] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- `Row.key` is injective when `s.all D.keyIsId = true`. -/
private theorem row_key_injective [LawfulDialect D] {s : Schema D} (h : s.all D.keyIsId = true)
    {r₁ r₂ : Row D s} (hk : Row.key r₁ = Row.key r₂) : r₁ = r₂ := by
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

/-- `DISTINCT` of `b + b` equals `DISTINCT` of `b`. -/
private theorem isDistinctRep_add_self {s : Schema D} {b out : Bag D s} :
    IsDistinctRep (b + b) out ↔ IsDistinctRep b out := by
  constructor
  · rintro ⟨hsub, hnd, hcov⟩
    refine ⟨fun r hr => ?_, hnd, fun r hr => hcov r (Multiset.mem_add.mpr (Or.inl hr))⟩
    rcases Multiset.mem_add.mp (hsub r hr) with h | h <;> exact h
  · rintro ⟨hsub, hnd, hcov⟩
    refine ⟨fun r hr => Multiset.mem_add.mpr (Or.inl (hsub r hr)), hnd, fun r hr => ?_⟩
    rcases Multiset.mem_add.mp hr with h | h <;> exact hcov r h

/-- Nesting `distinctOutcomes` on the left of a `UNION DISTINCT` collapses to a
single `distinctOutcomes` on the sum of all three bags. -/
private theorem distinctOutcomes_bind_add_left {s : Schema D} (ba bb bc : Bag D s) :
    (distinctOutcomes (ba + bb)).bind (fun ab => distinctOutcomes (ab + bc)) =
      distinctOutcomes (ba + bb + bc) := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨ab, ⟨ab', hab, h1⟩, out, hout, rfl⟩)
    · exact absurd herr (error_not_mem_distinctOutcomes _)
    · cases h1
      refine ⟨out, ⟨fun x hx => ?_, hout.2.1, fun x hx => ?_⟩, rfl⟩
      · rcases Multiset.mem_add.mp (hout.1 x hx) with hxab | hxbc
        · exact Multiset.mem_add.mpr (Or.inl (hab.1 x hxab))
        · exact Multiset.mem_add.mpr (Or.inr hxbc)
      · rcases Multiset.mem_add.mp hx with hxab | hxbc
        · obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (hab.2.2 x hxab)
          rw [← hky]
          exact hout.2.2 y (Multiset.mem_add.mpr (Or.inl hy))
        · exact hout.2.2 x (Multiset.mem_add.mpr (Or.inr hxbc))
  · rintro ⟨out, hout, rfl⟩
    let outAB := out.filter fun x => x ∈ ba + bb
    obtain ⟨extra, hextra⟩ := exists_isDistinctRep
      ((ba + bb).filter fun x => Row.key x ∉ outAB.map Row.key)
    let ab := outAB + extra
    have hab : IsDistinctRep (ba + bb) ab := by
      refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
      · rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact (Multiset.mem_filter.mp hx1).2
        · exact (Multiset.mem_filter.mp (hextra.1 x hx2)).1
      · rw [Multiset.map_add, Multiset.nodup_add]
        refine ⟨Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ out)) hout.2.1,
          hextra.2.1, Multiset.disjoint_right.mpr fun hk => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        exact (Multiset.mem_filter.mp (hextra.1 y hy)).2
      · rw [Multiset.map_add, Multiset.mem_add]
        by_cases hk : Row.key x ∈ outAB.map Row.key
        · exact Or.inl hk
        · exact Or.inr (hextra.2.2 x (Multiset.mem_filter.mpr ⟨hx, hk⟩))
    have hout' : IsDistinctRep (ab + bc) out := by
      refine ⟨fun x hx => ?_, hout.2.1, fun x hx => ?_⟩
      · by_cases hmem : x ∈ ba + bb
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_filter.mpr ⟨hx, hmem⟩))))
        · rcases Multiset.mem_add.mp (hout.1 x hx) with hbad | hbc
          · exact absurd hbad hmem
          · exact Multiset.mem_add.mpr (Or.inr hbc)
      · rcases Multiset.mem_add.mp hx with hxab | hxbc
        · exact hout.2.2 x (Multiset.mem_add.mpr (Or.inl (hab.1 x hxab)))
        · exact hout.2.2 x (Multiset.mem_add.mpr (Or.inr hxbc))
    exact Or.inr ⟨ab, ⟨ab, hab, rfl⟩, out, hout', rfl⟩

/-- `IsIntersectRep` is symmetric in its two input bags. -/
private theorem isIntersectRep_comm {s : Schema D} {all : Bool} {bl br out : Bag D s} :
    IsIntersectRep all bl br out ↔ IsIntersectRep all br bl out := by
  constructor <;> rintro ⟨hsub, hcnt⟩ <;> refine ⟨fun r hr => ?_, fun k => ?_⟩
  · rw [add_comm]; exact hsub r hr
  · rw [hcnt k]
    cases all with
    | true => simp only [↓reduceIte, Nat.min_comm]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (bl.map Row.key).count k > 0 <;> by_cases h2 : (br.map Row.key).count k > 0 <;>
        simp [h1, h2]
  · rw [add_comm]; exact hsub r hr
  · rw [hcnt k]
    cases all with
    | true => simp only [↓reduceIte, Nat.min_comm]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (bl.map Row.key).count k > 0 <;> by_cases h2 : (br.map Row.key).count k > 0 <;>
        simp [h1, h2]

/-- `intersectOutcomes` is symmetric in its two input bags. -/
private theorem intersectOutcomes_comm {s : Schema D} (all : Bool) (bl br : Bag D s) :
    intersectOutcomes all bl br = intersectOutcomes all br bl := by
  ext r
  simp only [intersectOutcomes, Set.mem_ofPred_eq, isIntersectRep_comm]

/-- Construct a bag of rows drawn from `src` whose grouping-key counts match
`target`, provided `target k > 0` implies `k` occurs in `src`. -/
theorem exists_bag_with_key_counts {s : Schema D} (src : Bag D s)
    (target : RowKey D s → Nat)
    (hsrc : ∀ k, target k > 0 → ∃ r ∈ src, Row.key r = k) :
    ∃ extra : Bag D s, (∀ r ∈ extra, r ∈ src) ∧
      ∀ k : RowKey D s, (extra.map Row.key).count k = target k := by
  -- Build `extra` by induction over the finite list of distinct keys in `src`.
  have hfin : ∀ keys : List (RowKey D s), keys.Nodup →
      (∀ k ∈ keys, target k > 0 → ∃ r ∈ src, Row.key r = k) →
      ∃ extra : Bag D s, (∀ r ∈ extra, r ∈ src) ∧
        ∀ k : RowKey D s, (extra.map Row.key).count k = if k ∈ keys then target k else 0 := by
    intro keys
    induction keys with
    | nil =>
      intro _ _
      exact ⟨0, fun _ h => False.elim (Multiset.notMem_zero _ h), fun _ => by simp⟩
    | cons k₀ ks ih =>
      intro hnd hks
      rw [List.nodup_cons] at hnd
      obtain ⟨eRest, heMem, heCnt⟩ := ih hnd.2 fun k hk => hks k (List.mem_cons_of_mem _ hk)
      by_cases hpos : target k₀ > 0
      · obtain ⟨r₀, hr₀, hkr₀⟩ := hks k₀ List.mem_cons_self hpos
        refine ⟨Multiset.replicate (target k₀) r₀ + eRest, fun r hr => ?_, fun k => ?_⟩
        · rcases Multiset.mem_add.mp hr with h1 | h2
          · rw [Multiset.mem_replicate.mp h1 |>.2]; exact hr₀
          · exact heMem r h2
        · rw [Multiset.map_add, Multiset.count_add, Multiset.map_replicate,
            Multiset.count_replicate, hkr₀, heCnt k]
          by_cases hk : k = k₀
          · subst hk
            simp only [↓reduceIte, hnd.1, List.mem_cons, true_or, add_zero]
          · simp only [Ne.symm hk, hk, ↓reduceIte, zero_add, List.mem_cons, false_or]
      · have hzero : target k₀ = 0 := Nat.eq_zero_of_not_pos hpos
        refine ⟨eRest, heMem, fun k => ?_⟩
        rw [heCnt k]
        by_cases hk : k = k₀
        · subst hk
          simp only [hnd.1, ↓reduceIte, List.mem_cons, true_or, hzero]
        · simp only [List.mem_cons, hk, false_or]
  let keys := (src.map Row.key).toList.dedup
  obtain ⟨extra, hmem, hcnt⟩ := hfin keys (List.nodup_dedup _) fun k _ hp => hsrc k hp
  refine ⟨extra, hmem, fun k => ?_⟩
  rw [hcnt k]
  by_cases hk : k ∈ keys
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    by_contra hne
    have hpos : target k > 0 := Nat.pos_of_ne_zero (Ne.symm hne)
    obtain ⟨r, hr, hkr⟩ := hsrc k hpos
    have hmemk : k ∈ keys := by
      simp only [keys, List.mem_dedup, Multiset.mem_toList]
      exact Multiset.mem_map.mpr ⟨r, hr, hkr⟩
    exact hk hmemk

/-- `intersectOutcomes` is nonempty for every pair of bags. -/
private theorem intersectOutcomes_nonempty {s : Schema D} (all : Bool) (bl br : Bag D s) :
    (intersectOutcomes all bl br).Nonempty := by
  let target : RowKey D s → Nat := fun k =>
    let ml := (bl.map Row.key).count k
    let mr := (br.map Row.key).count k
    if all then min ml mr else if ml > 0 ∧ mr > 0 then 1 else 0
  have hsrc : ∀ k, target k > 0 → ∃ r ∈ bl + br, Row.key r = k := by
    intro k hpos
    have hml : (bl.map Row.key).count k > 0 := by
      dsimp only [target] at hpos
      cases all with
      | true => simp only [↓reduceIte] at hpos; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpos
        split at hpos
        · rename_i hp; exact hp.1
        · omega
    obtain ⟨r, hr, hkr⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hml)
    exact ⟨r, Multiset.mem_add.mpr (Or.inl hr), hkr⟩
  obtain ⟨out, hmem, hcnt⟩ := exists_bag_with_key_counts (bl + br) target hsrc
  exact ⟨.ok out, out, ⟨hmem, hcnt⟩, rfl⟩

/-- Three-way intersection representative predicate (symmetric in `ba, bb, bc`). -/
private def IsIntersectRep3 {s : Schema D} (all : Bool) (ba bb bc out : Bag D s) : Prop :=
  (∀ r ∈ out, r ∈ ba + bb + bc) ∧
  ∀ k : RowKey D s,
    (out.map Row.key).count k =
      let ma := (ba.map Row.key).count k
      let mb := (bb.map Row.key).count k
      let mc := (bc.map Row.key).count k
      if all then min (min ma mb) mc else if ma > 0 ∧ mb > 0 ∧ mc > 0 then 1 else 0

/-- Binding `intersectOutcomes` on the left yields `IsIntersectRep3`. -/
private theorem intersectOutcomes_bind_left {s : Schema D} (all : Bool) (ba bb bc : Bag D s) :
    (intersectOutcomes all ba bb).bind (fun ab => intersectOutcomes all ab bc) =
      { r | ∃ out, IsIntersectRep3 all ba bb bc out ∧ r = .ok out } := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨ab, ⟨ab', hab, h1⟩, out, hout, rfl⟩)
    · obtain ⟨_, _, hbad⟩ := herr; cases hbad
    · cases h1
      refine ⟨out, ⟨fun x hx => ?_, fun k => ?_⟩, rfl⟩
      · rcases Multiset.mem_add.mp (hout.1 x hx) with hxab | hxbc
        · exact Multiset.mem_add.mpr (Or.inl (hab.1 x hxab))
        · exact Multiset.mem_add.mpr (Or.inr hxbc)
      · rw [hout.2 k, hab.2 k]
        cases all with
        | true => simp only [↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (ba.map Row.key).count k > 0 <;>
          by_cases hb : (bb.map Row.key).count k > 0 <;>
          by_cases hc : (bc.map Row.key).count k > 0 <;>
            simp [ha, hb, hc]
  · rintro ⟨out, hout, rfl⟩
    let outAB := out.filter fun x => x ∈ ba + bb
    let targetAB : RowKey D s → Nat := fun k =>
      let ma := (ba.map Row.key).count k
      let mb := (bb.map Row.key).count k
      if all then min ma mb else if ma > 0 ∧ mb > 0 then 1 else 0
    have hle : ∀ k : RowKey D s, (outAB.map Row.key).count k ≤ targetAB k := by
      intro k
      have h1 : (outAB.map Row.key).count k ≤ (out.map Row.key).count k :=
        Multiset.le_iff_count.mp (Multiset.map_le_map (Multiset.filter_le _ out)) k
      have h2 : (out.map Row.key).count k ≤ targetAB k := by
        rw [hout.2 k]
        dsimp only [targetAB]
        cases all with
        | true => simp only [↓reduceIte, Nat.min_le_left]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (ba.map Row.key).count k > 0 <;>
          by_cases hb : (bb.map Row.key).count k > 0 <;>
          by_cases hc : (bc.map Row.key).count k > 0 <;>
            simp [ha, hb, hc]
      exact Nat.le_trans h1 h2
    let need : RowKey D s → Nat := fun k => targetAB k - (outAB.map Row.key).count k
    have hsrc : ∀ k, need k > 0 → ∃ x ∈ ba + bb, Row.key x = k := by
      intro k hpos
      have ht : targetAB k > 0 := by dsimp only [need] at hpos; omega
      have hma : (ba.map Row.key).count k > 0 := by
        dsimp only [targetAB] at ht
        cases all with
        | true => simp only [↓reduceIte] at ht; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ht
          split at ht
          · rename_i hp; exact hp.1
          · omega
      obtain ⟨x, hx, hkx⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hma)
      exact ⟨x, Multiset.mem_add.mpr (Or.inl hx), hkx⟩
    obtain ⟨extra, hexMem, hexCnt⟩ := exists_bag_with_key_counts (ba + bb) need hsrc
    let ab := outAB + extra
    have hab : IsIntersectRep all ba bb ab := by
      refine ⟨fun x hx => ?_, fun k => ?_⟩
      · rcases Multiset.mem_add.mp hx with h1 | h2
        · exact (Multiset.mem_filter.mp h1).2
        · exact hexMem x h2
      · rw [Multiset.map_add, Multiset.count_add, hexCnt k]
        have := hle k
        dsimp only [need, targetAB] at *
        omega
    have hout' : IsIntersectRep all ab bc out := by
      refine ⟨fun x hx => ?_, fun k => ?_⟩
      · by_cases hmem : x ∈ ba + bb
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_filter.mpr ⟨hx, hmem⟩))))
        · rcases Multiset.mem_add.mp (hout.1 x hx) with hbad | hbc
          · exact absurd hbad hmem
          · exact Multiset.mem_add.mpr (Or.inr hbc)
      · rw [hout.2 k, hab.2 k]
        cases all with
        | true => simp only [↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ha : (ba.map Row.key).count k > 0 <;>
          by_cases hb : (bb.map Row.key).count k > 0 <;>
          by_cases hc : (bc.map Row.key).count k > 0 <;>
            simp [ha, hb, hc]
    exact Or.inr ⟨ab, ⟨ab, hab, rfl⟩, out, hout', rfl⟩

/-- `intersectOutcomes all b 0 = Outcomes.pure 0`. -/
private theorem intersectOutcomes_zero_right {s : Schema D} (all : Bool) (b : Bag D s) :
    intersectOutcomes all b 0 = Outcomes.pure 0 := by
  ext r
  simp only [intersectOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, hout, rfl⟩
    have hzero : out = 0 := bag_eq_zero_of_count_key_zero fun k => by
      rw [hout.2 k, Multiset.map_zero, Multiset.count_zero]
      cases all <;> simp
    rw [hzero]
  · rintro rfl
    refine ⟨0, ⟨fun _ h => False.elim (Multiset.notMem_zero _ h), fun k => ?_⟩, rfl⟩
    rw [Multiset.map_zero, Multiset.count_zero]
    cases all <;> simp

/-- `exceptOutcomes all 0 b = Outcomes.pure 0`. -/
private theorem exceptOutcomes_zero_left {s : Schema D} (all : Bool) (b : Bag D s) :
    exceptOutcomes all 0 b = Outcomes.pure 0 := by
  ext r
  simp only [exceptOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, hout, rfl⟩
    have hzero : out = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => nomatch (hout.1 x hx)
    rw [hzero]
  · rintro rfl
    refine ⟨0, ⟨fun _ h => False.elim (Multiset.notMem_zero _ h), fun k => ?_⟩, rfl⟩
    rw [Multiset.map_zero, Multiset.count_zero]
    cases all <;> simp

/-- `exceptOutcomes false b 0 = distinctOutcomes b`. -/
private theorem exceptOutcomes_distinct_zero_right {s : Schema D} (b : Bag D s) :
    exceptOutcomes false b 0 = distinctOutcomes b := by
  ext r
  simp only [exceptOutcomes, distinctOutcomes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨out, ⟨hsub, hcnt⟩, rfl⟩
    refine ⟨out, ⟨hsub, ?_, fun x hx => ?_⟩, rfl⟩
    · rw [Multiset.nodup_iff_count_le_one]
      intro k
      rw [hcnt k, Multiset.map_zero, Multiset.count_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, and_true]
      split <;> omega
    · rw [← Multiset.count_pos, hcnt (Row.key x), Multiset.map_zero, Multiset.count_zero]
      have hpos : (b.map Row.key).count (Row.key x) > 0 :=
        Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hx)
      simp [hpos]
  · rintro ⟨out, ⟨hsub, hnd, hcov⟩, rfl⟩
    refine ⟨out, ⟨hsub, fun k => ?_⟩, rfl⟩
    rw [Multiset.map_zero, Multiset.count_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, and_true]
    by_cases hpos : (b.map Row.key).count k > 0
    · simp only [hpos, ↓reduceIte]
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      have h1 : (out.map Row.key).count (Row.key x) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnd (Row.key x)
      have h2 : 0 < (out.map Row.key).count (Row.key x) :=
        Multiset.count_pos.mpr (hcov x hx)
      omega
    · simp only [hpos, ↓reduceIte]
      by_contra hne
      have hp : 0 < (out.map Row.key).count k := Nat.pos_of_ne_zero hne
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hp)
      exact hpos (Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (hsub x hx)))

/-- `IsExceptRep true b 0 b` always holds. -/
private theorem isExceptRep_all_zero_right_self {s : Schema D} (b : Bag D s) :
    IsExceptRep true b 0 b := by
  refine ⟨fun _ h => h, fun k => ?_⟩
  simp only [↓reduceIte, Multiset.map_zero, Multiset.count_zero, Nat.sub_zero]

/-- When `s.all D.keyIsId = true`, `exceptOutcomes true b 0 = Outcomes.pure b`. -/
private theorem exceptOutcomes_all_zero_right_of_keyIsId [LawfulDialect D] {s : Schema D}
    (hk : s.all D.keyIsId = true) (b : Bag D s) :
    exceptOutcomes true b 0 = Outcomes.pure b := by
  ext r
  simp only [exceptOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, hout, rfl⟩
    congr 1
    rw [Multiset.ext]
    intro x
    have hcnt := hout.2 (Row.key x)
    simp only [↓reduceIte, Multiset.map_zero, Multiset.count_zero, Nat.sub_zero] at hcnt
    have hinj : Function.Injective (Row.key (D := D) (s := s)) := fun _ _ h => row_key_injective hk h
    rw [Multiset.count_map_eq_count' _ _ hinj, Multiset.count_map_eq_count' _ _ hinj] at hcnt
    exact hcnt
  · rintro rfl
    exact ⟨b, isExceptRep_all_zero_right_self b, rfl⟩

/-- `IsIntersectRep false b b out ↔ IsDistinctRep b out`. -/
private theorem isIntersectRep_distinct_self {s : Schema D} {b out : Bag D s} :
    IsIntersectRep false b b out ↔ IsDistinctRep b out := by
  constructor
  · rintro ⟨hsub, hcnt⟩
    refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
    · rcases Multiset.mem_add.mp (hsub r hr) with h | h <;> exact h
    · rw [Multiset.nodup_iff_count_le_one]
      intro k
      rw [hcnt k]
      simp only [Bool.false_eq_true, ↓reduceIte, and_self]
      split <;> omega
    · rw [← Multiset.count_pos, hcnt (Row.key r)]
      have hpos : (b.map Row.key).count (Row.key r) > 0 :=
        Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hr)
      simp [hpos]
  · rintro ⟨hsub, hnd, hcov⟩
    refine ⟨fun r hr => Multiset.mem_add.mpr (Or.inl (hsub r hr)), fun k => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, and_self]
    by_cases hpos : (b.map Row.key).count k > 0
    · simp only [hpos, ↓reduceIte]
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      have h1 := Multiset.nodup_iff_count_le_one.mp hnd (Row.key x)
      have h2 := Multiset.count_pos.mpr (hcov x hx)
      omega
    · simp only [hpos, ↓reduceIte]
      by_contra hne
      have hp : 0 < (out.map Row.key).count k := Nat.pos_of_ne_zero hne
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hp)
      exact hpos (Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (hsub x hx)))

/-- `exceptOutcomes all b b = Outcomes.pure 0`. -/
private theorem exceptOutcomes_self {s : Schema D} (all : Bool) (b : Bag D s) :
    exceptOutcomes all b b = Outcomes.pure 0 := by
  ext r
  simp only [exceptOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, hout, rfl⟩
    have hzero : out = 0 := bag_eq_zero_of_count_key_zero fun k => by
      rw [hout.2 k]
      cases all with
      | true => simp only [↓reduceIte, Nat.sub_self]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hp; omega
        · rfl
    rw [hzero]
  · rintro rfl
    refine ⟨0, ⟨fun _ h => False.elim (Multiset.notMem_zero _ h), fun k => ?_⟩, rfl⟩
    rw [Multiset.map_zero, Multiset.count_zero]
    cases all with
    | true => simp only [↓reduceIte, Nat.sub_self]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hp; omega
      · rfl

/-! ## `UNION DISTINCT` laws -/

/-- Commuting `UNION DISTINCT`, `l ∪_d r → r ∪_d l`, is unconditionally `Equiv`. -/
theorem union_distinct_comm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (l r : Plan D Γ s) :
    Equiv C (.setOp .union false l r) (.setOp .union false r l) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, Bool.false_eq_true, ↓reduceIte]
  rw [Outcomes.both_comm (eval M ρ r)]
  congr 1; funext bl br
  rw [add_comm]

/-- Reassociating `UNION DISTINCT`, `(a ∪_d b) ∪_d c → a ∪_d (b ∪_d c)`, is
unconditionally `Equiv`. -/
theorem union_distinct_assoc [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (a b c : Plan D Γ s) :
    Equiv C (.setOp .union false (.setOp .union false a b) c)
      (.setOp .union false a (.setOp .union false b c)) := by
  intro M _ ρ
  simp only [eval, Bool.false_eq_true, ↓reduceIte]
  refine Outcomes.Rel.both_assoc (eval_nonempty M ρ a) (eval_nonempty M ρ b) (eval_nonempty M ρ c)
    (fun x y => distinctOutcomes_nonempty (x + y))
    (fun y z => distinctOutcomes_nonempty (y + z)) fun ba bb bc => ?_
  simp only [Outcomes.Rel]
  rw [distinctOutcomes_bind_add_left]
  have hr : (distinctOutcomes (bb + bc)).bind (fun bc' => distinctOutcomes (ba + bc')) =
      distinctOutcomes (ba + bb + bc) := by
    have h1 : (fun bc' => distinctOutcomes (ba + bc')) = (fun bc' => distinctOutcomes (bc' + ba)) := by
      funext bc'; rw [add_comm]
    rw [h1, distinctOutcomes_bind_add_left]
    congr 1; ac_rfl
  exact hr

/-- `p ∪_d ∅ → δ(p)` is unconditionally `Equiv`. -/
theorem union_distinct_empty_right {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Equiv C (.setOp .union false p (.values .nil)) (.distinct p) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, evalRows, Bool.false_eq_true, ↓reduceIte,
    Outcomes.both_pure_right, add_zero]

/-- `∅ ∪_d p → δ(p)` is unconditionally `Equiv`. -/
theorem union_distinct_empty_left {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Equiv C (.setOp .union false (.values .nil) p) (.distinct p) :=
  Rel.trans (union_distinct_comm _ p) (union_distinct_empty_right p)

/-- `p ∪_d p → δ(p)` is unconditionally `Refines`. -/
theorem union_distinct_self {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Refines C (.setOp .union false p p) (.distinct p) := by
  intro M _ ρ r hr
  simp only [eval, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  rcases hr with ⟨rfl, herr⟩ | ⟨b, hb, out, hout, rfl⟩
  · exact ⟨.error (), herr, .error (), herr, rfl⟩
  · exact ⟨.ok b, hb, .ok b, hb, out, isDistinctRep_add_self.mpr hout, rfl⟩

/-- When `p` is deterministic, `p ∪_d p → δ(p)` is `Equiv`. -/
theorem union_distinct_self_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (hdet : p.Deterministic C) :
    Equiv C (.setOp .union false p p) (.distinct p) := by
  intro M hM ρ
  obtain ⟨r₀, hr₀⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
    (eval_nonempty M ρ p) (hdet M hM ρ)
  simp only [Outcomes.Rel, eval, Bool.false_eq_true, ↓reduceIte, hr₀]
  cases r₀ with
  | error u =>
    cases u
    change Outcomes.err.bind distinctOutcomes = Outcomes.both Outcomes.err Outcomes.err _
    rw [Outcomes.bind_err, Outcomes.both_err_left ⟨.error (), rfl⟩]
  | ok b =>
    change (Outcomes.pure b).bind distinctOutcomes =
      Outcomes.both (Outcomes.pure b) (Outcomes.pure b) _
    rw [Outcomes.bind_pure, Outcomes.both_pure_left, Outcomes.bind_pure]
    ext r
    simp only [distinctOutcomes, Set.mem_ofPred_eq, isDistinctRep_add_self]

/-! ## `INTERSECT [ALL]` laws -/

/-- Commuting `INTERSECT [ALL]`, `l ∩ r → r ∩ l`, is unconditionally `Equiv`. -/
theorem intersect_comm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (all : Bool) (l r : Plan D Γ s) :
    Equiv C (.setOp .intersect all l r) (.setOp .intersect all r l) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval]
  rw [Outcomes.both_comm (eval M ρ r)]
  congr 1; funext bl br
  exact intersectOutcomes_comm all br bl

/-- Reassociating `INTERSECT [ALL]`, `(a ∩ b) ∩ c → a ∩ (b ∩ c)`, is
unconditionally `Equiv`. -/
theorem intersect_assoc [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (all : Bool) (a b c : Plan D Γ s) :
    Equiv C (.setOp .intersect all (.setOp .intersect all a b) c)
      (.setOp .intersect all a (.setOp .intersect all b c)) := by
  intro M _ ρ
  simp only [eval]
  refine Outcomes.Rel.both_assoc (eval_nonempty M ρ a) (eval_nonempty M ρ b) (eval_nonempty M ρ c)
    (fun x y => intersectOutcomes_nonempty all x y)
    (fun y z => intersectOutcomes_nonempty all y z) fun ba bb bc => ?_
  simp only [Outcomes.Rel]
  rw [intersectOutcomes_bind_left]
  have hr : (intersectOutcomes all bb bc).bind (fun bc' => intersectOutcomes all ba bc') =
      { r | ∃ out, IsIntersectRep3 all ba bb bc out ∧ r = .ok out } := by
    have h1 : (fun bc' => intersectOutcomes all ba bc') =
        (fun bc' => intersectOutcomes all bc' ba) := by
      funext bc'; exact intersectOutcomes_comm all ba bc'
    rw [h1, intersectOutcomes_bind_left]
    ext r
    simp only [Set.mem_ofPred_eq, IsIntersectRep3]
    constructor <;> rintro ⟨out, ⟨hsub, hcnt⟩, rfl⟩ <;> refine ⟨out, ⟨fun x hx => ?_, fun k => ?_⟩, rfl⟩
    · have := hsub x hx; rwa [add_comm, ← add_assoc] at this
    · rw [hcnt k]
      cases all with
      | true => simp only [↓reduceIte]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases ha : (ba.map Row.key).count k > 0 <;>
        by_cases hb : (bb.map Row.key).count k > 0 <;>
        by_cases hc : (bc.map Row.key).count k > 0 <;>
          simp [ha, hb, hc]
    · have := hsub x hx; rwa [add_assoc, add_comm] at this
    · rw [hcnt k]
      cases all with
      | true => simp only [↓reduceIte]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases ha : (ba.map Row.key).count k > 0 <;>
        by_cases hb : (bb.map Row.key).count k > 0 <;>
        by_cases hc : (bc.map Row.key).count k > 0 <;>
          simp [ha, hb, hc]
  exact hr

/-- `p ∩ ∅ → ∅` is `RefinesRemoveErr` unconditionally. -/
theorem intersect_empty_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) :
    RefinesRemoveErr C (.setOp .intersect all p (.values .nil)) (.values .nil) := by
  intro M _ ρ hnoerr r hr
  simp only [eval, evalRows, Outcomes.both_pure_right] at hnoerr ⊢
  have hpnoerr : .error () ∉ eval M ρ p := fun herr =>
    hnoerr (Or.inl ⟨rfl, herr⟩)
  have hfn : (fun (bl : Bag D s) => intersectOutcomes all bl 0) = fun _ => Outcomes.pure 0 := by
    funext bl; exact intersectOutcomes_zero_right all bl
  rw [hfn, Outcomes.bind_const (eval_nonempty M ρ p) hpnoerr]
  exact hr

/-- `p ∩ ∅ → ∅` is `Equiv` when `p` is error-free. -/
theorem intersect_empty_right_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) (hef : p.ErrorFree C) :
    Equiv C (.setOp .intersect all p (.values .nil)) (.values .nil) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_right]
  have hfn : (fun (bl : Bag D s) => intersectOutcomes all bl 0) = fun _ => Outcomes.pure 0 := by
    funext bl; exact intersectOutcomes_zero_right all bl
  rw [hfn, Outcomes.bind_const (eval_nonempty M ρ p) (hef M hM ρ)]

/-- `∅ ∩ p → ∅` is `RefinesRemoveErr` unconditionally. -/
theorem intersect_empty_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) :
    RefinesRemoveErr C (.setOp .intersect all (.values .nil) p) (.values .nil) :=
  Rel.trans (Rel.of_equiv .refinesRemoveErr (intersect_comm all _ p)) (intersect_empty_right all p)

/-- `∅ ∩ p → ∅` is `Equiv` when `p` is error-free. -/
theorem intersect_empty_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) (hef : p.ErrorFree C) :
    Equiv C (.setOp .intersect all (.values .nil) p) (.values .nil) :=
  Rel.trans (intersect_comm all _ p) (intersect_empty_right_equiv all p hef)

/-- `p ∩_d p → δ(p)` is unconditionally `Refines`. -/
theorem intersect_distinct_self {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Refines C (.setOp .intersect false p p) (.distinct p) := by
  intro M _ ρ r hr
  simp only [eval] at hr ⊢
  rcases hr with ⟨rfl, herr⟩ | ⟨b, hb, out, hout, rfl⟩
  · exact ⟨.error (), herr, .error (), herr, rfl⟩
  · exact ⟨.ok b, hb, .ok b, hb, out, isIntersectRep_distinct_self.mpr hout, rfl⟩

/-- When `p` is deterministic, `p ∩_d p → δ(p)` is `Equiv`. -/
theorem intersect_distinct_self_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (hdet : p.Deterministic C) :
    Equiv C (.setOp .intersect false p p) (.distinct p) := by
  intro M hM ρ
  obtain ⟨r₀, hr₀⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
    (eval_nonempty M ρ p) (hdet M hM ρ)
  simp only [Outcomes.Rel, eval, hr₀]
  cases r₀ with
  | error u =>
    cases u
    change Outcomes.err.bind distinctOutcomes = Outcomes.both Outcomes.err Outcomes.err _
    rw [Outcomes.bind_err, Outcomes.both_err_left ⟨.error (), rfl⟩]
  | ok b =>
    change (Outcomes.pure b).bind distinctOutcomes =
      Outcomes.both (Outcomes.pure b) (Outcomes.pure b) _
    rw [Outcomes.bind_pure, Outcomes.both_pure_left, Outcomes.bind_pure]
    ext r
    simp only [distinctOutcomes, intersectOutcomes, Set.mem_ofPred_eq, isIntersectRep_distinct_self]

/-! ## `EXCEPT [ALL]` laws -/

/-- `p \ ∅ → p` (`EXCEPT ALL`) is unconditionally `Refines`. -/
theorem except_empty_right_all_refines {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Refines C (.setOp .except true p (.values .nil)) p := by
  intro M _ ρ r hr
  simp only [eval, evalRows, Outcomes.both_pure_right]
  cases r with
  | error u => cases u; exact Or.inl ⟨rfl, hr⟩
  | ok b => exact Or.inr ⟨b, hr, b, isExceptRep_all_zero_right_self b, rfl⟩

/-- When every column of `s` has injective grouping keys (`s.all D.keyIsId = true`),
`p \ ∅ → p` (`EXCEPT ALL`) is `Equiv`. -/
theorem except_empty_right_all_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (hk : s.all D.keyIsId = true) :
    Equiv C (.setOp .except true p (.values .nil)) p := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_right]
  have hfn : (fun (bl : Bag D s) => exceptOutcomes true bl 0) = Outcomes.pure := by
    funext bl; exact exceptOutcomes_all_zero_right_of_keyIsId hk bl
  rw [hfn, Outcomes.bind_pure_self]

/-- `p \_d ∅ → δ(p)` (`EXCEPT DISTINCT`) is unconditionally `Equiv`. -/
theorem except_empty_right_distinct {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Equiv C (.setOp .except false p (.values .nil)) (.distinct p) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_right]
  have hfn : (fun (bl : Bag D s) => exceptOutcomes false bl 0) = distinctOutcomes := by
    funext bl; exact exceptOutcomes_distinct_zero_right bl
  rw [hfn]

/-- `∅ \ p → ∅` is `RefinesRemoveErr` unconditionally. -/
theorem except_empty_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) :
    RefinesRemoveErr C (.setOp .except all (.values .nil) p) (.values .nil) := by
  intro M _ ρ hnoerr r hr
  simp only [eval, evalRows, Outcomes.both_pure_left] at hnoerr ⊢
  have hpnoerr : .error () ∉ eval M ρ p := fun herr =>
    hnoerr (Or.inl ⟨rfl, herr⟩)
  have hfn : (fun (br : Bag D s) => exceptOutcomes all 0 br) = fun _ => Outcomes.pure 0 := by
    funext br; exact exceptOutcomes_zero_left all br
  rw [hfn, Outcomes.bind_const (eval_nonempty M ρ p) hpnoerr]
  exact hr

/-- `∅ \ p → ∅` is `Equiv` when `p` is error-free. -/
theorem except_empty_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (all : Bool) (p : Plan D Γ s) (hef : p.ErrorFree C) :
    Equiv C (.setOp .except all (.values .nil) p) (.values .nil) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_left]
  have hfn : (fun (br : Bag D s) => exceptOutcomes all 0 br) = fun _ => Outcomes.pure 0 := by
    funext br; exact exceptOutcomes_zero_left all br
  rw [hfn, Outcomes.bind_const (eval_nonempty M ρ p) (hef M hM ρ)]

/-- `p \ p → ∅` (`ALL` or `DISTINCT`) is unconditionally `RefinesRemoveErr`. -/
theorem except_self [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (all : Bool) (p : Plan D Γ s) :
    RefinesRemoveErr C (.setOp .except all p p) (.values .nil) := by
  intro M _ ρ hnoerr r hr
  simp only [eval, evalRows] at hnoerr hr ⊢
  have hpnoerr : .error () ∉ eval M ρ p := fun herr =>
    hnoerr (Outcomes.error_mem_both_left (eval_nonempty M ρ p) herr)
  obtain ⟨o, ho⟩ := eval_nonempty M ρ p
  cases o with
  | error u => cases u; exact absurd ho hpnoerr
  | ok b =>
    refine ⟨.ok b, ho, .ok b, ho, ?_⟩
    dsimp only
    rw [exceptOutcomes_self]
    exact hr

/-- When `p` is error-free and deterministic, `p \ p → ∅` is `Equiv`. -/
theorem except_self_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (all : Bool) (p : Plan D Γ s) (hef : p.ErrorFree C) (hdet : p.Deterministic C) :
    Equiv C (.setOp .except all p p) (.values .nil) := by
  intro M hM ρ
  obtain ⟨r₀, hr₀⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
    (eval_nonempty M ρ p) (hdet M hM ρ)
  cases r₀ with
  | error u =>
    cases u
    exact absurd (hr₀ ▸ rfl : .error () ∈ eval M ρ p) (hef M hM ρ)
  | ok b =>
    simp only [Outcomes.Rel, eval, evalRows, hr₀]
    change Outcomes.pure 0 = Outcomes.both (Outcomes.pure b) (Outcomes.pure b) (exceptOutcomes all)
    rw [Outcomes.both_pure_left, Outcomes.bind_pure, exceptOutcomes_self]

/-! ## Rule soundness -/

/-- Soundness of `unionDistinctComm`. -/
theorem unionDistinctComm_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : unionDistinctComm p = some (q, g)) :
    Rel g C p q := by
  unfold unionDistinctComm at h
  split at h
  · cases h; exact union_distinct_comm _ _
  · cases h

/-- Soundness of `unionDistinctAssoc`. -/
theorem unionDistinctAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : unionDistinctAssoc p = some (q, g)) :
    Rel g C p q := by
  unfold unionDistinctAssoc at h
  split at h
  · cases h; exact union_distinct_assoc _ _ _
  · cases h

/-- Soundness of `unionDistinctEmpty`. -/
theorem unionDistinctEmpty_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : unionDistinctEmpty p = some (q, g)) :
    Rel g C p q := by
  unfold unionDistinctEmpty at h
  split at h
  · cases h; exact union_distinct_empty_right _
  · cases h; exact union_distinct_empty_left _
  · cases h

/-- Soundness of `intersectComm`. -/
theorem intersectComm_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : intersectComm p = some (q, g)) :
    Rel g C p q := by
  unfold intersectComm at h
  split at h
  · cases h; exact intersect_comm _ _ _
  · cases h

/-- Soundness of `intersectAssoc`. -/
theorem intersectAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : intersectAssoc p = some (q, g)) :
    Rel g C p q := by
  unfold intersectAssoc at h
  split at h
  · split at h
    · rename_i heq
      have h' : _ = _ := beq_iff_eq.mp heq
      subst h'
      cases h
      exact intersect_assoc _ _ _ _
    · cases h
  · cases h

/-- Soundness of `intersectEmpty`. -/
theorem intersectEmpty_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : intersectEmpty p = some (q, g)) :
    Rel g C p q := by
  unfold intersectEmpty at h
  split at h
  · rename_i all p'
    cases h
    cases hef : p'.errorFree with
    | true =>
      simp only [↓reduceIte]
      exact intersect_empty_right_equiv all p' (Plan.errorFree_sound hef)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact intersect_empty_right all p'
  · rename_i all p' _
    cases h
    cases hef : p'.errorFree with
    | true =>
      simp only [↓reduceIte]
      exact intersect_empty_left_equiv all p' (Plan.errorFree_sound hef)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact intersect_empty_left all p'
  · cases h

/-- Soundness of `exceptEmptyRight`. -/
theorem exceptEmptyRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : exceptEmptyRight p = some (q, g)) :
    Rel g C p q := by
  unfold exceptEmptyRight at h
  split at h
  · cases h
    cases hk : s.all D.keyIsId with
    | true =>
      simp only [↓reduceIte]
      exact except_empty_right_all_equiv _ hk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact except_empty_right_all_refines _
  · cases h
    exact except_empty_right_distinct _
  · cases h

/-- Soundness of `exceptEmptyLeft`. -/
theorem exceptEmptyLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : exceptEmptyLeft p = some (q, g)) :
    Rel g C p q := by
  unfold exceptEmptyLeft at h
  split at h
  · rename_i all p'
    cases h
    cases hef : p'.errorFree with
    | true =>
      simp only [↓reduceIte]
      exact except_empty_left_equiv all p' (Plan.errorFree_sound hef)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact except_empty_left all p'
  · cases h

/-- Soundness of `unionDistinctSelf`. -/
theorem unionDistinctSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : unionDistinctSelf p = some (q, g)) :
    Rel g C p q := by
  unfold unionDistinctSelf at h
  split at h
  · rename_i l r
    obtain ⟨hlr, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    subst hlr
    cases hdet : l.deterministic with
    | true =>
      simp only [↓reduceIte]
      exact union_distinct_self_equiv l (Plan.deterministic_sound hdet)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact union_distinct_self l
  · cases h

/-- Soundness of `intersectDistinctSelf`. -/
theorem intersectDistinctSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : intersectDistinctSelf p = some (q, g)) :
    Rel g C p q := by
  unfold intersectDistinctSelf at h
  split at h
  · rename_i l r
    obtain ⟨hlr, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    subst hlr
    cases hdet : l.deterministic with
    | true =>
      simp only [↓reduceIte]
      exact intersect_distinct_self_equiv l (Plan.deterministic_sound hdet)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact intersect_distinct_self l
  · cases h

/-- Soundness of `exceptSelf`. -/
theorem exceptSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : exceptSelf p = some (q, g)) :
    Rel g C p q := by
  unfold exceptSelf at h
  split at h
  · rename_i all l r
    obtain ⟨hlr, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    subst hlr
    cases hboth : (l.errorFree && l.deterministic) with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hef, hdet⟩ := Bool.and_eq_true_iff.mp hboth
      exact except_self_equiv all l (Plan.errorFree_sound hef) (Plan.deterministic_sound hdet)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact except_self all l
  · cases h

/-! ## `DISTINCT` absorption into `DISTINCT` set operations -/

private theorem isDistinctRep_count_pos_iff {s : Schema D} {b d : Bag D s}
    (hd : IsDistinctRep b d) (k : RowKey D s) :
    (d.map Row.key).count k > 0 ↔ (b.map Row.key).count k > 0 := by
  simp only [Multiset.count_pos, Multiset.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hd.1 r hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact Multiset.mem_map.mp (hd.2.2 r hr)

private theorem distinctOutcomes_bind_intersect_left {s : Schema D} (bl br : Bag D s) :
    (distinctOutcomes bl).bind (fun dl => intersectOutcomes false dl br) =
      intersectOutcomes false bl br := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨dl, ⟨dl', hdl, h1⟩, out, hout, rfl⟩)
    · exact absurd herr (error_not_mem_distinctOutcomes _)
    · cases h1
      refine ⟨out, ⟨fun x hx => ?_, fun k => ?_⟩, rfl⟩
      · rcases Multiset.mem_add.mp (hout.1 x hx) with hxl | hxr
        · exact Multiset.mem_add.mpr (Or.inl (hdl.1 x hxl))
        · exact Multiset.mem_add.mpr (Or.inr hxr)
      · rw [hout.2 k]
        simp only [Bool.false_eq_true, ↓reduceIte, isDistinctRep_count_pos_iff hdl]
  · rintro ⟨out, hout, rfl⟩
    have houtNodup : (out.map Row.key).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro k
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    let outL := out.filter fun x => x ∈ bl
    obtain ⟨extra, hextra⟩ := exists_isDistinctRep
      (bl.filter fun x => Row.key x ∉ outL.map Row.key)
    let dl := outL + extra
    have hdl : IsDistinctRep bl dl := by
      refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
      · rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact (Multiset.mem_filter.mp hx1).2
        · exact (Multiset.mem_filter.mp (hextra.1 x hx2)).1
      · rw [Multiset.map_add, Multiset.nodup_add]
        refine ⟨Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ out)) houtNodup,
          hextra.2.1, Multiset.disjoint_right.mpr fun hk => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        exact (Multiset.mem_filter.mp (hextra.1 y hy)).2
      · rw [Multiset.map_add, Multiset.mem_add]
        by_cases hk : Row.key x ∈ outL.map Row.key
        · exact Or.inl hk
        · exact Or.inr (hextra.2.2 x (Multiset.mem_filter.mpr ⟨hx, hk⟩))
    have hout' : IsIntersectRep false dl br out := by
      refine ⟨fun x hx => ?_, fun k => ?_⟩
      · by_cases hmem : x ∈ bl
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_filter.mpr ⟨hx, hmem⟩))))
        · rcases Multiset.mem_add.mp (hout.1 x hx) with hbad | hbr
          · exact absurd hbad hmem
          · exact Multiset.mem_add.mpr (Or.inr hbr)
      · rw [hout.2 k]
        simp only [Bool.false_eq_true, ↓reduceIte, isDistinctRep_count_pos_iff hdl]
    exact Or.inr ⟨dl, ⟨dl, hdl, rfl⟩, out, hout', rfl⟩

private theorem distinctOutcomes_bind_except_left {s : Schema D} (bl br : Bag D s) :
    (distinctOutcomes bl).bind (fun dl => exceptOutcomes false dl br) =
      exceptOutcomes false bl br := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨dl, ⟨dl', hdl, h1⟩, out, hout, rfl⟩)
    · exact absurd herr (error_not_mem_distinctOutcomes _)
    · cases h1
      refine ⟨out, ⟨fun x hx => hdl.1 x (hout.1 x hx), fun k => ?_⟩, rfl⟩
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte, isDistinctRep_count_pos_iff hdl]
  · rintro ⟨out, hout, rfl⟩
    have houtNodup : (out.map Row.key).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro k
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    obtain ⟨extra, hextra⟩ := exists_isDistinctRep
      (bl.filter fun x => Row.key x ∉ out.map Row.key)
    let dl := out + extra
    have hdl : IsDistinctRep bl dl := by
      refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
      · rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact hout.1 x hx1
        · exact (Multiset.mem_filter.mp (hextra.1 x hx2)).1
      · rw [Multiset.map_add, Multiset.nodup_add]
        refine ⟨houtNodup, hextra.2.1, Multiset.disjoint_right.mpr fun hk => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
        exact (Multiset.mem_filter.mp (hextra.1 y hy)).2
      · rw [Multiset.map_add, Multiset.mem_add]
        by_cases hk : Row.key x ∈ out.map Row.key
        · exact Or.inl hk
        · exact Or.inr (hextra.2.2 x (Multiset.mem_filter.mpr ⟨hx, hk⟩))
    have hout' : IsExceptRep false dl br out := by
      refine ⟨fun x hx => Multiset.mem_add.mpr (Or.inl hx), fun k => ?_⟩
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte, isDistinctRep_count_pos_iff hdl]
    exact Or.inr ⟨dl, ⟨dl, hdl, rfl⟩, out, hout', rfl⟩

private theorem distinctOutcomes_bind_except_right {s : Schema D} (bl br : Bag D s) :
    (distinctOutcomes br).bind (fun dr => exceptOutcomes false bl dr) =
      exceptOutcomes false bl br := by
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨dr, ⟨dr', hdr, h1⟩, out, hout, rfl⟩)
    · exact absurd herr (error_not_mem_distinctOutcomes _)
    · cases h1
      refine ⟨out, ⟨hout.1, fun k => ?_⟩, rfl⟩
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff := isDistinctRep_count_pos_iff hdr k
      have hzero : (dr.map Row.key).count k = 0 ↔ (br.map Row.key).count k = 0 := by
        constructor <;> intro h <;> omega
      simp only [hzero]
  · rintro ⟨out, hout, rfl⟩
    obtain ⟨dr, hdr⟩ := exists_isDistinctRep br
    have hout' : IsExceptRep false bl dr out := by
      refine ⟨hout.1, fun k => ?_⟩
      rw [hout.2 k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff := isDistinctRep_count_pos_iff hdr k
      have hzero : (dr.map Row.key).count k = 0 ↔ (br.map Row.key).count k = 0 := by
        constructor <;> intro h <;> omega
      simp only [hzero]
    exact Or.inr ⟨dr, ⟨dr, hdr, rfl⟩, out, hout', rfl⟩

/-- Collapse a left `Outcomes.bind` inside `Outcomes.both` when each `f a` is
nonempty and error-free (always true for `distinctOutcomes`). -/
private theorem both_bind_left_eq {α β γ δ : Type} {rx : Outcomes α} {ry : Outcomes β}
    {f : α → Outcomes γ} {g : γ → β → Outcomes δ}
    (hf : ∀ a, (f a).Nonempty)
    (herr : ∀ a, .error () ∉ f a) :
    Outcomes.both (rx.bind f) ry g =
      Outcomes.both rx ry fun a b => (f a).bind fun a' => g a' b := by
  ext r
  constructor
  · rintro ⟨ra', hra', rb, hrb, hr⟩
    rcases hra' with ⟨rfl, hxerr⟩ | ⟨a, ha, ha'⟩
    · exact ⟨.error (), hxerr, rb, hrb, hr⟩
    · refine ⟨.ok a, ha, rb, hrb, ?_⟩
      cases rb with
      | error u => cases u; cases ra' <;> exact hr
      | ok b =>
        cases ra' with
        | error u => cases u; exact absurd ha' (herr a)
        | ok a' => exact Or.inr ⟨a', ha', hr⟩
  · rintro ⟨ra, hra, rb, hrb, hr⟩
    cases ra with
    | error u =>
      cases u
      exact ⟨.error (), Or.inl ⟨rfl, hra⟩, rb, hrb, hr⟩
    | ok a =>
      cases rb with
      | error u =>
        cases u
        obtain ⟨ra', hra'⟩ := hf a
        cases ra' with
        | error u => cases u; exact absurd hra' (herr a)
        | ok a' => exact ⟨.ok a', Or.inr ⟨a, hra, hra'⟩, .error (), hrb, hr⟩
      | ok b =>
        rcases hr with ⟨rfl, hferr⟩ | ⟨a', ha', hr'⟩
        · exact absurd hferr (herr a)
        · exact ⟨.ok a', Or.inr ⟨a, hra, ha'⟩, .ok b, hrb, hr'⟩

/-- `DISTINCT` on the left input of a `DISTINCT` set operation (`UNION DISTINCT`,
`INTERSECT DISTINCT`, `EXCEPT DISTINCT`) is redundant: `δ(l) op_d r ≡ l op_d r`. -/
theorem distinct_setOp_absorb_left {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (op : SetOp) (l r : Plan D Γ s) :
    Equiv C (.setOp op false (.distinct l) r) (.setOp op false l r) := by
  intro M _ ρ
  cases op with
  | union =>
    simp only [Outcomes.Rel, eval, Bool.false_eq_true, ↓reduceIte]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext bl br
    have h := distinctOutcomes_bind_add_left bl 0 br
    simpa only [add_zero] using h.symm
  | intersect =>
    simp only [Outcomes.Rel, eval]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext bl br
    exact (distinctOutcomes_bind_intersect_left bl br).symm
  | except =>
    simp only [Outcomes.Rel, eval]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext bl br
    exact (distinctOutcomes_bind_except_left bl br).symm

/-- `DISTINCT` on the right input of a `DISTINCT` set operation (`UNION DISTINCT`,
`INTERSECT DISTINCT`, `EXCEPT DISTINCT`) is redundant: `l op_d δ(r) ≡ l op_d r`. -/
theorem distinct_setOp_absorb_right {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (op : SetOp) (l r : Plan D Γ s) :
    Equiv C (.setOp op false l (.distinct r)) (.setOp op false l r) := by
  intro M _ ρ
  cases op with
  | union =>
    simp only [Outcomes.Rel, eval, Bool.false_eq_true, ↓reduceIte]
    rw [Outcomes.both_comm (eval M ρ l), Outcomes.both_comm (eval M ρ l)]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext br bl
    have h := distinctOutcomes_bind_add_left br 0 bl
    simpa only [add_zero, add_comm] using h.symm
  | intersect =>
    simp only [Outcomes.Rel, eval]
    rw [Outcomes.both_comm (eval M ρ l), Outcomes.both_comm (eval M ρ l)]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext br bl
    rw [show (fun dr => intersectOutcomes false bl dr) = (fun dr => intersectOutcomes false dr bl)
      from funext fun dr => intersectOutcomes_comm false bl dr]
    rw [distinctOutcomes_bind_intersect_left br bl, intersectOutcomes_comm]
  | except =>
    simp only [Outcomes.Rel, eval]
    rw [Outcomes.both_comm (eval M ρ l), Outcomes.both_comm (eval M ρ l)]
    rw [both_bind_left_eq distinctOutcomes_nonempty error_not_mem_distinctOutcomes]
    congr 1; funext br bl
    exact (distinctOutcomes_bind_except_right bl br).symm

/-- Soundness of `distinctSetOpAbsorb`. -/
theorem distinctSetOpAbsorb_sound {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : distinctSetOpAbsorb p = some (q, g)) :
    Rel g C p q := by
  unfold distinctSetOpAbsorb at h
  split at h
  · rename_i op l r
    split at h
    · rename_i l'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact distinct_setOp_absorb_left op l' r
    · rename_i r' _
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact distinct_setOp_absorb_right op _ r'
    · cases h
  · cases h

/-- Concrete application of `distinct_setOp_absorb_left` to `INTERSECT DISTINCT`. -/
example {D : Dialect} {Γ : Ctx D} {s : Schema D} (l r : Plan D Γ s) :
    Equiv (D := D) [] (.setOp .intersect false (.distinct l) r) (.setOp .intersect false l r) :=
  distinct_setOp_absorb_left .intersect l r

/-- Concrete application of `distinct_setOp_absorb_right` to `EXCEPT DISTINCT`. -/
example {D : Dialect} {Γ : Ctx D} {s : Schema D} (l r : Plan D Γ s) :
    Equiv (D := D) [] (.setOp .except false l (.distinct r)) (.setOp .except false l r) :=
  distinct_setOp_absorb_right .except l r

end Sqlemma
