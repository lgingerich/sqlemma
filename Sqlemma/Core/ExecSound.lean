module

public import Sqlemma.Core.Exec
public import Sqlemma.Core.ExecHoist
public import Sqlemma.Core.Lawful
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Core.Semantics

/-!
# Agreement and totality of `exec`

Proves that the computable evaluator `exec` (`Core/Exec.lean`) always produces
an outcome permitted by the trusted semantics `eval` (`Core/Semantics.lean`),
and derives totality (`Nonempty`) of `eval`, `evalE`, `evalEs`, `evalRows` and
`evalQ` as immediate corollaries (`SPEC.md` §6.1, §6.6, §12).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Row keys, `dedupKey`, `intersectAll`, `exceptAll` -/

/-- `Row.keyEqVal` agrees with equality of optional grouping keys. -/
theorem Row.keyEqVal_iff_map_gkey (t : D.Ty) (x y : Option (D.Val t)) :
    Row.keyEqVal t x y = true ↔ x.map (D.gkey t) = y.map (D.gkey t) := by
  cases x <;> cases y <;> simp only [Row.keyEqVal, Option.map, decide_eq_true_eq,
    Option.some.injEq, Bool.false_eq_true, reduceCtorEq]

/-- `Row.keyEq` agrees with equality of `Row.key`. -/
theorem Row.keyEq_iff_key_eq : {s : Schema D} → (x y : Row D s) →
    Row.keyEq x y = true ↔ Row.key x = Row.key y
  | [], .nil, .nil => by simp only [Row.keyEq, Row.key]
  | t :: _, .cons x xs, .cons y ys => by
    simp only [Row.keyEq, Row.key, Bool.and_eq_true, Row.keyEqVal_iff_map_gkey,
      Row.keyEq_iff_key_eq xs ys, HList.cons.injEq]

private theorem any_keyEq_iff_mem_map_key {s : Schema D} (seen : List (Row D s)) (r : Row D s) :
    seen.any (Row.keyEq · r) = true ↔ Row.key r ∈ seen.map Row.key := by
  simp only [List.any_eq_true, List.mem_map, Row.keyEq_iff_key_eq]

private theorem any_keyEq_right_iff_mem_map_key {s : Schema D} (rs : List (Row D s)) (x : Row D s) :
    rs.any (Row.keyEq x ·) = true ↔ Row.key x ∈ rs.map Row.key := by
  simp only [List.any_eq_true, List.mem_map, Row.keyEq_iff_key_eq]
  constructor
  · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, hxy.symm⟩
  · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, hyx.symm⟩

private theorem dedupKeyFrom_spec {s : Schema D} :
    ∀ (rows seen : List (Row D s)),
      (∀ r ∈ dedupKeyFrom seen rows, r ∈ rows) ∧
      (∀ r ∈ dedupKeyFrom seen rows, Row.key r ∉ seen.map Row.key) ∧
      ((dedupKeyFrom seen rows).map Row.key).Nodup ∧
      (∀ r ∈ rows, Row.key r ∈ seen.map Row.key ∨ Row.key r ∈ (dedupKeyFrom seen rows).map Row.key)
  | [], seen => by
    simp only [dedupKeyFrom, List.not_mem_nil, false_implies, implies_true, List.map_nil,
      List.nodup_nil, and_self]
  | r :: rs, seen => by
    simp only [dedupKeyFrom]
    split
    · rename_i hseen
      have hmem : Row.key r ∈ seen.map Row.key := (any_keyEq_iff_mem_map_key seen r).mp hseen
      obtain ⟨hsub, hdisj, hnodup, hcov⟩ := dedupKeyFrom_spec rs seen
      refine ⟨fun x hx => List.mem_cons_of_mem r (hsub x hx), hdisj, hnodup, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl hmem
      · exact hcov x hx'
    · rename_i hnotseen
      have hnotmem : Row.key r ∉ seen.map Row.key := by
        intro h
        exact hnotseen ((any_keyEq_iff_mem_map_key seen r).mpr h)
      obtain ⟨hsub, hdisj, hnodup, hcov⟩ := dedupKeyFrom_spec rs (r :: seen)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem r (hsub x hx')
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnotmem
        · intro hxs
          exact hdisj x hx' (List.mem_cons_of_mem (Row.key r) hxs)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnodup⟩
        intro hk
        rw [List.mem_map] at hk
        obtain ⟨x, hx, hkx⟩ := hk
        have hx' := hdisj x hx
        rw [List.map_cons] at hx'
        exact hx' (hkx ▸ List.mem_cons_self)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · rcases hcov x hx' with hseen' | hrest
          · rw [List.map_cons, List.mem_cons] at hseen'
            rcases hseen' with hkr | hseen''
            · exact Or.inr (by rw [List.map_cons, hkr]; exact List.mem_cons_self)
            · exact Or.inl hseen''
          · exact Or.inr (List.mem_cons_of_mem (Row.key r) hrest)

/-- `dedupKey` produces a valid `DISTINCT` representative of its input list. -/
theorem dedupKey_isDistinctRep {s : Schema D} (rows : List (Row D s)) :
    IsDistinctRep (rows : Bag D s) (dedupKey rows : Bag D s) := by
  obtain ⟨hsub, _, hnodup, hcov⟩ := dedupKeyFrom_spec rows []
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact Multiset.mem_coe.mpr (hsub r (Multiset.mem_coe.mp hr))
  · simpa only [dedupKey, Multiset.map_coe, Multiset.coe_nodup] using hnodup
  · intro r hr
    have h := hcov r (Multiset.mem_coe.mp hr)
    simp only [List.map_nil, List.not_mem_nil, false_or] at h
    simpa only [dedupKey, Multiset.map_coe, Multiset.mem_coe] using h

private theorem removeFirstKey_none {s : Schema D} (x : Row D s) :
    ∀ {rs : List (Row D s)}, removeFirstKey x rs = none → Row.key x ∉ rs.map Row.key
  | [], _ => List.not_mem_nil
  | y :: rs, h => by
    simp only [removeFirstKey] at h
    split at h
    · cases h
    · rename_i hneq
      cases h' : removeFirstKey x rs with
      | some rs' => rw [h'] at h; cases h
      | none =>
        rw [List.map_cons, List.mem_cons]
        rintro (heq | hmem)
        · exact hneq ((Row.keyEq_iff_key_eq x y).mpr heq)
        · exact removeFirstKey_none x h' hmem

private theorem removeFirstKey_some {s : Schema D} (x : Row D s) :
    ∀ {rs rs' : List (Row D s)}, removeFirstKey x rs = some rs' →
      ((rs : Bag D s).map Row.key) = Row.key x ::ₘ ((rs' : Bag D s).map Row.key)
  | [], _, h => by cases h
  | y :: rs, rs', h => by
    simp only [removeFirstKey] at h
    split at h
    · rename_i heq
      cases h
      have hk := (Row.keyEq_iff_key_eq x y).mp heq
      simp only [Multiset.map_coe, List.map_cons, hk]
      rfl
    · cases h' : removeFirstKey x rs with
      | none => rw [h'] at h; cases h
      | some rs'' =>
        rw [h'] at h
        cases h
        have ih := removeFirstKey_some x h'
        change Row.key y ::ₘ ((rs : Bag D s).map Row.key) =
          Row.key x ::ₘ Row.key y ::ₘ ((rs'' : Bag D s).map Row.key)
        rw [ih, Multiset.cons_swap]

private theorem intersectAll_mem {s : Schema D} :
    ∀ (ls rs : List (Row D s)) {r : Row D s}, r ∈ intersectAll ls rs → r ∈ ls
  | [], _, _, h => by cases h
  | x :: xs, rs, r, h => by
    simp only [intersectAll] at h
    cases hrem : removeFirstKey x rs with
    | none =>
      rw [hrem] at h
      exact List.mem_cons_of_mem x (intersectAll_mem xs rs h)
    | some rs' =>
      rw [hrem] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (intersectAll_mem xs rs' h')

private theorem intersectAll_count {s : Schema D} (k : RowKey D s) :
    ∀ (ls rs : List (Row D s)),
      (((intersectAll ls rs : Bag D s).map Row.key).count k) =
        min (((ls : Bag D s).map Row.key).count k) (((rs : Bag D s).map Row.key).count k)
  | [], rs => by simp only [intersectAll, Multiset.coe_nil, Multiset.map_zero,
      Multiset.count_zero, Nat.zero_min]
  | x :: xs, rs => by
    simp only [intersectAll]
    cases hrem : removeFirstKey x rs with
    | none =>
      have hnot := removeFirstKey_none x hrem
      have ih := intersectAll_count k xs rs
      rw [ih]
      have hcons : (((x :: xs : List (Row D s)) : Bag D s).map Row.key) =
          Row.key x ::ₘ ((xs : Bag D s).map Row.key) := rfl
      rw [hcons, Multiset.count_cons]
      by_cases hkx : k = Row.key x
      · subst hkx
        have hzero : ((rs : Bag D s).map Row.key).count (Row.key x) = 0 :=
          Multiset.count_eq_zero.mpr (by simpa only [Multiset.map_coe, Multiset.mem_coe] using hnot)
        simp only [hzero, Nat.min_zero]
      · simp only [hkx, ↓reduceIte, add_zero]
    | some rs' =>
      have hsplit := removeFirstKey_some x hrem
      have ih := intersectAll_count k xs rs'
      have hconsL : (((x :: xs : List (Row D s)) : Bag D s).map Row.key) =
          Row.key x ::ₘ ((xs : Bag D s).map Row.key) := rfl
      have hconsO : (((x :: intersectAll xs rs' : List (Row D s)) : Bag D s).map Row.key) =
          Row.key x ::ₘ ((intersectAll xs rs' : Bag D s).map Row.key) := rfl
      rw [hconsO, hconsL, hsplit, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
      by_cases hkx : k = Row.key x
      · simp only [hkx, ↓reduceIte]
        omega
      · simp only [hkx, ↓reduceIte, add_zero]

/-- `intersectAll` produces a valid `INTERSECT ALL` representative. -/
theorem intersectAll_isIntersectRep {s : Schema D} (ls rs : List (Row D s)) :
    IsIntersectRep true (ls : Bag D s) (rs : Bag D s) (intersectAll ls rs : Bag D s) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
      (intersectAll_mem ls rs (Multiset.mem_coe.mp hr))))
  · intro k
    simpa only [↓reduceIte] using intersectAll_count k ls rs

private theorem exceptAll_mem {s : Schema D} :
    ∀ (ls rs : List (Row D s)) {r : Row D s}, r ∈ exceptAll ls rs → r ∈ ls
  | [], _, _, h => by cases h
  | x :: xs, rs, r, h => by
    simp only [exceptAll] at h
    cases hrem : removeFirstKey x rs with
    | some rs' =>
      rw [hrem] at h
      exact List.mem_cons_of_mem x (exceptAll_mem xs rs' h)
    | none =>
      rw [hrem] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (exceptAll_mem xs rs h')

private theorem exceptAll_count {s : Schema D} (k : RowKey D s) :
    ∀ (ls rs : List (Row D s)),
      (((exceptAll ls rs : Bag D s).map Row.key).count k) =
        (((ls : Bag D s).map Row.key).count k) - (((rs : Bag D s).map Row.key).count k)
  | [], rs => by simp only [exceptAll, Multiset.coe_nil, Multiset.map_zero,
      Multiset.count_zero, Nat.zero_sub]
  | x :: xs, rs => by
    simp only [exceptAll]
    have hconsL : (((x :: xs : List (Row D s)) : Bag D s).map Row.key) =
        Row.key x ::ₘ ((xs : Bag D s).map Row.key) := rfl
    cases hrem : removeFirstKey x rs with
    | some rs' =>
      have hsplit := removeFirstKey_some x hrem
      have ih := exceptAll_count k xs rs'
      rw [ih, hconsL, hsplit, Multiset.count_cons, Multiset.count_cons]
      by_cases hkx : k = Row.key x
      · simp only [hkx, ↓reduceIte]
        omega
      · simp only [hkx, ↓reduceIte, add_zero]
    | none =>
      have hnot := removeFirstKey_none x hrem
      have ih := exceptAll_count k xs rs
      have hconsO : (((x :: exceptAll xs rs : List (Row D s)) : Bag D s).map Row.key) =
          Row.key x ::ₘ ((exceptAll xs rs : Bag D s).map Row.key) := rfl
      rw [hconsO, hconsL, Multiset.count_cons, Multiset.count_cons, ih]
      by_cases hkx : k = Row.key x
      · subst hkx
        have hzero : ((rs : Bag D s).map Row.key).count (Row.key x) = 0 :=
          Multiset.count_eq_zero.mpr (by simpa only [Multiset.map_coe, Multiset.mem_coe] using hnot)
        simp only [hzero, ↓reduceIte, Nat.sub_zero]
      · simp only [hkx, ↓reduceIte, add_zero]

/-- `exceptAll` produces a valid `EXCEPT ALL` representative. -/
theorem exceptAll_isExceptRep {s : Schema D} (ls rs : List (Row D s)) :
    IsExceptRep true (ls : Bag D s) (rs : Bag D s) (exceptAll ls rs : Bag D s) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    exact Multiset.mem_coe.mpr (exceptAll_mem ls rs (Multiset.mem_coe.mp hr))
  · intro k
    simpa only [↓reduceIte] using exceptAll_count k ls rs

private theorem nodup_count_eq_ite {α : Type} [DecidableEq α] {m : Multiset α}
    (hnd : m.Nodup) (a : α) :
    m.count a = if a ∈ m then 1 else 0 := by
  by_cases ha : a ∈ m
  · simp only [ha, ↓reduceIte]
    have hle := Multiset.nodup_iff_count_le_one.mp hnd a
    have hpos := Multiset.count_pos.mpr ha
    omega
  · simp only [ha, ↓reduceIte]
    exact Multiset.count_eq_zero.mpr ha

/-- `dedupKey` after filtering by `rs.any (Row.keyEq x ·)` produces a valid
`INTERSECT DISTINCT` representative. -/
theorem intersectDistinct_isIntersectRep {s : Schema D} (ls rs : List (Row D s)) :
    IsIntersectRep false (ls : Bag D s) (rs : Bag D s)
      (dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)) : Bag D s) := by
  let flt := ls.filter fun x => rs.any (Row.keyEq x ·)
  obtain ⟨hsub, hnd, hcov⟩ := dedupKey_isDistinctRep flt
  refine ⟨?_, ?_⟩
  · intro r hr
    have hmem : r ∈ flt := Multiset.mem_coe.mp (hsub r hr)
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_of_mem_filter hmem)))
  · intro k
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nodup_count_eq_ite hnd k]
    have hiff : k ∈ ((dedupKey flt : Bag D s).map Row.key) ↔
        ((ls : Bag D s).map Row.key).count k > 0 ∧ ((rs : Bag D s).map Row.key).count k > 0 := by
      simp only [gt_iff_lt, Multiset.count_pos]
      constructor
      · intro hk
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
        have hmem : r ∈ flt := Multiset.mem_coe.mp (hsub r hr)
        obtain ⟨hrl, hrs⟩ := List.mem_filter.mp hmem
        have hrs' : Row.key r ∈ rs.map Row.key := (any_keyEq_right_iff_mem_map_key rs r).mp hrs
        exact ⟨Multiset.mem_map.mpr ⟨r, Multiset.mem_coe.mpr hrl, rfl⟩,
          by simpa only [Multiset.map_coe, Multiset.mem_coe] using hrs'⟩
      · rintro ⟨hl, hr⟩
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hl
        have hxl : x ∈ ls := Multiset.mem_coe.mp hx
        have hxr : Row.key x ∈ rs.map Row.key := by
          simpa only [Multiset.map_coe, Multiset.mem_coe] using hr
        have hflt : x ∈ flt := List.mem_filter.mpr ⟨hxl, (any_keyEq_right_iff_mem_map_key rs x).mpr hxr⟩
        exact hcov x (Multiset.mem_coe.mpr hflt)
    by_cases h : ((ls : Bag D s).map Row.key).count k > 0 ∧ ((rs : Bag D s).map Row.key).count k > 0
    · simp only [h.1, h.2, and_self, ↓reduceIte, hiff.mpr h]
    · simp only [h, ↓reduceIte, mt hiff.mp h]

/-- `dedupKey` after filtering by `!rs.any (Row.keyEq x ·)` produces a valid
`EXCEPT DISTINCT` representative. -/
theorem exceptDistinct_isExceptRep {s : Schema D} (ls rs : List (Row D s)) :
    IsExceptRep false (ls : Bag D s) (rs : Bag D s)
      (dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)) : Bag D s) := by
  let flt := ls.filter fun x => !rs.any (Row.keyEq x ·)
  obtain ⟨hsub, hnd, hcov⟩ := dedupKey_isDistinctRep flt
  refine ⟨?_, ?_⟩
  · intro r hr
    have hmem : r ∈ flt := Multiset.mem_coe.mp (hsub r hr)
    exact Multiset.mem_coe.mpr (List.mem_of_mem_filter hmem)
  · intro k
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nodup_count_eq_ite hnd k]
    have hiff : k ∈ ((dedupKey flt : Bag D s).map Row.key) ↔
        ((ls : Bag D s).map Row.key).count k > 0 ∧ ((rs : Bag D s).map Row.key).count k = 0 := by
      simp only [gt_iff_lt, Multiset.count_pos, Multiset.count_eq_zero]
      constructor
      · intro hk
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
        have hmem : r ∈ flt := Multiset.mem_coe.mp (hsub r hr)
        obtain ⟨hrl, hrs⟩ := List.mem_filter.mp hmem
        simp only [Bool.not_eq_true'] at hrs
        have hnotr : Row.key r ∉ rs.map Row.key := by
          intro h
          have := (any_keyEq_right_iff_mem_map_key rs r).mpr h
          rw [hrs] at this; cases this
        exact ⟨Multiset.mem_map.mpr ⟨r, Multiset.mem_coe.mpr hrl, rfl⟩,
          by simpa only [Multiset.map_coe, Multiset.mem_coe] using hnotr⟩
      · rintro ⟨hl, hr⟩
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hl
        have hxl : x ∈ ls := Multiset.mem_coe.mp hx
        have hnotr : Row.key x ∉ rs.map Row.key := by
          simpa only [Multiset.map_coe, Multiset.mem_coe] using hr
        have hfalse : rs.any (Row.keyEq x ·) = false := by
          cases h : rs.any (Row.keyEq x ·) with
          | false => rfl
          | true => exact absurd ((any_keyEq_right_iff_mem_map_key rs x).mp h) hnotr
        have hflt : x ∈ flt := List.mem_filter.mpr ⟨hxl, by simp only [hfalse, Bool.not_false]⟩
        exact hcov x (Multiset.mem_coe.mpr hflt)
    by_cases h : ((ls : Bag D s).map Row.key).count k > 0 ∧ ((rs : Bag D s).map Row.key).count k = 0
    · simp only [h.1, h.2, and_self, ↓reduceIte, hiff.mpr h]
    · simp only [h, ↓reduceIte, mt hiff.mp h]

/-! ## Agreement between `exec` and `eval` -/

private theorem except_bind_mem_outcomes_bind {α β : Type} {x : Except Unit α} {ox : Outcomes α}
    {f : α → Except Unit β} {F : α → Outcomes β}
    (hx : x ∈ ox) (hf : ∀ a, f a ∈ F a) :
    (x >>= f) ∈ Outcomes.bind ox F := by
  cases x with
  | error u =>
    cases u
    exact Or.inl ⟨rfl, hx⟩
  | ok a =>
    exact Or.inr ⟨a, hx, hf a⟩

private theorem except_both_mem_outcomes_both {α β γ : Type}
    {rx : Except Unit α} {ox : Outcomes α} {ry : Except Unit β} {oy : Outcomes β}
    {g : α → β → Except Unit γ} {G : α → β → Outcomes γ}
    (hx : rx ∈ ox) (hy : ry ∈ oy) (hg : ∀ a b, g a b ∈ G a b) :
    (do let a ← rx; let b ← ry; g a b) ∈ Outcomes.both ox oy G := by
  cases rx with
  | error u =>
    cases u
    exact ⟨.error (), hx, ry, hy, rfl⟩
  | ok a =>
    cases ry with
    | error u =>
      cases u
      exact ⟨.ok a, hx, .error (), hy, rfl⟩
    | ok b =>
      exact ⟨.ok a, hx, .ok b, hy, hg a b⟩

/-- Reading the result of a bind is reading the result of its continuation. -/
private theorem except_map_bind {α β γ : Type} (x : Except Unit α) (k : α → Except Unit β)
    (f : β → γ) : (x >>= k).map f = x >>= fun a => (k a).map f := by
  cases x <;> rfl

/-- Agreement between an `exec` outcome (which may exhaust fuel or hit an
uninterpreted opaque operator) and an `eval` outcome set: `.ok a` is in `ox`
(after mapping `a` by `f`), `.error .sql` means `.error () ∈ ox`, and
`.error .outOfFuel` / `.error .opaqueOp` are vacuously sound. -/
def ExecMem {α β : Type} (f : α → β) (r : Except ExecErr α) (ox : Outcomes β) : Prop :=
  match r with
  | .ok a => .ok (f a) ∈ ox
  | .error .sql => .error () ∈ ox
  | .error .outOfFuel => True
  | .error .opaqueOp => True

private theorem execMem_pure {α β : Type} {f : α → β} {a : α} {ox : Outcomes β}
    (h : .ok (f a) ∈ ox) : ExecMem f (pure a) ox := h

private theorem execMem_ofSql {α β : Type} {f : α → β} {x : Except Unit α} {ox : Outcomes β}
    (h : x.map f ∈ ox) : ExecMem f (ExecErr.ofSql x) ox := by
  cases x with
  | error u => cases u; exact h
  | ok a => exact h

private theorem execMem_mono {α β : Type} {f : α → β} {r : Except ExecErr α}
    {ox oy : Outcomes β} (h : ExecMem f r ox) (hsub : ox ⊆ oy) : ExecMem f r oy := by
  cases r with
  | ok a => exact hsub h
  | error e => cases e with
    | sql => exact hsub h
    | outOfFuel | opaqueOp => trivial

private theorem execMem_overLists {α β γ : Type} {x : Except ExecErr α} {r : α → β}
    {xs : List γ} {F : List γ → Outcomes β} (h : ExecMem r x (F xs)) :
    ExecMem r x (overLists (xs : Multiset γ) F) :=
  execMem_mono h fun _ hy => ⟨xs, rfl, hy⟩

private theorem execMem_bind {α α' β β' : Type} {x : Except ExecErr α} {rx : α → α'}
    {ox : Outcomes α'} {k : α → Except ExecErr β} {ry : β → β'} {F : α' → Outcomes β'}
    (hx : ExecMem rx x ox) (hk : ∀ a, ExecMem ry (k a) (F (rx a))) :
    ExecMem ry (x >>= k) (ox.bind F) := by
  cases x with
  | error e =>
    cases e with
    | sql => exact Or.inl ⟨rfl, hx⟩
    | outOfFuel | opaqueOp => trivial
  | ok a =>
    have hka := hk a
    show ExecMem ry (k a) (ox.bind F)
    cases h : k a with
    | error e =>
      rw [h] at hka
      cases e with
      | sql => exact Or.inr ⟨rx a, hx, hka⟩
      | outOfFuel | opaqueOp => trivial
    | ok b =>
      rw [h] at hka
      exact Or.inr ⟨rx a, hx, hka⟩

private theorem execMem_both {α α' β β' γ γ' : Type} {x : Except ExecErr α} {y : Except ExecErr β}
    {rx : α → α'} {ry : β → β'} {rz : γ → γ'} {ox : Outcomes α'} {oy : Outcomes β'}
    {k : α → β → Except ExecErr γ} {G : α' → β' → Outcomes γ'}
    (hx : ExecMem rx x ox) (hy : ExecMem ry y oy) (hoy : oy.Nonempty)
    (hk : ∀ a b, ExecMem rz (k a b) (G (rx a) (ry b))) :
    ExecMem rz (x >>= fun a => y >>= fun b => k a b) (Outcomes.both ox oy G) := by
  cases x with
  | error e =>
    cases e with
    | sql =>
      obtain ⟨r, hr⟩ := hoy
      exact ⟨.error (), hx, r, hr, rfl⟩
    | outOfFuel | opaqueOp => trivial
  | ok a =>
    cases y with
    | error e =>
      cases e with
      | sql => exact ⟨.ok (rx a), hx, .error (), hy, rfl⟩
      | outOfFuel | opaqueOp => trivial
    | ok b =>
      have hkab := hk a b
      show ExecMem rz (k a b) (Outcomes.both ox oy G)
      cases h : k a b with
      | error e =>
        rw [h] at hkab
        cases e with
        | sql => exact ⟨.ok (rx a), hx, .ok (ry b), hy, hkab⟩
        | outOfFuel | opaqueOp => trivial
      | ok c =>
        rw [h] at hkab
        exact ⟨.ok (rx a), hx, .ok (ry b), hy, hkab⟩

private theorem execMem_map {α β γ : Type} {x : Except ExecErr α} {rx : α → β} {ox : Outcomes β}
    {g : α → γ} {G : β → γ} (hx : ExecMem rx x ox) (hg : ∀ a, g a = G (rx a)) :
    ExecMem id (x >>= fun a => pure (g a)) (ox.map G) := by
  cases x with
  | error e =>
    cases e with
    | sql => exact ⟨.error (), hx, rfl⟩
    | outOfFuel | opaqueOp => trivial
  | ok a =>
    exact ⟨.ok (rx a), hx, by simp only [Except.map, hg a, id]⟩

private theorem execMem_mapM {α β β' : Type} (f : α → Except ExecErr β) (rb : β → β')
    (F : α → Outcomes β') (hf : ∀ x, ExecMem rb (f x) (F x)) (hne : ∀ x, (F x).Nonempty) :
    ∀ xs : List α, ExecMem (List.map rb) (xs.mapM f) (evalListMap xs F)
  | [] => rfl
  | x :: xs => by
    have hrec := execMem_mapM f rb F hf hne xs
    have hne_xs : (evalListMap xs F).Nonempty := evalListMap_nonempty hne xs
    rw [List.mapM_cons]
    have hfx := hf x
    cases h1 : f x with
    | error e =>
      rw [h1] at hfx
      cases e with
      | sql =>
        obtain ⟨rys, hrys⟩ := hne_xs
        exact ⟨.error (), hfx, rys, hrys, rfl⟩
      | outOfFuel | opaqueOp => trivial
    | ok y =>
      rw [h1] at hfx
      cases h2 : xs.mapM f with
      | error e =>
        rw [h2] at hrec
        cases e with
        | sql => exact ⟨.ok (rb y), hfx, .error (), hrec, rfl⟩
        | outOfFuel | opaqueOp => trivial
      | ok ys =>
        rw [h2] at hrec
        exact ⟨.ok (rb y), hfx, .ok (ys.map rb), hrec, rfl⟩

private theorem execMem_mapM_id {α β : Type} (f : α → Except ExecErr β)
    (F : α → Outcomes β) (hf : ∀ x, ExecMem id (f x) (F x)) (hne : ∀ x, (F x).Nonempty)
    (xs : List α) : ExecMem id (xs.mapM f) (evalListMap xs F) := by
  have hm := execMem_mapM f id F hf hne xs
  cases h : xs.mapM f with
  | error e =>
    rw [h] at hm
    cases e with
    | sql => exact hm
    | outOfFuel | opaqueOp => trivial
  | ok ys =>
    rw [h] at hm
    simpa only [ExecMem, List.map_id, id] using hm

private theorem execMem_filterMapM {α : Type} (p : α → Except ExecErr (Option Bool))
    (P : α → Outcomes (Option Bool)) (hp : ∀ x, ExecMem id (p x) (P x))
    (hne : ∀ x, (P x).Nonempty) :
    ∀ xs : List α,
      ExecMem id
        (xs.filterMapM (fun x => do let v ← p x; pure (if v = some true then some x else none)))
        (evalListFilter xs P)
  | [] => by
    rw [List.filterMapM_nil]
    rfl
  | x :: xs => by
    have hrec := execMem_filterMapM p P hp hne xs
    have hne_xs : (evalListFilter xs P).Nonempty := by
      clear hrec
      induction xs with
      | nil => exact ⟨.ok [], rfl⟩
      | cons y ys ih =>
        obtain ⟨ry, hry⟩ := hne y
        obtain ⟨rys, hrys⟩ := ih
        cases ry with
        | error u => cases u; exact ⟨.error (), .error (), hry, rys, hrys, rfl⟩
        | ok vy =>
          cases rys with
          | error u => cases u; exact ⟨.error (), .ok vy, hry, .error (), hrys, rfl⟩
          | ok vys =>
            exact ⟨.ok (if vy = some true then y :: vys else vys), .ok vy, hry, .ok vys, hrys, rfl⟩
    have hpx := hp x
    rw [List.filterMapM_cons]
    cases h1 : p x with
    | error e =>
      rw [h1] at hpx
      cases e with
      | sql =>
        obtain ⟨rys, hrys⟩ := hne_xs
        exact ⟨.error (), hpx, rys, hrys, rfl⟩
      | outOfFuel | opaqueOp => trivial
    | ok v =>
      rw [h1] at hpx
      cases h2 : xs.filterMapM (fun a => do
          let w ← p a; pure (if w = some true then some a else none)) with
      | error e =>
        rw [h2] at hrec
        cases e with
        | sql =>
          cases v with
          | none => exact ⟨.ok none, hpx, .error (), hrec, rfl⟩
          | some b =>
            cases b with
            | false => exact ⟨.ok (some false), hpx, .error (), hrec, rfl⟩
            | true => exact ⟨.ok (some true), hpx, .error (), hrec, rfl⟩
        | outOfFuel | opaqueOp =>
          cases v with
          | none => trivial
          | some b => cases b <;> trivial
      | ok ys =>
        rw [h2] at hrec
        cases v with
        | none => exact ⟨.ok none, hpx, .ok ys, hrec, rfl⟩
        | some b =>
          cases b with
          | false => exact ⟨.ok (some false), hpx, .ok ys, hrec, rfl⟩
          | true => exact ⟨.ok (some true), hpx, .ok ys, hrec, rfl⟩

/-- `exec` filters a row list as `evalBagFilter` filters its bag, given a predicate
`p` whose result on each row is an outcome of `P`. This is the step of `filter`
and of a `join` condition. -/
private theorem exec_filter_mem {α : Type} (p : α → Except ExecErr (Option (D.Val D.boolTy)))
    (P : α → Outcomes (Option (D.Val D.boolTy))) (hp : ∀ x, ExecMem id (p x) (P x))
    (hne : ∀ x, (P x).Nonempty) (xs : List α) :
    ExecMem Multiset.ofList
      (xs.filterMapM fun x => do
        let v ← p x
        pure (if truthOf v = some true then some x else none))
      (evalBagFilter (xs : Multiset α) fun x => (P x).map truthOf) := by
  have hfm := execMem_filterMapM (fun x => do pure (truthOf (← p x)))
    (fun x => (P x).map truthOf)
    (fun x => execMem_map (hp x) (fun _ => rfl))
    (fun x => let ⟨r, hr⟩ := hne x; ⟨r.map truthOf, r, hr, rfl⟩)
    xs
  have heq : (xs.filterMapM fun x => do
      let v ← (do pure (truthOf (← p x)))
      pure (if v = some true then some x else none)) =
    (xs.filterMapM fun x => do
      let v ← p x
      pure (if truthOf v = some true then some x else none)) := by
    apply congrArg (xs.filterMapM ·)
    funext x
    cases p x <;> rfl
  rw [heq] at hfm
  cases h : xs.filterMapM (fun x => do
      let v ← p x; pure (if truthOf v = some true then some x else none)) with
  | error e =>
    rw [h] at hfm
    cases e with
    | sql => exact ⟨xs, rfl, .error (), hfm, rfl⟩
    | outOfFuel | opaqueOp => trivial
  | ok ys =>
    rw [h] at hfm
    exact ⟨xs, rfl, .ok ys, hfm, rfl⟩

private theorem product_map_append {a b : Schema D} (ls : List (Row D a)) (rs : List (Row D b)) :
    (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) =
      ((ls.flatMap fun x => rs.map fun y => Row.append x y) : Bag D (a ++ b)) := by
  have hprod : ((ls : Bag D a).product (rs : Bag D b)) =
      ((ls.flatMap fun x => rs.map fun y => (x, y)) : Multiset (Row D a × Row D b)) := by
    change (ls : Bag D a) ×ˢ (rs : Bag D b) = _
    rw [Multiset.coe_product]
    rfl
  rw [hprod, Multiset.map_coe]
  clear hprod
  congr 1
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map, ih]
    rfl

private theorem list_mapM_mem_evalListMap {α β : Type} (f : α → Except Unit β)
    (F : α → Outcomes β) (hf : ∀ x, f x ∈ F x) :
    ∀ xs : List α, xs.mapM f ∈ evalListMap xs F
  | [] => rfl
  | x :: xs => by
    have hrec := list_mapM_mem_evalListMap f F hf xs
    rw [List.mapM_cons]
    have hfx := hf x
    cases h1 : f x with
    | error u =>
      cases u; rw [h1] at hfx
      exact ⟨.error (), hfx, xs.mapM f, hrec, rfl⟩
    | ok y =>
      rw [h1] at hfx
      cases h2 : xs.mapM f with
      | error u =>
        cases u; rw [h2] at hrec
        exact ⟨.ok y, hfx, .error (), hrec, rfl⟩
      | ok ys =>
        rw [h2] at hrec
        exact ⟨.ok y, hfx, .ok ys, hrec, rfl⟩

/-- `exec` joins one left row at a time as `evalPerLeftRow` does, given a right
side and a condition whose results on each row are outcomes of their `eval`
counterparts. This is the step of every `join` kind but `inner`, `left` and
`full`, and of `depJoin`. -/
private theorem execPerLeftRow_mem {a b : Schema D} (k : DepKind) (ls : List (Row D a))
    (right : Row D a → Except ExecErr (List (Row D b))) (Right : Row D a → Outcomes (Bag D b))
    (hr : ∀ x, ExecMem Multiset.ofList (right x) (Right x))
    (hrne : ∀ x, (Right x).Nonempty)
    (p : Row D a → Row D b → Except ExecErr (Option Bool))
    (P : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, ExecMem id (p x y) (P x y))
    (hpne : ∀ x y, (P x y).Nonempty) :
    ExecMem Multiset.ofList (execPerLeftRow k ls right p)
      (evalPerLeftRow k (ls : Bag D a) Right P) := by
  let g : Row D a → Except ExecErr (List (Row D (k.toJoin.out D a b))) := fun x => do
    let rs ← right x
    let ms ← rs.mapM fun y => do pure (y, ← p x y)
    ExecErr.ofSql (k.joinRows x ms)
  let G : Row D a → Outcomes (Bag D (k.toJoin.out D a b)) := fun x =>
    (Right x).bind fun br => overLists br fun ys =>
      (evalListMap ys fun y => (P x y).map ((y, ·))).bind fun ms =>
        Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList)
  have hg : ∀ x, ExecMem Multiset.ofList (g x) (G x) := by
    intro x
    refine execMem_bind (hr x) fun rs => execMem_overLists ?_
    refine execMem_bind
      (execMem_mapM_id (fun y => do pure (y, ← p x y)) (fun y => (P x y).map ((y, ·)))
        (fun y => execMem_map (hp x y) (fun _ => rfl))
        (fun y => let ⟨r, hr⟩ := hpne x y; ⟨r.map ((y, ·)), r, hr, rfl⟩) rs)
      fun ms => execMem_ofSql rfl
  have hgne : ∀ x, (G x).Nonempty := by
    intro x
    obtain ⟨r, hr⟩ := hrne x
    cases r with
    | error u => cases u; exact ⟨.error (), Or.inl ⟨rfl, hr⟩⟩
    | ok br =>
      obtain ⟨ys, hys⟩ := Quotient.exists_rep br
      have hlm : (evalListMap ys fun y => (P x y).map ((y, ·))).Nonempty :=
        evalListMap_nonempty (f := fun y => (P x y).map ((y, ·)))
          (fun y => by obtain ⟨ry, hry⟩ := hpne x y; exact ⟨ry.map ((y, ·)), ry, hry, rfl⟩) ys
      obtain ⟨rms, hrms⟩ := hlm
      cases rms with
      | error u => cases u; exact ⟨.error (), Or.inr ⟨br, hr, ys, hys, Or.inl ⟨rfl, hrms⟩⟩⟩
      | ok ms => exact ⟨_, Or.inr ⟨br, hr, ys, hys, Or.inr ⟨ms, hrms, rfl⟩⟩⟩
  have hall := execMem_mapM g Multiset.ofList G hg hgne ls
  simp only [execPerLeftRow, evalPerLeftRow, evalBagMap_ofList]
  cases h : ls.mapM g with
  | error e =>
    rw [h] at hall
    cases e with
    | sql => exact ⟨.error (), ⟨.error (), hall, rfl⟩, rfl⟩
    | outOfFuel | opaqueOp => trivial
  | ok outs =>
    rw [h] at hall
    refine ⟨.ok (Multiset.ofList (outs.map Multiset.ofList)), ⟨.ok (outs.map Multiset.ofList), hall, rfl⟩, ?_⟩
    show Except.ok (Multiset.ofList outs.flatten) =
      Except.ok (Multiset.join (Multiset.ofList (outs.map Multiset.ofList)))
    rw [Multiset.coe_join]

private theorem execRecLoop_mem (all : Bool) {s : Schema D}
    (step : List (Row D s) → Except ExecErr (List (Row D s)))
    (Step : Bag D s → Outcomes (Bag D s))
    (hstep : ∀ w, ExecMem Multiset.ofList (step w) (Step (w : Bag D s))) :
    ∀ (fuel : Nat) (acc work : List (Row D s)),
      ExecMem Multiset.ofList (execRecLoop all step fuel acc work)
        (evalRecSteps all Step fuel (acc : Bag D s) (work : Bag D s))
  | 0, acc, [] => by
    simp only [execRecLoop, List.isEmpty_nil, ↓reduceIte, evalRecSteps, Multiset.coe_nil]
    rfl
  | 0, acc, _ :: _ => by
    simp only [execRecLoop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ExecMem]
  | fuel + 1, acc, [] => by
    simp only [execRecLoop, List.isEmpty_nil, ↓reduceIte, evalRecSteps, Multiset.coe_nil]
    rfl
  | fuel + 1, acc, r :: rs => by
    have hne : ((r :: rs : List (Row D s)) : Bag D s) ≠ 0 := by simp
    simp only [execRecLoop, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, evalRecSteps, hne]
    refine execMem_bind (hstep (r :: rs)) fun next => ?_
    cases all with
    | true =>
      simp only [↓reduceIte]
      have ih := execRecLoop_mem true step Step hstep fuel (acc ++ next) next
      simpa only [Multiset.coe_add] using ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let fresh := dedupKey (next.filter fun x => !acc.any (Row.keyEq x ·))
      have hfresh : .ok (fresh : Bag D s) ∈ exceptOutcomes false (next : Bag D s) (acc : Bag D s) :=
        ⟨(fresh : Bag D s), exceptDistinct_isExceptRep next acc, rfl⟩
      have ih := execRecLoop_mem false step Step hstep fuel (acc ++ fresh) fresh
      have ih' : ExecMem Multiset.ofList (execRecLoop false step fuel (acc ++ fresh) fresh)
          (evalRecSteps false Step fuel ((acc : Bag D s) + (fresh : Bag D s)) (fresh : Bag D s)) := by
        simpa only [Multiset.coe_add] using ih
      exact execMem_mono ih' fun x hx => Or.inr ⟨(fresh : Bag D s), hfresh, hx⟩

/-! ## Row ordering, agreement, and totality

Expressions hold subqueries (`scalar`, `quant`), so expression agreement and plan
agreement are one mutual induction, and plan agreement needs a lawful dialect for
`limit`'s ordering. So `evalE` is total only for a lawful dialect: with a `cmp`
that answers `.gt` both ways, no list of two rows is sorted, a `limit` over two
rows has no outcome, and neither has a `scalar` subquery over that `limit`. -/

section QueryOrder

variable [LawfulDialect D]

/-- `SortKey.cmpVal` is oriented: swapping arguments swaps the ordering. -/
theorem SortKey.cmpVal_swap {s : Schema D} (k : SortKey s)
    (x y : Option (D.Val k.ty)) : (k.cmpVal x y).swap = k.cmpVal y x := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => simp only [SortKey.cmpVal]; cases k.nullsFirst <;> rfl
  | some _ =>
    cases y with
    | none => simp only [SortKey.cmpVal]; cases k.nullsFirst <;> rfl
    | some _ =>
      simp only [SortKey.cmpVal]
      cases k.desc with
      | false => exact LawfulDialect.cmp_swap k.ty _ _
      | true => exact LawfulDialect.cmp_swap k.ty _ _

/-- `SortKey.cmpVal` is transitive on `≤ := (· ≠ .gt)`. -/
theorem SortKey.cmpVal_le_trans {s : Schema D} (k : SortKey s)
    (x y z : Option (D.Val k.ty)) (hxy : k.cmpVal x y ≠ .gt) (hyz : k.cmpVal y z ≠ .gt) :
    k.cmpVal x z ≠ .gt := by
  cases x with
  | none =>
    cases y with
    | none => exact hyz
    | some _ =>
      cases z with
      | none => intro h; cases h
      | some _ => exact hxy
  | some x =>
    cases y with
    | none =>
      cases z with
      | none => exact hxy
      | some _ =>
        simp only [SortKey.cmpVal] at hxy hyz
        cases hnf : k.nullsFirst <;> simp only [hnf, ↓reduceIte] at hxy hyz
        · exact absurd rfl hyz
        · exact absurd rfl hxy
    | some y =>
      cases z with
      | none => exact hyz
      | some z =>
        simp only [SortKey.cmpVal] at hxy hyz ⊢
        cases hd : k.desc <;> simp only [hd, ↓reduceIte] at hxy hyz ⊢
        · exact LawfulDialect.cmp_le_trans k.ty x y z hxy hyz
        · exact LawfulDialect.cmp_le_trans k.ty z y x hyz hxy

/-- Lexicographic composition (`Ordering.then`) of two oriented, `≤`-transitive
comparators is `≤`-transitive. -/
private theorem then_le_trans {α : Type} {c₁ c₂ : α → α → Ordering}
    (hswap₁ : ∀ x y, (c₁ x y).swap = c₁ y x)
    (htrans₁ : ∀ x y z, c₁ x y ≠ .gt → c₁ y z ≠ .gt → c₁ x z ≠ .gt)
    (htrans₂ : ∀ x y z, c₂ x y ≠ .gt → c₂ y z ≠ .gt → c₂ x z ≠ .gt)
    {x y z : α}
    (hxy : (c₁ x y).then (c₂ x y) ≠ .gt) (hyz : (c₁ y z).then (c₂ y z) ≠ .gt) :
    (c₁ x z).then (c₂ x z) ≠ .gt := by
  have h1le : c₁ x y ≠ .gt := fun h => hxy (by rw [h]; rfl)
  have h2le : c₁ y z ≠ .gt := fun h => hyz (by rw [h]; rfl)
  have h3le : c₁ x z ≠ .gt := htrans₁ x y z h1le h2le
  cases h1 : c₁ x y <;> cases h2 : c₁ y z
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hzy : c₁ z y = .gt := by rw [← hswap₁, h2]; rfl
      exact absurd hzy (htrans₁ z x y (by rw [hzx]; decide) h1le)
    · exact absurd h3 h3le
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hyx : c₁ y x = .gt := by rw [← hswap₁, h1]; rfl
      exact absurd hyx (htrans₁ y z x h2le (by rw [hzx]; decide))
    · exact absurd h3 h3le
  · exact absurd h2 h2le
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hzy : c₁ z y = .gt := by rw [← hswap₁, h2]; rfl
      exact absurd hzy (htrans₁ z x y (by rw [hzx]; decide) h1le)
    · exact absurd h3 h3le
  · cases h3 : c₁ x z
    · intro h; cases h
    · rw [h1] at hxy; rw [h2] at hyz
      exact htrans₂ x y z hxy hyz
    · exact absurd h3 h3le
  · exact absurd h2 h2le
  · exact absurd h1 h1le
  · exact absurd h1 h1le
  · exact absurd h1 h1le

/-- `cmpRows` is oriented: swapping arguments swaps the ordering. -/
theorem cmpRows_swap {s : Schema D} : ∀ (keys : List (SortKey s)) (x y : Row D s),
    (cmpRows keys x y).swap = cmpRows keys y x
  | [], _, _ => rfl
  | k :: ks, x, y => by
    simp only [cmpRows, Ordering.swap_then, SortKey.cmpVal_swap, cmpRows_swap ks]

/-- `cmpRows` is transitive on `≤ := (· ≠ .gt)`. -/
theorem cmpRows_le_trans {s : Schema D} : ∀ (keys : List (SortKey s)) (x y z : Row D s),
    cmpRows keys x y ≠ .gt → cmpRows keys y z ≠ .gt → cmpRows keys x z ≠ .gt
  | [], _, _, _, _, _ => by intro h; cases h
  | k :: ks, _, _, _, hxy, hyz => by
    simp only [cmpRows] at hxy hyz ⊢
    exact then_le_trans
      (fun a b => k.cmpVal_swap (a.get k.col) (b.get k.col))
      (fun a b c => k.cmpVal_le_trans (a.get k.col) (b.get k.col) (c.get k.col))
      (cmpRows_le_trans ks)
      hxy hyz

/-- `cmpRows` is total on `≤ := (· ≠ .gt)`. -/
theorem cmpRows_le_total {s : Schema D} (keys : List (SortKey s)) (x y : Row D s) :
    ((cmpRows keys x y != .gt) || (cmpRows keys y x != .gt)) = true := by
  have hswap := cmpRows_swap keys x y
  cases h : cmpRows keys x y with
  | lt => rfl
  | eq => rfl
  | gt =>
    rw [h] at hswap
    rw [← hswap]
    rfl

omit [LawfulDialect D] in
private theorem exec_outerJoin_mem {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (rs : List (Row D b))
    (p : Row D a → Row D b → Except ExecErr (Option (D.Val D.boolTy)))
    (P : Row D a → Row D b → Outcomes (Option (D.Val D.boolTy)))
    (hp : ∀ x y, ExecMem id (p x y) (P x y))
    (hpne : ∀ x y, (P x y).Nonempty) :
    ExecMem Multiset.ofList
      ((ls.mapM fun x => rs.mapM fun y => do
          let v ← p x y
          pure (truthOf v == some true)) >>= fun grid =>
        pure (outerJoinRows includeRight ls rs grid))
      (evalOuterJoin includeRight (ls : Bag D a) (rs : Bag D b)
        (fun x y => (P x y).map truthOf)) := by
  rw [evalOuterJoin_ofList]
  have hgrid : ExecMem id
      (ls.mapM fun x => rs.mapM fun y => do
        let v ← p x y
        pure (truthOf v == some true))
      (evalPairMatrix ls rs (fun x y => (P x y).map truthOf)) := by
    have hne_row : ∀ x, (evalListMap rs fun y => ((P x y).map truthOf).map (· == some true)).Nonempty := by
      intro x
      induction rs with
      | nil => exact ⟨.ok [], rfl⟩
      | cons y ys ih =>
        obtain ⟨ry, hry⟩ := hpne x y
        obtain ⟨rys, hrys⟩ := ih
        cases ry with
        | error u =>
          cases u
          exact ⟨.error (), .error (), ⟨.error (), ⟨.error (), hry, rfl⟩, rfl⟩, rys, hrys, rfl⟩
        | ok vy =>
          cases rys with
          | error u =>
            cases u
            exact ⟨.error (), .ok (truthOf vy == some true),
              ⟨.ok (truthOf vy), ⟨.ok vy, hry, rfl⟩, rfl⟩, .error (), hrys, rfl⟩
          | ok vys =>
            exact ⟨.ok ((truthOf vy == some true) :: vys), .ok (truthOf vy == some true),
              ⟨.ok (truthOf vy), ⟨.ok vy, hry, rfl⟩, rfl⟩, .ok vys, hrys, rfl⟩
    exact execMem_mapM_id
      (fun x => rs.mapM fun y => do let v ← p x y; pure (truthOf v == some true))
      (fun x => evalListMap rs fun y => ((P x y).map truthOf).map (· == some true))
      (fun x =>
        execMem_mapM_id
          (fun y => do let v ← p x y; pure (truthOf v == some true))
          (fun y => ((P x y).map truthOf).map (· == some true))
          (fun y => by
            have hpy := hp x y
            cases h : p x y with
            | error e =>
              rw [h] at hpy
              cases e with
              | sql => exact ⟨.error (), ⟨.error (), hpy, rfl⟩, rfl⟩
              | outOfFuel | opaqueOp => trivial
            | ok vy =>
              rw [h] at hpy
              exact ⟨.ok (truthOf vy), ⟨.ok vy, hpy, rfl⟩, rfl⟩)
          (fun y => let ⟨r, hr⟩ := hpne x y; ⟨(r.map truthOf).map (· == some true), r.map truthOf, ⟨r, hr, rfl⟩, rfl⟩)
          rs)
      hne_row ls
  cases h : ls.mapM (fun x => rs.mapM fun y => do let v ← p x y; pure (truthOf v == some true)) with
  | error e =>
    rw [h] at hgrid
    cases e with
    | sql => exact ⟨.error (), hgrid, rfl⟩
    | outOfFuel | opaqueOp => trivial
  | ok grid =>
    rw [h] at hgrid
    exact ⟨.ok grid, hgrid, rfl⟩

private def dedupKeyByFrom {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : List (Row D s) → List (Row D s)
  | [] => []
  | r :: rs =>
    if seen.any (Row.keyEq · (f r)) then dedupKeyByFrom f seen rs
    else r :: dedupKeyByFrom f (f r :: seen) rs

omit [LawfulDialect D] in
private theorem dedupKeyByFrom_sublist {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : ∀ xs : List (Row D s), (dedupKeyByFrom f seen xs).Sublist xs
  | [] => .slnil
  | r :: rs => by
    simp only [dedupKeyByFrom]
    split
    · exact List.Sublist.cons r (dedupKeyByFrom_sublist f seen rs)
    · exact List.Sublist.cons_cons r (dedupKeyByFrom_sublist f (f r :: seen) rs)

omit [LawfulDialect D] in
private theorem map_dedupKeyByFrom {s t : Schema D} (f : Row D s → Row D t)
    (seen : List (Row D t)) : ∀ xs : List (Row D s),
    (dedupKeyByFrom f seen xs).map f = dedupKeyFrom seen (xs.map f)
  | [] => rfl
  | r :: rs => by
    simp only [dedupKeyByFrom, List.map_cons, dedupKeyFrom]
    split
    · exact map_dedupKeyByFrom f seen rs
    · simp only [List.map_cons, map_dedupKeyByFrom f (f r :: seen) rs]

omit [LawfulDialect D] in
private theorem aggFilter_coe {s : Schema D} (f : Option (Col s D.boolTy))
    (rows : List (Row D s)) :
    (aggFilter f rows : Bag D s) = aggFilterBag f (rows : Bag D s) := by
  cases f with
  | none => rfl
  | some c =>
    simp only [aggFilter, aggFilterBag, Multiset.filter_coe, Bool.decide_eq_true]

private theorem execAggCall_mem_evalAggCall (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (rows : List (Row D s)) :
    execAggCall env c rows ∈ evalAggCall env c (rows : Bag D s) := by
  let filt := aggFilter c.filter rows
  let le : Row D s → Row D s → Bool := fun x y => cmpRows c.order x y != .gt
  let sorted := filt.mergeSort le
  have hperm : sorted.Perm filt := List.mergeSort_perm filt le
  have hpw : sorted.Pairwise (fun x y => cmpRows c.order x y ≠ .gt) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c' hab hbc => by
        simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
        exact cmpRows_le_trans c.order a b c' hab hbc)
      (fun a b => cmpRows_le_total c.order a b)
      filt
    exact h.imp fun hxy => by
      simp only [le, bne_iff_ne, ne_eq] at hxy
      exact hxy
  have hfilt : (filt : Bag D s) = aggFilterBag c.filter (rows : Bag D s) :=
    aggFilter_coe c.filter rows
  refine ⟨if c.distinct then dedupKey (sorted.map (·.select c.argCols))
          else sorted.map (·.select c.argCols), ?_, rfl⟩
  simp only [aggArgLists]
  cases hd : c.distinct with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    refine ⟨sorted, ?_, hpw, rfl⟩
    rw [← hfilt]
    exact Multiset.coe_eq_coe.mpr hperm
  | true =>
    simp only [↓reduceIte, Set.mem_ofPred_eq]
    let l := dedupKeyByFrom (·.select c.argCols) [] sorted
    have hsub : l.Sublist sorted := dedupKeyByFrom_sublist (·.select c.argCols) [] sorted
    have hmap : l.map (·.select c.argCols) = dedupKey (sorted.map (·.select c.argCols)) :=
      map_dedupKeyByFrom (·.select c.argCols) [] sorted
    refine ⟨l, ?_, hpw.sublist hsub, ?_, hmap.symm⟩
    · intro row hrow
      rw [← hfilt]
      exact Multiset.mem_coe.mpr (hperm.subset (hsub.subset hrow))
    · rw [hmap, ← hfilt, ← Multiset.coe_eq_coe.mpr hperm]
      simpa only [Multiset.map_coe] using dedupKey_isDistinctRep (sorted.map (·.select c.argCols))

private theorem execAggCalls_mem_evalAggCalls (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (rows : List (Row D s)) →
    execAggCalls env aggs rows ∈ evalAggCalls env aggs (rows : Bag D s)
  | _, .nil, _ => rfl
  | _, .cons c cs, rows => by
    simp only [execAggCalls, evalAggCalls]
    exact except_both_mem_outcomes_both
      (execAggCall_mem_evalAggCall env c rows)
      (execAggCalls_mem_evalAggCalls env cs rows)
      (fun _ _ => rfl)

private theorem execGroupKeys_mem_evalGroupKeys (env : D.Env) {s ks as : Schema D}
    (cols : Cols s ks) (aggs : AggCalls D s as) (rows : List (Row D s)) :
    (execGroupKeys env cols aggs rows).map Multiset.ofList ∈
      evalGroupKeys env cols aggs (rows : Bag D s) := by
  simp only [execGroupKeys, evalGroupKeys]
  let reps := dedupKey (rows.map fun r => r.select cols)
  have hreps : .ok (reps : Bag D ks) ∈ distinctOutcomes ((rows : Bag D s).map (·.select cols)) := by
    refine ⟨(reps : Bag D ks), ?_, rfl⟩
    simpa only [Multiset.map_coe] using dedupKey_isDistinctRep (rows.map fun r => r.select cols)
  refine Or.inr ⟨(reps : Bag D ks), hreps, ?_⟩
  refine ⟨reps, rfl, ?_⟩
  refine ⟨_, list_mapM_mem_evalListMap _ _ (fun kv => ?_) reps, rfl⟩
  have hgrp : ((rows.filter fun r => Row.key (r.select cols) == Row.key kv) : Bag D s) =
      (rows : Bag D s).filter fun r => Row.key (r.select cols) == Row.key kv := by
    simp only [Multiset.filter_coe, Bool.decide_eq_true]
  have hcalls := execAggCalls_mem_evalAggCalls env aggs
    (rows.filter fun r => Row.key (r.select cols) == Row.key kv)
  rw [hgrp] at hcalls
  refine ⟨_, hcalls, ?_⟩
  cases execAggCalls env aggs (rows.filter fun r => Row.key (r.select cols) == Row.key kv) <;> rfl

end QueryOrder

/-! ## Totality of `eval` -/

private theorem outcomes_map_nonempty {α β : Type} {f : α → β} {ox : Outcomes α}
    (hx : ox.Nonempty) : (ox.map f).Nonempty := by
  obtain ⟨r, hr⟩ := hx
  exact ⟨r.map f, r, hr, rfl⟩

private theorem outcomes_bind_nonempty {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hx : ox.Nonempty) (hf : ∀ a, (f a).Nonempty) : (ox.bind f).Nonempty := by
  obtain ⟨r, hr⟩ := hx
  cases r with
  | error u => cases u; exact ⟨.error (), Or.inl ⟨rfl, hr⟩⟩
  | ok a =>
    obtain ⟨rb, hrb⟩ := hf a
    exact ⟨rb, Or.inr ⟨a, hr, hrb⟩⟩

private theorem outcomes_both_nonempty {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hx : ox.Nonempty) (hy : oy.Nonempty) (hg : ∀ a b, (g a b).Nonempty) :
    (Outcomes.both ox oy g).Nonempty := by
  obtain ⟨rx, hrx⟩ := hx
  obtain ⟨ry, hry⟩ := hy
  cases rx with
  | error u => cases u; exact ⟨.error (), .error (), hrx, ry, hry, rfl⟩
  | ok a =>
    cases ry with
    | error u => cases u; exact ⟨.error (), .ok a, hrx, .error (), hry, rfl⟩
    | ok b =>
      obtain ⟨rc, hrc⟩ := hg a b
      exact ⟨rc, .ok a, hrx, .ok b, hry, hrc⟩

private theorem evalListFilter_nonempty {α : Type} (P : α → Outcomes (Option Bool))
    (hP : ∀ x, (P x).Nonempty) : ∀ xs : List α, (evalListFilter xs P).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs =>
    outcomes_both_nonempty (hP x) (evalListFilter_nonempty P hP xs) fun _ _ => ⟨_, rfl⟩

private theorem overLists_nonempty {α β : Type} (b : Multiset α) (F : List α → Outcomes β)
    (hF : ∀ xs, (F xs).Nonempty) : (overLists b F).Nonempty := by
  obtain ⟨xs, hxs⟩ := Quotient.exists_rep b
  obtain ⟨r, hr⟩ := hF xs
  exact ⟨r, xs, hxs, hr⟩

private theorem distinctOutcomes_nonempty {s : Schema D} (b : Bag D s) :
    (distinctOutcomes b).Nonempty := by
  obtain ⟨xs, hxs⟩ := Quotient.exists_rep b
  refine ⟨.ok (dedupKey xs : Bag D s), (dedupKey xs : Bag D s), ?_, rfl⟩
  rw [← hxs]
  exact dedupKey_isDistinctRep xs

private theorem exceptOutcomes_nonempty (all : Bool) {s : Schema D} (bl br : Bag D s) :
    (exceptOutcomes all bl br).Nonempty := by
  obtain ⟨ls, hls⟩ := Quotient.exists_rep bl
  obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
  rw [← hls, ← hrs]
  cases all with
  | true => exact ⟨.ok (exceptAll ls rs : Bag D s), _, exceptAll_isExceptRep ls rs, rfl⟩
  | false =>
    exact ⟨.ok (dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)) : Bag D s), _,
      exceptDistinct_isExceptRep ls rs, rfl⟩

private theorem evalRec_nonempty (all : Bool) {s : Schema D}
    {base : Outcomes (Bag D s)} {step : Bag D s → Outcomes (Bag D s)}
    (hbase : base.Nonempty) (hstep : ∀ w, (step w).Nonempty) :
    (evalRec all base step).Nonempty := by
  refine outcomes_bind_nonempty hbase fun b₀ => ?_
  refine outcomes_bind_nonempty
    (by cases all with
      | true => exact ⟨.ok b₀, rfl⟩
      | false => exact distinctOutcomes_nonempty b₀) fun r₀ => ?_
  by_cases hterm : ({ r | ∃ n : Nat, r ∈ evalRecSteps all step n r₀ r₀ } : Outcomes (Bag D s)).Nonempty
  · obtain ⟨r, hr⟩ := hterm
    exact ⟨r, Or.inl hr⟩
  · have hEmpty : ∀ n, evalRecSteps all step n r₀ r₀ = ∅ := by
      intro n
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hr
      exact hterm ⟨r, n, hr⟩
    refine ⟨.error (), Or.inr ⟨rfl, ?_⟩⟩
    let Inv (p : Bag D s × Bag D s) : Prop := ∀ n, evalRecSteps all step n p.1 p.2 = ∅
    have hnext : ∀ p : { p : Bag D s × Bag D s // Inv p },
        ∃ q : { q : Bag D s × Bag D s // Inv q },
          p.1.2 ≠ 0 ∧ ∃ next, .ok next ∈ step p.1.2 ∧
            if all then q.1.1 = p.1.1 + next ∧ q.1.2 = next
            else ∃ fresh, IsExceptRep false next p.1.1 fresh ∧
              q.1.1 = p.1.1 + fresh ∧ q.1.2 = fresh := by
      intro ⟨⟨acc, work⟩, hinv⟩
      have hwork : work ≠ 0 := by
        intro hw
        have h0 := hinv 0
        have hmem : .ok acc ∈ evalRecSteps all step 0 acc work := by
          simp only [evalRecSteps, hw, ↓reduceIte]; rfl
        rw [h0] at hmem
        exact hmem
      obtain ⟨r, hr⟩ := hstep work
      cases r with
      | error u =>
        cases u
        have h1 := hinv 1
        have hmem : .error () ∈ evalRecSteps all step 1 acc work := by
          simp only [evalRecSteps, hwork, ↓reduceIte]
          exact Or.inl ⟨rfl, hr⟩
        rw [h1] at hmem
        exact hmem.elim
      | ok next =>
        cases all with
        | true =>
          have hinv' : Inv (acc + next, next) := by
            intro n
            ext x
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hx
            have hmem : x ∈ evalRecSteps true step (n + 1) acc work := by
              simp only [evalRecSteps, hwork, ↓reduceIte]
              exact Or.inr ⟨next, hr, hx⟩
            rw [hinv (n + 1)] at hmem
            exact hmem
          exact ⟨⟨(acc + next, next), hinv'⟩, hwork, next, hr, rfl, rfl⟩
        | false =>
          obtain ⟨rf, hrf⟩ := exceptOutcomes_nonempty false next acc
          obtain ⟨fresh, hfresh, rfl⟩ := hrf
          have hinv' : Inv (acc + fresh, fresh) := by
            intro n
            ext x
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hx
            have hmem : x ∈ evalRecSteps false step (n + 1) acc work := by
              simp only [evalRecSteps, hwork, ↓reduceIte]
              exact Or.inr ⟨next, hr, Or.inr ⟨fresh, ⟨fresh, hfresh, rfl⟩, hx⟩⟩
            rw [hinv (n + 1)] at hmem
            exact hmem
          exact ⟨⟨(acc + fresh, fresh), hinv'⟩, hwork, next, hr, fresh, hfresh, rfl, rfl⟩
    let stepFn : { p : Bag D s × Bag D s // Inv p } → { p : Bag D s × Bag D s // Inv p } :=
      fun p => Classical.choose (hnext p)
    let trace : Nat → { p : Bag D s × Bag D s // Inv p } :=
      fun n => Nat.rec ⟨(r₀, r₀), hEmpty⟩ (fun _ cur => stepFn cur) n
    refine ⟨fun n => (trace n).1.1, fun n => (trace n).1.2, rfl, rfl, fun n => ?_⟩
    exact Classical.choose_spec (hnext (trace n))

private theorem limitOutcomes_nonempty [LawfulDialect D] {s : Schema D}
    (keys : List (SortKey s)) (fetch : Option Nat) (offset : Nat) (b : Bag D s) :
    (limitOutcomes keys fetch offset b).Nonempty := by
  obtain ⟨rows, hrows⟩ := Quotient.exists_rep b
  let le : Row D s → Row D s → Bool := fun x y => cmpRows keys x y != .gt
  refine ⟨.ok (sliceRows offset fetch (rows.mergeSort le) : Bag D s), rows.mergeSort le, ?_, ?_, rfl⟩
  · rw [← hrows]
    exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm rows le)
  · have hpw : (rows.mergeSort le).Pairwise (fun x y => le x y = true) :=
      List.pairwise_mergeSort
        (le := le)
        (fun a b c hab hbc => by
          simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
          exact cmpRows_le_trans keys a b c hab hbc)
        (fun a b => cmpRows_le_total keys a b)
        rows
    exact hpw.imp fun h => by
      simp only [le, bne_iff_ne, ne_eq] at h
      exact h

private theorem execWinCalls_mem_evalWinCalls [LawfulDialect D] (env : D.Env) {s : Schema D}
    (rows : List (Row D s)) :
    {ws : Schema D} → (cs : WinCalls D s ws) →
      execWinCalls env (enumRows rows) cs ∈ evalWinCalls env (enumRows rows) cs
  | _, .nil => Set.mem_singleton _
  | _, .cons c cs => by
    have hc : execWinCall env c (enumRows rows) ∈ evalWinCall env c (enumRows rows) := by
      let indexed := enumRows rows
      let pkeys := (indexed.map fun (_, r) => Row.key (r.select c.partitionBy)).eraseDups
      let f := fun k =>
        let part := indexed.filter fun (_, r) => Row.key (r.select c.partitionBy) == k
        let sorted := part.mergeSort fun a b => cmpRows c.orderBy a.2 b.2 != .gt
        evalWinPartition env c sorted
      let F := fun k =>
        let part := indexed.filter fun (_, r) => Row.key (r.select c.partitionBy) == k
        evalWinPart env c part
      have hf : ∀ k, f k ∈ F k := by
        intro k
        let part := indexed.filter fun (_, r) => Row.key (r.select c.partitionBy) == k
        let le : Nat × Row D _ → Nat × Row D _ → Bool :=
          fun a b => cmpRows c.orderBy a.2 b.2 != .gt
        refine ⟨part.mergeSort le, ?_, ?_, rfl⟩
        · exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm part le)
        · have hpw : (part.mergeSort le).Pairwise (fun a b => le a b = true) :=
            List.pairwise_mergeSort
              (le := le)
              (fun a b d hab hbd => by
                simp only [le, bne_iff_ne, ne_eq] at hab hbd ⊢
                exact cmpRows_le_trans c.orderBy a.2 b.2 d.2 hab hbd)
              (fun a b => cmpRows_le_total c.orderBy a.2 b.2)
              part
          exact hpw.imp fun h => by
            simp only [le, bne_iff_ne, ne_eq] at h
            exact h
      have hmap := list_mapM_mem_evalListMap f F hf pkeys
      refine ⟨pkeys.mapM f, hmap, ?_⟩
      show (pkeys.mapM f >>= fun parts => pure (attachWinCol indexed parts.flatten)) =
        (pkeys.mapM f).map fun parts => attachWinCol indexed parts.flatten
      cases pkeys.mapM f <;> rfl
    refine ⟨execWinCall env c (enumRows rows), hc,
      execWinCalls env (enumRows rows) cs, execWinCalls_mem_evalWinCalls env rows cs, ?_⟩
    simp only [execWinCalls]
    cases execWinCall env c (enumRows rows) <;>
      cases execWinCalls env (enumRows rows) cs <;> rfl

private theorem evalPerLeftRow_nonempty {a b : Schema D} (k : DepKind) (bl : Bag D a)
    {Right : Row D a → Outcomes (Bag D b)} (hR : ∀ x, (Right x).Nonempty)
    {P : Row D a → Row D b → Outcomes (Option Bool)} (hP : ∀ x y, (P x y).Nonempty) :
    (evalPerLeftRow k bl Right P).Nonempty := by
  refine outcomes_map_nonempty <| evalBagMap_nonempty bl fun x =>
    outcomes_bind_nonempty (hR x) fun br =>
      overLists_nonempty br _ fun ys =>
        outcomes_bind_nonempty
          (evalListMap_nonempty (f := fun y => (P x y).map ((y, ·)))
            (fun y => outcomes_map_nonempty (hP x y)) ys)
          fun _ => ⟨_, rfl⟩

mutual

/-- `evalE` is total for any lawful dialect: it always has at least one outcome
(`SPEC.md` §6.1). -/
theorem evalE_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → (evalE M ρ e).Nonempty
  | _, .var _ => ⟨_, rfl⟩
  | _, .lit _ => ⟨_, rfl⟩
  | _, .call _ es => outcomes_bind_nonempty (evalEs_nonempty M ρ es) fun _ => ⟨_, rfl⟩
  | _, .and a b =>
    outcomes_both_nonempty (evalE_nonempty M ρ a) (evalE_nonempty M ρ b) fun _ _ => ⟨_, rfl⟩
  | _, .or a b =>
    outcomes_both_nonempty (evalE_nonempty M ρ a) (evalE_nonempty M ρ b) fun _ _ => ⟨_, rfl⟩
  | _, .not a => outcomes_bind_nonempty (evalE_nonempty M ρ a) fun _ => ⟨_, rfl⟩
  | _, .ite c a b =>
    outcomes_bind_nonempty (evalE_nonempty M ρ c) fun x => by
      split
      · exact evalE_nonempty M ρ a
      · exact evalE_nonempty M ρ b
  | _, .coalesce a b =>
    outcomes_bind_nonempty (evalE_nonempty M ρ a) fun x => by
      cases x with
      | some _ => exact ⟨_, rfl⟩
      | none => exact evalE_nonempty M ρ b
  | _, .isNull a => outcomes_bind_nonempty (evalE_nonempty M ρ a) fun _ => ⟨_, rfl⟩
  | _, .eq a b =>
    outcomes_both_nonempty (evalE_nonempty M ρ a) (evalE_nonempty M ρ b) fun x y => by
      cases x <;> cases y <;> exact ⟨_, rfl⟩
  | _, .notDistinct a b =>
    outcomes_both_nonempty (evalE_nonempty M ρ a) (evalE_nonempty M ρ b) fun _ _ => ⟨_, rfl⟩
  | _, .scalar m q =>
    outcomes_bind_nonempty (eval_nonempty M ρ q) fun b => by
      obtain ⟨xs, hxs⟩ := Quotient.exists_rep b
      exact ⟨m.ofRows xs, xs, hxs, rfl⟩
  | _, .quant k q e =>
    outcomes_bind_nonempty (eval_nonempty M ρ q) fun b =>
      outcomes_map_nonempty <| by
        obtain ⟨xs, hxs⟩ := Quotient.exists_rep b
        obtain ⟨r, hr⟩ := outcomes_map_nonempty (f := k.truth)
          (evalListMap_nonempty (fun r => outcomes_map_nonempty (evalE_nonempty M (.row r ρ) e)) xs)
        exact ⟨r, xs, hxs, hr⟩
  | _, .opaqueOp op es =>
    outcomes_bind_nonempty (evalEs_nonempty M ρ es) fun xs => M.interpOp_nonempty op xs

/-- `evalEs` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalEs_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (evalEs M ρ es).Nonempty
  | _, .nil => ⟨_, rfl⟩
  | _, .cons e es =>
    outcomes_both_nonempty (evalE_nonempty M ρ e) (evalEs_nonempty M ρ es) fun _ _ => ⟨_, rfl⟩

/-- `evalRows` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalRows_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → (evalRows M ρ rs).Nonempty
  | _, .nil => ⟨_, rfl⟩
  | _, .cons es rs =>
    outcomes_both_nonempty (evalEs_nonempty M ρ es) (evalRows_nonempty M ρ rs) fun _ _ => ⟨_, rfl⟩

/-- `eval` is total for any lawful dialect: it always has at least one outcome (`SPEC.md` §6.1). -/
theorem eval_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → (eval M ρ p).Nonempty
  | _, .scan _ => ⟨_, rfl⟩
  | _, .values rs => evalRows_nonempty M ρ rs
  | _, .filter p e =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) fun b =>
      evalBagFilter_nonempty b fun r => outcomes_map_nonempty (evalE_nonempty M (.row r ρ) e)
  | _, .project p es =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) fun b =>
      evalBagMap_nonempty b fun r => evalEs_nonempty M (.row r ρ) es
  | _, .distinct p =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) distinctOutcomes_nonempty
  | _, .join .inner l r c =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br =>
      evalBagFilter_nonempty _ fun xy => outcomes_map_nonempty (evalE_nonempty M (.row xy ρ) c)
  | _, .join .left l r c =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br => by
      obtain ⟨ls, hls⟩ := Quotient.exists_rep bl
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      obtain ⟨g, hg⟩ := outcomes_map_nonempty (f := fun grid => Multiset.ofList (outerJoinRows false ls rs grid))
        (evalListMap_nonempty (fun x => evalListMap_nonempty
          (fun y => outcomes_map_nonempty (outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c)))
          rs) ls)
      exact ⟨g, ls, rs, hls, hrs, hg⟩
  | _, .join .full l r c =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br => by
      obtain ⟨ls, hls⟩ := Quotient.exists_rep bl
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      obtain ⟨g, hg⟩ := outcomes_map_nonempty (f := fun grid => Multiset.ofList (outerJoinRows true ls rs grid))
        (evalListMap_nonempty (fun x => evalListMap_nonempty
          (fun y => outcomes_map_nonempty (outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c)))
          rs) ls)
      exact ⟨g, ls, rs, hls, hrs, hg⟩
  | _, .join .semi l r c | _, .join .anti l r c | _, .join .antiNA l r c
  | _, .join .mark l r c | _, .join .mark2 l r c | _, .join .single l r c =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br =>
      evalPerLeftRow_nonempty _ bl (fun _ => ⟨.ok br, rfl⟩) fun x y =>
        outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c)
  | _, .depJoin k l r c =>
    outcomes_bind_nonempty (eval_nonempty M ρ l) fun bl =>
      evalPerLeftRow_nonempty k bl (fun x => eval_nonempty M (.row x ρ) r) fun x y =>
        outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c)
  | _, .letRel b body =>
    outcomes_bind_nonempty (eval_nonempty M ρ b) fun bb =>
      overLists_nonempty bb _ fun xs => eval_nonempty M (.rel xs ρ) body
  | _, .letRec all base step body =>
    outcomes_bind_nonempty
      (evalRec_nonempty all (eval_nonempty M ρ base) fun w =>
        overLists_nonempty w _ fun xs => eval_nonempty M (.rel xs ρ) step)
      fun res => overLists_nonempty res _ fun xs => eval_nonempty M (.rel xs ρ) body
  | _, .relRef _ => ⟨_, rfl⟩
  | _, .setOp .union all l r =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br => by
      cases all with
      | true => exact ⟨_, rfl⟩
      | false => exact distinctOutcomes_nonempty (bl + br)
  | _, .setOp .intersect all l r =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) fun bl br => by
      obtain ⟨ls, hls⟩ := Quotient.exists_rep bl
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      rw [← hls, ← hrs]
      cases all with
      | true => exact ⟨.ok (intersectAll ls rs : Bag D _), _, intersectAll_isIntersectRep ls rs, rfl⟩
      | false =>
        exact ⟨.ok (dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)) : Bag D _), _,
          intersectDistinct_isIntersectRep ls rs, rfl⟩
  | _, .setOp .except all l r =>
    outcomes_both_nonempty (eval_nonempty M ρ l) (eval_nonempty M ρ r) (exceptOutcomes_nonempty all)
  | _, .limit p keys fetch offset =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) (limitOutcomes_nonempty keys fetch offset)
  | _, .aggregate p .scalar aggs =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) fun b => by
      obtain ⟨rows, hrows⟩ := Quotient.exists_rep b
      rw [← hrows]
      exact outcomes_map_nonempty ⟨execAggCalls M.env aggs rows, execAggCalls_mem_evalAggCalls M.env aggs rows⟩
  | _, .aggregate p (.keys cols) aggs => by
    simp only [eval]
    refine outcomes_bind_nonempty (eval_nonempty M ρ p) fun b => ?_
    obtain ⟨rows, hrows⟩ := Quotient.exists_rep b
    rw [← hrows]
    exact ⟨_, execGroupKeys_mem_evalGroupKeys M.env cols aggs rows⟩
  | _, .window p calls =>
    outcomes_bind_nonempty (eval_nonempty M ρ p) fun b =>
      overLists_nonempty b _ fun xs =>
        outcomes_map_nonempty (f := fun wrows => Multiset.ofList (List.zipWith Row.append xs wrows))
          ⟨execWinCalls M.env (enumRows xs) calls,
            execWinCalls_mem_evalWinCalls M.env xs calls⟩
  | _, .opaquePlan op ps =>
    outcomes_bind_nonempty (evalPlans_nonempty M ρ ps) fun bs => M.interpPlan_nonempty op bs

/-- `evalPlans` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalPlans_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → (evalPlans M ρ ps).Nonempty
  | _, .nil => ⟨_, rfl⟩
  | _, .cons p ps =>
    outcomes_both_nonempty (eval_nonempty M ρ p) (evalPlans_nonempty M ρ ps) fun _ _ => ⟨_, rfl⟩

end

/-! ## Agreement between `exec` and `eval` -/

/- The instance is a binder of each theorem rather than a section variable: the
unused-section-variable linter does not see that a mutual block's members use
it through each other. -/
mutual

/-- Every expression result computed by `execE` (unless out of fuel) is in `evalE`. -/
theorem execE_mem_evalE [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (fuel : Nat := defaultRecFuel) :
    {t : D.Ty} → (e : Expr D Γ t) → ExecMem id (execE M.env M.db ρ e fuel) (evalE M ρ e)
  | _, .var _ => rfl
  | _, .lit _ => rfl
  | _, .call f es =>
    execMem_bind (execEs_mem_evalEs M ρ fuel es) fun xs => execMem_ofSql (by rw [Except.map_id]; rfl)
  | _, .and a b =>
    execMem_both (execE_mem_evalE M ρ fuel a) (execE_mem_evalE M ρ fuel b)
      (evalE_nonempty M ρ b) fun _ _ => rfl
  | _, .or a b =>
    execMem_both (execE_mem_evalE M ρ fuel a) (execE_mem_evalE M ρ fuel b)
      (evalE_nonempty M ρ b) fun _ _ => rfl
  | _, .not a =>
    execMem_bind (execE_mem_evalE M ρ fuel a) fun _ => rfl
  | _, .ite c a b =>
    execMem_bind (execE_mem_evalE M ρ fuel c) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [id, hx, ↓reduceIte]; exact execE_mem_evalE M ρ fuel a
      · simp only [id, hx, ↓reduceIte]; exact execE_mem_evalE M ρ fuel b
  | _, .coalesce a b =>
    execMem_bind (execE_mem_evalE M ρ fuel a) fun x => by
      cases x with
      | some _ => rfl
      | none => exact execE_mem_evalE M ρ fuel b
  | _, .isNull a =>
    execMem_bind (execE_mem_evalE M ρ fuel a) fun _ => rfl
  | _, .eq (t := t) a b =>
    execMem_both (execE_mem_evalE M ρ fuel a) (execE_mem_evalE M ρ fuel b)
      (evalE_nonempty M ρ b) fun x y => by
      cases x <;> cases y
      · rfl
      · rfl
      · rfl
      · rename_i vx vy
        simp only [id, Outcomes.ofExcept]
        cases h : D.evalEq t vx vy with
        | error u =>
          cases u
          simp only [ExecErr.ofSql, bind, Except.bind, ExecMem, Except.map, Set.mem_singleton_iff]
        | ok v =>
          simp only [ExecErr.ofSql, bind, Except.bind, pure, Except.pure, ExecMem,
            Except.map, Set.mem_singleton_iff, id]
  | _, .notDistinct a b =>
    execMem_both (execE_mem_evalE M ρ fuel a) (execE_mem_evalE M ρ fuel b)
      (evalE_nonempty M ρ b) fun _ _ => rfl
  | _, .scalar m q =>
    execMem_bind (exec_mem_eval M ρ fuel q) fun rows =>
      execMem_ofSql (by rw [Except.map_id]; exact ⟨rows, rfl, rfl⟩)
  | _, .quant k q e => by
    simp only [execE, evalE]
    refine execMem_bind (exec_mem_eval M ρ fuel q) fun rows => ?_
    have hts := execMem_mapM_id
      (fun r => do pure (truthOf (← execE M.env M.db (.row r ρ) e fuel)))
      (fun r => (evalE M (.row r ρ) e).map truthOf)
      (fun r => execMem_map (execE_mem_evalE M (.row r ρ) fuel e) (fun _ => rfl))
      (fun r => outcomes_map_nonempty (evalE_nonempty M (.row r ρ) e))
      rows
    cases h : rows.mapM (fun r => do pure (truthOf (← execE M.env M.db (.row r ρ) e fuel))) with
    | error err =>
      rw [h] at hts
      cases err with
      | sql => exact ⟨.error (), ⟨rows, rfl, .error (), hts, rfl⟩, rfl⟩
      | outOfFuel | opaqueOp => trivial
    | ok ts =>
      rw [h] at hts
      exact ⟨.ok (k.truth ts), ⟨rows, rfl, .ok ts, hts, rfl⟩, rfl⟩
  | _, .opaqueOp _ _ => trivial

/-- Every row computed by `execEs` (unless out of fuel) is in `evalEs`. -/
theorem execEs_mem_evalEs [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (fuel : Nat := defaultRecFuel) :
    {ts : Schema D} → (es : Exprs D Γ ts) → ExecMem id (execEs M.env M.db ρ es fuel) (evalEs M ρ es)
  | _, .nil => rfl
  | _, .cons e es =>
    execMem_both (execE_mem_evalE M ρ fuel e) (execEs_mem_evalEs M ρ fuel es)
      (evalEs_nonempty M ρ es) fun _ _ => rfl

/-- Every `VALUES` row bag computed by `execRows` (unless out of fuel), read as a bag, is in
`evalRows`. -/
theorem execRows_mem_evalRows [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (fuel : Nat := defaultRecFuel) :
    {s : Schema D} → (rs : Rows D Γ s) →
    ExecMem Multiset.ofList (execRows M.env M.db ρ rs fuel) (evalRows M ρ rs)
  | _, .nil => rfl
  | _, .cons es rs =>
    execMem_both (execEs_mem_evalEs M ρ fuel es) (execRows_mem_evalRows M ρ fuel rs)
      (evalRows_nonempty M ρ rs) fun _ _ => rfl

/-- Every plan result computed by `exec` (unless out of fuel), read as a bag, is in `eval`
(`SPEC.md` §6.6). -/
theorem exec_mem_eval [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (fuel : Nat := defaultRecFuel) :
    {s : Schema D} → (p : Plan D Γ s) →
    ExecMem Multiset.ofList (exec M.env M.db ρ p fuel) (eval M ρ p)
  | _, .scan _ => rfl
  | _, .values rs => execRows_mem_evalRows M ρ fuel rs
  | _, .filter p e =>
    execMem_bind (exec_mem_eval M ρ fuel p) fun rows =>
      exec_filter_mem (fun r => execE M.env M.db (.row r ρ) e fuel)
        (fun r => evalE M (.row r ρ) e)
        (fun r => execE_mem_evalE M (.row r ρ) fuel e)
        (fun r => evalE_nonempty M (.row r ρ) e) rows
  | _, .project p es => by
    simp only [exec, eval]
    refine execMem_bind (exec_mem_eval M ρ fuel p) fun rows => ?_
    have hm := execMem_mapM_id (fun r => execEs M.env M.db (.row r ρ) es fuel)
      (fun r => evalEs M (.row r ρ) es)
      (fun r => execEs_mem_evalEs M (.row r ρ) fuel es)
      (fun r => evalEs_nonempty M (.row r ρ) es) rows
    cases h : rows.mapM (fun r => execEs M.env M.db (.row r ρ) es fuel) with
    | error err =>
      rw [h] at hm
      cases err with
      | sql => exact ⟨rows, rfl, .error (), hm, rfl⟩
      | outOfFuel | opaqueOp => trivial
    | ok out =>
      rw [h] at hm
      exact ⟨rows, rfl, .ok out, hm, rfl⟩
  | _, .distinct p =>
    execMem_bind (exec_mem_eval M ρ fuel p) fun rows =>
      ⟨(dedupKey rows : Bag D _), dedupKey_isDistinctRep rows, rfl⟩
  | _, .join .inner l r c => by
    simp only [exec, eval]
    refine execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs => ?_
    change ExecMem Multiset.ofList _
      (evalBagFilter (((Multiset.ofList ls).product (Multiset.ofList rs)).map
        fun xy => Row.append xy.1 xy.2) _)
    rw [product_map_append ls rs]
    exact exec_filter_mem (fun xy => execE M.env M.db (.row xy ρ) c fuel)
      (fun xy => evalE M (.row xy ρ) c)
      (fun xy => execE_mem_evalE M (.row xy ρ) fuel c)
      (fun xy => evalE_nonempty M (.row xy ρ) c)
      (ls.flatMap fun x => rs.map fun y => Row.append x y)
  | _, .join .left l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs =>
      exec_outerJoin_mem false ls rs
        (fun x y => execE M.env M.db (.row (Row.append x y) ρ) c fuel)
        (fun x y => evalE M (.row (Row.append x y) ρ) c)
        (fun x y => execE_mem_evalE M (.row (Row.append x y) ρ) fuel c)
        (fun x y => evalE_nonempty M (.row (Row.append x y) ρ) c)
  | _, .join .full l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs =>
      exec_outerJoin_mem true ls rs
        (fun x y => execE M.env M.db (.row (Row.append x y) ρ) c fuel)
        (fun x y => evalE M (.row (Row.append x y) ρ) c)
        (fun x y => execE_mem_evalE M (.row (Row.append x y) ρ) fuel c)
        (fun x y => evalE_nonempty M (.row (Row.append x y) ρ) c)
  | _, .join .semi l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .semi ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .join .anti l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .anti ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .join .antiNA l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .antiNA ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .join .mark l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .mark ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .join .mark2 l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .mark2 ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .join .single l r c =>
    execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r) (eval_nonempty M ρ r)
      fun ls rs => execPerLeftRow_mem .single ls _ _
        (fun _ => execMem_pure (Set.mem_singleton _)) (fun _ => ⟨_, rfl⟩) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .depJoin k l r c =>
    execMem_bind (exec_mem_eval M ρ fuel l) fun ls =>
      execPerLeftRow_mem k ls _ _
        (fun x => exec_mem_eval M (.row x ρ) fuel r)
        (fun x => eval_nonempty M (.row x ρ) r) _ _
        (fun x y => execMem_map (execE_mem_evalE M (.row (Row.append x y) ρ) fuel c) (fun _ => rfl))
        (fun x y => outcomes_map_nonempty (evalE_nonempty M (.row (Row.append x y) ρ) c))
  | _, .letRel b body =>
    execMem_bind (exec_mem_eval M ρ fuel b) fun rows =>
      execMem_overLists (exec_mem_eval M (.rel rows ρ) fuel body)
  | _, .letRec all base step body => by
    simp only [exec, eval]
    have hrec : ExecMem Multiset.ofList
        (do
          let b₀ ← exec M.env M.db ρ base fuel
          let r₀ := if all then b₀ else dedupKey b₀
          execRecLoop all (fun w => exec M.env M.db (.rel w ρ) step fuel) fuel r₀ r₀)
        (evalRec all (eval M ρ base) (fun w => overLists w fun xs => eval M (.rel xs ρ) step)) := by
      refine execMem_bind (exec_mem_eval M ρ fuel base) fun b₀ => ?_
      let r₀ : List (Row D _) := if all then b₀ else dedupKey b₀
      have hr₀ : .ok (Multiset.ofList r₀) ∈ if all then Outcomes.pure (b₀ : Bag D _)
          else distinctOutcomes (b₀ : Bag D _) := by
        cases all with
        | true => rfl
        | false => exact ⟨(dedupKey b₀ : Bag D _), dedupKey_isDistinctRep b₀, rfl⟩
      have hloop := execRecLoop_mem all
        (fun w => exec M.env M.db (.rel w ρ) step fuel)
        (fun w => overLists w fun xs => eval M (.rel xs ρ) step)
        (fun w => execMem_overLists (exec_mem_eval M (.rel w ρ) fuel step))
        fuel r₀ r₀
      refine execMem_mono hloop fun x hx => ?_
      exact Or.inr ⟨Multiset.ofList r₀, hr₀, Or.inl ⟨fuel, hx⟩⟩
    have hbind : (do
        let b₀ ← exec M.env M.db ρ base fuel
        let r₀ := if all then b₀ else dedupKey b₀
        let res ← execRecLoop all (fun w => exec M.env M.db (.rel w ρ) step fuel) fuel r₀ r₀
        exec M.env M.db (.rel res ρ) body fuel) =
      ((do
        let b₀ ← exec M.env M.db ρ base fuel
        let r₀ := if all then b₀ else dedupKey b₀
        execRecLoop all (fun w => exec M.env M.db (.rel w ρ) step fuel) fuel r₀ r₀) >>=
        fun res => exec M.env M.db (.rel res ρ) body fuel) := by
      cases exec M.env M.db ρ base fuel <;> rfl
    rw [hbind]
    exact execMem_bind hrec fun res => execMem_overLists (exec_mem_eval M (.rel res ρ) fuel body)
  | _, .relRef _ => rfl
  | _, .setOp .union all l r => by
    simp only [exec, eval]
    refine execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs => ?_
    cases all with
    | true =>
      change Except.ok (Multiset.ofList (ls ++ rs)) ∈
        Outcomes.pure (Multiset.ofList ls + Multiset.ofList rs)
      rw [Outcomes.pure, Set.mem_singleton_iff, Multiset.coe_add]
    | false =>
      change Except.ok (Multiset.ofList (dedupKey (ls ++ rs))) ∈
        distinctOutcomes (Multiset.ofList ls + Multiset.ofList rs)
      refine ⟨Multiset.ofList (dedupKey (ls ++ rs)), ?_, rfl⟩
      rw [Multiset.coe_add]
      exact dedupKey_isDistinctRep (ls ++ rs)
  | _, .setOp .intersect all l r => by
    simp only [exec, eval]
    refine execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs => ?_
    cases all with
    | true =>
      exact ⟨(intersectAll ls rs : Bag D _), intersectAll_isIntersectRep ls rs, rfl⟩
    | false =>
      exact ⟨(dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)) : Bag D _),
        intersectDistinct_isIntersectRep ls rs, rfl⟩
  | _, .setOp .except all l r => by
    simp only [exec, eval]
    refine execMem_both (exec_mem_eval M ρ fuel l) (exec_mem_eval M ρ fuel r)
      (eval_nonempty M ρ r) fun ls rs => ?_
    cases all with
    | true =>
      exact ⟨(exceptAll ls rs : Bag D _), exceptAll_isExceptRep ls rs, rfl⟩
    | false =>
      exact ⟨(dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)) : Bag D _),
        exceptDistinct_isExceptRep ls rs, rfl⟩
  | _, .limit p keys fetch offset => by
    simp only [exec, eval]
    refine execMem_bind (exec_mem_eval M ρ fuel p) fun rows => ?_
    let le : Row D _ → Row D _ → Bool := fun x y => cmpRows keys x y != .gt
    refine ⟨rows.mergeSort le, ?_, ?_, rfl⟩
    · exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm rows le)
    · have hpw : (rows.mergeSort le).Pairwise (fun x y => le x y = true) :=
        List.pairwise_mergeSort
          (le := le)
          (fun a b c hab hbc => by
            simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
            exact cmpRows_le_trans keys a b c hab hbc)
          (fun a b => cmpRows_le_total keys a b)
          rows
      exact hpw.imp fun h => by
        simp only [le, bne_iff_ne, ne_eq] at h
        exact h
  | _, .aggregate p .scalar aggs => by
    simp only [exec, eval]
    refine execMem_bind (exec_mem_eval M ρ fuel p) fun rows => ?_
    have hcalls := execAggCalls_mem_evalAggCalls M.env aggs rows
    cases h : execAggCalls M.env aggs rows with
    | error u =>
      cases u
      rw [h] at hcalls
      show ExecMem Multiset.ofList (ExecErr.ofSql (Except.error ()) >>= fun av => pure [av]) _
      exact ⟨.error (), hcalls, rfl⟩
    | ok av =>
      rw [h] at hcalls
      show ExecMem Multiset.ofList (ExecErr.ofSql (Except.ok av) >>= fun av => pure [av]) _
      exact ⟨.ok av, hcalls, rfl⟩
  | _, .aggregate p (.keys cols) aggs => by
    simp only [exec, eval]
    exact execMem_bind (exec_mem_eval M ρ fuel p) fun rows =>
      execMem_ofSql (execGroupKeys_mem_evalGroupKeys M.env cols aggs rows)
  | _, .window p calls => by
    simp only [exec, eval]
    refine execMem_bind (exec_mem_eval M ρ fuel p) fun rows => ?_
    have hcalls := execWinCalls_mem_evalWinCalls M.env rows calls
    cases h : execWinCalls M.env (enumRows rows) calls with
    | error u =>
      cases u
      rw [h] at hcalls
      show ExecMem Multiset.ofList
        (ExecErr.ofSql (Except.error ()) >>= fun wrows => pure (List.zipWith Row.append rows wrows)) _
      exact ⟨rows, rfl, .error (), hcalls, rfl⟩
    | ok wrows =>
      rw [h] at hcalls
      show ExecMem Multiset.ofList
        (ExecErr.ofSql (Except.ok wrows) >>= fun wrows => pure (List.zipWith Row.append rows wrows)) _
      exact ⟨rows, rfl, .ok wrows, hcalls, rfl⟩
  | _, .opaquePlan _ _ => trivial

end

section QuerySound

variable [LawfulDialect D]

/-- Every query result computed by `execQ` (unless out of fuel) is in `evalQ` (`SPEC.md` §6.6). -/
theorem execQ_mem_evalQ (M : Model D) {params out : Schema D} (q : Query D params out)
    (args : Row D params) (fuel : Nat := defaultRecFuel) :
    ExecMem id (execQ M.env M.db q args fuel) (evalQ M q args) := by
  simp only [execQ, evalQ, exec_hoist]
  refine execMem_bind (exec_mem_eval M (.row args .nil) fuel q.plan) fun rows => ?_
  let le : Row D q.full → Row D q.full → Bool := fun x y => cmpRows q.order x y != .gt
  refine ⟨rows.mergeSort le, ?_, ?_, rfl⟩
  · exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm rows le)
  · have hpw : (rows.mergeSort le).Pairwise (fun x y => le x y = true) :=
      List.pairwise_mergeSort
        (le := le)
        (fun a b c hab hbc => by
          simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
          exact cmpRows_le_trans q.order a b c hab hbc)
        (fun a b => cmpRows_le_total q.order a b)
        rows
    exact hpw.imp fun h => by
      simp only [le, bne_iff_ne, ne_eq] at h
      exact h

/-- `evalQ` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalQ_nonempty (M : Model D) {params out : Schema D} (q : Query D params out)
    (args : Row D params) :
    (evalQ M q args).Nonempty := by
  refine outcomes_bind_nonempty (eval_nonempty M (.row args .nil) q.plan) fun b => ?_
  obtain ⟨rows, hrows⟩ := Quotient.exists_rep b
  let le : Row D q.full → Row D q.full → Bool := fun x y => cmpRows q.order x y != .gt
  refine ⟨.ok ((sliceRows q.offset q.fetch (rows.mergeSort le)).map fun r => r.select q.output),
    rows.mergeSort le, ?_, ?_, rfl⟩
  · rw [← hrows]
    exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm rows le)
  · have hpw : (rows.mergeSort le).Pairwise (fun x y => le x y = true) :=
      List.pairwise_mergeSort
        (le := le)
        (fun a b c hab hbc => by
          simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
          exact cmpRows_le_trans q.order a b c hab hbc)
        (fun a b => cmpRows_le_total q.order a b)
        rows
    exact hpw.imp fun h => by
      simp only [le, bne_iff_ne, ne_eq] at h
      exact h

end QuerySound

end Sqlemma
