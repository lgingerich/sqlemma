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

/-- `exec` binds the rows of a plan as `eval` binds its bags: if the rows `x`,
read as a bag, are an outcome of `ox`, and the continuation on each row list is
an outcome of `F` at that list's bag, then the bind is an outcome of
`ox.bind F`. This is the step every one-input operator and `execQ` take. -/
private theorem exec_bind_mem {α β : Type} {x : Except Unit (List α)}
    {ox : Outcomes (Multiset α)} {k : List α → Except Unit β} {F : Multiset α → Outcomes β}
    (hx : x.map Multiset.ofList ∈ ox) (hk : ∀ xs : List α, k xs ∈ F xs) :
    (x >>= k) ∈ ox.bind F := by
  cases x with
  | error u => cases u; exact Or.inl ⟨rfl, hx⟩
  | ok xs => exact Or.inr ⟨xs, hx, hk xs⟩

/-- `exec` pairs the results of two inputs as `eval` pairs their outcomes: if `x`
read by `rx` is an outcome of `ox`, `y` read by `ry` one of `oy`, and the
continuation on each pair is an outcome of `G` at their readings, then the
paired result is an outcome of `Outcomes.both ox oy G`. This is the step of
`join`, `UNION` and a `VALUES` row list. -/
private theorem exec_both_mem {α α' β β' γ : Type} {x : Except Unit α} {y : Except Unit β}
    {rx : α → α'} {ry : β → β'} {ox : Outcomes α'} {oy : Outcomes β'}
    {k : α → β → Except Unit γ} {G : α' → β' → Outcomes γ}
    (hx : x.map rx ∈ ox) (hy : y.map ry ∈ oy) (hk : ∀ a b, k a b ∈ G (rx a) (ry b)) :
    (x >>= fun a => y >>= fun b => k a b) ∈ Outcomes.both ox oy G := by
  cases x with
  | error u => cases u; exact ⟨.error (), hx, _, hy, rfl⟩
  | ok a =>
    cases y with
    | error u => cases u; exact ⟨.ok (rx a), hx, .error (), hy, rfl⟩
    | ok b => exact ⟨.ok (rx a), hx, .ok (ry b), hy, hk a b⟩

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

private theorem list_filterMapM_mem_evalListFilter {α : Type} (p : α → Except Unit (Option Bool))
    (P : α → Outcomes (Option Bool)) (hp : ∀ x, p x ∈ P x) :
    ∀ xs : List α,
      xs.filterMapM (fun x => do let v ← p x; pure (if v = some true then some x else none)) ∈
        evalListFilter xs P
  | [] => by
    rw [List.filterMapM_nil]
    rfl
  | x :: xs => by
    have hrec := list_filterMapM_mem_evalListFilter p P hp xs
    have hpx := hp x
    rw [List.filterMapM_cons]
    cases h1 : p x with
    | error u =>
      cases u; rw [h1] at hpx
      exact ⟨.error (), hpx, _, hrec, rfl⟩
    | ok v =>
      rw [h1] at hpx
      cases h2 : xs.filterMapM (fun a => do
          let w ← p a; pure (if w = some true then some a else none)) with
      | error u =>
        cases u; rw [h2] at hrec
        refine ⟨.ok v, hpx, .error (), hrec, ?_⟩
        cases v with
        | none => rfl
        | some b => cases b <;> rfl
      | ok ys =>
        rw [h2] at hrec
        refine ⟨.ok v, hpx, .ok ys, hrec, ?_⟩
        cases v with
        | none => rfl
        | some b => cases b <;> rfl

/-- `exec` filters a row list as `evalBagFilter` filters its bag, given a predicate
`p` whose result on each row is an outcome of `P`. This is the step of `filter`
and of a `join` condition. -/
private theorem exec_filter_mem {α : Type} (p : α → Except Unit (Option (D.Val D.boolTy)))
    (P : α → Outcomes (Option (D.Val D.boolTy))) (hp : ∀ x, p x ∈ P x) (xs : List α) :
    (xs.filterMapM fun x => do
        let v ← p x
        pure (if truthOf v = some true then some x else none)).map Multiset.ofList ∈
      evalBagFilter (xs : Multiset α) fun x => (P x).map truthOf := by
  refine ⟨xs, rfl, _, list_filterMapM_mem_evalListFilter (fun x => (p x).map truthOf)
    (fun x => (P x).map truthOf) (fun x => ⟨p x, hp x, rfl⟩) xs, ?_⟩
  congr 1
  apply congrArg (xs.filterMapM ·)
  funext x
  cases p x <;> rfl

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

/-- `mapM` over a mapped computation is the mapped `mapM`. -/
private theorem list_mapM_except_map {α β γ : Type} (f : α → Except Unit β) (h : β → γ) :
    ∀ xs : List α, xs.mapM (fun x => (f x).map h) = (xs.mapM f).map (List.map h)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, list_mapM_except_map f h xs]
    cases f x <;> cases xs.mapM f <;> rfl

/-- `exec` joins one left row at a time as `evalPerLeftRow` does, given a right
side and a condition whose results on each row are outcomes of their `eval`
counterparts. This is the step of every `join` kind but `inner`, `left` and
`full`, and of `depJoin`. -/
private theorem execPerLeftRow_mem {a b : Schema D} (k : DepKind) (ls : List (Row D a))
    (right : Row D a → Except Unit (List (Row D b))) (Right : Row D a → Outcomes (Bag D b))
    (hr : ∀ x, (right x).map Multiset.ofList ∈ Right x)
    (p : Row D a → Row D b → Except Unit (Option Bool))
    (P : Row D a → Row D b → Outcomes (Option Bool)) (hp : ∀ x y, p x y ∈ P x y) :
    (execPerLeftRow k ls right p).map Multiset.ofList ∈
      evalPerLeftRow k (ls : Bag D a) Right P := by
  let g : Row D a → Except Unit (List (Row D (k.toJoin.out D a b))) := fun x => do
    let rs ← right x
    let ms ← rs.mapM fun y => do pure (y, ← p x y)
    k.joinRows x ms
  have hg : ∀ x, (g x).map Multiset.ofList ∈
      (Right x).bind fun br => overLists br fun ys =>
        (evalListMap ys fun y => (P x y).map ((y, ·))).bind fun ms =>
          Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList) := by
    intro x
    simp only [g, except_map_bind]
    refine exec_bind_mem (hr x) fun rs => ⟨rs, rfl, ?_⟩
    refine except_bind_mem_outcomes_bind
      (list_mapM_mem_evalListMap (fun y => do pure (y, ← p x y)) (fun y => (P x y).map ((y, ·)))
        (fun y => ⟨p x y, hp x y, by cases p x y <;> rfl⟩) rs)
      fun _ => rfl
  have hall := list_mapM_mem_evalListMap _ _ hg ls
  rw [list_mapM_except_map g Multiset.ofList ls] at hall
  simp only [evalPerLeftRow, evalBagMap_ofList]
  refine ⟨_, ⟨_, hall, rfl⟩, ?_⟩
  show (ls.mapM g >>= fun outs => pure outs.flatten).map Multiset.ofList =
    Except.map Multiset.join
      (Except.map Multiset.ofList (Except.map (List.map Multiset.ofList) (ls.mapM g)))
  cases ls.mapM g with
  | error u => rfl
  | ok outs =>
    change Except.ok (Multiset.ofList outs.flatten) =
      Except.ok (Multiset.join (Multiset.ofList (outs.map Multiset.ofList)))
    rw [Multiset.coe_join]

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
    (p : Row D a → Row D b → Except Unit (Option (D.Val D.boolTy)))
    (P : Row D a → Row D b → Outcomes (Option (D.Val D.boolTy)))
    (hp : ∀ x y, p x y ∈ P x y) :
    ((ls.mapM fun x => rs.mapM fun y => do
        let v ← p x y
        pure (truthOf v == some true)) >>= fun grid =>
      pure (Multiset.ofList (outerJoinRows includeRight ls rs grid))) ∈
      evalOuterJoin includeRight (ls : Bag D a) (rs : Bag D b)
        (fun x y => (P x y).map truthOf) := by
  rw [evalOuterJoin_ofList]
  have hgrid : (ls.mapM fun x => rs.mapM fun y => do
      let v ← p x y
      pure (truthOf v == some true)) ∈
      evalPairMatrix ls rs (fun x y => (P x y).map truthOf) := by
    refine list_mapM_mem_evalListMap _ _ (fun x => ?_) ls
    refine list_mapM_mem_evalListMap _ _ (fun y => ?_) rs
    have hpxy : (p x y).map (fun v => truthOf v == some true) ∈
        ((P x y).map truthOf).map (· == some true) :=
      ⟨(p x y).map truthOf, ⟨p x y, hp x y, rfl⟩, by cases p x y <;> rfl⟩
    convert hpxy using 1
    cases p x y <;> rfl
  refine ⟨_, hgrid, ?_⟩
  cases h : ls.mapM (fun x => rs.mapM fun y => do let v ← p x y; pure (truthOf v == some true)) <;>
    rfl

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

/- The instance is a binder of each theorem rather than a section variable: the
unused-section-variable linter does not see that a mutual block's members use
it through each other. -/
mutual

/-- Every expression result computed by `execE` is in `evalE`. -/
theorem execE_mem_evalE [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → execE M.env M.db ρ e ∈ evalE M ρ e
  | _, .var _ => rfl
  | _, .lit _ => rfl
  | _, .call f es =>
    except_bind_mem_outcomes_bind (execEs_mem_evalEs M ρ es) (fun _ => rfl)
  | _, .and a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)
  | _, .or a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)
  | _, .not a =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) (fun _ => rfl)
  | _, .ite c a b =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ c) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact execE_mem_evalE M ρ a
      · simp only [hx, ↓reduceIte]; exact execE_mem_evalE M ρ b
  | _, .coalesce a b =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) fun x => by
      cases x with
      | some _ => rfl
      | none => exact execE_mem_evalE M ρ b
  | _, .isNull a =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) (fun _ => rfl)
  | _, .eq (t := t) a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b) fun x y => by
      cases x <;> cases y
      · rfl
      · rfl
      · rfl
      · rename_i vx vy
        simp only [Outcomes.ofExcept, Set.mem_singleton_iff]
        cases D.evalEq t vx vy <;> rfl
  | _, .notDistinct a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)
  | _, .scalar m q =>
    exec_bind_mem (exec_mem_eval M ρ q) fun rows => ⟨rows, rfl, rfl⟩
  | _, .quant k q e => by
    simp only [execE, evalE]
    refine exec_bind_mem (exec_mem_eval M ρ q) fun rows => ?_
    have hts := list_mapM_mem_evalListMap
      (fun r => do pure (truthOf (← execE M.env M.db (.row r ρ) e)))
      (fun r => (evalE M (.row r ρ) e).map truthOf)
      (fun r => ⟨_, execE_mem_evalE M (.row r ρ) e, by cases execE M.env M.db (.row r ρ) e <;> rfl⟩)
      rows
    refine ⟨_, ⟨rows, rfl, _, hts, rfl⟩, ?_⟩
    cases rows.mapM (fun r => do pure (truthOf (← execE M.env M.db (.row r ρ) e))) <;> rfl

/-- Every row computed by `execEs` is in `evalEs`. -/
theorem execEs_mem_evalEs [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → execEs M.env M.db ρ es ∈ evalEs M ρ es
  | _, .nil => rfl
  | _, .cons e es =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ e) (execEs_mem_evalEs M ρ es)
      (fun _ _ => rfl)

/-- Every `VALUES` row bag computed by `execRows`, read as a bag, is in `evalRows`. -/
theorem execRows_mem_evalRows [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) →
    (execRows M.env M.db ρ rs).map Multiset.ofList ∈ evalRows M ρ rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [execRows, evalRows, except_map_bind]
    exact exec_both_mem (rx := id) (ry := Multiset.ofList)
      (by rw [Except.map_id]; exact execEs_mem_evalEs M ρ es) (execRows_mem_evalRows M ρ rs)
      fun _ _ => rfl

/-- Every plan result computed by `exec`, read as a bag, is in `eval` (`SPEC.md` §6.6). -/
theorem exec_mem_eval [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) →
    (exec M.env M.db ρ p).map Multiset.ofList ∈ eval M ρ p
  | _, .scan _ => rfl
  | _, .values rs => execRows_mem_evalRows M ρ rs
  | _, .filter p e => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ p) fun rows =>
      exec_filter_mem (fun r => execE M.env M.db (.row r ρ) e) (fun r => evalE M (.row r ρ) e)
        (fun r => execE_mem_evalE M (.row r ρ) e) rows
  | _, .project p es => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ p) fun rows => ⟨rows, rfl, _,
      list_mapM_mem_evalListMap (fun r => execEs M.env M.db (.row r ρ) es)
        (fun r => evalEs M (.row r ρ) es) (fun r => execEs_mem_evalEs M (.row r ρ) es) rows, rfl⟩
  | _, .distinct p => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ p) fun rows =>
      ⟨(dedupKey rows : Bag D _), dedupKey_isDistinctRep rows, rfl⟩
  | _, .join .inner l r c => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    change _ ∈ evalBagFilter (((Multiset.ofList ls).product (Multiset.ofList rs)).map
        fun xy => Row.append xy.1 xy.2) _
    rw [product_map_append ls rs]
    exact exec_filter_mem (fun xy => execE M.env M.db (.row xy ρ) c)
      (fun xy => evalE M (.row xy ρ) c) (fun xy => execE_mem_evalE M (.row xy ρ) c)
      (ls.flatMap fun x => rs.map fun y => Row.append x y)
  | _, .join .left l r c => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    exact exec_outerJoin_mem false ls rs
      (fun x y => execE M.env M.db (.row (Row.append x y) ρ) c)
      (fun x y => evalE M (.row (Row.append x y) ρ) c)
      (fun x y => execE_mem_evalE M (.row (Row.append x y) ρ) c)
  | _, .join .full l r c => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    exact exec_outerJoin_mem true ls rs
      (fun x y => execE M.env M.db (.row (Row.append x y) ρ) c)
      (fun x y => evalE M (.row (Row.append x y) ρ) c)
      (fun x y => execE_mem_evalE M (.row (Row.append x y) ρ) c)
  | _, .join .semi l r c | _, .join .anti l r c | _, .join .antiNA l r c
  | _, .join .mark l r c | _, .join .mark2 l r c | _, .join .single l r c => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    exact execPerLeftRow_mem _ ls _ _ (fun _ => rfl) _ _ fun x y =>
      ⟨_, execE_mem_evalE M (.row (Row.append x y) ρ) c,
        by cases execE M.env M.db (.row (Row.append x y) ρ) c <;> rfl⟩
  | _, .depJoin k l r c => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ l) fun ls =>
      execPerLeftRow_mem k ls _ _ (fun x => exec_mem_eval M (.row x ρ) r) _ _ fun x y =>
        ⟨_, execE_mem_evalE M (.row (Row.append x y) ρ) c,
          by cases execE M.env M.db (.row (Row.append x y) ρ) c <;> rfl⟩
  | _, .letRel b body => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ b) fun rows =>
      ⟨rows, rfl, exec_mem_eval M (.rel rows ρ) body⟩
  | _, .relRef _ => rfl
  | _, .setOp .union all l r => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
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
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    cases all with
    | true =>
      exact ⟨(intersectAll ls rs : Bag D _), intersectAll_isIntersectRep ls rs, rfl⟩
    | false =>
      exact ⟨(dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)) : Bag D _),
        intersectDistinct_isIntersectRep ls rs, rfl⟩
  | _, .setOp .except all l r => by
    simp only [exec, eval, except_map_bind]
    refine exec_both_mem (rx := Multiset.ofList) (ry := Multiset.ofList)
      (exec_mem_eval M ρ l) (exec_mem_eval M ρ r) fun ls rs => ?_
    cases all with
    | true =>
      exact ⟨(exceptAll ls rs : Bag D _), exceptAll_isExceptRep ls rs, rfl⟩
    | false =>
      exact ⟨(dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)) : Bag D _),
        exceptDistinct_isExceptRep ls rs, rfl⟩
  | _, .limit p keys fetch offset => by
    simp only [exec, eval, except_map_bind]
    refine exec_bind_mem (exec_mem_eval M ρ p) fun rows => ?_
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
    simp only [exec, eval, except_map_bind]
    refine exec_bind_mem (exec_mem_eval M ρ p) fun rows => ?_
    refine ⟨execAggCalls M.env aggs rows, execAggCalls_mem_evalAggCalls M.env aggs rows, ?_⟩
    cases execAggCalls M.env aggs rows <;> rfl
  | _, .aggregate p (.keys cols) aggs => by
    simp only [exec, eval, except_map_bind]
    exact exec_bind_mem (exec_mem_eval M ρ p) fun rows =>
      execGroupKeys_mem_evalGroupKeys M.env cols aggs rows
  | _, .window p calls => by
    simp only [exec, eval, except_map_bind]
    refine exec_bind_mem (exec_mem_eval M ρ p) fun rows => ?_
    refine ⟨rows, rfl, ?_⟩
    have hcalls : ∀ {ws : Schema D} (cs : WinCalls D _ ws),
        execWinCalls M.env (enumRows rows) cs ∈ evalWinCalls M.env (enumRows rows) cs := by
      intro ws cs
      induction cs with
      | nil => exact Set.mem_singleton _
      | cons c cs ih =>
        have hc : execWinCall M.env c (enumRows rows) ∈ evalWinCall M.env c (enumRows rows) := by
          let indexed := enumRows rows
          let pkeys := (indexed.map fun (_, r) => Row.key (r.select c.partitionBy)).eraseDups
          let f := fun k =>
            let part := indexed.filter fun (_, r) => Row.key (r.select c.partitionBy) == k
            let sorted := part.mergeSort fun a b => cmpRows c.orderBy a.2 b.2 != .gt
            evalWinPartition M.env c sorted
          let F := fun k =>
            let part := indexed.filter fun (_, r) => Row.key (r.select c.partitionBy) == k
            evalWinPart M.env c part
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
        refine ⟨execWinCall M.env c (enumRows rows), hc,
          execWinCalls M.env (enumRows rows) cs, ih, ?_⟩
        simp only [execWinCalls]
        cases execWinCall M.env c (enumRows rows) <;>
          cases execWinCalls M.env (enumRows rows) cs <;> rfl
    refine ⟨execWinCalls M.env (enumRows rows) calls, hcalls calls, ?_⟩
    cases execWinCalls M.env (enumRows rows) calls <;> rfl

end

section Totality

variable [LawfulDialect D]

/-- `evalE` is total for any lawful dialect: it always has at least one outcome
(`SPEC.md` §6.1). -/
theorem evalE_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    (e : Expr D Γ t) : (evalE M ρ e).Nonempty :=
  ⟨execE M.env M.db ρ e, execE_mem_evalE M ρ e⟩

/-- `evalEs` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalEs_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {ts : Schema D}
    (es : Exprs D Γ ts) : (evalEs M ρ es).Nonempty :=
  ⟨execEs M.env M.db ρ es, execEs_mem_evalEs M ρ es⟩

/-- `evalRows` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalRows_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D}
    (rs : Rows D Γ s) : (evalRows M ρ rs).Nonempty :=
  ⟨(execRows M.env M.db ρ rs).map Multiset.ofList, execRows_mem_evalRows M ρ rs⟩

/-- `eval` is total for any lawful dialect: it always has at least one outcome (`SPEC.md` §6.1). -/
theorem eval_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D}
    (p : Plan D Γ s) : (eval M ρ p).Nonempty :=
  ⟨(exec M.env M.db ρ p).map Multiset.ofList, exec_mem_eval M ρ p⟩

/-- Every query result computed by `execQ` is in `evalQ` (`SPEC.md` §6.6). -/
theorem execQ_mem_evalQ (M : Model D) {params out : Schema D} (q : Query D params out)
    (args : Row D params) :
    execQ M.env M.db q args ∈ evalQ M q args := by
  simp only [execQ, evalQ, exec_hoist]
  refine exec_bind_mem (exec_mem_eval M (.row args .nil) q.plan) fun rows => ?_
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
    (evalQ M q args).Nonempty :=
  ⟨execQ M.env M.db q args, execQ_mem_evalQ M q args⟩

end Totality

end Sqlemma
