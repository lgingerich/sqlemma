module

public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.SetOp

/-!
# A set operation on the right side of a dependent join: the law

Soundness of `depJoinSetOp` (`Rewrite/DepJoinPush.lean`; `SPEC.md` §6.5, §8.2 item
2, §12 M3.4): over a left input `l` unique on all its columns and deterministic,
`l ⋈dep[TRUE] (r₁ op r₂)` equals `(l ⋈dep[TRUE] r₁) op (l ⋈dep[TRUE] r₂)`, for every
set operation `op`, `ALL` or not.

A set operation is decided one key class at a time. Every set operation but
`UNION ALL` returns, from its inputs' rows, a number of rows of each key that is a
function `φ` of the two inputs' counts of that key (`SetRep`): `UNION` `1` when
either is positive, `INTERSECT` and `EXCEPT` as `SPEC.md` §6.4 says. So it splits
over inputs whose keys are disjoint (`repOutcomes_add`), and commutes with a map
that is injective on keys (`repOutcomes_map`). Joined with the left row `x`, a
right row `y` becomes `x ++ y`, whose key is `x`'s key followed by `y`'s
(`Row.key_append`): `x ++ ·` is injective on keys, and the rows of two left rows
with different keys never share a key. With the left rows unique by key, the set
operation over every left row's rows is therefore the sum of the set operations
over each left row's rows (`evalListMap_both_join`), which is what the dependent
join computes.

`DISTINCT` is the distinct `UNION` with no rows, so the same argument gives the
soundness of `depJoinDistinct`: over a unique left input, `l ⋈dep[TRUE] (DISTINCT
r)` equals `DISTINCT (l ⋈dep[TRUE] r)` (`depJoin_distinct`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Keys of appended rows -/

/-- `HList.append` determines both of its parts. -/
theorem HList.append_inj {α : Type} {f : α → Type} :
    {as bs : List α} → {x x' : HList f as} → {y y' : HList f bs} →
    HList.append x y = HList.append x' y' → x = x' ∧ y = y'
  | [], _, .nil, .nil, _, _, h => ⟨rfl, h⟩
  | _ :: _, _, .cons _ _, .cons _ _, _, _, h => by
    injection h with _ _ hx hxs
    obtain ⟨rfl, rfl⟩ := HList.append_inj hxs
    exact ⟨by rw [hx], rfl⟩

/-- The key of a joined row is the left row's key followed by the right row's. -/
theorem Row.key_append {a b : Schema D} : (x : Row D a) → (y : Row D b) →
    Row.key (Row.append x y) = HList.append (Row.key x) (Row.key y)
  | .nil, _ => rfl
  | .cons _ xs, y => by
    simp only [Row.append, HList.append, Row.key, Row.key_append xs y]

/-- Joining with `x` keeps each key's count: the rows of `B` with key `k` are the
rows of `B` joined with `x` with key `x`'s key followed by `k`. -/
theorem count_key_map_append {a b : Schema D} (x : Row D a) (B : Bag D b) (k : RowKey D b) :
    ((B.map (Row.append x)).map Row.key).count (HList.append (Row.key x) k) =
      (B.map Row.key).count k := by
  rw [Multiset.map_map, show (Row.key ∘ Row.append x) = HList.append (Row.key x) ∘ Row.key from
    funext fun y => Row.key_append x y, ← Multiset.map_map,
    Multiset.count_map_eq_count' _ _ fun _ _ h => (HList.append_inj h).2]

/-- No row joined with `x` has a key that does not start with `x`'s key. -/
theorem count_key_map_append_of_ne {a b : Schema D} (x : Row D a) (B : Bag D b)
    {k : RowKey D (a ++ b)} (hk : ∀ k', k ≠ HList.append (Row.key x) k') :
    ((B.map (Row.append x)).map Row.key).count k = 0 := by
  refine Multiset.count_eq_zero.mpr fun hm => ?_
  obtain ⟨_, hr, rfl⟩ := Multiset.mem_map.mp hm
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hr
  exact hk (Row.key y) (Row.key_append x y)

/-! ## Set operations decided by key counts -/

/-- `out` is a result of a set operation that keeps, from the rows of `bl` (when
`left`) or of `bl + br`, `φ m n` rows of each key, where `m` and `n` are the key's
counts in `bl` and `br` (`SPEC.md` §6.4). -/
def SetRep {s : Schema D} (left : Bool) (φ : Nat → Nat → Nat) (bl br out : Bag D s) : Prop :=
  out ≤ (if left then bl else bl + br) ∧
  ∀ k : RowKey D s, (out.map Row.key).count k =
    φ ((bl.map Row.key).count k) ((br.map Row.key).count k)

/-- Every result `SetRep left φ bl br` allows. -/
def repOutcomes {s : Schema D} (left : Bool) (φ : Nat → Nat → Nat) (bl br : Bag D s) :
    Outcomes (Bag D s) :=
  { r | ∃ out, SetRep left φ bl br out ∧ r = .ok out }

/-- A count rule keeps no row of a key neither input has, and keeps at most as
many rows of a key as the source bag has. -/
structure CountRule (left : Bool) (φ : Nat → Nat → Nat) : Prop where
  zero : φ 0 0 = 0
  le : ∀ m n, φ m n ≤ (if left then m else m + n)

/-- The rows a set operation keeps from. -/
private theorem setRep_src_count {s : Schema D} (left : Bool) (bl br : Bag D s) (k : RowKey D s) :
    (((if left then bl else bl + br) : Bag D s).map Row.key).count k =
      if left then (bl.map Row.key).count k
      else (bl.map Row.key).count k + (br.map Row.key).count k := by
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, Multiset.map_add, Multiset.count_add]

/-- A row of the rows a set operation keeps from has its key in one of the inputs. -/
private theorem count_pos_of_mem_src {s : Schema D} {left : Bool} {bl br : Bag D s} {r : Row D s}
    (hr : r ∈ (if left then bl else bl + br)) :
    0 < ((bl + br).map Row.key).count (Row.key r) := by
  refine Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ ?_)
  cases left
  · exact hr
  · exact Multiset.mem_add.mpr (.inl hr)

/-- A set operation decided by a count rule has a result. -/
theorem repOutcomes_nonempty {left : Bool} {φ : Nat → Nat → Nat} (hφ : CountRule left φ)
    {s : Schema D} (bl br : Bag D s) : (repOutcomes left φ bl br).Nonempty := by
  obtain ⟨out, hle, hcnt⟩ := exists_subbag_with_key_counts (if left then bl else bl + br)
    (fun k => φ ((bl.map Row.key).count k) ((br.map Row.key).count k)) fun k => by
      rw [setRep_src_count]
      exact hφ.le _ _
  exact ⟨.ok out, out, ⟨hle, hcnt⟩, rfl⟩

/-- A set operation decided by a count rule over no rows returns no rows. -/
theorem repOutcomes_zero {left : Bool} {φ : Nat → Nat → Nat} (hφ : CountRule left φ)
    {s : Schema D} : repOutcomes left φ (0 : Bag D s) 0 = Outcomes.pure 0 := by
  ext r
  simp only [repOutcomes, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨out, ⟨hmem, -⟩, rfl⟩
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hmem
    · exact congrArg Outcome.ok (Multiset.le_zero.mp hmem)
    · exact congrArg Outcome.ok (Multiset.le_zero.mp hmem)
  · rintro rfl
    refine ⟨0, ⟨Multiset.zero_le _, fun k => ?_⟩, rfl⟩
    simp only [Multiset.map_zero, Multiset.count_zero, hφ.zero]

/-- Two bags no key of which is in both. -/
def KeysDisjoint {s : Schema D} (X Y : Bag D s) : Prop :=
  ∀ k : RowKey D s, (X.map Row.key).count k = 0 ∨ (Y.map Row.key).count k = 0

/-- The rows of a bag whose key satisfies `P`, counted by key. -/
private theorem count_key_filter {s : Schema D} (out : Bag D s) (P : RowKey D s → Prop)
    [DecidablePred P] (k : RowKey D s) :
    ((out.filter fun r => P (Row.key r)).map Row.key).count k =
      if P k then (out.map Row.key).count k else 0 := by
  rw [show (out.filter fun r => P (Row.key r)) = out.filter (P ∘ Row.key) from rfl,
    ← Multiset.filter_map, Multiset.count_filter]

/-- The counts a count rule gives the rows of one side of key-disjoint inputs. -/
private theorem count_split {φ : Nat → Nat → Nat} (hφ0 : φ 0 0 = 0) {cu cv cw cz : Nat}
    (h : (cu = 0 ∧ cv = 0) ∨ (cw = 0 ∧ cz = 0)) :
    (if 0 < cu + cv then φ (cu + cw) (cv + cz) else 0) = φ cu cv ∧
      (if ¬ 0 < cu + cv then φ (cu + cw) (cv + cz) else 0) = φ cw cz := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [add_zero, zero_add, Nat.lt_irrefl, ↓reduceIte, not_false_eq_true, hφ0, and_self]
  · by_cases hp : 0 < cu + cv
    · simp only [hp, ↓reduceIte, not_true_eq_false, add_zero, hφ0, and_self]
    · have hu : cu = 0 := by omega
      have hv : cv = 0 := by omega
      simp only [hu, hv, add_zero, Nat.lt_irrefl, ↓reduceIte, not_false_eq_true, hφ0, and_self]

/-- A set operation decided by a count rule over inputs whose keys are disjoint
from those of two other inputs splits into the two set operations. -/
theorem setRep_add_iff {left : Bool} {φ : Nat → Nat → Nat} (hφ : CountRule left φ)
    {s : Schema D} {u v w z out : Bag D s} (hd : KeysDisjoint (u + v) (w + z)) :
    SetRep left φ (u + w) (v + z) out ↔
      ∃ o₁ o₂, out = o₁ + o₂ ∧ SetRep left φ u v o₁ ∧ SetRep left φ w z o₂ := by
  have hsrc : ((if left then u + w else u + w + (v + z)) : Bag D s) =
      (if left then u else u + v) + (if left then w else w + z) := by
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, add_add_add_comm]
    · rfl
  -- Each key is absent from one side.
  have hk : ∀ k, ((u.map Row.key).count k = 0 ∧ (v.map Row.key).count k = 0) ∨
      ((w.map Row.key).count k = 0 ∧ (z.map Row.key).count k = 0) := fun k => by
    rcases hd k with h | h <;> simp only [Multiset.map_add, Multiset.count_add] at h <;> omega
  constructor
  · rintro ⟨hmem, hcnt⟩
    let P : RowKey D s → Prop := fun k => 0 < ((u + v).map Row.key).count k
    refine ⟨out.filter fun r => P (Row.key r), out.filter fun r => ¬ P (Row.key r),
      (Multiset.filter_add_not _ _).symm, ⟨?_, fun k => ?_⟩, ⟨?_, fun k => ?_⟩⟩
    · rw [Multiset.le_iff_count]
      intro r
      by_cases hP : P (Row.key r)
      · have hle : (out.filter fun r => P (Row.key r)).count r ≤ out.count r :=
          Multiset.le_iff_count.mp (Multiset.filter_le _ out) r
        have hout : out.count r ≤
            ((if left then u else u + v) + (if left then w else w + z)).count r := by
          rw [← hsrc]; exact Multiset.le_iff_count.mp hmem r
        have hzero : (if left then w else w + z).count r = 0 :=
          Multiset.count_eq_zero.mpr fun hwz => by
            have := count_pos_of_mem_src hwz
            rcases hd (Row.key r) with h0 | h0 <;> omega
        rw [Multiset.count_add, hzero, add_zero] at hout
        omega
      · have hzero : (out.filter fun r => P (Row.key r)).count r = 0 :=
          Multiset.count_eq_zero.mpr fun hr => hP (Multiset.mem_filter.mp hr).2
        omega
    · refine (count_key_filter out P k).trans ?_
      rw [hcnt k]
      simp only [P, Multiset.map_add, Multiset.count_add]
      exact (count_split hφ.zero (hk k)).1
    · rw [Multiset.le_iff_count]
      intro r
      by_cases hP : P (Row.key r)
      · have hzero : (out.filter fun r => ¬ P (Row.key r)).count r = 0 :=
          Multiset.count_eq_zero.mpr fun hr => (Multiset.mem_filter.mp hr).2 hP
        omega
      · have hle : (out.filter fun r => ¬ P (Row.key r)).count r ≤ out.count r :=
          Multiset.le_iff_count.mp (Multiset.filter_le _ out) r
        have hout : out.count r ≤
            ((if left then u else u + v) + (if left then w else w + z)).count r := by
          rw [← hsrc]; exact Multiset.le_iff_count.mp hmem r
        have hzero : (if left then u else u + v).count r = 0 :=
          Multiset.count_eq_zero.mpr fun huv => hP (count_pos_of_mem_src huv)
        rw [Multiset.count_add, hzero, zero_add] at hout
        omega
    · refine (count_key_filter out (fun k => ¬ P k) k).trans ?_
      rw [hcnt k]
      simp only [P, Multiset.map_add, Multiset.count_add]
      exact (count_split hφ.zero (hk k)).2
  · rintro ⟨o₁, o₂, rfl, ⟨hm₁, hc₁⟩, ⟨hm₂, hc₂⟩⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [hsrc]; exact add_le_add hm₁ hm₂
    · rw [Multiset.map_add, Multiset.count_add, hc₁ k, hc₂ k]
      simp only [Multiset.map_add, Multiset.count_add]
      rcases hk k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, add_zero, zero_add, hφ.zero]

/-- A set operation decided by a count rule over inputs whose keys are disjoint
from those of two other inputs is the sum of the two set operations. -/
theorem repOutcomes_add {left : Bool} {φ : Nat → Nat → Nat} (hφ : CountRule left φ)
    {s : Schema D} {u v w z : Bag D s} (hd : KeysDisjoint (u + v) (w + z)) :
    repOutcomes left φ (u + w) (v + z) =
      Outcomes.both (repOutcomes left φ u v) (repOutcomes left φ w z) fun o₁ o₂ =>
        Outcomes.pure (o₁ + o₂) := by
  ext r
  simp only [repOutcomes, Set.mem_ofPred_eq, setRep_add_iff hφ hd]
  constructor
  · rintro ⟨_, ⟨o₁, o₂, rfl, h₁, h₂⟩, rfl⟩
    exact ⟨.ok o₁, ⟨o₁, h₁, rfl⟩, .ok o₂, ⟨o₂, h₂, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨o₁, h₁, rfl⟩, _, ⟨o₂, h₂, rfl⟩, hm⟩
    exact ⟨o₁ + o₂, ⟨o₁, o₂, rfl, h₁, h₂⟩, hm⟩

/-- A set operation decided by a count rule commutes with joining every row with
`x`, which maps keys injectively. -/
theorem repOutcomes_map {left : Bool} {φ : Nat → Nat → Nat} (hφ : CountRule left φ)
    {a b : Schema D} (x : Row D a) (u v : Bag D b) :
    repOutcomes left φ (u.map (Row.append x)) (v.map (Row.append x)) =
      (repOutcomes left φ u v).map (Multiset.map (Row.append x)) := by
  have hsrc : ∀ B₁ B₂ : Bag D b, ((if left then B₁.map (Row.append x) else
      B₁.map (Row.append x) + B₂.map (Row.append x)) : Bag D (a ++ b)) =
      (if left then B₁ else B₁ + B₂).map (Row.append x) := fun B₁ B₂ => by
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, Multiset.map_add]
    · rfl
  -- The counts of every key of a joined row, and of every other key.
  have hcount : ∀ (B : Bag D b) (o : Bag D b) (k : RowKey D (a ++ b)),
      (∀ k', (o.map Row.key).count k' = φ ((u.map Row.key).count k') ((v.map Row.key).count k')) →
      ((o.map (Row.append x)).map Row.key).count k =
        φ (((u.map (Row.append x)).map Row.key).count k)
          (((v.map (Row.append x)).map Row.key).count k) := fun _ o k ho => by
    by_cases hk : ∃ k', k = HList.append (Row.key x) k'
    · obtain ⟨k', rfl⟩ := hk
      simp only [count_key_map_append, ho k']
    · have hne : ∀ k', k ≠ HList.append (Row.key x) k' := fun k' h => hk ⟨k', h⟩
      simp only [count_key_map_append_of_ne x _ hne, hφ.zero]
  ext r
  simp only [repOutcomes, Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨out, ⟨hmem, hcnt⟩, rfl⟩
    -- Every row of `out` is a row joined with `x`: split it back.
    rw [hsrc] at hmem
    have hback : ∀ r ∈ out, Row.append x (Row.split r).2 = r := fun r hr => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hmem hr)
      rw [Row.split_append]
    have hout : (out.map fun r => (Row.split r).2).map (Row.append x) = out := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun r hr => hback r hr).trans (Multiset.map_id out)
    have hinj : Function.Injective (Row.append (b := b) x) := fun y₁ y₂ h => by
      have := congrArg (fun r => (Row.split r).2) h
      simpa only [Row.split_append] using this
    refine ⟨.ok (out.map fun r => (Row.split r).2), ⟨_, ⟨?_, fun k => ?_⟩, rfl⟩, ?_⟩
    · rw [Multiset.le_iff_count]
      intro y
      have h1 := Multiset.le_iff_count.mp hmem (Row.append x y)
      rw [← hout, Multiset.count_map_eq_count' _ _ hinj, Multiset.count_map_eq_count' _ _ hinj] at h1
      exact h1
    · rw [← count_key_map_append x, hout, hcnt, count_key_map_append, count_key_map_append]
    · exact congrArg Outcome.ok hout.symm
  · rintro ⟨_, ⟨o, ⟨hmem, hcnt⟩, rfl⟩, rfl⟩
    refine ⟨o.map (Row.append x), ⟨?_, fun k => hcount o o k hcnt⟩, rfl⟩
    rw [hsrc]
    exact Multiset.map_le_map hmem

/-! ## Every set operation -/

/-- `UNION`'s count rule: one row of each key either input has. -/
def unionCount (m n : Nat) : Nat := if 0 < m + n then 1 else 0

/-- `INTERSECT [ALL]`'s count rule (`IsIntersectRep`). -/
def intersectCount (all : Bool) (m n : Nat) : Nat :=
  if all then min m n else if m > 0 ∧ n > 0 then 1 else 0

/-- `EXCEPT [ALL]`'s count rule (`IsExceptRep`). -/
def exceptCount (all : Bool) (m n : Nat) : Nat :=
  if all then m - n else if m > 0 ∧ n = 0 then 1 else 0

/-- `UNION`'s count rule is a count rule. -/
theorem unionCount_rule : CountRule false unionCount :=
  ⟨rfl, fun m n => by
    simp only [unionCount, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega⟩

/-- `INTERSECT [ALL]`'s count rule is a count rule. -/
theorem intersectCount_rule (all : Bool) : CountRule false (intersectCount all) :=
  ⟨by cases all <;> rfl, fun m n => by
    simp only [intersectCount, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega⟩

/-- `EXCEPT [ALL]`'s count rule is a count rule. -/
theorem exceptCount_rule (all : Bool) : CountRule true (exceptCount all) :=
  ⟨by cases all <;> rfl, fun m n => by
    simp only [exceptCount, ↓reduceIte]
    split_ifs <;> omega⟩

/-- `DISTINCT` of `u + v` keeps one row of each key either has. -/
theorem isDistinctRep_add_iff {s : Schema D} {u v out : Bag D s} :
    IsDistinctRep (u + v) out ↔ SetRep false unionCount u v out := by
  have hcnt : ∀ k, ((u + v).map Row.key).count k = (u.map Row.key).count k + (v.map Row.key).count k :=
    fun k => by rw [Multiset.map_add, Multiset.count_add]
  constructor
  · rintro ⟨hsub, hnd, hcov⟩
    refine ⟨isDistinctRep_le ⟨hsub, hnd, hcov⟩, fun k => ?_⟩
    simp only [unionCount, ← hcnt]
    split
    · rename_i hpos
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      exact Multiset.count_eq_one_of_mem hnd (hcov r hr)
    · rename_i hpos
      refine Multiset.count_eq_zero.mpr fun hk => hpos ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
      exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ (hsub r hr))
  · rintro ⟨hsub, hc⟩
    refine ⟨fun r hr => Multiset.mem_of_le hsub hr, Multiset.nodup_iff_count_le_one.mpr fun k => ?_,
      fun r hr => ?_⟩
    · rw [hc k]; simp only [unionCount]; split <;> omega
    · have hpos : 0 < ((u + v).map Row.key).count (Row.key r) :=
        Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hr)
      have h1 := hc (Row.key r)
      simp only [unionCount, ← hcnt, hpos, ↓reduceIte] at h1
      exact Multiset.count_pos.mp (by omega)

/-- The outcomes of a set operation on the bags of its two inputs: the `setOp`
clauses of `eval`. -/
def setOpOutcomes {s : Schema D} : SetOp → Bool → Bag D s → Bag D s → Outcomes (Bag D s)
  | .union, true, u, v => Outcomes.pure (u + v)
  | .union, false, u, v => distinctOutcomes (u + v)
  | .intersect, all, u, v => intersectOutcomes all u v
  | .except, all, u, v => exceptOutcomes all u v

/-- `eval` of a set operation combines its inputs' outcomes by `setOpOutcomes`. -/
theorem eval_setOp (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D} (op : SetOp)
    (all : Bool) (l r : Plan D Γ s) :
    eval M ρ (.setOp op all l r) = Outcomes.both (eval M ρ l) (eval M ρ r) (setOpOutcomes op all) := by
  cases op <;> cases all <;> rfl

/-- Every set operation but `UNION ALL` is decided by a count rule. -/
private theorem setOpOutcomes_eq_rep {op : SetOp} {all : Bool} (h : ¬ (op = .union ∧ all = true)) :
    ∃ left φ, CountRule left φ ∧
      ∀ (s : Schema D) (u v : Bag D s), setOpOutcomes op all u v = repOutcomes left φ u v := by
  cases op with
  | union =>
    cases all with
    | true => exact absurd ⟨rfl, rfl⟩ h
    | false =>
      refine ⟨false, unionCount, unionCount_rule, fun s u v => ?_⟩
      ext r
      simp only [setOpOutcomes, distinctOutcomes, repOutcomes, Set.mem_ofPred_eq, isDistinctRep_add_iff]
  | intersect => exact ⟨false, intersectCount all, intersectCount_rule all, fun _ _ _ => rfl⟩
  | except => exact ⟨true, exceptCount all, exceptCount_rule all, fun _ _ _ => rfl⟩

/-- A set operation has a result. -/
theorem setOpOutcomes_nonempty {s : Schema D} (op : SetOp) (all : Bool) (u v : Bag D s) :
    (setOpOutcomes op all u v).Nonempty := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl⟩
  · obtain ⟨left, φ, hφ, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq]
    exact repOutcomes_nonempty hφ u v

/-- A set operation over no rows returns no rows. -/
theorem setOpOutcomes_zero {s : Schema D} (op : SetOp) (all : Bool) :
    setOpOutcomes op all (0 : Bag D s) 0 = Outcomes.pure 0 := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨left, φ, hφ, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq]
    exact repOutcomes_zero hφ

/-- A set operation commutes with joining every row with `x`. -/
theorem setOpOutcomes_map {a b : Schema D} (op : SetOp) (all : Bool) (x : Row D a) (u v : Bag D b) :
    setOpOutcomes op all (u.map (Row.append x)) (v.map (Row.append x)) =
      (setOpOutcomes op all u v).map (Multiset.map (Row.append x)) := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    simp only [setOpOutcomes, Outcomes.map_pure, Multiset.map_add]
  · obtain ⟨left, φ, hφ, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq, heq]
    exact repOutcomes_map hφ x u v

/-- A set operation over inputs whose keys are disjoint from those of two other
inputs is the sum of the two set operations. -/
theorem setOpOutcomes_add {s : Schema D} (op : SetOp) (all : Bool) {u v w z : Bag D s}
    (hd : KeysDisjoint (u + v) (w + z)) :
    setOpOutcomes op all (u + w) (v + z) =
      Outcomes.both (setOpOutcomes op all u v) (setOpOutcomes op all w z) fun o₁ o₂ =>
        Outcomes.pure (o₁ + o₂) := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    simp only [setOpOutcomes, Outcomes.both_pure_left, Outcomes.bind_pure, add_add_add_comm]
  · obtain ⟨left, φ, hφ, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq, heq, heq]
    exact repOutcomes_add hφ hd

/-- A set operation never raises an error. -/
private theorem setOpOutcomes_noerr {s : Schema D} (op : SetOp) (all : Bool) (u v : Bag D s) :
    .err ∉ setOpOutcomes op all u v := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    exact Outcomes.error_not_mem_pure _
  · obtain ⟨left, φ, _, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq]
    rintro ⟨_, _, h⟩; cases h

/-- A set operation never diverges. -/
private theorem setOpOutcomes_nodiv {s : Schema D} (op : SetOp) (all : Bool) (u v : Bag D s) :
    .diverge ∉ setOpOutcomes op all u v := by
  by_cases h : op = .union ∧ all = true
  · obtain ⟨rfl, rfl⟩ := h
    exact Outcomes.diverge_not_mem_pure _
  · obtain ⟨left, φ, _, heq⟩ := setOpOutcomes_eq_rep (D := D) h
    rw [heq]
    rintro ⟨_, _, h⟩; cases h

/-! ## Four outcome sets, paired two ways -/

/-- Outcome of pairing two outcomes under symmetric `Outcomes.both`. -/
def Outcomes.pairMatch {α β : Type} : Outcome α → Outcome β → Outcome (α × β) → Prop
  | .ok a, .ok b, r => r = .ok (a, b)
  | .err, .diverge, r | .diverge, .err, r => r = .err ∨ r = .diverge
  | .err, _, r | _, .err, r => r = .err
  | .diverge, _, r | _, .diverge, r => r = .diverge

/-- The outcomes of pairing two outcome sets are characterized by `pairMatch`. -/
theorem Outcomes.mem_both_pair {α β : Type} {ox : Outcomes α} {oy : Outcomes β}
    {r : Outcome (α × β)} :
    r ∈ Outcomes.both ox oy (fun a b => Outcomes.pure (a, b)) ↔
      ∃ rx ∈ ox, ∃ ry ∈ oy, Outcomes.pairMatch rx ry r := by
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> exact hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> exact hm

private theorem Outcomes.pairMatch_nonempty {α β : Type} (rx : Outcome α) (ry : Outcome β) :
    ∃ r, Outcomes.pairMatch rx ry r := by
  cases rx <;> cases ry
  · exact ⟨.ok (_, _), rfl⟩
  · exact ⟨.err, rfl⟩
  · exact ⟨.diverge, rfl⟩
  · exact ⟨.err, rfl⟩
  · exact ⟨.err, rfl⟩
  · exact ⟨.err, Or.inl rfl⟩
  · exact ⟨.diverge, rfl⟩
  · exact ⟨.err, Or.inl rfl⟩
  · exact ⟨.diverge, rfl⟩

private theorem Outcomes.pairMatch_err_iff {α β : Type} {rx : Outcome α} {ry : Outcome β} :
    Outcomes.pairMatch rx ry .err ↔ rx = .err ∨ ry = .err := by
  cases rx <;> cases ry <;> simp [Outcomes.pairMatch]

private theorem Outcomes.pairMatch_diverge_iff {α β : Type} {rx : Outcome α} {ry : Outcome β} :
    Outcomes.pairMatch rx ry .diverge ↔ rx = .diverge ∨ ry = .diverge := by
  cases rx <;> cases ry <;> simp [Outcomes.pairMatch]

private theorem Outcomes.pairMatch_ok_iff {α β : Type} {rx : Outcome α} {ry : Outcome β} {p : α × β} :
    Outcomes.pairMatch rx ry (.ok p) ↔ rx = .ok p.1 ∧ ry = .ok p.2 := by
  cases rx <;> cases ry <;> simp [Outcomes.pairMatch, Prod.ext_iff, eq_comm]

/-- Combining two outcome sets is pairing them, then combining each pair. -/
theorem Outcomes.both_eq_bind_pair {α β γ : Type} (ox : Outcomes α) (oy : Outcomes β)
    (g : α → β → Outcomes γ) :
    Outcomes.both ox oy g =
      (Outcomes.both ox oy fun a b => Outcomes.pure (a, b)).bind fun p => g p.1 p.2 := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | err =>
      cases ry with
      | diverge =>
        rcases hm with rfl | rfl
        · exact Or.inl ⟨rfl, .err, hrx, .diverge, hry, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .err, hrx, .diverge, hry, Or.inr rfl⟩)
      | err => exact Or.inl ⟨hm, .err, hrx, .err, hry, rfl⟩
      | ok b => exact Or.inl ⟨hm, .err, hrx, .ok b, hry, rfl⟩
    | diverge =>
      cases ry with
      | err =>
        rcases hm with rfl | rfl
        · exact Or.inl ⟨rfl, .diverge, hrx, .err, hry, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, .diverge, hrx, .err, hry, Or.inr rfl⟩)
      | diverge => exact Or.inr (Or.inl ⟨hm, .diverge, hrx, .diverge, hry, rfl⟩)
      | ok b => exact Or.inr (Or.inl ⟨hm, .diverge, hrx, .ok b, hry, rfl⟩)
    | ok a =>
      cases ry with
      | err => exact Or.inl ⟨hm, .ok a, hrx, .err, hry, rfl⟩
      | diverge => exact Or.inr (Or.inl ⟨hm, .ok a, hrx, .diverge, hry, rfl⟩)
      | ok b => exact Or.inr (Or.inr ⟨(a, b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, hm⟩)
  · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨p, hp, hr⟩)
    · obtain ⟨rx, hrx, ry, hry, he⟩ := Outcomes.mem_both_pair.mp hp
      refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | rfl | exact Or.inl rfl | exact absurd he (by simp [Outcomes.pairMatch])
    · obtain ⟨rx, hrx, ry, hry, he⟩ := Outcomes.mem_both_pair.mp hp
      refine ⟨rx, hrx, ry, hry, ?_⟩
      cases rx <;> cases ry <;> first | rfl | exact Or.inr rfl | exact absurd he (by simp [Outcomes.pairMatch])
    · obtain ⟨rx, hrx, ry, hry, he⟩ := Outcomes.mem_both_pair.mp hp
      obtain ⟨rfl, rfl⟩ := Outcomes.pairMatch_ok_iff.mp he
      exact ⟨_, hrx, _, hry, hr⟩

/-- Symmetric 4-way outcome combination: when all four inputs succeed, apply `h`;
otherwise `.err` is emitted if any input is `.err` and `.diverge` is emitted if
any input is `.diverge`. -/
private def Outcomes.quadMatch {α β γ δ ε : Type} (h : α × β → γ × δ → Outcomes ε)
    (ra : Outcome α) (rb : Outcome β) (rc : Outcome γ) (rd : Outcome δ) (r : Outcome ε) : Prop :=
  (∃ a b c d, ra = .ok a ∧ rb = .ok b ∧ rc = .ok c ∧ rd = .ok d ∧ r ∈ h (a, b) (c, d)) ∨
  (r = .err ∧ (ra = .err ∨ rb = .err ∨ rc = .err ∨ rd = .err)) ∨
  (r = .diverge ∧ (ra = .diverge ∨ rb = .diverge ∨ rc = .diverge ∨ rd = .diverge))

private theorem Outcomes.mem_both_pair_both {α β γ δ ε : Type}
    {oa : Outcomes α} {ob : Outcomes β} {oc : Outcomes γ} {od : Outcomes δ}
    {h : α × β → γ × δ → Outcomes ε} {r : Outcome ε} :
    r ∈ Outcomes.both (Outcomes.both oa ob fun a b => Outcomes.pure (a, b))
        (Outcomes.both oc od fun c d => Outcomes.pure (c, d)) h ↔
      ∃ ra ∈ oa, ∃ rb ∈ ob, ∃ rc ∈ oc, ∃ rd ∈ od, Outcomes.quadMatch h ra rb rc rd r := by
  constructor
  · rintro ⟨rab, hab, rcd, hcd, hm⟩
    obtain ⟨ra, hra, rb, hrb, hm₁⟩ := Outcomes.mem_both_pair.mp hab
    obtain ⟨rc, hrc, rd, hrd, hm₂⟩ := Outcomes.mem_both_pair.mp hcd
    refine ⟨ra, hra, rb, hrb, rc, hrc, rd, hrd, ?_⟩
    cases rab with
    | ok p =>
      obtain ⟨rfl, rfl⟩ := Outcomes.pairMatch_ok_iff.mp hm₁
      cases rcd with
      | ok q =>
        obtain ⟨rfl, rfl⟩ := Outcomes.pairMatch_ok_iff.mp hm₂
        exact Or.inl ⟨p.1, p.2, q.1, q.2, rfl, rfl, rfl, rfl, hm⟩
      | err =>
        have hcd_e := Outcomes.pairMatch_err_iff.mp hm₂
        exact Or.inr (Or.inl ⟨hm, Or.inr (Or.inr hcd_e)⟩)
      | diverge =>
        have hcd_d := Outcomes.pairMatch_diverge_iff.mp hm₂
        exact Or.inr (Or.inr ⟨hm, Or.inr (Or.inr hcd_d)⟩)
    | err =>
      have hab_e := Outcomes.pairMatch_err_iff.mp hm₁
      cases rcd with
      | diverge =>
        have hcd_d := Outcomes.pairMatch_diverge_iff.mp hm₂
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, hab_e.imp id Or.inl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr hcd_d)⟩)
      | err => exact Or.inr (Or.inl ⟨hm, hab_e.imp id Or.inl⟩)
      | ok _ => exact Or.inr (Or.inl ⟨hm, hab_e.imp id Or.inl⟩)
    | diverge =>
      have hab_d := Outcomes.pairMatch_diverge_iff.mp hm₁
      cases rcd with
      | err =>
        have hcd_e := Outcomes.pairMatch_err_iff.mp hm₂
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr hcd_e)⟩)
        · exact Or.inr (Or.inr ⟨rfl, hab_d.imp id Or.inl⟩)
      | diverge => exact Or.inr (Or.inr ⟨hm, hab_d.imp id Or.inl⟩)
      | ok _ => exact Or.inr (Or.inr ⟨hm, hab_d.imp id Or.inl⟩)
  · rintro ⟨ra, hra, rb, hrb, rc, hrc, rd, hrd, hq⟩
    rcases hq with ⟨a, b, c, d, rfl, rfl, rfl, rfl, hr⟩ | ⟨rfl, he⟩ | ⟨rfl, hd⟩
    · exact ⟨.ok (a, b), Outcomes.mem_both_pair.mpr ⟨.ok a, hra, .ok b, hrb, rfl⟩,
        .ok (c, d), Outcomes.mem_both_pair.mpr ⟨.ok c, hrc, .ok d, hrd, rfl⟩, hr⟩
    · rcases he with h | h | h | h
      · obtain ⟨rcd, hcd⟩ := Outcomes.pairMatch_nonempty rc rd
        exact ⟨.err, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, Outcomes.pairMatch_err_iff.mpr (.inl h)⟩,
          rcd, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, hcd⟩, by cases rcd <;> first | rfl | exact Or.inl rfl⟩
      · obtain ⟨rcd, hcd⟩ := Outcomes.pairMatch_nonempty rc rd
        exact ⟨.err, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, Outcomes.pairMatch_err_iff.mpr (.inr h)⟩,
          rcd, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, hcd⟩, by cases rcd <;> first | rfl | exact Or.inl rfl⟩
      · obtain ⟨rab, hab⟩ := Outcomes.pairMatch_nonempty ra rb
        exact ⟨rab, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, hab⟩,
          .err, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, Outcomes.pairMatch_err_iff.mpr (.inl h)⟩,
          by cases rab <;> first | rfl | exact Or.inl rfl⟩
      · obtain ⟨rab, hab⟩ := Outcomes.pairMatch_nonempty ra rb
        exact ⟨rab, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, hab⟩,
          .err, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, Outcomes.pairMatch_err_iff.mpr (.inr h)⟩,
          by cases rab <;> first | rfl | exact Or.inl rfl⟩
    · rcases hd with h | h | h | h
      · obtain ⟨rcd, hcd⟩ := Outcomes.pairMatch_nonempty rc rd
        exact ⟨.diverge, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, Outcomes.pairMatch_diverge_iff.mpr (.inl h)⟩,
          rcd, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, hcd⟩, by cases rcd <;> first | rfl | exact Or.inr rfl⟩
      · obtain ⟨rcd, hcd⟩ := Outcomes.pairMatch_nonempty rc rd
        exact ⟨.diverge, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, Outcomes.pairMatch_diverge_iff.mpr (.inr h)⟩,
          rcd, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, hcd⟩, by cases rcd <;> first | rfl | exact Or.inr rfl⟩
      · obtain ⟨rab, hab⟩ := Outcomes.pairMatch_nonempty ra rb
        exact ⟨rab, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, hab⟩,
          .diverge, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, Outcomes.pairMatch_diverge_iff.mpr (.inl h)⟩,
          by cases rab <;> first | rfl | exact Or.inr rfl⟩
      · obtain ⟨rab, hab⟩ := Outcomes.pairMatch_nonempty ra rb
        exact ⟨rab, Outcomes.mem_both_pair.mpr ⟨ra, hra, rb, hrb, hab⟩,
          .diverge, Outcomes.mem_both_pair.mpr ⟨rc, hrc, rd, hrd, Outcomes.pairMatch_diverge_iff.mpr (.inr h)⟩,
          by cases rab <;> first | rfl | exact Or.inr rfl⟩

/-- Four outcome sets paired as `(a, b)` and `(c, d)`, or as `(a, c)` and `(b, d)`:
the same choices of one outcome from each. -/
theorem Outcomes.both_pair_shuffle {α β γ δ ε : Type} (oa : Outcomes α) (ob : Outcomes β)
    (oc : Outcomes γ) (od : Outcomes δ) (h : α × β → γ × δ → Outcomes ε) :
    Outcomes.both (Outcomes.both oa ob fun a b => Outcomes.pure (a, b))
        (Outcomes.both oc od fun c d => Outcomes.pure (c, d)) h =
      Outcomes.both (Outcomes.both oa oc fun a c => Outcomes.pure (a, c))
        (Outcomes.both ob od fun b d => Outcomes.pure (b, d)) fun p q => h (p.1, q.1) (p.2, q.2) := by
  ext r
  rw [Outcomes.mem_both_pair_both, Outcomes.mem_both_pair_both]
  constructor
  · rintro ⟨ra, hra, rb, hrb, rc, hrc, rd, hrd, hq⟩
    refine ⟨ra, hra, rc, hrc, rb, hrb, rd, hrd, ?_⟩
    rcases hq with ⟨a, b, c, d, rfl, rfl, rfl, rfl, hr⟩ | ⟨rfl, he⟩ | ⟨rfl, hd⟩
    · exact Or.inl ⟨a, c, b, d, rfl, rfl, rfl, rfl, hr⟩
    · exact Or.inr (Or.inl ⟨rfl, by tauto⟩)
    · exact Or.inr (Or.inr ⟨rfl, by tauto⟩)
  · rintro ⟨ra, hra, rc, hrc, rb, hrb, rd, hrd, hq⟩
    refine ⟨ra, hra, rb, hrb, rc, hrc, rd, hrd, ?_⟩
    rcases hq with ⟨a, c, b, d, rfl, rfl, rfl, rfl, hr⟩ | ⟨rfl, he⟩ | ⟨rfl, hd⟩
    · exact Or.inl ⟨a, b, c, d, rfl, rfl, rfl, rfl, hr⟩
    · exact Or.inr (Or.inl ⟨rfl, by tauto⟩)
    · exact Or.inr (Or.inr ⟨rfl, by tauto⟩)

/-- An error-free, terminating operation `S` that splits over sums (`hadd`) can be
applied to the sums of four outcome sets taken two ways: `S` of `a`'s and `b`'s
outcomes plus `S` of `c`'s and `d`'s, or `S` of `a + c` and `b + d`. -/
theorem Outcomes.both_interchange {α : Type} [Add α] {oa ob oc od : Outcomes α}
    (S : α → α → Outcomes α) (hS : ∀ u v, (S u v).Nonempty)
    (hS_noerr : ∀ u v, .err ∉ S u v) (hS_nodiv : ∀ u v, .diverge ∉ S u v)
    (hadd : ∀ u v w z, .ok u ∈ oa → .ok v ∈ ob → .ok w ∈ oc → .ok z ∈ od →
      S (u + w) (v + z) = Outcomes.both (S u v) (S w z) fun o₁ o₂ => Outcomes.pure (o₁ + o₂)) :
    Outcomes.both (Outcomes.both oa ob S) (Outcomes.both oc od S)
        (fun o₁ o₂ => Outcomes.pure (o₁ + o₂)) =
      Outcomes.both (Outcomes.both oa oc fun u w => Outcomes.pure (u + w))
        (Outcomes.both ob od fun v z => Outcomes.pure (v + z)) S := by
  have hmap : ∀ (ox oy : Outcomes α), (Outcomes.both ox oy fun u w => Outcomes.pure (u + w)) =
      (Outcomes.both ox oy fun a b => Outcomes.pure (a, b)).map fun p => p.1 + p.2 := fun ox oy => by
    rw [Outcomes.map_both]
    simp only [Outcomes.map_pure]
  rw [Outcomes.both_eq_bind_pair oa ob S, Outcomes.both_eq_bind_pair oc od S,
    Outcomes.both_bind_bind (f := fun p : α × α => S p.1 p.2) (g := fun p : α × α => S p.1 p.2)
      _ (fun p => hS p.1 p.2) (fun p => hS p.1 p.2)
      (fun _ p _ => hS_noerr p.1 p.2) (fun _ p _ => hS_nodiv p.1 p.2)
      (fun _ p _ => hS_noerr p.1 p.2) (fun _ p _ => hS_nodiv p.1 p.2),
    Outcomes.both_pair_shuffle, hmap oa oc, hmap ob od, Outcomes.both_map_left,
    Outcomes.both_map_right]
  refine Outcomes.both_congr_mem fun p q hp hq => ?_
  obtain ⟨ra, hra, rc, hrc, hpe⟩ := Outcomes.mem_both_pair.mp hp
  obtain ⟨rb, hrb, rd, hrd, hqe⟩ := Outcomes.mem_both_pair.mp hq
  obtain ⟨rfl, rfl⟩ := Outcomes.pairMatch_ok_iff.mp hpe
  obtain ⟨rfl, rfl⟩ := Outcomes.pairMatch_ok_iff.mp hqe
  exact (hadd _ _ _ _ hra hrb hrc hrd).symm

/-! ## Every left row at once -/

/-- The sum of a list of bags. -/
def joinList {α : Type} (bs : List (Multiset α)) : Multiset α :=
  Multiset.join (bs : Multiset (Multiset α))

private theorem joinList_cons {α : Type} (B : Multiset α) (bs : List (Multiset α)) :
    joinList (B :: bs) = B + joinList bs := by
  rw [joinList, joinList, ← Multiset.cons_coe, Multiset.join_cons]

/-- Each row of the sum of per-left-row results whose rows each come from their
left row comes from one of the left rows. -/
private theorem rows_of_ok_mem_evalListMap {a b : Schema D}
    {G : Row D a → Outcomes (Bag D (a ++ b))}
    (hG : ∀ x B, .ok B ∈ G x → ∀ r ∈ B, ∃ y, r = Row.append x y) :
    ∀ {xs : List (Row D a)} {bs : List (Bag D (a ++ b))}, .ok bs ∈ evalListMap xs G →
      ∀ r ∈ joinList bs, ∃ x ∈ xs, ∃ y, r = Row.append x y
  | [], _, h => by
    cases Outcomes.ok_mem_pure.mp h
    exact fun r hr => absurd hr (Multiset.notMem_zero r)
  | x :: _, _, h => by
    obtain ⟨B, bs, hB, hbs, hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    intro r hr
    rw [joinList_cons, Multiset.mem_add] at hr
    rcases hr with hr | hr
    · obtain ⟨y, rfl⟩ := hG x B hB r hr
      exact ⟨x, List.mem_cons_self, y, rfl⟩
    · obtain ⟨x', hx', y, rfl⟩ := rows_of_ok_mem_evalListMap hG hbs r hr
      exact ⟨x', List.mem_cons_of_mem _ hx', y, rfl⟩

/-- The rows of a left row `x` and those of left rows with other keys share no key. -/
private theorem keysDisjoint_of_rows {a b : Schema D} {x : Row D a} {xs : List (Row D a)}
    (hx : Row.key x ∉ xs.map Row.key) {B C : Bag D (a ++ b)}
    (hB : ∀ r ∈ B, ∃ y, r = Row.append x y) (hC : ∀ r ∈ C, ∃ x' ∈ xs, ∃ y, r = Row.append x' y) :
    KeysDisjoint B C := by
  intro k
  by_cases h : (B.map Row.key).count k = 0
  · exact .inl h
  · refine .inr (Multiset.count_eq_zero.mpr fun hk => ?_)
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))
    obtain ⟨r', hr', hkr⟩ := Multiset.mem_map.mp hk
    obtain ⟨y, rfl⟩ := hB r hr
    obtain ⟨x', hx', y', rfl⟩ := hC r' hr'
    rw [Row.key_append, Row.key_append] at hkr
    exact hx (List.mem_map.mpr ⟨x', hx', (HList.append_inj hkr).1⟩)

/-- Over left rows with distinct keys, each giving its own rows (`G₁ x` and `G₂ x`,
rows joined with `x`), a set operation per left row, summed, is the set operation
of the sums. -/
theorem evalListMap_both_join {a b : Schema D} (op : SetOp) (all : Bool)
    {G₁ G₂ : Row D a → Outcomes (Bag D (a ++ b))}
    (hn₁ : ∀ x, (G₁ x).Nonempty) (hn₂ : ∀ x, (G₂ x).Nonempty)
    (hr₁ : ∀ x B, .ok B ∈ G₁ x → ∀ r ∈ B, ∃ y, r = Row.append x y)
    (hr₂ : ∀ x B, .ok B ∈ G₂ x → ∀ r ∈ B, ∃ y, r = Row.append x y) :
    ∀ xs : List (Row D a), (xs.map Row.key).Nodup →
      (evalListMap xs fun x => Outcomes.both (G₁ x) (G₂ x) (setOpOutcomes op all)).map joinList =
        Outcomes.both ((evalListMap xs G₁).map joinList) ((evalListMap xs G₂).map joinList)
          (setOpOutcomes op all)
  | [], _ => by
    simp only [evalListMap, Outcomes.map_pure, Outcomes.both_pure_left, Outcomes.bind_pure]
    exact (setOpOutcomes_zero op all).symm
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hcons : ∀ G : Row D a → Outcomes (Bag D (a ++ b)), (evalListMap (x :: xs) G).map joinList =
        Outcomes.both (G x) ((evalListMap xs G).map joinList) fun B m => Outcomes.pure (B + m) :=
      fun G => by
        rw [evalListMap, Outcomes.map_both, Outcomes.both_map_right]
        simp only [Outcomes.map_pure, joinList_cons]
    rw [hcons, hcons, hcons, evalListMap_both_join op all hn₁ hn₂ hr₁ hr₂ xs hnd.2]
    refine Outcomes.both_interchange _
      (fun u v => setOpOutcomes_nonempty op all u v) (fun u v => setOpOutcomes_noerr op all u v)
      (fun u v => setOpOutcomes_nodiv op all u v)
      fun u v w z hu hv hw hz => ?_
    obtain ⟨bw, hbw, rfl⟩ := Outcomes.ok_mem_map.mp hw
    obtain ⟨bz, hbz, rfl⟩ := Outcomes.ok_mem_map.mp hz
    refine setOpOutcomes_add op all (keysDisjoint_of_rows hnd.1 (fun r hr => ?_) fun r hr => ?_)
    · rcases Multiset.mem_add.mp hr with hr | hr
      · exact hr₁ x u hu r hr
      · exact hr₂ x v hv r hr
    · rcases Multiset.mem_add.mp hr with hr | hr
      · exact rows_of_ok_mem_evalListMap hr₁ hbw r hr
      · exact rows_of_ok_mem_evalListMap hr₂ hbz r hr

/-! ## The law -/

/-- An `inner` dependent join on `TRUE` pairs each left row with each row of its
right side, for each left row's own outcome of the right side. -/
theorem eval_depJoin_inner_true [LawfulDialect D] (M : Model D) {Γ : Ctx D} {a b : Schema D}
    (ρ : Valuation D Γ) (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) :
    eval M ρ (.depJoin .inner l r .trueLit) = (eval M ρ l).bind fun bl =>
      (evalBagMap bl fun x => (eval M (.row x ρ) r).map (Multiset.map (Row.append x))).map
        Multiset.join := by
  have hcond : (fun (x : Row D a) (y : Row D b) =>
      (evalE M (.row (Row.append x y) ρ) (Expr.trueLit : Expr D _ D.boolTy)).map truthOf) =
      fun _ _ => Outcomes.pure (some true) := by
    funext x y
    simp only [Expr.trueLit, evalE, Outcomes.map_pure, truthOf_ofBool]
  simp only [eval, hcond, evalPerLeftRow_inner_trueCond]

/-- An `inner` dependent join of `l` with a set operation `r₁ op r₂` on `TRUE`
equals the set operation of the dependent joins of `l` with `r₁` and with `r₂` on
`TRUE`, for every set operation (`UNION`, `INTERSECT`, `EXCEPT`, `ALL` or not).
Needs `l` unique on all its columns under `C`, by grouping key: the set operation
then separates the left rows, since each joined row keeps its left row and two
left rows never share a key (with a duplicate left row `x`, `EXCEPT` and `UNION`
keep one `x ++ y` for both copies where the original keeps one per copy). Needs
`l` deterministic, since the rewrite evaluates it twice (two evaluations of a
`LIMIT` over tied rows may choose different rows). No `keyIsId` is needed. -/
theorem depJoin_setOp [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (op : SetOp) (all : Bool) (l : Plan D Γ a) (r₁ r₂ : Plan D (.row a :: Γ) b)
    (hu : Plan.UniqueKeys C l (Cols.id a)) (hd : Plan.Deterministic C l) :
    Equiv C (.depJoin .inner l (.setOp op all r₁ r₂) .trueLit)
      (.setOp op all (.depJoin .inner l r₁ .trueLit) (.depJoin .inner l r₂ .trueLit)) := by
  intro M hM ρ
  show eval M ρ (.setOp op all (.depJoin .inner l r₁ .trueLit) (.depJoin .inner l r₂ .trueLit)) =
    eval M ρ (.depJoin .inner l (.setOp op all r₁ r₂) .trueLit)
  rw [eval_setOp, eval_depJoin_inner_true, eval_depJoin_inner_true, eval_depJoin_inner_true]
  obtain ⟨o, ho⟩ := outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ l) (hd M hM ρ)
  rw [ho]
  cases o with
  | err =>
    have herr : ({.err} : Outcomes (Bag D a)) = Outcomes.err := rfl
    rw [herr, Outcomes.bind_err, Outcomes.bind_err, Outcomes.bind_err,
      Outcomes.both_err_left ⟨_, rfl⟩ (by simp only [Outcomes.err, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true])]
  | diverge =>
    have hdiv : ({.diverge} : Outcomes (Bag D a)) = Outcomes.diverge := rfl
    rw [hdiv, Outcomes.bind_diverge, Outcomes.bind_diverge, Outcomes.bind_diverge]
    ext r
    simp only [Outcomes.both, Outcomes.diverge, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, h⟩; exact h
    · rintro rfl; exact ⟨.diverge, rfl, .diverge, rfl, rfl⟩
  | ok bl =>
    have hok : ({.ok bl} : Outcomes (Bag D a)) = Outcomes.pure bl := rfl
    rw [hok, Outcomes.bind_pure, Outcomes.bind_pure, Outcomes.bind_pure]
    have hnd : (bl.map Row.key).Nodup := by
      have h := hu M hM ρ bl (ho ▸ rfl)
      simpa only [Row.select_id] using h
    -- One left row: the set operation of its two right sides, joined with it.
    have hrow : ∀ x : Row D a, (eval M (.row x ρ) (.setOp op all r₁ r₂)).map
        (Multiset.map (Row.append x)) = Outcomes.both
          ((eval M (.row x ρ) r₁).map (Multiset.map (Row.append x)))
          ((eval M (.row x ρ) r₂).map (Multiset.map (Row.append x))) (setOpOutcomes op all) :=
      fun x => by
        rw [eval_setOp, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
        simp only [setOpOutcomes_map]
    simp only [hrow]
    obtain ⟨xs, rfl⟩ : ∃ xs : List (Row D a), (xs : Multiset (Row D a)) = bl := Quot.exists_rep bl
    have hxs : (xs.map Row.key).Nodup := by
      simpa only [Multiset.map_coe, Multiset.coe_nodup] using hnd
    simp only [evalBagMap_ofList, Outcomes.map_map]
    refine (evalListMap_both_join op all (fun x => ?_) (fun x => ?_) (fun x B hB r hr => ?_)
      (fun x B hB r hr => ?_) xs hxs).symm
    · obtain ⟨r, hr⟩ := eval_nonempty M (.row x ρ) r₁
      exact ⟨_, r, hr, rfl⟩
    · obtain ⟨r, hr⟩ := eval_nonempty M (.row x ρ) r₂
      exact ⟨_, r, hr, rfl⟩
    · obtain ⟨B', -, rfl⟩ := Outcomes.ok_mem_map.mp hB
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hr
      exact ⟨y, rfl⟩
    · obtain ⟨B', -, rfl⟩ := Outcomes.ok_mem_map.mp hB
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hr
      exact ⟨y, rfl⟩

/-- `depJoinSetOp C` is sound: `Equiv` (`depJoin_setOp`). -/
theorem depJoinSetOp_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinSetOp C p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | setOp op all r₁ r₂ =>
        simp only [depJoinSetOp] at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true] at hc
          obtain rfl := Expr.eq_lit_of_boolLit? (of_decide_eq_true hc.1.1)
          exact depJoin_setOp C op all l r₁ r₂ (Plan.uniqueKeys_sound hc.1.2)
            (Plan.deterministic_sound hc.2)
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- `depJoin_setOp` on a one-row left input, which is unique and deterministic, and
an `EXCEPT` of two scans. -/
example [LawfulDialect D] (u : D.Ty) (t : Table D) :
    Equiv (Γ := []) []
      (.depJoin .inner (.values (.cons (.cons (.lit none) .nil) .nil) : Plan D [] [u])
        (.setOp .except false (.scan t) (.scan t)) .trueLit)
      (.setOp .except false
        (.depJoin .inner (.values (.cons (.cons (.lit none) .nil) .nil)) (.scan t) .trueLit)
        (.depJoin .inner (.values (.cons (.cons (.lit none) .nil) .nil)) (.scan t) .trueLit)) :=
  depJoin_setOp [] .except false _ _ _ (Plan.uniqueKeys_sound rfl) (Plan.deterministic_sound rfl)

/-! ## `DISTINCT` -/

/-- `DISTINCT` is the distinct `UNION` with no rows. -/
private theorem distinctOutcomes_eq_setOp {s : Schema D} (u : Bag D s) :
    distinctOutcomes u = setOpOutcomes .union false u 0 := by
  simp only [setOpOutcomes, add_zero]

/-- Per left row, no rows from each, summed: no rows. -/
private theorem evalListMap_zero_join {a b : Schema D} :
    ∀ xs : List (Row D a),
      (evalListMap xs fun _ => Outcomes.pure (0 : Bag D (a ++ b))).map joinList = Outcomes.pure 0
  | [] => by
    simp only [evalListMap, Outcomes.map_pure]
    rfl
  | _ :: xs => by
    rw [evalListMap, Outcomes.map_both, Outcomes.both_pure_left]
    simp only [Outcomes.map_pure, joinList_cons, zero_add]
    rw [Outcomes.bind_pure_comp, evalListMap_zero_join xs]

/-- An `inner` dependent join of `l` with `DISTINCT r` on `TRUE` equals `DISTINCT`
of the dependent join of `l` with `r` on `TRUE`. Needs `l` unique on all its
columns under `C`, by grouping key: each joined row keeps its left row, so the
`DISTINCT` above never merges rows of two left rows (with a duplicate left row,
the original keeps one row per copy and the rewrite one for both). `l` is
evaluated once on each side, so it need not be deterministic, and no `keyIsId` is
needed. -/
theorem depJoin_distinct [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) (hu : Plan.UniqueKeys C l (Cols.id a)) :
    Equiv C (.depJoin .inner l (.distinct r) .trueLit) (.distinct (.depJoin .inner l r .trueLit)) := by
  intro M hM ρ
  show (eval M ρ (.depJoin .inner l r .trueLit)).bind distinctOutcomes =
    eval M ρ (.depJoin .inner l (.distinct r) .trueLit)
  rw [eval_depJoin_inner_true, eval_depJoin_inner_true, Outcomes.bind_assoc]
  refine Outcomes.bind_congr_mem fun bl hbl => ?_
  have hnd : (bl.map Row.key).Nodup := by
    simpa only [Row.select_id] using hu M hM ρ bl hbl
  -- One left row: `DISTINCT` of its right side, joined with it.
  have hrow : ∀ x : Row D a, (eval M (.row x ρ) (.distinct r)).map (Multiset.map (Row.append x)) =
      Outcomes.both ((eval M (.row x ρ) r).map (Multiset.map (Row.append x))) (Outcomes.pure 0)
        (setOpOutcomes .union false) := fun x => by
    have h0 : (0 : Bag D (a ++ b)) = (0 : Bag D b).map (Row.append x) := rfl
    rw [Outcomes.both_pure_right, h0, Outcomes.bind_map]
    simp only [setOpOutcomes_map, ← distinctOutcomes_eq_setOp]
    exact Outcomes.map_bind _ _ _
  simp only [hrow]
  obtain ⟨xs, rfl⟩ : ∃ xs : List (Row D a), (xs : Multiset (Row D a)) = bl := Quot.exists_rep bl
  have hxs : (xs.map Row.key).Nodup := by
    simpa only [Multiset.map_coe, Multiset.coe_nodup] using hnd
  simp only [evalBagMap_ofList, Outcomes.map_map]
  have hzero : ∀ (x : Row D a) (B : Bag D (a ++ b)),
      .ok B ∈ (Outcomes.pure 0 : Outcomes (Bag D (a ++ b))) → ∀ z ∈ B, ∃ y, z = Row.append x y :=
    fun _ B hB z hz => absurd (Outcomes.ok_mem_pure.mp hB ▸ hz) (Multiset.notMem_zero z)
  have hjoin := evalListMap_both_join .union false
    (G₁ := fun x => (eval M (.row x ρ) r).map (Multiset.map (Row.append x)))
    (G₂ := fun _ => Outcomes.pure 0) (fun x => ?_) (fun _ => ⟨_, rfl⟩) (fun x B hB z hz => ?_)
    hzero xs hxs
  · rw [evalListMap_zero_join, Outcomes.both_pure_right] at hjoin
    simp only [← distinctOutcomes_eq_setOp] at hjoin
    exact hjoin.symm
  · obtain ⟨o, ho⟩ := eval_nonempty M (.row x ρ) r
    exact ⟨_, o, ho, rfl⟩
  · obtain ⟨B', -, rfl⟩ := Outcomes.ok_mem_map.mp hB
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨y, rfl⟩

/-- `depJoinDistinct C` is sound: `Equiv` (`depJoin_distinct`). -/
theorem depJoinDistinct_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinDistinct C p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | distinct r =>
        simp only [depJoinDistinct] at h
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true] at hc
          obtain rfl := Expr.eq_lit_of_boolLit? (of_decide_eq_true hc.1)
          exact depJoin_distinct C l r (Plan.uniqueKeys_sound hc.2)
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- `depJoin_distinct` on a one-row left input, which is unique, and a scan. -/
example [LawfulDialect D] (u : D.Ty) (t : Table D) :
    Equiv (Γ := []) []
      (.depJoin .inner (.values (.cons (.cons (.lit none) .nil) .nil) : Plan D [] [u])
        (.distinct (.scan t)) .trueLit)
      (.distinct
        (.depJoin .inner (.values (.cons (.cons (.lit none) .nil) .nil)) (.scan t) .trueLit)) :=
  depJoin_distinct [] _ _ (Plan.uniqueKeys_sound rfl)

end Sqlemma
