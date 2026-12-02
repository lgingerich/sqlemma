module

public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Distinct

/-!
# `DISTINCT` representatives, `DISTINCT` laws and rule soundness

Facts about `DISTINCT` representatives (`IsDistinctRep`), shared with the filter
pushdown below `distinct` (`Laws/FilterPush.lean`): every bag has one, and one
containing any given row (`exists_isDistinctRep`, `exists_isDistinctRep_mem`); a
representative of a filtered bag extends to one of the bag
(`exists_isDistinctRep_filter`); filtering a representative by a predicate that
holds alike on key-equal rows represents the filtered bag
(`IsDistinctRep.filter`).

Proves the `DISTINCT` laws of `SPEC.md` §12 step 6 and the soundness of the rules
of `Rewrite/Distinct.lean` (`SPEC.md` §6.5, §8.1): idempotence
(`distinct_idem`) and `DISTINCT` over a `values` of zero rows or one row
(`distinct_values_nil`, `distinct_values_single`), each an unconditional
equivalence.

All three rest on one fact: a bag whose rows have pairwise distinct grouping keys
is its own only `DISTINCT` representative (`isDistinctRep_iff_eq`). A
representative has distinct keys by definition, so `distinct_idem` holds for every
dialect, including one whose grouping keys are not injective, where `distinct`
has several outcomes: the second `distinct` keeps whichever the first chose.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## `DISTINCT` representatives -/

/-- Every bag has a `DISTINCT` representative: the one `exec` picks. -/
theorem exists_isDistinctRep {s : Schema D} (b : Bag D s) : ∃ out, IsDistinctRep b out := by
  have h := dedupKey_isDistinctRep b.toList
  rw [Multiset.coe_toList] at h
  exact ⟨_, h⟩

/-- Every member of a bag is in some `DISTINCT` representative of it: put it
first, and `exec`'s `distinct` keeps it. -/
theorem exists_isDistinctRep_mem {s : Schema D} {b : Bag D s} {x : Row D s} (hx : x ∈ b) :
    ∃ out, IsDistinctRep b out ∧ x ∈ out := by
  have hb : ((x :: (b.erase x).toList : List (Row D s)) : Bag D s) = b := by
    rw [← Multiset.cons_coe, Multiset.coe_toList, Multiset.cons_erase hx]
  have h := dedupKey_isDistinctRep (x :: (b.erase x).toList)
  rw [hb] at h
  refine ⟨_, h, ?_⟩
  simp only [dedupKey, dedupKeyFrom, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    Multiset.mem_coe, List.mem_cons, true_or]

open scoped Classical in
/-- A `DISTINCT` representative `out'` of the rows of `b` satisfying `P` extends to
a representative of `b` whose rows satisfying `P` are exactly `out'`: add a
representative of the rows of `b` whose key class `out'` does not represent. -/
theorem exists_isDistinctRep_filter {s : Schema D} (b : Bag D s) (P : Row D s → Prop)
    [DecidablePred P] {out' : Bag D s} (h : IsDistinctRep (b.filter P) out') :
    ∃ out, IsDistinctRep b out ∧ out.filter P = out' := by
  obtain ⟨o₂, h₂⟩ := exists_isDistinctRep (b.filter fun x => Row.key x ∉ out'.map Row.key)
  have hmem' : ∀ r ∈ out', r ∈ b ∧ P r := fun r hr => Multiset.mem_filter.mp (h.1 r hr)
  have hmem₂ : ∀ r ∈ o₂, r ∈ b ∧ Row.key r ∉ out'.map Row.key :=
    fun r hr => Multiset.mem_filter.mp (h₂.1 r hr)
  refine ⟨out' + o₂, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
  · rcases Multiset.mem_add.mp hr with hr | hr
    · exact (hmem' r hr).1
    · exact (hmem₂ r hr).1
  · rw [Multiset.map_add, Multiset.nodup_add]
    refine ⟨h.2.1, h₂.2.1, Multiset.disjoint_right.mpr fun hk => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
    exact (hmem₂ y hy).2
  · rw [Multiset.map_add, Multiset.mem_add]
    by_cases hk : Row.key r ∈ out'.map Row.key
    · exact Or.inl hk
    · exact Or.inr (h₂.2.2 r (Multiset.mem_filter.mpr ⟨hr, hk⟩))
  · have h₁ : out'.filter P = out' := Multiset.filter_eq_self.mpr fun r hr => (hmem' r hr).2
    have h₀ : o₂.filter P = 0 := Multiset.filter_eq_nil.mpr fun r hr hP =>
      (hmem₂ r hr).2 (h.2.2 r (Multiset.mem_filter.mpr ⟨(hmem₂ r hr).1, hP⟩))
    rw [Multiset.filter_add, h₁, h₀, add_zero]

/-- The rows of a `DISTINCT` representative of `b` that satisfy `P` represent the
rows of `b` that satisfy `P`, when `P` holds alike on key-equal rows of `b`. -/
theorem IsDistinctRep.filter {s : Schema D} {b out : Bag D s} (h : IsDistinctRep b out)
    (P : Row D s → Prop) [DecidablePred P]
    (hP : ∀ x ∈ b, ∀ y ∈ b, Row.key x = Row.key y → (P x ↔ P y)) :
    IsDistinctRep (b.filter P) (out.filter P) := by
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨hro, hPr⟩ := Multiset.mem_filter.mp hr
    exact Multiset.mem_filter.mpr ⟨h.1 r hro, hPr⟩
  · exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le P out)) h.2.1
  · obtain ⟨hrb, hPr⟩ := Multiset.mem_filter.mp hr
    obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (h.2.2 r hrb)
    have hPy : P y := (hP y (h.1 y hy) r hrb hky).mpr hPr
    exact Multiset.mem_map.mpr ⟨y, Multiset.mem_filter.mpr ⟨hy, hPy⟩, hky⟩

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

/-! ## Laws -/

/-- Dropping a `distinct` directly over another, `δ(δ(p)) → δ(p)`, is
unconditionally an equivalence (`Equiv`), for every dialect: each outcome of the
inner `distinct` has distinct keys, so the outer one returns it unchanged
(`SPEC.md` §6.5). -/
theorem distinct_idem {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Equiv C (.distinct (.distinct p)) (.distinct p) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_assoc]
  congr 1; funext b
  refine (Outcomes.bind_eq_self fun out hout => ?_).symm
  obtain ⟨o, ho, he⟩ := hout
  cases he
  exact distinctOutcomes_of_nodup ho.2.1

/-- Dropping a `distinct` over the empty `values`, `δ(∅) → ∅`, is unconditionally
an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem distinct_values_nil {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} :
    Equiv (Γ := Γ) (s := s) C (.distinct (.values .nil)) (.values .nil) := by
  intro M _ ρ
  have h0 : ((0 : Bag D s).map Row.key).Nodup := by
    rw [Multiset.map_zero]; exact Multiset.nodup_zero
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.bind_pure, distinctOutcomes_of_nodup h0]

/-- Dropping a `distinct` over a `values` of one row, `δ(VALUES (es)) → VALUES (es)`,
is unconditionally an equivalence (`Equiv`): one row has no duplicate, and an
error in `es` fails both sides (`SPEC.md` §6.5). -/
theorem distinct_values_single {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (es : Exprs D Γ s) :
    Equiv C (.distinct (.values (.cons es .nil))) (.values (.cons es .nil)) := by
  intro M _ ρ
  have h1 : ∀ r : Row D s, distinctOutcomes (r ::ₘ 0) = Outcomes.pure (r ::ₘ 0) := fun r =>
    distinctOutcomes_of_nodup (by
      rw [Multiset.map_cons, Multiset.map_zero, Multiset.cons_zero]
      exact Multiset.nodup_singleton _)
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_right, Outcomes.bind_assoc,
    Outcomes.bind_pure, h1]

/-! ## Rule soundness -/

/-- Soundness of `distinctIdem`. -/
theorem distinctIdem_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : distinctIdem p = some (q, g)) :
    Rel g C p q := by
  unfold distinctIdem at h
  split at h
  · cases h; exact distinct_idem _
  · cases h

/-- Soundness of `distinctValues`. -/
theorem distinctValues_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : distinctValues p = some (q, g)) :
    Rel g C p q := by
  unfold distinctValues at h
  split at h
  · cases h; exact distinct_values_nil
  · cases h; exact distinct_values_single _
  · cases h

/-! ## Non-vacuity examples -/

/-- Concrete example: `distinct_idem` on a base table. -/
example (t : Table D) : Equiv (Γ := []) [] (.distinct (.distinct (.scan t))) (.distinct (.scan t)) :=
  distinct_idem (.scan t)

/-- Concrete example: `distinct_values_nil` at a base table's schema. -/
example (t : Table D) :
    Equiv (Γ := []) (s := t.schema) [] (.distinct (.values .nil)) (.values .nil) :=
  distinct_values_nil

/-- Concrete example: `distinct_values_single` on the one-row `VALUES (NULL)`. -/
example (ty : D.Ty) :
    Equiv (Γ := []) [] (.distinct (.values (.cons (.cons (.lit none) .nil) .nil)))
      (.values (.cons (.cons (.lit (t := ty) none) .nil) .nil)) :=
  distinct_values_single _

end Sqlemma
