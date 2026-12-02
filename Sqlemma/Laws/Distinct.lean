module

public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Distinct

/-!
# `DISTINCT` laws and rule soundness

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

/-- Soundness of `distinctIdem` at `Equiv`. -/
theorem distinctIdem_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : distinctIdem p = some q) :
    Equiv C p q := by
  cases p with
  | distinct p' =>
    cases p' with
    | distinct p₀ =>
      simp only [distinctIdem, Option.some.injEq] at h
      subst h
      exact distinct_idem p₀
    | _ => simp only [distinctIdem, reduceCtorEq] at h
  | _ => simp only [distinctIdem, reduceCtorEq] at h

/-- Soundness of `distinctValues` at `Equiv`. -/
theorem distinctValues_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : distinctValues p = some q) :
    Equiv C p q := by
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
