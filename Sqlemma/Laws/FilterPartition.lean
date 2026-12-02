module

public import Sqlemma.Laws.Eval

/-!
# The ternary partition

Proves the ternary partition of `SPEC.md` §12 step 6 (SQLancer's ternary logic
partitioning): `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p`, at
`RefinesRemoveErr` unconditionally (`filter_partition`), at `Refines` when `e`
cannot fail (`filter_partition_refines`), and at `Equiv` when `e` and `p` are
also deterministic (`filter_partition_equiv`), since the left side evaluates `p`
and `e` three times (`SPEC.md` §6.5).

It has no rule (`SPEC.md` §8.1): the split direction would have to choose a
predicate, and the merge direction needs decidable equality on plans (M4).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The truth values of `NOT a` are those of `a`, negated. -/
private theorem evalE_not_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a : Expr D Γ D.boolTy) :
    (evalE M ρ (.not a)).map truthOf = ((evalE M ρ a).map truthOf).map (Option.map (!·)) := by
  simp only [evalE, Outcomes.bind_pure_comp, Outcomes.map_map]
  congr 1; funext x
  simp only [Function.comp_apply, truthOf_ofTruth]

/-- The truth values of `a IS NULL` say whether those of `a` are `NULL`. -/
private theorem evalE_isNull_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a : Expr D Γ D.boolTy) :
    (evalE M ρ (.isNull a)).map truthOf =
      ((evalE M ρ a).map truthOf).map fun v => some v.isNone := by
  simp only [evalE, Outcomes.bind_pure_comp, Outcomes.map_map]
  congr 1; funext x
  simp only [Function.comp_apply, truthOf_ofBool]
  cases x <;> rfl

/-- Every element has exactly one of the three truth values. -/
private theorem filter_three {α : Type} (b : Multiset α) (g : α → Option Bool) :
    b.filter (fun x => g x = some true) + b.filter (fun x => g x = some false) +
      b.filter (fun x => g x = none) = b := by
  induction b using Multiset.induction_on with
  | empty => simp only [Multiset.filter_zero, add_zero]
  | cons x s ih =>
    conv_rhs => rw [← ih]
    rcases hx : g x with _ | _ | _ <;>
      simp only [Multiset.filter_cons, hx, reduceCtorEq, ↓reduceIte, Option.some.injEq,
        Bool.false_eq_true, Bool.true_eq_false, Multiset.singleton_add, zero_add,
        Multiset.cons_add, Multiset.add_cons]

/-- The ternary partition of every bag of `o` by a choice `f` of truth values:
the union of its rows where `f` is true, false and `NULL`. -/
private def partition {s : Schema D} (o : Outcomes (Bag D s))
    (f : Row D s → Except Unit (Option Bool)) : Outcomes (Bag D s) :=
  Outcomes.both
    (Outcomes.both (o.bind fun b => evalBagFilter b fun x => {f x})
      (o.bind fun b => evalBagFilter b fun x => {(f x).map (Option.map (!·))})
      fun x y => Outcomes.pure (x + y))
    (o.bind fun b => evalBagFilter b fun x => {(f x).map fun v => some v.isNone})
    fun x y => Outcomes.pure (x + y)

open scoped Classical in
/-- The partition of a single bag is that bag, unless the predicate fails on one
of its rows. -/
private theorem partition_pure {s : Schema D} (b : Bag D s)
    (f : Row D s → Except Unit (Option Bool)) :
    partition (Outcomes.pure b) f =
      if ∃ x ∈ b, f x = .error () then Outcomes.err else Outcomes.pure b := by
  have hmap : ∀ (g : Option Bool → Option Bool) (x : Row D s),
      (f x).map g = .error () ↔ f x = .error () := fun g x => by
    cases f x <;> simp only [Except.map, reduceCtorEq]
  simp only [partition, Outcomes.bind_pure, evalBagFilter_singleton, hmap]
  by_cases h : ∃ x ∈ b, f x = .error ()
  · simp only [h, ↓reduceIte, Outcomes.both_err_left (⟨_, rfl⟩ : (Outcomes.err : Outcomes (Bag D s)).Nonempty)]
  · simp only [h, ↓reduceIte, Outcomes.both_pure_left, Outcomes.bind_pure]
    refine congrArg Outcomes.pure (Eq.trans ?_ (filter_three b fun x =>
      match f x with
      | .ok v => v
      | .error _ => none))
    have hok : ∀ x ∈ b, ∃ v, f x = .ok v := fun x hx => by
      cases hfx : f x with
      | error u => exact absurd ⟨x, hx, by rw [hfx]⟩ h
      | ok v => exact ⟨v, rfl⟩
    congr 1; congr 1
    all_goals refine Multiset.filter_congr fun x hx => ?_
    all_goals obtain ⟨v, hv⟩ := hok x hx
    all_goals rcases v with _ | _ | _ <;> simp only [hv, isOkTrue, Except.map, Option.map] <;> decide

/-- A predicate that fails partitions every bag into a failure. -/
private theorem partition_err {s : Schema D} (f : Row D s → Except Unit (Option Bool)) :
    partition Outcomes.err f = Outcomes.err := by
  simp only [partition, Outcomes.bind_err,
    Outcomes.both_err_left (⟨_, rfl⟩ : (Outcomes.err : Outcomes (Bag D s)).Nonempty)]

/-- Partitioning one outcome of `p` by any row-wise choice `f` from `e`'s
outcomes gives outcomes of the ternary partition plan. -/
private theorem partition_subset [LawfulDialect D] (M : Model D) {Γ : Ctx D} {s : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    {f : Row D s → Except Unit (Option Bool)}
    (hf : ∀ x, f x ∈ (evalE M (.row x ρ) e).map truthOf)
    {r : Except Unit (Bag D s)} (hr : r ∈ eval M ρ p) :
    partition {r} f ⊆
      eval M ρ (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e))) := by
  have hF : ∀ (q : Expr D (.row s :: Γ) D.boolTy),
      ((eval M ρ p).bind fun b => evalBagFilter b fun x =>
        (evalE M (.row x ρ) q).map truthOf).Nonempty := fun q =>
    Outcomes.bind_nonempty (eval_nonempty M ρ p) fun b =>
      evalBagFilter_nonempty b fun x => evalE_map_truthOf_nonempty M (.row x ρ) q
  have hbind : ∀ (q : Expr D (.row s :: Γ) D.boolTy) (h : Row D s → Except Unit (Option Bool)),
      (∀ x, h x ∈ (evalE M (.row x ρ) q).map truthOf) →
      Outcomes.Rel .refines
        ((eval M ρ p).bind fun b => evalBagFilter b fun x => (evalE M (.row x ρ) q).map truthOf)
        (({r} : Outcomes (Bag D s)).bind fun b => evalBagFilter b fun x => {h x}) :=
    fun q h hh => Outcomes.Rel.bind (Set.singleton_subset_iff.mpr hr) fun b =>
      Outcomes.Rel.evalBagFilter b (fun x => evalE_map_truthOf_nonempty M (.row x ρ) q)
        (fun x => Set.singleton_subset_iff.mpr (hh x))
  have hfNot : ∀ x, (f x).map (Option.map (!·)) ∈ (evalE M (.row x ρ) (.not e)).map truthOf := by
    intro x
    rw [evalE_not_map_truthOf]
    exact ⟨f x, hf x, rfl⟩
  have hfNull : ∀ x, (f x).map (fun v => some v.isNone) ∈
      (evalE M (.row x ρ) (.isNull e)).map truthOf := by
    intro x
    rw [evalE_isNull_map_truthOf]
    exact ⟨f x, hf x, rfl⟩
  simp only [eval, ↓reduceIte, partition]
  exact Outcomes.Rel.both
    (Outcomes.both_nonempty (hF e) (hF (.not e)) fun _ _ => ⟨_, rfl⟩) (hF (.isNull e))
    (Outcomes.Rel.both (hF e) (hF (.not e)) (hbind e f hf) (hbind (.not e) _ hfNot)
      fun _ _ => Outcomes.Rel.refl _ _)
    (hbind (.isNull e) _ hfNull) fun _ _ => Outcomes.Rel.refl _ _

/-- The union of the rows of `p` where `e` is true, false and `NULL` is the
partition of `p`'s outcomes by the deterministic reading `f` of `e`. -/
private theorem eval_partition [LawfulDialect D] (M : Model D) {Γ : Ctx D} {s : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    {f : Row D s → Except Unit (Option Bool)} (hf : ∀ r, (evalE M (.row r ρ) e).map truthOf = {f r}) :
    eval M ρ (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
      (.filter p (.isNull e))) = partition (eval M ρ p) f := by
  simp only [eval, ↓reduceIte, evalE_not_map_truthOf, evalE_isNull_map_truthOf, hf,
    Outcomes.map_singleton, partition]

/-- The ternary partition, `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p` (SQLancer's
ternary logic partitioning), is unconditionally an error-removing refinement
(`RefinesRemoveErr`): every row of `p` has some truth value for `e`, and the
left side fails where `e` fails on a row (`SPEC.md` §6.5). -/
theorem filter_partition [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    RefinesRemoveErr C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M _ ρ hne r hr
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun x => evalE_map_truthOf_nonempty M (.row x ρ) e
  have hsub := partition_subset M ρ p e hf hr
  cases r with
  | error u =>
    cases u
    change partition Outcomes.err f ⊆ _ at hsub
    rw [partition_err] at hsub
    exact absurd (hsub rfl) hne
  | ok b =>
    change partition (Outcomes.pure b) f ⊆ _ at hsub
    rw [partition_pure] at hsub
    by_cases h : ∃ x ∈ b, f x = .error ()
    · simp only [h, ↓reduceIte] at hsub
      exact absurd (hsub rfl) hne
    · simp only [h, ↓reduceIte] at hsub
      exact hsub rfl

/-- The ternary partition `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p` is a choice
refinement (`Refines`) when `e` is semantically error-free (`SPEC.md` §6.5). It is
not an equivalence in general: the left side evaluates `p` and `e` three times,
and a non-deterministic `p` or `e` can choose differently across the three
evaluations. -/
theorem filter_partition_refines [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) :
    Refines C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M hM ρ r hr
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun x => evalE_map_truthOf_nonempty M (.row x ρ) e
  have hsub := partition_subset M ρ p e hf hr
  cases r with
  | error u =>
    cases u
    change partition Outcomes.err f ⊆ _ at hsub
    rw [partition_err] at hsub
    exact hsub rfl
  | ok b =>
    have h : ¬ ∃ x ∈ b, f x = .error () := by
      rintro ⟨x, _, hx⟩
      have hmem : .error () ∈ (evalE M (.row x ρ) e).map truthOf := hx ▸ hf x
      exact error_not_mem_map_truthOf (he M hM (.row x ρ)) hmem
    change partition (Outcomes.pure b) f ⊆ _ at hsub
    rw [partition_pure] at hsub
    simp only [h, ↓reduceIte] at hsub
    exact hsub rfl

/-- The ternary partition `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p` is an
equivalence (`Equiv`) when `e` is semantically error-free and deterministic and
`p` is deterministic (`SPEC.md` §6.5). -/
theorem filter_partition_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (he_det : Expr.Deterministic C e) (hp : Plan.Deterministic C p) :
    Equiv C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M hM ρ
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e fun r => he_det M hM (.row r ρ)
  obtain ⟨r, hr⟩ := outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ p) (hp M hM ρ)
  simp only [Outcomes.Rel, eval_partition M ρ p e hf, hr]
  cases r with
  | error u => cases u; exact (partition_err f).symm
  | ok b =>
    have h : ¬ ∃ x ∈ b, f x = .error () :=
      fun ⟨x, _, hx⟩ => det_ne_error hf (fun r => he M hM (.row r ρ)) x hx
    change Outcomes.pure b = partition (Outcomes.pure b) f
    rw [partition_pure]
    simp only [h, ↓reduceIte]

/-! ## Non-vacuity examples -/

open Examples

/-- Concrete example: `filter_partition` on a base table with any predicate. -/
example [LawfulDialect D] (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    RefinesRemoveErr []
      (.setOp .union true (.setOp .union true (.filter (.scan t) e) (.filter (.scan t) (.not e)))
        (.filter (.scan t) (.isNull e)))
      (.scan t) :=
  filter_partition (.scan t) e

/-- Concrete example: `filter_partition_refines` with `TRUE IS NULL`. -/
example [LawfulDialect D] {s : Schema D} (p : Plan D [] s) :
    Refines []
      (.setOp .union true
        (.setOp .union true (.filter p trueIsNull) (.filter p (.not trueIsNull)))
        (.filter p (.isNull trueIsNull)))
      p :=
  filter_partition_refines p trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_partition_equiv` on a base table, which is
deterministic. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) []
      (.setOp .union true
        (.setOp .union true (.filter (.scan t) trueIsNull)
          (.filter (.scan t) (.not trueIsNull)))
        (.filter (.scan t) (.isNull trueIsNull)))
      (.scan t) :=
  filter_partition_equiv (.scan t) trueIsNull (Expr.errorFree_sound rfl)
    (Expr.deterministic_core [] _) fun _ _ _ => Set.subsingleton_singleton

end Sqlemma
