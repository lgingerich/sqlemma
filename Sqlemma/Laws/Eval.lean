module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Core.Subst
public import Sqlemma.Laws.Congruence

/-!
# Shared semantic lemmas for rewrite laws

Provides reusable semantic infrastructure for proving SQL rewrite laws in
`Laws/` (`SPEC.md` §6, §12). The algebra of outcome sets and of the bag
combinators it builds on lives in `Core/Outcomes.lean`, `Core/OutcomesRel.lean`,
`Core/Bag.lean` and `Core/BagFilter.lean`; evaluation under renaming and
substitution is in `Laws/Subst.lean`, and `DISTINCT` representatives are in
`Laws/Distinct.lean`.

* `evalEs_ofCols` and `eval_project_ofCols` for schema-restoring projections.
* A deterministic predicate as a function of the row (`exists_det_truthOf`).
* Inner joins as filtered products (`eval_join_inner`, `product_map_eq_bind`,
  `filter_product_fst`, `map_append_product_filter_left`, ...).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## `Exprs.ofCols` and schema-restoring `project` -/

/-- Evaluating `Exprs.ofCols cs` on a row `r` deterministically returns `r.select cs`. -/
theorem evalEs_ofCols (M : Model D) {Γ : Ctx D} {s : Schema D} (r : Row D s) (ρ : Valuation D Γ) :
    {ts : Schema D} → (cs : Cols s ts) →
    evalEs M (.row r ρ) (Exprs.ofCols cs) = Outcomes.pure (r.select cs)
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Exprs.ofCols, evalEs, evalE, Valuation.lookup, evalEs_ofCols M r ρ cs]
    ext res
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.ok (r.get c), rfl, .ok (r.select cs), rfl, rfl⟩

/-- Evaluating `cols.toExprsNil` on a row `r` deterministically returns
`Row.append (r.select cols) .nil`. -/
theorem evalEs_toExprsNil (M : Model D) {Γ : Ctx D} {s : Schema D} (r : Row D s)
    (ρ : Valuation D Γ) :
    {ks : Schema D} → (cols : Cols s ks) →
    evalEs M (.row r ρ) (cols.toExprsNil (Γ := Γ)) = Outcomes.pure (Row.append (r.select cols) .nil)
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Cols.toExprsNil, evalEs, evalE, Valuation.lookup, Row.select, Row.append,
      evalEs_toExprsNil M r ρ cs, Outcomes.both_pure_left, Outcomes.bind_pure]
    rfl

/-- A column-selecting `project` simply maps `Row.select cs` over the input
plan's outcomes. -/
theorem eval_project_ofCols (M : Model D) {Γ : Ctx D} {s ts : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) (cs : Cols s ts) :
    eval M ρ (.project p (Exprs.ofCols cs)) =
      (eval M ρ p).map (Multiset.map fun r => r.select cs) := by
  simp only [eval]
  have hfun : (fun b : Bag D s => evalBagMap b fun r => evalEs M (.row r ρ) (Exprs.ofCols cs)) =
      (fun b : Bag D s => Outcomes.pure (b.map fun r => r.select cs)) := by
    funext b
    simp only [evalEs_ofCols, evalBagMap_pure]
  rw [hfun]
  ext res
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b, hb, hr⟩)
    · exact ⟨.err, herr, rfl⟩
    · exact ⟨.diverge, hdiv, rfl⟩
    · simp only [Outcomes.pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨.ok b, hb, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | err => exact Or.inl ⟨rfl, hx⟩
    | diverge => exact Or.inr (Or.inl ⟨rfl, hx⟩)
    | ok b => exact Or.inr (Or.inr ⟨b, hx, rfl⟩)

/-! ## Truth values of a predicate over a row frame -/

/-- The truth values of a Boolean expression form a nonempty outcome set. Like
`evalE_nonempty`, this needs a lawful dialect: an expression may contain a
subquery whose `limit` sorts with the dialect's comparison. -/
theorem evalE_map_truthOf_nonempty [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    ((evalE M ρ e).map truthOf).Nonempty := by
  obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
  exact ⟨r.map truthOf, r, hr, rfl⟩

/-- The truth values of `NOT a` are those of `a`, negated. -/
theorem evalE_not_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a : Expr D Γ D.boolTy) :
    (evalE M ρ (.not a)).map truthOf = ((evalE M ρ a).map truthOf).map (Option.map (!·)) := by
  simp only [evalE, Outcomes.bind_pure_comp, Outcomes.map_map]
  congr 1; funext x
  simp only [Function.comp_apply, truthOf_ofTruth]

/-- A Boolean expression's outcomes are read back from its truth values. -/
theorem evalE_eq_map_ofTruth [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    evalE M ρ e = ((evalE M ρ e).map truthOf).map ofTruth := by
  rw [Outcomes.map_map]
  have h : (ofTruth ∘ truthOf : Option (D.Val D.boolTy) → _) = id := funext ofTruth_truthOf
  rw [h, Outcomes.map_id]

/-- The truth values of a deterministic Boolean expression have at most one outcome. -/
theorem evalE_map_truthOf_subsingleton (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {e : Expr D Γ D.boolTy} (hsub : (evalE M ρ e).Subsingleton) :
    ((evalE M ρ e).map truthOf).Subsingleton := by
  rintro r₁ ⟨x₁, hx₁, rfl⟩ r₂ ⟨x₂, hx₂, rfl⟩
  rw [hsub hx₁ hx₂]

/-- The truth values of a predicate that cannot fail do not include a failure. -/
theorem error_not_mem_map_truthOf {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {e : Expr D Γ D.boolTy} (he : .err ∉ evalE M ρ e) :
    .err ∉ (evalE M ρ e).map truthOf :=
  Outcomes.error_not_mem_map he

/-- The truth values of a predicate that terminates do not include divergence. -/
theorem diverge_not_mem_map_truthOf {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {e : Expr D Γ D.boolTy} (he : .diverge ∉ evalE M ρ e) :
    .diverge ∉ (evalE M ρ e).map truthOf :=
  Outcomes.diverge_not_mem_map he

/-- A deterministic reading `f` of a predicate that cannot fail on some row never
fails there. -/
theorem det_ne_error {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    {c : Expr D (.row s :: Γ) D.boolTy} {f : Row D s → Outcome (Option Bool)}
    (hf : ∀ r, (evalE M (.row r ρ) c).map truthOf = {f r})
    (herr : ∀ r, .err ∉ evalE M (.row r ρ) c) (r : Row D s) :
    f r ≠ .err := by
  intro he
  have hmem : .err ∈ (evalE M (.row r ρ) c).map truthOf := by rw [hf r, he]; rfl
  rcases hmem with ⟨x, hx, hxe⟩
  cases x with
  | err => exact herr r hx
  | diverge => cases hxe
  | ok _ => cases hxe

/-- A deterministic reading `f` of a predicate that terminates on some row never
diverges there. -/
theorem det_ne_diverge {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    {c : Expr D (.row s :: Γ) D.boolTy} {f : Row D s → Outcome (Option Bool)}
    (hf : ∀ r, (evalE M (.row r ρ) c).map truthOf = {f r})
    (hdiv : ∀ r, .diverge ∉ evalE M (.row r ρ) c) (r : Row D s) :
    f r ≠ .diverge := by
  intro hd
  have hmem : .diverge ∈ (evalE M (.row r ρ) c).map truthOf := by rw [hf r, hd]; rfl
  rcases hmem with ⟨x, hx, hxd⟩
  cases x with
  | err => cases hxd
  | diverge => exact hdiv r hx
  | ok _ => cases hxd

/-- A deterministic predicate over a row frame reads as a function of the row. -/
theorem exists_det_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    (e : Expr D (.row s :: Γ) D.boolTy)
    (hdet : ∀ r, (evalE M (.row r ρ) e).Subsingleton) :
    ∃ f : Row D s → Outcome (Option Bool),
      ∀ r, (evalE M (.row r ρ) e).map truthOf = {f r} :=
  exists_det_of_nonempty_subsingleton (fun r => evalE_map_truthOf_nonempty M (.row r ρ) e)
    (fun r => evalE_map_truthOf_subsingleton M (.row r ρ) (hdet r))

/-! ## Inner joins -/

/-- The meaning of an inner join (`eval`'s equation for it). -/
theorem eval_join_inner (M : Model D) {Γ : Ctx D} {a b : Schema D}
    (ρ : Valuation D Γ) (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    eval M ρ (.join .inner l r c) =
      Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c).map truthOf :=
  rfl

/-- Mapping over the pairs of a product is binding the left factor and mapping
the right one. -/
theorem product_map_eq_bind {α β γ : Type} (bl : Multiset α) (br : Multiset β)
    (f : α → β → γ) :
    (bl.product br).map (fun xy => f xy.1 xy.2) =
      bl.bind fun x => br.map fun y => f x y := by
  simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]

/-- Filtering a product on its left component filters the left factor. -/
theorem filter_product_fst {α β : Type} (bl : Multiset α) (br : Multiset β) (P : α → Prop)
    [DecidablePred P] :
    (bl.product br).filter (fun xy => P xy.1) = (bl.filter P).product br := by
  change (bl ×ˢ br).filter (fun xy => P xy.1) = bl.filter P ×ˢ br
  induction bl using Multiset.induction_on with
  | empty => simp only [Multiset.zero_product, Multiset.filter_zero]
  | cons x s ih =>
    rw [Multiset.cons_product, Multiset.filter_add, ih, Multiset.filter_map]
    by_cases hx : P x
    · simp only [Function.comp_def, hx, Multiset.filter_true, Multiset.filter_cons_of_pos _ hx,
        Multiset.cons_product]
    · simp only [Function.comp_def, hx, Multiset.filter_false, Multiset.map_zero, zero_add,
        Multiset.filter_cons_of_neg _ hx]

/-- Filtering a product on its right component filters the right factor. -/
theorem filter_product_snd {α β : Type} (bl : Multiset α) (br : Multiset β) (P : β → Prop)
    [DecidablePred P] :
    (bl.product br).filter (fun xy => P xy.2) = bl.product (br.filter P) := by
  change (bl ×ˢ br).filter (fun xy => P xy.2) = bl ×ˢ br.filter P
  induction bl using Multiset.induction_on with
  | empty => simp only [Multiset.zero_product, Multiset.filter_zero]
  | cons x s ih =>
    rw [Multiset.cons_product, Multiset.filter_add, ih, Multiset.filter_map,
      Multiset.cons_product]
    rfl

/-- The pairs of a product whose left row passes `Q`, appended: the appended
pairs of the left input filtered by `Q`. -/
theorem map_append_product_filter_left {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (Q : Row D a → Prop) [DecidablePred Q] :
    ((bl.filter Q).product br).map (fun xy => Row.append xy.1 xy.2) =
      ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter fun xy => Q xy.split.1 := by
  rw [Multiset.filter_map, ← filter_product_fst]
  simp only [Function.comp_def, Row.split_append]

/-- The pairs of a product whose right row passes `Q`, appended: the appended
pairs of the right input filtered by `Q`. -/
theorem map_append_product_filter_right {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (Q : Row D b → Prop) [DecidablePred Q] :
    (bl.product (br.filter Q)).map (fun xy => Row.append xy.1 xy.2) =
      ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter fun xy => Q xy.split.2 := by
  rw [Multiset.filter_map, ← filter_product_snd]
  simp only [Function.comp_def, Row.split_append]

/-! ## For the non-vacuity examples -/

/-- `TRUE IS NULL`, which is `FALSE`: a Boolean expression that is statically
error-free and respects keys in every dialect, for the non-vacuity examples of the
laws (`open Examples` before them). -/
abbrev Examples.trueIsNull {Γ : Ctx D} : Expr D Γ D.boolTy :=
  .isNull (.lit (some (D.ofBool true)))

end Sqlemma
