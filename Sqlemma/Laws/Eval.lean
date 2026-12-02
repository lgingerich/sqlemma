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
combinators it builds on lives in `Core/Outcomes.lean` and `Core/Bag.lean`.

* Semantic renaming (`RenAgrees`, `evalE_rename`, `evalEs_rename`,
  `eval_rename`, `evalRows_rename`), with one case per constructor.
* `evalEs_ofCols` and `eval_project_ofCols` for schema-restoring projections.
* A Core predicate as a deterministic function of the row (`exists_det_truthOf`).
* Inner joins as filtered products (`eval_join_inner`, `filter_product_fst`,
  `map_append_product_filter_left`, ...).
* `DISTINCT` representatives (`exists_isDistinctRep`, `IsDistinctRep.filter`, ...).
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Semantic renaming -/

/-- Valuation `v'` agrees with valuation `v` along renaming `ρ`: looking up
`ρ.var x` in `v'` returns the same value as looking up `x` in `v`. -/
structure RenAgrees {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (v : Valuation D Γ) (v' : Valuation D Γ') :
    Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), v'.lookup (ρ.var x) = v.lookup x

namespace RenAgrees

/-- Extending both valuations with the same row preserves agreement under `Ren.lift`. -/
theorem lift_row {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'} {v : Valuation D Γ} {v' : Valuation D Γ'}
    (h : RenAgrees ρ v v') {s : Schema D} (r : Row D s) :
    RenAgrees (ρ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x => exact h.var x

/-- Mapping the head row frame with `Ren.mapHead f` agrees whenever `r'` reads
the same column values through `f` as `r`. -/
theorem mapHead {s s' : Schema D} {Γ : Ctx D} (f : {t : D.Ty} → Col s t → Col s' t)
    {r : Row D s} {r' : Row D s'} (v : Valuation D Γ)
    (h : ∀ {t : D.Ty} (c : Col s t), r'.get (f c) = r.get c) :
    RenAgrees (Ren.mapHead (Γ := Γ) f) (.row r v) (.row r' v) where
  var x := by
    cases x with
    | here c => exact h c
    | there _ => rfl

end RenAgrees

mutual

/-- Evaluating a renamed expression under an agreeing valuation gives the same
outcomes. Extends to a new constructor by adding one case. -/
theorem evalE_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M v' (e.rename ρ) = evalE M v e
  | _, .var x => by simp only [Expr.rename, evalE, h.var x]
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, evalE, evalEs_rename M h es]
  | _, .and a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .or a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .not a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .ite c a b => by
    simp only [Expr.rename, evalE, evalE_rename M h c, evalE_rename M h a, evalE_rename M h b]
  | _, .coalesce a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .isNull a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .eq a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]

/-- Evaluating a renamed expression list under an agreeing valuation gives the
same outcomes. -/
theorem evalEs_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M v' (es.rename ρ) = evalEs M v es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, evalEs, evalE_rename M h e, evalEs_rename M h es]

/-- Evaluating a renamed plan under an agreeing valuation gives the same outcomes.
Extends to a new constructor by adding one case. -/
theorem eval_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (p : Plan D Γ s) → eval M v' (p.rename ρ) = eval M v p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_rename M h rs
  | _, .filter p e => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row r) e)
  | _, .project p es => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_rename M (h.lift_row r) es
  | _, .distinct p => by simp only [Plan.rename, eval, eval_rename M h p]
  | _, .join .inner l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext xy
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row xy) c)
  | _, .setOp .union _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]

/-- Evaluating renamed `VALUES` rows under an agreeing valuation gives the same
outcomes. -/
theorem evalRows_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.rename ρ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, evalRows, evalEs_rename M h es, evalRows_rename M h rs]

end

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
  · rintro (⟨rfl, herr⟩ | ⟨b, hb, hr⟩)
    · exact ⟨.error (), herr, rfl⟩
    · simp only [Outcomes.pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨.ok b, hb, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => cases u; exact Or.inl ⟨rfl, hx⟩
    | ok b => exact Or.inr ⟨b, hx, rfl⟩

/-! ## Truth values of a predicate over a row frame -/

/-- The truth values of a Boolean expression form a nonempty outcome set. -/
theorem evalE_map_truthOf_nonempty (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    ((evalE M ρ e).map truthOf).Nonempty := by
  obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
  exact ⟨r.map truthOf, r, hr, rfl⟩

/-- The truth values of a deterministic Boolean expression have at most one outcome. -/
theorem evalE_map_truthOf_subsingleton (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {e : Expr D Γ D.boolTy} (hsub : (evalE M ρ e).Subsingleton) :
    ((evalE M ρ e).map truthOf).Subsingleton := by
  rintro r₁ ⟨x₁, hx₁, rfl⟩ r₂ ⟨x₂, hx₂, rfl⟩
  rw [hsub hx₁ hx₂]

/-- The truth values of a predicate that cannot fail do not include a failure. -/
theorem error_not_mem_map_truthOf {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {e : Expr D Γ D.boolTy} (he : .error () ∉ evalE M ρ e) :
    .error () ∉ (evalE M ρ e).map truthOf :=
  Outcomes.error_not_mem_map he

/-- A deterministic reading `f` of a predicate that cannot fail on some row never
fails there. -/
theorem det_ne_error {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    {c : Expr D (.row s :: Γ) D.boolTy} {f : Row D s → Except Unit (Option Bool)}
    (hf : ∀ r, (evalE M (.row r ρ) c).map truthOf = {f r})
    (herr : ∀ r, .error () ∉ evalE M (.row r ρ) c) (r : Row D s) :
    f r ≠ .error () := by
  intro he
  have hmem : .error () ∈ (evalE M (.row r ρ) c).map truthOf := by rw [hf r, he]; rfl
  rcases hmem with ⟨x, hx, hxe⟩
  cases x with
  | error u => cases u; exact herr r hx
  | ok _ => cases hxe

/-- Every Core predicate over a row frame reads as a deterministic function of the
row (`evalE_subsingleton`). -/
theorem exists_det_truthOf (M : Model D) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    (e : Expr D (.row s :: Γ) D.boolTy) :
    ∃ f : Row D s → Except Unit (Option Bool),
      ∀ r, (evalE M (.row r ρ) e).map truthOf = {f r} :=
  exists_det_of_nonempty_subsingleton (fun r => evalE_map_truthOf_nonempty M (.row r ρ) e)
    (fun r => evalE_map_truthOf_subsingleton M (.row r ρ) (evalE_subsingleton M (.row r ρ) e))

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

/-! ## For the non-vacuity examples -/

/-- `TRUE IS NULL`, which is `FALSE`: a Boolean expression that is statically
error-free and respects keys in every dialect, for the non-vacuity examples of the
laws (`open Examples` before them). -/
abbrev Examples.trueIsNull {Γ : Ctx D} : Expr D Γ D.boolTy :=
  .isNull (.lit (some (D.ofBool true)))

end Sqlemma
