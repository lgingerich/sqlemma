module

public import Sqlemma.Laws.Boolean
public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Filter

/-!
# Filter laws and rule soundness

Proves the filter laws of `SPEC.md` §12 step 6 and the soundness of every rule
of `Rewrite/Filter.lean` (`SPEC.md` §6.5, §8.1):

* split and merge (`filter_split_equiv`, `filter_split`, `filter_merge`);
* commutation (`filter_comm_equiv`, `filter_comm`);
* literal predicates (`filter_true`, `filter_false_equiv`, `filter_false`);
* through `UNION ALL` (`filter_union`);
* into an inner join's condition (`filter_join`) and below one side of it
  (`filter_join_left_equiv`, `filter_join_left`, `filter_join_right_equiv`,
  `filter_join_right`);
* the ternary partition (`filter_partition`, `filter_partition_refines`,
  `filter_partition_equiv`), with `Plan.Deterministic`. It has no rule: the split
  direction would have to choose a predicate, and the merge direction needs
  decidable equality on plans (M4).

The join pushdown and partition proofs read each Core predicate as a
deterministic function of the row (`exists_det_truthOf`, from
`evalE_subsingleton`), so no law states a determinism hypothesis on an
expression.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The mapped three-valued outcome of `Expr.and a b` is the `Outcomes.both` of
the mapped operands combined with `kleeneAnd`. -/
private theorem evalE_and_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a b : Expr D Γ D.boolTy) :
    (evalE M ρ (.and a b)).map truthOf =
      Outcomes.both ((evalE M ρ a).map truthOf) ((evalE M ρ b).map truthOf) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂) := by
  simp only [evalE, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext x y
  rw [Outcomes.map_pure, truthOf_ofTruth]

/-- Splitting `σ[a ∧ b](p)` into `σ[b](σ[a](p))` is an equivalence (`Equiv`)
when `b` is semantically error-free (`SPEC.md` §6.5). -/
theorem filter_split_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hb : Expr.ErrorFree C b) :
    Equiv C (.filter p (.and a b)) (.filter (.filter p a) b) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_assoc]
  congr 1; funext bag
  have hfn : (fun r => (evalE M (.row r ρ) (.and a b)).map truthOf) =
      (fun r => Outcomes.both ((evalE M (.row r ρ) a).map truthOf)
        ((evalE M (.row r ρ) b).map truthOf) fun v₁ v₂ => Outcomes.pure (kleeneAnd v₁ v₂)) := by
    funext r
    exact evalE_and_map_truthOf M (.row r ρ) a b
  rw [hfn, evalBagFilter_and bag
    (fun r => evalE_map_truthOf_nonempty M (.row r ρ) a)
    (fun r => evalE_map_truthOf_nonempty M (.row r ρ) b)
    (fun r _ herr => by
      rcases herr with ⟨x, hx, hxe⟩
      cases x with
      | error u => cases u; exact hb M hM (.row r ρ) hx
      | ok _ => cases hxe)]

/-- Splitting `σ[a ∧ b](p)` into `σ[b](σ[a](p))` is unconditionally an
error-removing refinement (`RefinesRemoveErr`): rows rejected by `a` no longer
evaluate `b` (`SPEC.md` §6.5). -/
theorem filter_split [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy) :
    RefinesRemoveErr C (.filter p (.and a b)) (.filter (.filter p a) b) := by
  intro M _ ρ hne r hr
  simp only [eval, Outcomes.bind_assoc] at hne hr ⊢
  rcases hr with ⟨rfl, herr⟩ | ⟨bag, hbag, hres⟩
  · exact Or.inl ⟨rfl, herr⟩
  · refine Or.inr ⟨bag, hbag, ?_⟩
    have hne_bag : .error () ∉ evalBagFilter bag fun row =>
        (evalE M (.row row ρ) (.and a b)).map truthOf :=
      fun herr => hne (Or.inr ⟨bag, hbag, herr⟩)
    have hfn : (fun row => (evalE M (.row row ρ) (.and a b)).map truthOf) =
        (fun row => Outcomes.both ((evalE M (.row row ρ) a).map truthOf)
          ((evalE M (.row row ρ) b).map truthOf) fun v₁ v₂ => Outcomes.pure (kleeneAnd v₁ v₂)) := by
      funext row
      exact evalE_and_map_truthOf M (.row row ρ) a b
    dsimp only at hres ⊢
    rw [hfn] at hne_bag ⊢
    have hne_b : ∀ row ∈ bag, .error () ∉ (evalE M (.row row ρ) b).map truthOf := by
      intro row hrow herr_b
      apply hne_bag
      refine error_mem_evalBagFilter_of_mem
        (fun x => by
          obtain ⟨rx, hrx⟩ := evalE_map_truthOf_nonempty M (.row x ρ) a
          obtain ⟨ry, hry⟩ := evalE_map_truthOf_nonempty M (.row x ρ) b
          cases rx with
          | error u => cases u; exact ⟨.error (), .error (), hrx, ry, hry, rfl⟩
          | ok va =>
            cases ry with
            | error u => cases u; exact ⟨.error (), .ok va, hrx, .error (), hry, rfl⟩
            | ok vb => exact ⟨.ok (kleeneAnd va vb), .ok va, hrx, .ok vb, hry, rfl⟩)
        hrow ?_
      obtain ⟨ra, hra⟩ := evalE_map_truthOf_nonempty M (.row row ρ) a
      exact ⟨ra, hra, .error (), herr_b, by cases ra <;> rfl⟩
    rw [evalBagFilter_and bag
      (fun row => evalE_map_truthOf_nonempty M (.row row ρ) a)
      (fun row => evalE_map_truthOf_nonempty M (.row row ρ) b)
      hne_b]
    exact hres

/-- Merging stacked filters `σ[b](σ[a](p))` into `σ[a ∧ b](p)` is an equivalence
(`Equiv`) when the outer predicate `b` is semantically error-free (`SPEC.md` §6.5). -/
theorem filter_merge [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hb : Expr.ErrorFree C b) :
    Equiv C (.filter (.filter p a) b) (.filter p (.and a b)) :=
  Rel.symm (filter_split_equiv p a b hb)

/-! ## Commuting stacked filters -/

/-- Commuting stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` is an
equivalence (`Equiv`) when both predicates are semantically error-free
(`SPEC.md` §6.5). Merge, commute the conjunction, split. -/
theorem filter_comm_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (ha : Expr.ErrorFree C a) (hb : Expr.ErrorFree C b) :
    Equiv C (.filter (.filter p a) b) (.filter (.filter p b) a) :=
  Rel.trans (filter_merge p a b hb)
    (Rel.trans (filter_congr (Rel.refl _ C p) (Expr.and_comm a b)) (filter_split_equiv p b a ha))

/-- Commuting stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` is an
error-removing refinement (`RefinesRemoveErr`) when `b`, the predicate that moves
inward and is then evaluated on every row of `p`, is semantically error-free:
`a` is evaluated only on the rows `b` keeps (`SPEC.md` §6.5). Without it the
commuted plan can fail on a row `a` rejected (`Tests/Filter.lean`). -/
theorem filter_comm [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy) (hb : Expr.ErrorFree C b) :
    RefinesRemoveErr C (.filter (.filter p a) b) (.filter (.filter p b) a) :=
  Rel.trans
    (Rel.of_equiv _ (Rel.trans (filter_merge p a b hb)
      (filter_congr (Rel.refl _ C p) (Expr.and_comm a b))))
    (filter_split p b a)

/-! ## Literal predicates -/

/-- A filter on a literal keeps every row of every bag of its input, or none. -/
private theorem eval_filter_lit (M : Model D) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) :
    eval M ρ (.filter p (.lit v)) =
      (eval M ρ p).bind fun b => Outcomes.pure (if truthOf v = some true then b else 0) := by
  simp only [eval, evalE, Outcomes.map_pure, evalBagFilter_const]

/-- Dropping a filter on the literal `TRUE`, `σ[TRUE](p) → p`, is an equivalence
(`Equiv`) (`SPEC.md` §6.5). -/
theorem filter_true [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) :
    Equiv C (.filter p (.lit (some (D.ofBool true)))) p := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval_filter_lit, truthOf_ofBool, ↓reduceIte]
  exact (Outcomes.bind_pure_self _).symm

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is an equivalence (`Equiv`) when `p` is
semantically error-free (`SPEC.md` §6.5). -/
theorem filter_false_equiv {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hp : Plan.ErrorFree C p) :
    Equiv C (.filter p (.lit v)) (.values .nil) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval_filter_lit, hv, ↓reduceIte,
    Outcomes.bind_const (eval_nonempty M ρ p) (hp M hM ρ)]
  rfl

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is unconditionally an error-removing
refinement (`RefinesRemoveErr`): `p` is no longer evaluated (`SPEC.md` §6.5). -/
theorem filter_false {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true) :
    RefinesRemoveErr C (.filter p (.lit v)) (.values .nil) := by
  intro M _ ρ hne
  simp only [eval_filter_lit, hv, ↓reduceIte] at hne ⊢
  have hp : .error () ∉ eval M ρ p := fun herr => hne (Or.inl ⟨rfl, herr⟩)
  rw [Outcomes.bind_const (eval_nonempty M ρ p) hp]
  exact subset_refl _

/-! ## Through `UNION ALL` -/

/-- Pushing a filter into both inputs of a `UNION ALL`,
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)`, is unconditionally an equivalence (`Equiv`):
both sides evaluate `e` on every row of both inputs (`SPEC.md` §6.5). -/
theorem filter_union {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (l r : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter (.setOp .union true l r) e) (.setOp .union true (.filter l e) (.filter r e)) := by
  intro M _ ρ
  have hF : ∀ b : Bag D s, (evalBagFilter b fun x => (evalE M (.row x ρ) e).map truthOf).Nonempty :=
    fun b => evalBagFilter_nonempty b fun x => evalE_map_truthOf_nonempty M (.row x ρ) e
  simp only [Outcomes.Rel, eval, ↓reduceIte, Outcomes.bind_both, Outcomes.bind_pure,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) hF hF]
  congr 1; funext bl br
  exact (evalBagFilter_add bl br fun x => evalE_map_truthOf_nonempty M (.row x ρ) e).symm

/-! ## Into an inner join's condition -/

/-- Moving a filter into an inner join's condition, `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`,
is an equivalence (`Equiv`) when `e` is semantically error-free: filter split
and merge on the bag of pairs (`SPEC.md` §6.5). Without it this is not a law:
`c ∧ e` evaluates `e` on the pairs `c` rejects (`Tests/Filter.lean`). -/
theorem filter_join [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) :
    Equiv C (.filter (.join .inner l r c) e) (.join .inner l r (.and c e)) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_both, evalE_and_map_truthOf]
  congr 1; funext bl br
  exact evalBagFilter_and _ (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) e)
    (fun xy _ => error_not_mem_map_truthOf (he M hM (.row xy ρ)))

/-! ## Below one side of an inner join -/

/-- Both sides of `filter_join_left`, related by `g` when `e` cannot fail, and
either `g` removes errors or `c` cannot fail either (`evalBagFilter_bind_filter_rel`
on each pair of input bags). -/
private theorem filter_join_left_rel {M : Model D} {Γ : Ctx D} {a b : Schema D}
    {ρ : Valuation D Γ} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : ∀ x, .error () ∉ evalE M (.row x ρ) e) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ xy, .error () ∉ evalE M (.row xy ρ) c)) :
    Outcomes.Rel g (eval M ρ (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl))))
      (eval M ρ (.join .inner (.filter l e) r c)) := by
  obtain ⟨fc, hfc⟩ := exists_det_truthOf M ρ c
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inl))).map truthOf = {fe xy.split.1} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inl ρ (Row.get_append_inl xy.split.1 xy.split.2)) e]
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hR,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
      (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
      fun _ => ⟨_, rfl⟩]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (eval_nonempty M ρ l) (eval_nonempty M ρ r)
    (Outcomes.Rel.refl g _) (Outcomes.Rel.refl g _) fun bl br => ?_
  simp only [Outcomes.both_pure_right, hfc, hfe, hfe',
    evalBagFilter_bind_ne_error bl (det_ne_error hfe he)]
  refine evalBagFilter_bind_filter_rel _ _ fc fe (fun xy => xy.split.1) (det_ne_error hfe he)
    (map_append_product_filter_left bl br _) ?_
  rcases hg with rfl | ⟨rfl, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, det_ne_error hfc hc⟩

/-- Both sides of `filter_join_right`, related by `g` under the hypotheses of
`filter_join_left_rel`. -/
private theorem filter_join_right_rel {M : Model D} {Γ : Ctx D} {a b : Schema D}
    {ρ : Valuation D Γ} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : ∀ y, .error () ∉ evalE M (.row y ρ) e) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ xy, .error () ∉ evalE M (.row xy ρ) c)) :
    Outcomes.Rel g (eval M ρ (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr))))
      (eval M ρ (.join .inner l (.filter r e) c)) := by
  obtain ⟨fc, hfc⟩ := exists_det_truthOf M ρ c
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inr))).map truthOf = {fe xy.split.2} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inr ρ (Row.get_append_inr xy.split.1 xy.split.2)) e]
  have hL : eval M ρ l = (eval M ρ l).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hL,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) (fun _ => ⟨_, rfl⟩)
      fun br => evalBagFilter_nonempty br fun y => evalE_map_truthOf_nonempty M (.row y ρ) e]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (eval_nonempty M ρ l) (eval_nonempty M ρ r)
    (Outcomes.Rel.refl g _) (Outcomes.Rel.refl g _) fun bl br => ?_
  simp only [Outcomes.both_pure_left, hfc, hfe, hfe',
    evalBagFilter_bind_ne_error br (det_ne_error hfe he)]
  refine evalBagFilter_bind_filter_rel _ _ fc fe (fun xy => xy.split.2) (det_ne_error hfe he)
    (map_append_product_filter_right bl br _) ?_
  rcases hg with rfl | ⟨rfl, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, det_ne_error hfc hc⟩

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an equivalence (`Equiv`) when `e` and `c` are semantically error-free
(`SPEC.md` §6.5). -/
theorem filter_join_left_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e) (hc : Expr.ErrorFree C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) :=
  fun M hM ρ => filter_join_left_rel l r c e (fun x => he M hM (.row x ρ))
    (Or.inr ⟨rfl, fun xy => hc M hM (.row xy ρ)⟩)

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free: `c` is evaluated only on the pairs whose left row `e` keeps
(`SPEC.md` §6.5). Without it this is not a law: the pushed filter evaluates `e`
on left rows that have no pair, for instance when `r` is empty
(`Tests/Filter.lean`). -/
theorem filter_join_left {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) :=
  fun M hM ρ => filter_join_left_rel l r c e (fun x => he M hM (.row x ρ)) (Or.inl rfl)

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an equivalence (`Equiv`) when `e` and `c` are semantically error-free
(`SPEC.md` §6.5). -/
theorem filter_join_right_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e) (hc : Expr.ErrorFree C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) :=
  fun M hM ρ => filter_join_right_rel l r c e (fun y => he M hM (.row y ρ))
    (Or.inr ⟨rfl, fun xy => hc M hM (.row xy ρ)⟩)

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free: `c` is evaluated only on the pairs whose right row `e` keeps
(`SPEC.md` §6.5). -/
theorem filter_join_right {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) :=
  fun M hM ρ => filter_join_right_rel l r c e (fun y => he M hM (.row y ρ)) (Or.inl rfl)

/-! ## Ternary partition -/

/-- Semantic determinism of a plan under constraints `C`: for every model `M ⊨ C`
and valuation `ρ`, `eval M ρ p` has at most one outcome (hence exactly one, by
`eval_nonempty`). It mirrors `Expr.Deterministic`; the `deterministic` analysis
of `SPEC.md` §7 (M2) will target it. A Core plan can fail it only through
`distinct` or `UNION` without `ALL` at a type whose `gkey` is not injective. -/
def Plan.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (eval M ρ p).Subsingleton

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

/-- The ternary partition of every bag of `o` by a deterministic reading `f` of a
predicate: the union of its rows where `f` is true, false and `NULL`. -/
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

/-- Partitioning one of the outcomes of `o` gives outcomes of partitioning `o`. -/
private theorem partition_mono {s : Schema D} {o : Outcomes (Bag D s)} (ho : o.Nonempty)
    (f : Row D s → Except Unit (Option Bool)) {r : Except Unit (Bag D s)} (hr : r ∈ o) :
    partition {r} f ⊆ partition o f := by
  -- Each third of the partition binds `o` to a total filter, monotonically in `o`.
  have hF : ∀ h : Row D s → Except Unit (Option Bool),
      (o.bind fun b => evalBagFilter b fun x => {h x}).Nonempty :=
    fun _ => Outcomes.bind_nonempty ho fun b => evalBagFilter_nonempty b fun _ => ⟨_, rfl⟩
  have hbind : ∀ h : Row D s → Except Unit (Option Bool), Outcomes.Rel .refines
      (o.bind fun b => evalBagFilter b fun x => {h x})
      (({r} : Outcomes (Bag D s)).bind fun b => evalBagFilter b fun x => {h x}) :=
    fun _ => Outcomes.Rel.bind (Set.singleton_subset_iff.mpr hr) fun _ => Outcomes.Rel.refl _ _
  exact Outcomes.Rel.both
    (Outcomes.both_nonempty (hF _) (hF _) fun _ _ => ⟨_, rfl⟩) (hF _)
    (Outcomes.Rel.both (hF _) (hF _) (hbind f) (hbind _) fun _ _ => Outcomes.Rel.refl _ _)
    (hbind _) fun _ _ => Outcomes.Rel.refl _ _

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
(`RefinesRemoveErr`): every row of `p` has exactly one of the three truth values
of `e`, and the left side fails where `e` fails on a row (`SPEC.md` §6.5). -/
theorem filter_partition [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    RefinesRemoveErr C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M _ ρ hne r hr
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  rw [eval_partition M ρ p e hf] at hne ⊢
  have hsub := partition_mono (eval_nonempty M ρ p) f hr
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
not an equivalence in general: the left side evaluates `p` three times, and a `p`
with implementation-defined choice can return a different bag each time. -/
theorem filter_partition_refines [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) :
    Refines C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M hM ρ r hr
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  rw [eval_partition M ρ p e hf]
  have hsub := partition_mono (eval_nonempty M ρ p) f hr
  cases r with
  | error u =>
    cases u
    change partition Outcomes.err f ⊆ _ at hsub
    rw [partition_err] at hsub
    exact hsub rfl
  | ok b =>
    have h : ¬ ∃ x ∈ b, f x = .error () :=
      fun ⟨x, _, hx⟩ => det_ne_error hf (fun r => he M hM (.row r ρ)) x hx
    change partition (Outcomes.pure b) f ⊆ _ at hsub
    rw [partition_pure] at hsub
    simp only [h, ↓reduceIte] at hsub
    exact hsub rfl

/-- The ternary partition `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p` is an
equivalence (`Equiv`) when `e` is semantically error-free and `p` is
deterministic (`SPEC.md` §6.5). -/
theorem filter_partition_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (hp : Plan.Deterministic C p) :
    Equiv C
      (.setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
        (.filter p (.isNull e)))
      p := by
  intro M hM ρ
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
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

/-! ## Rule soundness -/

/-- Soundness of `filterSplit` at `RefinesRemoveErr`. -/
theorem filterSplit_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterSplit p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' e =>
    cases e with
    | and a b =>
      simp only [filterSplit, Option.some.injEq] at h
      subst h
      exact filter_split p' a b
    | _ => simp only [filterSplit, reduceCtorEq] at h
  | _ => simp only [filterSplit, reduceCtorEq] at h

/-- Soundness of `filterSplitEquiv` at `Equiv`. -/
theorem filterSplitEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterSplitEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases e with
    | and a b =>
      simp only [filterSplitEquiv] at h
      split at h
      · rename_i hb
        cases h
        exact filter_split_equiv p' a b (Expr.errorFree_sound hb)
      · cases h
    | _ => simp only [filterSplitEquiv, reduceCtorEq] at h
  | _ => simp only [filterSplitEquiv, reduceCtorEq] at h

/-- Soundness of `filterMerge` at `Equiv`. -/
theorem filterMerge_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterMerge p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' b =>
    cases p' with
    | filter p₀ a =>
      simp only [filterMerge] at h
      split at h
      · rename_i hb
        cases h
        exact filter_merge p₀ a b (Expr.errorFree_sound hb)
      · cases h
    | _ => simp only [filterMerge, reduceCtorEq] at h
  | _ => simp only [filterMerge, reduceCtorEq] at h

/-- Soundness of `filterComm` at `RefinesRemoveErr`. -/
theorem filterComm_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterComm p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' b =>
    cases p' with
    | filter p₀ a =>
      simp only [filterComm] at h
      split at h
      · rename_i hb
        cases h
        exact filter_comm p₀ a b (Expr.errorFree_sound hb)
      · cases h
    | _ => simp only [filterComm, reduceCtorEq] at h
  | _ => simp only [filterComm, reduceCtorEq] at h

/-- Soundness of `filterCommEquiv` at `Equiv`. -/
theorem filterCommEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterCommEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' b =>
    cases p' with
    | filter p₀ a =>
      simp only [filterCommEquiv] at h
      split at h
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        cases h
        exact filter_comm_equiv p₀ a b (Expr.errorFree_sound hab.2) (Expr.errorFree_sound hab.1)
      · cases h
    | _ => simp only [filterCommEquiv, reduceCtorEq] at h
  | _ => simp only [filterCommEquiv, reduceCtorEq] at h

/-- Soundness of `filterTrue` at `Equiv`. -/
theorem filterTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterTrue p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    simp only [filterTrue] at h
    split at h
    · rename_i he
      cases h
      rw [Expr.eq_lit_of_boolLit? he]
      exact filter_true _
    · cases h
  | _ => simp only [filterTrue, reduceCtorEq] at h

/-- A predicate recognised by `Expr.isRejectLit` is a literal that is not `TRUE`. -/
theorem Expr.eq_lit_of_isRejectLit [LawfulDialect D] {Γ : Ctx D} {e : Expr D Γ D.boolTy}
    (h : e.isRejectLit = true) : ∃ v, e = .lit v ∧ truthOf v ≠ some true := by
  simp only [Expr.isRejectLit, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨none, Expr.eq_lit_none_of_isNullLit h, nofun⟩
  · refine ⟨some (D.ofBool false), Expr.eq_lit_of_boolLit? h, ?_⟩
    rw [truthOf_ofBool]
    exact nofun

/-- Soundness of `filterFalse` at `RefinesRemoveErr`. -/
theorem filterFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterFalse p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' e =>
    simp only [filterFalse] at h
    split at h
    · rename_i he
      cases h
      obtain ⟨v, rfl, hv⟩ := Expr.eq_lit_of_isRejectLit he
      exact filter_false p' v hv
    · cases h
  | _ => simp only [filterFalse, reduceCtorEq] at h

/-- Soundness of `filterFalseEquiv` at `Equiv`. -/
theorem filterFalseEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterFalseEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    simp only [filterFalseEquiv] at h
    split at h
    · rename_i hep
      simp only [Bool.and_eq_true] at hep
      cases h
      obtain ⟨v, rfl, hv⟩ := Expr.eq_lit_of_isRejectLit hep.1
      exact filter_false_equiv p' v hv (Plan.errorFree_sound hep.2)
    · cases h
  | _ => simp only [filterFalseEquiv, reduceCtorEq] at h

/-- Soundness of `filterPushUnion` at `Equiv`. -/
theorem filterPushUnion_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterPushUnion p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | setOp op all l r =>
      cases op with
      | union =>
        cases all with
        | true =>
          simp only [filterPushUnion, Option.some.injEq] at h
          subst h
          exact filter_union l r e
        | false => simp only [filterPushUnion, reduceCtorEq] at h
    | _ => simp only [filterPushUnion, reduceCtorEq] at h
  | _ => simp only [filterPushUnion, reduceCtorEq] at h

/-- Soundness of `filterIntoJoin` at `Equiv`. -/
theorem filterIntoJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterIntoJoin p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterIntoJoin] at h
        split at h
        · rename_i he
          cases h
          exact filter_join l r c e (Expr.errorFree_sound he)
        · cases h
    | _ => simp only [filterIntoJoin, reduceCtorEq] at h
  | _ => simp only [filterIntoJoin, reduceCtorEq] at h

/-- Soundness of `filterPushJoinLeft` at `RefinesRemoveErr`. -/
theorem filterPushJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinLeft p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinLeft] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i he
            cases h
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) e hren]
            exact filter_join_left l r c e' (Expr.errorFree_sound he)
          · cases h
    | _ => simp only [filterPushJoinLeft, reduceCtorEq] at h
  | _ => simp only [filterPushJoinLeft, reduceCtorEq] at h

/-- Soundness of `filterPushJoinLeftEquiv` at `Equiv`. -/
theorem filterPushJoinLeftEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinLeftEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinLeftEquiv] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i hec
            simp only [Bool.and_eq_true] at hec
            cases h
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) e hren]
            exact filter_join_left_equiv l r c e' (Expr.errorFree_sound hec.1)
              (Expr.errorFree_sound hec.2)
          · cases h
    | _ => simp only [filterPushJoinLeftEquiv, reduceCtorEq] at h
  | _ => simp only [filterPushJoinLeftEquiv, reduceCtorEq] at h

/-- Soundness of `filterPushJoinRight` at `RefinesRemoveErr`. -/
theorem filterPushJoinRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinRight p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinRight] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropLeft) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i he
            cases h
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inr_of_dropLeft col hc) e hren]
            exact filter_join_right l r c e' (Expr.errorFree_sound he)
          · cases h
    | _ => simp only [filterPushJoinRight, reduceCtorEq] at h
  | _ => simp only [filterPushJoinRight, reduceCtorEq] at h

/-- Soundness of `filterPushJoinRightEquiv` at `Equiv`. -/
theorem filterPushJoinRightEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinRightEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinRightEquiv] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropLeft) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i hec
            simp only [Bool.and_eq_true] at hec
            cases h
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inr_of_dropLeft col hc) e hren]
            exact filter_join_right_equiv l r c e' (Expr.errorFree_sound hec.1)
              (Expr.errorFree_sound hec.2)
          · cases h
    | _ => simp only [filterPushJoinRightEquiv, reduceCtorEq] at h
  | _ => simp only [filterPushJoinRightEquiv, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

/-- Concrete example: `filter_split_equiv` on a base table with a literal second predicate. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.scan t) (.and a (.lit (some (D.ofBool true)))))
      (.filter (.filter (.scan t) a) (.lit (some (D.ofBool true)))) :=
  filter_split_equiv (.scan t) a (.lit (some (D.ofBool true))) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_split` applies unconditionally at `RefinesRemoveErr`. -/
example [LawfulDialect D] (t : Table D) (a b : Expr D [.row t.schema] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.scan t) (.and a b))
      (.filter (.filter (.scan t) a) b) :=
  filter_split (.scan t) a b

/-- Concrete example: `filter_merge` on a base table with a literal outer predicate. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.filter (.scan t) a) (.lit (some (D.ofBool true))))
      (.filter (.scan t) (.and a (.lit (some (D.ofBool true))))) :=
  filter_merge (.scan t) a (.lit (some (D.ofBool true))) (Expr.errorFree_sound rfl)

/-- `TRUE IS NULL`, which is `FALSE`: a predicate that cannot fail, for the
examples. -/
private abbrev trueIsNull {Γ : Ctx D} : Expr D Γ D.boolTy := .isNull (.lit (some (D.ofBool true)))

/-- Concrete example: `filter_comm_equiv` on a base table with `TRUE IS NULL`
and a literal. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) []
      (.filter (.filter (.scan t) trueIsNull) (.lit (some (D.ofBool false))))
      (.filter (.filter (.scan t) (.lit (some (D.ofBool false)))) trueIsNull) :=
  filter_comm_equiv (.scan t) trueIsNull (.lit (some (D.ofBool false)))
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_comm` applies with an arbitrary inner predicate. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.filter (.scan t) a) trueIsNull)
      (.filter (.filter (.scan t) trueIsNull) a) :=
  filter_comm (.scan t) a trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_true` on a base table. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) [] (.filter (.scan t) (.lit (some (D.ofBool true)))) (.scan t) :=
  filter_true (.scan t)

/-- Concrete example: `filter_false_equiv` on a base table, which cannot fail. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) [] (.filter (.scan t) (.lit none)) (.values .nil) :=
  filter_false_equiv (.scan t) none nofun (Plan.errorFree_sound rfl)

/-- Concrete example: `filter_false` applies to any input. -/
example [LawfulDialect D] {s : Schema D} (p : Plan D [] s) :
    RefinesRemoveErr [] (.filter p (.lit (some (D.ofBool false)))) (.values .nil) :=
  filter_false p (some (D.ofBool false)) (by rw [truthOf_ofBool]; exact nofun)

/-- Concrete example: `filter_union` on a base table and a filter of it. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.setOp .union true (.scan t) (.filter (.scan t) (.not e))) e)
      (.setOp .union true (.filter (.scan t) e) (.filter (.filter (.scan t) (.not e)) e)) :=
  filter_union (.scan t) (.filter (.scan t) (.not e)) e

/-- Concrete example: `filter_join` on two base tables with `TRUE IS NULL`. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c) trueIsNull)
      (.join .inner (.scan t₁) (.scan t₂) (.and c trueIsNull)) :=
  filter_join (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_left_equiv` on two base tables. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) trueIsNull)
        ((trueIsNull : Expr D [.row t₁.schema] D.boolTy).rename
          (Ren.mapHead (Col.inl (b := t₂.schema)))))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) trueIsNull) :=
  filter_join_left_equiv (.scan t₁) (.scan t₂) trueIsNull trueIsNull
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_left` applies with an arbitrary join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c)
        ((trueIsNull : Expr D [.row t₁.schema] D.boolTy).rename
          (Ren.mapHead (Col.inl (b := t₂.schema)))))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) c) :=
  filter_join_left (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_right_equiv` on two base tables. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) trueIsNull)
        ((trueIsNull : Expr D [.row t₂.schema] D.boolTy).rename
          (Ren.mapHead (Col.inr (a := t₁.schema)))))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) trueIsNull) :=
  filter_join_right_equiv (.scan t₁) (.scan t₂) trueIsNull trueIsNull
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_right` applies with an arbitrary join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c)
        ((trueIsNull : Expr D [.row t₂.schema] D.boolTy).rename
          (Ren.mapHead (Col.inr (a := t₁.schema)))))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) c) :=
  filter_join_right (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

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
    fun _ _ _ => Set.subsingleton_singleton

end Sqlemma
