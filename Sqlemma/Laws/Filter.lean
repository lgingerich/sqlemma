module

public import Sqlemma.Laws.Boolean
public import Sqlemma.Rewrite.Filter

/-!
# Filter laws and rule soundness

Proves the filter laws of `SPEC.md` §12 step 6 that keep the filter above its
input, and the soundness of their rules in `Rewrite/Filter.lean` (`SPEC.md` §6.5,
§8.1):

* split and merge (`filter_split_equiv`, `filter_split`, `filter_merge`);
* commutation (`filter_comm_equiv`, `filter_comm`);
* literal predicates (`filter_true`, `filter_false_equiv`, `filter_false`);
* through `UNION ALL` (`filter_push_union`).

The truth values of a conjunction (`evalE_and_map_truthOf`) and a conjunctive bag
filter against two filters in turn (`evalBagFilter_and_removeErr`) are shared
with the join laws. Every filter pushdown below another operator is in
`Laws/FilterPush.lean`, and the ternary partition in `Laws/FilterPartition.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The mapped three-valued outcome of `Expr.and a b` is the `Outcomes.both` of
the mapped operands combined with `kleeneAnd`. -/
theorem evalE_and_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a b : Expr D Γ D.boolTy) :
    (evalE M ρ (.and a b)).map truthOf =
      Outcomes.both ((evalE M ρ a).map truthOf) ((evalE M ρ b).map truthOf) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂) := by
  simp only [evalE, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext x y
  rw [Outcomes.map_pure, truthOf_ofTruth]

/-- Splitting `σ[a ∧ b](p)` into `σ[b](σ[a](p))` is an equivalence (`Equiv`)
when `b` is semantically error-free and terminating (`SPEC.md` §6.5). -/
theorem filter_split_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hb : Expr.ErrorFree C b) (hbt : Expr.Terminates C b) :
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
    (fun r _ => error_not_mem_map_truthOf (hb M hM (.row r ρ)))
    (fun r _ => diverge_not_mem_map_truthOf (hbt M hM (.row r ρ)))]

/-- Filtering a bag by a Kleene conjunction, and filtering it by the two conjuncts
in turn, are related by `RefinesRemoveErr` when `p₂` never diverges: the second
filter evaluates `p₂` only on the elements `p₁` keeps, and where the first form
cannot fail, `p₂` cannot fail on any element, so `evalBagFilter_and` applies. -/
theorem evalBagFilter_and_removeErr {α : Type} (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hnd₂ : ∀ x ∈ b, .diverge ∉ p₂ x) :
    Outcomes.Rel .refinesRemoveErr
      (evalBagFilter b fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalBagFilter b p₁).bind fun b' => evalBagFilter b' p₂) := by
  intro hne
  have hne₂ : ∀ x ∈ b, .err ∉ p₂ x := fun x hx herr => hne <|
    error_mem_evalBagFilter_of_mem
      (fun y => Outcomes.both_nonempty (hp₁ y) (hp₂ y) fun _ _ => ⟨_, rfl⟩) hx
      (let ⟨r₁, hr₁⟩ := hp₁ x; ⟨r₁, hr₁, .err, herr, by cases r₁ <;> first | rfl | exact Or.inl rfl⟩)
  rw [evalBagFilter_and b hp₁ hp₂ hne₂ hnd₂]

/-- Splitting `σ[a ∧ b](p)` into `σ[b](σ[a](p))` is an error-removing refinement
(`RefinesRemoveErr`) when `b` terminates: rows rejected by `a` no longer
evaluate `b` (`SPEC.md` §6.5). -/
theorem filter_split [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hbt : Expr.Terminates C b) :
    RefinesRemoveErr C (.filter p (.and a b)) (.filter (.filter p a) b) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_assoc, evalE_and_map_truthOf]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun bag =>
    evalBagFilter_and_removeErr bag (fun r => evalE_map_truthOf_nonempty M (.row r ρ) a)
      (fun r => evalE_map_truthOf_nonempty M (.row r ρ) b)
      (fun r _ => diverge_not_mem_map_truthOf (hbt M hM (.row r ρ)))

/-- Merging stacked filters `σ[b](σ[a](p))` into `σ[a ∧ b](p)` is an equivalence
(`Equiv`) when the outer predicate `b` is semantically error-free and terminating
(`SPEC.md` §6.5). -/
theorem filter_merge [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hb : Expr.ErrorFree C b) (hbt : Expr.Terminates C b) :
    Equiv C (.filter (.filter p a) b) (.filter p (.and a b)) :=
  Rel.symm (filter_split_equiv p a b hb hbt)

/-! ## Commuting stacked filters -/

/-- Commuting stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` is an
equivalence (`Equiv`) when both predicates are semantically error-free and
terminating (`SPEC.md` §6.5). Merge, commute the conjunction, split. -/
theorem filter_comm_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (ha : Expr.ErrorFree C a) (hat : Expr.Terminates C a)
    (hb : Expr.ErrorFree C b) (hbt : Expr.Terminates C b) :
    Equiv C (.filter (.filter p a) b) (.filter (.filter p b) a) :=
  Rel.trans (filter_merge p a b hb hbt)
    (Rel.trans (filter_congr (Rel.refl _ C p) (Expr.and_comm a b))
      (filter_split_equiv p b a ha hat))

/-- Commuting stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` is an
error-removing refinement (`RefinesRemoveErr`) when `b` is semantically
error-free and terminating, and `a` is terminating (`SPEC.md` §6.5). -/
theorem filter_comm [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy)
    (hat : Expr.Terminates C a) (hb : Expr.ErrorFree C b) (hbt : Expr.Terminates C b) :
    RefinesRemoveErr C (.filter (.filter p a) b) (.filter (.filter p b) a) :=
  Rel.trans
    (Rel.of_equiv _ (Rel.trans (filter_merge p a b hb hbt)
      (filter_congr (Rel.refl _ C p) (Expr.and_comm a b))))
    (filter_split p b a hat)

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

/-- Both sides of `filter_false`, related by `g` when `p` terminates and either
`g` removes errors or `p` cannot fail. -/
private theorem filter_false_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hdiv : .diverge ∉ eval M ρ p) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ .err ∉ eval M ρ p)) :
    Outcomes.Rel g (eval M ρ (.filter p (.lit v))) (eval M ρ (.values .nil)) := by
  rw [eval_filter_lit]
  refine Outcomes.Rel.of_eq_of_err (fun hp => ?_) (fun hp => Or.inl ⟨rfl, hp⟩) hg
  simp only [hv, ↓reduceIte, Outcomes.bind_const (eval_nonempty M ρ p) hp hdiv]
  rfl

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is an equivalence (`Equiv`) when `p` is
semantically error-free and terminating (`SPEC.md` §6.5). -/
theorem filter_false_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hp : Plan.ErrorFree C p) (hpt : Plan.Terminates C p) :
    Equiv C (.filter p (.lit v)) (.values .nil) :=
  fun M hM ρ => filter_false_rel p v hv (hpt M hM ρ) (Or.inr ⟨rfl, hp M hM ρ⟩)

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is an error-removing refinement
(`RefinesRemoveErr`) when `p` terminates (`SPEC.md` §6.5). -/
theorem filter_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hpt : Plan.Terminates C p) :
    RefinesRemoveErr C (.filter p (.lit v)) (.values .nil) :=
  fun M hM ρ => filter_false_rel p v hv (hpt M hM ρ) (Or.inl rfl)

/-! ## Through `UNION ALL` -/

/-- Pushing a filter into both inputs of a `UNION ALL`,
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)`, is an equivalence (`Equiv`) when `e` is
error-free and terminating, both branches are error-free and terminating, or
both branches and `e` all terminate (`SPEC.md` §6.5). -/
theorem filter_push_union [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (l r : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (hcond : (Expr.ErrorFree C e ∧ Expr.Terminates C e) ∨
      (Plan.ErrorFree C l ∧ Plan.Terminates C l ∧ Plan.ErrorFree C r ∧ Plan.Terminates C r) ∨
      (Plan.Terminates C l ∧ Plan.Terminates C r ∧ Expr.Terminates C e)) :
    Equiv C (.filter (.setOp .union true l r) e) (.setOp .union true (.filter l e) (.filter r e)) := by
  intro M hM ρ
  have hF : ∀ b : Bag D s, (evalBagFilter b fun x => (evalE M (.row x ρ) e).map truthOf).Nonempty :=
    fun b => evalBagFilter_nonempty b fun x => evalE_map_truthOf_nonempty M (.row x ρ) e
  have hLd : .diverge ∈ eval M ρ l → ∀ br, .ok br ∈ eval M ρ r →
      .err ∉ evalBagFilter br fun x => (evalE M (.row x ρ) e).map truthOf := by
    intro hdl _ _
    rcases hcond with ⟨hef, _⟩ | ⟨_, htl, _, _⟩ | ⟨htl, _, _⟩
    · exact error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (hef M hM (.row x ρ))
    · exact absurd hdl (htl M hM ρ)
    · exact absurd hdl (htl M hM ρ)
  have hLe : .err ∈ eval M ρ l → ∀ br, .ok br ∈ eval M ρ r →
      .diverge ∉ evalBagFilter br fun x => (evalE M (.row x ρ) e).map truthOf := by
    intro hel _ _
    rcases hcond with ⟨_, het⟩ | ⟨hlef, _, _, _⟩ | ⟨_, _, het⟩
    · exact diverge_not_mem_evalBagFilter fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ))
    · exact absurd hel (hlef M hM ρ)
    · exact diverge_not_mem_evalBagFilter fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ))
  have hRd : .diverge ∈ eval M ρ r → ∀ bl, .ok bl ∈ eval M ρ l →
      .err ∉ evalBagFilter bl fun x => (evalE M (.row x ρ) e).map truthOf := by
    intro hdr _ _
    rcases hcond with ⟨hef, _⟩ | ⟨_, _, _, htr⟩ | ⟨_, htr, _⟩
    · exact error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (hef M hM (.row x ρ))
    · exact absurd hdr (htr M hM ρ)
    · exact absurd hdr (htr M hM ρ)
  have hRe : .err ∈ eval M ρ r → ∀ bl, .ok bl ∈ eval M ρ l →
      .diverge ∉ evalBagFilter bl fun x => (evalE M (.row x ρ) e).map truthOf := by
    intro her _ _
    rcases hcond with ⟨_, het⟩ | ⟨_, _, href, _⟩ | ⟨_, _, het⟩
    · exact diverge_not_mem_evalBagFilter fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ))
    · exact absurd her (href M hM ρ)
    · exact diverge_not_mem_evalBagFilter fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ))
  simp only [Outcomes.Rel, eval, ↓reduceIte, Outcomes.bind_both, Outcomes.bind_pure,
    Outcomes.both_bind_bind _ hF hF hLd hLe hRd hRe]
  congr 1; funext bl br
  exact (evalBagFilter_add bl br fun x => evalE_map_truthOf_nonempty M (.row x ρ) e).symm

/-! ## Rule soundness -/

/-- Soundness of `filterSplit`. -/
theorem filterSplit_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterSplit p = some (q, g)) :
    Rel g C p q := by
  unfold filterSplit at h
  split at h
  · rename_i p₀ a b
    split at h
    · rename_i hb; cases h
      exact filter_split_equiv p₀ a b (Expr.errorFree_sound hb)
        (Expr.terminates_sound (b.errorFree_terminates hb))
    · obtain ⟨hbt, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      exact filter_split p₀ a b (Expr.terminates_sound hbt)
  · cases h

/-- Soundness of `filterMerge`. -/
theorem filterMerge_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterMerge p = some (q, g)) :
    Rel g C p q := by
  unfold filterMerge at h
  split at h
  · rename_i p₀ a b
    obtain ⟨hb, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact filter_merge p₀ a b (Expr.errorFree_sound hb)
      (Expr.terminates_sound (b.errorFree_terminates hb))
  · cases h

/-- Soundness of `filterComm`. -/
theorem filterComm_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterComm p = some (q, g)) :
    Rel g C p q := by
  unfold filterComm at h
  split at h
  · rename_i p₀ a b
    split at h
    · rename_i hb
      split at h
      · rename_i ha; cases h
        exact filter_comm_equiv p₀ a b
          (Expr.errorFree_sound ha) (Expr.terminates_sound (a.errorFree_terminates ha))
          (Expr.errorFree_sound hb) (Expr.terminates_sound (b.errorFree_terminates hb))
      · obtain ⟨hat, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact filter_comm p₀ a b (Expr.terminates_sound hat)
          (Expr.errorFree_sound hb) (Expr.terminates_sound (b.errorFree_terminates hb))
    · cases h
  · cases h

/-- Soundness of `filterCommSubquery`. -/
theorem filterCommSubquery_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterCommSubquery p = some (q, g)) :
    Rel g C p q := by
  unfold filterCommSubquery at h
  split at h
  · rename_i p₀ a b
    obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true] at hcond
    exact filter_comm_equiv p₀ a b
      (Expr.errorFree_sound hcond.1.2) (Expr.terminates_sound (a.errorFree_terminates hcond.1.2))
      (Expr.errorFree_sound hcond.2) (Expr.terminates_sound (b.errorFree_terminates hcond.2))
  · cases h

/-- Soundness of `filterTrue`. -/
theorem filterTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterTrue p = some (q, g)) :
    Rel g C p q := by
  unfold filterTrue at h
  split at h
  · obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    rw [Expr.eq_lit_of_boolLit? he]
    exact filter_true _
  · cases h

/-- Soundness of `filterFalse`. -/
theorem filterFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterFalse p = some (q, g)) :
    Rel g C p q := by
  unfold filterFalse at h
  split at h
  · rename_i p₀ e
    split at h
    · rename_i he
      obtain ⟨v, rfl, hv⟩ := Expr.eq_lit_of_isRejectLit he
      split at h
      · rename_i hp; cases h
        exact filter_false_equiv p₀ v hv (Plan.errorFree_sound hp)
          (Plan.terminates_sound (p₀.errorFree_terminates hp))
      · obtain ⟨hpt, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact filter_false p₀ v hv (Plan.terminates_sound hpt)
    · cases h
  · cases h

/-- Soundness of `filterPushUnion`. -/
theorem filterPushUnion_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterPushUnion p = some (q, g)) :
    Rel g C p q := by
  unfold filterPushUnion at h
  split at h
  · rename_i l r e
    obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
    rcases hcond with (hef | ⟨hlef, href⟩) | ⟨⟨hlt, hrt⟩, het⟩
    · exact filter_push_union l r e (Or.inl ⟨Expr.errorFree_sound hef,
        Expr.terminates_sound (e.errorFree_terminates hef)⟩)
    · exact filter_push_union l r e (Or.inr (Or.inl ⟨Plan.errorFree_sound hlef,
        Plan.terminates_sound (l.errorFree_terminates hlef), Plan.errorFree_sound href,
        Plan.terminates_sound (r.errorFree_terminates href)⟩))
    · exact filter_push_union l r e (Or.inr (Or.inr ⟨Plan.terminates_sound hlt,
        Plan.terminates_sound hrt, Expr.terminates_sound het⟩))
  · cases h

/-! ## Non-vacuity examples -/

/-- Concrete example: `filter_split_equiv` on a base table with a literal second predicate. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.scan t) (.and a (.lit (some (D.ofBool true)))))
      (.filter (.filter (.scan t) a) (.lit (some (D.ofBool true)))) :=
  filter_split_equiv (.scan t) a (.lit (some (D.ofBool true)))
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_split` applies at `RefinesRemoveErr` when the second predicate terminates. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.scan t) (.and a (.lit (some (D.ofBool true)))))
      (.filter (.filter (.scan t) a) (.lit (some (D.ofBool true)))) :=
  filter_split (.scan t) a (.lit (some (D.ofBool true))) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_merge` on a base table with a literal outer predicate. -/
example [LawfulDialect D] (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.filter (.scan t) a) (.lit (some (D.ofBool true))))
      (.filter (.scan t) (.and a (.lit (some (D.ofBool true))))) :=
  filter_merge (.scan t) a (.lit (some (D.ofBool true)))
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

open Examples

/-- Concrete example: `filter_comm_equiv` on a base table with `TRUE IS NULL`
and a literal. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) []
      (.filter (.filter (.scan t) trueIsNull) (.lit (some (D.ofBool false))))
      (.filter (.filter (.scan t) (.lit (some (D.ofBool false)))) trueIsNull) :=
  filter_comm_equiv (.scan t) trueIsNull (.lit (some (D.ofBool false)))
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_comm` applies with a terminating inner predicate. -/
example [LawfulDialect D] (t : Table D) :
    RefinesRemoveErr (Γ := []) []
      (.filter (.filter (.scan t) (.lit (some (D.ofBool false)))) trueIsNull)
      (.filter (.filter (.scan t) trueIsNull) (.lit (some (D.ofBool false)))) :=
  filter_comm (.scan t) (.lit (some (D.ofBool false))) trueIsNull
    (Expr.terminates_sound rfl) (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_true` on a base table. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) [] (.filter (.scan t) (.lit (some (D.ofBool true)))) (.scan t) :=
  filter_true (.scan t)

/-- Concrete example: `filter_false_equiv` on a base table, which cannot fail or diverge. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) [] (.filter (.scan t) (.lit none)) (.values .nil) :=
  filter_false_equiv (.scan t) none nofun (Plan.errorFree_sound rfl) (Plan.terminates_sound rfl)

/-- Concrete example: `filter_false` applies to any terminating input. -/
example [LawfulDialect D] (t : Table D) :
    RefinesRemoveErr (Γ := []) [] (.filter (.scan t) (.lit (some (D.ofBool false)))) (.values .nil) :=
  filter_false (.scan t) (some (D.ofBool false)) (by rw [truthOf_ofBool]; exact nofun)
    (Plan.terminates_sound rfl)

/-- Concrete example: `filter_push_union` on a base table and a filter of it. -/
example [LawfulDialect D] (t : Table D) :
    Equiv (Γ := []) []
      (.filter (.setOp .union true (.scan t) (.filter (.scan t) (.not trueIsNull))) trueIsNull)
      (.setOp .union true (.filter (.scan t) trueIsNull)
        (.filter (.filter (.scan t) (.not trueIsNull)) trueIsNull)) :=
  filter_push_union (.scan t) (.filter (.scan t) (.not trueIsNull)) trueIsNull
    (Or.inl ⟨Expr.errorFree_sound rfl, Expr.terminates_sound rfl⟩)

/-- Concrete example (M7.1): `filter_split_equiv` on an error-free opaque UDF predicate. -/
example [LawfulDialect D] (u : D.Ty) (a : Expr D [.row [u]] D.boolTy) :
    let t : Table D := ⟨"t", [u]⟩
    let op : OpaqueOp D [u] D.boolTy :=
      { name := "ef_udf", errorFree := true, strict := false, deterministic := true }
    let b : Expr D [.row [u]] D.boolTy := .opaqueOp op (.cons (.var (.here Col.here)) .nil)
    Equiv (Γ := []) [] (.filter (.scan t) (.and a b)) (.filter (.filter (.scan t) a) b) :=
  filter_split_equiv (.scan ⟨"t", [u]⟩) a _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-! ## `NOT NULL` column `IS NULL` / `IS NOT NULL` elimination -/

private theorem elimIsNullVar_eval [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (nn : {t : D.Ty} → Var Γ t → Bool)
    (hnn : ∀ {t : D.Ty} (v : Var Γ t), nn v = true → ρ.lookup v ≠ none) :
    {t' : D.Ty} → {e e' : Expr D Γ t'} →
      e.elimIsNullVar nn = some e' →
      evalE M ρ e' = evalE M ρ e
  | _, .isNull e₀, e', h => by
    cases e₀ with
    | var v =>
      simp only [Expr.elimIsNullVar] at h
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h
        subst h
        have hne := hnn v hv
        simp only [evalE, Outcomes.bind_pure]
        cases hget : ρ.lookup v with
        | none => exact absurd hget hne
        | some _ => rfl
      · cases h
    | _ => cases h
  | _, .not e₀, e', h => by
    unfold Expr.elimIsNullVar at h
    split at h
    · rename_i v
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h
        subst h
        have hne := hnn v hv
        simp only [evalE, Outcomes.bind_pure]
        cases hget : ρ.lookup v with
        | none => exact absurd hget hne
        | some _ => simp only [Option.isNone_some, truthOf_ofBool]; rfl
      · cases h
    · obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [evalE, elimIsNullVar_eval M ρ nn hnn he₁]
  | _, .and a b, e', h => by
    simp only [Expr.elimIsNullVar] at h
    cases ha : a.elimIsNullVar nn <;> cases hb : b.elimIsNullVar nn <;>
      simp only [ha, hb, Option.some.injEq] at h
    · cases h
    · subst h; simp only [evalE, elimIsNullVar_eval M ρ nn hnn hb]
    · subst h; simp only [evalE, elimIsNullVar_eval M ρ nn hnn ha]
    · subst h
      simp only [evalE, elimIsNullVar_eval M ρ nn hnn ha, elimIsNullVar_eval M ρ nn hnn hb]
  | _, .or a b, e', h => by
    simp only [Expr.elimIsNullVar] at h
    cases ha : a.elimIsNullVar nn <;> cases hb : b.elimIsNullVar nn <;>
      simp only [ha, hb, Option.some.injEq] at h
    · cases h
    · subst h; simp only [evalE, elimIsNullVar_eval M ρ nn hnn hb]
    · subst h; simp only [evalE, elimIsNullVar_eval M ρ nn hnn ha]
    · subst h
      simp only [evalE, elimIsNullVar_eval M ρ nn hnn ha, elimIsNullVar_eval M ρ nn hnn hb]
  | _, .var _, _, h | _, .lit _, _, h | _, .call _ _, _, h | _, .ite _ _ _, _, h
  | _, .coalesce _ _, _, h | _, .eq _ _, _, h | _, .notDistinct _ _, _, h
  | _, .scalar _ _, _, h | _, .quant _ _ _, _, h | _, .opaqueOp _ _, _, h =>
    nomatch h

/-- Soundness of `filterIsNullNotNull`. -/
theorem filterIsNullNotNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterIsNullNotNull C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p' e =>
    simp only [filterIsNullNotNull, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he', rfl, rfl⟩ := h
    intro M hM ρ
    show eval M ρ (.filter p' e') = eval M ρ (.filter p' e)
    simp only [eval]
    refine Outcomes.bind_congr_mem fun b hb => ?_
    refine evalBagFilter_congr fun r hr => ?_
    have hnn : ∀ {t : D.Ty} (v : Var (.row s :: Γ) t),
        p'.headVarNotNull C v = true → (Valuation.row r ρ).lookup v ≠ none := by
      intro t v hv
      cases v with
      | here c => exact Plan.notNullWith_sound hv M hM ρ b hb r hr
      | there _ => cases hv
    rw [elimIsNullVar_eval M (.row r ρ) (p'.headVarNotNull C) hnn he']
  | _ => cases h

/-! ## Transitive equality elimination and canonicalization -/

/-- An error-free, deterministic expression evaluates to a unique `Outcomes.pure v`. -/
private theorem evalE_pure_of_errorFree_det [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {t : D.Ty} {e : Expr D Γ t}
    (hef : e.errorFree = true) (hdet : e.deterministic = true) :
    ∃ v : Option (D.Val t), evalE M ρ e = Outcomes.pure v := by
  have hne := evalE_nonempty M ρ e
  have hnf := Expr.errorFree_sound (C := []) hef M (fun _ h => nomatch h) ρ
  have hnd := Expr.terminates_sound (C := []) (e.errorFree_terminates hef) M (fun _ h => nomatch h) ρ
  have hdt := Expr.deterministic_sound (C := []) hdet M (fun _ h => nomatch h) ρ
  obtain ⟨r, hr⟩ := hne
  cases r with
  | err => exact absurd hr hnf
  | diverge => exact absurd hr hnd
  | ok v =>
    refine ⟨v, ?_⟩
    ext x
    constructor
    · intro hx
      cases x with
      | err => exact absurd hx hnf
      | diverge => exact absurd hx hnd
      | ok v' => exact hdt hx hr
    · intro hx
      change x = .ok v at hx
      rw [hx]; exact hr

/-- Every row `r` in an outcome bag `b` of `p` satisfies every error-free
deterministic equality edge `(a, b') ∈ p.filterEqEdges t`: both sides evaluate
deterministically to non-`NULL` values with equal grouping keys. -/
private theorem filterEqEdges_holds [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s : Schema D} {t : D.Ty} (ht : D.eqIsKeyEq t = true) :
    (p : Plan D Γ s) → {b : Bag D s} → .ok b ∈ eval M ρ p → {r : Row D s} → r ∈ b →
    ∀ ab ∈ p.filterEqEdges t,
      ∃ va vb : D.Val t,
        evalE M (.row r ρ) ab.1 = Outcomes.pure (some va) ∧
        evalE M (.row r ρ) ab.2 = Outcomes.pure (some vb) ∧
        D.gkey t va = D.gkey t vb
  | .filter p' e, b, hb, r, hr, ab, hab => by
    simp only [eval] at hb
    rcases hb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨b₀, hb₀, hflt⟩
    · cases h
    · cases h
    · obtain ⟨hr₀, htrue⟩ := mem_of_ok_mem_evalBagFilter hflt r hr
      cases e with
      | eq a' b' =>
        rename_i t'
        simp only [Plan.filterEqEdges] at hab
        split at hab
        · rename_i ht'; cases ht'
          split at hab
          · rename_i hflags
            simp only [Bool.and_eq_true] at hflags
            obtain ⟨⟨⟨hefa, hdeta⟩, hefb⟩, hdetb⟩ := hflags
            cases List.mem_cons.mp hab with
            | inl heq =>
              subst heq
              obtain ⟨va?, hva⟩ := evalE_pure_of_errorFree_det M (.row r ρ) hefa hdeta
              obtain ⟨vb?, hvb⟩ := evalE_pure_of_errorFree_det M (.row r ρ) hefb hdetb
              simp only [evalE, hva, hvb, Outcomes.both_pure_left, Outcomes.bind_pure] at htrue
              cases va? with
              | none =>
                simp only [Outcomes.map_pure, truthOf, Option.map_none] at htrue
                change Outcome.ok (some true) = Outcome.ok none at htrue
                cases htrue
              | some va =>
                cases vb? with
                | none =>
                  simp only [Outcomes.map_pure, truthOf, Option.map_none] at htrue
                  change Outcome.ok (some true) = Outcome.ok none at htrue
                  cases htrue
                | some vb =>
                  simp only [LawfulDialect.eqIsKeyEq_spec t ht va vb, Except.map,
                    Outcomes.ofExcept, Outcome.ofExcept] at htrue
                  change Outcome.ok (some true) ∈
                    (Outcomes.pure (ofTruth (some (decide (D.gkey t va = D.gkey t vb))))).map truthOf at htrue
                  simp only [Outcomes.map_pure, truthOf, ofTruth, Option.map_some,
                    LawfulDialect.toBool_ofBool] at htrue
                  change Outcome.ok (some true) = Outcome.ok (some (decide (D.gkey t va = D.gkey t vb))) at htrue
                  have hd : decide (D.gkey t va = D.gkey t vb) = true := by
                    injection htrue with h1; injection h1 with h2; exact h2.symm
                  exact ⟨va, vb, hva, hvb, of_decide_eq_true hd⟩
            | inr hrest => exact filterEqEdges_holds M ρ ht p' hb₀ hr₀ ab hrest
          · exact filterEqEdges_holds M ρ ht p' hb₀ hr₀ ab hab
        · exact filterEqEdges_holds M ρ ht p' hb₀ hr₀ ab hab
      | _ =>
        simp only [Plan.filterEqEdges] at hab
        exact filterEqEdges_holds M ρ ht p' hb₀ hr₀ ab hab
  | .scan _, _, _, _, _, _, hab | .values _, _, _, _, _, _, hab
  | .project _ _, _, _, _, _, _, hab | .distinct _, _, _, _, _, _, hab
  | .join _ _ _ _, _, _, _, _, _, hab | .setOp _ _ _ _, _, _, _, _, _, hab
  | .limit _ _ _ _, _, _, _, _, _, hab | .aggregate _ _ _, _, _, _, _, _, hab
  | .depJoin _ _ _ _, _, _, _, _, _, hab | .relRef _, _, _, _, _, _, hab
  | .letRel _ _, _, _, _, _, _, hab | .window _ _, _, _, _, _, _, hab
  | .letRec _ _ _ _, _, _, _, _, _, hab | .opaquePlan _ _, _, _, _, _, _, hab =>
    by cases hab

/-- Every element in `eqStepFrom edges frontier init` satisfies a symmetric,
transitive relation `P src ·` when every edge satisfies `P`, every element of
`init` satisfies `P src ·`, and every element of `frontier` is either `src` or
satisfies `P src ·`. -/
private theorem eqStepFrom_holds {α : Type} [DecidableEq α]
    (P : α → α → Prop) (hSymm : ∀ x y, P x y → P y x)
    (hTrans : ∀ x y z, P x y → P y z → P x z)
    (src : α) (frontier init : List α)
    (hFront : ∀ w ∈ frontier, w = src ∨ P src w)
    (hInit : ∀ w ∈ init, P src w)
    (edges : List (α × α)) (hEdges : ∀ ab ∈ edges, P ab.1 ab.2) :
    ∀ z ∈ eqStepFrom edges frontier init, P src z := by
  have hstep : ∀ (a b : α), a ∈ frontier → P a b → P src b := fun a b ha hab =>
    match hFront a ha with
    | Or.inl rfl => hab
    | Or.inr hp => hTrans src a b hp hab
  unfold eqStepFrom
  suffices ∀ (es : List (α × α)) (acc : List α),
      (∀ ab ∈ es, P ab.1 ab.2) →
      (∀ w ∈ acc, P src w) →
      ∀ z ∈ es.foldl (fun acc (a, b) =>
        let acc := if frontier.contains a && !acc.contains b then b :: acc else acc
        if frontier.contains b && !acc.contains a then a :: acc else acc) acc, P src z from
    this edges init hEdges hInit
  intro es
  induction es with
  | nil => intro acc _ hacc z hz; exact hacc z hz
  | cons ab rest ih =>
    intro acc hes hacc z hz
    have hab : P ab.1 ab.2 := hes ab List.mem_cons_self
    have hrest : ∀ e ∈ rest, P e.1 e.2 := fun e he => hes e (List.mem_cons_of_mem _ he)
    refine ih _ hrest (fun w hw => ?_) z hz
    dsimp only at hw
    set acc1 := if frontier.contains ab.1 && !acc.contains ab.2 then ab.2 :: acc else acc
    have hacc1 : ∀ u ∈ acc1, P src u := by
      intro u hu
      dsimp only [acc1] at hu
      split at hu
      · rename_i hcond
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
        cases List.mem_cons.mp hu with
        | inl heq => subst heq; exact hstep ab.1 ab.2 hcond.1 hab
        | inr hmem => exact hacc u hmem
      · exact hacc u hu
    split at hw
    · rename_i hcond
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
      cases List.mem_cons.mp hw with
      | inl heq => subst heq; exact hstep ab.2 ab.1 hcond.1 (hSymm _ _ hab)
      | inr hmem => exact hacc1 w hmem
    · exact hacc1 w hw

/-- Every element in `eqReachGo edges fuel vis` satisfies `P src ·`. -/
private theorem eqReachGo_holds {α : Type} [DecidableEq α]
    (P : α → α → Prop) (hSymm : ∀ x y, P x y → P y x)
    (hTrans : ∀ x y z, P x y → P y z → P x z)
    (src : α) (edges : List (α × α)) (hEdges : ∀ ab ∈ edges, P ab.1 ab.2) :
    ∀ (fuel : Nat) (vis : List α), (∀ w ∈ vis, P src w) →
      ∀ z ∈ eqReachGo edges fuel vis, P src z
  | 0, vis, hvis, z, hz => hvis z hz
  | n + 1, vis, hvis, z, hz => by
    simp only [eqReachGo] at hz
    split at hz
    · exact hvis z hz
    · exact eqReachGo_holds P hSymm hTrans src edges hEdges n _
        (eqStepFrom_holds P hSymm hTrans src vis vis (fun w hw => Or.inr (hvis w hw)) hvis
          edges hEdges) z hz

/-- Every element in `eqReachable edges src` satisfies `P src ·` for any
symmetric, transitive relation `P` that holds on every edge in `edges`. -/
private theorem eqReachable_holds {α : Type} [DecidableEq α]
    (P : α → α → Prop) (hSymm : ∀ x y, P x y → P y x)
    (hTrans : ∀ x y z, P x y → P y z → P x z)
    (edges : List (α × α)) (hEdges : ∀ ab ∈ edges, P ab.1 ab.2)
    (src : α) :
    ∀ z ∈ eqReachable edges src, P src z :=
  eqReachGo_holds P hSymm hTrans src edges hEdges edges.length _
    (eqStepFrom_holds P hSymm hTrans src [src] []
      (fun _ hw => Or.inl (List.mem_singleton.mp hw)) (fun _ h => by cases h) edges hEdges)

/-- Any expression returned by `pickMinSmallerExpr cur zs` belongs to `zs`. -/
private theorem pickMinSmallerExpr_mem {Γ : Ctx D} {t : D.Ty} (cur : Expr D Γ t) :
    (zs : List (Expr D Γ t)) → {w : Expr D Γ t} → pickMinSmallerExpr cur zs = some w → w ∈ zs
  | [], _, h => by cases h
  | z :: zs, w, h => by
    simp only [pickMinSmallerExpr] at h
    split at h
    · cases hrest : pickMinSmallerExpr cur zs with
      | none =>
        simp only [hrest] at h
        cases h; exact List.mem_cons_self
      | some w' =>
        simp only [hrest] at h
        split at h
        · cases h; exact List.mem_cons_self
        · cases h; exact List.mem_cons_of_mem _ (pickMinSmallerExpr_mem cur zs hrest)
    · exact List.mem_cons_of_mem _ (pickMinSmallerExpr_mem cur zs h)

/-- Shared semantic relation for transitive equality on a single row: both
expressions evaluate deterministically to non-`NULL` values with equal grouping keys. -/
private theorem eqReachable_eval [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s : Schema D} {t : D.Ty} (ht : D.eqIsKeyEq t = true)
    (p : Plan D Γ s) {b : Bag D s} (hb : .ok b ∈ eval M ρ p) {r : Row D s} (hr : r ∈ b)
    (x z : Expr D (.row s :: Γ) t) (hz : z ∈ eqReachable (p.filterEqEdges t) x) :
    ∃ vx vz : D.Val t,
      evalE M (.row r ρ) x = Outcomes.pure (some vx) ∧
      evalE M (.row r ρ) z = Outcomes.pure (some vz) ∧
      D.gkey t vx = D.gkey t vz := by
  let P : Expr D (.row s :: Γ) t → Expr D (.row s :: Γ) t → Prop := fun e₁ e₂ =>
    ∃ v₁ v₂ : D.Val t,
      evalE M (.row r ρ) e₁ = Outcomes.pure (some v₁) ∧
      evalE M (.row r ρ) e₂ = Outcomes.pure (some v₂) ∧
      D.gkey t v₁ = D.gkey t v₂
  have hSymm : ∀ e₁ e₂, P e₁ e₂ → P e₂ e₁ := fun _ _ ⟨v₁, v₂, h₁, h₂, hk⟩ =>
    ⟨v₂, v₁, h₂, h₁, hk.symm⟩
  have hTrans : ∀ e₁ e₂ e₃, P e₁ e₂ → P e₂ e₃ → P e₁ e₃ := by
    rintro e₁ e₂ e₃ ⟨v₁, v₂, h₁, h₂, hk₁⟩ ⟨v₂', v₃, h₂', h₃, hk₂⟩
    have hv : v₂ = v₂' := by
      have hmem : Outcome.ok (some v₂) ∈ Outcomes.pure (some v₂') := by
        rw [← h₂', h₂]; rfl
      change Outcome.ok (some v₂) = Outcome.ok (some v₂') at hmem
      injection hmem with hopt; injection hopt
    subst hv
    exact ⟨v₁, v₃, h₁, h₃, hk₁.trans hk₂⟩
  exact eqReachable_holds P hSymm hTrans (p.filterEqEdges t)
    (filterEqEdges_holds M ρ ht p hb hr) x z hz

/-- Soundness of `filterRedundantEq`. -/
theorem filterRedundantEq_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterRedundantEq p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p' e =>
    cases e with
    | eq x y =>
      rename_i t
      simp only [filterRedundantEq] at h
      split at h
      · rename_i hflags
        split at h
        · rename_i hreach
          cases h
          simp only [Bool.and_eq_true] at hflags
          have ht : D.eqIsKeyEq t = true := hflags.1.1.1.1
          have hy : y ∈ eqReachable (q.filterEqEdges t) x :=
            (List.contains_iff_mem (a := y)).mp hreach
          intro M _ ρ
          show eval M ρ q = eval M ρ (.filter q (.eq x y))
          simp only [eval]
          refine (Outcomes.bind_eq_self fun b hb => ?_).symm
          have hcongr : evalBagFilter b (fun r => (evalE M (.row r ρ) (.eq x y)).map truthOf) =
              evalBagFilter b (fun _ => Outcomes.pure (some true)) := by
            refine evalBagFilter_congr fun r hr => ?_
            obtain ⟨vx, vy, hvx, hvy, hk⟩ := eqReachable_eval M ρ ht q hb hr x y hy
            simp only [evalE, hvx, hvy, Outcomes.both_pure_left, Outcomes.bind_pure,
              LawfulDialect.eqIsKeyEq_spec t ht vx vy, hk, decide_true, Except.map,
              Outcomes.ofExcept, Outcome.ofExcept]
            change (Outcomes.pure (ofTruth (some true))).map truthOf = Outcomes.pure (some true)
            simp only [Outcomes.map_pure, truthOf, ofTruth, Option.map_some,
              LawfulDialect.toBool_ofBool]
          rw [hcongr, evalBagFilter_const]
          rfl
        · cases h
      · cases h
    | _ => cases h
  | _ => cases h

/-- Soundness of `filterEqRewrite`. -/
theorem filterEqRewrite_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterEqRewrite p = some (q, g)) :
    Rel g C p q := by
  have hevalEq_subst : ∀ (M : Model D) (ρ : Valuation D Γ) {t : D.Ty}
      (ht : D.eqIsKeyEq t = true) (r : Row D s) (a a' b : Expr D (.row s :: Γ) t)
      (va va' : D.Val t),
      evalE M (.row r ρ) a = Outcomes.pure (some va) →
      evalE M (.row r ρ) a' = Outcomes.pure (some va') →
      D.gkey t va = D.gkey t va' →
      evalE M (.row r ρ) (.eq a b) = evalE M (.row r ρ) (.eq a' b) := by
    intro M ρ t ht r a a' b va va' hva hva' hk
    simp only [evalE, hva, hva', Outcomes.both_pure_left]
    congr 1; funext vb?
    cases vb? with
    | none => rfl
    | some vb => simp only [LawfulDialect.eqIsKeyEq_spec t ht, hk]
  have hevalEq_subst_right : ∀ (M : Model D) (ρ : Valuation D Γ) {t : D.Ty}
      (ht : D.eqIsKeyEq t = true) (r : Row D s) (a b b' : Expr D (.row s :: Γ) t)
      (vb vb' : D.Val t),
      evalE M (.row r ρ) b = Outcomes.pure (some vb) →
      evalE M (.row r ρ) b' = Outcomes.pure (some vb') →
      D.gkey t vb = D.gkey t vb' →
      evalE M (.row r ρ) (.eq a b) = evalE M (.row r ρ) (.eq a b') := by
    intro M ρ t ht r a b b' vb vb' hvb hvb' hk
    simp only [evalE, hvb, hvb', Outcomes.both_pure_right]
    congr 1; funext va?
    cases va? with
    | none => rfl
    | some va => simp only [LawfulDialect.eqIsKeyEq_spec t ht, hk]
  cases p with
  | filter p' e =>
    cases e with
    | eq x y =>
      rename_i t
      simp only [filterEqRewrite] at h
      split at h
      · rename_i hflags
        simp only [Bool.and_eq_true] at hflags
        have ht : D.eqIsKeyEq t = true := hflags.1.1.1.1
        cases hpx : pickMinSmallerExpr x (eqReachable (p'.filterEqEdges t) x) with
        | some z =>
          simp only [hpx] at h
          cases h
          have hz := pickMinSmallerExpr_mem x _ hpx
          intro M _ ρ
          show eval M ρ (.filter p' (.eq z y)) = eval M ρ (.filter p' (.eq x y))
          simp only [eval]
          refine Outcomes.bind_congr_mem fun b hb => ?_
          refine evalBagFilter_congr fun r hr => ?_
          obtain ⟨vx, vz, hvx, hvz, hk⟩ := eqReachable_eval M ρ ht p' hb hr x z hz
          rw [hevalEq_subst M ρ ht r x z y vx vz hvx hvz hk]
        | none =>
          simp only [hpx] at h
          cases hpy : pickMinSmallerExpr y (eqReachable (p'.filterEqEdges t) y) with
          | some z =>
            simp only [hpy] at h
            cases h
            have hz := pickMinSmallerExpr_mem y _ hpy
            intro M _ ρ
            show eval M ρ (.filter p' (.eq x z)) = eval M ρ (.filter p' (.eq x y))
            simp only [eval]
            refine Outcomes.bind_congr_mem fun b hb => ?_
            refine evalBagFilter_congr fun r hr => ?_
            obtain ⟨vy, vz, hvy, hvz, hk⟩ := eqReachable_eval M ρ ht p' hb hr y z hz
            rw [hevalEq_subst_right M ρ ht r x y z vy vz hvy hvz hk]
          | none => simp only [hpy] at h; cases h
      · cases h
    | _ => cases h
  | _ => cases h

end Sqlemma
