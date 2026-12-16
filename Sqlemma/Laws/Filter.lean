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

/-- Filtering a bag by a Kleene conjunction, and filtering it by the two conjuncts
in turn, are related by `RefinesRemoveErr`: the second filter evaluates `p₂` only
on the elements `p₁` keeps, and where the first form cannot fail, `p₂` cannot
fail on any element, so `evalBagFilter_and` applies. -/
theorem evalBagFilter_and_removeErr {α : Type} (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty) :
    Outcomes.Rel .refinesRemoveErr
      (evalBagFilter b fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalBagFilter b p₁).bind fun b' => evalBagFilter b' p₂) := by
  intro hne
  have hne₂ : ∀ x ∈ b, .error () ∉ p₂ x := fun x hx herr => hne <|
    error_mem_evalBagFilter_of_mem
      (fun y => Outcomes.both_nonempty (hp₁ y) (hp₂ y) fun _ _ => ⟨_, rfl⟩) hx
      (let ⟨r₁, hr₁⟩ := hp₁ x; ⟨r₁, hr₁, .error (), herr, by cases r₁ <;> rfl⟩)
  rw [evalBagFilter_and b hp₁ hp₂ hne₂]

/-- Splitting `σ[a ∧ b](p)` into `σ[b](σ[a](p))` is unconditionally an
error-removing refinement (`RefinesRemoveErr`): rows rejected by `a` no longer
evaluate `b` (`SPEC.md` §6.5). -/
theorem filter_split [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (a b : Expr D (.row s :: Γ) D.boolTy) :
    RefinesRemoveErr C (.filter p (.and a b)) (.filter (.filter p a) b) := by
  intro M _ ρ
  simp only [eval, Outcomes.bind_assoc, evalE_and_map_truthOf]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun bag =>
    evalBagFilter_and_removeErr bag (fun r => evalE_map_truthOf_nonempty M (.row r ρ) a)
      (fun r => evalE_map_truthOf_nonempty M (.row r ρ) b)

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

/-- Both sides of `filter_false`, related by `g` when either `g` removes errors or
`p` cannot fail: the filter is empty unless `p` fails, and then it fails too. -/
private theorem filter_false_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ .error () ∉ eval M ρ p)) :
    Outcomes.Rel g (eval M ρ (.filter p (.lit v))) (eval M ρ (.values .nil)) := by
  rw [eval_filter_lit]
  refine Outcomes.Rel.of_eq_of_err (fun hp => ?_) (fun hp => Or.inl ⟨rfl, hp⟩) hg
  simp only [hv, ↓reduceIte, Outcomes.bind_const (eval_nonempty M ρ p) hp]
  rfl

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is an equivalence (`Equiv`) when `p` is
semantically error-free (`SPEC.md` §6.5). -/
theorem filter_false_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hp : Plan.ErrorFree C p) :
    Equiv C (.filter p (.lit v)) (.values .nil) :=
  fun M hM ρ => filter_false_rel p v hv (Or.inr ⟨rfl, hp M hM ρ⟩)

/-- Replacing a filter on a literal that is not `TRUE` (`FALSE` or `NULL`) by the
empty `values`, `σ[FALSE](p) → ∅`, is unconditionally an error-removing
refinement (`RefinesRemoveErr`): `p` is no longer evaluated (`SPEC.md` §6.5). -/
theorem filter_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true) :
    RefinesRemoveErr C (.filter p (.lit v)) (.values .nil) :=
  fun _ _ _ => filter_false_rel p v hv (Or.inl rfl)

/-! ## Through `UNION ALL` -/

/-- Pushing a filter into both inputs of a `UNION ALL`,
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)`, is unconditionally an equivalence (`Equiv`):
both sides evaluate `e` on every row of both inputs (`SPEC.md` §6.5). -/
theorem filter_push_union [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (l r : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter (.setOp .union true l r) e) (.setOp .union true (.filter l e) (.filter r e)) := by
  intro M _ ρ
  have hF : ∀ b : Bag D s, (evalBagFilter b fun x => (evalE M (.row x ρ) e).map truthOf).Nonempty :=
    fun b => evalBagFilter_nonempty b fun x => evalE_map_truthOf_nonempty M (.row x ρ) e
  simp only [Outcomes.Rel, eval, ↓reduceIte, Outcomes.bind_both, Outcomes.bind_pure,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) hF hF]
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
    cases h
    by_cases hb : b.errorFree = true
    · simp only [hb]; exact filter_split_equiv p₀ a b (Expr.errorFree_sound hb)
    · simp only [hb]; exact filter_split p₀ a b
  · cases h

/-- Soundness of `filterMerge`. -/
theorem filterMerge_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterMerge p = some (q, g)) :
    Rel g C p q := by
  unfold filterMerge at h
  split at h
  · obtain ⟨hb, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact filter_merge _ _ _ (Expr.errorFree_sound hb)
  · cases h

/-- Soundness of `filterComm`. -/
theorem filterComm_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterComm p = some (q, g)) :
    Rel g C p q := by
  unfold filterComm at h
  split at h
  · rename_i p₀ a b
    obtain ⟨hb, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    by_cases ha : a.errorFree = true
    · simp only [ha]
      exact filter_comm_equiv p₀ a b (Expr.errorFree_sound ha) (Expr.errorFree_sound hb)
    · simp only [ha]
      exact filter_comm p₀ a b (Expr.errorFree_sound hb)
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
    obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨v, rfl, hv⟩ := Expr.eq_lit_of_isRejectLit he
    by_cases hp : p₀.errorFree = true
    · simp only [hp]; exact filter_false_equiv p₀ v hv (Plan.errorFree_sound hp)
    · simp only [hp]; exact filter_false p₀ v hv
  · cases h

/-- Soundness of `filterPushUnion`. -/
theorem filterPushUnion_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : filterPushUnion p = some (q, g)) :
    Rel g C p q := by
  unfold filterPushUnion at h
  split at h
  · cases h; exact filter_push_union _ _ _
  · cases h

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

open Examples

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

/-- Concrete example: `filter_push_union` on a base table and a filter of it. -/
example [LawfulDialect D] (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Equiv []
      (.filter (.setOp .union true (.scan t) (.filter (.scan t) (.not e))) e)
      (.setOp .union true (.filter (.scan t) e) (.filter (.filter (.scan t) (.not e)) e)) :=
  filter_push_union (.scan t) (.filter (.scan t) (.not e)) e

/-- Concrete example (M7.1): `filter_split_equiv` on an error-free opaque UDF predicate. -/
example [LawfulDialect D] (u : D.Ty) (a : Expr D [.row [u]] D.boolTy) :
    let t : Table D := ⟨"t", [u]⟩
    let op : OpaqueOp D [u] D.boolTy :=
      { name := "ef_udf", errorFree := true, strict := false, deterministic := true }
    let b : Expr D [.row [u]] D.boolTy := .opaqueOp op (.cons (.var (.here Col.here)) .nil)
    Equiv (Γ := []) [] (.filter (.scan t) (.and a b)) (.filter (.filter (.scan t) a) b) :=
  filter_split_equiv (.scan ⟨"t", [u]⟩) a _ (Expr.errorFree_sound rfl)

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

end Sqlemma
