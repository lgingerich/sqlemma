module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Core.JoinRows
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Subquery

/-!
# Subqueries to dependent joins: laws

Soundness of the rules of `Rewrite/Subquery.lean` (`SPEC.md` §6.5, §8.2 item 1,
§12 M3.3). Every law here is an equivalence under any constraints, for a lawful
dialect.

* A filter on a quantified subquery, or its negation, is a `semi` or `antiNA`
  dependent join (`filter_quant_any`, `filter_not_quant_any`, `filter_quant_all`,
  `filter_not_quant_all`): a `semi` join keeps a row whose condition's `ANY` is
  `TRUE` and an `antiNA` join one whose `ANY` is `FALSE` (`evalPerLeftRow_semi`,
  `evalPerLeftRow_antiNA`), and `ALL` is `NOT ANY NOT` (`Quant.truth_all_eq`).
* A subquery in a strict position is evaluated first and its value read from a new
  row frame (`Expr.extractSub_spec`); a `mark` or `single` dependent join appends
  that value to each row (`Plan.withSubColumn_spec`); so a `project` or `filter`
  may read it from the joined row (`project_subquery`, `filter_subquery`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Evaluation helpers -/

/-- Evaluating a weakened expression under a valuation extended by a row ignores
the row. -/
theorem evalE_weaken (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D} (r : Row D s)
    {t : D.Ty} (e : Expr D Γ t) :
    evalE M (.row r ρ) (e.rename (Ren.weaken Γ (.row s))) = evalE M ρ e :=
  evalE_rename M (RenAgrees.weaken ρ r) e

/-- Evaluating a weakened expression list under a valuation extended by a row
ignores the row. -/
theorem evalEs_weaken (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D} (r : Row D s)
    {ts : Schema D} (es : Exprs D Γ ts) :
    evalEs M (.row r ρ) (es.rename (Ren.weaken Γ (.row s))) = evalEs M ρ es :=
  evalEs_rename M (RenAgrees.weaken ρ r) es

/-- Evaluating a weakened plan under a valuation extended by a row ignores the
row. -/
theorem eval_weaken (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D} (r : Row D s)
    {s' : Schema D} (p : Plan D Γ s') :
    eval M (.row r ρ) (p.rename (Ren.weaken Γ (.row s))) = eval M ρ p :=
  eval_rename M (RenAgrees.weaken ρ r) p

/-- An expression merged into the joined row reads the joined row as its two
frames. -/
theorem evalE_merge (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {a b : Schema D}
    (x : Row D a) (y : Row D b) {t : D.Ty} (e : Expr D (.row b :: .row a :: Γ) t) :
    evalE M (.row (Row.append x y) ρ) (e.rename Ren.merge) = evalE M (.row y (.row x ρ)) e :=
  evalE_rename M (RenAgrees.merge ρ x y) e

/-- An expression list merged into the joined row reads the joined row as its two
frames. -/
theorem evalEs_merge (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {a b : Schema D}
    (x : Row D a) (y : Row D b) {ts : Schema D} (es : Exprs D (.row b :: .row a :: Γ) ts) :
    evalEs M (.row (Row.append x y) ρ) (es.rename Ren.merge) = evalEs M (.row y (.row x ρ)) es :=
  evalEs_rename M (RenAgrees.merge ρ x y) es

/-- The truth values of a quantified subquery: its quantifier over the list of
its predicate's truth values on the subquery's rows. -/
theorem evalE_quant_map_truthOf [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : Quant) {s : Schema D} (q : Plan D Γ s)
    (e : Expr D (.row s :: Γ) D.boolTy) :
    (evalE M ρ (.quant k q e)).map truthOf =
      ((eval M ρ q).bind fun b => overLists b fun ys =>
        evalListMap ys fun r => (evalE M (.row r ρ) e).map truthOf).map k.truth := by
  simp only [evalE, Outcomes.map_bind, Outcomes.map_map]
  congr 1; funext b
  have h : (truthOf ∘ ofTruth : Option Bool → Option Bool) = id := funext (truthOf_ofTruth (D := D))
  rw [h, Outcomes.map_id, evalQuant_eq_map]

/-- `ALL` is `NOT ANY NOT`: a quantified subquery under `ALL` is the negation of
the same subquery under `ANY` with the predicate negated. -/
theorem evalE_quant_all [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} (q : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    evalE M ρ (.quant .all q e) =
      (evalE M ρ (.quant .any q (.not e))).map fun v => ofTruth ((truthOf v).map (!·)) := by
  rw [evalE_eq_map_ofTruth M ρ (.quant .all q e), evalE_quant_map_truthOf,
    show (fun v => ofTruth ((truthOf v).map (!·))) =
      (fun t => ofTruth (t.map (!·))) ∘ (truthOf (D := D)) from rfl,
    ← Outcomes.map_map, evalE_quant_map_truthOf]
  simp only [evalE_not_map_truthOf, ← map_evalListMap, ← map_overLists, ← Outcomes.map_bind,
    Outcomes.map_map]
  congr 1; funext ts
  simp only [Function.comp_apply, Quant.truth_all_eq, List.map_map]

/-! ## A quantified filter -/

/-- The truth values of a dependent join's condition merged from a quantifier's
predicate are the predicate's over the two frames. -/
private theorem map_truthOf_merge (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s b : Schema D}
    (x : Row D s) (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    (fun y : Row D b => (evalE M (.row (Row.append x y) ρ) (e.rename Ren.merge)).map truthOf) =
      fun y => (evalE M (.row y (.row x ρ)) e).map truthOf := by
  funext y
  rw [evalE_merge]

/-- A filter on `ANY` of a subquery's predicate keeps a row exactly when a
`semi` dependent join with the subquery on that predicate does: some subquery row
makes the predicate `TRUE`. -/
theorem filter_quant_any [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s b : Schema D} (p : Plan D Γ s) (q : Plan D (.row s :: Γ) b)
    (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    Equiv C (.filter p (.quant .any q e)) (.depJoin .semi p q (e.rename Ren.merge)) := by
  intro M _ ρ
  change eval M ρ (.depJoin .semi p q _) = eval M ρ (.filter p _)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_semi]
  congr 1; funext x
  rw [evalE_quant_map_truthOf, map_truthOf_merge]

/-- A filter on `NOT ANY` of a subquery's predicate keeps a row exactly when an
`antiNA` dependent join with the subquery on that predicate does: every subquery
row makes the predicate `FALSE`. This is `NOT IN` and `NOT EXISTS`. -/
theorem filter_not_quant_any [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s b : Schema D} (p : Plan D Γ s) (q : Plan D (.row s :: Γ) b)
    (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    Equiv C (.filter p (.not (.quant .any q e))) (.depJoin .antiNA p q (e.rename Ren.merge)) := by
  intro M _ ρ
  change eval M ρ (.depJoin .antiNA p q _) = eval M ρ (.filter p _)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_antiNA]
  congr 1; funext x
  rw [evalE_not_map_truthOf, evalE_quant_map_truthOf, map_truthOf_merge, Outcomes.map_map]
  rfl

/-- The truth values of the negated merged predicate, as a map of the list of the
predicate's truth values. -/
private theorem map_truthOf_not_merge [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s b : Schema D} (x : Row D s) (r : Outcomes (Bag D b))
    (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    (r.bind fun br => overLists br fun ys => evalListMap ys fun y =>
        (evalE M (.row (Row.append x y) ρ) (.not (e.rename Ren.merge))).map truthOf) =
      (r.bind fun br => overLists br fun ys => evalListMap ys fun y =>
        (evalE M (.row y (.row x ρ)) e).map truthOf).map (List.map (Option.map (!·))) := by
  simp only [evalE_not_map_truthOf, evalE_merge, ← map_evalListMap, ← map_overLists,
    ← Outcomes.map_bind]

/-- A filter on `ALL` of a subquery's predicate keeps a row exactly when an
`antiNA` dependent join with the subquery on the negated predicate does: no
subquery row makes the predicate other than `TRUE`. -/
theorem filter_quant_all [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s b : Schema D} (p : Plan D Γ s) (q : Plan D (.row s :: Γ) b)
    (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    Equiv C (.filter p (.quant .all q e)) (.depJoin .antiNA p q (.not (e.rename Ren.merge))) := by
  intro M _ ρ
  change eval M ρ (.depJoin .antiNA p q _) = eval M ρ (.filter p _)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_antiNA]
  congr 1; funext x
  rw [map_truthOf_not_merge, evalE_quant_map_truthOf, Outcomes.map_map]
  congr 1; funext ts
  simp only [Function.comp_apply, Quant.truth_all_eq]

/-- A filter on `NOT ALL` of a subquery's predicate keeps a row exactly when a
`semi` dependent join with the subquery on the negated predicate does: some
subquery row makes the predicate `FALSE`. -/
theorem filter_not_quant_all [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s b : Schema D} (p : Plan D Γ s) (q : Plan D (.row s :: Γ) b)
    (e : Expr D (.row b :: .row s :: Γ) D.boolTy) :
    Equiv C (.filter p (.not (.quant .all q e)))
      (.depJoin .semi p q (.not (e.rename Ren.merge))) := by
  intro M _ ρ
  change eval M ρ (.depJoin .semi p q _) = eval M ρ (.filter p _)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_semi]
  congr 1; funext x
  rw [map_truthOf_not_merge, evalE_not_map_truthOf, evalE_quant_map_truthOf, Outcomes.map_map,
    Outcomes.map_map]
  congr 1; funext ts
  simp only [Function.comp_apply, Quant.truth_all_eq, Option.map_map]
  have h : ((!·) ∘ (!·) : Bool → Bool) = id := funext Bool.not_not
  rw [h, Option.map_id]
  rfl

/-- `filterQuantToDepJoin` is sound: it certifies `.equiv`, and each of its four
rewrites is a law above. -/
theorem filterQuantToDepJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterQuantToDepJoin p = some (q, g)) : Rel g C p q := by
  unfold filterQuantToDepJoin at h
  split at h <;> cases h
  · exact filter_quant_any C _ _ _
  · exact filter_not_quant_any C _ _ _
  · exact filter_quant_all C _ _ _
  · exact filter_not_quant_all C _ _ _

/-! ## A subquery in a strict position -/

/-- An operand evaluated before its pair, rewritten to evaluate a subquery first,
binds the pair to the subquery's value, when the subquery does not diverge and
does not error while the other operand diverges. -/
private theorem both_extract_left [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {u t₁ t₂ : D.Ty} {γ : Type} (sub : Expr D Γ u)
    (a' : Expr D (.row [u] :: Γ) t₁) (b : Expr D Γ t₂)
    (g : Option (D.Val t₁) → Option (D.Val t₂) → Outcomes γ)
    (hnd : .diverge ∉ evalE M ρ sub)
    (hed : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ b) :
    Outcomes.both ((evalE M ρ sub).bind fun v => evalE M (.row (.cons v .nil) ρ) a')
        (evalE M ρ b) g =
      (evalE M ρ sub).bind fun v => Outcomes.both (evalE M (.row (.cons v .nil) ρ) a')
        (evalE M (.row (.cons v .nil) ρ) (b.rename (Ren.weaken Γ _))) g := by
  simp only [evalE_weaken]
  exact Outcomes.both_bind_left _ _ g (evalE_nonempty M ρ b) (fun hd => absurd hd hnd) hed

/-- The mirror of `both_extract_left`, for the second operand. -/
private theorem both_extract_right [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {u t₁ : D.Ty} {α β : Type} (sub : Expr D Γ u) (a : Expr D Γ t₁)
    (ob : Option (D.Val u) → Outcomes α) (g : Option (D.Val t₁) → α → Outcomes β)
    (hnd : .diverge ∉ evalE M ρ sub)
    (hed : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ a) :
    Outcomes.both (evalE M ρ a) ((evalE M ρ sub).bind ob) g =
      (evalE M ρ sub).bind fun v => Outcomes.both
        (evalE M (.row (.cons v .nil) ρ) (a.rename (Ren.weaken Γ (.row [u])))) (ob v) g := by
  simp only [evalE_weaken]
  exact Outcomes.both_bind_right _ _ g (evalE_nonempty M ρ a) (fun hd => absurd hd hnd) hed

mutual

/-- What `Expr.extractSub` returns evaluates to the original expression when the
extracted subquery does not diverge and either does not error or the residual
expression `e'` does not diverge: the subquery is evaluated first, and the rest
reads its value from a new row frame. -/
theorem Expr.extractSub_spec [LawfulDialect D] (M : Model D) :
    {Γ : Ctx D} → {t : D.Ty} → (e : Expr D Γ t) → {u : D.Ty} → (sub : Expr D Γ u) →
    (e' : Expr D (.row [u] :: Γ) t) → Expr.extractSub e = some ⟨u, sub, e'⟩ →
    ∀ ρ : Valuation D Γ, .diverge ∉ evalE M ρ sub →
      (.err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) e') →
      evalE M ρ e = (evalE M ρ sub).bind fun v => evalE M (.row (.cons v .nil) ρ) e'
  | _, _, .var _, _, _, _, h, _, _, _ => by cases h
  | _, _, .lit _, _, _, _, h, _, _, _ => by cases h
  | _, _, .call _ es, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, es'⟩, hes, h⟩ := h
    cases h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalEs M (.row (.cons v .nil) ρ) es' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Exprs.extractSub_spec M es sub es' hes ρ hnd hed', Outcomes.bind_assoc]
  | _, _, .and a b, _, sub, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub] at h
    split at h
    · rename_i a' ha
      cases h
      have hed_a : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _) hd)
      have hed_b : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ b := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed_a]
      exact both_extract_left M ρ sub a' b _ hnd hed_b
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, sub, b'⟩, hb, h⟩ := h
      cases h
      have hed_b : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) b' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _) hd)
      have hed_a : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ a := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M b sub b' hb ρ hnd hed_b]
      exact both_extract_right M ρ sub a _ _ hnd hed_a
  | _, _, .or a b, _, sub, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub] at h
    split at h
    · rename_i a' ha
      cases h
      have hed_a : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _) hd)
      have hed_b : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ b := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed_a]
      exact both_extract_left M ρ sub a' b _ hnd hed_b
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, sub, b'⟩, hb, h⟩ := h
      cases h
      have hed_b : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) b' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _) hd)
      have hed_a : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ a := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M b sub b' hb ρ hnd hed_b]
      exact both_extract_right M ρ sub a _ _ hnd hed_a
  | _, _, .not a, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, a'⟩, ha, h⟩ := h
    cases h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed', Outcomes.bind_assoc]
  | _, _, .ite c a b, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, c'⟩, hc, h⟩ := h
    cases h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) c' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Expr.extractSub_spec M c sub c' hc ρ hnd hed', Outcomes.bind_assoc, evalE_weaken]
  | _, _, .coalesce a b, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, a'⟩, ha, h⟩ := h
    cases h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed', Outcomes.bind_assoc, evalE_weaken]
  | _, _, .isNull a, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, a'⟩, ha, h⟩ := h
    cases h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed', Outcomes.bind_assoc]
  | _, _, .eq a b, _, sub, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub] at h
    split at h
    · rename_i a' ha
      cases h
      have hed_a : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _) hd)
      have hed_b : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ b := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed_a]
      exact both_extract_left M ρ sub a' b _ hnd hed_b
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, sub, b'⟩, hb, h⟩ := h
      cases h
      have hed_b : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) b' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _) hd)
      have hed_a : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ a := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M b sub b' hb ρ hnd hed_b]
      exact both_extract_right M ρ sub a _ _ hnd hed_a
  | _, _, .notDistinct a b, _, sub, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub] at h
    split at h
    · rename_i a' ha
      cases h
      have hed_a : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) a' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _) hd)
      have hed_b : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ b := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M a sub a' ha ρ hnd hed_a]
      exact both_extract_left M ρ sub a' b _ hnd hed_b
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, sub, b'⟩, hb, h⟩ := h
      cases h
      have hed_b : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) b' :=
        fun he v hd => hed he v (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _) hd)
      have hed_a : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ a := fun he hd =>
        hed he none (Outcomes.diverge_mem_both_left (evalE_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalE, Expr.extractSub_spec M b sub b' hb ρ hnd hed_b]
      exact both_extract_right M ρ sub a _ _ hnd hed_a
  | _, _, .scalar .errorOnMany _, _, _, _, h, ρ, _, _ => by
    cases h
    exact (Outcomes.bind_pure_self _).symm
  | _, _, .scalar .anyRow _, _, _, _, h, _, _, _ => by cases h
  | _, _, .quant .any _ _, _, _, _, h, ρ, _, _ => by
    cases h
    exact (Outcomes.bind_pure_self _).symm
  | _, _, .quant .all q e, _, _, _, h, ρ, _, _ => by
    cases h
    rw [evalE_quant_all, ← Outcomes.bind_pure_comp]
    congr 1; funext v
    simp only [evalE, Outcomes.bind_pure]
    rfl
  | _, _, .opaqueOp op es, _, _, _, h, ρ, hnd, hed => by
    simp only [Expr.extractSub, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, sub, es'⟩, hes, ⟨⟩⟩ := h
    have hed' : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalEs M (.row (.cons v .nil) ρ) es' :=
      fun he v hd => hed he v (Or.inr (Or.inl ⟨rfl, hd⟩))
    simp only [evalE, Exprs.extractSub_spec M es sub es' hes ρ hnd hed', Outcomes.bind_assoc]

/-- What `Exprs.extractSub` returns evaluates to the original list when the
extracted subquery does not diverge and either does not error or the residual
list `es'` does not diverge (`Expr.extractSub_spec`). -/
theorem Exprs.extractSub_spec [LawfulDialect D] (M : Model D) :
    {Γ : Ctx D} → {ts : Schema D} → (es : Exprs D Γ ts) → {u : D.Ty} → (sub : Expr D Γ u) →
    (es' : Exprs D (.row [u] :: Γ) ts) → Exprs.extractSub es = some ⟨u, sub, es'⟩ →
    ∀ ρ : Valuation D Γ, .diverge ∉ evalE M ρ sub →
      (.err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalEs M (.row (.cons v .nil) ρ) es') →
      evalEs M ρ es = (evalE M ρ sub).bind fun v => evalEs M (.row (.cons v .nil) ρ) es'
  | _, _, .nil, _, _, _, h, _, _, _ => by cases h
  | Γ, _, .cons e es, u, sub, _, h, ρ, hnd, hed => by
    simp only [Exprs.extractSub] at h
    split at h
    · rename_i e' he
      cases h
      have hed_e : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) ρ) e' :=
        fun herr v hd => hed herr v (Outcomes.diverge_mem_both_left (evalEs_nonempty M _ _) hd)
      have hed_es : .err ∈ evalE M ρ sub → .diverge ∉ evalEs M ρ es := fun herr hd =>
        hed herr none (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _)
          (by simpa only [evalEs_weaken] using hd))
      simp only [evalEs, Expr.extractSub_spec M e sub e' he ρ hnd hed_e, evalEs_weaken]
      exact Outcomes.both_bind_left _ _ _ (evalEs_nonempty M ρ es) (fun hd => absurd hd hnd) hed_es
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, sub, es'⟩, hes, h⟩ := h
      cases h
      have hed_es : .err ∈ evalE M ρ sub → ∀ v, .diverge ∉ evalEs M (.row (.cons v .nil) ρ) es' :=
        fun herr v hd => hed herr v (Outcomes.diverge_mem_both_right (evalE_nonempty M _ _) hd)
      have hed_e : .err ∈ evalE M ρ sub → .diverge ∉ evalE M ρ e := fun herr hd =>
        hed herr none (Outcomes.diverge_mem_both_left (evalEs_nonempty M _ _)
          (by simpa only [evalE_weaken] using hd))
      simp only [evalEs, Exprs.extractSub_spec M es sub es' hes ρ hnd hed_es, evalE_weaken]
      exact Outcomes.both_bind_right _ _ _ (evalE_nonempty M ρ e) (fun hd => absurd hd hnd) hed_e

end

/-- Summing singletons of each element's outcomes is mapping each element. -/
private theorem join_evalBagMap_singleton {α β : Type} (b : Multiset α) (f : α → Outcomes β) :
    (evalBagMap b fun x => (f x).map fun y => ({y} : Multiset β)).map Multiset.join =
      evalBagMap b f := by
  rw [← map_evalBagMap, Outcomes.map_map]
  have h : (Multiset.join ∘ Multiset.map fun y : β => ({y} : Multiset β)) = id := by
    funext m
    exact (Multiset.bind_singleton m id).trans (Multiset.map_id m)
  rw [h, Outcomes.map_id]

/-- One left row of a `single` join on `TRUE` is that row with the value of the
scalar subquery over the right side appended. -/
private theorem perLeftRow_single_true [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s : Schema D} {u : D.Ty} (q : Plan D (.row s :: Γ) [u]) (x : Row D s) :
    perLeftRow .single (fun x => eval M (.row x ρ) q)
        (fun x y => (evalE M (.row (Row.append x y) ρ) (.lit (some (D.ofBool true)))).map truthOf)
        x =
      (evalE M (.row x ρ) (.scalar .errorOnMany q)).map
        fun v => ({Row.append x (.cons v .nil)} : Bag D (s ++ [u])) := by
  simp only [perLeftRow, evalE, Outcomes.map_pure, truthOf_ofBool, Outcomes.map_bind]
  congr 1; funext br
  have hsc : scalarOutcomes .errorOnMany br =
      overLists br fun ys => Outcomes.ofExcept (ScalarMode.ofRows .errorOnMany ys) := rfl
  rw [hsc, map_overLists]
  congr 1; funext ys
  rw [evalListMap_pure (fun y => (y, some true)), Outcomes.bind_pure]
  simp only [Outcomes.ofExcept, Outcomes.map_singleton]
  match ys with
  | [] => rfl
  | [.cons _ .nil] => rfl
  | .cons _ .nil :: _ :: _ => rfl

/-- The plan `Plan.withSubColumn` builds is `p` with the value of `sub` on each
row appended as a last column. -/
theorem Plan.withSubColumn_spec [LawfulDialect D] {Γ : Ctx D} {s : Schema D} {u : D.Ty}
    {p : Plan D Γ s} {sub : Expr D (.row s :: Γ) u} {p' : Plan D Γ (s ++ [u])}
    (h : p.withSubColumn sub = some p') (M : Model D) (ρ : Valuation D Γ) :
    eval M ρ p' = (eval M ρ p).bind fun b =>
      evalBagMap b fun x => (evalE M (.row x ρ) sub).map fun v => Row.append x (.cons v .nil) := by
  unfold Plan.withSubColumn at h
  split at h <;> cases h
  · rename_i q e
    simp only [eval, evalPerLeftRow_eq]
    congr 1; funext bl
    conv_rhs => rw [← join_evalBagMap_singleton]
    congr 2; funext x
    rw [perLeftRow_mark, evalE_eq_map_ofTruth M _ (.quant .any q e), evalE_quant_map_truthOf,
      map_truthOf_merge]
    simp only [Outcomes.map_map]
    rfl
  · rename_i q
    simp only [eval, evalPerLeftRow_eq]
    congr 1; funext bl
    conv_rhs => rw [← join_evalBagMap_singleton]
    congr 2; funext x
    rw [perLeftRow_single_true, Outcomes.map_map]
    rfl

/-- The totality of a mapped outcome set. -/
private theorem map_nonempty {α β : Type} {o : Outcomes α} (f : α → β) (h : o.Nonempty) :
    (o.map f).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.map f, r, hr, rfl⟩

/-- A `project` whose list has a terminating subquery in a strict position equals
the `project` of the subquery's value computed by a dependent join below it
(`Plan.withSubColumn`), reading that value in the subquery's place. -/
theorem project_subquery [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s ts : Schema D} {u : D.Ty} {p : Plan D Γ s} {es : Exprs D (.row s :: Γ) ts}
    {sub : Expr D (.row s :: Γ) u} {es' : Exprs D (.row [u] :: .row s :: Γ) ts}
    {p' : Plan D Γ (s ++ [u])} (hes : Exprs.extractSub es = some ⟨u, sub, es'⟩)
    (hp : p.withSubColumn sub = some p') (ht : Expr.Terminates C sub)
    (hcond : Exprs.Terminates C es' ∨ Expr.ErrorFree C sub) :
    Equiv C (.project p es) (.project p' (es'.rename Ren.merge)) := by
  intro M hM ρ
  change eval M ρ (.project p' _) = eval M ρ (.project p es)
  simp only [eval]
  rw [Plan.withSubColumn_spec hp, Outcomes.bind_assoc]
  congr 1; funext b
  have hcond₂ : (∃ x, .err ∈ (evalE M (.row x ρ) sub).map fun v => Row.append x (.cons v .nil)) →
      ∀ z, .diverge ∉ evalEs M (.row z ρ) (es'.rename Ren.merge) := by
    rintro ⟨x, hx⟩ z
    rcases hcond with ht' | hef
    · have hz := Row.append_split z
      rw [← hz, evalEs_merge]
      cases h2 : (Row.split z).2 with
      | cons v tail => cases tail; exact ht' M hM _
    · exact absurd hx (Outcomes.error_not_mem_map (hef M hM (.row x ρ)))
  rw [evalBagMap_bind _ (fun _ => map_nonempty _ (evalE_nonempty M _ sub))
    (fun _ => evalEs_nonempty M _ _)
    (fun ⟨x, hx⟩ => absurd hx (Outcomes.diverge_not_mem_map (ht M hM (.row x ρ))))
    hcond₂]
  congr 1; funext x
  have hed : .err ∈ evalE M (.row x ρ) sub → ∀ v, .diverge ∉ evalEs M (.row (.cons v .nil) (.row x ρ)) es' :=
    fun he v => hcond.elim (fun ht' => ht' M hM _) (fun hef => absurd he (hef M hM (.row x ρ)))
  rw [Outcomes.bind_map, Exprs.extractSub_spec M es sub es' hes _ (ht M hM (.row x ρ)) hed]
  simp only [evalEs_merge]

/-- One row's contribution to the filter on the joined rows, projected back to
the row: the filter's on the row itself (`filter_subquery`). -/
private theorem filter_subquery_row [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s : Schema D} {u : D.Ty} {e : Expr D (.row s :: Γ) D.boolTy}
    {sub : Expr D (.row s :: Γ) u} {e' : Expr D (.row [u] :: .row s :: Γ) D.boolTy}
    (he : Expr.extractSub e = some ⟨u, sub, e'⟩) (x : Row D s)
    (hnd : .diverge ∉ evalE M (.row x ρ) sub)
    (hed : .err ∈ evalE M (.row x ρ) sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) (.row x ρ)) e') :
    (((evalE M (.row x ρ) sub).map fun v => Row.append x (.cons v .nil)).bind fun z =>
        (evalE M (.row z ρ) (e'.rename Ren.merge)).map truthOf |>.map fun t =>
          if t = some true then ({z} : Bag D (s ++ [u])) else 0).map
        (Multiset.map fun r => r.select ((Cols.id s).map (Col.inl (b := [u])))) =
      ((evalE M (.row x ρ) e).map truthOf).map fun t =>
        if t = some true then ({x} : Bag D s) else 0 := by
  rw [Expr.extractSub_spec M e sub e' he _ hnd hed, Outcomes.bind_map, Outcomes.map_bind,
    Outcomes.map_bind, Outcomes.map_bind]
  congr 1; funext v
  rw [evalE_merge, Outcomes.map_map]
  congr 1; funext t
  by_cases ht : t = some true
  · simp only [Function.comp_apply, ht, ↓reduceIte, Multiset.map_singleton, Row.select_id_inl]
  · simp only [Function.comp_apply, ht, ↓reduceIte, Multiset.map_zero]

/-- A `filter` whose predicate has a terminating subquery in a strict position
equals the filter, on the subquery's value computed by a dependent join below it
(`Plan.withSubColumn`), with that value read in the subquery's place, projected
back to the filtered columns. -/
theorem filter_subquery [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s : Schema D} {u : D.Ty} {p : Plan D Γ s} {e : Expr D (.row s :: Γ) D.boolTy}
    {sub : Expr D (.row s :: Γ) u} {e' : Expr D (.row [u] :: .row s :: Γ) D.boolTy}
    {p' : Plan D Γ (s ++ [u])} (he : Expr.extractSub e = some ⟨u, sub, e'⟩)
    (hp : p.withSubColumn sub = some p') (ht : Expr.Terminates C sub)
    (hcond : Expr.Terminates C e' ∨ Expr.ErrorFree C sub) :
    Equiv C (.filter p e)
      (.project (.filter p' (e'.rename Ren.merge))
        (Exprs.ofCols ((Cols.id s).map (Col.inl (b := [u]))))) := by
  intro M hM ρ
  change eval M ρ (.project _ _) = eval M ρ (.filter p e)
  rw [eval_project_ofCols]
  simp only [eval]
  rw [Plan.withSubColumn_spec hp, Outcomes.bind_assoc, Outcomes.map_bind]
  congr 1; funext b
  simp only [evalBagFilter_eq_join]
  have hcond₂ : (∃ x, .err ∈ (evalE M (.row x ρ) sub).map fun v => Row.append x (.cons v .nil)) →
      ∀ z, .diverge ∉ ((evalE M (.row z ρ) (e'.rename Ren.merge)).map truthOf).map
        (fun t => if t = some true then ({z} : Bag D (s ++ [u])) else 0) := by
    rintro ⟨x, hx⟩ z
    rcases hcond with ht' | hef
    · refine Outcomes.diverge_not_mem_map (Outcomes.diverge_not_mem_map ?_)
      have hz := Row.append_split z
      rw [← hz, evalE_merge]
      cases h2 : (Row.split z).2 with
      | cons v tail => cases tail; exact ht' M hM _
    · exact absurd hx (Outcomes.error_not_mem_map (hef M hM (.row x ρ)))
  rw [← Outcomes.map_bind, evalBagMap_bind _ (fun _ => map_nonempty _ (evalE_nonempty M _ sub))
    (fun _ => map_nonempty _ (evalE_map_truthOf_nonempty M _ _))
    (fun ⟨x, hx⟩ => absurd hx (Outcomes.diverge_not_mem_map (ht M hM (.row x ρ))))
    hcond₂, Outcomes.map_map]
  have hj : ((Multiset.map fun r : Row D (s ++ [u]) =>
      r.select ((Cols.id s).map (Col.inl (b := [u])))) ∘ Multiset.join) =
      Multiset.join ∘ Multiset.map (Multiset.map fun r : Row D (s ++ [u]) =>
        r.select ((Cols.id s).map (Col.inl (b := [u])))) := by
    funext m
    exact Multiset.map_join _ m
  rw [hj, ← Outcomes.map_map, map_evalBagMap]
  congr 2; funext x
  have hed : .err ∈ evalE M (.row x ρ) sub → ∀ v, .diverge ∉ evalE M (.row (.cons v .nil) (.row x ρ)) e' :=
    fun herr v => hcond.elim (fun ht' => ht' M hM _) (fun hef => absurd herr (hef M hM (.row x ρ)))
  exact filter_subquery_row M ρ he x (ht M hM (.row x ρ)) hed

/-- `subqueryToDepJoin` is sound: it certifies `.equiv` (`project_subquery`,
`filter_subquery`). -/
theorem subqueryToDepJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : subqueryToDepJoin p = some (q, g)) : Rel g C p q := by
  unfold subqueryToDepJoin at h
  split at h
  · split at h
    · rename_i hes
      split at h
      · rename_i hcond
        obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
        exact project_subquery C hes hp (Expr.terminates_sound hcond.1)
          (hcond.2.imp Exprs.terminates_sound Expr.errorFree_sound)
      · cases h
    · cases h
  · split at h
    · rename_i he
      split at h
      · rename_i hcond
        obtain ⟨p', hp, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
        exact filter_subquery C he hp (Expr.terminates_sound hcond.1)
          (hcond.2.imp Expr.terminates_sound Expr.errorFree_sound)
      · cases h
    · cases h
  · cases h

/-! ## Non-vacuity examples -/

section Examples

variable [LawfulDialect D] (t₁ t₂ : Table D)
  (e : Expr D [.row t₂.schema, .row t₁.schema] D.boolTy)

/-- `filter_quant_any`: `EXISTS`-style `IN` over a base table. -/
example : Equiv [] (.filter (.scan t₁) (.quant .any (.scan t₂) e))
    (.depJoin .semi (.scan t₁) (.scan t₂) (e.rename Ren.merge)) :=
  filter_quant_any [] _ _ _

/-- `filter_not_quant_any`: `NOT IN` over a base table. -/
example : Equiv [] (.filter (.scan t₁) (.not (.quant .any (.scan t₂) e)))
    (.depJoin .antiNA (.scan t₁) (.scan t₂) (e.rename Ren.merge)) :=
  filter_not_quant_any [] _ _ _

/-- `filter_quant_all`: `= ALL` over a base table. -/
example : Equiv [] (.filter (.scan t₁) (.quant .all (.scan t₂) e))
    (.depJoin .antiNA (.scan t₁) (.scan t₂) (.not (e.rename Ren.merge))) :=
  filter_quant_all [] _ _ _

/-- `filter_not_quant_all`: `NOT (... = ALL ...)` over a base table. -/
example : Equiv [] (.filter (.scan t₁) (.not (.quant .all (.scan t₂) e)))
    (.depJoin .semi (.scan t₁) (.scan t₂) (.not (e.rename Ren.merge))) :=
  filter_not_quant_all [] _ _ _

/-- `project_subquery`: a scalar subquery as a projected column. -/
example {u : D.Ty} :
    Equiv (Γ := []) [] (.project (.scan t₁) (.cons (.scalar .errorOnMany (.scan ⟨"t3", [u]⟩)) .nil))
      (.project (.depJoin .single (.scan t₁) (.scan ⟨"t3", [u]⟩) (.lit (some (D.ofBool true))))
        ((Exprs.cons (.var (.here .here)) .nil).rename Ren.merge)) :=
  project_subquery [] (es' := .cons (.var (.here .here)) .nil) rfl rfl
    (Expr.terminates_sound rfl) (Or.inl (Exprs.terminates_sound rfl))

/-- `filter_subquery`: a quantified subquery under `IS NULL` in a filter. -/
example : Equiv [] (.filter (.scan t₁) (.isNull (.quant .any (.scan t₂) (.lit (some (D.ofBool true))))))
    (.project (.filter (.depJoin .mark (.scan t₁) (.scan t₂) ((.lit (some (D.ofBool true)) : Expr D [.row t₂.schema, .row t₁.schema] D.boolTy).rename Ren.merge))
        ((Expr.isNull (.var (.here .here))).rename Ren.merge))
      (Exprs.ofCols ((Cols.id t₁.schema).map (Col.inl (b := [D.boolTy]))))) :=
  filter_subquery [] (e' := .isNull (.var (.here .here))) rfl rfl
    (Expr.terminates_sound rfl) (Or.inl (Expr.terminates_sound rfl))

end Examples

end Sqlemma
