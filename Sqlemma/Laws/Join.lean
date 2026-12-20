module

public import Sqlemma.Laws.FilterPush
public import Sqlemma.Rewrite.Join

/-!
# Join laws and rule soundness

Proves inner join commutation (`join_comm`) and condition simplification
(`join_false_equiv`, `join_false`, `join_cond_split_equiv`, `join_cond_split`),
together with the soundness of `joinComm`, `joinFalse` and `joinCondSplit`
(`SPEC.md` §6.5, §8.1, §12). Boolean simplification inside a condition needs no
law of its own: it is any Boolean rule through `Plan.rewriteExpr` (an example
closes this file). Inner join association is in `Laws/JoinAssoc.lean`.

No theorem statement contains a schema cast or `HEq`; column layout is restored
by `Plan.project` with `Exprs.ofCols`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Inner join commutation -/

/-- The pairs of a product, read in swapped order, are the pairs of the swapped
product. -/
private theorem product_swap_map {α β γ : Type} (bl : Multiset α) (br : Multiset β)
    (f : α → β → γ) :
    (br.product bl).map (fun yx => f yx.2 yx.1) =
      (bl.product br).map (fun xy => f xy.1 xy.2) := by
  rw [product_map_eq_bind (f := fun y x => f x y), product_map_eq_bind, Multiset.bind_map_comm]

/-- Commuting an inner join and restoring the original column order with
`project` is unconditionally an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem join_comm {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.join .inner l r c)
      (.project
        (.join .inner r l (c.rename (Ren.mapHead Col.swap)))
        (Exprs.ofCols (Cols.swap a b))) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval_project_ofCols]
  rw [eval_join_inner, eval_join_inner, Outcomes.map_both]
  rw [Outcomes.both_comm (eval M ρ r) (eval M ρ l)]
  congr 1; funext bl br
  rw [evalBagFilter_map, Outcomes.map_map]
  have hcomp : ((Multiset.map fun row : Row D (b ++ a) => row.select (Cols.swap a b)) ∘
        Multiset.map fun yx : Row D b × Row D a => Row.append yx.1 yx.2) =
      Multiset.map fun yx : Row D b × Row D a => Row.append yx.2 yx.1 := by
    funext s
    simp only [Function.comp_def, Multiset.map_map]
    congr 1; funext yx
    exact Row.select_swap yx.2 yx.1
  rw [hcomp]
  have hpred : (fun yx : Row D b × Row D a =>
        (evalE M (.row (Row.append yx.1 yx.2) ρ) (c.rename (Ren.mapHead Col.swap))).map truthOf) =
      (fun yx : Row D b × Row D a =>
        (evalE M (.row (Row.append yx.2 yx.1) ρ) c).map truthOf) := by
    funext yx
    rw [evalE_rename M (RenAgrees.mapHead Col.swap ρ (Row.get_append_swap yx.2 yx.1)) c]
  rw [hpred,
    ← evalBagFilter_map (br.product bl) (fun yx => Row.append yx.2 yx.1)
      (fun xy => (evalE M (.row xy ρ) c).map truthOf),
    product_swap_map]

/-! ## Condition simplification -/

/-- An inner join on a literal that is not `TRUE` evaluates both inputs and keeps
no pair. -/
private theorem eval_join_lit (M : Model D) {Γ : Ctx D} {a b : Schema D} (ρ : Valuation D Γ)
    (l : Plan D Γ a) (r : Plan D Γ b) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true) :
    eval M ρ (.join .inner l r (.lit v)) =
      Outcomes.both (eval M ρ l) (eval M ρ r) fun _ _ => Outcomes.pure 0 := by
  simp only [eval_join_inner, evalE, Outcomes.map_pure, evalBagFilter_const, hv, ↓reduceIte]

/-- Both sides of `join_false`, related by `g` when either `g` removes errors or
neither input can fail: the join is empty unless an input fails, and then it
fails too. -/
private theorem join_false_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {a b : Schema D} {ρ : Valuation D Γ}
    (l : Plan D Γ a) (r : Plan D Γ b) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hlt : .diverge ∉ eval M ρ l) (hrt : .diverge ∉ eval M ρ r)
    {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨
      (g = .equiv ∧ ¬ (.err ∈ eval M ρ l ∨ .err ∈ eval M ρ r))) :
    Outcomes.Rel g (eval M ρ (.join .inner l r (.lit v))) (eval M ρ (.values .nil)) := by
  rw [eval_join_lit M ρ l r v hv]
  refine Outcomes.Rel.of_eq_of_err (fun hlr => ?_) (fun hlr => ?_) hg
  · rw [Outcomes.both_const _ (eval_nonempty M ρ l) (eval_nonempty M ρ r)
      (fun h => hlr (Or.inl h)) hlt (fun h => hlr (Or.inr h)) hrt]
    rfl
  · rcases hlr with h | h
    · exact Outcomes.error_mem_both_left (eval_nonempty M ρ r) h
    · exact Outcomes.error_mem_both_right (eval_nonempty M ρ l) h

/-- Replacing an inner join on a literal that is not `TRUE` (`FALSE` or `NULL`) by
the empty `values`, `l ⋈[FALSE] r → ∅`, is an equivalence (`Equiv`) when both
inputs are semantically error-free and terminating (`SPEC.md` §6.5). -/
theorem join_false_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hl : Plan.ErrorFree C l) (hr : Plan.ErrorFree C r)
    (hlt : Plan.Terminates C l) (hrt : Plan.Terminates C r) :
    Equiv C (.join .inner l r (.lit v)) (.values .nil) :=
  fun M hM ρ => join_false_rel l r v hv (hlt M hM ρ) (hrt M hM ρ)
    (Or.inr ⟨rfl, fun h => h.elim (hl M hM ρ) (hr M hM ρ)⟩)

/-- Replacing an inner join on a literal that is not `TRUE` (`FALSE` or `NULL`) by
the empty `values`, `l ⋈[FALSE] r → ∅`, is an error-removing refinement
(`RefinesRemoveErr`) when both inputs terminate (`SPEC.md` §6.5). -/
theorem join_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (v : Option (D.Val D.boolTy)) (hv : truthOf v ≠ some true)
    (hlt : Plan.Terminates C l) (hrt : Plan.Terminates C r) :
    RefinesRemoveErr C (.join .inner l r (.lit v)) (.values .nil) :=
  fun M hM ρ => join_false_rel l r v hv (hlt M hM ρ) (hrt M hM ρ) (Or.inl rfl)

/-- Moving the second conjunct of an inner join's condition into a filter above
the join, `l ⋈[c ∧ e] r → σ[e](l ⋈[c] r)`, is an equivalence (`Equiv`) when `e`
is semantically error-free and terminating (`SPEC.md` §6.5). -/
theorem join_cond_split_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) :
    Equiv C (.join .inner l r (.and c e)) (.filter (.join .inner l r c) e) :=
  Rel.symm (filter_into_join l r c e he het)

/-- Moving the second conjunct of an inner join's condition into a filter above
the join, `l ⋈[c ∧ e] r → σ[e](l ⋈[c] r)`, is an error-removing refinement
(`RefinesRemoveErr`) when `e` terminates (`SPEC.md` §6.5). -/
theorem join_cond_split [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (het : Expr.Terminates C e) :
    RefinesRemoveErr C (.join .inner l r (.and c e)) (.filter (.join .inner l r c) e) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_both, evalE_and_map_truthOf]
  exact Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun _ _ =>
      evalBagFilter_and_removeErr _ (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
        (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) e)
        (fun xy _ => diverge_not_mem_map_truthOf (het M hM (.row xy ρ)))

/-! ## Rule soundness -/

/-- Soundness of `joinComm`. -/
theorem joinComm_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : joinComm p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      simp only [joinComm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact join_comm l r c
    | _ => simp only [joinComm, reduceCtorEq] at h
  | _ => simp only [joinComm, reduceCtorEq] at h

/-- Soundness of `joinFalse`. -/
theorem joinFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : joinFalse p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      simp only [joinFalse] at h
      split at h
      · rename_i hc
        obtain ⟨v, rfl, hv⟩ := Expr.eq_lit_of_isRejectLit hc
        split at h
        · rename_i hlr; cases h
          simp only [Bool.and_eq_true] at hlr
          exact join_false_equiv l r v hv (Plan.errorFree_sound hlr.1) (Plan.errorFree_sound hlr.2)
            (Plan.terminates_sound (l.errorFree_terminates hlr.1))
            (Plan.terminates_sound (r.errorFree_terminates hlr.2))
        · obtain ⟨hlrt, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true] at hlrt
          exact join_false l r v hv (Plan.terminates_sound hlrt.1) (Plan.terminates_sound hlrt.2)
      · cases h
    | _ => simp only [joinFalse, reduceCtorEq] at h
  | _ => simp only [joinFalse, reduceCtorEq] at h

/-- Soundness of `joinCondSplit`. The rule matches a conjunction inside a join,
whose schema index is a compound term (`SPEC.md` §4.3), so `split` cannot case
its `match` and the proof cases the plan by hand. -/
theorem joinCondSplit_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : joinCondSplit p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      cases c with
      | and c e =>
        simp only [joinCondSplit] at h
        split at h
        · rename_i he; cases h
          exact join_cond_split_equiv l r c e (Expr.errorFree_sound he)
            (Expr.terminates_sound (e.errorFree_terminates he))
        · obtain ⟨het, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          exact join_cond_split l r c e (Expr.terminates_sound het)
      | _ => simp only [joinCondSplit, reduceCtorEq] at h
    | _ => simp only [joinCondSplit, reduceCtorEq] at h
  | _ => simp only [joinCondSplit, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

/-- Concrete example: `join_comm` on two base tables. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.join .inner (.scan t₁) (.scan t₂) c)
      (.project
        (.join .inner (.scan t₂) (.scan t₁) (c.rename (Ren.mapHead Col.swap)))
        (Exprs.ofCols (Cols.swap t₁.schema t₂.schema))) :=
  join_comm (.scan t₁) (.scan t₂) c

/-- Concrete example: `join_false_equiv` on two base tables, which cannot fail or diverge. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) [] (.join .inner (.scan t₁) (.scan t₂) (.lit none)) (.values .nil) :=
  join_false_equiv (.scan t₁) (.scan t₂) none nofun
    (Plan.errorFree_sound rfl) (Plan.errorFree_sound rfl)
    (Plan.terminates_sound rfl) (Plan.terminates_sound rfl)

/-- Concrete example: `join_false` applies to terminating inputs. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    RefinesRemoveErr (Γ := []) []
      (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool false)))) (.values .nil) :=
  join_false (.scan t₁) (.scan t₂) (some (D.ofBool false)) (by rw [truthOf_ofBool]; exact nofun)
    (Plan.terminates_sound rfl) (Plan.terminates_sound rfl)

/-- Concrete example: `join_cond_split_equiv` on two base tables, splitting off
`TRUE IS NULL`, which cannot fail or diverge. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.join .inner (.scan t₁) (.scan t₂) (.and c (.isNull (.lit (some (D.ofBool true))))))
      (.filter (.join .inner (.scan t₁) (.scan t₂) c) (.isNull (.lit (some (D.ofBool true))))) :=
  join_cond_split_equiv (.scan t₁) (.scan t₂) c _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `join_cond_split` applies with a terminating second conjunct. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.join .inner (.scan t₁) (.scan t₂) (.and c (.isNull (.lit (some (D.ofBool true))))))
      (.filter (.join .inner (.scan t₁) (.scan t₂) c) (.isNull (.lit (some (D.ofBool true))))) :=
  join_cond_split (.scan t₁) (.scan t₂) c _ (Expr.terminates_sound rfl)

/-- Concrete example: Boolean simplification of a join condition is a Boolean rule
through the lift. `andTrue` drops a `TRUE` conjunct of the condition, and
`Plan.rewriteExpr_sound` relates the result at the rule's own relation, `Equiv`. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .inner (.scan t₁) (.scan t₂) (.and c (.lit (some (D.ofBool true)))))
      (.join .inner (.scan t₁) (.scan t₂) c) :=
  Plan.rewriteExpr_sound (r := andTrue) (fun _ _ _ h => andTrue_sound h)
    (by simp only [Plan.rewriteExpr, Expr.rewriteFirst, andTrue, Expr.boolLit?,
      LawfulDialect.toBool_ofBool, ↓reduceIte, Option.orElse, Option.map])

/-! ## Lifting an inner join condition to a filter -/

/-- Lifting an inner join condition to a filter above a `TRUE` inner join is
unconditionally `Equiv`: `l ⋈[c] r ≡ σ[c](l ⋈[TRUE] r)`. -/
theorem join_cond_to_filter [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C (.join .inner l r c)
      (.filter (.join .inner l r (.lit (ofTruth (some true)))) c) := by
  intro M _ ρ
  show eval M ρ (.filter (.join .inner l r (.lit (ofTruth (some true)))) c) =
    eval M ρ (.join .inner l r c)
  simp only [eval, Outcomes.bind_both]
  congr 1; funext bl br
  have htrue : ∀ prod : Bag D (a ++ b),
      evalBagFilter prod
        (fun xy => Outcomes.map truthOf (evalE M (.row xy ρ) (.lit (ofTruth (some true))))) =
        Outcomes.pure prod := fun prod => by
    simp only [evalE, Outcomes.map_pure, truthOf_ofTruth]
    refine Quotient.inductionOn prod fun xs => ?_
    change evalBagFilter (xs : Bag D (a ++ b)) (fun _ => Outcomes.pure (some true)) =
      Outcomes.pure (xs : Bag D (a ++ b))
    rw [evalBagFilter_ofList]
    have hl : ∀ ys : List (Row D (a ++ b)),
        evalListFilter ys (fun _ => Outcomes.pure (some true)) = Outcomes.pure ys := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [evalListFilter, ih, Outcomes.both_pure_left, Outcomes.bind_pure, ↓reduceIte]
    rw [hl xs, Outcomes.map_pure]
  rw [htrue _, Outcomes.bind_pure]

/-- Soundness of `joinCondToFilter`. -/
theorem joinCondToFilter_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : joinCondToFilter p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      simp only [joinCondToFilter] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact join_cond_to_filter l r c
    | left | full | semi | anti | antiNA | mark | mark2 | single => cases h
  | _ => cases h

/-- Concrete example: `join_cond_to_filter` on two base tables. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .inner (.scan t₁) (.scan t₂) c)
      (.filter (.join .inner (.scan t₁) (.scan t₂) (.lit (ofTruth (some true)))) c) :=
  join_cond_to_filter (.scan t₁) (.scan t₂) c

end Sqlemma
