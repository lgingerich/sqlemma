module

public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Filter

/-!
# Filter laws and rule soundness

Proves filter split (`filter_split_equiv` and `filter_split`), filter merge
(`filter_merge`), and the soundness of `filterSplit`, `filterSplitEquiv` and
`filterMerge` (`SPEC.md` §6.5, §12).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- `truthOf (ofTruth v) = v` for any lawful dialect. -/
private theorem truthOf_ofTruth [LawfulDialect D] (v : Option Bool) :
    truthOf (D := D) (ofTruth v) = v := by
  cases v with
  | none => rfl
  | some b => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool]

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

private theorem evalE_map_truthOf_nonempty (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    ((evalE M ρ e).map truthOf).Nonempty := by
  obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
  exact ⟨r.map truthOf, r, hr, rfl⟩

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

end Sqlemma
