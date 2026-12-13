module

public import Sqlemma.Core.Truth
public import Sqlemma.Laws.Congruence
public import Sqlemma.Rewrite.Rule

/-!
# Soundness of lifted expression rules

An expression rule that is sound at the guarantee it returns stays sound at that
guarantee wherever `Expr.rewriteFirst` applies it inside an expression, a list
or the rows of `values`, and `Plan.rewriteExpr` turns it into a plan rule sound
at the guarantee it returns. Both follow from the congruence lemmas of
`Laws/Congruence.lean`, so an expression law is proved once, about the
expression, and reaches every plan.

Also here: what the literal recognisers of `Rewrite/Rule.lean` accept
(`Expr.eq_lit_of_boolLit?`, `Expr.eq_lit_none_of_isNullLit`,
`Expr.eq_lit_of_isRejectLit`), which the soundness of every rule matching a
literal starts from.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Recognising literals -/

/-- A Boolean literal recognised by `Expr.boolLit?` is `.lit (some (D.ofBool b))`. -/
theorem Expr.eq_lit_of_boolLit? [LawfulDialect D] {Γ : Ctx D} {e : Expr D Γ D.boolTy} {b : Bool}
    (h : e.boolLit? = some b) : e = .lit (some (D.ofBool b)) := by
  cases e with
  | lit c =>
    cases c with
    | none => cases h
    | some v =>
      simp only [Expr.boolLit?, Option.some.injEq] at h
      rw [← h, LawfulDialect.ofBool_toBool]
  | _ => cases h

/-- An expression recognised by `Expr.isNullLit` is the `NULL` literal. -/
theorem Expr.eq_lit_none_of_isNullLit {Γ : Ctx D} {t : D.Ty} {e : Expr D Γ t}
    (h : e.isNullLit = true) : e = .lit none := by
  cases e with
  | lit c =>
    cases c with
    | none => rfl
    | some _ => cases h
  | _ => cases h

/-- A predicate recognised by `Expr.isRejectLit` is a literal that is not `TRUE`. -/
theorem Expr.eq_lit_of_isRejectLit [LawfulDialect D] {Γ : Ctx D} {e : Expr D Γ D.boolTy}
    (h : e.isRejectLit = true) : ∃ v, e = .lit v ∧ truthOf v ≠ some true := by
  simp only [Expr.isRejectLit, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨none, Expr.eq_lit_none_of_isNullLit h, nofun⟩
  · refine ⟨some (D.ofBool false), Expr.eq_lit_of_boolLit? h, ?_⟩
    rw [truthOf_ofBool]
    exact nofun

/-! ## The lift -/

/-- The result of `o.orElse f` came from `o` or from `f ()`. -/
private theorem orElse_eq_some {α : Type} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ f () = some x := by
  cases o with
  | none => exact Or.inr h
  | some y => exact Or.inl h

mutual

/-- If the expression rule `r` is sound under constraints `C` (every `(e', g)` it
returns is related to its input by `g`), then rewriting the first position where
`r` fires inside an expression is related to the original expression by the
returned guarantee `g`. -/
theorem Expr.rewriteFirst_sound {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t) (g : Guarantee),
      r e = some (e', g) → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t) (g : Guarantee),
      e.rewriteFirst r = some (e', g) → Expr.Rel g C e e'
  | _, _, .var _, _, _, h => hr _ _ _ h
  | _, _, .lit _, _, _, h => hr _ _ _ h
  | _, _, .call f es, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    · obtain ⟨⟨es', _⟩, hes, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact call_congr f (Exprs.rewriteFirst_sound hr es es' g hes)
  | _, _, .and a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact and_congr (Expr.rewriteFirst_sound hr a a' g ha) (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact and_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .or a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact or_congr (Expr.rewriteFirst_sound hr a a' g ha) (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact or_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .not a, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact not_congr (Expr.rewriteFirst_sound hr a a' g ha)
  | _, _, .ite c a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨c', _⟩, hc, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.rewriteFirst_sound hr c c' g hc) (Expr.Rel.refl g C a)
        (Expr.Rel.refl g C b)
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.Rel.refl g C c) (Expr.rewriteFirst_sound hr a a' g ha)
        (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.Rel.refl g C c) (Expr.Rel.refl g C a)
        (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .coalesce a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact coalesce_congr (Expr.rewriteFirst_sound hr a a' g ha) (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact coalesce_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .isNull a, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact isNull_congr (Expr.rewriteFirst_sound hr a a' g ha)
  | _, _, .eq a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact eq_congr (Expr.rewriteFirst_sound hr a a' g ha) (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact eq_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .notDistinct a b, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨a', _⟩, ha, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact notDistinct_congr (Expr.rewriteFirst_sound hr a a' g ha) (Expr.Rel.refl g C b)
    · obtain ⟨⟨b', _⟩, hb, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact notDistinct_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' g hb)
  | _, _, .scalar _ _, _, _, h => hr _ _ _ h
  | _, _, .quant k q e, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    · obtain ⟨⟨e', _⟩, he, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact quant_congr k (Rel.refl g C q) (Expr.rewriteFirst_sound hr e e' g he)
  | _, _, .opaqueOp op es, _, g, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ _ h
    · obtain ⟨⟨es', _⟩, hes, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact opaqueExpr_congr op (Exprs.rewriteFirst_sound hr es es' g hes)

/-- If the expression rule `r` is sound under constraints `C`, then rewriting
the first expression of a list in which `r` fires gives a list related to the
original by the returned guarantee `g`. -/
theorem Exprs.rewriteFirst_sound {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t) (g : Guarantee),
      r e = some (e', g) → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {ts : Schema D} (es es' : Exprs D Γ ts) (g : Guarantee),
      es.rewriteFirst r = some (es', g) → Exprs.Rel g C es es'
  | _, _, .nil, _, _, h => nomatch h
  | _, _, .cons e es, _, g, h => by
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨e', _⟩, he, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact exprs_cons_congr (Expr.rewriteFirst_sound hr e e' g he) (Exprs.Rel.refl g C es)
    · obtain ⟨⟨es', _⟩, hes, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact exprs_cons_congr (Expr.Rel.refl g C e) (Exprs.rewriteFirst_sound hr es es' g hes)

end

/-- If the expression rule `r` is sound under constraints `C`, then rewriting
the first row of a `values` plan in which `r` fires gives rows related to the
original by the returned guarantee `g`. -/
theorem Rows.rewriteFirst_sound {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t) (g : Guarantee),
      r e = some (e', g) → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {s : Schema D} (rs rs' : Rows D Γ s) (g : Guarantee),
      rs.rewriteFirst r = some (rs', g) → Rows.Rel g C rs rs'
  | _, _, .nil, _, _, h => nomatch h
  | _, _, .cons es rs, _, g, h => by
    rcases orElse_eq_some h with h | h
    · obtain ⟨⟨es', _⟩, hes, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact rows_cons_congr (Exprs.rewriteFirst_sound hr es es' g hes) (Rows.Rel.refl g C rs)
    · obtain ⟨⟨rs', _⟩, hrs, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact rows_cons_congr (Exprs.Rel.refl g C es) (Rows.rewriteFirst_sound hr rs rs' g hrs)

/-- Soundness of the lift: if the expression rule `r` is sound under constraints
`C`, then the plan rule `Plan.rewriteExpr r` is sound at the guarantee it
returns. -/
theorem Plan.rewriteExpr_sound [LawfulDialect D] {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t) (g : Guarantee),
      r e = some (e', g) → Expr.Rel g C e e')
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Plan.rewriteExpr r p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | scan _ => nomatch h
  | values rs =>
    obtain ⟨⟨rs', _⟩, hrs, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact values_congr (Rows.rewriteFirst_sound hr rs rs' g hrs)
  | filter p e =>
    obtain ⟨⟨e', _⟩, he, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact filter_congr (Rel.refl g C p) (Expr.rewriteFirst_sound hr e e' g he)
  | project p es =>
    obtain ⟨⟨es', _⟩, hes, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact project_congr (Rel.refl g C p) (Exprs.rewriteFirst_sound hr es es' g hes)
  | distinct _ => nomatch h
  | join k l r' c =>
    obtain ⟨⟨c', _⟩, hc, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact join_congr k (Rel.refl g C l) (Rel.refl g C r') (Expr.rewriteFirst_sound hr c c' g hc)
  | depJoin k l r' c =>
    obtain ⟨⟨c', _⟩, hc, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact depJoin_congr k (Rel.refl g C l) (Rel.refl g C r')
      (Expr.rewriteFirst_sound hr c c' g hc)
  | letRel _ _ => nomatch h
  | letRec _ _ _ _ => nomatch h
  | relRef _ => nomatch h
  | setOp _ _ _ _ => nomatch h
  | limit _ _ _ _ => nomatch h
  | aggregate _ _ _ => nomatch h
  | window _ _ => nomatch h
  | opaquePlan _ _ => nomatch h

-- The examples of the lift use real rules, whose soundness is proved after this
-- module: `Laws/Boolean.lean` lifts `andTrue` to a filter predicate's root and
-- `notNot` into the second conjunct of one.

/-! ## Composing rules -/

/-- A rewrite certified at `g₁` followed by one certified at `g₂` satisfies
`g₁.weaker g₂`. -/
theorem Rel.weaker {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} {g₁ g₂ : Guarantee}
    {p q r : Plan D Γ s} (h₁ : Rel g₁ C p q) (h₂ : Rel g₂ C q r) :
    Rel (g₁.weaker g₂) C p r := fun M hM ρ => by
  have k₁ := h₁ M hM ρ
  have k₂ := h₂ M hM ρ
  cases g₁ <;> cases g₂
  · exact Outcomes.Rel.trans k₁ k₂
  · exact Outcomes.Rel.trans (Outcomes.Rel.of_equiv _ k₁) k₂
  · exact Outcomes.Rel.trans (Outcomes.Rel.of_equiv _ k₁) k₂
  · exact Outcomes.Rel.trans k₁ (Outcomes.Rel.of_equiv _ k₂)
  · exact Outcomes.Rel.trans k₁ k₂
  · exact Outcomes.Rel.trans (Outcomes.Rel.to_removeErr k₁) k₂
  · exact Outcomes.Rel.trans k₁ (Outcomes.Rel.of_equiv _ k₂)
  · exact Outcomes.Rel.trans k₁ (Outcomes.Rel.to_removeErr k₂)
  · exact Outcomes.Rel.trans k₁ k₂

/-- `Rule.andThen` is sound when both rules are. -/
theorem Rule.andThen_sound {C : List (Constraint D)} {r₁ r₂ : Rule D}
    (h₁ : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r₁ p = some (q, g) → Rel g C p q)
    (h₂ : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r₂ p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Rule.andThen r₁ r₂ p = some (q, g)) : Rel g C p q := by
  obtain ⟨⟨q₁, g₁⟩, hq₁, h⟩ := Option.map_eq_some_iff.mp h
  cases hq₂ : r₂ q₁ with
  | some r =>
    obtain ⟨q₂, g₂⟩ := r
    simp only [hq₂, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Rel.weaker (h₁ hq₁) (h₂ hq₂)
  | none =>
    simp only [hq₂, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact h₁ hq₁

/-- `Rule.atProjectInput` is sound when the rule it applies is. -/
theorem Rule.atProjectInput_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Rule.atProjectInput r p = some (q, g)) : Rel g C p q := by
  cases p with
  | project p es =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact project_congr (hr hp) (Exprs.Rel.refl g C es)
  | _ => nomatch h

/-! ## Drivers -/

/-- `Rule.orElse` is sound when both rules are. -/
theorem Rule.orElse_sound {C : List (Constraint D)} {r₁ r₂ : Rule D}
    (h₁ : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r₁ p = some (q, g) → Rel g C p q)
    (h₂ : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r₂ p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Rule.orElse r₁ r₂ p = some (q, g)) : Rel g C p q := by
  change (r₁ p).orElse (fun _ => r₂ p) = some (q, g) at h
  cases h₁p : r₁ p with
  | some res => rw [h₁p] at h; cases h; exact h₁ h₁p
  | none => rw [h₁p] at h; exact h₂ h

/-- `Rule.equivOnly` is sound when the rule it filters is. -/
theorem Rule.equivOnly_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Rule.equivOnly r p = some (q, g)) : Rel g C p q := by
  unfold Rule.equivOnly at h
  split at h
  · rename_i q' hq
    cases h
    exact hr hq
  · cases h

/-- `Rule.belowPlans` is sound when the rule it applies is. -/
theorem Rule.belowPlans_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ∀ {Γ : Ctx D} {ss : List (Schema D)} {ps ps' : Plans D Γ ss} {g : Guarantee},
      Rule.belowPlans r ps = some (ps', g) → Plans.Rel g C ps ps'
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons p ps, _, g, h => by
    rcases orElse_eq_some h with hp | hps
    · obtain ⟨⟨p', _⟩, hp', ⟨⟩⟩ := Option.map_eq_some_iff.mp hp
      exact evalPlans_congr (hr hp') (Plans.Rel.refl g C ps)
    · obtain ⟨⟨ps', _⟩, hps', ⟨⟩⟩ := Option.map_eq_some_iff.mp hps
      exact evalPlans_congr (Rel.refl g C p) (Rule.belowPlans_sound hr hps')

/-- `Rule.below` is sound when the rule it applies is: each node is a congruence
in its input plans. -/
theorem Rule.below_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : Rule.below r p = some (q, g)) : Rel g C p q := by
  cases p with
  | scan _ | values _ | relRef _ => cases h
  | filter p e =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact filter_congr (hr hp) (Expr.Rel.refl g C e)
  | project p es =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact project_congr (hr hp) (Exprs.Rel.refl g C es)
  | distinct p =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact distinct_congr (hr hp)
  | limit p keys fetch offset =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact limit_congr keys fetch offset (hr hp)
  | aggregate p grp aggs =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact aggregate_congr grp aggs (hr hp)
  | window p calls =>
    obtain ⟨⟨p', _⟩, hp, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact window_congr calls (hr hp)
  | join k l r' c =>
    simp only [Rule.below] at h
    cases hl : r l with
    | some res =>
      rw [hl] at h
      obtain ⟨l', g'⟩ := res
      cases h
      exact join_congr k (hr hl) (Rel.refl _ C r') (Expr.Rel.refl _ C c)
    | none =>
      rw [hl] at h
      obtain ⟨⟨r'', _⟩, hr', ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact join_congr k (Rel.refl _ C l) (hr hr') (Expr.Rel.refl _ C c)
  | setOp op all l r' =>
    simp only [Rule.below] at h
    cases hl : r l with
    | some res =>
      rw [hl] at h
      obtain ⟨l', g'⟩ := res
      cases h
      exact setOp_congr op all (hr hl) (Rel.refl _ C r')
    | none =>
      rw [hl] at h
      obtain ⟨⟨r'', _⟩, hr', ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact setOp_congr op all (Rel.refl _ C l) (hr hr')
  | depJoin k l r' c =>
    simp only [Rule.below] at h
    cases hl : r l with
    | some res =>
      rw [hl] at h
      obtain ⟨l', g'⟩ := res
      cases h
      exact depJoin_congr k (hr hl) (Rel.refl _ C r') (Expr.Rel.refl _ C c)
    | none =>
      rw [hl] at h
      obtain ⟨⟨r'', _⟩, hr', ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact depJoin_congr k (Rel.refl _ C l) (hr hr') (Expr.Rel.refl _ C c)
  | letRel b body =>
    simp only [Rule.below] at h
    cases hb : r b with
    | some res =>
      rw [hb] at h
      obtain ⟨b', g'⟩ := res
      cases h
      exact letRel_congr (hr hb) (Rel.refl _ C body)
    | none =>
      rw [hb] at h
      obtain ⟨⟨body', _⟩, hbody, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
      exact letRel_congr (Rel.refl _ C b) (hr hbody)
  | letRec all base step body =>
    simp only [Rule.below] at h
    cases hbase : r base with
    | some res =>
      rw [hbase] at h
      obtain ⟨base', g'⟩ := res
      cases h
      exact letRec_congr all (hr hbase) (Rel.refl _ C step) (Rel.refl _ C body)
    | none =>
      rw [hbase] at h
      cases hstep : r step with
      | some res =>
        rw [hstep] at h
        obtain ⟨step', g'⟩ := res
        cases h
        exact letRec_congr all (Rel.refl _ C base) (hr hstep) (Rel.refl _ C body)
      | none =>
        rw [hstep] at h
        obtain ⟨⟨body', _⟩, hbody, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
        exact letRec_congr all (Rel.refl _ C base) (Rel.refl _ C step) (hr hbody)
  | opaquePlan op ps =>
    obtain ⟨⟨ps', _⟩, hps, ⟨⟩⟩ := Option.map_eq_some_iff.mp h
    exact opaquePlan_congr op (Rule.belowPlans_sound hr hps)

/-- `Rule.anywhere` is sound when the rule it applies is. -/
theorem Rule.anywhere_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ∀ (fuel : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      Rule.anywhere r fuel p = some (q, g) → Rel g C p q
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, _, h =>
    Rule.orElse_sound hr (Rule.below_sound (Rule.anywhere_sound hr fuel)) h

/-- `Rule.iterate` is sound when the rule it repeats is. -/
theorem Rule.iterate_sound {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ∀ (fuel : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      Rule.iterate r fuel p = some (q, g) → Rel g C p q
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, _, _, _, h => Rule.andThen_sound hr (Rule.iterate_sound hr fuel) h

end Sqlemma
