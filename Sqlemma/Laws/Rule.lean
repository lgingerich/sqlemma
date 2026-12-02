module

public import Sqlemma.Laws.Congruence
public import Sqlemma.Rewrite.Rule

/-!
# Soundness of lifted expression rules

An expression rule that is sound at a guarantee `g` stays sound at `g` wherever
`Expr.rewriteFirst` applies it inside an expression, a list or the rows of
`values`, and `Plan.rewriteExpr` turns it into a plan rule sound at `g`. Both
follow from the congruence lemmas of `Laws/Congruence.lean`, so an expression law
is proved once, about the expression, and reaches every plan.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The result of `o.orElse f` came from `o` or from `f ()`. -/
private theorem orElse_eq_some {α : Type} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ f () = some x := by
  cases o with
  | none => exact Or.inr h
  | some y => exact Or.inl h

mutual

/-- If the expression rule `r` is sound at guarantee `g` under constraints `C`
(every rewrite it makes is related to its input by `g`), then rewriting the first
position where `r` fires inside an expression is also related to the original
expression by `g`. -/
theorem Expr.rewriteFirst_sound {g : Guarantee} {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t), r e = some e' → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t), e.rewriteFirst r = some e' →
      Expr.Rel g C e e'
  | _, _, .var _, _, h => hr _ _ h
  | _, _, .lit _, _, h => hr _ _ h
  | _, _, .call f es, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      exact call_congr f (Exprs.rewriteFirst_sound hr es es' hes)
  | _, _, .and a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact and_congr (Expr.rewriteFirst_sound hr a a' ha) (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact and_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' hb)
  | _, _, .or a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact or_congr (Expr.rewriteFirst_sound hr a a' ha) (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact or_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' hb)
  | _, _, .not a, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact not_congr (Expr.rewriteFirst_sound hr a a' ha)
  | _, _, .ite c a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.rewriteFirst_sound hr c c' hc) (Expr.Rel.refl g C a)
        (Expr.Rel.refl g C b)
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.Rel.refl g C c) (Expr.rewriteFirst_sound hr a a' ha)
        (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ite_congr (Expr.Rel.refl g C c) (Expr.Rel.refl g C a)
        (Expr.rewriteFirst_sound hr b b' hb)
  | _, _, .coalesce a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact coalesce_congr (Expr.rewriteFirst_sound hr a a' ha) (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact coalesce_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' hb)
  | _, _, .isNull a, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact isNull_congr (Expr.rewriteFirst_sound hr a a' ha)
  | _, _, .eq a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact eq_congr (Expr.rewriteFirst_sound hr a a' ha) (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact eq_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' hb)
  | _, _, .notDistinct a b, _, h => by
    rcases orElse_eq_some h with h | h
    · exact hr _ _ h
    rcases orElse_eq_some h with h | h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact notDistinct_congr (Expr.rewriteFirst_sound hr a a' ha) (Expr.Rel.refl g C b)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact notDistinct_congr (Expr.Rel.refl g C a) (Expr.rewriteFirst_sound hr b b' hb)

/-- If the expression rule `r` is sound at guarantee `g` under constraints `C`,
then rewriting the first expression of a list in which `r` fires gives a list
related to the original by `g`. -/
theorem Exprs.rewriteFirst_sound {g : Guarantee} {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t), r e = some e' → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {ts : Schema D} (es es' : Exprs D Γ ts), es.rewriteFirst r = some es' →
      Exprs.Rel g C es es'
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, _, h => by
    rcases orElse_eq_some h with h | h
    · obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact exprs_cons_congr (Expr.rewriteFirst_sound hr e e' he) (Exprs.Rel.refl g C es)
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      exact exprs_cons_congr (Expr.Rel.refl g C e) (Exprs.rewriteFirst_sound hr es es' hes)

end

/-- If the expression rule `r` is sound at guarantee `g` under constraints `C`,
then rewriting the first row of a `values` plan in which `r` fires gives rows
related to the original by `g`. -/
theorem Rows.rewriteFirst_sound {g : Guarantee} {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t), r e = some e' → Expr.Rel g C e e') :
    ∀ {Γ : Ctx D} {s : Schema D} (rs rs' : Rows D Γ s), rs.rewriteFirst r = some rs' →
      Rows.Rel g C rs rs'
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons es rs, _, h => by
    rcases orElse_eq_some h with h | h
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      exact rows_cons_congr (Exprs.rewriteFirst_sound hr es es' hes) (Rows.Rel.refl g C rs)
    · obtain ⟨rs', hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact rows_cons_congr (Exprs.Rel.refl g C es) (Rows.rewriteFirst_sound hr rs rs' hrs)

/-- Soundness of the lift: if the expression rule `r` is sound at guarantee `g`
under constraints `C`, then the plan rule `Plan.rewriteExpr r` is sound at `g`:
every plan it produces is related to its input by `g`. -/
theorem Plan.rewriteExpr_sound {g : Guarantee} {C : List (Constraint D)} {r : ExprRule D}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} (e e' : Expr D Γ t), r e = some e' → Expr.Rel g C e e')
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} (h : Plan.rewriteExpr r p = some q) :
    Rel g C p q := by
  cases p with
  | scan _ => nomatch h
  | values rs =>
    obtain ⟨rs', hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact values_congr (Rows.rewriteFirst_sound hr rs rs' hrs)
  | filter p e =>
    obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact filter_congr (Rel.refl g C p) (Expr.rewriteFirst_sound hr e e' he)
  | project p es =>
    obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
    exact project_congr (Rel.refl g C p) (Exprs.rewriteFirst_sound hr es es' hes)
  | distinct _ => nomatch h
  | join k l r' c =>
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact join_congr k (Rel.refl g C l) (Rel.refl g C r') (Expr.rewriteFirst_sound hr c c' hc)
  | setOp _ _ _ _ => nomatch h

/-! ## Non-vacuity example -/

/-- An expression rule that fires on a double negation and returns it unchanged:
trivially sound at every guarantee, by reflexivity. -/
def notNotSelf : ExprRule D
  | _, _, .not (.not a) => some (.not (.not a))
  | _, _, _ => none

/-- `notNotSelf` is sound at every guarantee. -/
theorem notNotSelf_sound {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (e e' : Expr D Γ t) (h : notNotSelf e = some e') : Expr.Rel g C e e' := by
  cases e with
  | not a =>
    cases a with
    | not b =>
      cases h
      exact Expr.Rel.refl g C _
    | _ => nomatch h
  | _ => nomatch h

/-- Concrete example: the lift of `notNotSelf` fires inside the second conjunct of
a filter predicate on a base table (the first conjunct, a literal, does not
match), and `Plan.rewriteExpr_sound` relates the result to the original at
`Equiv`. -/
example (t : Table D) (b : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.filter (.scan t) (.and (.lit (some (D.ofBool true))) (.not (.not b))))
      (.filter (.scan t) (.and (.lit (some (D.ofBool true))) (.not (.not b)))) :=
  Plan.rewriteExpr_sound (r := notNotSelf) (fun e e' h => notNotSelf_sound e e' h) rfl

end Sqlemma
