module

public import Sqlemma.Laws.Eval

/-!
# Semantic renaming and substitution

Evaluating a renamed expression or plan under a valuation that agrees with the
original along the renaming (`RenAgrees`) gives the same outcomes:
`evalE_rename`, `evalEs_rename`, `eval_rename` and `evalRows_rename`, with one
case per constructor.

Likewise, evaluating `e.subst σ` under a valuation `v'` is evaluating `e` under
`v` whenever every `σ.var x` evaluates under `v'` to exactly the value `v` gives
`x` (`SubAgrees`): `evalE_subst`, `evalEs_subst`, `eval_subst` and
`evalRows_subst`.

The agreement asks each substituted expression to be deterministic and
error-free at `v'`. That is what a pushed-down filter can rely on: under
`Sub.ofExprs es` (`Core/Subst.lean`), it holds at an input row on which `es`
succeeds (`SubAgrees.ofExprs`), and Core expressions are deterministic
(`evalE_subsingleton`).
-/

@[expose] public section

namespace Sqlemma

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

/-! ## Semantic substitution -/

/-- Valuation `v'` agrees with valuation `v` along substitution `σ` in model `M`:
evaluating `σ.var x` under `v'` has the single outcome `v.lookup x`, so it
neither fails nor chooses. No Core constructor reads a relation frame, so, as for
`RenAgrees`, relation variables carry no condition; `relRef` (M3) adds one. -/
structure SubAgrees (M : Model D) {Γ Γ' : Ctx D} (σ : Sub Γ Γ') (v : Valuation D Γ)
    (v' : Valuation D Γ') : Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), evalE M v' (σ.var x) = Outcomes.pure (v.lookup x)

namespace SubAgrees

/-- Extending both valuations with the same row preserves agreement under `Sub.lift`. -/
theorem lift_row {M : Model D} {Γ Γ' : Ctx D} {σ : Sub Γ Γ'} {v : Valuation D Γ}
    {v' : Valuation D Γ'} (h : SubAgrees M σ v v') {s : Schema D} (r : Row D s) :
    SubAgrees M (σ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x =>
      change evalE M (.row r v') ((σ.var x).rename (Ren.weaken Γ' (.row s))) = _
      rw [evalE_rename M (v := v') ⟨fun _ => rfl⟩, h.var x]
      rfl

/-- Reading the output row `r'` of `project p es` through `Sub.ofExprs es` agrees
with reading the input row `r` it came from, when `es` can return `r'` on `r`:
each projected expression then has the single outcome of its column of `r'`
(`evalE_subsingleton`). -/
theorem ofExprs (M : Model D) {Γ : Ctx D} {s s' : Schema D} {es : Exprs D (.row s :: Γ) s'}
    {ρ : Valuation D Γ} {r : Row D s} {r' : Row D s'} (h : .ok r' ∈ evalEs M (.row r ρ) es) :
    SubAgrees M (Sub.ofExprs es) (.row r' ρ) (.row r ρ) where
  var x := by
    cases x with
    | here c =>
      have hm := evalEs_get M (.row r ρ) es c h
      ext y
      constructor
      · intro hy
        exact evalE_subsingleton M (.row r ρ) (es.get c) hy hm
      · intro hy
        rw [Outcomes.pure, Set.mem_singleton_iff] at hy
        subst hy
        exact hm
    | there _ => rfl

end SubAgrees

/-- The row of `NULL`s: the value a total reading of a projection takes where the
projection fails, which no law observes. -/
private def nullRow : (s : Schema D) → Row D s
  | [] => .nil
  | _ :: s => .cons none (nullRow s)

/-- Every Core expression list over a row frame reads as a deterministic function
`G` of the row (`evalEs_subsingleton`), with `k` its value wherever it succeeds:
a projection, and so each copy `Sub.ofExprs` makes of it, returns one row or
fails. -/
theorem exists_det_evalEs (M : Model D) {Γ : Ctx D} {s s' : Schema D} (ρ : Valuation D Γ)
    (es : Exprs D (.row s :: Γ) s') :
    ∃ (G : Row D s → Except Unit (Row D s')) (k : Row D s → Row D s'),
      (∀ r, evalEs M (.row r ρ) es = {G r}) ∧ ∀ r, G r ≠ .error () → G r = .ok (k r) := by
  obtain ⟨G, hG⟩ : ∃ G : Row D s → Except Unit (Row D s'),
      ∀ r, evalEs M (.row r ρ) es = {G r} :=
    Classical.axiomOfChoice fun r => outcomes_eq_singleton_of_nonempty_subsingleton
      (evalEs_nonempty M (.row r ρ) es) (evalEs_subsingleton M (.row r ρ) es)
  refine ⟨G, fun r => match G r with | .ok r' => r' | .error _ => nullRow s', hG, fun r hr => ?_⟩
  cases hGr : G r with
  | error u => cases u; exact absurd hGr hr
  | ok r' => simp only [hGr]

mutual

/-- Evaluating a substituted expression under an agreeing valuation gives the
same outcomes. Extends to a new constructor by adding one case. -/
theorem evalE_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M v' (e.subst σ) = evalE M v e
  | _, .var x => by rw [Expr.subst, h.var x]; rfl
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.subst, evalE, evalEs_subst M h es]
  | _, .and a b => by simp only [Expr.subst, evalE, evalE_subst M h a, evalE_subst M h b]
  | _, .or a b => by simp only [Expr.subst, evalE, evalE_subst M h a, evalE_subst M h b]
  | _, .not a => by simp only [Expr.subst, evalE, evalE_subst M h a]
  | _, .ite c a b => by
    simp only [Expr.subst, evalE, evalE_subst M h c, evalE_subst M h a, evalE_subst M h b]
  | _, .coalesce a b => by
    simp only [Expr.subst, evalE, evalE_subst M h a, evalE_subst M h b]
  | _, .isNull a => by simp only [Expr.subst, evalE, evalE_subst M h a]
  | _, .eq a b => by simp only [Expr.subst, evalE, evalE_subst M h a, evalE_subst M h b]
  | _, .notDistinct a b => by
    simp only [Expr.subst, evalE, evalE_subst M h a, evalE_subst M h b]

/-- Evaluating a substituted expression list under an agreeing valuation gives
the same outcomes. -/
theorem evalEs_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M v' (es.subst σ) = evalEs M v es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.subst, evalEs, evalE_subst M h e, evalEs_subst M h es]

/-- Evaluating a substituted plan under an agreeing valuation gives the same
outcomes. Extends to a new constructor by adding one case. -/
theorem eval_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {s : Schema D} → (p : Plan D Γ s) → eval M v' (p.subst σ) = eval M v p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_subst M h rs
  | _, .filter p e => by
    simp only [Plan.subst, eval, eval_subst M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row r) e)
  | _, .project p es => by
    simp only [Plan.subst, eval, eval_subst M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_subst M (h.lift_row r) es
  | _, .distinct p => by simp only [Plan.subst, eval, eval_subst M h p]
  | _, .join .inner l r c => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
    congr 1; funext bl br; congr 1; funext xy
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row xy) c)
  | _, .setOp .union _ l r => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]

/-- Evaluating substituted `VALUES` rows under an agreeing valuation gives the
same outcomes. -/
theorem evalRows_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.subst σ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.subst, evalRows, evalEs_subst M h es, evalRows_subst M h rs]

end

end Sqlemma
