module

public import Sqlemma.Core.ExecHoist
public import Sqlemma.Laws.Eval

/-!
# Semantic renaming and substitution

Evaluating a renamed expression or plan under a valuation that agrees with the
original along the renaming (`RenAgrees`) gives the same outcomes:
`evalE_rename`, `evalEs_rename`, `eval_rename` and `evalRows_rename`, with one
case per constructor.

Likewise, evaluating `e.subst σ` under a valuation `v'` is evaluating `e` under
`v` whenever every `σ.var x` evaluates under `v'` to exactly the value `v` gives
`x` and every `σ.rel x` holds under `v'` the rows `v` gives `x` (`SubAgrees`):`evalE_subst`, `evalEs_subst`, `eval_subst` and
`evalRows_subst`.

The agreement asks each substituted expression to be deterministic and
error-free at `v'`. That is what a pushed-down filter or fused projection can
rely on: under `Sub.ofExprs es` (`Core/Subst.lean`), it holds at an input row on
which a deterministic `es` succeeds (`SubAgrees.ofExprs`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Semantic renaming

`RenAgrees` is defined with `exec_rename` (`Core/ExecHoist.lean`). -/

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
  | _, .scalar _ q => by simp only [Expr.rename, evalE, eval_rename M h q]
  | _, .quant _ q e => by
    simp only [Expr.rename, evalE, eval_rename M h q]
    congr 1; funext b; congr 2; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row r) e)
  | _, .opaqueOp _ es => by simp only [Expr.rename, evalE, evalEs_rename M h es]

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
  | _, .join .left l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row (Row.append x y)) c)
  | _, .join .full l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row (Row.append x y)) c)
  | _, .join .semi l r c | _, .join .anti l r c | _, .join .antiNA l r c
  | _, .join .mark l r c | _, .join .mark2 l r c | _, .join .single l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row (Row.append x y)) c)
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, eval, eval_rename M h l]
    congr 1; funext bl; congr 1
    · funext x
      exact eval_rename M (h.lift_row x) r
    · funext x y
      exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row (Row.append x y)) c)
  | _, .letRel b body => by
    simp only [Plan.rename, eval, eval_rename M h b]
    congr 1; funext bb; congr 1; funext xs
    exact eval_rename M (h.lift_rel xs) body
  | _, .letRec all base step body => by
    simp only [Plan.rename, eval, eval_rename M h base]
    have hstep : (fun w => overLists w fun xs => eval M (.rel xs v') (step.rename (ρ.lift _))) =
        (fun w => overLists w fun xs => eval M (.rel xs v) step) := by
      funext w; congr 1; funext xs; exact eval_rename M (h.lift_rel xs) step
    rw [hstep]
    congr 1; funext res; congr 1; funext xs
    exact eval_rename M (h.lift_rel xs) body
  | _, .relRef v => by simp only [Plan.rename, eval, h.rel v]
  | _, .setOp .union _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
  | _, .setOp .intersect _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
  | _, .setOp .except _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
  | _, .limit p _ _ _ => by
    simp only [Plan.rename, eval, eval_rename M h p]
  | _, .aggregate p grp _ => by
    cases grp with
    | scalar => simp only [Plan.rename, eval, eval_rename M h p]
    | keys _ => simp only [Plan.rename, eval, eval_rename M h p]
  | _, .window p _ => by
    simp only [Plan.rename, eval, eval_rename M h p]
  | _, .opaquePlan _ ps => by
    simp only [Plan.rename, eval, evalPlans_rename M h ps]

/-- Evaluating a renamed plan list under an agreeing valuation gives the same
outcomes. -/
theorem evalPlans_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → evalPlans M v' (ps.rename ρ) = evalPlans M v ps
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.rename, evalPlans, eval_rename M h p, evalPlans_rename M h ps]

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

/-- When a deterministic expression list succeeds with `r'`, each of its
columns evaluates deterministically to the corresponding value in `r'`. -/
private theorem evalEs_subsingleton_get (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → {r' : Row D ts} →
    .ok r' ∈ evalEs M ρ es → (evalEs M ρ es).Subsingleton →
    ∀ {t : D.Ty} (c : Col ts t), evalE M ρ (es.get c) = Outcomes.pure (r'.get c)
  | _, .nil, _, _, _, _, c => nomatch c
  | _, .cons e es, r', h, hsub, _, c => by
    obtain ⟨v, rs, hv, hrs, hr'⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hr'
    have he : evalE M ρ e = Outcomes.pure v := by
      ext x
      simp only [Outcomes.pure, Set.mem_singleton_iff]
      constructor
      · intro hx
        cases x with
        | err =>
          have herr : .err ∈ evalEs M ρ (.cons e es) :=
            Outcomes.error_mem_both_left ⟨_, hrs⟩ hx
          cases hsub herr h
        | diverge =>
          have hdiv : .diverge ∈ evalEs M ρ (.cons e es) :=
            ⟨.diverge, hx, .ok rs, hrs, rfl⟩
          cases hsub hdiv h
        | ok v' =>
          have hmem : .ok (.cons v' rs) ∈ evalEs M ρ (.cons e es) :=
            Outcomes.ok_mem_both.mpr ⟨v', rs, hx, hrs, rfl⟩
          have heq := Outcome.ok.inj (hsub hmem h)
          cases heq
          rfl
      · rintro rfl; exact hv
    have hes : (evalEs M ρ es).Subsingleton := by
      have hesEq : evalEs M ρ es = Outcomes.pure rs := by
        ext y
        simp only [Outcomes.pure, Set.mem_singleton_iff]
        constructor
        · intro hy
          cases y with
          | err =>
            have herr : .err ∈ evalEs M ρ (.cons e es) :=
              Outcomes.error_mem_both_right ⟨_, hv⟩ hy
            cases hsub herr h
          | diverge =>
            have hdiv : .diverge ∈ evalEs M ρ (.cons e es) :=
              ⟨.ok v, hv, .diverge, hy, rfl⟩
            cases hsub hdiv h
          | ok rs' =>
            have hmem : .ok (.cons v rs') ∈ evalEs M ρ (.cons e es) :=
              Outcomes.ok_mem_both.mpr ⟨v, rs', hv, hy, rfl⟩
            have heq := Outcome.ok.inj (hsub hmem h)
            cases heq
            rfl
        · rintro rfl; exact hrs
      rw [hesEq]
      exact Set.subsingleton_singleton
    cases c with
    | here => exact he
    | there c' => exact evalEs_subsingleton_get M ρ es hrs hes c'

/-- Valuation `v'` agrees with valuation `v` along substitution `σ` in model `M`:
evaluating `σ.var x` under `v'` has the single outcome `v.lookup x`, so it
neither fails nor chooses, and `v'` binds `σ.rel x` to the rows `v` binds `x` to,
which `relRef` reads. -/
structure SubAgrees (M : Model D) {Γ Γ' : Ctx D} (σ : Sub Γ Γ') (v : Valuation D Γ)
    (v' : Valuation D Γ') : Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), evalE M v' (σ.var x) = Outcomes.pure (v.lookup x)
  rel : ∀ {s : Schema D} (x : RelVar Γ s), v'.lookupRel (σ.rel x) = v.lookupRel x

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
      rw [evalE_rename M (v := v') ⟨fun _ => rfl, fun _ => rfl⟩, h.var x]
      rfl
  rel x := by
    cases x with
    | there x => exact h.rel x

/-- Extending both valuations with the same rows for a relation variable preserves
agreement under `Sub.lift`. -/
theorem lift_rel {M : Model D} {Γ Γ' : Ctx D} {σ : Sub Γ Γ'} {v : Valuation D Γ}
    {v' : Valuation D Γ'} (h : SubAgrees M σ v v') {s : Schema D} (rows : List (Row D s)) :
    SubAgrees M (σ.lift (.rel s)) (.rel rows v) (.rel rows v') where
  var x := by
    cases x with
    | there x =>
      change evalE M (.rel rows v') ((σ.var x).rename (Ren.weaken Γ' (.rel s))) = _
      rw [evalE_rename M (v := v') ⟨fun _ => rfl, fun _ => rfl⟩, h.var x]
      rfl
  rel x := by
    cases x with
    | here => rfl
    | there x => exact h.rel x

/-- Reading the output row `r'` of `project p es` through `Sub.ofExprs es` agrees
with reading the input row `r` it came from, when `es` is deterministic on `r`
and returns `r'`: each projected expression then has the single outcome of its
column of `r'`. -/
theorem ofExprs (M : Model D) {Γ : Ctx D} {s s' : Schema D} {es : Exprs D (.row s :: Γ) s'}
    {ρ : Valuation D Γ} {r : Row D s} {r' : Row D s'}
    (h : .ok r' ∈ evalEs M (.row r ρ) es) (hsub : (evalEs M (.row r ρ) es).Subsingleton) :
    SubAgrees M (Sub.ofExprs es) (.row r' ρ) (.row r ρ) where
  var x := by
    cases x with
    | here c => exact evalEs_subsingleton_get M (.row r ρ) es h hsub c
    | there _ => rfl
  rel x := by
    cases x with
    | there _ => rfl

end SubAgrees

/-- The row of `NULL`s: the value a total reading of a projection takes where the
projection fails, which no law observes. -/
private def nullRow : (s : Schema D) → Row D s
  | [] => .nil
  | _ :: s => .cons none (nullRow s)

/-- A deterministic expression list over a row frame reads as a function `G` of
the row, with `k` its value wherever it succeeds: a projection, and so each copy
`Sub.ofExprs` makes of it, returns one row or fails. -/
theorem exists_det_evalEs [LawfulDialect D] (M : Model D) {Γ : Ctx D} {s s' : Schema D} (ρ : Valuation D Γ)
    (es : Exprs D (.row s :: Γ) s')
    (hdet : ∀ r, (evalEs M (.row r ρ) es).Subsingleton) :
    ∃ (G : Row D s → Outcome (Row D s')) (k : Row D s → Row D s'),
      (∀ r, evalEs M (.row r ρ) es = {G r}) ∧
      ∀ r, G r ≠ .err → G r ≠ .diverge → G r = .ok (k r) := by
  obtain ⟨G, hG⟩ : ∃ G : Row D s → Outcome (Row D s'),
      ∀ r, evalEs M (.row r ρ) es = {G r} :=
    Classical.axiomOfChoice fun r => outcomes_eq_singleton_of_nonempty_subsingleton
      (evalEs_nonempty M (.row r ρ) es) (hdet r)
  refine ⟨G, fun r => match G r with | .ok r' => r' | .err | .diverge => nullRow s',
    hG, fun r herr hdiv => ?_⟩
  cases hGr : G r with
  | err => exact absurd hGr herr
  | diverge => exact absurd hGr hdiv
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
  | _, .scalar _ q => by simp only [Expr.subst, evalE, eval_subst M h q]
  | _, .quant _ q e => by
    simp only [Expr.subst, evalE, eval_subst M h q]
    congr 1; funext b; congr 2; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row r) e)
  | _, .opaqueOp _ es => by simp only [Expr.subst, evalE, evalEs_subst M h es]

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
  | _, .join .left l r c => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row (Row.append x y)) c)
  | _, .join .full l r c => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row (Row.append x y)) c)
  | _, .join .semi l r c | _, .join .anti l r c | _, .join .antiNA l r c
  | _, .join .mark l r c | _, .join .mark2 l r c | _, .join .single l r c => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row (Row.append x y)) c)
  | _, .depJoin _ l r c => by
    simp only [Plan.subst, eval, eval_subst M h l]
    congr 1; funext bl; congr 1
    · funext x
      exact eval_subst M (h.lift_row x) r
    · funext x y
      exact congrArg (Outcomes.map truthOf) (evalE_subst M (h.lift_row (Row.append x y)) c)
  | _, .letRel b body => by
    simp only [Plan.subst, eval, eval_subst M h b]
    congr 1; funext bb; congr 1; funext xs
    exact eval_subst M (h.lift_rel xs) body
  | _, .letRec all base step body => by
    simp only [Plan.subst, eval, eval_subst M h base]
    have hstep : (fun w => overLists w fun xs => eval M (.rel xs v') (step.subst (σ.lift _))) =
        (fun w => overLists w fun xs => eval M (.rel xs v) step) := by
      funext w; congr 1; funext xs; exact eval_subst M (h.lift_rel xs) step
    rw [hstep]
    congr 1; funext res; congr 1; funext xs
    exact eval_subst M (h.lift_rel xs) body
  | _, .relRef v => by simp only [Plan.subst, eval, h.rel v]
  | _, .setOp .union _ l r => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
  | _, .setOp .intersect _ l r => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
  | _, .setOp .except _ l r => by
    simp only [Plan.subst, eval, eval_subst M h l, eval_subst M h r]
  | _, .limit p _ _ _ => by
    simp only [Plan.subst, eval, eval_subst M h p]
  | _, .aggregate p grp _ => by
    cases grp with
    | scalar => simp only [Plan.subst, eval, eval_subst M h p]
    | keys _ => simp only [Plan.subst, eval, eval_subst M h p]
  | _, .window p _ => by
    simp only [Plan.subst, eval, eval_subst M h p]
  | _, .opaquePlan _ ps => by
    simp only [Plan.subst, eval, evalPlans_subst M h ps]

/-- Evaluating a substituted plan list under an agreeing valuation gives the same
outcomes. -/
theorem evalPlans_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → evalPlans M v' (ps.subst σ) = evalPlans M v ps
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.subst, evalPlans, eval_subst M h p, evalPlans_subst M h ps]

/-- Evaluating substituted `VALUES` rows under an agreeing valuation gives the
same outcomes. -/
theorem evalRows_subst (M : Model D) {Γ Γ' : Ctx D} {σ : Sub Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : SubAgrees M σ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.subst σ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.subst, evalRows, evalEs_subst M h es, evalRows_subst M h rs]

end

/-! ## Semantic relation substitution -/

/-- A valuation extended by a relation agrees with itself along weakening. -/
theorem RenAgrees.weaken_rel {Γ : Ctx D} (v : Valuation D Γ) {s : Schema D}
    (rows : List (Row D s)) :
    RenAgrees (Ren.weaken Γ (.rel s)) v (.rel rows v) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Valuation `v'` agrees with valuation `v` along relation substitution `σ` in
model `M`: `v'` gives `σ.var x` the same value `v` gives `x`, and evaluating
`σ.rel x` under `v'` has the single outcome `(v.lookupRel x : Bag D _)`,
matching `eval` of `relRef x` under `v`. -/
structure RelSubAgrees (M : Model D) {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ')
    (v : Valuation D Γ) (v' : Valuation D Γ') : Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), v'.lookup (σ.var x) = v.lookup x
  rel : ∀ {s : Schema D} (x : RelVar Γ s),
    eval M v' (σ.rel x) = Outcomes.pure (v.lookupRel x : Bag D _)

namespace RelSubAgrees

/-- Extending both valuations with the same row preserves agreement under `RelSub.lift`. -/
theorem lift_row {M : Model D} {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'} {v : Valuation D Γ}
    {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') {s : Schema D} (r : Row D s) :
    RelSubAgrees M (σ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x => exact h.var x
  rel x := by
    cases x with
    | there x =>
      change eval M (.row r v') ((σ.rel x).rename (Ren.weaken Γ' (.row s))) = _
      rw [eval_rename M (RenAgrees.weaken v' r), h.rel x]
      rfl

/-- Extending both valuations with the same rows for a relation variable preserves
agreement under `RelSub.lift`. -/
theorem lift_rel {M : Model D} {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'} {v : Valuation D Γ}
    {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') {s : Schema D} (rows : List (Row D s)) :
    RelSubAgrees M (σ.lift (.rel s)) (.rel rows v) (.rel rows v') where
  var x := by
    cases x with
    | there x => exact h.var x
  rel x := by
    cases x with
    | here => rfl
    | there x =>
      change eval M (.rel rows v') ((σ.rel x).rename (Ren.weaken Γ' (.rel s))) = _
      rw [eval_rename M (RenAgrees.weaken_rel v' rows), h.rel x]
      rfl

/-- Substituting a plan `b` whose sole outcome under `v` is `(rows : Bag D a)`
for `RelVar.here` agrees with binding `rows` in the innermost relation frame. -/
theorem single {M : Model D} {Γ : Ctx D} {a : Schema D} {b : Plan D Γ a}
    {v : Valuation D Γ} {rows : List (Row D a)}
    (hb : eval M v b = Outcomes.pure (rows : Bag D a)) :
    RelSubAgrees M (RelSub.single b) (.rel rows v) v where
  var x := by
    cases x with
    | there _ => rfl
  rel x := by
    cases x with
    | here => exact hb
    | there _ => rfl

end RelSubAgrees

mutual

/-- Evaluating a relation-substituted expression under an agreeing valuation gives
the same outcomes. -/
theorem evalE_substRel (M : Model D) {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M v' (e.substRel σ) = evalE M v e
  | _, .var x => by simp only [Expr.substRel, evalE, h.var x]
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.substRel, evalE, evalEs_substRel M h es]
  | _, .and a b => by simp only [Expr.substRel, evalE, evalE_substRel M h a, evalE_substRel M h b]
  | _, .or a b => by simp only [Expr.substRel, evalE, evalE_substRel M h a, evalE_substRel M h b]
  | _, .not a => by simp only [Expr.substRel, evalE, evalE_substRel M h a]
  | _, .ite c a b => by
    simp only [Expr.substRel, evalE, evalE_substRel M h c, evalE_substRel M h a,
      evalE_substRel M h b]
  | _, .coalesce a b => by
    simp only [Expr.substRel, evalE, evalE_substRel M h a, evalE_substRel M h b]
  | _, .isNull a => by simp only [Expr.substRel, evalE, evalE_substRel M h a]
  | _, .eq a b => by simp only [Expr.substRel, evalE, evalE_substRel M h a, evalE_substRel M h b]
  | _, .notDistinct a b => by
    simp only [Expr.substRel, evalE, evalE_substRel M h a, evalE_substRel M h b]
  | _, .scalar _ q => by simp only [Expr.substRel, evalE, eval_substRel M h q]
  | _, .quant _ q e => by
    simp only [Expr.substRel, evalE, eval_substRel M h q]
    congr 1; funext b; congr 2; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row r) e)
  | _, .opaqueOp _ es => by simp only [Expr.substRel, evalE, evalEs_substRel M h es]

/-- Evaluating a relation-substituted expression list under an agreeing valuation
gives the same outcomes. -/
theorem evalEs_substRel (M : Model D) {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M v' (es.substRel σ) = evalEs M v es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.substRel, evalEs, evalE_substRel M h e, evalEs_substRel M h es]

/-- Evaluating a relation-substituted plan under an agreeing valuation gives the
same outcomes. -/
theorem eval_substRel (M : Model D) {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') :
    {s : Schema D} → (p : Plan D Γ s) → eval M v' (p.substRel σ) = eval M v p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_substRel M h rs
  | _, .filter p e => by
    simp only [Plan.substRel, eval, eval_substRel M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row r) e)
  | _, .project p es => by
    simp only [Plan.substRel, eval, eval_substRel M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_substRel M (h.lift_row r) es
  | _, .distinct p => by simp only [Plan.substRel, eval, eval_substRel M h p]
  | _, .join .inner l r c => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
    congr 1; funext bl br; congr 1; funext xy
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row xy) c)
  | _, .join .left l r c => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row (Row.append x y)) c)
  | _, .join .full l r c => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row (Row.append x y)) c)
  | _, .join .semi l r c | _, .join .anti l r c | _, .join .antiNA l r c
  | _, .join .mark l r c | _, .join .mark2 l r c | _, .join .single l r c => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
    congr 1; funext bl br; congr 1; funext x y
    exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row (Row.append x y)) c)
  | _, .depJoin _ l r c => by
    simp only [Plan.substRel, eval, eval_substRel M h l]
    congr 1; funext bl; congr 1
    · funext x
      exact eval_substRel M (h.lift_row x) r
    · funext x y
      exact congrArg (Outcomes.map truthOf) (evalE_substRel M (h.lift_row (Row.append x y)) c)
  | _, .letRel b body => by
    simp only [Plan.substRel, eval, eval_substRel M h b]
    congr 1; funext bb; congr 1; funext xs
    exact eval_substRel M (h.lift_rel xs) body
  | _, .letRec all base step body => by
    simp only [Plan.substRel, eval, eval_substRel M h base]
    have hstep : (fun w => overLists w fun xs => eval M (.rel xs v') (step.substRel (σ.lift _))) =
        (fun w => overLists w fun xs => eval M (.rel xs v) step) := by
      funext w; congr 1; funext xs; exact eval_substRel M (h.lift_rel xs) step
    rw [hstep]
    congr 1; funext res; congr 1; funext xs
    exact eval_substRel M (h.lift_rel xs) body
  | _, .relRef x => h.rel x
  | _, .setOp .union _ l r => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
  | _, .setOp .intersect _ l r => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
  | _, .setOp .except _ l r => by
    simp only [Plan.substRel, eval, eval_substRel M h l, eval_substRel M h r]
  | _, .limit p _ _ _ => by
    simp only [Plan.substRel, eval, eval_substRel M h p]
  | _, .aggregate p grp _ => by
    cases grp with
    | scalar => simp only [Plan.substRel, eval, eval_substRel M h p]
    | keys _ => simp only [Plan.substRel, eval, eval_substRel M h p]
  | _, .window p _ => by
    simp only [Plan.substRel, eval, eval_substRel M h p]
  | _, .opaquePlan _ ps => by
    simp only [Plan.substRel, eval, evalPlans_substRel M h ps]

/-- Evaluating a relation-substituted plan list under an agreeing valuation gives
the same outcomes. -/
theorem evalPlans_substRel (M : Model D) {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) →
    evalPlans M v' (ps.substRel σ) = evalPlans M v ps
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.substRel, evalPlans, eval_substRel M h p, evalPlans_substRel M h ps]

/-- Evaluating relation-substituted `VALUES` rows under an agreeing valuation
gives the same outcomes. -/
theorem evalRows_substRel (M : Model D) {Γ Γ' : Ctx D} {σ : RelSub D Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RelSubAgrees M σ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.substRel σ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.substRel, evalRows, evalEs_substRel M h es, evalRows_substRel M h rs]

end

end Sqlemma
