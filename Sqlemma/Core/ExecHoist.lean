module

public import Sqlemma.Core.Exec

/-!
# Computing an uncorrelated subquery once does not change `exec`

`execQ` evaluates a plan put through `Plan.hoist` (`Core/Exec.lean`), which
replaces each subquery that does not read its row by the rows it evaluates to.
This file proves the replacement leaves `exec` unchanged (`exec_hoist`), so the
agreement of `execQ` with `evalQ` (`Core/ExecSound.lean`) is the agreement of
`exec`.

The step is renaming: a subquery that strengthens to `q'` is `q'` weakened, and
`exec` of a renamed plan under a valuation that agrees along the renaming
(`RenAgrees`) is `exec` of the plan (`exec_rename`). The same agreement serves
`eval` (`Laws/Subst.lean`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Valuation `v'` agrees with valuation `v` along renaming `ρ`: looking up
`ρ.var x` in `v'` returns the same value as looking up `x` in `v`, and likewise
for relation variables. -/
structure RenAgrees {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (v : Valuation D Γ) (v' : Valuation D Γ') :
    Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), v'.lookup (ρ.var x) = v.lookup x
  rel : ∀ {s : Schema D} (x : RelVar Γ s), v'.lookupRel (ρ.rel x) = v.lookupRel x

namespace RenAgrees

/-- Extending both valuations with the same row preserves agreement under `Ren.lift`. -/
theorem lift_row {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'} {v : Valuation D Γ} {v' : Valuation D Γ'}
    (h : RenAgrees ρ v v') {s : Schema D} (r : Row D s) :
    RenAgrees (ρ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x => exact h.var x
  rel x := by
    cases x with
    | there x => exact h.rel x

/-- Extending both valuations with the same relation preserves agreement under
`Ren.lift`. -/
theorem lift_rel {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'} {v : Valuation D Γ} {v' : Valuation D Γ'}
    (h : RenAgrees ρ v v') {s : Schema D} (rows : List (Row D s)) :
    RenAgrees (ρ.lift (.rel s)) (.rel rows v) (.rel rows v') where
  var x := by
    cases x with
    | there x => exact h.var x
  rel x := by
    cases x with
    | here => rfl
    | there x => exact h.rel x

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
  rel x := by
    cases x with
    | there _ => rfl

/-- A valuation extended by a row agrees with itself along weakening. -/
theorem weaken {Γ : Ctx D} (v : Valuation D Γ) {s : Schema D} (r : Row D s) :
    RenAgrees (Ren.weaken Γ (.row s)) v (.row r v) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Two row frames `y` inside `x` agree, along `Ren.merge`, with the one frame of
their joined row `x ++ y`. -/
theorem merge {Γ : Ctx D} (v : Valuation D Γ) {a b : Schema D} (x : Row D a) (y : Row D b) :
    RenAgrees Ren.merge (.row y (.row x v)) (.row (Row.append x y) v) where
  var w := by
    rcases w with c | c | w
    · exact Row.get_append_inr x y c
    · exact Row.get_append_inl x y c
    · rfl
  rel w := by
    rcases w with w | w
    rcases w with w | w
    rfl

end RenAgrees

mutual

/-- Executing a renamed expression under an agreeing valuation gives the same result. -/
theorem execE_rename (env : D.Env) (db : DB D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') (fuel : Nat) :
    {t : D.Ty} → (e : Expr D Γ t) → execE env db v' (e.rename ρ) fuel = execE env db v e fuel
  | _, .var x => by simp only [Expr.rename, execE, h.var x]
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, execE, execEs_rename env db h fuel es]
  | _, .and a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel a, execE_rename env db h fuel b]
  | _, .or a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel a, execE_rename env db h fuel b]
  | _, .not a => by simp only [Expr.rename, execE, execE_rename env db h fuel a]
  | _, .ite c a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel c, execE_rename env db h fuel a,
      execE_rename env db h fuel b]
  | _, .coalesce a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel a, execE_rename env db h fuel b]
  | _, .isNull a => by simp only [Expr.rename, execE, execE_rename env db h fuel a]
  | _, .eq a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel a, execE_rename env db h fuel b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, execE, execE_rename env db h fuel a, execE_rename env db h fuel b]
  | _, .scalar _ q => by simp only [Expr.rename, execE, exec_rename env db h fuel q]
  | _, .quant _ q e => by
    simp only [Expr.rename, execE, exec_rename env db h fuel q]
    congr 1; funext rows; congr 2; funext r
    rw [execE_rename env db (h.lift_row r) fuel e]
  | _, .opaqueOp _ _ => rfl

/-- Executing a renamed expression list under an agreeing valuation gives the same
result. -/
theorem execEs_rename (env : D.Env) (db : DB D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') (fuel : Nat) :
    {ts : Schema D} → (es : Exprs D Γ ts) →
      execEs env db v' (es.rename ρ) fuel = execEs env db v es fuel
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, execEs, execE_rename env db h fuel e, execEs_rename env db h fuel es]

/-- Executing a renamed plan under an agreeing valuation gives the same result. -/
theorem exec_rename (env : D.Env) (db : DB D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') (fuel : Nat) :
    {s : Schema D} → (p : Plan D Γ s) → exec env db v' (p.rename ρ) fuel = exec env db v p fuel
  | _, .scan _ => rfl
  | _, .values rs => execRows_rename env db h fuel rs
  | _, .filter p e => by
    simp only [Plan.rename, exec, exec_rename env db h fuel p]
    congr 1; funext rows; congr 1; funext r
    rw [execE_rename env db (h.lift_row r) fuel e]
  | _, .project p es => by
    simp only [Plan.rename, exec, exec_rename env db h fuel p]
    congr 1; funext rows; congr 1; funext r
    exact execEs_rename env db (h.lift_row r) fuel es
  | _, .distinct p => by simp only [Plan.rename, exec, exec_rename env db h fuel p]
  | _, .join .inner l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext xy
    rw [execE_rename env db (h.lift_row xy) fuel c]
  | _, .join .left l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; congr 1; funext x; congr 1; funext y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .full l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; congr 1; funext x; congr 1; funext y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .semi l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .anti l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .antiNA l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .mark l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .mark2 l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .join .single l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
    congr 1; funext ls; congr 1; funext rs; congr 1; funext x y
    rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l]
    congr 1; funext ls; congr 1
    · funext x; exact exec_rename env db (h.lift_row x) fuel r
    · funext x y; rw [execE_rename env db (h.lift_row (Row.append x y)) fuel c]
  | _, .letRel b body => by
    simp only [Plan.rename, exec, exec_rename env db h fuel b]
    congr 1; funext rows
    exact exec_rename env db (h.lift_rel rows) fuel body
  | _, .letRec all base step body => by
    simp only [Plan.rename, exec, exec_rename env db h fuel base]
    congr 1; funext b₀
    have hstep : (fun w => exec env db (.rel w v') (step.rename (ρ.lift _)) fuel) =
        (fun w => exec env db (.rel w v) step fuel) := by
      funext w; exact exec_rename env db (h.lift_rel w) fuel step
    rw [hstep]
    congr 1; funext res
    exact exec_rename env db (h.lift_rel res) fuel body
  | _, .relRef v => by simp only [Plan.rename, exec, h.rel v]
  | _, .setOp .union _ l r => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
  | _, .setOp .intersect _ l r => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
  | _, .setOp .except _ l r => by
    simp only [Plan.rename, exec, exec_rename env db h fuel l, exec_rename env db h fuel r]
  | _, .limit p _ _ _ => by simp only [Plan.rename, exec, exec_rename env db h fuel p]
  | _, .aggregate p grp _ => by
    cases grp with
    | scalar => simp only [Plan.rename, exec, exec_rename env db h fuel p]
    | keys _ => simp only [Plan.rename, exec, exec_rename env db h fuel p]
  | _, .window p _ => by simp only [Plan.rename, exec, exec_rename env db h fuel p]
  | _, .opaquePlan _ _ => rfl

/-- Executing renamed `VALUES` rows under an agreeing valuation gives the same result. -/
theorem execRows_rename (env : D.Env) (db : DB D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') (fuel : Nat) :
    {s : Schema D} → (rs : Rows D Γ s) →
      execRows env db v' (rs.rename ρ) fuel = execRows env db v rs fuel
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, execRows, execEs_rename env db h fuel es,
      execRows_rename env db h fuel rs]

end

/-- The literals of a row evaluate to the row. -/
theorem execEs_toLits (env : D.Env) (db : DB D) {Γ : Ctx D} (v : Valuation D Γ) (fuel : Nat) :
    {s : Schema D} → (r : Row D s) → execEs env db v (Row.toLits r) fuel = pure r
  | _, .nil => rfl
  | _, .cons _ r => by simp only [Row.toLits, execEs, execE, execEs_toLits env db v fuel r]; rfl

/-- The rows of `Rows.ofList rows` evaluate to `rows`. -/
theorem execRows_ofList (env : D.Env) (db : DB D) {Γ : Ctx D} (v : Valuation D Γ) (fuel : Nat)
    {s : Schema D} : (rows : List (Row D s)) →
      execRows env db v (Rows.ofList rows) fuel = pure rows
  | [] => rfl
  | r :: rows => by
    simp only [Rows.ofList, execRows, execEs_toLits, execRows_ofList env db v fuel rows]; rfl

/-- A subquery put through `Plan.hoistSub ρ` executes, on any row extending `ρ`, as
the subquery does. -/
theorem exec_hoistSub (env : D.Env) (db : DB D) {Γ : Ctx D} {s s' : Schema D}
    (ρ : Valuation D Γ) (r : Row D s) (q : Plan D (.row s :: Γ) s') (fuel : Nat) :
    exec env db (.row r ρ) (Plan.hoistSub env db ρ q fuel) fuel = exec env db (.row r ρ) q fuel := by
  unfold Plan.hoistSub
  split
  · rename_i q' hq
    have hq' : exec env db (.row r ρ) q fuel = exec env db ρ q' fuel := by
      rw [← Plan.rename_weaken_of_strengthen hq]
      exact exec_rename env db (RenAgrees.weaken ρ r) fuel q'
    split
    · rename_i rows hrows
      rw [hq', hrows]
      exact execRows_ofList env db (.row r ρ) fuel rows
    · rfl
  · rfl

mutual

/-- `Expr.hoist ρ` executes, on any row extending `ρ`, as the expression does. -/
theorem execE_hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {s : Schema D}
    (ρ : Valuation D Γ) (r : Row D s) (fuel : Nat) :
    {t : D.Ty} → (e : Expr D (.row s :: Γ) t) →
      execE env db (.row r ρ) (Expr.hoist env db ρ e fuel) fuel = execE env db (.row r ρ) e fuel
  | _, .var _ => by simp only [Expr.hoist]
  | _, .lit _ => by simp only [Expr.hoist]
  | _, .call _ es => by simp only [Expr.hoist, execE, execEs_hoist env db ρ r fuel es]
  | _, .and a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a, execE_hoist env db ρ r fuel b]
  | _, .or a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a, execE_hoist env db ρ r fuel b]
  | _, .not a => by simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a]
  | _, .ite c a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel c, execE_hoist env db ρ r fuel a,
      execE_hoist env db ρ r fuel b]
  | _, .coalesce a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a, execE_hoist env db ρ r fuel b]
  | _, .isNull a => by simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a]
  | _, .eq a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a, execE_hoist env db ρ r fuel b]
  | _, .notDistinct a b => by
    simp only [Expr.hoist, execE, execE_hoist env db ρ r fuel a, execE_hoist env db ρ r fuel b]
  | _, .scalar _ q => by simp only [Expr.hoist, execE, exec_hoistSub env db ρ r q fuel]
  | _, .quant _ q _ => by simp only [Expr.hoist, execE, exec_hoistSub env db ρ r q fuel]
  | _, .opaqueOp _ _ => by simp only [Expr.hoist, execE]

/-- `Exprs.hoist ρ` executes, on any row extending `ρ`, as the list does. -/
theorem execEs_hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {s : Schema D}
    (ρ : Valuation D Γ) (r : Row D s) (fuel : Nat) :
    {ts : Schema D} → (es : Exprs D (.row s :: Γ) ts) →
      execEs env db (.row r ρ) (Exprs.hoist env db ρ es fuel) fuel =
        execEs env db (.row r ρ) es fuel
  | _, .nil => by simp only [Exprs.hoist]
  | _, .cons e es => by
    simp only [Exprs.hoist, execEs, execE_hoist env db ρ r fuel e, execEs_hoist env db ρ r fuel es]

end

/-- Computing a plan's uncorrelated subqueries once (`Plan.hoist`) does not change
what `exec` returns. -/
theorem exec_hoist (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) (fuel : Nat) :
    {s : Schema D} → (p : Plan D Γ s) →
      exec env db ρ (Plan.hoist env db ρ p fuel) fuel = exec env db ρ p fuel
  | _, .scan _ => rfl
  | _, .values _ => rfl
  | _, .filter p e => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p, execE_hoist]
  | _, .project p es => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p, execEs_hoist]
  | _, .distinct p => by simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p]
  | _, .join .inner l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .left l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .full l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .semi l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .anti l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .antiNA l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .mark l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .mark2 l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .join .single l r c => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r,
      execE_hoist]
  | _, .depJoin _ l _ _ => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, execE_hoist]
  | _, .letRel b _ => by simp only [Plan.hoist, exec, exec_hoist env db ρ fuel b]
  | _, .letRec _ base _ _ => by simp only [Plan.hoist, exec, exec_hoist env db ρ fuel base]
  | _, .relRef _ => rfl
  | _, .setOp .union _ l r => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r]
  | _, .setOp .intersect _ l r => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r]
  | _, .setOp .except _ l r => by
    simp only [Plan.hoist, exec, exec_hoist env db ρ fuel l, exec_hoist env db ρ fuel r]
  | _, .limit p _ _ _ => by simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p]
  | _, .aggregate p grp _ => by
    cases grp with
    | scalar => simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p]
    | keys _ => simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p]
  | _, .window p _ => by simp only [Plan.hoist, exec, exec_hoist env db ρ fuel p]
  | _, .opaquePlan _ _ => by simp only [Plan.hoist, exec]

end Sqlemma
