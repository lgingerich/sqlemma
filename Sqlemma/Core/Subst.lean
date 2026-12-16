module

public import Sqlemma.Core.Plan

/-!
# Renaming, substitution and strengthening

`Ren` and `PRen` (`Core/Ctx.lean`) act on the whole mutual family; `Sub` maps
variables to expressions (`SPEC.md` §4.1). Each operation comes with its identity
and composition laws, proved once per constructor so that a new constructor adds
one case to each.

These definitions sit after the syntax rather than in `Core/Ctx.lean`, because
renaming and substitution are functions on `Expr` and `Plan`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Turn a column selection of the current row frame into a list of variable
expressions, for schema-restoring `project` nodes (`SPEC.md` §8.1). -/
def Exprs.ofCols {Γ : Ctx D} {s : Schema D} :
    {ts : Schema D} → Cols s ts → Exprs D (.row s :: Γ) ts
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (.var (.here c)) (ofCols cs)

/-- Convert a column selection `cols : Cols s ks` into an expression list of
type `Exprs D (.row s :: Γ) (ks ++ [])` without any type cast (`SPEC.md` §4.3). -/
def Cols.toExprsNil {Γ : Ctx D} {s : Schema D} :
    {ks : Schema D} → Cols s ks → Exprs D (.row s :: Γ) (ks ++ [])
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (.var (.here c)) cs.toExprsNil

/-- Read a list of expressions as a column selection of the current row frame:
`some cs` exactly when every expression is a column of the head frame, and then
`Exprs.ofCols cs` is the list (`Exprs.ofCols_of_asCols`). -/
def Exprs.asCols {Γ : Ctx D} {s : Schema D} :
    {ts : Schema D} → Exprs D (.row s :: Γ) ts → Option (Cols s ts)
  | _, .nil => some .nil
  | _, .cons (.var (.here c)) es => (asCols es).map (.cons c)
  | _, .cons _ _ => none

/-- `Exprs.asCols` reads back the column list `Exprs.ofCols` writes. -/
theorem Exprs.ofCols_of_asCols {Γ : Ctx D} {s : Schema D} : {ts : Schema D} →
    (es : Exprs D (.row s :: Γ) ts) → {cs : Cols s ts} → es.asCols = some cs →
    Exprs.ofCols cs = es
  | _, .nil, _, h => by
    simp only [Exprs.asCols, Option.some.injEq] at h
    subst h
    rfl
  | _, .cons e es, _, h => by
    cases e with
    | var v =>
      cases v with
      | here c =>
        simp only [Exprs.asCols, Option.map_eq_some_iff] at h
        obtain ⟨cs', hcs', rfl⟩ := h
        simp only [Exprs.ofCols, Exprs.ofCols_of_asCols es hcs']
      | there _ => cases h
    | _ => cases h

/-! ## Renaming -/

mutual

/-- Rename the variables of an expression. -/
def Expr.rename {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') : {t : D.Ty} → Expr D Γ t → Expr D Γ' t
  | _, .var v => .var (ρ.var v)
  | _, .lit c => .lit c
  | _, .call f es => .call f (es.rename ρ)
  | _, .and a b => .and (a.rename ρ) (b.rename ρ)
  | _, .or a b => .or (a.rename ρ) (b.rename ρ)
  | _, .not a => .not (a.rename ρ)
  | _, .ite c a b => .ite (c.rename ρ) (a.rename ρ) (b.rename ρ)
  | _, .coalesce a b => .coalesce (a.rename ρ) (b.rename ρ)
  | _, .isNull a => .isNull (a.rename ρ)
  | _, .eq a b => .eq (a.rename ρ) (b.rename ρ)
  | _, .notDistinct a b => .notDistinct (a.rename ρ) (b.rename ρ)
  | _, .scalar m q => .scalar m (q.rename ρ)
  | _, .quant k q e => .quant k (q.rename ρ) (e.rename (ρ.lift _))
  | _, .opaqueOp op es => .opaqueOp op (es.rename ρ)

/-- Rename the variables of a list of expressions. -/
def Exprs.rename {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') : {ts : Schema D} → Exprs D Γ ts → Exprs D Γ' ts
  | _, .nil => .nil
  | _, .cons e es => .cons (e.rename ρ) (es.rename ρ)

/-- Rename the free variables of a plan; binders are crossed with `Ren.lift`. -/
def Plan.rename {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') : {s : Schema D} → Plan D Γ s → Plan D Γ' s
  | _, .scan t => .scan t
  | _, .values rs => .values (rs.rename ρ)
  | _, .filter p e => .filter (p.rename ρ) (e.rename (ρ.lift _))
  | _, .project p es => .project (p.rename ρ) (es.rename (ρ.lift _))
  | _, .distinct p => .distinct (p.rename ρ)
  | _, .join k l r c => .join k (l.rename ρ) (r.rename ρ) (c.rename (ρ.lift _))
  | _, .setOp o all l r => .setOp o all (l.rename ρ) (r.rename ρ)
  | _, .limit p ks f off => .limit (p.rename ρ) ks f off
  | _, .aggregate p g aggs => .aggregate (p.rename ρ) g aggs
  | _, .window p calls => .window (p.rename ρ) calls
  | _, .depJoin k l r c => .depJoin k (l.rename ρ) (r.rename (ρ.lift _)) (c.rename (ρ.lift _))
  | _, .letRel b body => .letRel (b.rename ρ) (body.rename (ρ.lift _))
  | _, .letRec all base step body =>
    .letRec all (base.rename ρ) (step.rename (ρ.lift _)) (body.rename (ρ.lift _))
  | _, .relRef v => .relRef (ρ.rel v)
  | _, .opaquePlan op ps => .opaquePlan op (ps.rename ρ)

/-- Rename the free variables of a list of plans. -/
def Plans.rename {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') :
    {ss : List (Schema D)} → Plans D Γ ss → Plans D Γ' ss
  | _, .nil => .nil
  | _, .cons p ps => .cons (p.rename ρ) (ps.rename ρ)

/-- Rename the variables of the rows of a `values` plan. -/
def Rows.rename {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') : {s : Schema D} → Rows D Γ s → Rows D Γ' s
  | _, .nil => .nil
  | _, .cons es rs => .cons (es.rename ρ) (rs.rename ρ)

end

mutual

/-- Renaming by the identity changes nothing. -/
theorem Expr.rename_id {Γ : Ctx D} : {t : D.Ty} → (e : Expr D Γ t) → e.rename (Ren.id Γ) = e
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, Exprs.rename_id es]
  | _, .and a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | _, .or a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | _, .not a => by simp only [Expr.rename, Expr.rename_id a]
  | _, .ite c a b => by
    simp only [Expr.rename, Expr.rename_id c, Expr.rename_id a, Expr.rename_id b]
  | _, .coalesce a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | _, .isNull a => by simp only [Expr.rename, Expr.rename_id a]
  | _, .eq a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | _, .notDistinct a b => by simp only [Expr.rename, Expr.rename_id a, Expr.rename_id b]
  | _, .scalar _ q => by simp only [Expr.rename, Plan.rename_id q]
  | _, .quant _ q e => by simp only [Expr.rename, Plan.rename_id q, Ren.lift_id, Expr.rename_id e]
  | _, .opaqueOp _ es => by simp only [Expr.rename, Exprs.rename_id es]

/-- Renaming by the identity changes nothing. -/
theorem Exprs.rename_id {Γ : Ctx D} : {ts : Schema D} → (es : Exprs D Γ ts) →
    es.rename (Ren.id Γ) = es
  | _, .nil => rfl
  | _, .cons e es => by simp only [Exprs.rename, Expr.rename_id e, Exprs.rename_id es]

/-- Renaming by the identity changes nothing. -/
theorem Plan.rename_id {Γ : Ctx D} : {s : Schema D} → (p : Plan D Γ s) →
    p.rename (Ren.id Γ) = p
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.rename, Rows.rename_id rs]
  | _, .filter p e => by simp only [Plan.rename, Plan.rename_id p, Ren.lift_id, Expr.rename_id e]
  | _, .project p es => by
    simp only [Plan.rename, Plan.rename_id p, Ren.lift_id, Exprs.rename_id es]
  | _, .distinct p => by simp only [Plan.rename, Plan.rename_id p]
  | _, .join _ l r c => by
    simp only [Plan.rename, Plan.rename_id l, Plan.rename_id r, Ren.lift_id, Expr.rename_id c]
  | _, .setOp _ _ l r => by simp only [Plan.rename, Plan.rename_id l, Plan.rename_id r]
  | _, .limit p _ _ _ => by simp only [Plan.rename, Plan.rename_id p]
  | _, .aggregate p _ _ => by simp only [Plan.rename, Plan.rename_id p]
  | _, .window p _ => by simp only [Plan.rename, Plan.rename_id p]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, Plan.rename_id l, Ren.lift_id, Plan.rename_id r, Expr.rename_id c]
  | _, .letRel b body => by
    simp only [Plan.rename, Plan.rename_id b, Ren.lift_id, Plan.rename_id body]
  | _, .letRec _ base step body => by
    simp only [Plan.rename, Plan.rename_id base, Ren.lift_id, Plan.rename_id step,
      Plan.rename_id body]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.rename, Plans.rename_id ps]

/-- Renaming by the identity changes nothing. -/
theorem Plans.rename_id {Γ : Ctx D} : {ss : List (Schema D)} → (ps : Plans D Γ ss) →
    ps.rename (Ren.id Γ) = ps
  | _, .nil => rfl
  | _, .cons p ps => by simp only [Plans.rename, Plan.rename_id p, Plans.rename_id ps]

/-- Renaming by the identity changes nothing. -/
theorem Rows.rename_id {Γ : Ctx D} : {s : Schema D} → (rs : Rows D Γ s) →
    rs.rename (Ren.id Γ) = rs
  | _, .nil => rfl
  | _, .cons es rs => by simp only [Rows.rename, Exprs.rename_id es, Rows.rename_id rs]

end

mutual

/-- Renaming twice is renaming by the composite. -/
theorem Expr.rename_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ₂ : Ren Γ₂ Γ₃} {ρ₁ : Ren Γ₁ Γ₂} :
    {t : D.Ty} → (e : Expr D Γ₁ t) → (e.rename ρ₁).rename ρ₂ = e.rename (ρ₂.comp ρ₁)
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, Exprs.rename_comp es]
  | _, .and a b => by simp only [Expr.rename, Expr.rename_comp a, Expr.rename_comp b]
  | _, .or a b => by simp only [Expr.rename, Expr.rename_comp a, Expr.rename_comp b]
  | _, .not a => by simp only [Expr.rename, Expr.rename_comp a]
  | _, .ite c a b => by
    simp only [Expr.rename, Expr.rename_comp c, Expr.rename_comp a, Expr.rename_comp b]
  | _, .coalesce a b => by simp only [Expr.rename, Expr.rename_comp a, Expr.rename_comp b]
  | _, .isNull a => by simp only [Expr.rename, Expr.rename_comp a]
  | _, .eq a b => by simp only [Expr.rename, Expr.rename_comp a, Expr.rename_comp b]
  | _, .notDistinct a b => by simp only [Expr.rename, Expr.rename_comp a, Expr.rename_comp b]
  | _, .scalar _ q => by simp only [Expr.rename, Plan.rename_comp q]
  | _, .quant _ q e => by
    simp only [Expr.rename, Plan.rename_comp q, Expr.rename_comp e, Ren.lift_comp]
  | _, .opaqueOp _ es => by simp only [Expr.rename, Exprs.rename_comp es]

/-- Renaming twice is renaming by the composite. -/
theorem Exprs.rename_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ₂ : Ren Γ₂ Γ₃} {ρ₁ : Ren Γ₁ Γ₂} :
    {ts : Schema D} → (es : Exprs D Γ₁ ts) → (es.rename ρ₁).rename ρ₂ = es.rename (ρ₂.comp ρ₁)
  | _, .nil => rfl
  | _, .cons e es => by simp only [Exprs.rename, Expr.rename_comp e, Exprs.rename_comp es]

/-- Renaming twice is renaming by the composite. -/
theorem Plan.rename_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ₂ : Ren Γ₂ Γ₃} {ρ₁ : Ren Γ₁ Γ₂} :
    {s : Schema D} → (p : Plan D Γ₁ s) → (p.rename ρ₁).rename ρ₂ = p.rename (ρ₂.comp ρ₁)
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.rename, Rows.rename_comp rs]
  | _, .filter p e => by
    simp only [Plan.rename, Plan.rename_comp p, Expr.rename_comp e, Ren.lift_comp]
  | _, .project p es => by
    simp only [Plan.rename, Plan.rename_comp p, Exprs.rename_comp es, Ren.lift_comp]
  | _, .distinct p => by simp only [Plan.rename, Plan.rename_comp p]
  | _, .join _ l r c => by
    simp only [Plan.rename, Plan.rename_comp l, Plan.rename_comp r, Expr.rename_comp c,
      Ren.lift_comp]
  | _, .setOp _ _ l r => by simp only [Plan.rename, Plan.rename_comp l, Plan.rename_comp r]
  | _, .limit p _ _ _ => by simp only [Plan.rename, Plan.rename_comp p]
  | _, .aggregate p _ _ => by simp only [Plan.rename, Plan.rename_comp p]
  | _, .window p _ => by simp only [Plan.rename, Plan.rename_comp p]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, Plan.rename_comp l, Plan.rename_comp r, Expr.rename_comp c,
      Ren.lift_comp]
  | _, .letRel b body => by
    simp only [Plan.rename, Plan.rename_comp b, Plan.rename_comp body, Ren.lift_comp]
  | _, .letRec _ base step body => by
    simp only [Plan.rename, Plan.rename_comp base, Plan.rename_comp step, Plan.rename_comp body,
      Ren.lift_comp]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.rename, Plans.rename_comp ps]

/-- Renaming twice is renaming by the composite. -/
theorem Plans.rename_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ₂ : Ren Γ₂ Γ₃} {ρ₁ : Ren Γ₁ Γ₂} :
    {ss : List (Schema D)} → (ps : Plans D Γ₁ ss) → (ps.rename ρ₁).rename ρ₂ = ps.rename (ρ₂.comp ρ₁)
  | _, .nil => rfl
  | _, .cons p ps => by simp only [Plans.rename, Plan.rename_comp p, Plans.rename_comp ps]

/-- Renaming twice is renaming by the composite. -/
theorem Rows.rename_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ₂ : Ren Γ₂ Γ₃} {ρ₁ : Ren Γ₁ Γ₂} :
    {s : Schema D} → (rs : Rows D Γ₁ s) → (rs.rename ρ₁).rename ρ₂ = rs.rename (ρ₂.comp ρ₁)
  | _, .nil => rfl
  | _, .cons es rs => by simp only [Rows.rename, Exprs.rename_comp es, Rows.rename_comp rs]

end

/-! ## Substitution -/

/-- A substitution from `Γ` to `Γ'`: each variable of `Γ` to an expression in `Γ'`
of the same type, and each relation variable to a relation variable. -/
@[ext]
structure Sub (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Expr D Γ' t
  rel : {s : Schema D} → RelVar Γ s → RelVar Γ' s

namespace Sub

/-- The identity substitution. -/
def id (Γ : Ctx D) : Sub Γ Γ where
  var v := .var v
  rel r := r

/-- The variable part of `lift`. -/
def liftVar {Γ Γ' : Ctx D} (σ : Sub Γ Γ') :
    {b : Binding D} → {t : D.Ty} → Var (b :: Γ) t → Expr D (b :: Γ') t
  | _, _, .here c => .var (.here c)
  | b, _, .there v => (σ.var v).rename (Ren.weaken Γ' b)

/-- The relation-variable part of `lift`. -/
def liftRel {Γ Γ' : Ctx D} (σ : Sub Γ Γ') :
    {b : Binding D} → {s : Schema D} → RelVar (b :: Γ) s → RelVar (b :: Γ') s
  | _, _, .here => .here
  | _, _, .there r => .there (σ.rel r)

/-- Extend a substitution under a binder: the new innermost binding maps to
itself, and the images of the other variables are weakened past it. -/
def lift {Γ Γ' : Ctx D} (σ : Sub Γ Γ') (b : Binding D) : Sub (b :: Γ) (b :: Γ') where
  var v := σ.liftVar v
  rel r := σ.liftRel r

/-- A renaming followed by a substitution. -/
def compRen {Γ₁ Γ₂ Γ₃ : Ctx D} (σ : Sub Γ₂ Γ₃) (ρ : Ren Γ₁ Γ₂) : Sub Γ₁ Γ₃ where
  var v := σ.var (ρ.var v)
  rel r := σ.rel (ρ.rel r)

/-- A substitution followed by a renaming. -/
def renComp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ : Ren Γ₂ Γ₃) (σ : Sub Γ₁ Γ₂) : Sub Γ₁ Γ₃ where
  var v := (σ.var v).rename ρ
  rel r := ρ.rel (σ.rel r)

theorem lift_id (Γ : Ctx D) (b : Binding D) : (Sub.id Γ).lift b = Sub.id (b :: Γ) := by
  ext t v <;> cases v <;> rfl

theorem lift_compRen {Γ₁ Γ₂ Γ₃ : Ctx D} (σ : Sub Γ₂ Γ₃) (ρ : Ren Γ₁ Γ₂) (b : Binding D) :
    (σ.compRen ρ).lift b = (σ.lift b).compRen (ρ.lift b) := by
  ext t v <;> cases v <;> rfl

theorem lift_renComp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ : Ren Γ₂ Γ₃) (σ : Sub Γ₁ Γ₂) (b : Binding D) :
    (σ.renComp ρ).lift b = (σ.lift b).renComp (ρ.lift b) := by
  ext t v <;> cases v
  · rfl
  · simp only [lift, liftVar, renComp, Expr.rename_comp, Ren.weaken_comp]
  · rfl
  · rfl

end Sub

mutual

/-- Substitute expressions for the variables of an expression. -/
def Expr.subst {Γ Γ' : Ctx D} (σ : Sub Γ Γ') : {t : D.Ty} → Expr D Γ t → Expr D Γ' t
  | _, .var v => σ.var v
  | _, .lit c => .lit c
  | _, .call f es => .call f (es.subst σ)
  | _, .and a b => .and (a.subst σ) (b.subst σ)
  | _, .or a b => .or (a.subst σ) (b.subst σ)
  | _, .not a => .not (a.subst σ)
  | _, .ite c a b => .ite (c.subst σ) (a.subst σ) (b.subst σ)
  | _, .coalesce a b => .coalesce (a.subst σ) (b.subst σ)
  | _, .isNull a => .isNull (a.subst σ)
  | _, .eq a b => .eq (a.subst σ) (b.subst σ)
  | _, .notDistinct a b => .notDistinct (a.subst σ) (b.subst σ)
  | _, .scalar m q => .scalar m (q.subst σ)
  | _, .quant k q e => .quant k (q.subst σ) (e.subst (σ.lift _))
  | _, .opaqueOp op es => .opaqueOp op (es.subst σ)

/-- Substitute expressions for the variables of a list of expressions. -/
def Exprs.subst {Γ Γ' : Ctx D} (σ : Sub Γ Γ') : {ts : Schema D} → Exprs D Γ ts → Exprs D Γ' ts
  | _, .nil => .nil
  | _, .cons e es => .cons (e.subst σ) (es.subst σ)

/-- Substitute expressions for the free variables of a plan; binders are crossed
with `Sub.lift`. -/
def Plan.subst {Γ Γ' : Ctx D} (σ : Sub Γ Γ') : {s : Schema D} → Plan D Γ s → Plan D Γ' s
  | _, .scan t => .scan t
  | _, .values rs => .values (rs.subst σ)
  | _, .filter p e => .filter (p.subst σ) (e.subst (σ.lift _))
  | _, .project p es => .project (p.subst σ) (es.subst (σ.lift _))
  | _, .distinct p => .distinct (p.subst σ)
  | _, .join k l r c => .join k (l.subst σ) (r.subst σ) (c.subst (σ.lift _))
  | _, .setOp o all l r => .setOp o all (l.subst σ) (r.subst σ)
  | _, .limit p ks f off => .limit (p.subst σ) ks f off
  | _, .aggregate p g aggs => .aggregate (p.subst σ) g aggs
  | _, .window p calls => .window (p.subst σ) calls
  | _, .depJoin k l r c => .depJoin k (l.subst σ) (r.subst (σ.lift _)) (c.subst (σ.lift _))
  | _, .letRel b body => .letRel (b.subst σ) (body.subst (σ.lift _))
  | _, .letRec all base step body =>
    .letRec all (base.subst σ) (step.subst (σ.lift _)) (body.subst (σ.lift _))
  | _, .relRef v => .relRef (σ.rel v)
  | _, .opaquePlan op ps => .opaquePlan op (ps.subst σ)

/-- Substitute expressions for the free variables of a list of plans. -/
def Plans.subst {Γ Γ' : Ctx D} (σ : Sub Γ Γ') :
    {ss : List (Schema D)} → Plans D Γ ss → Plans D Γ' ss
  | _, .nil => .nil
  | _, .cons p ps => .cons (p.subst σ) (ps.subst σ)

/-- Substitute expressions for the variables of the rows of a `values` plan. -/
def Rows.subst {Γ Γ' : Ctx D} (σ : Sub Γ Γ') : {s : Schema D} → Rows D Γ s → Rows D Γ' s
  | _, .nil => .nil
  | _, .cons es rs => .cons (es.subst σ) (rs.subst σ)

end

mutual

/-- Substituting by the identity changes nothing. -/
theorem Expr.subst_id {Γ : Ctx D} : {t : D.Ty} → (e : Expr D Γ t) → e.subst (Sub.id Γ) = e
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.subst, Exprs.subst_id es]
  | _, .and a b => by simp only [Expr.subst, Expr.subst_id a, Expr.subst_id b]
  | _, .or a b => by simp only [Expr.subst, Expr.subst_id a, Expr.subst_id b]
  | _, .not a => by simp only [Expr.subst, Expr.subst_id a]
  | _, .ite c a b => by simp only [Expr.subst, Expr.subst_id c, Expr.subst_id a, Expr.subst_id b]
  | _, .coalesce a b => by simp only [Expr.subst, Expr.subst_id a, Expr.subst_id b]
  | _, .isNull a => by simp only [Expr.subst, Expr.subst_id a]
  | _, .eq a b => by simp only [Expr.subst, Expr.subst_id a, Expr.subst_id b]
  | _, .notDistinct a b => by simp only [Expr.subst, Expr.subst_id a, Expr.subst_id b]
  | _, .scalar _ q => by simp only [Expr.subst, Plan.subst_id q]
  | _, .quant _ q e => by simp only [Expr.subst, Plan.subst_id q, Sub.lift_id, Expr.subst_id e]
  | _, .opaqueOp _ es => by simp only [Expr.subst, Exprs.subst_id es]

/-- Substituting by the identity changes nothing. -/
theorem Exprs.subst_id {Γ : Ctx D} : {ts : Schema D} → (es : Exprs D Γ ts) →
    es.subst (Sub.id Γ) = es
  | _, .nil => rfl
  | _, .cons e es => by simp only [Exprs.subst, Expr.subst_id e, Exprs.subst_id es]

/-- Substituting by the identity changes nothing. -/
theorem Plan.subst_id {Γ : Ctx D} : {s : Schema D} → (p : Plan D Γ s) → p.subst (Sub.id Γ) = p
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.subst, Rows.subst_id rs]
  | _, .filter p e => by simp only [Plan.subst, Plan.subst_id p, Sub.lift_id, Expr.subst_id e]
  | _, .project p es => by
    simp only [Plan.subst, Plan.subst_id p, Sub.lift_id, Exprs.subst_id es]
  | _, .distinct p => by simp only [Plan.subst, Plan.subst_id p]
  | _, .join _ l r c => by
    simp only [Plan.subst, Plan.subst_id l, Plan.subst_id r, Sub.lift_id, Expr.subst_id c]
  | _, .setOp _ _ l r => by simp only [Plan.subst, Plan.subst_id l, Plan.subst_id r]
  | _, .limit p _ _ _ => by simp only [Plan.subst, Plan.subst_id p]
  | _, .aggregate p _ _ => by simp only [Plan.subst, Plan.subst_id p]
  | _, .window p _ => by simp only [Plan.subst, Plan.subst_id p]
  | _, .depJoin _ l r c => by
    simp only [Plan.subst, Plan.subst_id l, Sub.lift_id, Plan.subst_id r, Expr.subst_id c]
  | _, .letRel b body => by
    simp only [Plan.subst, Plan.subst_id b, Sub.lift_id, Plan.subst_id body]
  | _, .letRec _ base step body => by
    simp only [Plan.subst, Plan.subst_id base, Sub.lift_id, Plan.subst_id step, Plan.subst_id body]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.subst, Plans.subst_id ps]

/-- Substituting by the identity changes nothing. -/
theorem Plans.subst_id {Γ : Ctx D} : {ss : List (Schema D)} → (ps : Plans D Γ ss) →
    ps.subst (Sub.id Γ) = ps
  | _, .nil => rfl
  | _, .cons p ps => by simp only [Plans.subst, Plan.subst_id p, Plans.subst_id ps]

/-- Substituting by the identity changes nothing. -/
theorem Rows.subst_id {Γ : Ctx D} : {s : Schema D} → (rs : Rows D Γ s) →
    rs.subst (Sub.id Γ) = rs
  | _, .nil => rfl
  | _, .cons es rs => by simp only [Rows.subst, Exprs.subst_id es, Rows.subst_id rs]

end

mutual

/-- A renaming followed by a substitution is one substitution. -/
theorem Expr.subst_rename {Γ₁ Γ₂ Γ₃ : Ctx D} {σ : Sub Γ₂ Γ₃} {ρ : Ren Γ₁ Γ₂} :
    {t : D.Ty} → (e : Expr D Γ₁ t) → (e.rename ρ).subst σ = e.subst (σ.compRen ρ)
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, Expr.subst, Exprs.subst_rename es]
  | _, .and a b => by simp only [Expr.rename, Expr.subst, Expr.subst_rename a, Expr.subst_rename b]
  | _, .or a b => by simp only [Expr.rename, Expr.subst, Expr.subst_rename a, Expr.subst_rename b]
  | _, .not a => by simp only [Expr.rename, Expr.subst, Expr.subst_rename a]
  | _, .ite c a b => by
    simp only [Expr.rename, Expr.subst, Expr.subst_rename c, Expr.subst_rename a,
      Expr.subst_rename b]
  | _, .coalesce a b => by
    simp only [Expr.rename, Expr.subst, Expr.subst_rename a, Expr.subst_rename b]
  | _, .isNull a => by simp only [Expr.rename, Expr.subst, Expr.subst_rename a]
  | _, .eq a b => by simp only [Expr.rename, Expr.subst, Expr.subst_rename a, Expr.subst_rename b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, Expr.subst, Expr.subst_rename a, Expr.subst_rename b]
  | _, .scalar _ q => by simp only [Expr.rename, Expr.subst, Plan.subst_rename q]
  | _, .quant _ q e => by
    simp only [Expr.rename, Expr.subst, Plan.subst_rename q, Expr.subst_rename e,
      Sub.lift_compRen]
  | _, .opaqueOp _ es => by simp only [Expr.rename, Expr.subst, Exprs.subst_rename es]

/-- A renaming followed by a substitution is one substitution. -/
theorem Exprs.subst_rename {Γ₁ Γ₂ Γ₃ : Ctx D} {σ : Sub Γ₂ Γ₃} {ρ : Ren Γ₁ Γ₂} :
    {ts : Schema D} → (es : Exprs D Γ₁ ts) → (es.rename ρ).subst σ = es.subst (σ.compRen ρ)
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, Exprs.subst, Expr.subst_rename e, Exprs.subst_rename es]

/-- A renaming followed by a substitution is one substitution. -/
theorem Plan.subst_rename {Γ₁ Γ₂ Γ₃ : Ctx D} {σ : Sub Γ₂ Γ₃} {ρ : Ren Γ₁ Γ₂} :
    {s : Schema D} → (p : Plan D Γ₁ s) → (p.rename ρ).subst σ = p.subst (σ.compRen ρ)
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.rename, Plan.subst, Rows.subst_rename rs]
  | _, .filter p e => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename p, Expr.subst_rename e,
      Sub.lift_compRen]
  | _, .project p es => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename p, Exprs.subst_rename es,
      Sub.lift_compRen]
  | _, .distinct p => by simp only [Plan.rename, Plan.subst, Plan.subst_rename p]
  | _, .join _ l r c => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename l, Plan.subst_rename r,
      Expr.subst_rename c, Sub.lift_compRen]
  | _, .setOp _ _ l r => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename l, Plan.subst_rename r]
  | _, .limit p _ _ _ => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename p]
  | _, .aggregate p _ _ => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename p]
  | _, .window p _ => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename p]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename l, Plan.subst_rename r,
      Expr.subst_rename c, Sub.lift_compRen]
  | _, .letRel b body => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename b, Plan.subst_rename body,
      Sub.lift_compRen]
  | _, .letRec _ base step body => by
    simp only [Plan.rename, Plan.subst, Plan.subst_rename base, Plan.subst_rename step,
      Plan.subst_rename body, Sub.lift_compRen]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.rename, Plan.subst, Plans.subst_rename ps]

/-- A renaming followed by a substitution is one substitution. -/
theorem Plans.subst_rename {Γ₁ Γ₂ Γ₃ : Ctx D} {σ : Sub Γ₂ Γ₃} {ρ : Ren Γ₁ Γ₂} :
    {ss : List (Schema D)} → (ps : Plans D Γ₁ ss) →
    (ps.rename ρ).subst σ = ps.subst (σ.compRen ρ)
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.rename, Plans.subst, Plan.subst_rename p, Plans.subst_rename ps]

/-- A renaming followed by a substitution is one substitution. -/
theorem Rows.subst_rename {Γ₁ Γ₂ Γ₃ : Ctx D} {σ : Sub Γ₂ Γ₃} {ρ : Ren Γ₁ Γ₂} :
    {s : Schema D} → (rs : Rows D Γ₁ s) → (rs.rename ρ).subst σ = rs.subst (σ.compRen ρ)
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, Rows.subst, Exprs.subst_rename es, Rows.subst_rename rs]

end

mutual

/-- A substitution followed by a renaming is one substitution. -/
theorem Expr.rename_subst {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ : Ren Γ₂ Γ₃} {σ : Sub Γ₁ Γ₂} :
    {t : D.Ty} → (e : Expr D Γ₁ t) → (e.subst σ).rename ρ = e.subst (σ.renComp ρ)
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, Expr.subst, Exprs.rename_subst es]
  | _, .and a b => by simp only [Expr.rename, Expr.subst, Expr.rename_subst a, Expr.rename_subst b]
  | _, .or a b => by simp only [Expr.rename, Expr.subst, Expr.rename_subst a, Expr.rename_subst b]
  | _, .not a => by simp only [Expr.rename, Expr.subst, Expr.rename_subst a]
  | _, .ite c a b => by
    simp only [Expr.rename, Expr.subst, Expr.rename_subst c, Expr.rename_subst a,
      Expr.rename_subst b]
  | _, .coalesce a b => by
    simp only [Expr.rename, Expr.subst, Expr.rename_subst a, Expr.rename_subst b]
  | _, .isNull a => by simp only [Expr.rename, Expr.subst, Expr.rename_subst a]
  | _, .eq a b => by simp only [Expr.rename, Expr.subst, Expr.rename_subst a, Expr.rename_subst b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, Expr.subst, Expr.rename_subst a, Expr.rename_subst b]
  | _, .scalar _ q => by simp only [Expr.rename, Expr.subst, Plan.rename_subst q]
  | _, .quant _ q e => by
    simp only [Expr.rename, Expr.subst, Plan.rename_subst q, Expr.rename_subst e,
      Sub.lift_renComp]
  | _, .opaqueOp _ es => by simp only [Expr.rename, Expr.subst, Exprs.rename_subst es]

/-- A substitution followed by a renaming is one substitution. -/
theorem Exprs.rename_subst {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ : Ren Γ₂ Γ₃} {σ : Sub Γ₁ Γ₂} :
    {ts : Schema D} → (es : Exprs D Γ₁ ts) → (es.subst σ).rename ρ = es.subst (σ.renComp ρ)
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, Exprs.subst, Expr.rename_subst e, Exprs.rename_subst es]

/-- A substitution followed by a renaming is one substitution. -/
theorem Plan.rename_subst {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ : Ren Γ₂ Γ₃} {σ : Sub Γ₁ Γ₂} :
    {s : Schema D} → (p : Plan D Γ₁ s) → (p.subst σ).rename ρ = p.subst (σ.renComp ρ)
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.rename, Plan.subst, Rows.rename_subst rs]
  | _, .filter p e => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst p, Expr.rename_subst e,
      Sub.lift_renComp]
  | _, .project p es => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst p, Exprs.rename_subst es,
      Sub.lift_renComp]
  | _, .distinct p => by simp only [Plan.rename, Plan.subst, Plan.rename_subst p]
  | _, .join _ l r c => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst l, Plan.rename_subst r,
      Expr.rename_subst c, Sub.lift_renComp]
  | _, .setOp _ _ l r => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst l, Plan.rename_subst r]
  | _, .limit p _ _ _ => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst p]
  | _, .aggregate p _ _ => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst p]
  | _, .window p _ => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst p]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst l, Plan.rename_subst r,
      Expr.rename_subst c, Sub.lift_renComp]
  | _, .letRel b body => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst b, Plan.rename_subst body,
      Sub.lift_renComp]
  | _, .letRec _ base step body => by
    simp only [Plan.rename, Plan.subst, Plan.rename_subst base, Plan.rename_subst step,
      Plan.rename_subst body, Sub.lift_renComp]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.rename, Plan.subst, Plans.rename_subst ps]

/-- A substitution followed by a renaming is one substitution. -/
theorem Plans.rename_subst {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ : Ren Γ₂ Γ₃} {σ : Sub Γ₁ Γ₂} :
    {ss : List (Schema D)} → (ps : Plans D Γ₁ ss) →
    (ps.subst σ).rename ρ = ps.subst (σ.renComp ρ)
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.rename, Plans.subst, Plan.rename_subst p, Plans.rename_subst ps]

/-- A substitution followed by a renaming is one substitution. -/
theorem Rows.rename_subst {Γ₁ Γ₂ Γ₃ : Ctx D} {ρ : Ren Γ₂ Γ₃} {σ : Sub Γ₁ Γ₂} :
    {s : Schema D} → (rs : Rows D Γ₁ s) → (rs.subst σ).rename ρ = rs.subst (σ.renComp ρ)
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, Rows.subst, Exprs.rename_subst es, Rows.rename_subst rs]

end

/-- Composition of substitutions: first `σ₁`, then `σ₂`. -/
def Sub.comp {Γ₁ Γ₂ Γ₃ : Ctx D} (σ₂ : Sub Γ₂ Γ₃) (σ₁ : Sub Γ₁ Γ₂) : Sub Γ₁ Γ₃ where
  var v := (σ₁.var v).subst σ₂
  rel r := σ₂.rel (σ₁.rel r)

theorem Sub.lift_comp {Γ₁ Γ₂ Γ₃ : Ctx D} (σ₂ : Sub Γ₂ Γ₃) (σ₁ : Sub Γ₁ Γ₂) (b : Binding D) :
    (σ₂.comp σ₁).lift b = (σ₂.lift b).comp (σ₁.lift b) := by
  have hw : σ₂.renComp (Ren.weaken Γ₃ b) = (σ₂.lift b).compRen (Ren.weaken Γ₂ b) := rfl
  ext t v <;> cases v
  · rfl
  · simp only [lift, liftVar, comp, Expr.rename_subst, Expr.subst_rename, hw]
  · rfl
  · rfl

mutual

/-- Substituting twice is substituting by the composite. -/
theorem Expr.subst_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {σ₂ : Sub Γ₂ Γ₃} {σ₁ : Sub Γ₁ Γ₂} :
    {t : D.Ty} → (e : Expr D Γ₁ t) → (e.subst σ₁).subst σ₂ = e.subst (σ₂.comp σ₁)
  | _, .var _ | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.subst, Exprs.subst_comp es]
  | _, .and a b => by simp only [Expr.subst, Expr.subst_comp a, Expr.subst_comp b]
  | _, .or a b => by simp only [Expr.subst, Expr.subst_comp a, Expr.subst_comp b]
  | _, .not a => by simp only [Expr.subst, Expr.subst_comp a]
  | _, .ite c a b => by
    simp only [Expr.subst, Expr.subst_comp c, Expr.subst_comp a, Expr.subst_comp b]
  | _, .coalesce a b => by simp only [Expr.subst, Expr.subst_comp a, Expr.subst_comp b]
  | _, .isNull a => by simp only [Expr.subst, Expr.subst_comp a]
  | _, .eq a b => by simp only [Expr.subst, Expr.subst_comp a, Expr.subst_comp b]
  | _, .notDistinct a b => by simp only [Expr.subst, Expr.subst_comp a, Expr.subst_comp b]
  | _, .scalar _ q => by simp only [Expr.subst, Plan.subst_comp q]
  | _, .quant _ q e => by
    simp only [Expr.subst, Plan.subst_comp q, Expr.subst_comp e, Sub.lift_comp]
  | _, .opaqueOp _ es => by simp only [Expr.subst, Exprs.subst_comp es]

/-- Substituting twice is substituting by the composite. -/
theorem Exprs.subst_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {σ₂ : Sub Γ₂ Γ₃} {σ₁ : Sub Γ₁ Γ₂} :
    {ts : Schema D} → (es : Exprs D Γ₁ ts) → (es.subst σ₁).subst σ₂ = es.subst (σ₂.comp σ₁)
  | _, .nil => rfl
  | _, .cons e es => by simp only [Exprs.subst, Expr.subst_comp e, Exprs.subst_comp es]

/-- Substituting twice is substituting by the composite. -/
theorem Plan.subst_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {σ₂ : Sub Γ₂ Γ₃} {σ₁ : Sub Γ₁ Γ₂} :
    {s : Schema D} → (p : Plan D Γ₁ s) → (p.subst σ₁).subst σ₂ = p.subst (σ₂.comp σ₁)
  | _, .scan _ => rfl
  | _, .values rs => by simp only [Plan.subst, Rows.subst_comp rs]
  | _, .filter p e => by
    simp only [Plan.subst, Plan.subst_comp p, Expr.subst_comp e, Sub.lift_comp]
  | _, .project p es => by
    simp only [Plan.subst, Plan.subst_comp p, Exprs.subst_comp es, Sub.lift_comp]
  | _, .distinct p => by simp only [Plan.subst, Plan.subst_comp p]
  | _, .join _ l r c => by
    simp only [Plan.subst, Plan.subst_comp l, Plan.subst_comp r, Expr.subst_comp c,
      Sub.lift_comp]
  | _, .setOp _ _ l r => by simp only [Plan.subst, Plan.subst_comp l, Plan.subst_comp r]
  | _, .limit p _ _ _ => by simp only [Plan.subst, Plan.subst_comp p]
  | _, .aggregate p _ _ => by simp only [Plan.subst, Plan.subst_comp p]
  | _, .window p _ => by simp only [Plan.subst, Plan.subst_comp p]
  | _, .depJoin _ l r c => by
    simp only [Plan.subst, Plan.subst_comp l, Plan.subst_comp r, Expr.subst_comp c,
      Sub.lift_comp]
  | _, .letRel b body => by
    simp only [Plan.subst, Plan.subst_comp b, Plan.subst_comp body, Sub.lift_comp]
  | _, .letRec _ base step body => by
    simp only [Plan.subst, Plan.subst_comp base, Plan.subst_comp step, Plan.subst_comp body,
      Sub.lift_comp]
  | _, .relRef _ => rfl
  | _, .opaquePlan _ ps => by simp only [Plan.subst, Plans.subst_comp ps]

/-- Substituting twice is substituting by the composite. -/
theorem Plans.subst_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {σ₂ : Sub Γ₂ Γ₃} {σ₁ : Sub Γ₁ Γ₂} :
    {ss : List (Schema D)} → (ps : Plans D Γ₁ ss) →
    (ps.subst σ₁).subst σ₂ = ps.subst (σ₂.comp σ₁)
  | _, .nil => rfl
  | _, .cons p ps => by simp only [Plans.subst, Plan.subst_comp p, Plans.subst_comp ps]

/-- Substituting twice is substituting by the composite. -/
theorem Rows.subst_comp {Γ₁ Γ₂ Γ₃ : Ctx D} {σ₂ : Sub Γ₂ Γ₃} {σ₁ : Sub Γ₁ Γ₂} :
    {s : Schema D} → (rs : Rows D Γ₁ s) → (rs.subst σ₁).subst σ₂ = rs.subst (σ₂.comp σ₁)
  | _, .nil => rfl
  | _, .cons es rs => by simp only [Rows.subst, Exprs.subst_comp es, Rows.subst_comp rs]

end

/-! ## Substituting a projection -/

/-- Read an expression over the output row of `project p es` as one over its input
row: column `c` of the head frame becomes `es.get c`, every outer variable and
relation variable stays itself. `e.subst (Sub.ofExprs es)` is the predicate a
filter pushed below that `project` evaluates (`SPEC.md` §4.1). -/
def Sub.ofExprs {Γ : Ctx D} {s s' : Schema D} (es : Exprs D (.row s :: Γ) s') :
    Sub (.row s' :: Γ) (.row s :: Γ) where
  var
    | .here c => es.get c
    | .there v => .var (.there v)
  rel
    | .there r => .there r

/-- Substitute the right-side columns of a join's head row frame `a ++ b'` using
expressions `es : Exprs D (.row b :: Γ) b'` evaluated over `b`, keeping left
columns `a` and outer bindings unchanged. -/
def Sub.ofRightExprs {Γ : Ctx D} {a b b' : Schema D} (es : Exprs D (.row b :: Γ) b') :
    Sub (.row (a ++ b') :: Γ) (.row (a ++ b) :: Γ) where
  var
    | .here c =>
      match c.split with
      | .inl ca => .var (.here (Col.inl ca))
      | .inr cb' => (es.get cb').rename (Ren.mapHead Col.inr)
    | .there v => .var (.there v)
  rel
    | .there r => .there r

/-- Substitute the right-side columns of a dependent join's head row frame `a ++ b'`
using expressions `es : Exprs D (.row b :: .row a :: Γ) b'` evaluated over the
right row `b` and correlated left row `a`, keeping left columns `a` and outer
bindings unchanged. -/
def Sub.ofDepRightExprs {Γ : Ctx D} {a b b' : Schema D}
    (es : Exprs D (.row b :: .row a :: Γ) b') :
    Sub (.row (a ++ b') :: Γ) (.row (a ++ b) :: Γ) where
  var
    | .here c =>
      match c.split with
      | .inl ca => .var (.here (Col.inl ca))
      | .inr cb' => (es.get cb').rename Ren.merge
    | .there v => .var (.there v)
  rel
    | .there r => .there r

/-- Reading an outer column list through `Sub.ofExprs es` selects from `es`: the
syntactic bridge from projection fusion to pruning. -/
theorem Exprs.ofCols_subst_ofExprs {Γ : Ctx D} {s ts : Schema D}
    (es : Exprs D (.row s :: Γ) ts) :
    {us : Schema D} → (cs : Cols ts us) → (Exprs.ofCols cs).subst (Sub.ofExprs es) = es.select cs
  | [], .nil => rfl
  | _ :: _, .cons c cs => congrArg (Exprs.cons (es.get c)) (Exprs.ofCols_subst_ofExprs es cs)

/-! ## Partial renaming and strengthening -/

mutual

/-- Rename by a partial renaming; `none` if the expression uses a variable the
renaming does not map. -/
def Expr.renameOpt {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') : {t : D.Ty} → Expr D Γ t → Option (Expr D Γ' t)
  | _, .var v => (ρ.var v).map .var
  | _, .lit c => some (.lit c)
  | _, .call f es => (es.renameOpt ρ).map (.call f)
  | _, .and a b => (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.and a)
  | _, .or a b => (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.or a)
  | _, .not a => (a.renameOpt ρ).map .not
  | _, .ite c a b => (c.renameOpt ρ).bind fun c =>
      (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.ite c a)
  | _, .coalesce a b => (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.coalesce a)
  | _, .isNull a => (a.renameOpt ρ).map .isNull
  | _, .eq a b => (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.eq a)
  | _, .notDistinct a b => (a.renameOpt ρ).bind fun a => (b.renameOpt ρ).map (.notDistinct a)
  | _, .scalar m q => (q.renameOpt ρ).map (.scalar m)
  | _, .quant k q e => (q.renameOpt ρ).bind fun q => (e.renameOpt (ρ.lift _)).map (.quant k q)
  | _, .opaqueOp op es => (es.renameOpt ρ).map (.opaqueOp op)

/-- Rename a list of expressions by a partial renaming. -/
def Exprs.renameOpt {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') :
    {ts : Schema D} → Exprs D Γ ts → Option (Exprs D Γ' ts)
  | _, .nil => some .nil
  | _, .cons e es => (e.renameOpt ρ).bind fun e => (es.renameOpt ρ).map (.cons e)

/-- Rename a plan by a partial renaming. -/
def Plan.renameOpt {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') :
    {s : Schema D} → Plan D Γ s → Option (Plan D Γ' s)
  | _, .scan t => some (.scan t)
  | _, .values rs => (rs.renameOpt ρ).map .values
  | _, .filter p e => (p.renameOpt ρ).bind fun p => (e.renameOpt (ρ.lift _)).map (.filter p)
  | _, .project p es =>
    (p.renameOpt ρ).bind fun p => (es.renameOpt (ρ.lift _)).map (.project p)
  | _, .distinct p => (p.renameOpt ρ).map .distinct
  | _, .join k l r c => (l.renameOpt ρ).bind fun l => (r.renameOpt ρ).bind fun r =>
      (c.renameOpt (ρ.lift _)).map (.join k l r)
  | _, .setOp o all l r =>
    (l.renameOpt ρ).bind fun l => (r.renameOpt ρ).map (.setOp o all l)
  | _, .limit p ks f off => (p.renameOpt ρ).map fun p => .limit p ks f off
  | _, .aggregate p g aggs => (p.renameOpt ρ).map fun p => .aggregate p g aggs
  | _, .window p calls => (p.renameOpt ρ).map fun p => .window p calls
  | _, .depJoin k l r c => (l.renameOpt ρ).bind fun l => (r.renameOpt (ρ.lift _)).bind fun r =>
      (c.renameOpt (ρ.lift _)).map (.depJoin k l r)
  | _, .letRel b body =>
    (b.renameOpt ρ).bind fun b => (body.renameOpt (ρ.lift _)).map (.letRel b)
  | _, .letRec all base step body =>
    (base.renameOpt ρ).bind fun base => (step.renameOpt (ρ.lift _)).bind fun step =>
      (body.renameOpt (ρ.lift _)).map (.letRec all base step)
  | _, .relRef v => (ρ.rel v).map .relRef
  | _, .opaquePlan op ps => (ps.renameOpt ρ).map (.opaquePlan op)

/-- Rename a list of plans by a partial renaming. -/
def Plans.renameOpt {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') :
    {ss : List (Schema D)} → Plans D Γ ss → Option (Plans D Γ' ss)
  | _, .nil => some .nil
  | _, .cons p ps => (p.renameOpt ρ).bind fun p => (ps.renameOpt ρ).map (.cons p)

/-- Rename the rows of a `values` plan by a partial renaming. -/
def Rows.renameOpt {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') :
    {s : Schema D} → Rows D Γ s → Option (Rows D Γ' s)
  | _, .nil => some .nil
  | _, .cons es rs => (es.renameOpt ρ).bind fun es => (rs.renameOpt ρ).map (.cons es)

end

/-- Remove the innermost binding from a plan's context. Succeeds exactly when the
plan does not mention that binding (`strengthen_rename_weaken`,
`rename_weaken_of_strengthen`). -/
def Plan.strengthen {Γ : Ctx D} {b : Binding D} {s : Schema D} (p : Plan D (b :: Γ) s) :
    Option (Plan D Γ s) :=
  p.renameOpt (PRen.drop Γ b)

mutual

/-- A partial renaming undoes the renaming it is a left inverse of. -/
theorem Expr.renameOpt_rename {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.LeftInv ι) :
    {t : D.Ty} → (e : Expr D Γ t) → (e.rename ι).renameOpt ρ = some e
  | _, .var v => by simp only [Expr.rename, Expr.renameOpt, h.var, Option.map_some]
  | _, .lit _ => rfl
  | _, .call _ es => by
    simp only [Expr.rename, Expr.renameOpt, Exprs.renameOpt_rename h es, Option.map_some]
  | _, .and a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a,
      Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .or a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a,
      Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .not a => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a, Option.map_some]
  | _, .ite c a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h c,
      Expr.renameOpt_rename h a, Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .coalesce a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a,
      Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .isNull a => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a, Option.map_some]
  | _, .eq a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a,
      Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .notDistinct a b => by
    simp only [Expr.rename, Expr.renameOpt, Expr.renameOpt_rename h a,
      Expr.renameOpt_rename h b, Option.bind_some, Option.map_some]
  | _, .scalar _ q => by
    simp only [Expr.rename, Expr.renameOpt, Plan.renameOpt_rename h q, Option.map_some]
  | _, .quant _ q e => by
    simp only [Expr.rename, Expr.renameOpt, Plan.renameOpt_rename h q,
      Expr.renameOpt_rename (h.lift _) e, Option.bind_some, Option.map_some]
  | _, .opaqueOp _ es => by
    simp only [Expr.rename, Expr.renameOpt, Exprs.renameOpt_rename h es, Option.map_some]

/-- A partial renaming undoes the renaming it is a left inverse of. -/
theorem Exprs.renameOpt_rename {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.LeftInv ι) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (es.rename ι).renameOpt ρ = some es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, Exprs.renameOpt, Expr.renameOpt_rename h e,
      Exprs.renameOpt_rename h es, Option.bind_some, Option.map_some]

/-- A partial renaming undoes the renaming it is a left inverse of. -/
theorem Plan.renameOpt_rename {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.LeftInv ι) :
    {s : Schema D} → (p : Plan D Γ s) → (p.rename ι).renameOpt ρ = some p
  | _, .scan _ => rfl
  | _, .values rs => by
    simp only [Plan.rename, Plan.renameOpt, Rows.renameOpt_rename h rs, Option.map_some]
  | _, .filter p e => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p,
      Expr.renameOpt_rename (h.lift _) e, Option.bind_some, Option.map_some]
  | _, .project p es => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p,
      Exprs.renameOpt_rename (h.lift _) es, Option.bind_some, Option.map_some]
  | _, .distinct p => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p, Option.map_some]
  | _, .join _ l r c => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h l,
      Plan.renameOpt_rename h r, Expr.renameOpt_rename (h.lift _) c, Option.bind_some,
      Option.map_some]
  | _, .setOp _ _ l r => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h l,
      Plan.renameOpt_rename h r, Option.bind_some, Option.map_some]
  | _, .limit p _ _ _ => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p, Option.map_some]
  | _, .aggregate p _ _ => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p, Option.map_some]
  | _, .window p _ => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h p, Option.map_some]
  | _, .depJoin _ l r c => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h l,
      Plan.renameOpt_rename (h.lift _) r, Expr.renameOpt_rename (h.lift _) c, Option.bind_some,
      Option.map_some]
  | _, .letRel b body => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h b,
      Plan.renameOpt_rename (h.lift _) body, Option.bind_some, Option.map_some]
  | _, .letRec _ base step body => by
    simp only [Plan.rename, Plan.renameOpt, Plan.renameOpt_rename h base,
      Plan.renameOpt_rename (h.lift _) step, Plan.renameOpt_rename (h.lift _) body,
      Option.bind_some, Option.map_some]
  | _, .relRef v => by
    simp only [Plan.rename, Plan.renameOpt, h.rel v, Option.map_some]
  | _, .opaquePlan _ ps => by
    simp only [Plan.rename, Plan.renameOpt, Plans.renameOpt_rename h ps, Option.map_some]

/-- A partial renaming undoes the renaming it is a left inverse of. -/
theorem Plans.renameOpt_rename {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.LeftInv ι) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → (ps.rename ι).renameOpt ρ = some ps
  | _, .nil => rfl
  | _, .cons p ps => by
    simp only [Plans.rename, Plans.renameOpt, Plan.renameOpt_rename h p,
      Plans.renameOpt_rename h ps, Option.bind_some, Option.map_some]

/-- A partial renaming undoes the renaming it is a left inverse of. -/
theorem Rows.renameOpt_rename {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.LeftInv ι) :
    {s : Schema D} → (rs : Rows D Γ s) → (rs.rename ι).renameOpt ρ = some rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, Rows.renameOpt, Exprs.renameOpt_rename h es,
      Rows.renameOpt_rename h rs, Option.bind_some, Option.map_some]

end

mutual

/-- Whatever a partial renaming produces, its right inverse maps back. -/
theorem Expr.rename_renameOpt {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.RightInv ι) :
    {t : D.Ty} → (e : Expr D Γ' t) → {e' : Expr D Γ t} → e.renameOpt ρ = some e' → e'.rename ι = e
  | _, .var v, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    simp only [Expr.rename, h.var v w hw]
  | _, .lit _, _, hy => by cases hy; rfl
  | _, .call _ es, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨es', hes, rfl⟩ := hy
    simp only [Expr.rename, Exprs.rename_renameOpt h es hes]
  | _, .and a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha, Expr.rename_renameOpt h b hb]
  | _, .or a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha, Expr.rename_renameOpt h b hb]
  | _, .not a, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha]
  | _, .ite c a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h c hc, Expr.rename_renameOpt h a ha,
      Expr.rename_renameOpt h b hb]
  | _, .coalesce a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha, Expr.rename_renameOpt h b hb]
  | _, .isNull a, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha]
  | _, .eq a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha, Expr.rename_renameOpt h b hb]
  | _, .notDistinct a b, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, b', hb, rfl⟩ := hy
    simp only [Expr.rename, Expr.rename_renameOpt h a ha, Expr.rename_renameOpt h b hb]
  | _, .scalar _ q, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨q', hq, rfl⟩ := hy
    simp only [Expr.rename, Plan.rename_renameOpt h q hq]
  | _, .quant _ q e, _, hy => by
    simp only [Expr.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨q', hq, e', he, rfl⟩ := hy
    simp only [Expr.rename, Plan.rename_renameOpt h q hq, Expr.rename_renameOpt (h.lift _) e he]
  | _, .opaqueOp _ es, _, hy => by
    simp only [Expr.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨es', hes, rfl⟩ := hy
    simp only [Expr.rename, Exprs.rename_renameOpt h es hes]
termination_by structural _ e => e

/-- Whatever a partial renaming produces, its right inverse maps back. -/
theorem Exprs.rename_renameOpt {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.RightInv ι) :
    {ts : Schema D} → (es : Exprs D Γ' ts) → {es' : Exprs D Γ ts} →
    es.renameOpt ρ = some es' → es'.rename ι = es
  | _, .nil, _, hy => by cases hy; rfl
  | _, .cons e es, _, hy => by
    simp only [Exprs.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨e', he, es', hes, rfl⟩ := hy
    simp only [Exprs.rename, Expr.rename_renameOpt h e he, Exprs.rename_renameOpt h es hes]
termination_by structural _ es => es

/-- Whatever a partial renaming produces, its right inverse maps back. -/
theorem Plan.rename_renameOpt {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.RightInv ι) :
    {s : Schema D} → (p : Plan D Γ' s) → {p' : Plan D Γ s} →
    p.renameOpt ρ = some p' → p'.rename ι = p
  | _, .scan _, _, hy => by cases hy; rfl
  | _, .values rs, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨rs', hrs, rfl⟩ := hy
    simp only [Plan.rename, Rows.rename_renameOpt h rs hrs]
  | _, .filter p e, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, e', he, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp, Expr.rename_renameOpt (h.lift _) e he]
  | _, .project p es, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, es', hes, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp,
      Exprs.rename_renameOpt (h.lift _) es hes]
  | _, .distinct p, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp]
  | _, .join _ l r c, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨l', hl, r', hr, c', hc, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h l hl, Plan.rename_renameOpt h r hr,
      Expr.rename_renameOpt (h.lift _) c hc]
  | _, .setOp _ _ l r, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨l', hl, r', hr, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h l hl, Plan.rename_renameOpt h r hr]
  | _, .limit p _ _ _, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp]
  | _, .aggregate p _ _, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp]
  | _, .window p _, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h p hp]
  | _, .depJoin _ l r c, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨l', hl, r', hr, c', hc, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h l hl, Plan.rename_renameOpt (h.lift _) r hr,
      Expr.rename_renameOpt (h.lift _) c hc]
  | _, .letRel b body, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨b', hb, body', hbody, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h b hb,
      Plan.rename_renameOpt (h.lift _) body hbody]
  | _, .letRec _ base step body, _, hy => by
    simp only [Plan.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨base', hbase, step', hstep, body', hbody, rfl⟩ := hy
    simp only [Plan.rename, Plan.rename_renameOpt h base hbase,
      Plan.rename_renameOpt (h.lift _) step hstep, Plan.rename_renameOpt (h.lift _) body hbody]
  | _, .relRef v, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    simp only [Plan.rename, h.rel v w hw]
  | _, .opaquePlan _ ps, _, hy => by
    simp only [Plan.renameOpt, Option.map_eq_some_iff] at hy
    obtain ⟨ps', hps, rfl⟩ := hy
    simp only [Plan.rename, Plans.rename_renameOpt h ps hps]
termination_by structural _ p => p

/-- Whatever a partial renaming produces, its right inverse maps back. -/
theorem Plans.rename_renameOpt {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.RightInv ι) :
    {ss : List (Schema D)} → (ps : Plans D Γ' ss) → {ps' : Plans D Γ ss} →
    ps.renameOpt ρ = some ps' → ps'.rename ι = ps
  | _, .nil, _, hy => by cases hy; rfl
  | _, .cons p ps, _, hy => by
    simp only [Plans.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨p', hp, ps', hps, rfl⟩ := hy
    simp only [Plans.rename, Plan.rename_renameOpt h p hp, Plans.rename_renameOpt h ps hps]
termination_by structural _ ps => ps

/-- Whatever a partial renaming produces, its right inverse maps back. -/
theorem Rows.rename_renameOpt {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : ρ.RightInv ι) :
    {s : Schema D} → (rs : Rows D Γ' s) → {rs' : Rows D Γ s} →
    rs.renameOpt ρ = some rs' → rs'.rename ι = rs
  | _, .nil, _, hy => by cases hy; rfl
  | _, .cons es rs, _, hy => by
    simp only [Rows.renameOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨es', hes, rs', hrs, rfl⟩ := hy
    simp only [Rows.rename, Exprs.rename_renameOpt h es hes, Rows.rename_renameOpt h rs hrs]
termination_by structural _ rs => rs

end

/-- Strengthening a weakened plan gives the plan back. -/
theorem Plan.strengthen_rename_weaken {Γ : Ctx D} {b : Binding D} {s : Schema D}
    (p : Plan D Γ s) : (p.rename (Ren.weaken Γ b)).strengthen = some p :=
  Plan.renameOpt_rename (PRen.drop_leftInv Γ b) p

/-- When strengthening succeeds, weakening its result gives the original plan:
the plan did not mention the dropped binding. -/
theorem Plan.rename_weaken_of_strengthen {Γ : Ctx D} {b : Binding D} {s : Schema D}
    {p : Plan D (b :: Γ) s} {q : Plan D Γ s} (h : p.strengthen = some q) :
    q.rename (Ren.weaken Γ b) = p :=
  Plan.rename_renameOpt (PRen.drop_rightInv Γ b) p h

/-! ## Relation substitution -/

/-- A relation substitution from `Γ` to `Γ'`: each row variable is renamed to a
row variable of the same type, and each relation variable is replaced by a plan
in `Γ'` of the same schema. Used for inlining `letRel` bindings (`SPEC.md` §12 M6.1). -/
@[ext]
structure RelSub (D : Dialect) (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Var Γ' t
  rel : {s : Schema D} → RelVar Γ s → Plan D Γ' s

namespace RelSub

/-- The variable part of `RelSub.lift`. -/
def liftVar {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') :
    {b : Binding D} → {t : D.Ty} → Var (b :: Γ) t → Var (b :: Γ') t
  | _, _, .here c => .here c
  | _, _, .there v => .there (σ.var v)

/-- The relation-variable part of `RelSub.lift`. -/
def liftRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') :
    {b : Binding D} → {s : Schema D} → RelVar (b :: Γ) s → Plan D (b :: Γ') s
  | _, _, .here => .relRef .here
  | b, _, .there x => (σ.rel x).rename (Ren.weaken Γ' b)

/-- Extend a relation substitution under a binder: the new innermost binding maps
to itself, and every substituted relation plan is weakened past the binder. -/
def lift {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') (b : Binding D) :
    RelSub D (b :: Γ) (b :: Γ') where
  var v := σ.liftVar v
  rel x := σ.liftRel x

/-- Substitute a single plan `b` for the innermost relation variable `RelVar.here`,
leaving all outer row and relation variables unchanged. -/
def single {Γ : Ctx D} {a : Schema D} (b : Plan D Γ a) : RelSub D (.rel a :: Γ) Γ where
  var
    | .there v => v
  rel
    | .here => b
    | .there x => .relRef x

end RelSub

mutual

/-- Substitute plans for the relation variables of an expression. -/
def Expr.substRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') : {t : D.Ty} → Expr D Γ t → Expr D Γ' t
  | _, .var v => .var (σ.var v)
  | _, .lit c => .lit c
  | _, .call f es => .call f (es.substRel σ)
  | _, .and a b => .and (a.substRel σ) (b.substRel σ)
  | _, .or a b => .or (a.substRel σ) (b.substRel σ)
  | _, .not a => .not (a.substRel σ)
  | _, .ite c a b => .ite (c.substRel σ) (a.substRel σ) (b.substRel σ)
  | _, .coalesce a b => .coalesce (a.substRel σ) (b.substRel σ)
  | _, .isNull a => .isNull (a.substRel σ)
  | _, .eq a b => .eq (a.substRel σ) (b.substRel σ)
  | _, .notDistinct a b => .notDistinct (a.substRel σ) (b.substRel σ)
  | _, .scalar m q => .scalar m (q.substRel σ)
  | _, .quant k q e => .quant k (q.substRel σ) (e.substRel (σ.lift _))
  | _, .opaqueOp op es => .opaqueOp op (es.substRel σ)

/-- Substitute plans for the relation variables of an expression list. -/
def Exprs.substRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') :
    {ts : Schema D} → Exprs D Γ ts → Exprs D Γ' ts
  | _, .nil => .nil
  | _, .cons e es => .cons (e.substRel σ) (es.substRel σ)

/-- Substitute plans for the relation variables of a plan; binders are crossed
with `RelSub.lift`. -/
def Plan.substRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') : {s : Schema D} → Plan D Γ s → Plan D Γ' s
  | _, .scan t => .scan t
  | _, .values rs => .values (rs.substRel σ)
  | _, .filter p e => .filter (p.substRel σ) (e.substRel (σ.lift _))
  | _, .project p es => .project (p.substRel σ) (es.substRel (σ.lift _))
  | _, .distinct p => .distinct (p.substRel σ)
  | _, .join k l r c => .join k (l.substRel σ) (r.substRel σ) (c.substRel (σ.lift _))
  | _, .setOp o all l r => .setOp o all (l.substRel σ) (r.substRel σ)
  | _, .limit p ks f off => .limit (p.substRel σ) ks f off
  | _, .aggregate p g aggs => .aggregate (p.substRel σ) g aggs
  | _, .window p calls => .window (p.substRel σ) calls
  | _, .depJoin k l r c =>
    .depJoin k (l.substRel σ) (r.substRel (σ.lift _)) (c.substRel (σ.lift _))
  | _, .letRel b body => .letRel (b.substRel σ) (body.substRel (σ.lift _))
  | _, .letRec all base step body =>
    .letRec all (base.substRel σ) (step.substRel (σ.lift _)) (body.substRel (σ.lift _))
  | _, .relRef v => σ.rel v
  | _, .opaquePlan op ps => .opaquePlan op (ps.substRel σ)

/-- Substitute plans for the relation variables of a list of plans. -/
def Plans.substRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') :
    {ss : List (Schema D)} → Plans D Γ ss → Plans D Γ' ss
  | _, .nil => .nil
  | _, .cons p ps => .cons (p.substRel σ) (ps.substRel σ)

/-- Substitute plans for the relation variables of the rows of a `values` plan. -/
def Rows.substRel {Γ Γ' : Ctx D} (σ : RelSub D Γ Γ') : {s : Schema D} → Rows D Γ s → Rows D Γ' s
  | _, .nil => .nil
  | _, .cons es rs => .cons (es.substRel σ) (rs.substRel σ)

end

end Sqlemma
