module

public import Sqlemma.Core.Dialect

/-!
# Contexts, variables and renamings

A context is a list of bindings, innermost first (`SPEC.md` §4.1). A row frame
binds one row: the current input row of an operator, or an outer query's row. A
relation frame binds a relation variable; it is unused before M3.

Variables are typed de Bruijn indices: `Var Γ t` picks a row frame of `Γ` and a
column of type `t` in it. Renamings (`Ren`) map variables to variables;
substitutions, which map variables to expressions, live in `Core/Subst.lean`
because they need the syntax.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- One entry of a context: a frame binding one row of schema `s`, or a relation
variable of schema `s` (bound by `letRel`, from M3). -/
inductive Binding (D : Dialect) where
  | row (s : Schema D)
  | rel (s : Schema D)

/-- A context: the bindings in scope, innermost first. -/
abbrev Ctx (D : Dialect) := List (Binding D)

/-- A typed position in a schema. -/
inductive Col {D : Dialect} : Schema D → D.Ty → Type where
  | here {t : D.Ty} {s : Schema D} : Col (t :: s) t
  | there {t u : D.Ty} {s : Schema D} : Col s t → Col (u :: s) t

/-- A list of columns of `s`, with types `ts`: a selection of columns. -/
inductive Cols {D : Dialect} (s : Schema D) : Schema D → Type where
  | nil : Cols s []
  | cons {t : D.Ty} {ts : Schema D} : Col s t → Cols s ts → Cols s (t :: ts)

/-- A column of some enclosing row frame. -/
inductive Var {D : Dialect} : Ctx D → D.Ty → Type where
  | here {s : Schema D} {t : D.Ty} {Γ : Ctx D} : Col s t → Var (.row s :: Γ) t
  | there {b : Binding D} {t : D.Ty} {Γ : Ctx D} : Var Γ t → Var (b :: Γ) t

/-- A reference to a bound relation variable. -/
inductive RelVar {D : Dialect} : Ctx D → Schema D → Type where
  | here {s : Schema D} {Γ : Ctx D} : RelVar (.rel s :: Γ) s
  | there {b : Binding D} {s : Schema D} {Γ : Ctx D} : RelVar Γ s → RelVar (b :: Γ) s

namespace Row

/-- The value of a row at a column. -/
def get : {s : Schema D} → {t : D.Ty} → Row D s → Col s t → Option (D.Val t)
  | _ :: _, _, .cons x _, .here => x
  | _ :: _, _, .cons _ xs, .there c => get xs c

/-- The values of a row at a list of columns. -/
def select {s : Schema D} : {ts : Schema D} → Row D s → Cols s ts → Row D ts
  | [], _, .nil => .nil
  | _ :: _, r, .cons c cs => .cons (r.get c) (select r cs)

end Row

/-- What a context's bindings stand for during evaluation: a row for each row
frame and a list of rows, read as a bag, for each relation variable. -/
inductive Valuation (D : Dialect) : Ctx D → Type where
  | nil : Valuation D []
  | row {s : Schema D} {Γ : Ctx D} : Row D s → Valuation D Γ → Valuation D (.row s :: Γ)
  | rel {s : Schema D} {Γ : Ctx D} : List (Row D s) → Valuation D Γ → Valuation D (.rel s :: Γ)

/-- The value a valuation gives a variable. -/
def Valuation.lookup {t : D.Ty} : {Γ : Ctx D} → Valuation D Γ → Var Γ t → Option (D.Val t)
  | _, .row r _, .here c => r.get c
  | _, .row _ ρ, .there v => lookup ρ v
  | _, .rel _ ρ, .there v => lookup ρ v

/-- A renaming from `Γ` to `Γ'`: variables to variables and relation variables to
relation variables, preserving types. -/
@[ext]
structure Ren (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Var Γ' t
  rel : {s : Schema D} → RelVar Γ s → RelVar Γ' s

namespace Ren

/-- The identity renaming. -/
def id (Γ : Ctx D) : Ren Γ Γ where
  var v := v
  rel r := r

/-- Composition: first `ρ₁`, then `ρ₂`. -/
def comp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ₂ : Ren Γ₂ Γ₃) (ρ₁ : Ren Γ₁ Γ₂) : Ren Γ₁ Γ₃ where
  var v := ρ₂.var (ρ₁.var v)
  rel r := ρ₂.rel (ρ₁.rel r)

/-- Weakening: the renaming that skips a new innermost binding `b`. -/
def weaken (Γ : Ctx D) (b : Binding D) : Ren Γ (b :: Γ) where
  var v := .there v
  rel r := .there r

/-- The variable part of `lift`. -/
def liftVar {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') :
    {b : Binding D} → {t : D.Ty} → Var (b :: Γ) t → Var (b :: Γ') t
  | _, _, .here c => .here c
  | _, _, .there v => .there (ρ.var v)

/-- The relation-variable part of `lift`. -/
def liftRel {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') :
    {b : Binding D} → {s : Schema D} → RelVar (b :: Γ) s → RelVar (b :: Γ') s
  | _, _, .here => .here
  | _, _, .there r => .there (ρ.rel r)

/-- Extend a renaming under a binder: the new innermost binding maps to itself. -/
def lift {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (b : Binding D) : Ren (b :: Γ) (b :: Γ') where
  var v := ρ.liftVar v
  rel r := ρ.liftRel r

/-- Lifting the identity gives the identity. -/
theorem lift_id (Γ : Ctx D) (b : Binding D) : (Ren.id Γ).lift b = Ren.id (b :: Γ) := by
  ext t v <;> cases v <;> rfl

/-- Lifting commutes with composition. -/
theorem lift_comp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ₂ : Ren Γ₂ Γ₃) (ρ₁ : Ren Γ₁ Γ₂) (b : Binding D) :
    (ρ₂.comp ρ₁).lift b = (ρ₂.lift b).comp (ρ₁.lift b) := by
  ext t v <;> cases v <;> rfl

/-- Weakening after a renaming is the lifted renaming after weakening. -/
theorem weaken_comp {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (b : Binding D) :
    (Ren.weaken Γ' b).comp ρ = (ρ.lift b).comp (Ren.weaken Γ b) := rfl

end Ren

/-- A partial renaming: variables that have no image make the renaming fail.
`strengthen` is the partial renaming that drops the innermost binding. -/
structure PRen (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Option (Var Γ' t)
  rel : {s : Schema D} → RelVar Γ s → Option (RelVar Γ' s)

namespace PRen

/-- The partial renaming that drops the innermost binding `b`: it is undefined on
the variables of `b` and strips one `there` from every other variable. -/
def drop (Γ : Ctx D) (b : Binding D) : PRen (b :: Γ) Γ where
  var
    | .here _ => none
    | .there v => some v
  rel
    | .here => none
    | .there r => some r

/-- Extend a partial renaming under a binder: the new innermost binding maps to itself. -/
def lift {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') (b : Binding D) : PRen (b :: Γ) (b :: Γ') where
  var
    | .here c => some (.here c)
    | .there v => (ρ.var v).map .there
  rel
    | .here => some .here
    | .there r => (ρ.rel r).map .there

/-- `ρ` undoes the renaming `ι`: it maps every image of `ι` back to its source. -/
structure LeftInv {Γ Γ' : Ctx D} (ρ : PRen Γ' Γ) (ι : Ren Γ Γ') : Prop where
  var : ∀ {t : D.Ty} (v : Var Γ t), ρ.var (ι.var v) = some v
  rel : ∀ {s : Schema D} (r : RelVar Γ s), ρ.rel (ι.rel r) = some r

/-- Whatever `ρ` maps, `ι` maps back: `ι` is a section of `ρ` on `ρ`'s domain. -/
structure RightInv {Γ Γ' : Ctx D} (ρ : PRen Γ' Γ) (ι : Ren Γ Γ') : Prop where
  var : ∀ {t : D.Ty} (v : Var Γ' t) (w : Var Γ t), ρ.var v = some w → ι.var w = v
  rel : ∀ {s : Schema D} (r : RelVar Γ' s) (q : RelVar Γ s), ρ.rel r = some q → ι.rel q = r

theorem drop_leftInv (Γ : Ctx D) (b : Binding D) :
    LeftInv (PRen.drop Γ b) (Ren.weaken Γ b) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem drop_rightInv (Γ : Ctx D) (b : Binding D) :
    RightInv (PRen.drop Γ b) (Ren.weaken Γ b) where
  var v w h := by
    cases v with
    | here => cases h
    | there v => cases h; rfl
  rel r q h := by
    cases r with
    | here => cases h
    | there r => cases h; rfl

theorem LeftInv.lift {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : LeftInv ρ ι)
    (b : Binding D) : LeftInv (ρ.lift b) (ι.lift b) where
  var v := by
    cases v with
    | here => rfl
    | there v => simp only [PRen.lift, Ren.lift, Ren.liftVar, h.var, Option.map_some]
  rel r := by
    cases r with
    | here => rfl
    | there r => simp only [PRen.lift, Ren.lift, Ren.liftRel, h.rel, Option.map_some]

theorem RightInv.lift {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : RightInv ρ ι)
    (b : Binding D) : RightInv (ρ.lift b) (ι.lift b) where
  var v w hv := by
    cases v with
    | here => cases hv; rfl
    | there v =>
      simp only [PRen.lift, Option.map_eq_some_iff] at hv
      obtain ⟨w', hw', rfl⟩ := hv
      simp only [Ren.lift, Ren.liftVar, h.var v w' hw']
  rel r q hr := by
    cases r with
    | here => cases hr; rfl
    | there r =>
      simp only [PRen.lift, Option.map_eq_some_iff] at hr
      obtain ⟨q', hq', rfl⟩ := hr
      simp only [Ren.lift, Ren.liftRel, h.rel r q' hq']

end PRen

end Sqlemma
