module

public import Sqlemma.Core.Plan

/-!
# Rewrite rule types

Every rewrite rule is a computable, schema-preserving partial function on plans
(`SPEC.md` §3 decision 4, §8.1). Rules live in `Rewrite/` and import no Mathlib;
each rule's soundness proof lives in the matching module under `Laws/`.

An expression rule is the same for expressions: a type-preserving partial
function. `Plan.rewriteExpr` lifts one to a plan rule that rewrites the first
matching subexpression of a node's own expressions; its soundness follows from
congruence (`Laws/Rule.lean`), so an expression law needs no plan-level proof.

The literal recognisers `Expr.boolLit?`, `Expr.isNullLit` and `Expr.isRejectLit`
live here, since rules of several operator families match on literals. A Boolean
literal is recognised as `.lit (some v)` with `D.toBool v`, so a lawful
dialect's `TRUE` and `FALSE` are found whatever value represents them; what each
recogniser accepts is proved in `Laws/Rule.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Recognising literals -/

/-- The truth value of a non-`NULL` Boolean literal, `none` for any other
expression (including the `NULL` literal). -/
def Expr.boolLit? {Γ : Ctx D} : Expr D Γ D.boolTy → Option Bool
  | .lit (some v) => some (D.toBool v)
  | _ => none

/-- Whether an expression is the `NULL` literal. -/
def Expr.isNullLit {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Bool
  | .lit none => true
  | _ => false

/-- Whether a predicate is a literal other than `TRUE`: `FALSE` or `NULL`. -/
def Expr.isRejectLit {Γ : Ctx D} (e : Expr D Γ D.boolTy) : Bool :=
  e.isNullLit || e.boolLit? = some false

/-! ## Rule types -/

/-- A schema-preserving rewrite rule on plans (`SPEC.md` §8.1). Returning `none`
means the rule does not apply. -/
abbrev Rule (D : Dialect) := ∀ {Γ : Ctx D} {s : Schema D}, Plan D Γ s → Option (Plan D Γ s)

/-- A type-preserving rewrite rule on expressions (`SPEC.md` §8.1). It is applied
to an expression as a whole; finding where to apply it is the job of
`Expr.rewriteFirst`. Returning `none` means the rule does not apply. -/
abbrev ExprRule (D : Dialect) := ∀ {Γ : Ctx D} {t : D.Ty}, Expr D Γ t → Option (Expr D Γ t)

mutual

/-- Rewrite `e` with `r` at the first position, in pre-order, where `r` fires:
`e` itself first, then its operands from left to right. `none` if `r` fires
nowhere in `e`. -/
def Expr.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {t : D.Ty} → Expr D Γ t →
    Option (Expr D Γ t)
  | _, _, .var v => r (.var v)
  | _, _, .lit c => r (.lit c)
  | _, _, .call f es =>
    (r (.call f es)).orElse fun _ => (Exprs.rewriteFirst r es).map (.call f)
  | _, _, .and a b =>
    (r (.and a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map (.and · b)).orElse fun _ =>
        (Expr.rewriteFirst r b).map (.and a ·)
  | _, _, .or a b =>
    (r (.or a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map (.or · b)).orElse fun _ =>
        (Expr.rewriteFirst r b).map (.or a ·)
  | _, _, .not a =>
    (r (.not a)).orElse fun _ => (Expr.rewriteFirst r a).map .not
  | _, _, .ite c a b =>
    (r (.ite c a b)).orElse fun _ =>
      ((Expr.rewriteFirst r c).map (.ite · a b)).orElse fun _ =>
        ((Expr.rewriteFirst r a).map (.ite c · b)).orElse fun _ =>
          (Expr.rewriteFirst r b).map (.ite c a ·)
  | _, _, .coalesce a b =>
    (r (.coalesce a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map (.coalesce · b)).orElse fun _ =>
        (Expr.rewriteFirst r b).map (.coalesce a ·)
  | _, _, .isNull a =>
    (r (.isNull a)).orElse fun _ => (Expr.rewriteFirst r a).map .isNull
  | _, _, .eq a b =>
    (r (.eq a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map (.eq · b)).orElse fun _ =>
        (Expr.rewriteFirst r b).map (.eq a ·)
  | _, _, .notDistinct a b =>
    (r (.notDistinct a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map (.notDistinct · b)).orElse fun _ =>
        (Expr.rewriteFirst r b).map (.notDistinct a ·)

/-- Rewrite the first expression of a list, from the left, in which `r` fires
(`Expr.rewriteFirst`). `none` if `r` fires in none of them. -/
def Exprs.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {ts : Schema D} → Exprs D Γ ts →
    Option (Exprs D Γ ts)
  | _, _, .nil => none
  | _, _, .cons e es =>
    ((Expr.rewriteFirst r e).map (.cons · es)).orElse fun _ =>
      (Exprs.rewriteFirst r es).map (.cons e ·)

end

/-- Rewrite the first row of a `values` plan, from the top, in which `r` fires
(`Exprs.rewriteFirst`). `none` if `r` fires in none of them. -/
def Rows.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {s : Schema D} → Rows D Γ s →
    Option (Rows D Γ s)
  | _, _, .nil => none
  | _, _, .cons es rs =>
    ((Exprs.rewriteFirst r es).map (.cons · rs)).orElse fun _ =>
      (Rows.rewriteFirst r rs).map (.cons es ·)

/-- Lift an expression rule to a plan rule: rewrite the first position where `r`
fires in the node's own expressions (the predicate of `filter`, the list of
`project`, the condition of `join`, the rows of `values`). It does not descend
into child plans, so it is applied at each node like any other rule. `none` for a
node without expressions, or when `r` fires nowhere in them. Sound at whatever
relation `r` is (`Plan.rewriteExpr_sound`). -/
def Plan.rewriteExpr (r : ExprRule D) : Rule D
  | _, _, .scan _ => none
  | _, _, .values rs => (Rows.rewriteFirst r rs).map .values
  | _, _, .filter p e => (Expr.rewriteFirst r e).map (.filter p)
  | _, _, .project p es => (Exprs.rewriteFirst r es).map (.project p)
  | _, _, .distinct _ => none
  | _, _, .join k l r' c => (Expr.rewriteFirst r c).map (.join k l r')
  | _, _, .setOp _ _ _ _ => none

end Sqlemma
