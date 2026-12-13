module

public import Sqlemma.Core.Guarantee
public import Sqlemma.Core.Plan

/-!
# Rewrite rule types

Every rewrite rule is a computable, schema-preserving partial function on plans
that returns the rewritten plan together with the strongest `Guarantee` it can
certify (`SPEC.md` §3 decision 4, §8.1). Rules live in `Rewrite/` and import no
Mathlib; each rule's soundness proof lives in the matching module under `Laws/`.

An expression rule is the same for expressions: a type-preserving partial
function returning `(e', g)`. `Plan.rewriteExpr` lifts one to a plan rule that
rewrites the first matching subexpression of a node's own expressions and
forwards the guarantee; its soundness follows from congruence (`Laws/Rule.lean`),
so an expression law needs no plan-level proof.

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

/-- A schema-preserving rewrite rule on plans (`SPEC.md` §8.1), returning the
rewritten plan and the guarantee certified for that rewrite. Returning `none`
means the rule does not apply. -/
abbrev Rule (D : Dialect) :=
  ∀ {Γ : Ctx D} {s : Schema D}, Plan D Γ s → Option (Plan D Γ s × Guarantee)

/-- A type-preserving rewrite rule on expressions (`SPEC.md` §8.1), returning
the rewritten expression and the guarantee certified for that rewrite. It is
applied to an expression as a whole; finding where to apply it is the job of
`Expr.rewriteFirst`. Returning `none` means the rule does not apply. -/
abbrev ExprRule (D : Dialect) :=
  ∀ {Γ : Ctx D} {t : D.Ty}, Expr D Γ t → Option (Expr D Γ t × Guarantee)

mutual

/-- Rewrite `e` with `r` at the first position, in pre-order, where `r` fires:
`e` itself first, then its operands from left to right, forwarding the guarantee
`r` returned. `none` if `r` fires nowhere in `e`. -/
def Expr.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {t : D.Ty} → Expr D Γ t →
    Option (Expr D Γ t × Guarantee)
  | _, _, .var v => r (.var v)
  | _, _, .lit c => r (.lit c)
  | _, _, .call f es =>
    (r (.call f es)).orElse fun _ => (Exprs.rewriteFirst r es).map fun (es', g) => (.call f es', g)
  | _, _, .and a b =>
    (r (.and a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map fun (a', g) => (.and a' b, g)).orElse fun _ =>
        (Expr.rewriteFirst r b).map fun (b', g) => (.and a b', g)
  | _, _, .or a b =>
    (r (.or a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map fun (a', g) => (.or a' b, g)).orElse fun _ =>
        (Expr.rewriteFirst r b).map fun (b', g) => (.or a b', g)
  | _, _, .not a =>
    (r (.not a)).orElse fun _ => (Expr.rewriteFirst r a).map fun (a', g) => (.not a', g)
  | _, _, .ite c a b =>
    (r (.ite c a b)).orElse fun _ =>
      ((Expr.rewriteFirst r c).map fun (c', g) => (.ite c' a b, g)).orElse fun _ =>
        ((Expr.rewriteFirst r a).map fun (a', g) => (.ite c a' b, g)).orElse fun _ =>
          (Expr.rewriteFirst r b).map fun (b', g) => (.ite c a b', g)
  | _, _, .coalesce a b =>
    (r (.coalesce a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map fun (a', g) => (.coalesce a' b, g)).orElse fun _ =>
        (Expr.rewriteFirst r b).map fun (b', g) => (.coalesce a b', g)
  | _, _, .isNull a =>
    (r (.isNull a)).orElse fun _ => (Expr.rewriteFirst r a).map fun (a', g) => (.isNull a', g)
  | _, _, .eq a b =>
    (r (.eq a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map fun (a', g) => (.eq a' b, g)).orElse fun _ =>
        (Expr.rewriteFirst r b).map fun (b', g) => (.eq a b', g)
  | _, _, .notDistinct a b =>
    (r (.notDistinct a b)).orElse fun _ =>
      ((Expr.rewriteFirst r a).map fun (a', g) => (.notDistinct a' b, g)).orElse fun _ =>
        (Expr.rewriteFirst r b).map fun (b', g) => (.notDistinct a b', g)
  -- A subquery is a plan, which an expression rule does not rewrite: plan rules
  -- reach it when a driver visits the subquery's nodes. A quantifier's predicate
  -- is an expression, so the search continues into it.
  | _, _, .scalar m q => r (.scalar m q)
  | _, _, .quant k q e =>
    (r (.quant k q e)).orElse fun _ => (Expr.rewriteFirst r e).map fun (e', g) => (.quant k q e', g)
  | _, _, .opaqueOp op es =>
    (r (.opaqueOp op es)).orElse fun _ =>
      (Exprs.rewriteFirst r es).map fun (es', g) => (.opaqueOp op es', g)

/-- Rewrite the first expression of a list, from the left, in which `r` fires
(`Expr.rewriteFirst`). `none` if `r` fires in none of them. -/
def Exprs.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {ts : Schema D} → Exprs D Γ ts →
    Option (Exprs D Γ ts × Guarantee)
  | _, _, .nil => none
  | _, _, .cons e es =>
    ((Expr.rewriteFirst r e).map fun (e', g) => (.cons e' es, g)).orElse fun _ =>
      (Exprs.rewriteFirst r es).map fun (es', g) => (.cons e es', g)

end

/-- Rewrite the first row of a `values` plan, from the top, in which `r` fires
(`Exprs.rewriteFirst`). `none` if `r` fires in none of them. -/
def Rows.rewriteFirst (r : ExprRule D) : {Γ : Ctx D} → {s : Schema D} → Rows D Γ s →
    Option (Rows D Γ s × Guarantee)
  | _, _, .nil => none
  | _, _, .cons es rs =>
    ((Exprs.rewriteFirst r es).map fun (es', g) => (.cons es' rs, g)).orElse fun _ =>
      (Rows.rewriteFirst r rs).map fun (rs', g) => (.cons es rs', g)

/-- Lift an expression rule to a plan rule: rewrite the first position where `r`
fires in the node's own expressions (the predicate of `filter`, the list of
`project`, the condition of `join` and `depJoin`, the rows of `values`), forwarding the
guarantee `r` returned. It does not descend into child plans, so it is applied at
each node like any other rule. `none` for a node without expressions, or when `r`
fires nowhere in them. Sound at the guarantee returned (`Plan.rewriteExpr_sound`). -/
def Plan.rewriteExpr (r : ExprRule D) : Rule D
  | _, _, .scan _ => none
  | _, _, .values rs => (Rows.rewriteFirst r rs).map fun (rs', g) => (.values rs', g)
  | _, _, .filter p e => (Expr.rewriteFirst r e).map fun (e', g) => (.filter p e', g)
  | _, _, .project p es => (Exprs.rewriteFirst r es).map fun (es', g) => (.project p es', g)
  | _, _, .distinct _ => none
  | _, _, .join k l r' c => (Expr.rewriteFirst r c).map fun (c', g) => (.join k l r' c', g)
  | _, _, .setOp _ _ _ _ => none
  | _, _, .limit _ _ _ _ => none
  | _, _, .aggregate _ _ _ => none
  | _, _, .window _ _ => none
  | _, _, .depJoin k l r' c => (Expr.rewriteFirst r c).map fun (c', g) => (.depJoin k l r' c', g)
  | _, _, .letRel _ _ => none
  | _, _, .letRec _ _ _ _ => none
  | _, _, .relRef _ => none
  | _, _, .opaquePlan _ _ => none

/-! ## Composing rules

The minimum needed to chain the decorrelation rules of M3.3 on one plan
(`SPEC.md` §12, target 3); the general `decorrelate` driver is M3.4's. -/

/-- The weaker of two guarantees: what a rewrite certified at `g₁` followed by one
certified at `g₂` certifies (`SPEC.md` §6.5: a chain satisfies the weakest
relation used in it). -/
def Guarantee.weaker : Guarantee → Guarantee → Guarantee
  | .equiv, g => g
  | g, .equiv => g
  | .refines, .refines => .refines
  | _, _ => .refinesRemoveErr

/-- Apply `r₁`, then `r₂` to its result, certifying the weaker of their
guarantees; `r₁`'s result alone when `r₂` does not fire on it. `none` when `r₁`
does not fire. Sound when both rules are (`Rule.andThen_sound`). -/
def Rule.andThen (r₁ r₂ : Rule D) : Rule D := fun p =>
  (r₁ p).map fun (q, g₁) =>
    match r₂ q with
    | some (q', g₂) => (q', g₁.weaker g₂)
    | none => (q, g₁)

/-- Apply `r` to the input of a `project`, keeping its expressions. `none` at any
other node, or when `r` does not fire. Sound when `r` is
(`Rule.atProjectInput_sound`). -/
def Rule.atProjectInput (r : Rule D) : Rule D
  | _, _, .project p es => (r p).map fun (p', g) => (.project p' es, g)
  | _, _, _ => none

/-! ## Drivers

What M3.4's `decorrelate` needs to apply rules anywhere in a plan, repeatedly
(`SPEC.md` §8.2 items 3 and 4). -/

/-- `r₁`, or `r₂` where `r₁` does not fire. Sound when both are
(`Rule.orElse_sound`). -/
def Rule.orElse (r₁ r₂ : Rule D) : Rule D := fun p => (r₁ p).orElse fun _ => r₂ p

/-- `r` where it certifies `.equiv`, and nowhere else. Sound when `r` is
(`Rule.equivOnly_sound`). -/
def Rule.equivOnly (r : Rule D) : Rule D := fun p =>
  match r p with
  | some (q, .equiv) => some (q, .equiv)
  | _ => none

/-- Apply `r` to the first plan in a `Plans` list on which it fires. -/
def Rule.belowPlans (r : Rule D) {Γ : Ctx D} :
    {ss : List (Schema D)} → Plans D Γ ss → Option (Plans D Γ ss × Guarantee)
  | _, .nil => none
  | _, .cons p ps =>
    ((r p).map fun (p', g) => (.cons p' ps, g)).orElse fun _ =>
      (Rule.belowPlans r ps).map fun (ps', g) => (.cons p ps', g)

/-- Apply `r` to the first input plan of a node, from the left, on which it fires:
the input of `filter`, `project`, `distinct`, `limit` and `aggregate`, either side
of a `join`, a set operation and a `depJoin` (its right side included), the bound
plan and body of a `letRel`, the inputs of `letRec`, and the child plans of
`opaquePlan`. It never looks inside an expression, so it never reaches a subquery.
Sound when `r` is (`Rule.below_sound`). -/
def Rule.below (r : Rule D) : Rule D
  | _, _, .filter p e => (r p).map fun (p', g) => (.filter p' e, g)
  | _, _, .project p es => (r p).map fun (p', g) => (.project p' es, g)
  | _, _, .distinct p => (r p).map fun (p', g) => (.distinct p', g)
  | _, _, .limit p keys fetch offset => (r p).map fun (p', g) => (.limit p' keys fetch offset, g)
  | _, _, .aggregate p grp aggs => (r p).map fun (p', g) => (.aggregate p' grp aggs, g)
  | _, _, .window p calls => (r p).map fun (p', g) => (.window p' calls, g)
  | _, _, .join k l r' c =>
    ((r l).map fun (l', g) => (.join k l' r' c, g)).orElse fun _ =>
      (r r').map fun (r'', g) => (.join k l r'' c, g)
  | _, _, .setOp op all l r' =>
    ((r l).map fun (l', g) => (.setOp op all l' r', g)).orElse fun _ =>
      (r r').map fun (r'', g) => (.setOp op all l r'', g)
  | _, _, .depJoin k l r' c =>
    ((r l).map fun (l', g) => (.depJoin k l' r' c, g)).orElse fun _ =>
      (r r').map fun (r'', g) => (.depJoin k l r'' c, g)
  | _, _, .letRel b body =>
    ((r b).map fun (b', g) => (.letRel b' body, g)).orElse fun _ =>
      (r body).map fun (body', g) => (.letRel b body', g)
  | _, _, .letRec all base step body =>
    ((r base).map fun (base', g) => (.letRec all base' step body, g)).orElse fun _ =>
      ((r step).map fun (step', g) => (.letRec all base step' body, g)).orElse fun _ =>
        (r body).map fun (body', g) => (.letRec all base step body', g)
  | _, _, .opaquePlan op ps =>
    (Rule.belowPlans r ps).map fun (ps', g) => (.opaquePlan op ps', g)
  | _, _, _ => none

/-- Apply `r` at the first node, in pre-order, where it fires, descending at most
`fuel` levels of input plans (`Rule.below`). Sound when `r` is
(`Rule.anywhere_sound`). -/
def Rule.anywhere (r : Rule D) : Nat → Rule D
  | 0 => fun _ => none
  | fuel + 1 => Rule.orElse r (Rule.below (Rule.anywhere r fuel))

/-- Apply `r` up to `fuel` times in a row, each time to the previous result,
certifying the weakest guarantee of the steps taken; `none` if `r` does not fire
at all. Sound when `r` is (`Rule.iterate_sound`). -/
def Rule.iterate (r : Rule D) : Nat → Rule D
  | 0 => fun _ => none
  | fuel + 1 => Rule.andThen r (Rule.iterate r fuel)

mutual

/-- Whether a plan holds a `depJoin` among its nodes, looking `fuel` levels of
input plans deep (`Rule.below`'s positions) and answering `true` where the fuel
runs out. -/
def Plan.hasDepJoin {Γ : Ctx D} : Nat → {s : Schema D} → Plan D Γ s → Bool
  | 0, _, _ => true
  | _ + 1, _, .scan _ | _ + 1, _, .values _ | _ + 1, _, .relRef _ => false
  | n + 1, _, .filter p _ | n + 1, _, .project p _ | n + 1, _, .distinct p
  | n + 1, _, .limit p _ _ _ | n + 1, _, .aggregate p _ _ | n + 1, _, .window p _ =>
    Plan.hasDepJoin n p
  | n + 1, _, .join _ l r _ | n + 1, _, .setOp _ _ l r =>
    Plan.hasDepJoin n l || Plan.hasDepJoin n r
  | _ + 1, _, .depJoin _ _ _ _ => true
  | n + 1, _, .letRel b body => Plan.hasDepJoin n b || Plan.hasDepJoin n body
  | n + 1, _, .letRec _ base step body =>
    Plan.hasDepJoin n base || Plan.hasDepJoin n step || Plan.hasDepJoin n body
  | n + 1, _, .opaquePlan _ ps => Plans.hasDepJoin n ps

/-- Whether any plan in a `Plans` list holds a `depJoin`. -/
def Plans.hasDepJoin {Γ : Ctx D} (n : Nat) : {ss : List (Schema D)} → Plans D Γ ss → Bool
  | _, .nil => false
  | _, .cons p ps => Plan.hasDepJoin n p || Plans.hasDepJoin n ps

end

end Sqlemma
