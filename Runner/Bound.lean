import Sqlemma.Core.Plan

/-!
# The resource bound

The runner's one bound on intermediate row counts (`SPEC.md` §9.3, resource
guard). It is computed on the typed plan, so the query guard of
`Runner/Handler.lean` and the comparison skip of `Runner/Falsify/Check.lean` bound
a plan the same way, including a rewritten plan, which has no raw form. The
elaborator translates only (`Runner/Elaborate.lean`): the typed plan has the raw
plan's operators in the same order, its scans name the same tables and its
`values` have the same rows, so the bound is the one the front end's plan
describes.

A subquery is evaluated once per row its expression is evaluated on (`exec`), so
an expression with a subquery adds the rows its subqueries produce over all those
evaluations: the number of rows it is evaluated on times the subquery's own bound.
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- The number of rows of a `values` plan. -/
def Rows.count {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Nat
  | .nil => 0
  | .cons _ rs => Rows.count rs + 1

mutual

/-- The largest row count the subqueries of one evaluation of an expression
produce, given each table's size: `0` without a subquery. A quantifier's
predicate is evaluated once per row of its subquery. -/
def Expr.subBound (size : String → Nat) {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Nat
  | _, .var _ | _, .lit _ => 0
  | _, .call _ es => Exprs.subBound size es
  | _, .and a b | _, .or a b | _, .coalesce a b | _, .eq a b | _, .notDistinct a b =>
    max (Expr.subBound size a) (Expr.subBound size b)
  | _, .not a | _, .isNull a => Expr.subBound size a
  | _, .ite c a b =>
    max (Expr.subBound size c) (max (Expr.subBound size a) (Expr.subBound size b))
  | _, .scalar _ q => (Plan.rowBound size q).2
  | _, .quant _ q e =>
    let (n, m) := Plan.rowBound size q
    max m (n * Expr.subBound size e)

/-- `Expr.subBound` over a list of expressions: the largest. -/
def Exprs.subBound (size : String → Nat) {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Nat
  | _, .nil => 0
  | _, .cons e es => max (Expr.subBound size e) (Exprs.subBound size es)

/-- `Expr.subBound` over the rows of a `values` plan: the largest. -/
def Rows.subBound (size : String → Nat) {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → Nat
  | _, .nil => 0
  | _, .cons es rs => max (Exprs.subBound size es) (Rows.subBound size rs)

/-- An upper bound on the row count of a plan's output, and the largest such bound
over its nodes and the subqueries of their expressions, given each table's size.
A scan has its table's size, `values` its row count, a join the product of its
inputs, a union the sum; `filter`, `project` and `distinct` have their input's
bound. An expression evaluated on `n` rows adds `n` times its `Expr.subBound`. -/
def Plan.rowBound (size : String → Nat) {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Nat × Nat
  | _, .scan t => (size t.name, size t.name)
  | _, .values rs => (Rows.count rs, max (Rows.count rs) (Rows.subBound size rs))
  | _, .filter p e =>
    let (n, m) := Plan.rowBound size p
    (n, max m (n * Expr.subBound size e))
  | _, .project p es =>
    let (n, m) := Plan.rowBound size p
    (n, max m (n * Exprs.subBound size es))
  | _, .distinct p => Plan.rowBound size p
  | _, .join .inner l r c =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    (a * b, max (a * b) (max (max ma mb) (a * b * Expr.subBound size c)))
  | _, .join .left l r c =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    let out := a * max b 1
    (out, max out (max (max ma mb) (a * b * Expr.subBound size c)))
  | _, .join .full l r c =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    let out := max (a * b) (a + b)
    (out, max out (max (max ma mb) (a * b * Expr.subBound size c)))
  | _, .setOp .union _ l r =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    (a + b, max (a + b) (max ma mb))
  | _, .setOp .intersect _ l r =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    let out := min a b
    (out, max out (max ma mb))
  | _, .setOp .except _ l r =>
    let (a, ma) := Plan.rowBound size l
    let (_, mb) := Plan.rowBound size r
    (a, max a (max ma mb))
  | _, .limit p _ fetch offset =>
    let (n, m) := Plan.rowBound size p
    let after := n - offset
    let out := match fetch with | some k => min k after | none => after
    (out, max out m)
  | _, .aggregate p .scalar _ =>
    let (_, m) := Plan.rowBound size p
    (1, max 1 m)
  | _, .aggregate p (.keys _) _ =>
    Plan.rowBound size p

end

end Sqlemma.Runner
