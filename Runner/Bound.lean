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
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- The number of rows of a `values` plan. -/
def Rows.count {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Nat
  | .nil => 0
  | .cons _ rs => Rows.count rs + 1

/-- An upper bound on the row count of a plan's output, and the largest such bound
over its nodes, given each table's size. A scan has its table's size, `values` its
row count, a join the product of its inputs, a union the sum; `filter`, `project`
and `distinct` have their input's bound. -/
def Plan.rowBound (size : String → Nat) {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Nat × Nat
  | _, .scan t => (size t.name, size t.name)
  | _, .values rs => (Rows.count rs, Rows.count rs)
  | _, .filter p _ => Plan.rowBound size p
  | _, .project p _ => Plan.rowBound size p
  | _, .distinct p => Plan.rowBound size p
  | _, .join .inner l r _ =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    (a * b, max (a * b) (max ma mb))
  | _, .join .left l r _ =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    let out := a * max b 1
    (out, max out (max ma mb))
  | _, .join .full l r _ =>
    let (a, ma) := Plan.rowBound size l
    let (b, mb) := Plan.rowBound size r
    let out := max (a * b) (a + b)
    (out, max out (max ma mb))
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

end Sqlemma.Runner
