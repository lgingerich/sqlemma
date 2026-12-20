import Sqlemma.Core.Exec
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
The right side of a `depJoin` is likewise evaluated once per left row.

The bound of each relation variable in scope is passed down as `rels`, one entry
per binding of the context, innermost first (a row frame's entry is unused).
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- The number of rows of a `values` plan. -/
def Rows.count {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Nat
  | .nil => 0
  | .cons _ rs => Rows.count rs + 1

/-- The position of a relation variable's binding in its context, innermost
first. -/
def RelVar.index {Γ : Ctx D} {s : Schema D} : RelVar Γ s → Nat
  | .here => 0
  | .there v => RelVar.index v + 1

mutual

/-- The largest row count the subqueries of one evaluation of an expression
produce, given each table's size and each relation variable's bound: `0` without
a subquery. A quantifier's predicate is evaluated once per row of its subquery. -/
def Expr.subBound (size : String → Nat) {Γ : Ctx D} (rels : List Nat) :
    {t : D.Ty} → Expr D Γ t → Nat
  | _, .var _ | _, .lit _ => 0
  | _, .call _ es => Exprs.subBound size rels es
  | _, .and a b | _, .or a b | _, .coalesce a b | _, .eq a b | _, .notDistinct a b =>
    max (Expr.subBound size rels a) (Expr.subBound size rels b)
  | _, .not a | _, .isNull a => Expr.subBound size rels a
  | _, .ite c a b =>
    max (Expr.subBound size rels c) (max (Expr.subBound size rels a) (Expr.subBound size rels b))
  | _, .scalar _ q => (Plan.rowBound size rels q).2
  | _, .quant _ q e =>
    let (n, m) := Plan.rowBound size rels q
    max m (n * Expr.subBound size (0 :: rels) e)
  | _, .opaqueOp _ es => Exprs.subBound size rels es

/-- `Expr.subBound` over a list of expressions: the largest. -/
def Exprs.subBound (size : String → Nat) {Γ : Ctx D} (rels : List Nat) :
    {ts : Schema D} → Exprs D Γ ts → Nat
  | _, .nil => 0
  | _, .cons e es => max (Expr.subBound size rels e) (Exprs.subBound size rels es)

/-- `Expr.subBound` over the rows of a `values` plan: the largest. -/
def Rows.subBound (size : String → Nat) {Γ : Ctx D} (rels : List Nat) :
    {s : Schema D} → Rows D Γ s → Nat
  | _, .nil => 0
  | _, .cons es rs => max (Exprs.subBound size rels es) (Rows.subBound size rels rs)

/-- An upper bound on the row count of a plan's output, and the largest such bound
over its nodes and the subqueries of their expressions, given each table's size
and each relation variable's bound (`rels`). A scan has its table's size, `values`
its row count, a join the product of its inputs (a kind that outputs at most one
row per left row, the left's count), a union the sum; `filter`, `project` and
`distinct` have their input's bound. An expression evaluated on `n` rows adds `n`
times its `Expr.subBound`, and a `depJoin`'s right side adds the left's count
times its own bound. `letRel` binds its first plan's bound for `relRef`. -/
def Plan.rowBound (size : String → Nat) {Γ : Ctx D} (rels : List Nat) :
    {s : Schema D} → Plan D Γ s → Nat × Nat
  | _, .scan t => (size t.name, size t.name)
  | _, .values rs => (Rows.count rs, max (Rows.count rs) (Rows.subBound size rels rs))
  | _, .filter p e =>
    let (n, m) := Plan.rowBound size rels p
    (n, max m (n * Expr.subBound size (0 :: rels) e))
  | _, .project p es =>
    let (n, m) := Plan.rowBound size rels p
    (n, max m (n * Exprs.subBound size (0 :: rels) es))
  | _, .distinct p => Plan.rowBound size rels p
  | _, .join k l r c =>
    let (a, ma) := Plan.rowBound size rels l
    let (b, mb) := Plan.rowBound size rels r
    let out := match k with
      | .inner => a * b
      | .left => a * max b 1
      | .full => max (a * b) (a + b)
      | .semi | .anti | .antiNA | .mark | .mark2 | .single => a
    (out, max out (max (max ma mb) (a * b * Expr.subBound size (0 :: rels) c)))
  | _, .depJoin k l r c =>
    let (a, ma) := Plan.rowBound size rels l
    let (b, mb) := Plan.rowBound size (0 :: rels) r
    let out := match k with
      | .inner => a * b
      | .left => a * max b 1
      | .semi | .anti | .antiNA | .mark | .mark2 | .single => a
    (out, max out (max (max ma (a * mb)) (a * b * Expr.subBound size (0 :: rels) c)))
  | _, .setOp .union _ l r =>
    let (a, ma) := Plan.rowBound size rels l
    let (b, mb) := Plan.rowBound size rels r
    (a + b, max (a + b) (max ma mb))
  | _, .setOp .intersect _ l r =>
    let (a, ma) := Plan.rowBound size rels l
    let (b, mb) := Plan.rowBound size rels r
    let out := min a b
    (out, max out (max ma mb))
  | _, .setOp .except _ l r =>
    let (a, ma) := Plan.rowBound size rels l
    let (_, mb) := Plan.rowBound size rels r
    (a, max a (max ma mb))
  | _, .limit p _ fetch offset =>
    let (n, m) := Plan.rowBound size rels p
    let after := n - offset
    let out := match fetch with | some k => min k after | none => after
    (out, max out m)
  | _, .aggregate p .scalar _ =>
    let (_, m) := Plan.rowBound size rels p
    (1, max 1 m)
  | _, .aggregate p (.keys _) _ =>
    Plan.rowBound size rels p
  | _, .window p _ =>
    Plan.rowBound size rels p
  | _, .letRel b body =>
    let (n, mb) := Plan.rowBound size rels b
    let (out, m) := Plan.rowBound size (n :: rels) body
    (out, max mb m)
  | _, .letRec _ base step body =>
    let (n, mb) := Plan.rowBound size rels base
    let (sn, ms) := Plan.rowBound size (n :: rels) step
    let fixed :=
      if n == 0 then 0
      else if sn == 0 then n
      else n + defaultRecFuel * sn
    let stepPeak := if n == 0 then mb else max mb (defaultRecFuel * ms)
    let (out, m) := Plan.rowBound size (fixed :: rels) body
    (out, max fixed (max stepPeak m))
  | _, .relRef v =>
    let n := rels.getD (RelVar.index v) 0
    (n, n)
  | _, .opaquePlan _ ps => Plans.rowBound size rels ps

/-- `Plan.rowBound` over a list of input plans. -/
def Plans.rowBound (size : String → Nat) {Γ : Ctx D} (rels : List Nat) :
    {ss : List (Schema D)} → Plans D Γ ss → Nat × Nat
  | _, .nil => (0, 0)
  | _, .cons p ps =>
    let (a, ma) := Plan.rowBound size rels p
    let (b, mb) := Plans.rowBound size rels ps
    (a + b, max (a + b) (max ma mb))

end

end Sqlemma.Runner
