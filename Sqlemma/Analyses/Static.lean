module

public import Sqlemma.Core.Plan

/-!
# Static analyses

Computable analyses on expressions and plans (`SPEC.md` §7). Each analysis is a
total, structurally recursive function importing no Mathlib; its soundness proof
against `eval` lives in `Analyses/Sound.lean`.

Currently provides expression error-freedom (`Expr.errorFree`, `Exprs.errorFree`)
needed by the M1 Step 4 rules; `Plan.errorFree`, `notNull`, `nullRejects` and
`respectsKeys` arrive in Step 5.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

mutual

/-- Whether an expression is guaranteed never to raise a runtime error
(`SPEC.md` §7).

Conservative simplifications (each is sound and can be tightened later):
* `ite` and `coalesce` require all subexpressions to be error-free, rather than
  ignoring dead branches or checking `notNull` on the first argument of `coalesce`.
* `eq` requires `D.eqIsKeyEq t = true`, since `LawfulDialect` does not currently
  have a separate error-freedom flag for `evalEq` at non-`eqIsKeyEq` types. -/
def Expr.errorFree {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .call f es => D.opErrorFree f && es.errorFree
  | _, .and a b => a.errorFree && b.errorFree
  | _, .or a b => a.errorFree && b.errorFree
  | _, .not a => a.errorFree
  | _, .ite c a b => c.errorFree && a.errorFree && b.errorFree
  | _, .coalesce a b => a.errorFree && b.errorFree
  | _, .isNull a => a.errorFree
  | _, .eq (t := t) a b => D.eqIsKeyEq t && a.errorFree && b.errorFree
  | _, .notDistinct a b => a.errorFree && b.errorFree

/-- Whether every expression in a list is guaranteed never to raise a runtime error. -/
def Exprs.errorFree {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => true
  | _, .cons e es => e.errorFree && es.errorFree

end

end Sqlemma
