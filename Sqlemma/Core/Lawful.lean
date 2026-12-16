module

public import Sqlemma.Core.Dialect

/-!
# Lawful dialects

A `Dialect` (`Core/Dialect.lean`) is pure data. `LawfulDialect D` states the
properties a dialect must satisfy for the rewrite laws and query sorting
semantics to hold (`SPEC.md` §5):

* `ofBool` and `toBool` are inverse;
* `cmp t` is a total preorder at every type `t` (oriented and transitive on
  `≤ := (· ≠ .gt)`);
* each Boolean flag (`opStrict`, `opErrorFree`, `eqIsKeyEq`, `keyIsId`) implies
  its corresponding semantic property.

This module holds the Core (M1) obligations only; the aggregate obligations of
`SPEC.md` §5 arrive with M2.
-/

@[expose] public section

namespace Sqlemma

/-- Whether a runtime argument row `xs` agrees with every statically known literal
in `lits` (`some v` constrains that argument to `v`; `none` allows any value). -/
def Row.matchesLitOpts {D : Dialect} :
    {args : Schema D} → HList (fun t => Option (Option (D.Val t))) args → Row D args → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons none lits, .cons _ xs => Row.matchesLitOpts lits xs
  | _ :: _, .cons (some v) lits, .cons x xs => x = v ∧ Row.matchesLitOpts lits xs

/-- Semantic lawfulness of a SQL dialect (`SPEC.md` §5), Core obligations.

* `toBool_ofBool` and `ofBool_toBool` state that `D.ofBool` and `D.toBool` form
  a bijection between `Bool` and `D.Val D.boolTy`.
* `cmp_swap` and `cmp_le_trans` state that `D.cmp t` is a total preorder:
  `x ≤ y := (D.cmp t x y ≠ .gt)` is reflexive, total and transitive, with
  strict part `D.cmp t x y = .lt` and indifference `D.cmp t x y = .eq`.
* `opStrict_spec` states that an operator with `opStrict f = true` returns
  `NULL` (without failing) whenever any argument is `NULL`.
* `opErrorFree_spec` states that an operator with `opErrorFree f = true` never
  returns `.error ()`.
* `eqIsKeyEq_spec` states that at a type with `eqIsKeyEq t = true`, SQL `=` on
  non-null values succeeds and coincides with grouping-key equality.
* `keyIsId_spec` states that at a type with `keyIsId t = true`, `D.gkey t` is
  injective. -/
class LawfulDialect (D : Dialect) : Prop where
  toBool_ofBool : ∀ b : Bool, D.toBool (D.ofBool b) = b
  ofBool_toBool : ∀ v : D.Val D.boolTy, D.ofBool (D.toBool v) = v
  cmp_swap : ∀ (t : D.Ty) (x y : D.Val t), (D.cmp t x y).swap = D.cmp t y x
  cmp_le_trans : ∀ (t : D.Ty) (x y z : D.Val t),
    D.cmp t x y ≠ .gt → D.cmp t y z ≠ .gt → D.cmp t x z ≠ .gt
  opStrict_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.Op args ret),
    D.opStrict f = true → ∀ (env : D.Env) (xs : Row D args),
      Row.hasNull xs = true → D.evalOp env f xs = .ok none
  opErrorFree_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.Op args ret),
    D.opErrorFree f = true → ∀ (env : D.Env) (xs : Row D args),
      D.evalOp env f xs ≠ .error ()
  opErrorFreeArgs_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.Op args ret)
    (lits : HList (fun t => Option (Option (D.Val t))) args),
    D.opErrorFreeArgs f lits = true →
    ∀ (env : D.Env) (xs : Row D args),
      Row.matchesLitOpts lits xs → D.evalOp env f xs ≠ .error ()
  constFoldOp_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.Op args ret)
    (xs : Row D args) (v : Option (D.Val ret)),
    D.constFoldOp f xs = some v → ∀ (env : D.Env), D.evalOp env f xs = .ok v
  isNotEqOp_spec : ∀ {t : D.Ty} (f : D.Op [t, t] D.boolTy),
    D.isNotEqOp f = true → ∀ (env : D.Env) (x y : Option (D.Val t)),
      D.evalOp env f (.cons x (.cons y .nil)) =
        match x, y with
        | some a, some b => (D.evalEq t a b).map fun r => ofTruth (r.map (! ·))
        | _, _ => .ok none
  eqIsKeyEq_spec : ∀ (t : D.Ty),
    D.eqIsKeyEq t = true → ∀ (x y : D.Val t),
      D.evalEq t x y = .ok (some (decide (D.gkey t x = D.gkey t y)))
  keyIsId_spec : ∀ (t : D.Ty),
    D.keyIsId t = true → ∀ (x y : D.Val t), D.gkey t x = D.gkey t y → x = y
  evalAgg_nil : ∀ {args : Schema D} {ret : D.Ty} (env : D.Env) (f : D.AggOp args ret),
    D.evalAgg env f [] = .ok (D.aggOnEmpty f)
  aggPermInvariant_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.AggOp args ret),
    D.aggPermInvariant f = true → ∀ (env : D.Env) (xs ys : List (Row D args)),
      xs.Perm ys → D.evalAgg env f xs = D.evalAgg env f ys
  aggDupInsensitive_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.AggOp args ret),
    D.aggDupInsensitive f = true → ∀ (env : D.Env) (xs ys : List (Row D args)),
      (∀ r, r ∈ xs ↔ r ∈ ys) → D.evalAgg env f xs = D.evalAgg env f ys
  aggErrorFree_spec : ∀ {args : Schema D} {ret : D.Ty} (f : D.AggOp args ret),
    D.aggErrorFree f = true → ∀ (env : D.Env) (xs : List (Row D args)),
      D.evalAgg env f xs ≠ .error ()

end Sqlemma
