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
  eqIsKeyEq_spec : ∀ (t : D.Ty),
    D.eqIsKeyEq t = true → ∀ (x y : D.Val t),
      D.evalEq t x y = .ok (some (decide (D.gkey t x = D.gkey t y)))
  keyIsId_spec : ∀ (t : D.Ty),
    D.keyIsId t = true → ∀ (x y : D.Val t), D.gkey t x = D.gkey t y → x = y

namespace LawfulDialect

variable {D : Dialect} [LawfulDialect D]

/-- Every value compares equal to itself under `D.cmp`. -/
theorem cmp_refl (t : D.Ty) (x : D.Val t) : D.cmp t x x = .eq := by
  have h := cmp_swap (D := D) t x x
  cases hcmp : D.cmp t x x <;> simp only [hcmp, Ordering.swap] at h ⊢ <;> cases h

/-- `D.cmp t` is total: for any two values, at least one is `≤` the other. -/
theorem cmp_le_total (t : D.Ty) (x y : D.Val t) :
    D.cmp t x y ≠ .gt ∨ D.cmp t y x ≠ .gt := by
  have h := cmp_swap (D := D) t x y
  cases hcmp : D.cmp t x y
  · left; decide
  · left; decide
  · right
    simp only [hcmp, Ordering.swap] at h
    rw [← h]
    decide

end LawfulDialect

end Sqlemma
