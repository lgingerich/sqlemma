module

public import Sqlemma.Core.Plan

/-!
# Rewrite rule type

Every rewrite rule is a computable, schema-preserving partial function on plans
(`SPEC.md` §3 decision 4, §8.1). Rules live in `Rewrite/` and import no Mathlib;
each rule's soundness proof lives in the matching module under `Laws/`.
-/

@[expose] public section

namespace Sqlemma

/-- A schema-preserving rewrite rule on plans (`SPEC.md` §8.1). Returning `none`
means the rule does not apply. -/
abbrev Rule (D : Dialect) := ∀ {Γ : Ctx D} {s : Schema D}, Plan D Γ s → Option (Plan D Γ s)

end Sqlemma
