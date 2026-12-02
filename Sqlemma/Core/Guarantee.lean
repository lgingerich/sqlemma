module

/-!
# Semantic guarantees

The three nested semantic guarantees a rewrite rule can certify (`SPEC.md` §6.5):

* `equiv`: the rewritten outcome set equals the original (`O₂ = O₁`);
* `refines`: the rewritten outcome set is a subset of the original (`O₂ ⊆ O₁`);
* `refinesRemoveErr`: whenever the original cannot fail, the rewritten outcome
  set is a subset of the original (`.error () ∉ O₁ → O₂ ⊆ O₁`).

`Guarantee` lives in the compute layer (`SqlemmaRuntime`) so rewrite rules can
return the strongest guarantee they certify (`Plan → Option (Plan × Guarantee)`)
without depending on `Core/Semantics.lean` or Mathlib. Its semantic meaning is
given by `Outcomes.Rel` in `Core/Semantics.lean`.
-/

@[expose] public section

namespace Sqlemma

/-- The three nested semantic guarantees a rewrite rule can satisfy (`SPEC.md` §6.5). -/
inductive Guarantee where
  /-- Indistinguishable: the rewritten outcome set equals the original (`O₂ = O₁`). -/
  | equiv
  /-- Choice refinement: the rewritten outcome set is a subset of the original (`O₂ ⊆ O₁`). -/
  | refines
  /-- Error-removing refinement: whenever the original cannot fail, the rewritten
  outcome set is a subset of the original (`.error () ∉ O₁ → O₂ ⊆ O₁`). -/
  | refinesRemoveErr
  deriving DecidableEq, Repr

end Sqlemma
