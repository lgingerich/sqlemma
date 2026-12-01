module

public import Sqlemma.Analyses.Static
public import Sqlemma.Rewrite.Rule

/-!
# Filter rewrite rules

Computable rewrite rules for `Plan.filter` (`SPEC.md` §6.5, §8.1, §12).
Soundness proofs live in `Laws/Filter.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Split a conjunctive filter `σ[a ∧ b](p)` into `σ[b](σ[a](p))`.
Unconditionally sound at `RefinesRemoveErr` (`filterSplit_sound`), since rows
rejected by `a` no longer evaluate `b`. -/
def filterSplit : Rule D
  | _, _, .filter p (.and a b) => some (.filter (.filter p a) b)
  | _, _, _ => none

/-- Split a conjunctive filter `σ[a ∧ b](p)` into `σ[b](σ[a](p))` when `b` is
statically error-free. Sound at `Equiv` (`filterSplitEquiv_sound`). -/
def filterSplitEquiv : Rule D
  | _, _, .filter p (.and a b) =>
    if b.errorFree then some (.filter (.filter p a) b) else none
  | _, _, _ => none

/-- Merge stacked filters `σ[b](σ[a](p))` into `σ[a ∧ b](p)` when the outer
predicate `b` is statically error-free. Sound at `Equiv` (`filterMerge_sound`).
Without error-freedom on `b`, merging could introduce an error on a row that `a`
originally filtered out. -/
def filterMerge : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then some (.filter p (.and a b)) else none
  | _, _, _ => none

end Sqlemma
