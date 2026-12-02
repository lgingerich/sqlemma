module

public import Sqlemma.Rewrite.Rule

/-!
# `DISTINCT` rewrite rules

Computable rewrite rules for `Plan.distinct` (`SPEC.md` §6.5, §8.1, §12):
idempotence and `DISTINCT` over a `values` of at most one row, which has no
duplicates to remove. Removing `distinct` over a unique key needs the key analyses
of M2.

Soundness proofs live in `Laws/Distinct.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Drop a `distinct` directly over another: `δ(δ(p)) → δ(p)`. Certifies `.equiv`
(`distinctIdem_sound`) for every dialect, also one whose grouping keys are not
injective. -/
def distinctIdem : Rule D
  | _, _, .distinct (.distinct p) => some (.distinct p, .equiv)
  | _, _, _ => none

/-- Drop a `distinct` over a `values` of zero rows or one row: `δ(∅) → ∅` and
`δ(VALUES (es)) → VALUES (es)`. Certifies `.equiv` (`distinctValues_sound`). A
`values` of two rows is not matched: its rows may share a key. -/
def distinctValues : Rule D
  | _, _, .distinct (.values .nil) => some (.values .nil, .equiv)
  | _, _, .distinct (.values (.cons es .nil)) => some (.values (.cons es .nil), .equiv)
  | _, _, _ => none

end Sqlemma
