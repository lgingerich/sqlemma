module

public import Sqlemma.Analyses.Unique
public import Sqlemma.Rewrite.Rule

/-!
# `DISTINCT` rewrite rules

Computable rewrite rules for `Plan.distinct` (`SPEC.md` §6.5, §8.1, §12):
idempotence, `DISTINCT` over a `values` of at most one row, and dropping
`DISTINCT` over any plan whose full row is already a unique key under
constraints `C`.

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

/-- Drop a `distinct` over a plan whose columns already form a unique key under
constraints `C`: `δ(p) → p` when `p.uniqueKeys C (Cols.id s) = true`. Certifies
`.equiv` (`distinctUnique_sound`). -/
def distinctUnique (C : List (Constraint D)) : Rule D
  | _, s, .distinct p =>
    if p.uniqueKeys C (Cols.id s) then some (p, .equiv) else none
  | _, _, _ => none

end Sqlemma
