module

public import Sqlemma.Rewrite.Rule

/-!
# `UNION ALL` rewrite rules

Computable rewrite rules for `Plan.setOp .union true`, `UNION ALL`
(`SPEC.md` §6.5, §8.1, §12): commutation, reassociation and the empty identity.
Every rule matches `UNION ALL` only: `UNION` without `ALL` is the `DISTINCT` form
of M2, which `exec` already evaluates but no law covers until its stage
(`SPEC.md` §2).

Soundness proofs live in `Laws/Union.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Commute a `UNION ALL`: `l ∪ r → r ∪ l`. Certifies `.equiv` (`unionComm_sound`). -/
def unionComm : Rule D
  | _, _, .setOp .union true l r => some (.setOp .union true r l, .equiv)
  | _, _, _ => none

/-- Right-associate a `UNION ALL`: `(a ∪ b) ∪ c → a ∪ (b ∪ c)`. Certifies
`.equiv` (`unionAssoc_sound`). -/
def unionAssoc : Rule D
  | _, _, .setOp .union true (.setOp .union true a b) c =>
    some (.setOp .union true a (.setOp .union true b c), .equiv)
  | _, _, _ => none

/-- Drop an empty `values` input of a `UNION ALL`, on either side:
`p ∪ ∅ → p` and `∅ ∪ p → p`. Certifies `.equiv` (`unionEmpty_sound`). -/
def unionEmpty : Rule D
  | _, _, .setOp .union true p (.values .nil) => some (p, .equiv)
  | _, _, .setOp .union true (.values .nil) p => some (p, .equiv)
  | _, _, _ => none

end Sqlemma
