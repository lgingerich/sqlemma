module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Rewrite.Rule

/-!
# Set-operation rewrite rules

Computable rewrite rules for `UNION DISTINCT`, `INTERSECT [ALL]`, and
`EXCEPT [ALL]` (`SPEC.md` §6.5, §8.1, §12). (`UNION ALL` rules live in
`Rewrite/Union.lean`.)

Soundness proofs live in `Laws/SetOp.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Commute `UNION DISTINCT`: `l ∪_d r → r ∪_d l`. Certifies `.equiv`
(`unionDistinctComm_sound`). -/
def unionDistinctComm : Rule D
  | _, _, .setOp .union false l r => some (.setOp .union false r l, .equiv)
  | _, _, _ => none

/-- Right-associate `UNION DISTINCT`: `(a ∪_d b) ∪_d c → a ∪_d (b ∪_d c)`.
Certifies `.equiv` (`unionDistinctAssoc_sound`). -/
def unionDistinctAssoc : Rule D
  | _, _, .setOp .union false (.setOp .union false a b) c =>
    some (.setOp .union false a (.setOp .union false b c), .equiv)
  | _, _, _ => none

/-- Simplify `UNION DISTINCT` with an empty `values` on either side:
`p ∪_d ∅ → δ(p)` and `∅ ∪_d p → δ(p)`. Certifies `.equiv`
(`unionDistinctEmpty_sound`). -/
def unionDistinctEmpty : Rule D
  | _, _, .setOp .union false p (.values .nil) => some (.distinct p, .equiv)
  | _, _, .setOp .union false (.values .nil) p => some (.distinct p, .equiv)
  | _, _, _ => none

/-- Commute `INTERSECT` (`ALL` or `DISTINCT`): `l ∩ r → r ∩ l`. Certifies
`.equiv` (`intersectComm_sound`). -/
def intersectComm : Rule D
  | _, _, .setOp .intersect all l r => some (.setOp .intersect all r l, .equiv)
  | _, _, _ => none

/-- Right-associate `INTERSECT` (`ALL` or `DISTINCT`):
`(a ∩ b) ∩ c → a ∩ (b ∩ c)`. Certifies `.equiv` (`intersectAssoc_sound`). -/
def intersectAssoc : Rule D
  | _, _, .setOp .intersect all (.setOp .intersect all' a b) c =>
    if all == all' then
      some (.setOp .intersect all a (.setOp .intersect all b c), .equiv)
    else none
  | _, _, _ => none

/-- Empty annihilator for `INTERSECT` (`ALL` or `DISTINCT`) on either side:
`p ∩ ∅ → ∅` and `∅ ∩ p → ∅`. Certifies `.equiv` when `p` is statically
error-free, and `.refinesRemoveErr` otherwise (`intersectEmpty_sound`). -/
def intersectEmpty : Rule D
  | _, _, .setOp .intersect _ p (.values .nil) =>
    if p.errorFree then some (.values .nil, .equiv)
    else if p.terminates then some (.values .nil, .refinesRemoveErr)
    else none
  | _, _, .setOp .intersect _ (.values .nil) p =>
    if p.errorFree then some (.values .nil, .equiv)
    else if p.terminates then some (.values .nil, .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Empty right identity for `EXCEPT`:
* `EXCEPT ALL`: `p \ ∅ → p`, certifying `.equiv` when every column of `s` has
  injective grouping keys (`s.all D.keyIsId`), and `.refines` otherwise (when
  `gkey` is non-injective, `IsExceptRep` may pick any key-equal representative
  from `p`);
* `EXCEPT DISTINCT`: `p \_d ∅ → δ(p)`, certifying `.equiv` for every dialect.
(`exceptEmptyRight_sound`). -/
def exceptEmptyRight : Rule D
  | _, s, .setOp .except true p (.values .nil) =>
    some (p, if s.all D.keyIsId then .equiv else .refines)
  | _, _, .setOp .except false p (.values .nil) =>
    some (.distinct p, .equiv)
  | _, _, _ => none

/-- Empty left annihilator for `EXCEPT` (`ALL` or `DISTINCT`): `∅ \ p → ∅`.
Certifies `.equiv` when `p` is statically error-free, and `.refinesRemoveErr`
otherwise (`exceptEmptyLeft_sound`). -/
def exceptEmptyLeft : Rule D
  | _, _, .setOp .except _ (.values .nil) p =>
    if p.errorFree then some (.values .nil, .equiv)
    else if p.terminates then some (.values .nil, .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- `UNION DISTINCT` self-idempotence: `p ∪_d p → δ(p)`. Certifies `.equiv` when
`p` is statically deterministic, and `.refines` otherwise
(`unionDistinctSelf_sound`). -/
def unionDistinctSelf : Rule D
  | _, _, .setOp .union false l r =>
    if l = r then some (.distinct l, if l.deterministic then .equiv else .refines) else none
  | _, _, _ => none

/-- `INTERSECT DISTINCT` self-idempotence: `p ∩_d p → δ(p)`. Certifies `.equiv`
when `p` is statically deterministic, and `.refines` otherwise
(`intersectDistinctSelf_sound`). -/
def intersectDistinctSelf : Rule D
  | _, _, .setOp .intersect false l r =>
    if l = r then some (.distinct l, if l.deterministic then .equiv else .refines) else none
  | _, _, _ => none

/-- `EXCEPT` (`ALL` or `DISTINCT`) self-cancellation: `p \ p → ∅`. Certifies
`.equiv` when `p` is statically error-free and deterministic, and
`.refinesRemoveErr` otherwise (`exceptSelf_sound`). -/
def exceptSelf : Rule D
  | _, _, .setOp .except _ l r =>
    if l = r then
      if l.errorFree && l.deterministic then some (.values .nil, .equiv)
      else if l.terminates then some (.values .nil, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- Absorb a redundant `DISTINCT` child into a `DISTINCT` set operation
(`UNION DISTINCT`, `INTERSECT DISTINCT`, `EXCEPT DISTINCT`):
`δ(l) op_d r → l op_d r` and `l op_d δ(r) → l op_d r`.
Certifies `.equiv` (`distinctSetOpAbsorb_sound`). -/
def distinctSetOpAbsorb : Rule D
  | _, _, .setOp op false l r =>
    match l, r with
    | .distinct l', _ => some (.setOp op false l' r, .equiv)
    | _, .distinct r' => some (.setOp op false l r', .equiv)
    | _, _ => none
  | _, _, _ => none

end Sqlemma
