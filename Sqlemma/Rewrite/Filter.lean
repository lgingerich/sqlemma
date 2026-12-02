module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Boolean
public import Sqlemma.Rewrite.Rule

/-!
# Filter rewrite rules

Computable rewrite rules for `Plan.filter` (`SPEC.md` §6.5, §8.1, §12): split,
merge, commutation, literal predicates, through `UNION ALL`, into an inner
join's condition and below one side of it. Each conditional rule checks the
static `errorFree` analysis, and a rule that is `Equiv` only under a side
condition comes in two forms (`SPEC.md` §6.5). The ternary partition is a law
without a rule (`Laws/Filter.lean`). Soundness proofs live in `Laws/Filter.lean`.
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

/-! ## Commuting stacked filters -/

/-- Commute stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` when `b`, the
predicate that moves inward and is then evaluated on every row of `p`, is
statically error-free. Sound at `RefinesRemoveErr` (`filterComm_sound`): `a` is
now evaluated only on the rows `b` keeps. -/
def filterComm : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then some (.filter (.filter p b) a) else none
  | _, _, _ => none

/-- Commute stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` when both
predicates are statically error-free. Sound at `Equiv` (`filterCommEquiv_sound`). -/
def filterCommEquiv : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree && a.errorFree then some (.filter (.filter p b) a) else none
  | _, _, _ => none

/-! ## Literal predicates -/

/-- Drop a filter whose predicate is the literal `TRUE`: `σ[TRUE](p) → p`. Sound
at `Equiv` (`filterTrue_sound`). -/
def filterTrue : Rule D
  | _, _, .filter p e => if e.boolLit? = some true then some p else none
  | _, _, _ => none

/-- Whether a predicate is a literal other than `TRUE`: `FALSE` or `NULL`. -/
def Expr.isRejectLit {Γ : Ctx D} (e : Expr D Γ D.boolTy) : Bool :=
  e.isNullLit || e.boolLit? = some false

/-- Replace a filter whose predicate is the literal `FALSE` or `NULL` by the empty
`values`: `σ[FALSE](p) → ∅`. Sound at `RefinesRemoveErr` (`filterFalse_sound`):
`p` is no longer evaluated, so an error in `p` is removed. -/
def filterFalse : Rule D
  | _, _, .filter _ e => if e.isRejectLit then some (.values .nil) else none
  | _, _, _ => none

/-- `filterFalse` when `p` is statically error-free.
Sound at `Equiv` (`filterFalseEquiv_sound`). -/
def filterFalseEquiv : Rule D
  | _, _, .filter p e => if e.isRejectLit && p.errorFree then some (.values .nil) else none
  | _, _, _ => none

/-! ## Through `UNION ALL` -/

/-- Push a filter into both inputs of a `UNION ALL`:
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)`. Sound at `Equiv` (`filterPushUnion_sound`).
`UNION` without `ALL` is out of stage (`SPEC.md` §2) and does not match. -/
def filterPushUnion : Rule D
  | _, _, .filter (.setOp .union true l r) e =>
    some (.setOp .union true (.filter l e) (.filter r e))
  | _, _, _ => none

/-! ## Into and through an inner join -/

/-- Move a filter into an inner join's condition: `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`
when `e` is statically error-free. Sound at `Equiv` (`filterIntoJoin_sound`).
Without error-freedom it is not a law: `e` would be evaluated on the pairs `c`
rejects. -/
def filterIntoJoin : Rule D
  | _, _, .filter (.join .inner l r c) e =>
    if e.errorFree then some (.join .inner l r (.and c e)) else none
  | _, _, _ => none

/-- Push a filter that reads only the left input below an inner join:
`σ[e](l ⋈[c] r) → σ[e'](l) ⋈[c] r`, where `e'` is `e` over the left schema,
when `e'` is statically error-free. Sound at `RefinesRemoveErr`
(`filterPushJoinLeft_sound`): `c` is now evaluated only on the pairs whose left
row `e'` keeps. -/
def filterPushJoinLeft : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | some e' => if e'.errorFree then some (.join .inner (.filter l e') r c) else none
    | none => none
  | _, _, _ => none

/-- `filterPushJoinLeft` when the join condition `c` is statically error-free too.
Sound at `Equiv` (`filterPushJoinLeftEquiv_sound`). -/
def filterPushJoinLeftEquiv : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree && c.errorFree then some (.join .inner (.filter l e') r c) else none
    | none => none
  | _, _, _ => none

/-- Push a filter that reads only the right input below an inner join:
`σ[e](l ⋈[c] r) → l ⋈[c] σ[e'](r)`, where `e'` is `e` over the right schema,
when `e'` is statically error-free. Sound at `RefinesRemoveErr`
(`filterPushJoinRight_sound`). -/
def filterPushJoinRight : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b))) with
    | some e' => if e'.errorFree then some (.join .inner l (.filter r e') c) else none
    | none => none
  | _, _, _ => none

/-- `filterPushJoinRight` when the join condition `c` is statically error-free too.
Sound at `Equiv` (`filterPushJoinRightEquiv_sound`). -/
def filterPushJoinRightEquiv : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree && c.errorFree then some (.join .inner l (.filter r e') c) else none
    | none => none
  | _, _, _ => none

end Sqlemma
