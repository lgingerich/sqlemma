module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Filter rewrite rules

Computable rewrite rules for `Plan.filter` (`SPEC.md` §6.5, §8.1, §12): split,
merge, commutation, literal predicates, through `UNION ALL`, into an inner
join's condition and below one side of it, below `distinct` and below `project`.
Each rule checks static analyses (`errorFree`, `respectsKeys`) and returns the
strongest `Guarantee` it can certify (`SPEC.md` §6.5, §8.1). The ternary
partition is a law without a rule (`Laws/FilterPartition.lean`). Soundness
proofs live in `Laws/Filter.lean` and, for the rules that push a filter into or
below a join, below `distinct` or below `project`, `Laws/FilterPush.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Split a conjunctive filter `σ[a ∧ b](p)` into `σ[b](σ[a](p))`. Certifies
`.equiv` when `b` is statically error-free, and `.refinesRemoveErr` otherwise
(`filterSplit_sound`), since rows rejected by `a` no longer evaluate `b`. -/
def filterSplit : Rule D
  | _, _, .filter p (.and a b) =>
    some (.filter (.filter p a) b, if b.errorFree then .equiv else .refinesRemoveErr)
  | _, _, _ => none

/-- Merge stacked filters `σ[b](σ[a](p))` into `σ[a ∧ b](p)` when the outer
predicate `b` is statically error-free. Certifies `.equiv` (`filterMerge_sound`).
Without error-freedom on `b`, merging could introduce an error on a row that `a`
originally filtered out. -/
def filterMerge : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then some (.filter p (.and a b), .equiv) else none
  | _, _, _ => none

/-! ## Commuting stacked filters -/

/-- Commute stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` when `b`, the
predicate that moves inward and is then evaluated on every row of `p`, is
statically error-free. Certifies `.equiv` when `a` is statically error-free too,
and `.refinesRemoveErr` otherwise (`filterComm_sound`): `a` is now evaluated
only on the rows `b` keeps. -/
def filterComm : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then
      some (.filter (.filter p b) a, if a.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-! ## Literal predicates -/

/-- Drop a filter whose predicate is the literal `TRUE`: `σ[TRUE](p) → p`.
Certifies `.equiv` (`filterTrue_sound`). -/
def filterTrue : Rule D
  | _, _, .filter p e => if e.boolLit? = some true then some (p, .equiv) else none
  | _, _, _ => none

/-- Replace a filter whose predicate is the literal `FALSE` or `NULL` by the empty
`values`: `σ[FALSE](p) → ∅`. Certifies `.equiv` when `p` is statically
error-free, and `.refinesRemoveErr` otherwise (`filterFalse_sound`): `p` is no
longer evaluated, so an error in `p` is removed. -/
def filterFalse : Rule D
  | _, _, .filter p e =>
    if e.isRejectLit then
      some (.values .nil, if p.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-! ## Through `UNION ALL` -/

/-- Push a filter into both inputs of a `UNION ALL`:
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)`. Certifies `.equiv` (`filterPushUnion_sound`).
`UNION` without `ALL` is out of stage (`SPEC.md` §2) and does not match. -/
def filterPushUnion : Rule D
  | _, _, .filter (.setOp .union true l r) e =>
    some (.setOp .union true (.filter l e) (.filter r e), .equiv)
  | _, _, _ => none

/-! ## Into and through an inner join -/

/-- Move a filter into an inner join's condition: `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`
when `e` is statically error-free. Certifies `.equiv` (`filterIntoJoin_sound`).
Without error-freedom it is not a law: `e` would be evaluated on the pairs `c`
rejects. -/
def filterIntoJoin : Rule D
  | _, _, .filter (.join .inner l r c) e =>
    if e.errorFree then some (.join .inner l r (.and c e), .equiv) else none
  | _, _, _ => none

/-- Push a filter that reads only the left input below an inner join:
`σ[e](l ⋈[c] r) → σ[e'](l) ⋈[c] r`, where `e'` is `e` over the left schema,
when `e'` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e'` statically deterministic, and `.refinesRemoveErr`
otherwise (`filterPushJoinLeft_sound`): `c` is now evaluated only on the pairs
whose left row `e'` keeps. -/
def filterPushJoinLeft : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree then
        some (.join .inner (.filter l e') r c,
          if c.errorFree && e'.deterministic then .equiv else .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-- Push a filter that reads only the right input below an inner join:
`σ[e](l ⋈[c] r) → l ⋈[c] σ[e'](r)`, where `e'` is `e` over the right schema,
when `e'` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e'` statically deterministic, and `.refinesRemoveErr`
otherwise (`filterPushJoinRight_sound`). -/
def filterPushJoinRight : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree then
        some (.join .inner l (.filter r e') c,
          if c.errorFree && e'.deterministic then .equiv else .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-! ## Below `distinct` and `project` -/

/-- Push a filter below `distinct`: `σ[e](δ(p)) → δ(σ[e](p))`. Certifies
`.equiv` when `e` statically respects keys and Boolean grouping keys are
injective (so `e` has the same truth value on every row of a key class), and
`.refines` otherwise (`filterPushDistinct_sound`). -/
def filterPushDistinct : Rule D
  | _, _, .filter (.distinct p) e =>
    some (.distinct (.filter p e), if e.respectsKeys && D.keyIsId D.boolTy then .equiv else .refines)
  | _, _, _ => none

/-- Push a filter below a `project`: `σ[e](π[es](p)) → π[es](σ[e[es]](p))`, where
`e[es]` reads each projected column as its expression (`Sub.ofExprs`). Certifies
`.equiv` when `es` is statically error-free, and `.refinesRemoveErr` otherwise
(`filterPushProject_sound`): `es` is no longer evaluated on the rows the filter
rejects. Fires only when `es` is statically deterministic, since the rewrite
copies it into the predicate. -/
def filterPushProject : Rule D
  | _, _, .filter (.project p es) e =>
    if es.deterministic then
      some (.project (.filter p (e.subst (Sub.ofExprs es))) es,
        if es.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Simplify `v IS NULL → FALSE` and `v IS NOT NULL → TRUE` inside top-level
Boolean connectives when `nn v = true`. Returns `some e'` if at least one
occurrence was eliminated, or `none` if unchanged. -/
def Expr.elimIsNullVar {Γ : Ctx D}
    (nn : {t : D.Ty} → Var Γ t → Bool) :
    {t' : D.Ty} → Expr D Γ t' → Option (Expr D Γ t')
  | _, .isNull (.var v) =>
    if nn v then some (.lit (ofTruth (some false))) else none
  | _, .not e =>
    match e with
    | .isNull (.var v) =>
      if nn v then some (.lit (ofTruth (some true))) else none
    | _ => (e.elimIsNullVar nn).map .not
  | _, .and a b =>
    match a.elimIsNullVar nn, b.elimIsNullVar nn with
    | some a', some b' => some (.and a' b')
    | some a', none => some (.and a' b)
    | none, some b' => some (.and a b')
    | none, none => none
  | _, .or a b =>
    match a.elimIsNullVar nn, b.elimIsNullVar nn with
    | some a', some b' => some (.or a' b')
    | some a', none => some (.or a' b)
    | none, some b' => some (.or a b')
    | none, none => none
  | _, _ => none

/-- Check whether a head-row variable is guaranteed non-`NULL` by `p.notNullWith C`. -/
def Plan.headVarNotNull {Γ : Ctx D} {s : Schema D} (C : List (Constraint D))
    (p : Plan D Γ s) : {t : D.Ty} → Var (.row s :: Γ) t → Bool
  | _, .here c => p.notNullWith C c
  | _, .there _ => false

/-- Eliminate `col IS NULL` / `col IS NOT NULL` checks in a filter predicate
when `p.notNullWith C` guarantees `col` is never `NULL` on any row of `p`.
Certifies `.equiv` (`filterIsNullNotNull_sound`). -/
def filterIsNullNotNull (C : List (Constraint D)) : Rule D
  | _, _, .filter p e =>
    (e.elimIsNullVar (p.headVarNotNull C)).map fun e' => (.filter p e', .equiv)
  | _, _, _ => none

end Sqlemma
