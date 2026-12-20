module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Join rewrite rules

Computable rewrite rules for `Plan.join` (`SPEC.md` §6.5, §8.1, §12): inner join
commutation, inner join association in both directions, and condition
simplification. Rules that permute or reassociate columns restore the original
schema with an outer `project` (`SPEC.md` §4.3, §8.1), so no schema casts are
needed. Each rule returns the strongest `Guarantee` it can certify.

Condition simplification is the Boolean rules of `Rewrite/Boolean.lean` applied
to the condition through `Plan.rewriteExpr`, together with the two rules here: a
condition that is a literal other than `TRUE` empties the join (`joinFalse`), and
a conjunct leaves the condition as a filter above the join (`joinCondSplit`), from
where the filter rules push it below one side.

Soundness proofs live in `Laws/Join.lean` and, for association,
`Laws/JoinAssoc.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Commute an inner join `l ⋈[c] r` into `π[swap](r ⋈[c'] l)`, restoring the
original column layout `a ++ b`. Unconditionally certifies `.equiv`
(`joinComm_sound`). -/
def joinComm : Rule D
  | _, _, .join .inner (a := a) (b := b) l r c =>
    some (.project
      (.join .inner r l (c.rename (Ren.mapHead Col.swap)))
      (Exprs.ofCols (Cols.swap a b)), .equiv)
  | _, _, _ => none

/-- Right-associate an inner join `(p ⋈[c₁] q) ⋈[c₂] r` into
`π[assocRight](p ⋈[c₁'] (q ⋈[c₂'] r))` when `c₂` does not reference `p`'s
columns and is statically error-free, and both conditions are statically
deterministic. Certifies `.equiv` when `c₁` is statically
error-free too, and `.refinesRemoveErr` otherwise (`joinAssocRight_sound`),
since `c₁` moves outward and may be evaluated on fewer pairs when `r` or
`q ⋈[c₂'] r` is empty. -/
def joinAssocRight : Rule D
  | _, _, .join .inner (.join .inner (a := a) (b := b) p q c₁) (b := d) r c₂ =>
    match c₂.renameOpt (PRen.mapHead Col.dropLeftAssoc) with
    | some c₂' =>
      if c₂'.errorFree && c₁.deterministic && c₂'.deterministic then
        some (.project
          (.join .inner p (.join .inner q r c₂') (c₁.rename (Ren.mapHead Col.inlAssoc)))
          (Exprs.ofCols (Cols.assocRight a b d)),
          if c₁.errorFree then .equiv else .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-- Left-associate an inner join `p ⋈[c₁] (q ⋈[c₂] r)` into
`π[assocLeft]((p ⋈[c₁'] q) ⋈[c₂'] r)` when `c₁` does not reference `r`'s
columns and is statically error-free, and both conditions are statically
deterministic. Certifies `.equiv` when `c₂` is statically
error-free too, and `.refinesRemoveErr` otherwise (`joinAssocLeft_sound`), since
`c₂` moves outward and may be evaluated on fewer pairs when `p` or `p ⋈[c₁'] q`
is empty. -/
def joinAssocLeft : Rule D
  | _, _, .join .inner (a := a) p (.join .inner (a := b) (b := d) q r c₂) c₁ =>
    match c₁.renameOpt (PRen.mapHead Col.dropRightAssoc) with
    | some c₁' =>
      if c₁'.errorFree && c₁'.deterministic && c₂.deterministic then
        some (.project
          (.join .inner (.join .inner p q c₁') r (c₂.rename (Ren.mapHead Col.inrAssoc)))
          (Exprs.ofCols (Cols.assocLeft a b d)),
          if c₂.errorFree then .equiv else .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-! ## Condition simplification -/

/-- Replace an inner join whose condition is a literal other than `TRUE` (`FALSE`
or `NULL`) by the empty `values`: `l ⋈[FALSE] r → ∅`. Certifies `.equiv` when
both inputs are statically error-free, and `.refinesRemoveErr` otherwise
(`joinFalse_sound`): neither input is evaluated any more, so an error in either
is removed. -/
def joinFalse : Rule D
  | _, _, .join .inner l r c =>
    if c.isRejectLit then
      if l.errorFree && r.errorFree then some (.values .nil, .equiv)
      else if l.terminates && r.terminates then some (.values .nil, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- Move the second conjunct of an inner join's condition into a filter above the
join: `l ⋈[c ∧ e] r → σ[e](l ⋈[c] r)`. Certifies `.equiv` when `e` is statically
error-free (reversing `filterIntoJoin`), `.refinesRemoveErr` when `e` is
statically terminating, and returns `none` otherwise (`joinCondSplit_sound`):
`e` is no longer evaluated on the pairs `c` rejects. -/
def joinCondSplit : Rule D
  | _, _, .join .inner l r (.and c e) =>
    if e.errorFree then some (.filter (.join .inner l r c) e, .equiv)
    else if e.terminates then some (.filter (.join .inner l r c) e, .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Lift a non-`TRUE` inner join condition into a filter above a Cartesian
inner join: `l ⋈[c] r → σ[c](l ⋈[TRUE] r)`. Unconditionally certifies `.equiv`
(`joinCondToFilter_sound`), unifying explicit `INNER JOIN ... ON` with comma
joins. -/
def joinCondToFilter : Rule D
  | _, _, .join .inner l r c =>
    if c.boolLit? == some true then none
    else some (.filter (.join .inner l r (.lit (ofTruth (some true)))) c, .equiv)
  | _, _, _ => none

end Sqlemma
