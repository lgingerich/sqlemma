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
needed.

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
original column layout `a ++ b`. Unconditionally sound at `Equiv`
(`joinComm_sound`). -/
def joinComm : Rule D
  | _, _, .join .inner (a := a) (b := b) l r c =>
    some (.project
      (.join .inner r l (c.rename (Ren.mapHead Col.swap)))
      (Exprs.ofCols (Cols.swap a b)))
  | _, _, _ => none

/-- Right-associate an inner join `(p ⋈[c₁] q) ⋈[c₂] r` into
`π[assocRight](p ⋈[c₁'] (q ⋈[c₂'] r))` when `c₂` does not reference `p`'s
columns and is statically error-free. Sound at `RefinesRemoveErr`
(`joinAssocRight_sound`), since `c₁` moves outward and may be evaluated on fewer
pairs when `r` or `q ⋈[c₂'] r` is empty. -/
def joinAssocRight : Rule D
  | _, _, .join .inner (.join .inner (a := a) (b := b) p q c₁) (b := d) r c₂ =>
    match c₂.renameOpt (PRen.mapHead Col.dropLeftAssoc) with
    | some c₂' =>
      if c₂'.errorFree then
        some (.project
          (.join .inner p (.join .inner q r c₂') (c₁.rename (Ren.mapHead Col.inlAssoc)))
          (Exprs.ofCols (Cols.assocRight a b d)))
      else none
    | none => none
  | _, _, _ => none

/-- Right-associate an inner join `(p ⋈[c₁] q) ⋈[c₂] r` into
`π[assocRight](p ⋈[c₁'] (q ⋈[c₂'] r))` when `c₂` does not reference `p`'s
columns and both `c₁` and `c₂` are statically error-free. Sound at `Equiv`
(`joinAssocRightEquiv_sound`). -/
def joinAssocRightEquiv : Rule D
  | _, _, .join .inner (.join .inner (a := a) (b := b) p q c₁) (b := d) r c₂ =>
    match c₂.renameOpt (PRen.mapHead Col.dropLeftAssoc) with
    | some c₂' =>
      if c₁.errorFree && c₂'.errorFree then
        some (.project
          (.join .inner p (.join .inner q r c₂') (c₁.rename (Ren.mapHead Col.inlAssoc)))
          (Exprs.ofCols (Cols.assocRight a b d)))
      else none
    | none => none
  | _, _, _ => none

/-- Left-associate an inner join `p ⋈[c₁] (q ⋈[c₂] r)` into
`π[assocLeft]((p ⋈[c₁'] q) ⋈[c₂'] r)` when `c₁` does not reference `r`'s
columns and is statically error-free. Sound at `RefinesRemoveErr`
(`joinAssocLeft_sound`), since `c₂` moves outward and may be evaluated on fewer
pairs when `p` or `p ⋈[c₁'] q` is empty. -/
def joinAssocLeft : Rule D
  | _, _, .join .inner (a := a) p (.join .inner (a := b) (b := d) q r c₂) c₁ =>
    match c₁.renameOpt (PRen.mapHead Col.dropRightAssoc) with
    | some c₁' =>
      if c₁'.errorFree then
        some (.project
          (.join .inner (.join .inner p q c₁') r (c₂.rename (Ren.mapHead Col.inrAssoc)))
          (Exprs.ofCols (Cols.assocLeft a b d)))
      else none
    | none => none
  | _, _, _ => none

/-- Left-associate an inner join `p ⋈[c₁] (q ⋈[c₂] r)` into
`π[assocLeft]((p ⋈[c₁'] q) ⋈[c₂'] r)` when `c₁` does not reference `r`'s
columns and both `c₁` and `c₂` are statically error-free. Sound at `Equiv`
(`joinAssocLeftEquiv_sound`). -/
def joinAssocLeftEquiv : Rule D
  | _, _, .join .inner (a := a) p (.join .inner (a := b) (b := d) q r c₂) c₁ =>
    match c₁.renameOpt (PRen.mapHead Col.dropRightAssoc) with
    | some c₁' =>
      if c₁'.errorFree && c₂.errorFree then
        some (.project
          (.join .inner (.join .inner p q c₁') r (c₂.rename (Ren.mapHead Col.inrAssoc)))
          (Exprs.ofCols (Cols.assocLeft a b d)))
      else none
    | none => none
  | _, _, _ => none

/-! ## Condition simplification -/

/-- Replace an inner join whose condition is a literal other than `TRUE` (`FALSE`
or `NULL`) by the empty `values`: `l ⋈[FALSE] r → ∅`. Sound at
`RefinesRemoveErr` (`joinFalse_sound`): neither input is evaluated any more, so
an error in either is removed. -/
def joinFalse : Rule D
  | _, _, .join .inner _ _ c => if c.isRejectLit then some (.values .nil) else none
  | _, _, _ => none

/-- `joinFalse` when both inputs are statically error-free. Sound at `Equiv`
(`joinFalseEquiv_sound`). -/
def joinFalseEquiv : Rule D
  | _, _, .join .inner l r c =>
    if c.isRejectLit && l.errorFree && r.errorFree then some (.values .nil) else none
  | _, _, _ => none

/-- Move the second conjunct of an inner join's condition into a filter above the
join: `l ⋈[c ∧ e] r → σ[e](l ⋈[c] r)`. Unconditionally sound at
`RefinesRemoveErr` (`joinCondSplit_sound`): `e` is no longer evaluated on the
pairs `c` rejects. -/
def joinCondSplit : Rule D
  | _, _, .join .inner l r (.and c e) => some (.filter (.join .inner l r c) e)
  | _, _, _ => none

/-- `joinCondSplit` when the conjunct `e` is statically error-free. Sound at `Equiv`
(`joinCondSplitEquiv_sound`); it is `filterIntoJoin` reversed. -/
def joinCondSplitEquiv : Rule D
  | _, _, .join .inner l r (.and c e) =>
    if e.errorFree then some (.filter (.join .inner l r c) e) else none
  | _, _, _ => none

end Sqlemma
