module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Projection rewrite rules

Computable rewrite rules for `Plan.project` (`SPEC.md` §6.5, §8.1, §12): the
identity projection, fusion of stacked projections, pruning of an inner
projection to the columns an outer column list selects, and a projection pushed
through `UNION ALL`. Each rule checks `errorFree` (or `Exprs.errorFreeExcept`
for pruning) and returns the strongest `Guarantee` it can certify (`SPEC.md`
§6.5, §8.1). Soundness proofs live in `Laws/Project.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Drop a projection that selects every column of its input in order:
`π[c₀, …, cₙ](p) → p`. Certifies `.equiv` (`projectId_sound`).

The rule's type keeps the schema `s'` of the `project`, while `p` has its input
schema `s`; it returns `p` only after deciding `s = s'` with the `DecidableEq` on
schemas, and transports `p` along that equality. This is the only cast, it is in
the rule's body, and no theorem states it. A permuted column list, a strict
prefix, or a list with any non-column expression does not match. -/
def projectId : Rule D
  | _, _, .project (s := s) (s' := s') p es =>
    match es.asCols with
    | some cs =>
      if h : s = s' then
        if cs.sameAs (Cols.id s) then some (h ▸ p, .equiv) else none
      else none
    | none => none
  | _, _, _ => none

/-- Fuse stacked projections: `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, where
`es₂[es₁]` reads each column of the inner projection as its expression
(`Sub.ofExprs`). Certifies `.equiv` when `es₁` is statically error-free, and
`.refinesRemoveErr` otherwise (`projectFuse_sound`): an inner expression that
the outer list does not read, or reads only where `CASE` or `COALESCE` does not
evaluate it, is no longer evaluated. Fires only when `es₁` is statically
deterministic (since the rewrite copies its expressions) and the fused
expression list stays within a linear AST-size budget (`≤ es₁.nodeSize + es₂.nodeSize + 64`)
so repeated `π[x + x](π[x + x](...))` stacks cannot blow up exponentially. -/
def projectFuse : Rule D
  | _, _, .project (.project p es₁) es₂ =>
    if es₁.deterministic then
      let fused := es₂.subst (Sub.ofExprs es₁)
      if fused.nodeSize ≤ es₁.nodeSize + es₂.nodeSize + 64 then
        some (.project p fused,
          if es₁.errorFree then .equiv else .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- Prune an inner projection to the columns an outer column list selects:
`π[cs](π[es](p)) → π[es.select cs](p)`. Certifies `.equiv` when every expression
of `es` that `cs` does not select is statically error-free, and
`.refinesRemoveErr` otherwise (`projectPrune_sound`). The `.equiv` condition is
finer than `projectFuse`'s: a selected expression that can fail fails on both
sides. Fires only when `es` is statically deterministic (`project_prune`). -/
def projectPrune : Rule D
  | _, _, .project (.project p es) es₂ =>
    match es₂.asCols with
    | some cs =>
      if es.deterministic then
        some (.project p (es.select cs),
          if es.errorFreeExcept fun c => cs.contains c then .equiv else .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-- Push a projection into both inputs of a `UNION ALL`:
`π[es](l ∪ r) → π[es](l) ∪ π[es](r)` when `es` is statically error-free, both
branches are statically error-free, or both branches and `es` statically
terminate. Certifies `.equiv` (`projectPushUnion_sound`).
`UNION` without `ALL` is out of stage (`SPEC.md` §2) and does not match. -/
def projectPushUnion : Rule D
  | _, _, .project (.setOp .union true l r) es =>
    if es.errorFree || (l.errorFree && r.errorFree) ||
       (l.terminates && r.terminates && es.terminates) then
      some (.setOp .union true (.project l es) (.project r es), .equiv)
    else none
  | _, _, _ => none

/-! ## Pulling a column projection out of an inner join -/

/-- Read a column of `a' ++ b`, where `a'` is selected from `a` by `cols`, as a
column of `a ++ b`. -/
def Col.selectLeft {a a' b : Schema D} (cols : Cols a a') {t : D.Ty} (c : Col (a' ++ b) t) :
    Col (a ++ b) t :=
  match Col.split c with
  | .inl ca => Col.inl (cols.get ca)
  | .inr cb => Col.inr cb

/-- Read a column of `a ++ b'`, where `b'` is selected from `b` by `cols`, as a
column of `a ++ b`. -/
def Col.selectRightJoin {a b b' : Schema D} (cols : Cols b b') {t : D.Ty} (c : Col (a ++ b') t) :
    Col (a ++ b) t :=
  match Col.split c with
  | .inl ca => Col.inl ca
  | .inr cb => Col.inr (cols.get cb)

/-- Pull a column-only projection out of the left input of an inner join:
`π[cols](l) ⋈[c] r → π[cols ++ id](l ⋈[c'] r)`. Unconditionally certifies
`.equiv` (`projectPullJoinLeft_sound`), enabling `joinComm` on a child join to
compose with `joinAssocRight`/`joinAssocLeft` on the parent join. -/
def projectPullJoinLeft : Rule D
  | _, _, .join .inner l (b := b) r c =>
    match l with
    | .project l' es =>
      match es.asCols with
      | some cols =>
        some (.project
          (.join .inner l' r (c.rename (Ren.mapHead (Col.selectLeft cols))))
          (Exprs.ofCols ((cols.map Col.inl).append ((Cols.id b).map Col.inr))), .equiv)
      | none => none
    | _ => none
  | _, _, _ => none

/-- Pull a column-only projection out of the right input of an inner join:
`l ⋈[c] π[cols](r) → π[id ++ cols](l ⋈[c'] r)`. Unconditionally certifies
`.equiv` (`projectPullJoinRight_sound`). -/
def projectPullJoinRight : Rule D
  | _, _, .join .inner (a := a) l r c =>
    match r with
    | .project r' es =>
      match es.asCols with
      | some cols =>
        some (.project
          (.join .inner l r' (c.rename (Ren.mapHead (Col.selectRightJoin cols))))
          (Exprs.ofCols (((Cols.id a).map Col.inl).append (cols.map Col.inr))), .equiv)
      | none => none
    | _ => none
  | _, _, _ => none

/-- Pull a column-only projection out of the left input of a semi-join or anti-join:
`π[cols](l) ⋉[c] r → π[cols](l ⋉[c'] r)` and `π[cols](l) ▷[c] r → π[cols](l ▷[c'] r)`.
Unconditionally certifies `.equiv` (`projectPullSemiAntiLeft_sound`). -/
def projectPullSemiAntiLeft : Rule D
  | _, _, .join .semi (.project l' es) r c =>
    match es.asCols with
    | some cols =>
      some (.project
        (.join .semi l' r (c.rename (Ren.mapHead (Col.selectLeft cols))))
        (Exprs.ofCols cols), .equiv)
    | none => none
  | _, _, .join .anti (.project l' es) r c =>
    match es.asCols with
    | some cols =>
      some (.project
        (.join .anti l' r (c.rename (Ren.mapHead (Col.selectLeft cols))))
        (Exprs.ofCols cols), .equiv)
    | none => none
  | _, _, _ => none

end Sqlemma
