module

public import Sqlemma.Analyses.Static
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
deterministic, since the rewrite copies its expressions. -/
def projectFuse : Rule D
  | _, _, .project (.project p es₁) es₂ =>
    if es₁.deterministic then
      some (.project p (es₂.subst (Sub.ofExprs es₁)),
        if es₁.errorFree then .equiv else .refinesRemoveErr)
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
`π[es](l ∪ r) → π[es](l) ∪ π[es](r)`. Certifies `.equiv`
(`projectPushUnion_sound`). `UNION` without `ALL` is out of stage (`SPEC.md` §2)
and does not match. -/
def projectPushUnion : Rule D
  | _, _, .project (.setOp .union true l r) es =>
    some (.setOp .union true (.project l es) (.project r es), .equiv)
  | _, _, _ => none

end Sqlemma
