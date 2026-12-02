module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Projection rewrite rules

Computable rewrite rules for `Plan.project` (`SPEC.md` §6.5, §8.1, §12): the
identity projection, fusion of stacked projections, pruning of an inner
projection to the columns an outer column list selects, and a projection pushed
through `UNION ALL`. A rule that is `Equiv` only under a side condition comes in
two forms, the conditional one checking the `errorFree` analysis
(`SPEC.md` §6.5). Soundness proofs live in `Laws/Project.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether every expression of `es` at a column that `keep` rejects is
statically error-free: the condition for dropping those expressions without
dropping an error. Like `Exprs.errorFree`, `true` is a guarantee
(`Exprs.errorFreeExcept_sound`) and `false` means "not shown". -/
def Exprs.errorFreeExcept {Γ : Ctx D} :
    {ts : Schema D} → Exprs D Γ ts → ({t : D.Ty} → Col ts t → Bool) → Bool
  | _, .nil, _ => true
  | _, .cons e es, keep =>
    (keep .here || e.errorFree) && es.errorFreeExcept fun c => keep (.there c)

/-- Drop a projection that selects every column of its input in order:
`π[c₀, …, cₙ](p) → p`. Sound at `Equiv` (`projectId_sound`).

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
        if cs.sameAs (Cols.id s) then some (h ▸ p) else none
      else none
    | none => none
  | _, _, _ => none

/-- Fuse stacked projections: `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, where
`es₂[es₁]` reads each column of the inner projection as its expression
(`Sub.ofExprs`). Unconditionally sound at `RefinesRemoveErr`
(`projectFuse_sound`): an inner expression that the outer list does not read, or
reads only where `CASE` or `COALESCE` does not evaluate it, is no longer
evaluated.

On an outer list that is a column list, this is pruning: `es₂[es₁]` is then
`es₁.select cs` (`Exprs.ofCols_subst_ofExprs`), so the `RefinesRemoveErr` form of
pruning needs no rule of its own. -/
def projectFuse : Rule D
  | _, _, .project (.project p es₁) es₂ => some (.project p (es₂.subst (Sub.ofExprs es₁)))
  | _, _, _ => none

/-- `projectFuse` when the inner list `es₁` is statically error-free. Sound at
`Equiv` (`projectFuseEquiv_sound`). -/
def projectFuseEquiv : Rule D
  | _, _, .project (.project p es₁) es₂ =>
    if es₁.errorFree then some (.project p (es₂.subst (Sub.ofExprs es₁))) else none
  | _, _, _ => none

/-- Prune an inner projection to the columns an outer column list selects:
`π[cs](π[es](p)) → π[es.select cs](p)`, when every expression of `es` that `cs`
does not select is statically error-free. Sound at `Equiv`
(`projectPruneEquiv_sound`). The condition is finer than `projectFuseEquiv`'s:
a selected expression that can fail fails on both sides. There is no
`RefinesRemoveErr` pruning rule: `projectFuse` already makes this plan from this
shape. -/
def projectPruneEquiv : Rule D
  | _, _, .project (.project p es) es₂ =>
    match es₂.asCols with
    | some cs =>
      if es.errorFreeExcept fun c => cs.contains c then some (.project p (es.select cs)) else none
    | none => none
  | _, _, _ => none

/-- Push a projection into both inputs of a `UNION ALL`:
`π[es](l ∪ r) → π[es](l) ∪ π[es](r)`. Sound at `Equiv` (`projectPushUnion_sound`).
`UNION` without `ALL` is out of stage (`SPEC.md` §2) and does not match. -/
def projectPushUnion : Rule D
  | _, _, .project (.setOp .union true l r) es =>
    some (.setOp .union true (.project l es) (.project r es))
  | _, _, _ => none

end Sqlemma
