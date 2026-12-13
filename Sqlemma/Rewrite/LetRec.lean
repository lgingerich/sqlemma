module

public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Rewrite rules for `Plan.letRec`

Computable rewrite rules for recursive relation bindings (`Plan.letRec`,
`SPEC.md` §12 M6.3). Soundness proofs live in `Laws/LetRec.lean`.

* `letRecUnused`: `letRec all base step body → body'` when
  `body.strengthen = some body'` (`.refinesRemoveErr`; never `.equiv`, because
  the recursive fixpoint may diverge even when `base` and `step` are error-free).
* `letRecEmptyBase`: `letRec all (values .nil) step body → letRel (values .nil) body`
  (`.equiv`).
* `letRecEmptyStep`: `letRec all base (values .nil) body → letRel (if all then base else distinct base) body`
  (`.equiv`).
* `filterPushLetRec`: `filter (letRec all base step body) e → letRec all base step (filter body e')`
  (`.equiv`).
* `projectPushLetRec`: `project (letRec all base step body) es → letRec all base step (project body es')`
  (`.equiv`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Eliminate a dead recursive binding `letRec all base step body → body'` when
`body` does not mention the bound relation (`body.strengthen = some body'`).
Always certifies `.refinesRemoveErr`, never `.equiv`, because the recursive
fixpoint may diverge even when `base` and `step` are error-free
(`letRecUnused_sound`). -/
def letRecUnused : Rule D
  | _, _, .letRec _ _ _ body =>
    match body.strengthen with
    | some body' => some (body', .refinesRemoveErr)
    | none => none
  | _, _, _ => none

/-- Collapse a recursive binding with an empty `VALUES` base term into a
non-recursive `letRel` bound to `values .nil`:
`letRec all (values .nil) step body → letRel (values .nil) body`. Certifies
`.equiv` (`letRecEmptyBase_sound`). -/
def letRecEmptyBase : Rule D
  | _, _, .letRec _ (.values .nil) _ body => some (.letRel (.values .nil) body, .equiv)
  | _, _, _ => none

/-- Collapse a recursive binding with an empty `VALUES` recursive term into a
non-recursive `letRel`: `letRec true base (values .nil) body → letRel base body`
and `letRec false base (values .nil) body → letRel (distinct base) body`.
Certifies `.equiv` (`letRecEmptyStep_sound`). -/
def letRecEmptyStep : Rule D
  | _, _, .letRec all base (.values .nil) body =>
    some (.letRel (if all then base else .distinct base) body, .equiv)
  | _, _, _ => none

/-- Push a filter inside a `letRec` body:
`filter (letRec all base step body) e → letRec all base step (filter body e')`.
Certifies `.equiv` (`filterPushLetRec_sound`). -/
def filterPushLetRec : Rule D
  | Γ, _, .filter (.letRec (a := a) all base step body) e =>
    some (.letRec all base step (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift _))), .equiv)
  | _, _, _ => none

/-- Push a projection inside a `letRec` body:
`project (letRec all base step body) es → letRec all base step (project body es')`.
Certifies `.equiv` (`projectPushLetRec_sound`). -/
def projectPushLetRec : Rule D
  | Γ, _, .project (.letRec (a := a) all base step body) es =>
    some (.letRec all base step (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift _))), .equiv)
  | _, _, _ => none

end Sqlemma
