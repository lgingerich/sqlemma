module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Window rewrite rules

Computable rewrite rules for `Plan.window` (`SPEC.md` §6.5, §8.1, §12 M6.2):

* `windowNil`: `ω[](p) → p` (no window calls). Certifies `.equiv`.
* `windowEmpty`: `ω[calls](∅) → ∅` (empty `VALUES` input). Certifies `.equiv`.
* `projectDropWindow`: `π[es](ω[calls](p)) → π[es'](p)` when `es` reads only
  input columns of `p` (no window outputs). Certifies `.equiv` when
  `calls.errorFree`, and `.refinesRemoveErr` otherwise.
* `filterPushWindow`: `σ[e](ω[calls](p)) → ω[calls](σ[eIn](p))` when `e` reads
  only input columns that belong to every `call.partitionBy` in `calls`,
  respects grouping keys, is deterministic, and `D.keyIsId D.boolTy = true`.
  Certifies `.equiv` when `calls.errorFree`, and `.refinesRemoveErr` otherwise.

Soundness proofs live in `Laws/Window.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether column `c` of schema `s` appears in `call.partitionBy` for every
window call in `calls`. -/
def WinCalls.allPartitionsContain {s : Schema D} {t : D.Ty} (c : Col s t) :
    {ws : Schema D} → WinCalls D s ws → Bool
  | _, .nil => true
  | _, .cons call rest => call.partitionBy.contains c && rest.allPartitionsContain c

/-- Keep the columns of `s` that satisfy `pred`, preserving their order. -/
def Cols.filterPred : (s : Schema D) → ({t : D.Ty} → Col s t → Bool) → Σ pks : Schema D, Cols s pks
  | [], _ => ⟨[], .nil⟩
  | t :: ts, pred =>
    let ⟨pks, rest⟩ := Cols.filterPred ts fun c => pred (.there c)
    if pred .here then ⟨t :: pks, .cons .here (rest.map Col.there)⟩
    else ⟨pks, rest.map Col.there⟩

/-- Find column `c` of `s` inside a selection `cs : Cols s pks`, returning its
position in `pks` if present. -/
def Cols.findCol {s : Schema D} :
    {pks : Schema D} → Cols s pks → {t : D.Ty} → Col s t → Option (Col pks t)
  | [], .nil, _, _ => none
  | _ :: _, .cons d ds, _, c =>
    if h : d.sameAs c then
      some (Col.ty_eq_of_sameAs d c h ▸ .here)
    else
      (ds.findCol c).map Col.there

/-- Drop a window node with no window calls: `ω[](p) → p`. Certifies `.equiv`
(`windowNil_sound`).

The rule's type keeps the schema `s ++ []` of `.window p .nil`, while `p` has
schema `s`; it transports `p` along `(List.append_nil s).symm`. This is the only
cast, it is in the rule's body, and no theorem states it. -/
def windowNil : Rule D
  | _, _, .window (s := s) p .nil => some ((List.append_nil s).symm ▸ p, .equiv)
  | _, _, _ => none

/-- A window over an empty `VALUES` plan is empty: `ω[calls](∅) → ∅`. Certifies
`.equiv` (`windowEmpty_sound`). -/
def windowEmpty : Rule D
  | _, _, .window (.values .nil) _ => some (.values .nil, .equiv)
  | _, _, _ => none

/-- Drop a window node below a projection that reads only input columns (no
window outputs): `π[es](ω[calls](p)) → π[es'](p)`. Certifies `.equiv` when
`calls` is statically error-free, and `.refinesRemoveErr` otherwise
(`projectDropWindow_sound`). -/
def projectDropWindow : Rule D
  | _, _, .project (.window (s := s) (ws := ws) p calls) es =>
    match es.renameOpt (PRen.mapHead (Col.dropRight (a := s) (b := ws))) with
    | some es' =>
      some (.project p es', if calls.errorFree then .equiv else .refinesRemoveErr)
    | none => none
  | _, _, _ => none

/-- Push a filter over a window down into its input when the filter reads only
input columns that appear in every `call.partitionBy` of `calls`, respects
grouping keys, is deterministic, and Boolean keys are injective:
`σ[e](ω[calls](p)) → ω[calls](σ[eIn](p))`. Certifies `.equiv` when `calls` is
statically error-free, and `.refinesRemoveErr` otherwise
(`filterPushWindow_sound`). -/
def filterPushWindow : Rule D
  | _, _, .filter (.window (s := s) (ws := ws) p calls) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := s) (b := ws))) with
    | some eIn =>
      let ⟨_, pcols⟩ := Cols.filterPred s fun c => calls.allPartitionsContain c
      match eIn.renameOpt (PRen.mapHead pcols.findCol) with
      | some ePart =>
        if ePart.respectsKeys && D.keyIsId D.boolTy && ePart.deterministic then
          some (.window (.filter p eIn) calls,
            if calls.errorFree then .equiv else .refinesRemoveErr)
        else none
      | none => none
    | none => none
  | _, _, _ => none

end Sqlemma
