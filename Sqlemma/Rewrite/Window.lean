module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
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
* `windowUniqueDropOrder C`: drops `ORDER BY` from window calls whose
  `PARTITION BY` is a unique key of `p` under `C` (every partition has size 1).
  Certifies `.equiv`.
* `windowUniqueDropPartition C`: shrinks `PARTITION BY` on window calls when a
  strictly smaller subset of `PARTITION BY` is already a unique key of `p` under
  `C` (every partition remains a singleton). Certifies `.equiv`.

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

/-- Concatenate two `Cols` lists from the same input schema. -/
def Cols.concat {s : Schema D} : {a b : Schema D} → Cols s a → Cols s b → Cols s (a ++ b)
  | [], _, .nil, bs => bs
  | _ :: _, _, .cons c cs, bs => .cons c (cs.concat bs)

/-- Whether a window call has a non-empty `ORDER BY` that can be dropped because
its `PARTITION BY` is a unique key of `p` under `C`. -/
def WinCall.canDropOrder {Γ : Ctx D} {s : Schema D} {ret : D.Ty}
    (p : Plan D Γ s) (C : List (Constraint D)) (call : WinCall D s ret) : Bool :=
  !call.orderBy.isEmpty && p.uniqueKeys C call.partitionBy

/-- Whether any window call in `calls` satisfies `canDropOrder p C`. -/
def WinCalls.hasDroppableOrder {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) : {ws : Schema D} → WinCalls D s ws → Bool
  | _, .nil => false
  | _, .cons c cs => c.canDropOrder p C || cs.hasDroppableOrder p C

/-- Drop `orderBy` from every window call in `calls` whose `partitionBy` is a
unique key of `p` under `C`. -/
def WinCalls.dropUniqueOrder {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) :
    {ws : Schema D} → WinCalls D s ws → WinCalls D s ws
  | _, .nil => .nil
  | _, .cons c cs =>
    let c' := if c.canDropOrder p C then { c with orderBy := [] } else c
    .cons c' (cs.dropUniqueOrder p C)

/-- Drop `ORDER BY` from window calls whose `PARTITION BY` is a unique key of
`p` under `C` (every partition has cardinality at most 1). Unconditionally
certifies `.equiv` (`windowUniqueDropOrder_sound`). -/
def windowUniqueDropOrder (C : List (Constraint D)) : Rule D
  | _, _, .window p calls =>
    if calls.hasDroppableOrder p C then
      some (.window p (calls.dropUniqueOrder p C), .equiv)
    else none
  | _, _, _ => none

/-- Greedily drop redundant columns from `rest` (given already-kept columns
`kept`) whenever the remaining columns still form a unique key of `p` under `C`. -/
def Cols.shrinkUniqueAux {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) :
    {acc : Schema D} → Cols s acc → {rest : Schema D} → Cols s rest →
    Σ pks' : Schema D, Cols s pks'
  | acc, kept, [], .nil => ⟨acc, kept⟩
  | _, kept, _ :: _, .cons c cs =>
    if p.uniqueKeys C (kept.concat cs) then
      Cols.shrinkUniqueAux p C kept cs
    else
      Cols.shrinkUniqueAux p C (kept.concat (.cons c .nil)) cs

/-- Shrink `cols` to a minimal subset that is still a unique key of `p` under `C`,
when `p.uniqueKeys C cols = true`. Returns the original `cols` unchanged if not
unique. -/
def Cols.shrinkUnique {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) {pks : Schema D} (cols : Cols s pks) :
    Σ pks' : Schema D, Cols s pks' :=
  if p.uniqueKeys C cols then Cols.shrinkUniqueAux p C .nil cols
  else ⟨pks, cols⟩

/-- Shrink `call.partitionBy` once if a strictly smaller subset is already a unique
key of `p` under `C`, returning `(shrunkCall, changed)`. -/
def WinCall.shrinkUniquePartitionStep {Γ : Ctx D} {s : Schema D} {ret : D.Ty}
    (p : Plan D Γ s) (C : List (Constraint D)) (call : WinCall D s ret) :
    WinCall D s ret × Bool :=
  if p.uniqueKeys C call.partitionBy then
    let shrunk := Cols.shrinkUniqueAux p C .nil call.partitionBy
    if p.uniqueKeys C shrunk.2 && shrunk.1.length < call.partSchema.length then
      ({ call with partSchema := shrunk.1, partitionBy := shrunk.2 }, true)
    else
      (call, false)
  else
    (call, false)

/-- Single-pass shrinking of `partitionBy` across every call in `calls`, returning
`(shrunkCalls, anyChanged)`. -/
def WinCalls.shrinkUniquePartitionAux {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) :
    {ws : Schema D} → WinCalls D s ws → WinCalls D s ws × Bool
  | _, .nil => (.nil, false)
  | _, .cons c cs =>
    let (c', ch1) := c.shrinkUniquePartitionStep p C
    let (cs', ch2) := cs.shrinkUniquePartitionAux p C
    (.cons c' cs', ch1 || ch2)

/-- Shrink `partitionBy` on every window call in `calls` where a strictly smaller
subset is already a unique key of `p` under `C`. -/
def WinCalls.shrinkUniquePartition {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (C : List (Constraint D)) {ws : Schema D} (calls : WinCalls D s ws) :
    WinCalls D s ws :=
  (calls.shrinkUniquePartitionAux p C).1

/-- Shrink redundant `PARTITION BY` columns from window calls when a strictly
smaller subset is already a unique key of `p` under `C` (every partition remains
a singleton). Single-pass; unconditionally certifies `.equiv`
(`windowUniqueDropPartition_sound`). -/
def windowUniqueDropPartition (C : List (Constraint D)) : Rule D
  | _, _, .window p calls =>
    let (calls', changed) := calls.shrinkUniquePartitionAux p C
    if changed then some (.window p calls', .equiv) else none
  | _, _, _ => none

end Sqlemma
