module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Rewrite.Rule

/-!
# `LIMIT` rewrite rules

Computable rewrite rules for inner `Plan.limit` (`SPEC.md` §6.5, §8.1, §12):

* `limitZero`: `limit p keys (some 0) offset → ∅` (`.equiv` if `p.errorFree`,
  else `.refinesRemoveErr`).
* `limitNoneZero`: `limit p keys none 0 → p` (`.equiv`: ordering without a
  limit or offset does not change a bag).
* `limitProject`: `limit (π[es](p)) keys fetch offset → π[es](limit p keys' fetch offset)`
  when every sort key in `keys` is a direct input column reference `.var (.here orig)`
  in `es`. Certifies `.equiv` when `es` is statically error-free, and
  `.refinesRemoveErr` otherwise (dropped rows no longer evaluate `es`).
* `limitPushUnionAll`: pushes `LIMIT n OFFSET k` into both branches of `UNION ALL`
  as `LIMIT (n + k) OFFSET 0`. Certifies `.equiv`.

Tie-breaking sort-key refinement (`limit p keys fetch offset → limit p (keys ++ extra) fetch offset`,
`Refines`) is proved as a law in `Laws/Limit.lean` (since `extra` is chosen by the caller).

Soundness proofs live in `Laws/Limit.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Pull a single sort key back through a projection `es` when the sorted column
is a direct reference `.var (.here orig)` to an input column. -/
def SortKey.pullThroughExprs {Γ : Ctx D} {s ts : Schema D}
    (es : Exprs D (.row s :: Γ) ts) (k : SortKey ts) : Option (SortKey s) :=
  match es.get k.col with
  | .var (.here orig) => some { k with col := orig }
  | _ => none

/-- Pull every sort key in `keys` back through `es`. -/
def pullSortKeys {Γ : Ctx D} {s ts : Schema D}
    (es : Exprs D (.row s :: Γ) ts) : List (SortKey ts) → Option (List (SortKey s))
  | [] => some []
  | k :: ks =>
    match k.pullThroughExprs es, pullSortKeys es ks with
    | some k', some ks' => some (k' :: ks')
    | _, _ => none

/-- `LIMIT 0` produces the empty `values`: `limit p keys (some 0) offset → ∅`.
Certifies `.equiv` when `p` is statically error-free, and `.refinesRemoveErr`
otherwise (`limitZero_sound`). -/
def limitZero : Rule D
  | _, _, .limit p _ (some 0) _ =>
    if p.errorFree then some (.values .nil, .equiv)
    else if p.terminates then some (.values .nil, .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Drop a vacuous inner `limit` (`fetch = none`, `offset = 0`):
`limit p keys none 0 → p`. Certifies `.equiv` (`limitNoneZero_sound`). -/
def limitNoneZero : Rule D
  | _, _, .limit p _ none 0 => some (p, .equiv)
  | _, _, _ => none

/-- Push an inner `limit` below a `project` when every sort key is a direct
input column reference in `es`:
`limit (π[es](p)) keys fetch offset → π[es](limit p keys' fetch offset)`.
Certifies `.equiv` when `es` is statically error-free, and `.refinesRemoveErr`
otherwise (`limitProject_sound`). -/
def limitProject : Rule D
  | _, _, .limit (.project p es) keys fetch offset =>
    match pullSortKeys es keys with
    | some keys' =>
      if es.errorFree then some (.project (.limit p keys' fetch offset) es, .equiv)
      else if es.terminates then some (.project (.limit p keys' fetch offset) es, .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-- Whether `p` is already wrapped in a `limit` with the same `keys`, `offset = 0`,
and a finite `fetch ≤ bound`, so pushing `limit _ keys (some bound) 0` again would
be redundant limit-stacking. -/
def Plan.hasLimitAtMost {Γ : Ctx D} {s : Schema D} (keys : List (SortKey s)) (bound : Nat) :
    Plan D Γ s → Bool
  | .limit _ ks (some m) 0 => ks == keys && m ≤ bound
  | _ => false

/-- Push `LIMIT n OFFSET k` into both branches of a `UNION ALL` as
`LIMIT (n + k) OFFSET 0`:
`limit (l ∪ r) keys (some n) k → limit (limit l keys (some (n + k)) 0 ∪ limit r keys (some (n + k)) 0) keys (some n) k`.
Returns `none` when both branches already carry a `LIMIT m OFFSET 0` on `keys`
with `m ≤ n + k`, avoiding unbounded limit-stacking in equivalence search.
Certifies `.equiv` (`limitPushUnionAll_sound`). -/
def limitPushUnionAll : Rule D
  | _, _, .limit (.setOp .union true l r) keys (some n) offset =>
    let b := n + offset
    if l.hasLimitAtMost keys b && r.hasLimitAtMost keys b then none
    else
      some (.limit (.setOp .union true (.limit l keys (some b) 0) (.limit r keys (some b) 0))
        keys (some n) offset, .equiv)
  | _, _, _ => none

end Sqlemma
