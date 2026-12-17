module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Aggregate rewrite rules

Computable rewrite rules for `Plan.aggregate` (`SPEC.md` §6.5, §8.1, §12):

* `filterPushAggregate`: `σ[e](γ[cols; aggs](p)) → γ[cols; aggs](σ[e'](p))` when
  `e` reads only grouping-key columns, `e.respectsKeys = true`, and
  `D.keyIsId D.boolTy = true`. Certifies `.equiv` when `aggs` is statically
  error-free, and `.refinesRemoveErr` otherwise (a dropped group no longer
  evaluates `aggs`).
* `aggKeysNoCalls C`: `γ[cols; []](p) → π[cols](p)` when `p.uniqueKeys C cols`.
  Certifies `.equiv`.
* `aggUniqueSimplify C`: drops `DISTINCT` and `ORDER BY` inside every aggregate
  call of `γ[cols; aggs](p)` when `p.uniqueKeys C cols` (each group has size 1).
  Certifies `.equiv`.
* `aggDupInsensitiveDrop`: drops `DISTINCT` and `ORDER BY` inside any aggregate
  call whose operator satisfies `D.aggDupInsensitive` and whose argument types
  all satisfy `D.keyIsId` (e.g., `MIN(DISTINCT x) → MIN(x)` on exact types).
* `aggProjectCols`: `γ[grp; aggs](π[cols](p)) → γ[grp'; aggs'](p)` fuses a
  column-selection projection directly into the aggregate's keys and calls.
  Certifies `.equiv`.
* `aggEmptyValues`: `γ[cols; aggs](∅) → ∅` (grouped aggregate over empty
  `VALUES` is empty). Certifies `.equiv`.
* `aggDistinctDrop`: `γ[grp; aggs](δ(p)) → γ[grp; aggs](p)` when every
  aggregate call is duplicate-insensitive (`D.aggDupInsensitive`) with injective
  argument keys (and injective Boolean keys if filtered). Certifies `.equiv`.

Soundness proofs live in `Laws/Aggregate.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether any aggregate call in `aggs` has `distinct = true` or a non-empty `order`. -/
def AggCalls.hasDistinctOrOrder {s : Schema D} : {as : Schema D} → AggCalls D s as → Bool
  | _, .nil => false
  | _, .cons c cs => c.distinct || !c.order.isEmpty || cs.hasDistinctOrOrder

/-- Drop `distinct` and `order` from every aggregate call in `aggs`. -/
def AggCalls.dropDistinctOrder {s : Schema D} :
    {as : Schema D} → AggCalls D s as → AggCalls D s as
  | _, .nil => .nil
  | _, .cons c cs =>
    .cons { c with distinct := false, order := [] } cs.dropDistinctOrder

/-- Whether an aggregate call has `distinct` or `order` that can be dropped via
`D.aggDupInsensitive` and injective argument keys. -/
def AggCall.canDropDupInsensitive {s : Schema D} {r : D.Ty} (c : AggCall D s r) : Bool :=
  (c.distinct || !c.order.isEmpty) && D.aggDupInsensitive c.op && c.args.all D.keyIsId

/-- Whether any aggregate call in `aggs` satisfies `canDropDupInsensitive`. -/
def AggCalls.hasDroppableDupInsensitive {s : Schema D} :
    {as : Schema D} → AggCalls D s as → Bool
  | _, .nil => false
  | _, .cons c cs => c.canDropDupInsensitive || cs.hasDroppableDupInsensitive

/-- Drop `distinct` and `order` from every call in `aggs` that satisfies
`canDropDupInsensitive`. -/
def AggCalls.dropDupInsensitive {s : Schema D} :
    {as : Schema D} → AggCalls D s as → AggCalls D s as
  | _, .nil => .nil
  | _, .cons c cs =>
    let c' := if c.canDropDupInsensitive then { c with distinct := false, order := [] } else c
    .cons c' cs.dropDupInsensitive

/-- Push a filter over a grouped aggregate down into its input when the filter
reads only grouping-key columns, respects grouping keys, is deterministic, and
Boolean keys are injective: `σ[e](γ[cols; aggs](p)) → γ[cols; aggs](σ[e'](p))`.
Determinism matters because the rewrite evaluates `e` once per input row instead
of once per group. Certifies
`.equiv` when `aggs` is statically error-free, and `.refinesRemoveErr` otherwise
(`filterPushAggregate_sound`). -/
def filterPushAggregate : Rule D
  | _, _, .filter (.aggregate (ks := ks) (as := as) p (.keys cols) aggs) e =>
    if e.respectsKeys && D.keyIsId D.boolTy then
      match e.renameOpt (PRen.mapHead (Col.dropRight (a := ks) (b := as))) with
      | some eKeys =>
        let e' := eKeys.rename (Ren.mapHead fun c => cols.get c)
        if eKeys.deterministic then
          some (.aggregate (.filter p e') (.keys cols) aggs,
            if aggs.errorFree then .equiv else .refinesRemoveErr)
        else none
      | none => none
    else none
  | _, _, _ => none

/-- Eliminate a grouped aggregate with no aggregate calls when the grouping keys
are already a unique key of `p` under `C`: `γ[cols; []](p) → π[cols](p)`.
Certifies `.equiv` (`aggKeysNoCalls_sound`). -/
def aggKeysNoCalls (C : List (Constraint D)) : Rule D
  | _, _, .aggregate p grp aggs =>
    match grp, aggs with
    | .keys cols, .nil =>
      if p.uniqueKeys C cols then
        some (.project p cols.toExprsNil, .equiv)
      else none
    | _, _ => none
  | _, _, _ => none

/-- Drop `DISTINCT` and `ORDER BY` from all aggregate calls when the grouping keys
are a unique key of `p` under `C` (every group has cardinality 1). Certifies
`.equiv` (`aggUniqueSimplify_sound`). -/
def aggUniqueSimplify (C : List (Constraint D)) : Rule D
  | _, _, .aggregate p (.keys cols) aggs =>
    if p.uniqueKeys C cols && aggs.hasDistinctOrOrder then
      some (.aggregate p (.keys cols) aggs.dropDistinctOrder, .equiv)
    else none
  | _, _, _ => none

/-- Drop `DISTINCT` and `ORDER BY` from duplicate-insensitive aggregate calls
(`D.aggDupInsensitive`) whose argument types have injective grouping keys.
Certifies `.equiv` (`aggDupInsensitiveDrop_sound`). -/
def aggDupInsensitiveDrop : Rule D
  | _, _, .aggregate p g aggs =>
    if aggs.hasDroppableDupInsensitive then
      some (.aggregate p g aggs.dropDupInsensitive, .equiv)
    else none
  | _, _, _ => none

/-- Remap a `SortKey` through a column projection `proj : Cols s s'`. -/
def SortKey.mapCols {s s' : Schema D} (proj : Cols s s') (k : SortKey s') : SortKey s :=
  { k with col := proj.get k.col }

/-- Remap a `Group` through a column projection `proj : Cols s s'`. -/
def Group.mapCols {s s' : Schema D} (proj : Cols s s') : {ks : Schema D} → Group s' ks → Group s ks
  | [], .scalar => .scalar
  | _, .keys cs => .keys (cs.map proj.get)

/-- Remap an `AggCall` through a column projection `proj : Cols s s'`. -/
def AggCall.mapCols {s s' : Schema D} {r : D.Ty} (proj : Cols s s') (c : AggCall D s' r) :
    AggCall D s r :=
  { c with
    argCols := c.argCols.map proj.get
    filter := c.filter.map proj.get
    order := c.order.map (SortKey.mapCols proj) }

/-- Remap an `AggCalls` list through a column projection `proj : Cols s s'`. -/
def AggCalls.mapCols {s s' : Schema D} (proj : Cols s s') :
    {as : Schema D} → AggCalls D s' as → AggCalls D s as
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (c.mapCols proj) (cs.mapCols proj)

/-- Fuse a column-selection projection directly beneath an `aggregate` into the
aggregate's grouping keys and calls:
`γ[grp; aggs](π[cols](p)) → γ[grp'; aggs'](p)`.
Unconditionally certifies `.equiv` (`aggProjectCols_sound`). -/
def aggProjectCols : Rule D
  | _, _, .aggregate (.project p es) grp aggs =>
    es.asCols.map fun proj => (.aggregate p (grp.mapCols proj) (aggs.mapCols proj), .equiv)
  | _, _, _ => none

/-- A grouped aggregate over an empty `VALUES` plan is empty:
`γ[cols; aggs](∅) → ∅`. Unconditionally certifies `.equiv`
(`aggEmptyValues_sound`). -/
def aggEmptyValues : Rule D
  | _, _, .aggregate (.values .nil) (.keys _) _ => some (.values .nil, .equiv)
  | _, _, _ => none

/-- Whether an aggregate call is unaffected by removing `DISTINCT` from its input
plan: the operator is duplicate-insensitive, all argument types have injective
grouping keys, and any `FILTER` column has injective Boolean keys. -/
def AggCall.inputDupInsensitive {s : Schema D} {r : D.Ty} (c : AggCall D s r) : Bool :=
  D.aggDupInsensitive c.op && c.args.all D.keyIsId &&
    (c.filter.isNone || D.keyIsId D.boolTy)

/-- Whether every call in `aggs` is unaffected by removing `DISTINCT` from its
input plan. -/
def AggCalls.allInputDupInsensitive {s : Schema D} : {as : Schema D} → AggCalls D s as → Bool
  | _, .nil => true
  | _, .cons c cs => c.inputDupInsensitive && cs.allInputDupInsensitive

/-- Drop `DISTINCT` beneath an `aggregate` when every aggregate call is
duplicate-insensitive with injective argument (and filter) keys:
`γ[grp; aggs](δ(p)) → γ[grp; aggs](p)`. Certifies `.equiv`
(`aggDistinctDrop_sound`). -/
def aggDistinctDrop : Rule D
  | _, _, .aggregate (.distinct p) grp aggs =>
    if aggs.allInputDupInsensitive then
      some (.aggregate p grp aggs, .equiv)
    else none
  | _, _, _ => none

end Sqlemma
