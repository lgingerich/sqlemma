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
  Certifies `.equiv`.

Soundness proofs live in `Laws/Aggregate.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Convert a column selection `cols : Cols s ks` into an expression list of
type `Exprs D (.row s :: Γ) (ks ++ [])` without any type cast (`SPEC.md` §4.3). -/
def Cols.toExprsNil {Γ : Ctx D} {s : Schema D} :
    {ks : Schema D} → Cols s ks → Exprs D (.row s :: Γ) (ks ++ [])
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (.var (.here c)) cs.toExprsNil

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

end Sqlemma
