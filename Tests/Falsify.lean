import Runner.Falsify.Registry
import Runner.Handler
import Runner.Postgres
import Runner.Protocol
import Tests.Guards

/-!
# `#guard` tests of rule falsification

The falsification checker (`Runner/Falsify/Check.lean`) is only evidence if it
can find a false rule. These tests run it with hand-made probes on tiny tables and
show that it reports:

* a bogus rule tagged `equiv` that drops rows, and not on a near-miss table where
  it drops none;
* an error removed by a rewrite as a violation of `equiv` but not of
  `refinesRemoveErr`;
* an error introduced by a rewrite as a violation of every relation;
* bags compared as bags: order ignored, multiplicity respected;
* a comparison over the row limit as skipped, never as a violation;
* the general `pairs` form, on the ternary partition law;
* `Probe.ofPredicateLaw`, catching a non-law instantiated at a filter's predicate
  and at a join's condition.

The registry (`Runner/Falsify/Registry.lean`) is tested by properties, not by
counts: its `(probe, guarantee)` pairs are pinned once, every pair fires on some
witness plan, and no witness violates any probe. Exact counts remain only where a
test pins one input builder and the preconditions the unified rule checks on its
inputs.

The wire form of a `falsify` request is pinned in `Tests/Runner.lean`. The Rust
tests (`conformance/src/protocol.rs`) read this file and decode every violation
pinned below as a raw string, so the two sides share each line; keep each one raw
string.
-/

namespace Sqlemma.Tests.Falsify

open Lean (Json)
open Sqlemma.Runner
open Sqlemma.Tests (P vi int bool call2 c0 c1)

/-! ## Helpers -/

/-- One integer column. -/
abbrev I1 : Schema P := [.int]

/-- The table `a` of one integer column. -/
def tA : Table P := ⟨"a", I1⟩

/-- `a`'s rows; `none` is `NULL`. -/
def rowsOf (vals : List (Option Int)) : List (Row P I1) :=
  vals.map fun v => .cons (v.bind vi) .nil

/-- A database where `a` holds `vals` and every other table is empty. -/
def dbOf (vals : List (Option Int)) : DB P where
  rows t := if h : t.name = "a" ∧ t.schema = I1 then h.2 ▸ rowsOf vals else []

/-- Falsify `probes` over `plan` with `a` holding `vals`. -/
def check (vals : List (Option Int)) (probes : List (Probe P)) {s : Schema P}
    (plan : Plan P [] s) (maxRows : Nat := 1000) : Report :=
  falsify (renderRow postgres) ({} : Postgres.Env) (dbOf vals) (fun n => if n = "a" then vals.length else 0)
    maxRows probes plan

/-- Each probe's name, guarantee, pairs checked, pairs skipped and violations. -/
def tallies (r : Report) : List (String × Guarantee × Nat × Nat × Nat) :=
  r.tallies.toList.map fun t => (t.name, t.relation, t.checked, t.skipped, t.violated)

/-- The listed violations as compact JSON, as a `falsify` response writes them. -/
def violations (r : Report) : List String :=
  r.violations.toList.map fun v => v.toJson.compress

/-- Override a rule's emitted guarantee to test the checker against false tags. -/
def withGuarantee (g : Guarantee) (r : Rule P) : Rule P :=
  fun p => (r p).map fun (q, _) => (q, g)

/-- The scan of `a`. -/
def scanA : Plan P [] I1 := .scan tA

/-- `a.0 = 1`. -/
def isOne : Expr P [.row I1] .bool := .eq c0 (int 1)

/-- `1 / a.0 = 1`: true on 1, false on other non-zero values, an error on 0. -/
def invIsOne : Expr P [.row I1] .bool := .eq (call2 .div (int 1) c0) (int 1)

/-! ## A bogus rule is caught -/

/-- Drop any filter: false as an `equiv` rule. -/
def dropFilter : Rule P
  | _, _, .filter p _ => some (p, .equiv)
  | _, _, _ => none

def dropFilterProbe : Probe P := .ofRule "dropFilter" [.equiv] dropFilter

-- The filter drops the row 2: a violation at the root, showing the extra row.
#guard tallies (check [some 1, some 2] [dropFilterProbe] (.filter scanA isOne))
  = [("dropFilter", .equiv, 1, 0, 1)]
#guard violations (check [some 1, some 2] [dropFilterProbe] (.filter scanA isOne))
  = [r#"{"node":0,"original":{"rows":{"count":1,"sample":[]}},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":2,"sample":[[2]]}}}"#]
-- Near miss: on a table where the filter drops nothing, the rule is not caught.
#guard tallies (check [some 1, some 1] [dropFilterProbe] (.filter scanA isOne))
  = [("dropFilter", .equiv, 1, 0, 0)]

/-- Drop a filter directly over a scan: false as an `equiv` rule. -/
def dropScanFilter : Rule P
  | _, _, .filter (.scan t) _ => some (.scan t, .equiv)
  | _, _, _ => none

-- The comparison is made at the node, not at the root: the rule fires only at
-- node 1, under a filter that keeps no row, so the two whole queries agree, but the
-- difference is still found at node 1.
#guard violations (check [some 1, some 2] [.ofRule "dropScanFilter" [.equiv] dropScanFilter]
    (.filter (.filter scanA isOne) (bool false)))
  = [r#"{"node":1,"original":{"rows":{"count":1,"sample":[]}},"probe":"dropScanFilter","relation":"equiv","rewritten":{"rows":{"count":2,"sample":[[2]]}}}"#]

/-! ## Errors: removed, introduced -/

/-- `σ[a ∧ b](p)` with `b` an error on a row `a` rejects. -/
def splitPlan : Plan P [] I1 := .filter scanA (.and isOne invIsOne)

-- `filterSplit` removes the error: a violation of `equiv`, allowed by `refinesRemoveErr`.
#guard tallies (check [some 1, some 0]
    [.ofRule "splitAsEquiv" [.equiv] (withGuarantee .equiv filterSplit),
     .ofRule "splitAsRefines" [.refines] (withGuarantee .refines filterSplit),
     .ofRule "splitAsRemoveErr" [.refinesRemoveErr] filterSplit] splitPlan)
  = [("splitAsEquiv", .equiv, 1, 0, 1), ("splitAsRefines", .refines, 1, 0, 1),
     ("splitAsRemoveErr", .refinesRemoveErr, 1, 0, 0)]
#guard violations (check [some 1, some 0]
    [.ofRule "splitAsEquiv" [.equiv] (withGuarantee .equiv filterSplit)] splitPlan)
  = [r#"{"node":0,"original":{"error":null},"probe":"splitAsEquiv","relation":"equiv","rewritten":{"rows":{"count":1,"sample":[[1]]}}}"#]
-- Near miss: with no row on which `b` errors, all three hold.
#guard tallies (check [some 1, some 2]
    [.ofRule "splitAsEquiv" [.equiv] (withGuarantee .equiv filterSplit),
     .ofRule "splitAsRemoveErr" [.refinesRemoveErr] filterSplit] splitPlan)
  = [("splitAsEquiv", .equiv, 1, 0, 0), ("splitAsRemoveErr", .refinesRemoveErr, 1, 0, 0)]

/-- Merge stacked filters without checking that the outer predicate cannot fail:
not a law (`SPEC.md` §6.5). -/
def mergeUnguarded (g : Guarantee) : Rule P
  | _, _, .filter (.filter p a) b => some (.filter p (.and a b), g)
  | _, _, _ => none

-- The merge introduces the error of `b` on the row `a` rejected: a violation under
-- every relation.
#guard tallies (check [some 1, some 0]
    [.ofRule "mergeAsEquiv" [.equiv] (mergeUnguarded .equiv),
     .ofRule "mergeAsRefines" [.refines] (mergeUnguarded .refines),
     .ofRule "mergeAsRemoveErr" [.refinesRemoveErr] (mergeUnguarded .refinesRemoveErr)]
    (.filter (.filter scanA isOne) invIsOne))
  = [("mergeAsEquiv", .equiv, 1, 0, 1), ("mergeAsRefines", .refines, 1, 0, 1),
     ("mergeAsRemoveErr", .refinesRemoveErr, 1, 0, 1)]
#guard violations (check [some 1, some 0]
    [.ofRule "mergeAsRemoveErr" [.refinesRemoveErr] (mergeUnguarded .refinesRemoveErr)]
    (.filter (.filter scanA isOne) invIsOne))
  = [r#"{"node":0,"original":{"rows":{"count":1,"sample":[[1]]}},"probe":"mergeAsRemoveErr","relation":"refinesRemoveErr","rewritten":{"error":null}}"#]
-- Both sides erroring holds under every relation.
#guard tallies (check [some 0] [.ofRule "mergeAsEquiv" [.equiv] (mergeUnguarded .equiv)]
    (.filter (.filter scanA (.not isOne)) invIsOne))
  = [("mergeAsEquiv", .equiv, 1, 0, 0)]

/-- A bogus rule that replaces any scan with an infinitely looping `letRec`
(exhausting recursive-CTE fuel): must be flagged as a violation, not silently skipped. -/
def divergeRule : Rule P
  | _, _, .scan t =>
    some (.letRec true (.scan t) (.relRef .here) (.relRef .here), .refinesRemoveErr)
  | _, _, _ => none

#guard tallies (check [some 1] [.ofRule "divergeRule" [.refinesRemoveErr] divergeRule] scanA (maxRows := 2000))
  = [("divergeRule", .refinesRemoveErr, 1, 0, 1)]
#guard violations (check [some 1] [.ofRule "divergeRule" [.refinesRemoveErr] divergeRule] scanA (maxRows := 2000))
  = [r#"{"node":0,"original":{"rows":{"count":1,"sample":[[1]]}},"probe":"divergeRule","relation":"refinesRemoveErr","rewritten":{"outOfFuel":null}}"#]

/-- A bogus rule that replaces a diverging `letRec` with a base table: must be
flagged as a violation under `.equiv` and `.refines`, and rendered with
`{"outOfFuel":null}` on the original side. -/
def dropDivergeRule (g : Guarantee) : Rule P
  | _, _, .letRec true _ _ _ => some (.values .nil, g)
  | _, _, _ => none

private def divergingScan : Plan P [] I1 :=
  .letRec true scanA (.relRef .here) (.relRef .here)

#guard tallies (check [some 1]
    [.ofRule "dropDivEquiv" [.equiv] (dropDivergeRule .equiv),
     .ofRule "dropDivRefines" [.refines] (dropDivergeRule .refines),
     .ofRule "dropDivRemoveErr" [.refinesRemoveErr] (dropDivergeRule .refinesRemoveErr)]
    divergingScan (maxRows := 2000))
  = [("dropDivEquiv", .equiv, 1, 0, 1),
     ("dropDivRefines", .refines, 1, 0, 1),
     ("dropDivRemoveErr", .refinesRemoveErr, 0, 1, 0)]
#guard violations (check [some 1] [.ofRule "dropDivEquiv" [.equiv] (dropDivergeRule .equiv)] divergingScan (maxRows := 2000))
  = [r#"{"node":0,"original":{"outOfFuel":null},"probe":"dropDivEquiv","relation":"equiv","rewritten":{"rows":{"count":0,"sample":[]}}}"#]

/-! ## Bags -/

/-- The rows of a `values` plan as a list, and back. -/
def rowList {Γ : Ctx P} {s : Schema P} : Rows P Γ s → List (Exprs P Γ s)
  | .nil => []
  | .cons es rs => es :: rowList rs

def rowsFrom {Γ : Ctx P} {s : Schema P} : List (Exprs P Γ s) → Rows P Γ s
  | [] => .nil
  | es :: rest => .cons es (rowsFrom rest)

/-- Reverse the rows of `values`: an `equiv` rule, since order is not observable. -/
def reverseValues : Rule P
  | _, _, .values rs => some (.values (rowsFrom (rowList rs).reverse), .equiv)
  | _, _, _ => none

/-- Replace the first row of `values` by its last: the same rows, the wrong counts. -/
def firstToLast : Rule P
  | _, _, .values rs => match (rowList rs).reverse, rowList rs with
    | last :: _, _ :: rest => some (.values (rowsFrom (last :: rest)), .equiv)
    | _, _ => none
  | _, _, _ => none

/-- `VALUES (1), (1), (2)`. -/
def dupValues : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) .nil)))

-- Order is ignored.
#guard tallies (check [] [.ofRule "reverseValues" [.equiv] reverseValues] dupValues)
  = [("reverseValues", .equiv, 1, 0, 0)]
-- Multiplicity is not: {1, 1, 2} and {2, 1, 2} have the same rows and sizes.
#guard tallies (check [] [.ofRule "firstToLast" [.equiv] firstToLast] dupValues)
  = [("firstToLast", .equiv, 1, 0, 1)]
#guard violations (check [] [.ofRule "firstToLast" [.equiv] firstToLast] dupValues)
  = [r#"{"node":0,"original":{"rows":{"count":3,"sample":[[1]]}},"probe":"firstToLast","relation":"equiv","rewritten":{"rows":{"count":3,"sample":[[2]]}}}"#]
-- `NULL` is a value of its own in a bag.
#guard match EvalRes.of (renderRow postgres) (.ok (rowsOf [none, some 1])),
    EvalRes.of (renderRow postgres) (.ok (rowsOf [some 1, none])) with
  | .outcome a, .outcome b => holds .equiv a b
  | _, _ => false
#guard match EvalRes.of (renderRow postgres) (.ok (rowsOf [none, none])),
    EvalRes.of (renderRow postgres) (.ok (rowsOf [none])) with
  | .outcome a, .outcome b => !holds .equiv a b
  | _, _ => false

/-! ## The row limit -/

/-- `a ⋈ a` on `TRUE`. -/
def selfJoin : Plan P [] (I1 ++ I1) := .join .inner scanA scanA (bool true)

-- With two rows the join's bound is 4: over a limit of 3 the comparison is skipped,
-- not checked; at 4 it is checked.
#guard tallies (check [some 1, some 2] [.ofRule "joinComm" [.equiv] joinComm] selfJoin (maxRows := 3))
  = [("joinComm", .equiv, 0, 1, 0)]
#guard tallies (check [some 1, some 2] [.ofRule "joinComm" [.equiv] joinComm] selfJoin (maxRows := 4))
  = [("joinComm", .equiv, 1, 0, 0)]
-- A bogus rule over the limit is skipped, never reported.
#guard tallies (check [some 1, some 2] [dropFilterProbe] (.filter selfJoin (bool false)) (maxRows := 3))
  = [("dropFilter", .equiv, 0, 1, 0)]

/-! ## The general form: a law that is not a rule -/

/-- The ternary partition law at `filter p e`: `p` against the `UNION ALL` of its
rows where `e` is true, false and `NULL`. An error in `e` makes it fail. -/
def ternaryPairs : {s : Schema P} → Plan P [] s → List (Plan P [] s × Plan P [] s)
  | _, .filter p e =>
    [(p, .setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
      (.filter p (.isNull e)))]
  | _, _ => []

def ternary : Probe P := .ofLaw "ternary" .equiv fun p => (ternaryPairs p).map (⟨_, ·⟩)

#guard tallies (check [some 1, none, some 2, some 1] [ternary] (.filter scanA isOne))
  = [("ternary", .equiv, 1, 0, 0)]
-- An erroring predicate: the original `a` succeeds, the partitions fail.
#guard tallies (check [some 1, some 0] [ternary] (.filter scanA invIsOne))
  = [("ternary", .equiv, 1, 0, 1)]
-- The registered probes state the law the other way round (`filter_partition`): the
-- union is the original, so its error is removed, which `refinesRemoveErr` allows; the
-- `refines` form is instantiated only at an error-free predicate, and the `equiv` form
-- also requires a statically deterministic input.
#guard tallies (check [some 1, some 0]
    (laws.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA invIsOne))
  = [("filter_partition", .refinesRemoveErr, 1, 0, 0),
     ("filter_partition_refines", .refines, 0, 0, 0),
     ("filter_partition_equiv", .equiv, 0, 0, 0)]
#guard tallies (check [some 1, none, some 2, some 1]
    (laws.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA isOne))
  = [("filter_partition", .refinesRemoveErr, 1, 0, 0),
     ("filter_partition_refines", .refines, 1, 0, 0),
     ("filter_partition_equiv", .equiv, 1, 0, 0)]

/-! ## Expression laws at a node's predicate -/

/-- The non-law `e AND NULL → NULL`, under a `NOT` so that a filter can tell the
two apart: `NOT (FALSE AND NULL)` is `TRUE`, `NOT NULL` is `NULL`. -/
def andNull : Probe P :=
  .ofPredicateLaw "andNull" .equiv fun e => [(.not (.and e (.lit none)), .not (.lit none))]

-- `a.0 = 1` is `FALSE` on the row 2: caught.
#guard tallies (check [some 1, some 2] [andNull] (.filter scanA isOne)) = [("andNull", .equiv, 1, 0, 1)]
-- Near miss: where `e` is never `FALSE` the two sides agree.
#guard tallies (check [some 1, none] [andNull] (.filter scanA isOne)) = [("andNull", .equiv, 1, 0, 0)]
-- A join condition is instantiated too; a node without a predicate is not.
#guard tallies (check [some 1, some 2] [andNull] (.join .inner scanA scanA (.eq c0 (int 1))))
  = [("andNull", .equiv, 1, 0, 1)]
#guard tallies (check [some 1, some 2] [andNull] (.distinct scanA)) = [("andNull", .equiv, 0, 0, 0)]

/-! ## The registry -/

/-- The registry at the test dialect. -/
def registry : List (Probe P) := probes

/-- Every pre-seeded `(probe, guarantee)` pair in registry order, pinned by hand: a
probe or guarantee dropped from the registry, or changed by accident, fails here. A
new rule adds its entries here; a new law with no rule adds its own. -/
def registered : List (String × Guarantee) :=
  [ ("filterSplit", .equiv), ("filterSplit", .refinesRemoveErr)
  , ("filterMerge", .equiv), ("filterMerge@lhs", .equiv)
  , ("filterComm", .equiv), ("filterComm", .refinesRemoveErr)
  , ("filterComm@lhs", .equiv), ("filterComm@lhs", .refinesRemoveErr)
  , ("filterTrue", .equiv), ("filterTrue@lhs", .equiv)
  , ("filterFalse", .equiv), ("filterFalse", .refinesRemoveErr)
  , ("filterFalse@lhs", .equiv), ("filterFalse@lhs", .refinesRemoveErr)
  , ("filterPushUnion", .equiv), ("filterPushUnion@lhs", .equiv)
  , ("filterIntoJoin", .equiv), ("filterIntoJoin@lhs", .equiv)
  , ("filterPushJoinLeft", .equiv), ("filterPushJoinLeft", .refinesRemoveErr)
  , ("filterPushJoinLeft@lhs", .equiv), ("filterPushJoinLeft@lhs", .refinesRemoveErr)
  , ("filterPushJoinRight", .equiv), ("filterPushJoinRight", .refinesRemoveErr)
  , ("filterPushJoinRight@lhs", .equiv), ("filterPushJoinRight@lhs", .refinesRemoveErr)
  , ("filterPushDistinct", .equiv), ("filterPushDistinct@lhs", .equiv)
  , ("filterPushProject", .equiv), ("filterPushProject", .refinesRemoveErr)
  , ("filterPushProject@lhs", .equiv), ("filterPushProject@lhs", .refinesRemoveErr)
  , ("joinComm", .equiv)
  , ("joinAssocRight", .equiv), ("joinAssocRight", .refinesRemoveErr)
  , ("joinAssocLeft", .equiv), ("joinAssocLeft", .refinesRemoveErr)
  , ("joinFalse", .equiv), ("joinFalse", .refinesRemoveErr)
  , ("joinFalse@lhs", .equiv), ("joinFalse@lhs", .refinesRemoveErr)
  , ("joinCondSplit", .equiv), ("joinCondSplit", .refinesRemoveErr)
  , ("joinCondSplit@lhs", .equiv), ("joinCondSplit@lhs", .refinesRemoveErr)
  , ("leftJoinToInner", .equiv), ("leftJoinToInner", .refinesRemoveErr)
  , ("leftJoinToInner@lhs", .equiv), ("leftJoinToInner@lhs", .refinesRemoveErr)
  , ("fullJoinToLeft", .equiv), ("fullJoinToLeft", .refinesRemoveErr)
  , ("fullJoinToLeft@lhs", .equiv), ("fullJoinToLeft@lhs", .refinesRemoveErr)
  , ("leftJoinElimUnique", .equiv), ("leftJoinElimUnique", .refinesRemoveErr)
  , ("leftJoinElimUnique@lhs", .equiv), ("leftJoinElimUnique@lhs", .refinesRemoveErr)
  , ("unionComm", .equiv), ("unionComm@lhs", .equiv)
  , ("unionAssoc", .equiv), ("unionAssoc@lhs", .equiv)
  , ("unionEmpty", .equiv), ("unionEmpty@lhs", .equiv)
  , ("unionDistinctComm", .equiv), ("unionDistinctComm@lhs", .equiv)
  , ("unionDistinctAssoc", .equiv), ("unionDistinctAssoc@lhs", .equiv)
  , ("unionDistinctEmpty", .equiv), ("unionDistinctEmpty@lhs", .equiv)
  , ("unionDistinctSelf", .equiv), ("unionDistinctSelf", .refines)
  , ("unionDistinctSelf@lhs", .equiv), ("unionDistinctSelf@lhs", .refines)
  , ("intersectComm", .equiv), ("intersectComm@lhs", .equiv)
  , ("intersectAssoc", .equiv), ("intersectAssoc@lhs", .equiv)
  , ("intersectEmpty", .equiv), ("intersectEmpty", .refinesRemoveErr)
  , ("intersectEmpty@lhs", .equiv), ("intersectEmpty@lhs", .refinesRemoveErr)
  , ("intersectDistinctSelf", .equiv), ("intersectDistinctSelf", .refines)
  , ("intersectDistinctSelf@lhs", .equiv), ("intersectDistinctSelf@lhs", .refines)
  , ("exceptEmptyRight", .equiv), ("exceptEmptyRight", .refines)
  , ("exceptEmptyRight@lhs", .equiv), ("exceptEmptyRight@lhs", .refines)
  , ("exceptEmptyLeft", .equiv), ("exceptEmptyLeft", .refinesRemoveErr)
  , ("exceptEmptyLeft@lhs", .equiv), ("exceptEmptyLeft@lhs", .refinesRemoveErr)
  , ("exceptSelf", .equiv), ("exceptSelf", .refinesRemoveErr)
  , ("exceptSelf@lhs", .equiv), ("exceptSelf@lhs", .refinesRemoveErr)
  , ("distinctIdem", .equiv), ("distinctIdem@lhs", .equiv)
  , ("distinctValues", .equiv), ("distinctValues@lhs", .equiv)
  , ("distinctUnique", .equiv), ("distinctUnique@lhs", .equiv)
  , ("filterPushAggregate", .equiv), ("filterPushAggregate", .refinesRemoveErr)
  , ("filterPushAggregate@lhs", .equiv), ("filterPushAggregate@lhs", .refinesRemoveErr)
  , ("aggKeysNoCalls", .equiv), ("aggKeysNoCalls@lhs", .equiv)
  , ("aggUniqueSimplify", .equiv), ("aggUniqueSimplify@lhs", .equiv)
  , ("aggDupInsensitiveDrop", .equiv), ("aggDupInsensitiveDrop@lhs", .equiv)
  , ("limitZero", .equiv), ("limitZero", .refinesRemoveErr)
  , ("limitZero@lhs", .equiv), ("limitZero@lhs", .refinesRemoveErr)
  , ("limitNoneZero", .equiv), ("limitNoneZero@lhs", .equiv)
  , ("limitProject", .equiv), ("limitProject", .refinesRemoveErr)
  , ("limitProject@lhs", .equiv), ("limitProject@lhs", .refinesRemoveErr)
  , ("limitPushUnionAll", .equiv), ("limitPushUnionAll@lhs", .equiv)
  , ("projectId", .equiv), ("projectId@lhs", .equiv)
  , ("projectFuse", .equiv), ("projectFuse", .refinesRemoveErr)
  , ("projectFuse@lhs", .equiv), ("projectFuse@lhs", .refinesRemoveErr)
  , ("projectPrune", .equiv), ("projectPrune", .refinesRemoveErr)
  , ("projectPrune@lhs", .equiv), ("projectPrune@lhs", .refinesRemoveErr)
  , ("projectPushUnion", .equiv), ("projectPushUnion@lhs", .equiv)
  , ("projectPullJoinLeft", .equiv)
  , ("projectPullJoinRight", .equiv)
  , ("filterQuantToDepJoin", .equiv), ("filterQuantToDepJoin@lhs", .equiv)
  , ("subqueryToDepJoin", .equiv), ("subqueryToDepJoin@lhs", .equiv)
  , ("depJoinToJoin", .equiv), ("depJoinToJoin", .refines)
  , ("depJoinToJoin@lhs", .equiv), ("depJoinToJoin@lhs", .refines)
  , ("singleToLeft", .equiv), ("singleToLeft", .refinesRemoveErr)
  , ("singleToLeft@lhs", .equiv), ("singleToLeft@lhs", .refinesRemoveErr)
  , ("antiNAToAnti", .equiv), ("antiNAToAnti@lhs", .equiv)
  , ("iteTrueFalseCond", .equiv)
  , ("quantFilterToJoin", .equiv), ("quantFilterToJoin", .refines)
  , ("quantFilterToJoin@lhs", .equiv), ("quantFilterToJoin@lhs", .refines)
  , ("depJoinFilter", .equiv), ("depJoinFilter@lhs", .equiv)
  , ("depJoinProject", .equiv), ("depJoinProject@lhs", .equiv)
  , ("depJoinDomain", .equiv), ("depJoinDomain@lhs", .equiv)
  , ("depJoinAggregate", .equiv), ("depJoinAggregate@lhs", .equiv)
  , ("depJoinSetOp", .equiv), ("depJoinSetOp@lhs", .equiv)
  , ("depJoinDistinct", .equiv), ("depJoinDistinct@lhs", .equiv)
  , ("depJoinProjectExprs", .equiv), ("depJoinProjectExprs@lhs", .equiv)
  , ("depJoinJoin", .equiv), ("depJoinJoin", .refines)
  , ("depJoinJoin@lhs", .equiv), ("depJoinJoin@lhs", .refines)
  , ("depJoinValues", .equiv), ("depJoinValues@lhs", .equiv)
  , ("decorrelate", .equiv), ("decorrelate@lhs", .equiv)
  , ("normalize", .equiv)
  , ("andComm", .equiv)
  , ("orComm", .equiv)
  , ("andAssoc", .equiv)
  , ("orAssoc", .equiv)
  , ("andSwap", .equiv)
  , ("orSwap", .equiv)
  , ("eqComm", .equiv)
  , ("notDistinctComm", .equiv)
  , ("notAnd", .equiv)
  , ("notOr", .equiv), ("notOr@lhs", .equiv)
  , ("notNot", .equiv)
  , ("andTrue", .equiv), ("andTrue@lhs", .equiv)
  , ("orFalse", .equiv), ("orFalse@lhs", .equiv)
  , ("andFalse", .equiv), ("andFalse", .refinesRemoveErr)
  , ("andFalse@lhs", .equiv), ("andFalse@lhs", .refinesRemoveErr)
  , ("orTrue", .equiv), ("orTrue", .refinesRemoveErr)
  , ("orTrue@lhs", .equiv), ("orTrue@lhs", .refinesRemoveErr)
  , ("andSelf", .equiv)
  , ("orSelf", .equiv)
  , ("iteLit", .equiv), ("iteLit@lhs", .equiv)
  , ("iteSelf", .equiv), ("iteSelf", .refinesRemoveErr)
  , ("coalesceNull", .equiv), ("coalesceNull@lhs", .equiv)
  , ("coalesceAssoc", .equiv), ("coalesceAssoc@lhs", .equiv)
  , ("coalesceNotNull", .equiv)
  , ("coalesceSelf", .equiv)
  , ("isNullNotNull", .equiv), ("isNullNotNull", .refinesRemoveErr)
  , ("letRelId", .equiv), ("letRelId@lhs", .equiv)
  , ("letRelUnused", .equiv), ("letRelUnused", .refinesRemoveErr)
  , ("letRelUnused@lhs", .equiv), ("letRelUnused@lhs", .refinesRemoveErr)
  , ("letRelInline", .equiv), ("letRelInline", .refinesRemoveErr)
  , ("letRelInline@lhs", .equiv), ("letRelInline@lhs", .refinesRemoveErr)
  , ("letRelAssoc", .equiv), ("letRelAssoc@lhs", .equiv)
  , ("filterPushLetRel", .equiv), ("filterPushLetRel@lhs", .equiv)
  , ("projectPushLetRel", .equiv), ("projectPushLetRel@lhs", .equiv)
  , ("windowNil", .equiv), ("windowNil@lhs", .equiv)
  , ("windowEmpty", .equiv), ("windowEmpty@lhs", .equiv)
  , ("projectDropWindow", .equiv), ("projectDropWindow", .refinesRemoveErr)
  , ("projectDropWindow@lhs", .equiv), ("projectDropWindow@lhs", .refinesRemoveErr)
  , ("filterPushWindow", .equiv), ("filterPushWindow", .refinesRemoveErr)
  , ("filterPushWindow@lhs", .equiv), ("filterPushWindow@lhs", .refinesRemoveErr)
  , ("letRecUnused", .equiv), ("letRecUnused", .refinesRemoveErr)
  , ("letRecUnused@lhs", .equiv), ("letRecUnused@lhs", .refinesRemoveErr)
  , ("letRecEmptyBase", .equiv), ("letRecEmptyBase@lhs", .equiv)
  , ("letRecEmptyStep", .equiv), ("letRecEmptyStep@lhs", .equiv)
  , ("filterPushLetRec", .equiv), ("filterPushLetRec@lhs", .equiv)
  , ("projectPushLetRec", .equiv), ("projectPushLetRec@lhs", .equiv)
  , ("constFold", .equiv)
  , ("filterIsNullNotNull", .equiv)
  , ("joinCondToFilter", .equiv)
  , ("innerJoinUniqueToSemi", .equiv)
  , ("leftJoinNullToAnti", .equiv)
  , ("semiAntiDropDistinct", .equiv)
  , ("semiAntiDropDistinct@lhs", .equiv)
  , ("semiAntiPullProjectRight", .equiv)
  , ("semiAntiPullProjectRight@lhs", .equiv)
  , ("semiAntiPullFilterRight", .equiv)
  , ("semiAntiPullFilterRight@lhs", .equiv)
  , ("aggInnerJoinUniqueToSemi", .equiv)
  , ("distinctSetOpAbsorb", .equiv)
  , ("filterCommSubquery", .equiv)
  , ("filterRedundantEq", .equiv)
  , ("filterEqRewrite", .equiv)
  , ("filterPullJoinLeft", .equiv)
  , ("filterPullJoinRight", .equiv)
  , ("filterPushLeftJoinLeft", .equiv)
  , ("filterPushLeftJoinLeft", .refinesRemoveErr)
  , ("filterPushSemiAntiLeft", .equiv)
  , ("filterPushSemiAntiLeft", .refinesRemoveErr)
  , ("filterPushSemiAntiLeft@lhs", .equiv)
  , ("filterPushSemiAntiLeft@lhs", .refinesRemoveErr)
  , ("semiAntiPullJoinLeft", .equiv)
  , ("semiAntiPullJoinLeft@lhs", .equiv)
  , ("semiAntiPullJoinRight", .equiv)
  , ("semiAntiPullJoinRight@lhs", .equiv)
  , ("aggProjectCols", .equiv)
  , ("aggEmptyValues", .equiv)
  , ("aggDistinctDrop", .equiv)
  , ("projectPullSemiAntiLeft", .equiv)
  , ("projectPullSemiAntiLeft@lhs", .equiv)
  , ("iteIsNullToCoalesce", .equiv)
  , ("iteNullIfSelf", .equiv)
  , ("iteNullIfSelf", .refinesRemoveErr)
  , ("iteNestedSameCond", .equiv)
  , ("iteNotCond", .equiv)
  , ("neToNotEq", .equiv)
  , ("windowUniqueDropOrder", .equiv)
  , ("windowUniqueDropPartition", .equiv)
  , ("filter_partition", .refinesRemoveErr)
  , ("filter_partition_refines", .refines)
  , ("filter_partition_equiv", .equiv) ]

#guard registry.flatMap (fun pr => pr.guarantees.map (pr.name, ·)) = registered
-- `(name, guarantee)` pairs are unique: a report's tallies are merged by `(name, relation)`.
#guard registered.eraseDups.length = registered.length
-- Probe names are unique: `falsify --probes` selects probes by name (`selectProbes`).
#guard (registry.map (·.name)).eraseDups.length = registry.length
-- A filter selects the named probes of the registry, in registry order, and nothing else.
#guard ((selectProbes registry (some ["decorrelate@lhs", "filterSplit"])).toOption.getD []).map (·.name)
  = ["filterSplit", "decorrelate@lhs"]
#guard ((selectProbes registry none).toOption.getD []).length = registry.length
#guard (selectProbes registry (some ["decorrelate@rhs"])) matches .error (.fail "unknown probe decorrelate@rhs")

-- Permanent completeness invariant: every rule in `Sqlemma.catalog` (except the
-- two FK-only rules that cannot fire at `C = []`) must be registered in
-- `Sqlemma.Runner.rules`, and all catalog rule names must be unique.
def fkOnlyCatalogRules : List String := ["innerJoinElimFK", "leftJoinToInnerFK"]
#guard (Sqlemma.catalog (D := P) []).filterMap (fun e =>
  if fkOnlyCatalogRules.contains e.name || (Sqlemma.Runner.rules (D := P)).any (·.name == e.name)
  then none else some e.name) = []
#guard ((Sqlemma.catalog (D := P) []).map (·.name)).eraseDups.length =
  (Sqlemma.catalog (D := P) []).length

/-! ### Every `(probe, guarantee)` fires on some witness, and holds on every one -/

/-- `a.0 IS NOT NULL`, which cannot fail. -/
def notNull0 : Expr P [.row I1] .bool := .not (.isNull c0)

/-- `VALUES (1)`. -/
def oneRow : Plan P [] I1 := .values (.cons (.cons (int 1) .nil) .nil)

/-- `VALUES (0.0::float8), (-0.0::float8)`: a `.real` plan with non-injective `gkey`. -/
def realValues : Plan P [] [.real] :=
  .values (.cons (.cons (.lit (some (0.0 : Float))) .nil)
    (.cons (.cons (.lit (some (-0.0 : Float))) .nil) .nil))

/-- `SELECT 1 / 0`: a projection whose one expression always fails. -/
def failingProject : Plan P [] [.int] :=
  .project (.values (.cons .nil .nil)) (.cons (call2 .div (int 1) (int 0)) .nil)

/-- `a ⋈[1 / a.0 = 1] a`: a join whose condition can fail. -/
def failingJoin : Plan P [] (I1 ++ I1) :=
  .join .inner scanA scanA (.eq (call2 .div (int 1) c0) (int 1))

/-- A left-hand side of every Boolean rule over `a`'s row, one per column, so that
each Boolean rule fires at `.equiv` at a `project` of them: nested conjunctions and
disjunctions (association, commutation), `NOT` over each connective and over
`NOT`, each connective with each literal (units, zeros), `CASE` on `TRUE`,
`COALESCE` with a leading `NULL`, nested, and with a non-`NULL` first argument,
and `IS NULL` of a literal. -/
def booleanForms : Σ ts, Exprs P [.row I1] ts :=
  ⟨_, .cons (.and (.and isOne notNull0) isOne) <| .cons (.or (.or isOne notNull0) isOne) <|
    .cons (.and isOne (.and notNull0 isOne)) <| .cons (.or isOne (.or notNull0 isOne)) <|
    .cons (.notDistinct isOne notNull0) <|
    .cons (.not (.and isOne notNull0)) <| .cons (.not (.or isOne notNull0)) <|
    .cons (.not (.not isOne)) <| .cons (.and isOne (bool true)) <| .cons (.or isOne (bool false)) <|
    .cons (.and isOne (bool false)) <| .cons (.or isOne (bool true)) <|
    .cons (.ite (bool true) isOne notNull0) <| .cons (.coalesce (.lit none) isOne) <|
    .cons (.coalesce (.coalesce isOne notNull0) (bool true)) <| .cons (.coalesce (bool true) isOne) <|
    .cons (.isNull (int 1)) <| .cons (.and isOne isOne) <| .cons (.or isOne isOne) <|
    .cons (.ite isOne isOne isOne) <| .cons (.coalesce isOne isOne) .nil⟩

/-- `a.0 = s.0`, for `s` a subquery's row inside a filter on `a`. -/
def outerEqSub : Expr P [.row I1, .row I1] .bool := .eq (.var (.there (.here .here))) c0

/-- `SELECT count(*) FROM a AS a' WHERE a.0 = a'.0`, correlated with the outer row `a`. -/
def countCorrelated : Plan P [.row I1] [.int] :=
  .aggregate (.filter (.scan tA) outerEqSub) .scalar
    (.cons ⟨[], .countStar, .nil, false, none, []⟩ .nil)

/-- Plans on which, together, every registered `(probe, guarantee)` pair compares
something: the rules fire at their own nodes (at both `.equiv` and
`.refinesRemoveErr` for error-sensitive rules), and the input builders and law
probes at the filters, joins, projections, aggregates, limits, set operations
and `values` among them. -/
def witnesses : List (Σ s, Plan P [] s) :=
  [ -- Stacked filters: merge and commutation (`.equiv` and `.refinesRemoveErr`).
    ⟨_, .filter (.filter scanA isOne) notNull0⟩
  , ⟨_, .filter (.filter scanA invIsOne) notNull0⟩
    -- Conjunctive predicates, one with a conjunct that can fail: `filterSplit`.
  , ⟨_, .filter scanA (.and isOne notNull0)⟩
  , ⟨_, .filter scanA (.and isOne invIsOne)⟩
    -- Literal predicates, over safe and failing inputs: `filterTrue`, `filterFalse`.
  , ⟨_, .filter scanA (bool true)⟩
  , ⟨_, .filter scanA (bool false)⟩
  , ⟨_, .filter failingProject (bool false)⟩
    -- A filter over `UNION ALL`, over `distinct`, and over safe/failing projections.
  , ⟨_, .filter (.setOp .union true scanA scanA) isOne⟩
  , ⟨_, .filter (.distinct scanA) isOne⟩
  , ⟨_, .filter (.project scanA (.cons c0 .nil)) isOne⟩
  , ⟨_, .filter failingProject isOne⟩
    -- A filter over a safe or failing join, reading only its left input, and only its right.
  , ⟨_, .filter selfJoin (.isNull c0)⟩
  , ⟨_, .filter selfJoin (.isNull c1)⟩
  , ⟨_, .filter failingJoin (.isNull c0)⟩
  , ⟨_, .filter failingJoin (.isNull c1)⟩
    -- Outer join simplification (safe & failing predicates) and `@lhs` with filtered inputs.
  , ⟨_, .filter (.join .left scanA scanA (bool true)) (.eq c1 (int 1))⟩
  , ⟨_, .filter (.join .left scanA scanA (bool true)) (.and (.not (.isNull c1)) (.eq (call2 .div (int 1) c0) (int 1)))⟩
  , ⟨_, .filter (.join .full scanA scanA (bool true)) (.eq c0 (int 1))⟩
  , ⟨_, .filter (.join .full scanA scanA (bool true)) (.and (.not (.isNull c0)) (.eq (call2 .div (int 1) c1) (int 1)))⟩
  , ⟨_, .join .inner (.filter scanA invIsOne) (.filter scanA invIsOne) (bool true)⟩
    -- Left join elimination over unique right side (safe & failing).
  , ⟨_, .project (.join .left scanA (.distinct scanA) (.eq c0 c1)) (.cons c0 .nil)⟩
  , ⟨_, .project (.join .left scanA (.distinct failingProject) (.eq c0 c1)) (.cons c0 .nil)⟩
    -- Joins nested on the left and on the right: association (`.equiv` and `.refinesRemoveErr`).
  , ⟨_, .join .inner selfJoin scanA (bool true)⟩
  , ⟨_, .join .inner scanA selfJoin (bool true)⟩
  , ⟨_, .join .inner failingJoin scanA (bool true)⟩
  , ⟨_, .join .inner scanA failingJoin (bool true)⟩
    -- Join conditions: literal over safe/failing input, and conjunction with safe/failing rhs.
  , ⟨_, .join .inner scanA scanA (bool false)⟩
  , ⟨_, .join .inner failingProject scanA (bool false)⟩
  , ⟨_, .join .inner scanA scanA (.and (bool true) (.isNull c0))⟩
  , ⟨_, .join .inner scanA scanA (.and (bool true) (.eq (call2 .div (int 1) c0) (int 1)))⟩
    -- `UNION ALL`, `UNION DISTINCT`, `INTERSECT`, `EXCEPT` (safe, failing, and `.real`).
  , ⟨_, .setOp .union true (.setOp .union true scanA scanA) (.values .nil)⟩
  , ⟨_, .setOp .union false (.setOp .union false scanA scanA) (.values .nil)⟩
  , ⟨_, .setOp .intersect true (.setOp .intersect true scanA scanA) (.values .nil)⟩
  , ⟨_, .setOp .intersect false failingProject (.values .nil)⟩
  , ⟨_, .setOp .except true scanA (.values .nil)⟩
  , ⟨_, .setOp .except true realValues (.values .nil)⟩
  , ⟨_, .setOp .except true (.values .nil) scanA⟩
  , ⟨_, .setOp .except true (.values .nil) failingProject⟩
    -- `distinct` over `distinct`, over a one-row `values`, and over `limit 1`.
  , ⟨_, .distinct (.distinct scanA)⟩
  , ⟨_, .distinct oneRow⟩
  , ⟨_, .distinct (.limit scanA [] (some 1) 0)⟩
    -- Aggregates: filter pushdown (error-free `count` & fallible `sum`), key-only over unique,
    -- unique-key `DISTINCT` drop, and duplicate-insensitive `MIN(DISTINCT ...)`.
  , ⟨_, .filter (.aggregate scanA (.keys (.cons .here .nil))
      (.cons ⟨[.int], .count .int, .cons .here .nil, false, none, []⟩ .nil)) (.eq c0 (int 1))⟩
  , ⟨_, .filter (.aggregate realValues (.keys (.cons .here .nil))
      (.cons ⟨[.real], .sumR, .cons .here .nil, false, none, []⟩ .nil)) (.isNull (.var (.here .here)))⟩
  , ⟨_, .aggregate (.distinct scanA) (.keys (.cons .here .nil)) .nil⟩
  , ⟨_, .aggregate (.distinct scanA) (.keys (.cons .here .nil))
      (.cons ⟨[.int], .count .int, .cons .here .nil, true, none, []⟩ .nil)⟩
  , ⟨_, .aggregate scanA .scalar
      (.cons ⟨[.int], .min .int, .cons .here .nil, true, none, []⟩ .nil)⟩
    -- Limits: zero (safe & failing), vacuous, push through project (safe & failing), push into `UNION ALL`.
  , ⟨_, .limit scanA [] (some 0) 0⟩
  , ⟨_, .limit failingProject [] (some 0) 0⟩
  , ⟨_, .limit scanA [] none 0⟩
  , ⟨_, .limit (.project scanA (.cons c0 .nil)) [⟨.int, .here, false, false⟩] (some 2) 0⟩
  , ⟨_, .limit (.project scanA (.cons c0 (.cons (call2 .div (int 1) c0) .nil)))
      [⟨.int, .here, false, false⟩] (some 2) 0⟩
  , ⟨_, .limit (.setOp .union true scanA scanA) [⟨.int, .here, false, false⟩] (some 2) 1⟩
    -- Stacked projections (safe and dropping a failing column), and a projection over `UNION ALL`.
  , ⟨_, .project (.project scanA (.cons c0 (.cons c0 .nil))) (.cons c0 .nil)⟩
  , ⟨_, .project (.project scanA (.cons c0 (.cons (call2 .div (int 1) c0) .nil))) (.cons c0 .nil)⟩
  , ⟨_, .project (.setOp .union true scanA scanA) (.cons c0 .nil)⟩
    -- Every Boolean rule's left-hand side (`.equiv`), plus `.refinesRemoveErr` forms.
  , ⟨_, .project scanA booleanForms.2⟩
  , ⟨_, .filter scanA (.and invIsOne (bool false))⟩
  , ⟨_, .filter scanA (.or invIsOne (bool true))⟩
  , ⟨_, .filter scanA (.isNull (.coalesce (call2 .div (int 1) c0) (int 1)))⟩
  , ⟨_, .filter scanA (.ite invIsOne isOne isOne)⟩
    -- Self-idempotence / self-cancellation set operations (deterministic/nondeterministic, safe/failing).
  , ⟨_, .setOp .union false (.limit scanA [] (some 1) 0) (.limit scanA [] (some 1) 0)⟩
  , ⟨_, .setOp .intersect false scanA scanA⟩
  , ⟨_, .setOp .intersect false (.limit scanA [] (some 1) 0) (.limit scanA [] (some 1) 0)⟩
  , ⟨_, .setOp .except true scanA scanA⟩
  , ⟨_, .setOp .except true failingProject failingProject⟩
    -- `NOT IN` and `IN` over a deterministic and a nondeterministic (`LIMIT 1`) subquery:
    -- the quantified-filter rules, and the dependent joins built from them, at both guarantees.
  , ⟨_, .filter scanA (.not (.quant .any (.scan tA) outerEqSub))⟩
  , ⟨_, .filter scanA (.quant .any (.limit (.scan tA) [] (some 1) 0) outerEqSub)⟩
    -- Dependent joins as corpus nodes: `single` over several rows and over `LIMIT 1`, and `antiNA`.
  , ⟨_, .depJoin .single scanA (.scan tA) (bool true)⟩
  , ⟨_, .depJoin .single scanA (.limit (.scan tA) [] (some 1) 0) (bool true)⟩
  , ⟨_, .depJoin .antiNA scanA (.scan tA) (bool true)⟩
    -- A correlated `EXISTS` over a projected filter, and dependent joins whose right
    -- side has a filter or a projection at its top: the pushdown rules.
  , ⟨_, .filter scanA (.quant .any (.project (.filter (.scan tA) outerEqSub) (.cons c0 .nil))
      (bool true))⟩
  , ⟨_, .depJoin .semi scanA (.filter (.scan tA) outerEqSub) (bool true)⟩
  , ⟨_, .depJoin .left scanA (.project (.scan tA) (.cons c0 .nil)) (.eq c0 c1)⟩
    -- A correlated `COUNT(*)` subquery, and the `inner` dependent join of a domain with
    -- it: the scalar aggregate rule.
  , ⟨_, .filter scanA (.eq c0 (.scalar .errorOnMany countCorrelated))⟩
  , ⟨_, .depJoin .inner (.distinct scanA) countCorrelated (bool true)⟩
    -- The `inner` dependent join of a domain with a correlated `EXCEPT`: the set
    -- operation rule.
  , ⟨_, .depJoin .inner (.distinct scanA)
      (.setOp .except false (.filter (.scan tA) outerEqSub) (.values .nil)) (bool true)⟩
    -- And with a correlated `DISTINCT`: the `DISTINCT` rule.
  , ⟨_, .depJoin .inner (.distinct scanA) (.distinct (.filter (.scan tA) outerEqSub)) (bool true)⟩
    -- `inner` dependent joins with a computing projection, a join with an uncorrelated
    -- deterministic or nondeterministic (`LIMIT 1`) input, and a one-row `VALUES` reading the
    -- left row: the inner pushdown rules, the join's at both guarantees.
  , ⟨_, .depJoin .inner scanA
      (.project (.scan tA) (.cons (call2 .add c0 (.var (.there (.here .here)))) .nil)) (bool true)⟩
  , ⟨_, .depJoin .inner scanA (.join .inner (.filter (.scan tA) outerEqSub) (.scan tA) (bool true))
      (bool true)⟩
  , ⟨_, .depJoin .inner scanA
      (.join .inner (.filter (.scan tA) outerEqSub) (.limit (.scan tA) [] (some 1) 0) (bool true))
      (bool true)⟩
  , ⟨_, .depJoin .inner scanA (.values (.cons (.cons (call2 .add c0 (int 1)) .nil) .nil))
      (.eq c0 c1)⟩
    -- CTEs (`letRel`), window functions (`window`), and recursive CTEs (`letRec`),
    -- covering both `.equiv` and `.refinesRemoveErr` where conditional.
  , ⟨_, .letRel scanA (.relRef .here)⟩
  , ⟨_, .letRel scanA (.values .nil : Plan P [.rel I1] I1)⟩
  , ⟨_, .letRel failingProject (.values .nil : Plan P [.rel I1] I1)⟩
  , ⟨_, .letRel scanA (.filter (.relRef .here) (bool true))⟩
  , ⟨_, .letRel failingProject (.filter (.relRef .here) (bool true))⟩
  , ⟨_, .letRel (.letRel scanA (.relRef .here)) (.relRef .here)⟩
  , ⟨_, .filter (.letRel scanA (.relRef .here)) isOne⟩
  , ⟨_, .project (.letRel scanA (.relRef .here)) (.cons c0 .nil)⟩
  , ⟨_, .window scanA .nil⟩
  , ⟨_, .window (.values .nil : Plan P [] I1) (.cons (rnWinCall .nil) .nil)⟩
  , ⟨_, .project (.window scanA (.cons (rnWinCall .nil) .nil))
      (.cons (.var (.here (Col.inl (D := P) (b := [.int]) .here))) .nil)⟩
  , ⟨_, .project (.window realValues
        (.cons ⟨.agg .sumR (.cons .here .nil) none, [], .nil, [],
          .rows .unboundedPreceding .unboundedFollowing⟩ .nil))
      (.cons (.var (.here (Col.inl (D := P) (b := [.real]) .here))) .nil)⟩
  , ⟨_, .filter (.window scanA (.cons (rnWinCall (.cons .here .nil)) .nil))
      (.not (.isNull (.var (.here (Col.inl (D := P) (b := [.int]) .here)))))⟩
  , ⟨_, .filter (.window realValues
        (.cons ⟨.agg .sumR (.cons .here .nil) none, [.real], .cons .here .nil, [],
          .rows .unboundedPreceding .unboundedFollowing⟩ .nil))
      (.not (.isNull (.var (.here (Col.inl (D := P) (b := [.real]) .here)))))⟩
  , ⟨_, .letRec true scanA (.values .nil) (.values .nil : Plan P [.rel I1] I1)⟩
  , ⟨_, .letRec true failingProject (.values .nil) (.values .nil : Plan P [.rel I1] I1)⟩
  , ⟨_, .letRec true (.values .nil : Plan P [] I1) (.relRef .here) (.relRef .here)⟩
  , ⟨_, .letRec true scanA (.values .nil) (.relRef .here)⟩
  , ⟨_, .filter (.letRec true scanA (.values .nil) (.relRef .here)) isOne⟩
  , ⟨_, .project (.letRec true scanA (.values .nil) (.relRef .here)) (.cons c0 .nil)⟩
    -- Column projections on inner-join inputs: `projectPullJoinLeft`, `projectPullJoinRight`.
  , ⟨_, .join .inner (.project scanA (.cons c0 .nil)) scanA (bool true)⟩
  , ⟨_, .join .inner scanA (.project scanA (.cons c0 .nil)) (bool true)⟩
    -- `CASE WHEN e THEN TRUE ELSE FALSE END` in filter/join: `iteTrueFalseCond`.
  , ⟨_, .filter scanA (.ite isOne (bool true) (bool false))⟩
    -- Constant folding, `IS NULL` on non-null col, `joinCondToFilter`, semi/anti rules,
    -- and `distinctSetOpAbsorb`.
  , ⟨_, .project scanA (.cons (call2 .add (int 1) (int 2)) .nil)⟩
  , ⟨_, .filter (.filter scanA notNull0) (.isNull c0)⟩
  , ⟨_, .project (.join .inner scanA (.distinct scanA) (.eq c0 c1)) (.cons c0 .nil)⟩
  , ⟨_, .project (.filter (.join .left scanA (.filter scanA notNull0) (.eq c0 c1)) (.isNull c1))
      (.cons c0 .nil)⟩
  , ⟨_, .join .semi scanA (.distinct scanA) (.eq c0 c1)⟩
  , ⟨_, .join .semi scanA (.project scanA (.cons c0 .nil)) (.eq c0 c1)⟩
  , ⟨_, .join .semi scanA (.filter scanA isOne) (.eq c0 c1)⟩
  , ⟨_, .aggregate (.join .inner scanA (.distinct scanA) (.eq c0 c1)) (.keys (.cons .here .nil))
      (.cons ⟨[], .countStar, .nil, false, none, []⟩ .nil)⟩
  , ⟨_, .setOp .union false (.distinct scanA) scanA⟩
    -- Witnesses for the Wave 0B completeness rules (filter, semi/anti, agg, boolean, window).
  , ⟨_, .filter (.filter scanA (.quant .any (.scan tA) (bool true))) isOne⟩
  , ⟨_, .filter (.filter scanA isOne) isOne⟩
  , ⟨_, .filter (.filter (.join .inner scanA scanA (bool true)) (.eq c0 c1)) (.eq c1 (int 1))⟩
  , ⟨_, .join .inner (.filter scanA isOne) scanA (bool true)⟩
  , ⟨_, .join .inner scanA (.filter scanA isOne) (bool true)⟩
  , ⟨_, .filter (.join .left scanA scanA (bool true)) (.eq c0 (int 1))⟩
  , ⟨_, .filter (.join .left scanA scanA (.eq (call2 .div (int 1) c0) (int 1))) (.eq c0 (int 1))⟩
  , ⟨_, .filter (.join .semi scanA scanA (bool true)) isOne⟩
  , ⟨_, .filter (.join .semi scanA scanA (.eq (call2 .div (int 1) c0) (int 1))) isOne⟩
  , ⟨_, .join .inner (.join .semi scanA scanA (.eq c0 c1)) scanA (bool true)⟩
  , ⟨_, .join .inner scanA (.join .semi scanA scanA (.eq c0 c1)) (bool true)⟩
  , ⟨_, .aggregate (.project scanA (.cons c0 .nil)) (.keys (.cons .here .nil)) .nil⟩
  , ⟨_, .aggregate (.values .nil : Plan P [] I1) (.keys (.cons .here .nil)) .nil⟩
  , ⟨_, .aggregate (.distinct scanA) .scalar
      (.cons ⟨[.int], .min .int, .cons .here .nil, false, none, []⟩ .nil)⟩
  , ⟨_, .join .semi (.project scanA (.cons c0 .nil)) scanA (.eq c0 c1)⟩
  , ⟨_, .project scanA (.cons (.ite (.isNull c0) (int 0) c0) <|
      .cons (.ite (.eq c0 c0) (.lit none) c0) <|
      .cons (.ite isOne (.ite isOne (int 1) (int 2)) (int 3)) <|
      .cons (.ite (.not (.isNull c0)) (int 1) (int 2)) <|
      .cons (call2 (.ne .int) c0 (int 1)) .nil)⟩
  , ⟨_, .project scanA
      (.cons (.ite (.eq (call2 .div (int 1) c0) (call2 .div (int 1) c0)) (.lit none) (call2 .div (int 1) c0)) .nil)⟩
  , ⟨_, .window (.distinct scanA)
      (.cons ⟨.rowNumber, [.int], .cons .here .nil, [⟨.int, .here, false, false⟩],
        .rows .unboundedPreceding .currentRow⟩ .nil)⟩
  , ⟨_, .window (.aggregate scanA (.keys (.cons .here .nil))
        (.cons ⟨[], .countStar, .nil, false, none, []⟩ .nil))
      (.cons ⟨.rowNumber, [.int, .int], .cons .here (.cons (.there .here) .nil), [],
        .rows .unboundedPreceding .currentRow⟩ .nil)⟩ ]

/-- `a`'s rows under the witnesses: a `NULL`, a duplicate, and a 0, on which
`1 / a.0` fails. -/
def witnessRows : List (Option Int) := [some 1, none, some 2, some 0, some 1]

/-- Each registered `(probe, guarantee)` pair, and its comparisons checked and
violated, summed over the witnesses. -/
def witnessTallies : List (String × Guarantee × Nat × Nat) :=
  witnesses.foldl (init := registered.map fun (n, g) => (n, g, 0, 0)) fun acc ⟨_, w⟩ =>
    List.zipWith (fun (n, g, c, v) (t : Tally) => (n, g, c + t.checked, v + t.violated)) acc
      (check witnessRows registry w).tallies.toList

-- Every registered `(probe, guarantee)` pair compares something on some witness, and
-- no comparison on any witness violates its probe's guarantee.
#guard witnessTallies.filterMap (fun (n, g, c, v) => if c = 0 ∨ v ≠ 0 then some (n, g) else none) = []

/-! ### Input builders, and the preconditions their rules check on them -/

/-- The registered probes with the given names, in registry order. -/
def named (names : List String) : List (Probe P) := registry.filter (names.contains ·.name)

/-- The probes run on the inputs built at a `project`. -/
def projectBuilt : List (Probe P) :=
  named ["filterPushProject@lhs", "projectFuse@lhs", "projectPrune@lhs"]

-- At a projection that can fail, the pushdown below it certifies `.refinesRemoveErr`
-- on all four predicates (`projectedPredicates`) and fusion on all five outer lists
-- (`outerLists`); pruning certifies `.equiv` on the three column lists that keep the
-- failing column and `.refinesRemoveErr` on the one that drops it (not on the non-column list).
#guard tallies (check [] projectBuilt failingProject)
  = [("filterPushProject@lhs", .equiv, 0, 0, 0),
     ("filterPushProject@lhs", .refinesRemoveErr, 4, 0, 0),
     ("projectFuse@lhs", .equiv, 0, 0, 0),
     ("projectFuse@lhs", .refinesRemoveErr, 5, 0, 0),
     ("projectPrune@lhs", .equiv, 3, 0, 0),
     ("projectPrune@lhs", .refinesRemoveErr, 1, 0, 0)]
-- At an error-free projection, every one of them certifies `.equiv` on every input.
#guard tallies (check [some 1, none] projectBuilt (.project scanA (.cons c0 .nil)))
  = [("filterPushProject@lhs", .equiv, 4, 0, 0),
     ("filterPushProject@lhs", .refinesRemoveErr, 0, 0, 0),
     ("projectFuse@lhs", .equiv, 5, 0, 0),
     ("projectFuse@lhs", .refinesRemoveErr, 0, 0, 0),
     ("projectPrune@lhs", .equiv, 4, 0, 0),
     ("projectPrune@lhs", .refinesRemoveErr, 0, 0, 0)]

/-- The Boolean zero rules, run on `e AND FALSE`, `FALSE AND e`, `e OR TRUE` and
`TRUE OR e` built from a predicate `e`. -/
def zerosBuilt : List (Probe P) :=
  named ["andFalse@lhs", "orTrue@lhs"]

-- The rule, not a restatement of its law, runs on the built inputs, so its precondition
-- is the one checked: at a predicate that can fail, the zero rules certify
-- `.refinesRemoveErr` on both orders; at one that cannot, `.equiv` on both orders.
#guard tallies (check [some 1, some 0] zerosBuilt (.filter scanA invIsOne))
  = [("andFalse@lhs", .equiv, 0, 0, 0), ("andFalse@lhs", .refinesRemoveErr, 2, 0, 0),
     ("orTrue@lhs", .equiv, 0, 0, 0), ("orTrue@lhs", .refinesRemoveErr, 2, 0, 0)]
#guard tallies (check [some 1, some 0] zerosBuilt (.filter scanA isOne))
  = [("andFalse@lhs", .equiv, 2, 0, 0), ("andFalse@lhs", .refinesRemoveErr, 0, 0, 0),
     ("orTrue@lhs", .equiv, 2, 0, 0), ("orTrue@lhs", .refinesRemoveErr, 0, 0, 0)]

end Sqlemma.Tests.Falsify
