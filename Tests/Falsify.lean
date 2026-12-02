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
counts: its names and relations are pinned once, every probe fires on some
witness plan, and no witness violates any probe. Exact counts remain only where a
test pins one input builder and the precondition the rule checks on its inputs.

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
  falsify (renderRow postgres) () (dbOf vals) (fun n => if n = "a" then vals.length else 0)
    maxRows probes plan

/-- Each probe's name, pairs checked, pairs skipped and violations. -/
def tallies (r : Report) : List (String × Nat × Nat × Nat) :=
  r.tallies.toList.map fun t => (t.name, t.checked, t.skipped, t.violated)

/-- The listed violations as compact JSON, as a `falsify` response writes them. -/
def violations (r : Report) : List String :=
  r.violations.toList.map fun v => v.toJson.compress

/-- The scan of `a`. -/
def scanA : Plan P [] I1 := .scan tA

/-- `a.0 = 1`. -/
def isOne : Expr P [.row I1] .bool := .eq c0 (int 1)

/-- `1 / a.0 = 1`: true on 1, false on other non-zero values, an error on 0. -/
def invIsOne : Expr P [.row I1] .bool := .eq (call2 .div (int 1) c0) (int 1)

/-! ## A bogus rule is caught -/

/-- Drop any filter: false as an `equiv` rule. -/
def dropFilter : Rule P
  | _, _, .filter p _ => some p
  | _, _, _ => none

def dropFilterProbe : Probe P := .ofRule "dropFilter" .equiv dropFilter

-- The filter drops the row 2: a violation at the root, showing the extra row.
#guard tallies (check [some 1, some 2] [dropFilterProbe] (.filter scanA isOne))
  = [("dropFilter", 1, 0, 1)]
#guard violations (check [some 1, some 2] [dropFilterProbe] (.filter scanA isOne))
  = [r#"{"node":0,"original":{"rows":{"count":1,"sample":[]}},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":2,"sample":[[2]]}}}"#]
-- Near miss: on a table where the filter drops nothing, the rule is not caught.
#guard tallies (check [some 1, some 1] [dropFilterProbe] (.filter scanA isOne))
  = [("dropFilter", 1, 0, 0)]

/-- Drop a filter directly over a scan: false as an `equiv` rule. -/
def dropScanFilter : Rule P
  | _, _, .filter (.scan t) _ => some (.scan t)
  | _, _, _ => none

-- The comparison is made at the node, not at the root: the rule fires only at
-- node 1, under a filter that keeps no row, so the two whole queries agree, but the
-- difference is still found at node 1.
#guard violations (check [some 1, some 2] [.ofRule "dropScanFilter" .equiv dropScanFilter]
    (.filter (.filter scanA isOne) (bool false)))
  = [r#"{"node":1,"original":{"rows":{"count":1,"sample":[]}},"probe":"dropScanFilter","relation":"equiv","rewritten":{"rows":{"count":2,"sample":[[2]]}}}"#]

/-! ## Errors: removed, introduced -/

/-- `σ[a ∧ b](p)` with `b` an error on a row `a` rejects. -/
def splitPlan : Plan P [] I1 := .filter scanA (.and isOne invIsOne)

-- `filterSplit` removes the error: a violation of `equiv`, allowed by `refinesRemoveErr`.
#guard tallies (check [some 1, some 0]
    [.ofRule "splitAsEquiv" .equiv filterSplit,
     .ofRule "splitAsRefines" .refines filterSplit,
     .ofRule "splitAsRemoveErr" .refinesRemoveErr filterSplit] splitPlan)
  = [("splitAsEquiv", 1, 0, 1), ("splitAsRefines", 1, 0, 1), ("splitAsRemoveErr", 1, 0, 0)]
#guard violations (check [some 1, some 0] [.ofRule "splitAsEquiv" .equiv filterSplit] splitPlan)
  = [r#"{"node":0,"original":{"error":null},"probe":"splitAsEquiv","relation":"equiv","rewritten":{"rows":{"count":1,"sample":[[1]]}}}"#]
-- Near miss: with no row on which `b` errors, all three hold.
#guard tallies (check [some 1, some 2]
    [.ofRule "splitAsEquiv" .equiv filterSplit,
     .ofRule "splitAsRemoveErr" .refinesRemoveErr filterSplit] splitPlan)
  = [("splitAsEquiv", 1, 0, 0), ("splitAsRemoveErr", 1, 0, 0)]

/-- Merge stacked filters without checking that the outer predicate cannot fail:
not a law (`SPEC.md` §6.5). -/
def mergeUnguarded : Rule P
  | _, _, .filter (.filter p a) b => some (.filter p (.and a b))
  | _, _, _ => none

-- The merge introduces the error of `b` on the row `a` rejected: a violation under
-- every relation.
#guard tallies (check [some 1, some 0]
    [.ofRule "mergeAsEquiv" .equiv mergeUnguarded,
     .ofRule "mergeAsRefines" .refines mergeUnguarded,
     .ofRule "mergeAsRemoveErr" .refinesRemoveErr mergeUnguarded]
    (.filter (.filter scanA isOne) invIsOne))
  = [("mergeAsEquiv", 1, 0, 1), ("mergeAsRefines", 1, 0, 1), ("mergeAsRemoveErr", 1, 0, 1)]
#guard violations (check [some 1, some 0] [.ofRule "mergeAsRemoveErr" .refinesRemoveErr mergeUnguarded]
    (.filter (.filter scanA isOne) invIsOne))
  = [r#"{"node":0,"original":{"rows":{"count":1,"sample":[[1]]}},"probe":"mergeAsRemoveErr","relation":"refinesRemoveErr","rewritten":{"error":null}}"#]
-- Both sides erroring holds under every relation.
#guard tallies (check [some 0] [.ofRule "mergeAsEquiv" .equiv mergeUnguarded]
    (.filter (.filter scanA (.not isOne)) invIsOne))
  = [("mergeAsEquiv", 1, 0, 0)]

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
  | _, _, .values rs => some (.values (rowsFrom (rowList rs).reverse))
  | _, _, _ => none

/-- Replace the first row of `values` by its last: the same rows, the wrong counts. -/
def firstToLast : Rule P
  | _, _, .values rs => match (rowList rs).reverse, rowList rs with
    | last :: _, _ :: rest => some (.values (rowsFrom (last :: rest)))
    | _, _ => none
  | _, _, _ => none

/-- `VALUES (1), (1), (2)`. -/
def dupValues : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) .nil)))

-- Order is ignored.
#guard tallies (check [] [.ofRule "reverseValues" .equiv reverseValues] dupValues)
  = [("reverseValues", 1, 0, 0)]
-- Multiplicity is not: {1, 1, 2} and {2, 1, 2} have the same rows and sizes.
#guard tallies (check [] [.ofRule "firstToLast" .equiv firstToLast] dupValues)
  = [("firstToLast", 1, 0, 1)]
#guard violations (check [] [.ofRule "firstToLast" .equiv firstToLast] dupValues)
  = [r#"{"node":0,"original":{"rows":{"count":3,"sample":[[1]]}},"probe":"firstToLast","relation":"equiv","rewritten":{"rows":{"count":3,"sample":[[2]]}}}"#]
-- `NULL` is a value of its own in a bag.
#guard Relation.equiv.holds (Outcome.of (renderRow postgres) (.ok (rowsOf [none, some 1])))
  (Outcome.of (renderRow postgres) (.ok (rowsOf [some 1, none])))
#guard !Relation.equiv.holds (Outcome.of (renderRow postgres) (.ok (rowsOf [none, none])))
  (Outcome.of (renderRow postgres) (.ok (rowsOf [none])))

/-! ## The row limit -/

/-- `a ⋈ a` on `TRUE`. -/
def selfJoin : Plan P [] (I1 ++ I1) := .join .inner scanA scanA (bool true)

-- With two rows the join's bound is 4: over a limit of 3 the comparison is skipped,
-- not checked; at 4 it is checked.
#guard tallies (check [some 1, some 2] [.ofRule "joinComm" .equiv joinComm] selfJoin (maxRows := 3))
  = [("joinComm", 0, 1, 0)]
#guard tallies (check [some 1, some 2] [.ofRule "joinComm" .equiv joinComm] selfJoin (maxRows := 4))
  = [("joinComm", 1, 0, 0)]
-- A bogus rule over the limit is skipped, never reported.
#guard tallies (check [some 1, some 2] [dropFilterProbe] (.filter selfJoin (bool false)) (maxRows := 3))
  = [("dropFilter", 0, 1, 0)]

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
  = [("ternary", 1, 0, 0)]
-- An erroring predicate: the original `a` succeeds, the partitions fail.
#guard tallies (check [some 1, some 0] [ternary] (.filter scanA invIsOne))
  = [("ternary", 1, 0, 1)]
-- The registered probes state the law the other way round (`filter_partition`): the
-- union is the original, so its error is removed, which `refinesRemoveErr` allows; the
-- `refines` form is instantiated only at an error-free predicate.
#guard tallies (check [some 1, some 0]
    (laws.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA invIsOne))
  = [("filter_partition", 1, 0, 0), ("filter_partition_refines", 0, 0, 0)]
#guard tallies (check [some 1, none, some 2, some 1]
    (laws.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA isOne))
  = [("filter_partition", 1, 0, 0), ("filter_partition_refines", 1, 0, 0)]

/-! ## Expression laws at a node's predicate -/

/-- The non-law `e AND NULL → NULL`, under a `NOT` so that a filter can tell the
two apart: `NOT (FALSE AND NULL)` is `TRUE`, `NOT NULL` is `NULL`. -/
def andNull : Probe P :=
  .ofPredicateLaw "andNull" .equiv fun e => [(.not (.and e (.lit none)), .not (.lit none))]

-- `a.0 = 1` is `FALSE` on the row 2: caught.
#guard tallies (check [some 1, some 2] [andNull] (.filter scanA isOne)) = [("andNull", 1, 0, 1)]
-- Near miss: where `e` is never `FALSE` the two sides agree.
#guard tallies (check [some 1, none] [andNull] (.filter scanA isOne)) = [("andNull", 1, 0, 0)]
-- A join condition is instantiated too; a node without a predicate is not.
#guard tallies (check [some 1, some 2] [andNull] (.join .inner scanA scanA (.eq c0 (int 1))))
  = [("andNull", 1, 0, 1)]
#guard tallies (check [some 1, some 2] [andNull] (.distinct scanA)) = [("andNull", 0, 0, 0)]

/-! ## The registry -/

/-- The registry at the test dialect. -/
def registry : List (Probe P) := probes

/-- Every registered probe with its relation, in registry order, pinned by hand: a
probe dropped from the registry, or a relation changed by accident, fails here. A
new rule adds its probe names here, one line; a new law with no rule adds its
own. -/
def registered : List (String × Relation) :=
  [ ("filterSplit", .refinesRemoveErr)
  , ("filterSplitEquiv", .equiv)
  , ("filterMerge", .equiv)
  , ("filterComm", .refinesRemoveErr), ("filterComm@lhs", .refinesRemoveErr)
  , ("filterCommEquiv", .equiv), ("filterCommEquiv@lhs", .equiv)
  , ("filterTrue", .equiv), ("filterTrue@lhs", .equiv)
  , ("filterFalse", .refinesRemoveErr), ("filterFalse@lhs", .refinesRemoveErr)
  , ("filterFalseEquiv", .equiv), ("filterFalseEquiv@lhs", .equiv)
  , ("filterPushUnion", .equiv), ("filterPushUnion@lhs", .equiv)
  , ("filterIntoJoin", .equiv), ("filterIntoJoin@lhs", .equiv)
  , ("filterPushJoinLeft", .refinesRemoveErr), ("filterPushJoinLeft@lhs", .refinesRemoveErr)
  , ("filterPushJoinLeftEquiv", .equiv), ("filterPushJoinLeftEquiv@lhs", .equiv)
  , ("filterPushJoinRight", .refinesRemoveErr), ("filterPushJoinRight@lhs", .refinesRemoveErr)
  , ("filterPushJoinRightEquiv", .equiv), ("filterPushJoinRightEquiv@lhs", .equiv)
  , ("filterPushDistinct", .refines), ("filterPushDistinct@lhs", .refines)
  , ("filterPushDistinctEquiv", .equiv), ("filterPushDistinctEquiv@lhs", .equiv)
  , ("filterPushProject", .refinesRemoveErr), ("filterPushProject@lhs", .refinesRemoveErr)
  , ("filterPushProjectEquiv", .equiv), ("filterPushProjectEquiv@lhs", .equiv)
  , ("joinComm", .equiv)
  , ("joinAssocRight", .refinesRemoveErr)
  , ("joinAssocRightEquiv", .equiv)
  , ("joinAssocLeft", .refinesRemoveErr)
  , ("joinAssocLeftEquiv", .equiv)
  , ("joinFalse", .refinesRemoveErr), ("joinFalse@lhs", .refinesRemoveErr)
  , ("joinFalseEquiv", .equiv), ("joinFalseEquiv@lhs", .equiv)
  , ("joinCondSplit", .refinesRemoveErr), ("joinCondSplit@lhs", .refinesRemoveErr)
  , ("joinCondSplitEquiv", .equiv), ("joinCondSplitEquiv@lhs", .equiv)
  , ("unionComm", .equiv), ("unionComm@lhs", .equiv)
  , ("unionAssoc", .equiv), ("unionAssoc@lhs", .equiv)
  , ("unionEmpty", .equiv), ("unionEmpty@lhs", .equiv)
  , ("distinctIdem", .equiv), ("distinctIdem@lhs", .equiv)
  , ("distinctValues", .equiv), ("distinctValues@lhs", .equiv)
  , ("projectId", .equiv), ("projectId@lhs", .equiv)
  , ("projectFuse", .refinesRemoveErr), ("projectFuse@lhs", .refinesRemoveErr)
  , ("projectFuseEquiv", .equiv), ("projectFuseEquiv@lhs", .equiv)
  , ("projectPruneEquiv", .equiv), ("projectPruneEquiv@lhs", .equiv)
  , ("projectPushUnion", .equiv), ("projectPushUnion@lhs", .equiv)
  , ("andComm", .equiv)
  , ("orComm", .equiv)
  , ("andAssoc", .equiv)
  , ("orAssoc", .equiv)
  , ("notAnd", .equiv)
  , ("notOr", .equiv), ("notOr@lhs", .equiv)
  , ("notNot", .equiv)
  , ("andTrue", .equiv), ("andTrue@lhs", .equiv)
  , ("orFalse", .equiv), ("orFalse@lhs", .equiv)
  , ("andFalse", .refinesRemoveErr), ("andFalse@lhs", .refinesRemoveErr)
  , ("andFalseEquiv", .equiv), ("andFalseEquiv@lhs", .equiv)
  , ("orTrue", .refinesRemoveErr), ("orTrue@lhs", .refinesRemoveErr)
  , ("orTrueEquiv", .equiv), ("orTrueEquiv@lhs", .equiv)
  , ("iteLit", .equiv), ("iteLit@lhs", .equiv)
  , ("coalesceNull", .equiv), ("coalesceNull@lhs", .equiv)
  , ("coalesceAssoc", .equiv), ("coalesceAssoc@lhs", .equiv)
  , ("coalesceNotNull", .equiv)
  , ("isNullNotNull", .refinesRemoveErr)
  , ("isNullNotNullEquiv", .equiv)
  , ("and_self", .equiv)
  , ("or_self", .equiv)
  , ("coalesce_self", .equiv)
  , ("ite_self", .refinesRemoveErr)
  , ("ite_self_equiv", .equiv)
  , ("filter_partition", .refinesRemoveErr)
  , ("filter_partition_refines", .refines) ]

#guard registry.map (fun pr => (pr.name, pr.relation)) = registered
-- Names are unique: a report's tallies are merged by name.
#guard (registered.map (·.1)).eraseDups.length = registered.length

/-! ### Every probe fires on some witness, and holds on every one -/

/-- `a.0 IS NOT NULL`, which cannot fail. -/
def notNull0 : Expr P [.row I1] .bool := .not (.isNull c0)

/-- `VALUES (1)`. -/
def oneRow : Plan P [] I1 := .values (.cons (.cons (int 1) .nil) .nil)

/-- A left-hand side of every Boolean rule over `a`'s row, one per column, so that
each Boolean rule fires at a `project` of them: nested conjunctions and
disjunctions (association, commutation), `NOT` over each connective and over
`NOT`, each connective with each literal (units, zeros), `CASE` on `TRUE`,
`COALESCE` with a leading `NULL`, nested, and with a non-`NULL` first argument,
and `IS NULL` of a literal. -/
def booleanForms : Σ ts, Exprs P [.row I1] ts :=
  ⟨_, .cons (.and (.and isOne notNull0) isOne) <| .cons (.or (.or isOne notNull0) isOne) <|
    .cons (.not (.and isOne notNull0)) <| .cons (.not (.or isOne notNull0)) <|
    .cons (.not (.not isOne)) <| .cons (.and isOne (bool true)) <| .cons (.or isOne (bool false)) <|
    .cons (.and isOne (bool false)) <| .cons (.or isOne (bool true)) <|
    .cons (.ite (bool true) isOne notNull0) <| .cons (.coalesce (.lit none) isOne) <|
    .cons (.coalesce (.coalesce isOne notNull0) (bool true)) <| .cons (.coalesce (bool true) isOne) <|
    .cons (.isNull (int 1)) .nil⟩

/-- Plans on which, together, every registered probe compares something: the rules
fire at their own nodes, and the input builders and law probes at the filters,
joins, projections and `values` among them. -/
def witnesses : List (Σ s, Plan P [] s) :=
  [ -- Stacked filters: merge and commutation.
    ⟨_, .filter (.filter scanA isOne) notNull0⟩
    -- Conjunctive predicates, one with a conjunct that can fail: the splits.
  , ⟨_, .filter scanA (.and isOne notNull0)⟩
  , ⟨_, .filter scanA (.and isOne invIsOne)⟩
    -- Literal predicates.
  , ⟨_, .filter scanA (bool true)⟩
  , ⟨_, .filter scanA (bool false)⟩
    -- A filter over `UNION ALL`, over `distinct`, and over an error-free projection.
  , ⟨_, .filter (.setOp .union true scanA scanA) isOne⟩
  , ⟨_, .filter (.distinct scanA) isOne⟩
  , ⟨_, .filter (.project scanA (.cons c0 .nil)) isOne⟩
    -- A filter over a join, reading only its left input, and only its right.
  , ⟨_, .filter selfJoin (.isNull c0)⟩
  , ⟨_, .filter selfJoin (.isNull c1)⟩
    -- Joins nested on the left and on the right: association.
  , ⟨_, .join .inner selfJoin scanA (bool true)⟩
  , ⟨_, .join .inner scanA selfJoin (bool true)⟩
    -- Join conditions: a literal, and a conjunction.
  , ⟨_, .join .inner scanA scanA (bool false)⟩
  , ⟨_, .join .inner scanA scanA (.and (bool true) (.isNull c0))⟩
    -- `UNION ALL` nested on the left, with an empty input.
  , ⟨_, .setOp .union true (.setOp .union true scanA scanA) (.values .nil)⟩
    -- `distinct` over `distinct`, and over a one-row `values`.
  , ⟨_, .distinct (.distinct scanA)⟩
  , ⟨_, .distinct oneRow⟩
    -- Stacked projections, and a projection over `UNION ALL`.
  , ⟨_, .project (.project scanA (.cons c0 (.cons c0 .nil))) (.cons c0 .nil)⟩
  , ⟨_, .project (.setOp .union true scanA scanA) (.cons c0 .nil)⟩
    -- Every Boolean rule's left-hand side.
  , ⟨_, .project scanA booleanForms.2⟩ ]

/-- `a`'s rows under the witnesses: a `NULL`, a duplicate, and a 0, on which
`1 / a.0` fails. -/
def witnessRows : List (Option Int) := [some 1, none, some 2, some 0, some 1]

/-- Each registered probe's name, and its comparisons checked and violated, summed
over the witnesses. -/
def witnessTallies : List (String × Nat × Nat) :=
  witnesses.foldl (init := registry.map fun pr => (pr.name, 0, 0)) fun acc ⟨_, w⟩ =>
    List.zipWith (fun (n, c, v) (t : Tally) => (n, c + t.checked, v + t.violated)) acc
      (check witnessRows registry w).tallies.toList

-- Every registered probe compares something on some witness, and no comparison on any
-- witness violates its probe's relation: the names listed are those that fail.
#guard witnessTallies.filterMap (fun (n, c, v) => if c = 0 ∨ v ≠ 0 then some n else none) = []

/-! ### Input builders, and the preconditions their rules check on them -/

/-- The registered probes with the given names, in registry order. -/
def named (names : List String) : List (Probe P) := registry.filter (names.contains ·.name)

/-- `SELECT 1 / 0`: a projection whose one expression always fails. -/
def failingProject : Plan P [] [.int] :=
  .project (.values (.cons .nil .nil)) (.cons (call2 .div (int 1) (int 0)) .nil)

/-- The probes run on the inputs built at a `project`. -/
def projectBuilt : List (Probe P) :=
  named ["filterPushProject@lhs", "filterPushProjectEquiv@lhs", "projectFuse@lhs",
    "projectFuseEquiv@lhs", "projectPruneEquiv@lhs"]

-- At a projection that can fail, the pushdown below it is run under its four predicates
-- (`projectedPredicates`) and fusion under the five outer lists (`outerLists`), but their
-- `Equiv` forms never fire; pruning fires under the three column lists that keep the
-- failing column, not under the one that drops it nor the non-column list.
#guard tallies (check [] projectBuilt failingProject)
  = [("filterPushProject@lhs", 4, 0, 0), ("filterPushProjectEquiv@lhs", 0, 0, 0),
     ("projectFuse@lhs", 5, 0, 0), ("projectFuseEquiv@lhs", 0, 0, 0),
     ("projectPruneEquiv@lhs", 3, 0, 0)]
-- At an error-free projection, every one of them fires on every input.
#guard tallies (check [some 1, none] projectBuilt (.project scanA (.cons c0 .nil)))
  = [("filterPushProject@lhs", 4, 0, 0), ("filterPushProjectEquiv@lhs", 4, 0, 0),
     ("projectFuse@lhs", 5, 0, 0), ("projectFuseEquiv@lhs", 5, 0, 0),
     ("projectPruneEquiv@lhs", 4, 0, 0)]

/-- The Boolean zero rules, run on `e AND FALSE`, `FALSE AND e`, `e OR TRUE` and
`TRUE OR e` built from a predicate `e`. -/
def zerosBuilt : List (Probe P) :=
  named ["andFalse@lhs", "andFalseEquiv@lhs", "orTrue@lhs", "orTrueEquiv@lhs"]

-- The rule, not a restatement of its law, runs on the built inputs, so its precondition
-- is the one checked: at a predicate that can fail, the zero rules fire on both orders,
-- their `Equiv` forms on neither; at one that cannot, all of them fire.
#guard tallies (check [some 1, some 0] zerosBuilt (.filter scanA invIsOne))
  = [("andFalse@lhs", 2, 0, 0), ("andFalseEquiv@lhs", 0, 0, 0), ("orTrue@lhs", 2, 0, 0),
     ("orTrueEquiv@lhs", 0, 0, 0)]
#guard tallies (check [some 1, some 0] zerosBuilt (.filter scanA isOne))
  = [("andFalse@lhs", 2, 0, 0), ("andFalseEquiv@lhs", 2, 0, 0), ("orTrue@lhs", 2, 0, 0),
     ("orTrueEquiv@lhs", 2, 0, 0)]

end Sqlemma.Tests.Falsify
