import Runner.Falsify
import Runner.Handler
import Runner.Postgres
import Tests.Guards
import Tests.Runner

/-!
# `#guard` tests of rule falsification

The falsification checker (`Runner/Falsify.lean`) is only evidence if it can
find a false rule. These tests run it with hand-made probes on tiny tables and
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
  and at a join's condition;
* the registered rules and law probes, firing on a plan where each applies.

The wire form of a `falsify` request is pinned in `Tests/Runner.lean`.
-/

namespace Sqlemma.Tests.Falsify

open Lean (Json)
open Sqlemma.Runner
open Sqlemma.Tests (P vi int bool call2 c0)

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

/-- The listed violations as compact JSON. -/
def violations (r : Report) : List String :=
  r.violations.toList.map fun v =>
    (Json.mkObj [("probe", .str v.probe), ("relation", .str v.relation.name), ("node", .num v.node),
      ("original", v.original), ("rewritten", v.rewritten)]).compress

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

def ternary : Probe P :=
  { name := "ternary", relation := .equiv, pairs := fun p => (ternaryPairs p).map (⟨_, ·⟩) }

#guard tallies (check [some 1, none, some 2, some 1] [ternary] (.filter scanA isOne))
  = [("ternary", 1, 0, 0)]
-- An erroring predicate: the original `a` succeeds, the partitions fail.
#guard tallies (check [some 1, some 0] [ternary] (.filter scanA invIsOne))
  = [("ternary", 1, 0, 1)]
-- The registered probes state the law the other way round (`filter_partition`): the
-- union is the original, so its error is removed, which `refinesRemoveErr` allows; the
-- `refines` form is instantiated only at an error-free predicate.
#guard tallies (check [some 1, some 0]
    (probes.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA invIsOne))
  = [("filter_partition", 1, 0, 0), ("filter_partition_refines", 0, 0, 0)]
#guard tallies (check [some 1, none, some 2, some 1]
    (probes.filter fun pr => pr.name.startsWith "filter_partition") (.filter scanA isOne))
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

/-- `(a ⋈ a) ⋈ a` on `TRUE`, filtered on `a.0 = 1 ∧ a.0 = 1`. -/
def registryPlan : Plan P [] (I1 ++ I1 ++ I1) :=
  .filter (.join .inner selfJoin scanA (bool true)) (.and (.eq c0 (int 1)) (.eq c0 (int 1)))

/-- The probes that compare something on `registryPlan`, with how many
comparisons. Each Boolean law probe instantiates its law at the filter's
predicate and at both join conditions. The filter's predicate reads the left
input only, so it moves into the outer join's condition or below its left side.
Of the filter law probes, `σ[TRUE]` and `σ[FALSE]` (or `σ[NULL]`) apply at each
of the six nodes, commutation (two conjunct orders, two with `IS NOT NULL`), the
union, the pushdown below `distinct` (the predicate respects keys) and the
partition at the filter, and the join probes at both joins, on the first column
of each input. The identity projection applies at each of the six nodes. At each
join, the condition probes replace `TRUE` by `FALSE` and by `NULL`, and conjoin it
with itself and with `TRUE IS NULL`, in both orders. The `UNION ALL` probes build
three unions and a left-nested one at each node, and one more of each at the
filter; the empty identity fires on two of the three. `distinct` idempotence
applies at each node. -/
def registryCounts : List (String × Nat) :=
  [("filterSplit", 1), ("filterSplitEquiv", 1), ("filterIntoJoin", 1),
    ("filterPushJoinLeft", 1), ("filterPushJoinLeftEquiv", 1),
    ("joinComm", 2), ("joinAssocRight", 1), ("joinAssocRightEquiv", 1), ("andComm", 1),
    ("and_self", 3), ("or_self", 3), ("coalesce_self", 3), ("ite_self", 3), ("ite_self_equiv", 3),
    ("and_true", 6), ("or_false", 6), ("and_false", 6), ("and_false_equiv", 6), ("or_true", 6),
    ("or_true_equiv", 6), ("not_or", 3), ("ite_lit", 9), ("coalesce_null", 6),
    ("coalesce_assoc", 3),
    ("filter_comm", 4), ("filter_comm_equiv", 4), ("filter_true", 6), ("filter_false", 12),
    ("filter_false_equiv", 12), ("filter_union", 2), ("filter_join", 8), ("filter_join_left", 4),
    ("filter_join_left_equiv", 4), ("filter_join_right", 4), ("filter_join_right_equiv", 4),
    ("filter_distinct", 1), ("filter_distinct_equiv", 1),
    ("filter_partition", 1), ("filter_partition_refines", 1), ("project_id", 6),
    ("join_false", 4), ("join_false_equiv", 4), ("join_cond_split", 8),
    ("join_cond_split_equiv", 8), ("union_comm", 19), ("union_assoc", 7), ("union_empty", 12),
    ("distinct_idem", 6)]

-- Every registered probe is listed, in registry order (`Tests/Runner.lean`); each that
-- fires here holds, and every other makes no comparison.
#guard tallies (check [some 1, none, some 2] probes registryPlan)
  = Sqlemma.Tests.Runner.registry.map fun (n, _) => (n, (registryCounts.lookup n).getD 0, 0, 0)

end Sqlemma.Tests.Falsify
