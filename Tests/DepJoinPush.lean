import Sqlemma.Rewrite.DepJoinPush
import Tests.Decorrelate

/-!
# `#guard` tests of the M3.4 pushdown rules

Each rule of `Rewrite/DepJoinPush.lean` (`SPEC.md` §8.2 item 2, §12 M3.4) fires on
a matching plan with the expected `Guarantee`, and its result has the original's
rows under `exec` (as a bag), including where both fail; it returns `none` on a
near miss. The sweeps run every dependent join kind over the left and right inputs
of `Tests/JoinKinds.lean` (`NULL`s, duplicates, empty inputs, a zero on which
`1 / y` fails), correlated right sides, and conditions and predicates that can be
`NULL` or fail.

Then the pinned counterexamples to the forms the rules avoid: folding a right
side's filter into the condition with `AND`, which evaluates the condition on rows
the filter drops and so can add an error.
-/

namespace Sqlemma.Tests.DepJoinPush

open Sqlemma.Tests
open Sqlemma.Tests.JoinKinds (vals L R E errR eqXY eqXDivY outerX eqRows lefts rights subEq
  subEqDiv)
open Sqlemma.Tests.Support (fires same)
open Sqlemma.Tests.Decorrelate (agrees misses certifies)

/-- Every dependent join kind. -/
def kinds : List DepKind := [.inner, .left, .semi, .anti, .antiNA, .mark, .mark2, .single]

/-- Conditions over the joined row: `x = y` (`NULL` on a `NULL`), `x = 1 / y` (fails
on `y = 0`), `TRUE` and `NULL`. -/
def conds : List (Expr P [.row ([.int] ++ [.int])] .bool) := [eqXY, eqXDivY, bool true, null .bool]

/-- Predicates of a right side's filter over the left row `x` and the right row `y`:
`y = x`, `x = 1 / y`, `TRUE`, `NULL`, `y IS NULL`. -/
def rightPreds : List (Expr P [.row [.int], .row [.int]] .bool) :=
  [.eq c0 outerX, subEqDiv, bool true, null .bool, .isNull c0]

/-! ## `depJoinFilter` -/

-- Every kind, left and right input, predicate and condition: `.equiv`, and the same
-- rows or the same failure.
#guard kinds.all fun k => lefts.all fun l => rights.all fun r => rightPreds.all fun e =>
  conds.all fun c => agrees depJoinFilter (.depJoin k (vals l) (.filter (vals r) e) c) .equiv
-- A failing right side fails both sides, unless the left input is empty.
#guard kinds.all fun k => agrees depJoinFilter (.depJoin k L (.filter errR (.eq c0 outerX)) eqXY)
  .equiv
#guard run (.depJoin .semi L (.filter errR (.eq c0 outerX)) eqXY) = none
#guard run (.depJoin .semi E (.filter errR (.eq c0 outerX)) eqXY) = some []
-- Near misses: a right side that is not a filter, and a filter above the join.
#guard misses depJoinFilter (.depJoin .semi L R eqXY)
#guard misses depJoinFilter (.filter (.depJoin .semi L R eqXY) (bool true))

/-- The rejected form: the right side's filter folded into the condition with `AND`,
which evaluates `c` on every right row. -/
def foldAnd (k : DepKind) (l : Plan P [] [.int]) (r : Plan P [.row [.int]] [.int])
    (e : Expr P [.row [.int], .row [.int]] .bool) (c : Expr P [.row ([.int] ++ [.int])] .bool) :
    Plan P [] (k.toJoin.out P [.int] [.int]) :=
  .depJoin k l r (.and (e.rename Ren.merge) c)

-- The counterexample: the filter keeps only `y = x`, so `x = 1 / y` never sees the
-- right row `0` in the original; folded with `AND`, it does and fails. The rule's
-- `CASE` form agrees with the original.
#guard run (.depJoin .semi (vals [vi 1]) (.filter (vals [vi 1, vi 0]) (.eq c0 outerX)) eqXDivY) =
  some [["1"]]
#guard run (foldAnd .semi (vals [vi 1]) (vals [vi 1, vi 0]) (.eq c0 outerX) eqXDivY) = none
#guard agrees depJoinFilter
  (.depJoin .semi (vals [vi 1]) (.filter (vals [vi 1, vi 0]) (.eq c0 outerX)) eqXDivY) .equiv

/-! ## `depJoinProject` -/

/-- A correlated right side of two columns: `(y, x)` for each `y` of `ys`. -/
def pairRows (ys : List (Option (Postgres.Val .int))) : Plan P [.row [.int]] [.int, .int] :=
  .project (vals ys) (.cons c0 (.cons outerX .nil))

/-- Column projections of a two-column right side: the first column, the second,
both swapped, the first twice, and none. -/
def projections : List (Σ b', Exprs P [.row [.int, .int], .row [.int]] b') :=
  [⟨_, .cons c0 .nil⟩, ⟨_, .cons c1 .nil⟩, ⟨_, .cons c1 (.cons c0 .nil)⟩,
    ⟨_, .cons c0 (.cons c0 .nil)⟩, ⟨_, .nil⟩]

/-- Conditions over the left row and a projected right row of any schema: on the
left column alone (`x = 2`, `1 / x = 1`), `TRUE` and `NULL`; and, for a
one-column projection, `x = y` and `x = 1 / y`. -/
def projConds : (b' : Schema P) → List (Expr P [.row ([.int] ++ b')] .bool)
  | [.int] => [eqXY, eqXDivY, .eq c0 (int 2), bool true, null .bool]
  | _ => [.eq c0 (int 2), .eq (call2 .div (int 1) c0) (int 1), bool true, null .bool]

-- Every kind, input, projection and condition: `.equiv`, and the same rows.
#guard kinds.all fun k => lefts.all fun l => rights.all fun r => projections.all fun ⟨b', es⟩ =>
  (projConds b').all fun c =>
    agrees depJoinProject (.depJoin k (vals l) (.project (pairRows r) es) c) .equiv
-- `left` and `single`: an unmatched left row is padded with `NULL`s in both forms.
#guard run (.depJoin .left (vals [vi 1, vi 5]) (.project (eqRows [vi 1]) (.cons c0 .nil)) eqXY) =
  some [["1", "1"], ["5", "NULL"]]
#guard agrees depJoinProject
  (.depJoin .left (vals [vi 1, vi 5]) (.project (eqRows [vi 1]) (.cons c0 .nil)) eqXY) .equiv
-- A failing right side fails both.
#guard agrees depJoinProject (.depJoin .single L (.project errR (.cons c0 .nil)) (bool true)) .equiv
-- Near misses: a projection that computes, and a right side that is not a projection.
#guard misses depJoinProject (.depJoin .semi L (.project R (.cons (int 1) .nil)) eqXY)
#guard misses depJoinProject (.depJoin .semi L R eqXY)

/-! ## `depJoinDomain` -/

/-- Right sides correlated with the left row `x`: the rows equal to `x`; the rows
`y` with `x = 1 / y` (fails on a row `0`); every row, paired with `x + 1`
projected away (it fails on no row); and `x` itself, once. -/
def correlated (ys : List (Option (Postgres.Val .int))) : List (Plan P [.row [.int]] [.int]) :=
  [eqRows ys, .filter (vals ys) subEqDiv,
    .project (.project (vals ys) (.cons c0 (.cons (call2 .add outerX (int 1)) .nil))) (.cons c0 .nil),
    .project (vals [vi 0]) (.cons outerX .nil)]

/-- Left inputs with duplicates (on which the rule fires; an empty or one-row left
input is unique). -/
def dupLefts : List (List (Option (Postgres.Val .int))) :=
  [[vi 1, vi 2, none, vi 2], [vi 2, vi 2], [none, none, vi 0], [vi 0, vi 1, vi 0]]

-- Every kind, left input with duplicates and `NULL`s, correlated right side and
-- condition: `.equiv`, and the same rows or the same failure.
#guard kinds.all fun k => dupLefts.all fun l => rights.all fun r => (correlated r).all fun q =>
  conds.all fun c => agrees (depJoinDomain []) (.depJoin k (vals l) q c) .equiv
-- Duplicate left rows share one domain row, and each gets its own copy of the right rows.
#guard run (.depJoin .inner (vals [vi 2, vi 2, none]) (eqRows [vi 2, vi 2]) (bool true)) =
  some [["2", "2"], ["2", "2"], ["2", "2"], ["2", "2"]]
#guard agrees (depJoinDomain [])
  (.depJoin .inner (vals [vi 2, vi 2, none]) (eqRows [vi 2, vi 2]) (bool true)) .equiv
-- Near misses: an uncorrelated right side (`depJoinToJoin`'s case), a left input already
-- unique on all its columns, a left column without `keyIsId`, a nondeterministic right side.
#guard misses (depJoinDomain []) (.depJoin .semi L R eqXY)
#guard misses (depJoinDomain []) (.depJoin .semi (.distinct L) (eqRows [vi 2]) (bool true))
#guard misses (depJoinDomain [])
  (.depJoin .semi (.values (.cons (.cons (real 0.0) .nil) .nil) : Plan P [] [.real])
    (.project (vals [vi 0]) (.cons (.var (.there (.here .here))) .nil)) (bool true))
#guard misses (depJoinDomain []) (.depJoin .semi L (.limit (eqRows [vi 2, vi 2]) [] (some 1) 0) (bool true))

/-- `VALUES (0.0), (-0.0)` as `.real`: two values grouping equality does not tell
apart. -/
def zeros : Plan P [] [.real] :=
  .values (.cons (.cons (real 0.0) .nil) (.cons (.cons (real (-0.0)) .nil) .nil))

/-- The right side `SELECT x` over a `.real` left row `x`. -/
def showX : Plan P [.row [.real]] [.real] :=
  .project (vals [vi 0]) (.cons (.var (.there (.here .here))) .nil)

-- The counterexample to the rewrite without `keyIsId`: `0.0` and `-0.0` are one domain
-- row, so one of them is joined with the other's right rows.
#guard run (.depJoin .inner zeros showX (bool true)) =
  some [["0.000000", "0.000000"], ["-0.000000", "-0.000000"]]
#guard run (depJoinOverDomain .inner zeros showX (bool true)) =
  some [["0.000000", "0.000000"], ["-0.000000", "0.000000"]]

/-! ## `depJoinAggregate` -/

/-- Scalar aggregate call lists over a one-column right side: `COUNT(*)`, `COUNT(y)`
with `MIN(y)`, `COUNT(DISTINCT y)` with `MAX(y)`, and `SUM(y)`. -/
def aggLists : List (Σ as, AggCalls P [.int] as) :=
  [⟨_, .cons aggCountStar .nil⟩, ⟨_, .cons (aggCount0 .here) (.cons (aggMin .here) .nil)⟩,
    ⟨_, .cons (aggCount0 .here true) (.cons (aggMax .here) .nil)⟩,
    ⟨_, .cons ⟨[.int], .sum8, .cons .here .nil, false, none, []⟩ .nil⟩]

-- Every distinct left input (with `NULL`s, and empty), correlated right side (some
-- failing) and call list: `.equiv`, and the same rows or the same failure.
#guard (dupLefts ++ lefts).all fun l => rights.all fun r => (correlated r).all fun q =>
  aggLists.all fun ⟨_, aggs⟩ => agrees (depJoinAggregate [])
    (.depJoin .inner (.distinct (vals l)) (.aggregate q .scalar aggs) (bool true)) .equiv
-- The count bug: a left row with no rows of the subquery gets `COUNT(*) = 0`, not
-- `NULL` and not dropped; a `NULL` left row matches no right row and counts 0 too.
#guard run (.depJoin .inner (.distinct (vals [vi 1, vi 5, none]))
    (.aggregate (eqRows [vi 1, vi 1]) .scalar (.cons aggCountStar .nil)) (bool true)) =
  some [["1", "2"], ["5", "0"], ["NULL", "0"]]
#guard run (aggregateOverDomain (.distinct (vals [vi 1, vi 5, none])) (eqRows [vi 1, vi 1])
    (.cons aggCountStar .nil)) = some [["1", "2"], ["5", "0"], ["NULL", "0"]]
-- Near misses: a left input with duplicates (not unique), a `left` dependent join, a
-- condition other than `TRUE`, and a grouped aggregate.
#guard misses (depJoinAggregate [])
  (.depJoin .inner (vals [vi 1, vi 1]) (.aggregate (eqRows [vi 1]) .scalar (.cons aggCountStar .nil))
    (bool true))
#guard misses (depJoinAggregate [])
  (.depJoin .left (.distinct L) (.aggregate (eqRows [vi 1]) .scalar (.cons aggCountStar .nil))
    (bool true))
#guard misses (depJoinAggregate [])
  (.depJoin .inner (.distinct L) (.aggregate (eqRows [vi 1]) .scalar (.cons aggCountStar .nil)) eqXY)
#guard misses (depJoinAggregate [])
  (.depJoin .inner (.distinct L) (.aggregate (eqRows [vi 1]) (.keys (.cons .here .nil)) .nil)
    (bool true))
-- Why the left input must be unique: over duplicate left rows the grouped form
-- counts both copies' rows in one group, and gives each copy that doubled count.
#guard run (.depJoin .inner (vals [vi 1, vi 1])
    (.aggregate (eqRows [vi 1]) .scalar (.cons aggCountStar .nil)) (bool true)) =
  some [["1", "1"], ["1", "1"]]
#guard run (aggregateOverDomain (vals [vi 1, vi 1]) (eqRows [vi 1]) (.cons aggCountStar .nil)) =
  some [["1", "2"], ["1", "2"]]
-- No `keyIsId` is needed: a left input unique by grouping key cannot hold both `0.0` and
-- `-0.0`, so the rule fires on `.real` columns, and `DISTINCT` keeps one of the two.
#guard agrees (depJoinAggregate [])
  (.depJoin .inner (.distinct zeros) (.aggregate showX .scalar (.cons aggCountStar .nil)) (bool true))
  .equiv

/-! ## `depJoinSetOp` -/

/-- The six set operations: `UNION`, `INTERSECT` and `EXCEPT`, each `ALL` and not. -/
def setOps : List (SetOp × Bool) :=
  [(.union, true), (.union, false), (.intersect, true), (.intersect, false), (.except, true),
    (.except, false)]

/-- Second operands of a set operation: the correlated right sides, a failing one,
an empty one, the constant `10`, and constants with a duplicate and a `NULL`. -/
def setOpSeconds (ys : List (Option (Postgres.Val .int))) : List (Plan P [.row [.int]] [.int]) :=
  correlated ys ++ [errR, E, vals [vi 10], vals [vi 2, vi 2, none]]

-- Every set operation, distinct left input (with `NULL`s, and empty), correlated right
-- sides (some failing): `.equiv`, and the same rows or the same failure.
#guard setOps.all fun (op, all) => (dupLefts ++ lefts).all fun l => rights.all fun r =>
  (correlated r).all fun q => (setOpSeconds r).all fun q' =>
    agrees (depJoinSetOp []) (.depJoin .inner (.distinct (vals l)) (.setOp op all q q') (bool true))
      .equiv
-- The left row `x` survives `x EXCEPT 10` unless `x` is `10`; a `NULL` row is not
-- distinct from a `NULL` (set operations compare with `IS NOT DISTINCT FROM`).
#guard run (.depJoin .inner (.distinct (vals [vi 10, vi 3, none, vi 3]))
    (.setOp .except false (.project (vals [vi 0]) (.cons outerX .nil)) (vals [vi 10, none]))
    (bool true)) = some [["3", "3"]]
#guard agrees (depJoinSetOp [])
  (.depJoin .inner (.distinct (vals [vi 10, vi 3, none, vi 3]))
    (.setOp .except false (.project (vals [vi 0]) (.cons outerX .nil)) (vals [vi 10, none]))
    (bool true)) .equiv
-- Near misses: a left input with duplicates, a `semi` dependent join, a condition other
-- than `TRUE`, a left input that is not deterministic, and a right side that is no set
-- operation.
#guard misses (depJoinSetOp [])
  (.depJoin .inner (vals [vi 1, vi 1]) (.setOp .except false (eqRows [vi 1]) (vals [vi 5])) (bool true))
#guard misses (depJoinSetOp [])
  (.depJoin .semi (.distinct L) (.setOp .except false (eqRows [vi 1]) (vals [vi 5])) (bool true))
#guard misses (depJoinSetOp [])
  (.depJoin .inner (.distinct L) (.setOp .except false (eqRows [vi 1]) (vals [vi 5])) eqXY)
#guard misses (depJoinSetOp [])
  (.depJoin .inner (.limit (.distinct L) [] (some 1) 0)
    (.setOp .except false (eqRows [vi 1]) (vals [vi 5])) (bool true))
#guard misses (depJoinSetOp []) (.depJoin .inner (.distinct L) (eqRows [vi 1]) (bool true))
-- Why the left input must be unique: with the left row `1` twice, the distinct `EXCEPT`
-- and `UNION` of the original keep both copies' rows, the pushed form keeps one.
#guard run (.depJoin .inner (vals [vi 1, vi 1])
    (.setOp .except false (eqRows [vi 1, vi 1]) (vals [vi 5])) (bool true)) =
  some [["1", "1"], ["1", "1"]]
#guard run (.setOp .except false (.depJoin .inner (vals [vi 1, vi 1]) (eqRows [vi 1, vi 1]) (bool true))
    (.depJoin .inner (vals [vi 1, vi 1]) (vals [vi 5]) (bool true))) = some [["1", "1"]]
#guard run (.depJoin .inner (vals [vi 1, vi 1])
    (.setOp .union false (eqRows [vi 1, vi 1]) (vals [vi 5])) (bool true)) =
  some [["1", "1"], ["1", "5"], ["1", "1"], ["1", "5"]]
#guard run (.setOp .union false (.depJoin .inner (vals [vi 1, vi 1]) (eqRows [vi 1, vi 1]) (bool true))
    (.depJoin .inner (vals [vi 1, vi 1]) (vals [vi 5]) (bool true))) = some [["1", "1"], ["1", "5"]]

/-! ## `depJoinDistinct` -/

-- Every distinct left input (with `NULL`s, and empty), and correlated right side (some
-- failing, some with duplicate and `NULL` rows): `.equiv`, and the same rows or the same
-- failure.
#guard (dupLefts ++ lefts).all fun l => rights.all fun r =>
  (correlated r ++ [errR, E, vals [vi 2, vi 2, none, none]]).all fun q =>
    agrees (depJoinDistinct []) (.depJoin .inner (.distinct (vals l)) (.distinct q) (bool true)) .equiv
-- A left input that is not deterministic is fine: it is evaluated once on both sides.
#guard agrees (depJoinDistinct [])
  (.depJoin .inner (.limit (.distinct L) [] (some 1) 0) (.distinct (eqRows [vi 1, vi 1])) (bool true))
  .equiv
-- Near misses: a left input with duplicates, a `single` dependent join, a condition other
-- than `TRUE`, and a right side that is no `DISTINCT`.
#guard misses (depJoinDistinct []) (.depJoin .inner (vals [vi 1, vi 1]) (.distinct (eqRows [vi 1])) (bool true))
#guard misses (depJoinDistinct []) (.depJoin .single (.distinct L) (.distinct (eqRows [vi 1])) (bool true))
#guard misses (depJoinDistinct []) (.depJoin .inner (.distinct L) (.distinct (eqRows [vi 1])) eqXY)
#guard misses (depJoinDistinct []) (.depJoin .inner (.distinct L) (eqRows [vi 1]) (bool true))
-- Why the left input must be unique: with the left row `1` twice, the original keeps one
-- row per copy, the rewrite one for both.
#guard run (.depJoin .inner (vals [vi 1, vi 1]) (.distinct (eqRows [vi 1, vi 1])) (bool true)) =
  some [["1", "1"], ["1", "1"]]
#guard run (.distinct (.depJoin .inner (vals [vi 1, vi 1]) (eqRows [vi 1, vi 1]) (bool true))) =
  some [["1", "1"]]
-- Why only `single` is excluded among the kinds: over two equal right rows `single`
-- fails, and over their `DISTINCT` it does not.
#guard run (.depJoin .single (vals [vi 1]) (eqRows [vi 1, vi 1]) (bool true)) = none
#guard run (.depJoin .single (vals [vi 1]) (.distinct (eqRows [vi 1, vi 1])) (bool true)) =
  some [["1", "1"]]

end Sqlemma.Tests.DepJoinPush
