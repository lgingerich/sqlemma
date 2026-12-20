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
-- Near misses: an uncorrelated right side (`depJoinToJoin`'s case), an `inner` join on
-- `TRUE` whose left input is already unique on all its columns (loop prevention), a left
-- column without `keyIsId`, a nondeterministic right side. A `semi` join over a unique
-- left input DOES fire so `depJoinDomain` does not block decorrelation on `DISTINCT` / PK.
#guard misses (depJoinDomain []) (.depJoin .semi L R eqXY)
#guard agrees (depJoinDomain []) (.depJoin .semi (.distinct L) (eqRows [vi 2]) (bool true)) .equiv
#guard misses (depJoinDomain []) (.depJoin .inner (.distinct L) (eqRows [vi 2]) (bool true))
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

-- Wave 6A-2: projected `depJoinDomain` fires even when `l` contains a non-`keyIsId` column
-- (`.real`), as long as `r` reads only the `keyIsId` column (`.int`), and still misses if `r`
-- reads the `.real` column.
private def intRealLeft : Plan P [] [.int, .real] :=
  .values (.cons (.cons (int 1) (.cons (real 0.0) .nil))
    (.cons (.cons (int 1) (.cons (real (-0.0)) .nil))
      (.cons (.cons (int 2) (.cons (real 3.5) .nil)) .nil)))

private def corrOnlyInt : Plan P [.row [.int, .real]] [.int] :=
  .filter (vals [vi 1, vi 2]) (.eq c0 (.var (.there (.here .here))))

private def corrReadsReal : Plan P [.row [.int, .real]] [.real] :=
  .project (vals [vi 0]) (.cons (.var (.there (.here (.there .here)))) .nil)

#guard agrees (depJoinDomain []) (.depJoin .inner intRealLeft corrOnlyInt (bool true)) .equiv
#guard agrees (depJoinDomain []) (.depJoin .left intRealLeft corrOnlyInt (bool true)) .equiv
#guard agrees (depJoinDomain []) (.depJoin .semi intRealLeft corrOnlyInt (bool true)) .equiv
#guard misses (depJoinDomain []) (.depJoin .inner intRealLeft corrReadsReal (bool true))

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

/-! ## `depJoinProjectExprs` -/

/-- The left row `x`, read from a projection over a two-column right row. -/
def outerX₂ {Γ : Ctx P} : Expr P (.row [.int, .int] :: .row [.int] :: Γ) .int :=
  .var (.there (.here .here))

/-- Computing projections of a two-column right row `(y, x)` under the left row
`x`: `y + x`; `1 / y` (fails on `y = 0`) with `x`; `CASE WHEN y IS NULL THEN 1 / 0
ELSE y END` (fails on a `NULL` row only); a literal; and no column. -/
def computed : List (Σ b', Exprs P [.row [.int, .int], .row [.int]] b') :=
  [⟨_, .cons (call2 .add c0 outerX₂) .nil⟩,
    ⟨_, .cons (call2 .div (int 1) c0) (.cons outerX₂ .nil)⟩,
    ⟨_, .cons (.ite (.isNull c0) boom c0) .nil⟩, ⟨_, .cons (int 7) .nil⟩, ⟨_, .nil⟩]

-- Every input, computing projection and condition (on the left column, on the projected
-- column where there is one, `TRUE`, `NULL`): `.equiv`, and the same rows or the same
-- failure; the expressions fail on the right rows they fail on in the original.
#guard lefts.all fun l => rights.all fun r => computed.all fun ⟨b', es⟩ => (projConds b').all fun c =>
  agrees depJoinProjectExprs (.depJoin .inner (vals l) (.project (pairRows r) es) c) .equiv
-- Column projections too (the rule does not need a computing one).
#guard lefts.all fun l => rights.all fun r => projections.all fun ⟨b', es⟩ =>
  (projConds b').all fun c =>
    agrees depJoinProjectExprs (.depJoin .inner (vals l) (.project (pairRows r) es) c) .equiv
-- `1 / y` fails on the right row `0`, in both forms; over an empty left input neither
-- evaluates it.
#guard run (.depJoin .inner (vals [vi 1]) (.project (pairRows [vi 1, vi 0])
    (.cons (call2 .div (int 1) c0) .nil)) (bool true)) = none
#guard run (.depJoin .inner (vals []) (.project (pairRows [vi 1, vi 0])
    (.cons (call2 .div (int 1) c0) .nil)) (bool true)) = some []
#guard agrees depJoinProjectExprs (.depJoin .inner (vals []) (.project (pairRows [vi 1, vi 0])
    (.cons (call2 .div (int 1) c0) .nil)) (bool true)) .equiv
-- A failing right side fails both.
#guard agrees depJoinProjectExprs (.depJoin .inner L (.project errR (.cons (int 1) .nil)) eqXY) .equiv
-- `semi`, `anti`, and `antiNA` fire when the right projection is error-free and deterministic.
#guard agrees depJoinProjectExprs (.depJoin .semi L (.project R (.cons (int 1) .nil)) eqXY) .equiv
#guard agrees depJoinProjectExprs (.depJoin .anti L (.project R (.cons (int 1) .nil)) eqXY) .equiv
#guard agrees depJoinProjectExprs (.depJoin .antiNA L (.project R (.cons (int 1) .nil)) eqXY) .equiv
-- Near misses: `left` kind, error-prone projection under `semi`, and a right side that is not a projection.
#guard misses depJoinProjectExprs (.depJoin .semi L (.project R (.cons (call2 .div (int 1) c0) .nil)) eqXY)
#guard misses depJoinProjectExprs (.depJoin .left L (.project R (.cons (int 1) .nil)) eqXY)
#guard misses depJoinProjectExprs (.depJoin .inner L R eqXY)

/-- The rejected form for `left`: the computing projection lifted above the join, as
`depJoinProject` lifts a column one, computes it on the `NULL`-padded row too. -/
def leftLifted : Plan P [] [.int, .int] :=
  .project (.depJoin .left (vals [vi 5]) (eqRows [vi 1]) (bool true))
    (.cons c0 (.cons (.coalesce c1 (int 0)) .nil))

-- The counterexample: the unmatched left row `5` is padded with `NULL` in the original,
-- and gets `COALESCE(NULL, 0) = 0` lifted.
#guard run (.depJoin .left (vals [vi 5]) (.project (eqRows [vi 1]) (.cons (.coalesce c0 (int 0)) .nil))
  (bool true)) = some [["5", "NULL"]]
#guard run leftLifted = some [["5", "0"]]

/-! ## `depJoinJoin` -/

/-- Join conditions over a right row `y₁ ++ y₂` under the left row `x`: `TRUE`,
`y₁ = y₂`, `x = y₂` (correlated: a `JOIN … ON` reading the outer row), and
`x = 1 / y₂` (fails on `y₂ = 0`). -/
def joinConds : List (Expr P [.row ([.int] ++ [.int]), .row [.int]] .bool) :=
  [bool true, .eq c0 c1, .eq (.var (.there (.here .here))) c1,
    .eq (.var (.there (.here .here))) (call2 .div (int 1) c1)]

/-- Conditions over the left row and a joined right row `x ++ (y₁ ++ y₂)`: `TRUE`,
`x = y₂`, `1 / y₁ = 1` and `NULL`. -/
def joinOuterConds : List (Expr P [.row ([.int] ++ ([.int] ++ [.int]))] .bool) :=
  [bool true, .eq c0 (.var (.here (.there (.there .here)))),
    .eq (call2 .div (int 1) c1) (int 1), null .bool]

-- Every left input, correlated first input, uncorrelated second input, join condition and
-- condition: `.equiv`, and the same rows or the same failure.
#guard lefts.all fun l => rights.all fun r => (correlated r).all fun q => rights.all fun r₂ =>
  joinConds.all fun e => joinOuterConds.all fun c =>
    agrees depJoinJoin (.depJoin .inner (vals l) (.join .inner q (vals r₂) e) c) .equiv
-- An uncorrelated first input and a correlated second one: the join is commuted, `.equiv`.
#guard lefts.all fun l => rights.all fun r => (correlated r).all fun q => joinConds.all fun e =>
  joinOuterConds.all fun c =>
    agrees depJoinJoin (.depJoin .inner (vals l) (.join .inner (vals r) q e) c) .equiv
-- A second input that is not deterministic (`LIMIT 1` over ties): `.refines`.
#guard certifies depJoinJoin
  (.depJoin .inner L (.join .inner (eqRows [vi 2]) (.limit R [] (some 1) 0) (bool true)) (bool true)) =
  some .refines
#guard agrees depJoinJoin
  (.depJoin .inner L (.join .inner (eqRows [vi 2]) (.limit R [] (some 1) 0) (bool true)) (bool true))
  .refines
-- Near misses: a second input that can fail, both inputs correlated, a kind other than
-- `inner`, and a right side that is no join.
#guard misses depJoinJoin (.depJoin .inner L (.join .inner (eqRows [vi 2]) errR (bool true)) (bool true))
#guard misses depJoinJoin
  (.depJoin .inner L (.join .inner (eqRows [vi 2]) (eqRows [vi 2]) (bool true)) (bool true))
#guard misses depJoinJoin (.depJoin .semi L (.join .inner (eqRows [vi 2]) R (bool true)) (bool true))
#guard misses depJoinJoin (.depJoin .inner L (eqRows [vi 2]) (bool true))

-- Why the second input must be error-free: over an empty left input the original never
-- evaluates the right side, and the join with the second input does.
#guard run (.depJoin .inner E (.join .inner (eqRows [vi 2]) errR (bool true)) (bool true)) = some []
#guard run (.project (.join .inner (.depJoin .inner E (eqRows [vi 2]) (bool true)) errR (bool true))
  (Exprs.ofCols (Cols.assocLeft (D := P) [.int] [.int] [.int]))) = none

/-! ## `depJoinValues` -/

/-- One-row `VALUES` lists reading the left row `x`: `(x + 1)`, `(1 / x)` (fails on
`x = 0`), `(x, NULL)`, `(1 / 0)` and `()`. -/
def valueRows : List (Σ b, Exprs P [.row [.int]] b) :=
  [⟨_, .cons (call2 .add c0 (int 1)) .nil⟩, ⟨_, .cons (call2 .div (int 1) c0) .nil⟩,
    ⟨_, .cons c0 (.cons (null .int) .nil)⟩, ⟨_, .cons boom .nil⟩, ⟨_, .nil⟩]

/-- Left inputs, with a `0` on which `1 / x` fails. -/
def valueLefts : List (List (Option (Postgres.Val .int))) := lefts ++ [[vi 1, vi 0, vi 1]]

-- Every left input, one-row `VALUES` and condition: `.equiv`, and the same rows or the
-- same failure.
#guard valueLefts.all fun l => valueRows.all fun ⟨b, es⟩ => (projConds b).all fun c =>
  agrees depJoinValues (.depJoin .inner (vals l) (.values (.cons es .nil)) c) .equiv
-- `1 / x` fails on the left row `0` in both; over an empty left input neither fails.
#guard run (.depJoin .inner (vals [vi 1, vi 0]) (.values (.cons (.cons (call2 .div (int 1) c0) .nil) .nil))
  (bool true)) = none
#guard agrees depJoinValues (.depJoin .inner (vals [])
  (.values (.cons (.cons boom .nil) .nil)) (bool true)) .equiv
-- Near misses: two rows, no row, and a kind other than `inner`.
#guard misses depJoinValues (.depJoin .inner L
  (.values (.cons (.cons c0 .nil) (.cons (.cons c0 .nil) .nil))) (bool true))
#guard misses depJoinValues (.depJoin .inner L (.values .nil : Plan P [.row [.int]] [.int]) (bool true))
#guard misses depJoinValues (.depJoin .semi L (.values (.cons (.cons c0 .nil) .nil)) (bool true))

end Sqlemma.Tests.DepJoinPush
