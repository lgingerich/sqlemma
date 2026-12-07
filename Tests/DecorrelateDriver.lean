import Sqlemma.Rewrite.Decorrelate
import Tests.DepJoinPush

/-!
# `#guard` tests of `decorrelate` and the M3.4 end-to-end targets

`decorrelate` (`Rewrite/Decorrelate.lean`) on target 2, the correlated `COUNT(*)`
(`Examples.countPlan`), and target 1, the `EXISTS` of an `EXCEPT`
(`Examples.existsExceptPlan`), each run with its decorrelated plan on databases
with `NULL` keys and values, duplicate outer rows and outer rows no inner row
matches, including the key `0` the count bug drops and inner values equal to the
`10` that `EXCEPT` removes; on M3.3's `NOT IN`; and the near misses on which it
returns `none`: a plan with no subquery, and too little fuel (atomicity).
-/

namespace Sqlemma.Tests.DecorrelateDriver

open Sqlemma.Tests
open Sqlemma.Examples (countPlan existsExceptPlan tableL tableR)

/-- `l(k)`'s rows: `0` (no row of `r`), `1` twice, `2`, `NULL` and `3`. -/
def lRows : List (Row P [.int]) := [vi 0, vi 1, vi 1, vi 2, none, vi 3].map fun x => .cons x .nil

/-- `r(k, v)`'s rows: one for `1`, two for `2` (one with a `NULL` value), a `NULL`
key, and one for `3`. -/
def rRows : List (Row P [.int, .int]) :=
  [(vi 1, vi 10), (vi 2, vi 20), (vi 2, none), (none, vi 5), (vi 3, vi 1)].map fun (k, v) =>
    .cons k (.cons v .nil)

/-- The targets' database. -/
def db : DB P where
  rows t :=
    if h : t.name = "l" ∧ t.schema = [.int] then h.2 ▸ lRows
    else if h : t.name = "r" ∧ t.schema = [.int, .int] then h.2 ▸ rRows
    else []

/-- Execute on the targets' database, rows sorted. -/
def runT {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (render (exec () db .nil p)).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

/-- What `decorrelate` makes of a plan, executed, with the certified guarantee. -/
def decorrelatedRun {s : Schema P} (p : Plan P [] s) :
    Option (Option (List (List String)) × Guarantee) :=
  (decorrelate [] 20 p).map fun (q, g) => (runT q, g)

/-! ## Target 2: `COUNT(*)` -/

-- `l.k = COUNT(*)`: `0` has no row of `r` and counts `0` (kept: the count bug would drop
-- it); `1` counts `1`, twice; `2` counts `2`; `NULL` is `NULL = 0` and `3` counts `1`.
#guard runT countPlan = some [["0"], ["1"], ["1"], ["2"]]
#guard decorrelatedRun countPlan = some (some [["0"], ["1"], ["1"], ["2"]], .equiv)
-- The result has neither a subquery nor a dependent join.
#guard (decorrelate [] 20 countPlan).map (fun (q, _) => Plan.decorrelated 30 q) = some true

/-! ## Target 1: `EXISTS` of an `EXCEPT` -/

-- Its rows: `1` (twice) has `r.v = 10` only, which `EXCEPT` removes; `2` has `20` and
-- `NULL`; `3` has `1`; `0` and the `NULL` key have none.
#guard runT existsExceptPlan = some [["2"], ["3"]]
#guard decorrelatedRun existsExceptPlan = some (some [["2"], ["3"]], .equiv)
-- The result has neither a subquery nor a dependent join.
#guard (decorrelate [] 20 existsExceptPlan).map (fun (q, _) => Plan.decorrelated 30 q) = some true

/-- A second database for target 1, where duplicate outer rows survive: `l` holds
`2` and `4` twice, `1`, `NULL` twice and `5`; `r` holds `10` and `11` for `4`, `10`
twice for `1`, `NULL` for `5`, a `NULL` key with `7`, and `20` twice for `2`. -/
def db₂ : DB P where
  rows t :=
    if h : t.name = "l" ∧ t.schema = [.int] then
      h.2 ▸ ([vi 2, vi 4, vi 2, vi 1, none, vi 4, none, vi 5].map fun x => .cons x .nil :
        List (Row P [.int]))
    else if h : t.name = "r" ∧ t.schema = [.int, .int] then
      h.2 ▸ ([(vi 4, vi 10), (vi 4, vi 11), (vi 1, vi 10), (vi 1, vi 10), (vi 5, none),
          (none, vi 7), (vi 2, vi 20), (vi 2, vi 20)].map fun (k, v) => .cons k (.cons v .nil) :
        List (Row P [.int, .int]))
    else []

/-- Execute on `db₂`, rows sorted. -/
def runT₂ {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (render (exec () db₂ .nil p)).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

-- `2` and `4` are kept with both copies (`4` has `11` beside the removed `10`); `1` has only
-- `10`s; `5` has a `NULL` value, which is not `10`, so it is kept; `NULL` keys match no row.
#guard runT₂ existsExceptPlan = some [["2"], ["2"], ["4"], ["4"], ["5"]]
#guard (decorrelate [] 20 existsExceptPlan).map (fun (q, g) => (runT₂ q, g)) =
  some (some [["2"], ["2"], ["4"], ["4"], ["5"]], .equiv)

/-- `SELECT k FROM l WHERE EXISTS (SELECT DISTINCT r.v FROM r WHERE r.k = l.k)`: a
correlated `DISTINCT` subquery, which `depJoinDistinct` decorrelates. -/
def existsDistinctPlan : Plan P [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.quant .any (.distinct (.project Examples.correlatedR (.cons (.var (.here (.there .here))) .nil)))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

-- `1`, `2` (with a `NULL` value) and `3` have rows of `r`; `0` and `NULL` do not.
#guard runT existsDistinctPlan = some [["1"], ["1"], ["2"], ["3"]]
#guard decorrelatedRun existsDistinctPlan = some (some [["1"], ["1"], ["2"], ["3"]], .equiv)
#guard (decorrelate [] 20 existsDistinctPlan).map (fun (q, _) => Plan.decorrelated 30 q) = some true
#guard runT₂ existsDistinctPlan = some [["1"], ["2"], ["2"], ["4"], ["4"], ["5"]]
#guard (decorrelate [] 20 existsDistinctPlan).map (fun (q, _) => runT₂ q) =
  some (some [["1"], ["2"], ["2"], ["4"], ["4"], ["5"]])

/-! ## Near misses -/

-- Too little fuel for target 1 to finish: `none`, not a half-decorrelated plan.
#guard (decorrelate [] 8 existsExceptPlan).isNone
-- No subquery: no step fires.
#guard (decorrelate [] 20 (.scan tableL : Plan P [] [.int])).isNone
-- Too little fuel for target 2 to finish: `none`, not a half-decorrelated plan.
#guard (decorrelate [] 3 countPlan).isNone
-- M3.3's `NOT IN` over an uncorrelated subquery decorrelates too.
#guard (decorrelate [] 10 (Examples.notInPlan tableL tableR .here .here)).map
  (fun (q, g) => (Plan.decorrelated 10 q, g)) = some (true, .equiv)

end Sqlemma.Tests.DecorrelateDriver
