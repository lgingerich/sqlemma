import Sqlemma.Rewrite.Decorrelate
import Tests.DepJoinPush

/-!
# `#guard` tests of `decorrelate` and the M3.4 end-to-end targets

`decorrelate` (`Rewrite/Decorrelate.lean`) on target 2, the correlated `COUNT(*)`
(`Examples.countPlan`), run with its decorrelated plan on a database with `NULL`
keys and values, duplicate outer rows and outer rows no inner row matches,
including the key `0` the count bug drops; on M3.3's `NOT IN`; and the near misses
on which it returns `none`: a plan with no subquery, and target 1, whose `EXCEPT`
no pushdown rule handles yet, so a dependent join would be left (atomicity).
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

/-! ## Target 1 and near misses -/

-- `EXISTS (... EXCEPT SELECT 10)`: the set operation would stay in a dependent join, so
-- `decorrelate` declines the whole plan.
#guard (decorrelate [] 20 existsExceptPlan).isNone
-- Its rows: `1` has `r.v = 10` only, which `EXCEPT` removes; `2` has `20` and `NULL`; `3`
-- has `1`; `0` and `NULL` have none.
#guard runT existsExceptPlan = some [["2"], ["3"]]
-- No subquery: no step fires.
#guard (decorrelate [] 20 (.scan tableL : Plan P [] [.int])).isNone
-- Too little fuel for target 2 to finish: `none`, not a half-decorrelated plan.
#guard (decorrelate [] 3 countPlan).isNone
-- M3.3's `NOT IN` over an uncorrelated subquery decorrelates too.
#guard (decorrelate [] 10 (Examples.notInPlan tableL tableR .here .here)).map
  (fun (q, g) => (Plan.decorrelated 10 q, g)) = some (true, .equiv)

end Sqlemma.Tests.DecorrelateDriver
