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
  (render (exec ({} : Postgres.Env) db .nil p)).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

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
#guard (decorrelate [] 20 countPlan).map (fun (q, _) => q.decorrelated) = some true

/-! ## Target 1: `EXISTS` of an `EXCEPT` -/

-- Its rows: `1` (twice) has `r.v = 10` only, which `EXCEPT` removes; `2` has `20` and
-- `NULL`; `3` has `1`; `0` and the `NULL` key have none.
#guard runT existsExceptPlan = some [["2"], ["3"]]
#guard decorrelatedRun existsExceptPlan = some (some [["2"], ["3"]], .equiv)
-- The result has neither a subquery nor a dependent join.
#guard (decorrelate [] 20 existsExceptPlan).map (fun (q, _) => q.decorrelated) = some true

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
  (render (exec ({} : Postgres.Env) db₂ .nil p)).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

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
#guard (decorrelate [] 20 existsDistinctPlan).map (fun (q, _) => q.decorrelated) = some true
#guard runT₂ existsDistinctPlan = some [["1"], ["2"], ["2"], ["4"], ["4"], ["5"]]
#guard (decorrelate [] 20 existsDistinctPlan).map (fun (q, _) => runT₂ q) =
  some (some [["1"], ["2"], ["2"], ["4"], ["4"], ["5"]])

/-! ## A computing projection, a correlated `JOIN … ON` and a correlated `VALUES` -/

/-- `l.k`, read from the subquery's row frame under `l`'s. -/
def outerK {Γ : Ctx P} {s : Schema P} : Expr P (.row s :: .row [.int] :: Γ) .int :=
  .var (.there (.here .here))

/-- `SELECT k FROM l WHERE l.k + 10 IN (SELECT r.v + l.k FROM r WHERE r.k = l.k)`: a
correlated subquery whose `SELECT` list computes with the outer row
(`depJoinProjectExprs`). -/
def inComputedPlan : Plan P [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.quant .any
        (.project Examples.correlatedR (.cons (call2 .add (.var (.here (.there .here))) outerK) .nil))
        (.eq (call2 .add outerK (int 10)) c0)))
    (.cons (.var (.here .here)) .nil)

-- `1` (twice) has `r.v = 10`, so `10 + 1 = 1 + 10`; `2` has `20` and `NULL`, `3` has `1`.
#guard runT inComputedPlan = some [["1"], ["1"]]
#guard decorrelatedRun inComputedPlan = some (some [["1"], ["1"]], .equiv)
#guard (decorrelate [] 20 inComputedPlan).map (fun (q, _) => q.decorrelated) = some true

/-- `SELECT k FROM l WHERE EXISTS (SELECT * FROM r AS r₁ JOIN r AS r₂ ON r₁.k = l.k
AND r₂.k = r₁.v)`: a join whose condition reads the outer row (`depJoinJoin`). -/
def existsJoinOnPlan : Plan P [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.quant .any
        (.join .inner (.scan tableR) (.scan tableR)
          (.and (.eq c0 outerK) (.eq (.var (.here (.there (.there .here)))) c1)))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

-- Only `3` has a row `(3, 1)` whose value `1` is a key of `r`.
#guard runT existsJoinOnPlan = some [["3"]]
#guard decorrelatedRun existsJoinOnPlan = some (some [["3"]], .equiv)
#guard (decorrelate [] 20 existsJoinOnPlan).map (fun (q, _) => q.decorrelated) = some true
-- On `db₂` no value of `r` is a key of `r`: no rows, in both.
#guard runT₂ existsJoinOnPlan = some []
#guard (decorrelate [] 20 existsJoinOnPlan).map (fun (q, _) => runT₂ q) = some (some [])

/-- `SELECT k FROM l WHERE EXISTS (SELECT * FROM (VALUES (l.k + 1)) AS v(x) WHERE x = 2)`:
a `VALUES` row reading the outer row (`depJoinValues`). -/
def existsValuesPlan : Plan P [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.quant .any
        (.filter (.values (.cons (.cons (call2 .add c0 (int 1)) .nil) .nil)) (.eq c0 (int 2)))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

-- Only `1` (twice) has `1 + 1 = 2`.
#guard runT existsValuesPlan = some [["1"], ["1"]]
#guard decorrelatedRun existsValuesPlan = some (some [["1"], ["1"]], .equiv)
#guard (decorrelate [] 20 existsValuesPlan).map (fun (q, _) => q.decorrelated) = some true

/-! ## Near misses -/

-- Too little fuel for target 1 to finish: `none`, not a half-decorrelated plan.
-- With fuel-free `Plan.decorrelated`, 8 steps already suffice (previously blocked by depth 8).
#guard (decorrelate [] 5 existsExceptPlan).isNone
#guard (decorrelate [] 8 existsExceptPlan).isSome
-- No subquery: no step fires.
#guard (decorrelate [] 20 (.scan tableL : Plan P [] [.int])).isNone
-- Too little fuel for target 2 to finish: `none`, not a half-decorrelated plan.
#guard (decorrelate [] 3 countPlan).isNone
-- M3.3's `NOT IN` over an uncorrelated subquery decorrelates too.
#guard (decorrelate [] 10 (Examples.notInPlan tableL tableR .here .here)).map
  (fun (q, g) => (q.decorrelated, g)) = some (true, .equiv)

/-! ## Regression tests: unique outer inputs and nested (2-level) correlated subqueries -/

/-- `SELECT k FROM (SELECT DISTINCT k FROM l) sub WHERE EXISTS (SELECT r.v FROM r
WHERE r.k = sub.k EXCEPT SELECT 10)`: `depJoinDomain` must still fire on a `.semi`
dependent join whose outer input is already unique (`DISTINCT`). -/
def distinctOuterExistsExceptPlan : Plan P [] [.int] :=
  .project
    (.filter (.distinct (.scan tableL))
      (.quant .any
        (.setOp .except false (.project Examples.correlatedR (.cons (.var (.here (.there .here))) .nil))
          (.project (.values (.cons .nil .nil)) (.cons (.lit (some (Int64.ofInt 10))) .nil)))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

#guard runT distinctOuterExistsExceptPlan = some [["2"], ["3"]]
#guard decorrelatedRun distinctOuterExistsExceptPlan = some (some [["2"], ["3"]], .equiv)
#guard (decorrelate [] 20 distinctOuterExistsExceptPlan).map
  (fun (q, _) => q.decorrelated) = some true

/-- `tableL` with `PRIMARY KEY (k)`: `countPlan` and `existsExceptPlan` must still
decorrelate when the outer table is unique under constraints. -/
def pkL : List (Constraint P) := [.primaryKey tableL (.cons .here .nil)]

#guard (decorrelate pkL 20 countPlan).map
  (fun (q, g) => (q.decorrelated, g)) = some (true, .equiv)
#guard (decorrelate pkL 20 existsExceptPlan).map
  (fun (q, g) => (q.decorrelated, g)) = some (true, .equiv)

/-- 2-level nested correlated subquery:
`SELECT a.x FROM a WHERE EXISTS (SELECT b.y FROM b WHERE EXISTS (SELECT c.x, c.y FROM c
WHERE c.x = a.x AND c.y = b.y))`. -/
def tableA : Table P := ⟨"a", [.int]⟩
def tableB : Table P := ⟨"b", [.int]⟩
def tableC : Table P := ⟨"c", [.int, .int]⟩

def nestedExistsPlan : Plan P [] [.int] :=
  .project
    (.filter (.scan tableA)
      (.quant .any
        (.project
          (.filter (.scan tableB)
            (.quant .any
              (.filter (.scan tableC)
                (.and
                  (.eq (.var (.here .here)) (.var (.there (.there (.here .here)))))
                  (.eq (.var (.here (.there .here))) (.var (.there (.here .here))))))
              (.lit (some true))))
          (.cons (.var (.here .here)) .nil))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

def nestedDb : DB P where
  rows t :=
    if h : t.name = "a" ∧ t.schema = [.int] then
      h.2 ▸ ([vi 1, vi 2, vi 3, none].map fun x => .cons x .nil : List (Row P [.int]))
    else if h : t.name = "b" ∧ t.schema = [.int] then
      h.2 ▸ ([vi 10, vi 20, none].map fun y => .cons y .nil : List (Row P [.int]))
    else if h : t.name = "c" ∧ t.schema = [.int, .int] then
      h.2 ▸ ([(vi 1, vi 10), (vi 2, vi 99), (vi 3, none), (none, vi 10)].map
        fun (x, y) => .cons x (.cons y .nil) : List (Row P [.int, .int]))
    else []

def runNested {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (render (exec ({} : Postgres.Env) nestedDb .nil p)).map fun rows =>
    rows.mergeSort (fun a b => decide (a ≤ b))

-- Only `a.x = 1` has a pair `(1, 10)` matching `b.y = 10`.
#guard runNested nestedExistsPlan = some [["1"]]
#guard (decorrelate [] 30 nestedExistsPlan).map
  (fun (q, g) => (q.decorrelated, Plan.hasDepJoin 30 q, g)) =
  some (true, false, .equiv)
#guard (decorrelate [] 30 nestedExistsPlan).map (fun (q, _) => runNested q) =
  some (some [["1"]])

end Sqlemma.Tests.DecorrelateDriver
