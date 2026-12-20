import Runner.Bound
import Tests.Subquery

/-!
# `#guard` tests of the join kinds and binders of M3.2

`exec` on the six join kinds `semi`, `anti`, `antiNA`, `mark`, `mark2` and
`single` (`SPEC.md` §6.4), each as a `join` and as a `depJoin`, and on `letRel`
and `relRef`: over `NULL` conditions and keys, duplicates on both sides, empty
left and right inputs, erroring conditions and right sides, `single` with zero,
one and several matches, and correlated right sides. A `join` evaluates its right
side once, strictly, even when its left input is empty; a `depJoin` evaluates its
right side once per left row, so not at all over an empty left input.

Each new kind agrees with the M3.1 subquery form it stands for: `semi` with a
filter on `quant any` (`EXISTS`, `IN`), `antiNA` with a filter on its negation
(`NOT IN`), `mark` with a projected `quant any`, and `single` with a scalar
subquery under `errorOnMany`. Then the analyses on the new constructors, each on
an accepted case and a near miss.
-/

namespace Sqlemma.Tests.JoinKinds

open Sqlemma.Tests

/-- A one-column integer `values` plan in any context. -/
abbrev vals {Γ : Ctx P} (xs : List (Option (Postgres.Val .int))) : Plan P Γ [.int] :=
  Subquery.vals xs

/-- The left input: a duplicate and a `NULL`. -/
def L {Γ : Ctx P} : Plan P Γ [.int] := vals [vi 1, vi 2, none, vi 2]
/-- The right input: a duplicate, a `NULL` and a row no left row matches. -/
def R {Γ : Ctx P} : Plan P Γ [.int] := vals [vi 2, none, vi 2, vi 3]
/-- An empty input. -/
def E {Γ : Ctx P} : Plan P Γ [.int] := vals []
/-- A one-row input whose row fails. -/
def errR {Γ : Ctx P} : Plan P Γ [.int] := .values (.cons (.cons boom .nil) .nil)

/-- The join condition `x = y`, `x` the left column and `y` the right. -/
def eqXY {Γ : Ctx P} : Expr P (.row ([.int] ++ [.int]) :: Γ) .bool := .eq c0 c1
/-- `x = 1 / y`: fails on a right row `0`. -/
def eqXDivY {Γ : Ctx P} : Expr P (.row ([.int] ++ [.int]) :: Γ) .bool :=
  .eq c0 (call2 .div (int 1) c1)

/-! ## `join` of each kind

`L = (1, 2, NULL, 2)`, `R = (2, NULL, 2, 3)`; `x = y` is `NULL` on the `NULL`s. -/

#guard run (.join .semi L R eqXY) = some [["2"], ["2"]]
#guard run (.join .anti L R eqXY) = some [["1"], ["NULL"]]
-- `antiNA` keeps a left row only when the condition is `FALSE` on every right row: a
-- `NULL` right row keeps none; without it, `1` is kept but not the `NULL` left row.
#guard run (.join .antiNA L R eqXY) = some []
#guard run (.join .antiNA L (vals [vi 2, vi 3]) eqXY) = some [["1"]]
-- `mark`: `TRUE` if some pair is `TRUE`, else `NULL` if some is `NULL`, else `FALSE`.
#guard run (.join .mark L R eqXY) =
  some [["1", "NULL"], ["2", "true"], ["NULL", "NULL"], ["2", "true"]]
#guard run (.join .mark L (vals [vi 2, vi 3]) eqXY) =
  some [["1", "false"], ["2", "true"], ["NULL", "NULL"], ["2", "true"]]
-- `mark2` is never `NULL`.
#guard run (.join .mark2 L R eqXY) =
  some [["1", "false"], ["2", "true"], ["NULL", "false"], ["2", "true"]]
-- `single`: `NULL`-padded with no match, the match with one, an error with several,
-- even when they are equal.
#guard run (.join .single L R eqXY) = none
#guard run (.join .single L (vals [vi 2, none, vi 3]) eqXY) =
  some [["1", "NULL"], ["2", "2"], ["NULL", "NULL"], ["2", "2"]]
#guard run (.join .single (vals [vi 3]) (vals [vi 3, vi 3]) eqXY) = none

/-! ## Empty inputs and errors

A `join` evaluates its right side strictly, even over an empty left input; its
condition is evaluated on every pair, even after a `TRUE`, and on no pair when
either side is empty. -/

-- An empty right input: no match for any left row.
#guard run (.join .semi L E eqXY) = some []
#guard run (.join .anti L E eqXY) = run L
#guard run (.join .antiNA L E eqXY) = run L
#guard run (.join .mark L E eqXY) =
  some [["1", "false"], ["2", "false"], ["NULL", "false"], ["2", "false"]]
#guard run (.join .mark2 L E eqXY) = run (.join .mark L E eqXY)
#guard run (.join .single L E eqXY) =
  some [["1", "NULL"], ["2", "NULL"], ["NULL", "NULL"], ["2", "NULL"]]
-- An empty left input: no rows, but a failing right side still fails.
#guard run (.join .semi E R eqXY) = some []
#guard run (.join .single E R eqXY) = some []
#guard run (.join .semi E errR eqXY) = none
#guard run (.join .anti E errR eqXY) = none
#guard run (.join .mark E errR eqXY) = none
#guard run (.join .single E errR eqXY) = none
-- A failing condition fails the join, even when another pair is already `TRUE`.
#guard run (.join .semi (vals [vi 1]) (vals [vi 1, vi 0]) eqXDivY) = none
#guard run (.join .mark2 (vals [vi 1]) (vals [vi 1, vi 0]) eqXDivY) = none
#guard run (.join .antiNA (vals [vi 1]) (vals [vi 0, vi 1]) eqXDivY) = none
-- ... but is not evaluated over an empty side.
#guard run (.join .anti L E boomB) = run L
#guard run (.join .mark E R boomB) = some []

/-! ## `depJoin` of each kind

Uncorrelated, a `depJoin` has its `join`'s rows. Correlated, its right side reads
the left row. Over an empty left input its right side is not evaluated. -/

#guard run (.depJoin .inner L R eqXY) = run (.join .inner L R eqXY)
#guard run (.depJoin .semi L R eqXY) = run (.join .semi L R eqXY)
#guard run (.depJoin .anti L R eqXY) = run (.join .anti L R eqXY)
#guard run (.depJoin .antiNA L R eqXY) = run (.join .antiNA L R eqXY)
#guard run (.depJoin .mark L R eqXY) = run (.join .mark L R eqXY)
#guard run (.depJoin .mark2 L R eqXY) = run (.join .mark2 L R eqXY)
#guard run (.depJoin .single L R eqXY) = none
-- `left` pads a left row with no match; `inner` drops it.
#guard run (.depJoin .left L R eqXY) =
  some [["1", "NULL"], ["2", "2"], ["2", "2"], ["NULL", "NULL"], ["2", "2"], ["2", "2"]]
#guard run (.depJoin .single L (vals [vi 2, none, vi 3]) eqXY) =
  some [["1", "NULL"], ["2", "2"], ["NULL", "NULL"], ["2", "2"]]
-- An empty left input: the failing right side is never evaluated.
#guard run (.depJoin .inner E errR eqXY) = some []
#guard run (.depJoin .semi E errR eqXY) = some []
#guard run (.depJoin .anti E errR eqXY) = some []
#guard run (.depJoin .mark E errR eqXY) = some []
#guard run (.depJoin .single E errR eqXY) = some []
-- A nonempty left input evaluates it, and fails.
#guard run (.depJoin .anti L errR eqXY) = none
#guard run (.depJoin .left L errR (bool true)) = none
-- An empty right side and a failing condition, as for `join`.
#guard run (.depJoin .antiNA L E boomB) = run L
#guard run (.depJoin .semi (vals [vi 1]) (vals [vi 1, vi 0]) eqXDivY) = none

/-- The left row `x`, seen from a predicate over the right side's rows inside a
dependent join's right side (or a subquery of a predicate over `x`). -/
def outerX {Γ : Ctx P} : Expr P (.row [.int] :: .row [.int] :: Γ) .int := .var (.there (.here .here))

/-- The rows of `ys` equal to the left row: a right side correlated with it. -/
def eqRows {Γ : Ctx P} (ys : List (Option (Postgres.Val .int))) : Plan P (.row [.int] :: Γ) [.int] :=
  .filter (vals ys) (.eq c0 outerX)

-- Correlated: each left row sees its own right rows. `single` fails only for a left
-- row with two of them.
#guard run (.depJoin .inner L (eqRows [vi 1, vi 2, vi 2, vi 3]) (bool true)) =
  some [["1", "1"], ["2", "2"], ["2", "2"], ["2", "2"], ["2", "2"]]
#guard run (.depJoin .single L (eqRows [vi 1, vi 2, vi 3]) (bool true)) =
  some [["1", "1"], ["2", "2"], ["NULL", "NULL"], ["2", "2"]]
#guard run (.depJoin .single L (eqRows [vi 1, vi 2, vi 2]) (bool true)) = none
#guard run (.depJoin .single (vals [vi 1, vi 3]) (eqRows [vi 1, vi 2, vi 2]) (bool true)) =
  some [["1", "1"], ["3", "NULL"]]
#guard run (.depJoin .semi L (eqRows [vi 2]) (bool true)) = some [["2"], ["2"]]
#guard run (.depJoin .mark L (eqRows [vi 2]) (bool true)) =
  some [["1", "false"], ["2", "true"], ["NULL", "false"], ["2", "true"]]
-- A right side that fails only for some left rows fails the join only when one of them
-- is present.
#guard run (.depJoin .semi (vals [vi 1, vi 3]) (.filter (vals [vi 1]) (.eq c0
    (call2 .div (int 1) (call2 .sub outerX (int 2))))) (bool true)) = some [["3"]]
#guard run (.depJoin .semi (vals [vi 1, vi 2]) (.filter (vals [vi 1]) (.eq c0
    (call2 .div (int 1) (call2 .sub outerX (int 2))))) (bool true)) = none

/-! ## `letRel` and `relRef`

The bound plan is evaluated once, strictly, and its rows, duplicates included, are
read by every `relRef` to it. -/

#guard run (Plan.letRel L (.relRef .here)) = run L
#guard run (Plan.letRel E (.relRef .here) : Plan P [] [.int]) = some []
-- A self semi join through the binding: `1` and both `2`s match themselves.
#guard run (Plan.letRel L (.join .semi (.relRef .here) (.relRef .here) eqXY)) =
  some [["1"], ["2"], ["2"]]
-- Nested bindings, the outer one read through a `depJoin`'s right side.
#guard run (Plan.letRel L (.letRel R (.join .semi (.relRef (.there .here)) (.relRef .here) eqXY))) =
  run (.join .semi L R eqXY)
#guard run (Plan.letRel R (.depJoin .semi L (.relRef (.there .here)) eqXY)) =
  run (.join .semi L R eqXY)
-- A failing bound plan fails, even when the body does not read it.
#guard run (Plan.letRel errR (L : Plan P [.rel [.int]] [.int])) = none
#guard run (Plan.letRel errR (.depJoin .semi (E : Plan P [.rel [.int]] [.int])
    (.relRef (.there .here)) eqXY)) = none

/-! ## Agreement with the subquery forms of M3.1

On every pair of inputs below (with `NULL`s, duplicates and empty inputs), each new
kind, as a `join` and as a `depJoin`, returns what the subquery form it stands for
returns, and fails where it fails. -/

/-- Left inputs. -/
def lefts : List (List (Option (Postgres.Val .int))) :=
  [[vi 1, vi 2, none, vi 2], [], [none], [vi 2, vi 2], [vi 1]]
/-- Right inputs. -/
def rights : List (List (Option (Postgres.Val .int))) :=
  [[vi 2, none, vi 2, vi 3], [vi 2, vi 3], [], [none], [vi 1, vi 0], [vi 0, vi 1]]

/-- `x = y` from the subquery's predicate. -/
def subEq {Γ : Ctx P} : Expr P (.row [.int] :: .row [.int] :: Γ) .bool := .eq outerX c0
/-- `x = 1 / y` from the subquery's predicate: fails on a row `0`. -/
def subEqDiv {Γ : Ctx P} : Expr P (.row [.int] :: .row [.int] :: Γ) .bool :=
  .eq outerX (call2 .div (int 1) c0)

/-- Whether `form l r` and `kind l r` agree on every pair of inputs. -/
def agrees {s : Schema P}
    (form kind : List (Option (Postgres.Val .int)) → List (Option (Postgres.Val .int)) →
      Plan P [] s) : Bool :=
  lefts.all fun l => rights.all fun r => run (form l r) == run (kind l r)

-- `semi` is a filter on `EXISTS` / `IN`.
#guard agrees (fun l r => .filter (vals l) (.quant .any (vals r) subEq))
  (fun l r => .join .semi (vals l) (vals r) eqXY)
#guard agrees (fun l r => .filter (vals l) (.quant .any (vals r) subEq))
  (fun l r => .depJoin .semi (vals l) (vals r) eqXY)
#guard agrees (fun l r => .filter (vals l) (.quant .any (vals r) subEqDiv))
  (fun l r => .join .semi (vals l) (vals r) eqXDivY)
-- `antiNA` is a filter on `NOT IN`.
#guard agrees (fun l r => .filter (vals l) (.not (.quant .any (vals r) subEq)))
  (fun l r => .join .antiNA (vals l) (vals r) eqXY)
#guard agrees (fun l r => .filter (vals l) (.not (.quant .any (vals r) subEq)))
  (fun l r => .depJoin .antiNA (vals l) (vals r) eqXY)
#guard agrees (fun l r => .filter (vals l) (.not (.quant .any (vals r) subEqDiv)))
  (fun l r => .join .antiNA (vals l) (vals r) eqXDivY)
-- `anti` is a filter on `NOT EXISTS`.
#guard agrees (fun l r => .filter (vals l) (.not (.quant .any (.filter (vals r) subEq) (bool true))))
  (fun l r => .join .anti (vals l) (vals r) eqXY)
-- `mark` is the projected `IN`.
#guard agrees (fun l r => .project (vals l) (.cons c0 (.cons (.quant .any (vals r) subEq) .nil)))
  (fun l r => .join .mark (vals l) (vals r) eqXY)
#guard agrees (fun l r => .project (vals l) (.cons c0 (.cons (.quant .any (vals r) subEq) .nil)))
  (fun l r => .depJoin .mark (vals l) (vals r) eqXY)
#guard agrees
  (fun l r => .project (vals l) (.cons c0 (.cons (.quant .any (vals r) subEqDiv) .nil)))
  (fun l r => .join .mark (vals l) (vals r) eqXDivY)
-- `mark2` is the projected `EXISTS`.
#guard agrees
  (fun l r => .project (vals l) (.cons c0 (.cons (.quant .any (.filter (vals r) subEq) (bool true))
    .nil)))
  (fun l r => .join .mark2 (vals l) (vals r) eqXY)
-- `single` is the scalar subquery under `errorOnMany`.
#guard agrees
  (fun l r => .project (vals l) (.cons c0 (.cons (.scalar .errorOnMany (.filter (vals r) subEq))
    .nil)))
  (fun l r => .join .single (vals l) (vals r) eqXY)
#guard agrees
  (fun l r => .project (vals l) (.cons c0 (.cons (.scalar .errorOnMany (.filter (vals r) subEq))
    .nil)))
  (fun l r => .depJoin .single (vals l) (vals r) eqXY)
-- The comparison sees a difference: `semi` is not the filter on `NOT IN`.
#guard !agrees (fun l r => .filter (vals l) (.not (.quant .any (vals r) subEq)))
  (fun l r => .join .semi (vals l) (vals r) eqXY)

/-! ## Analyses -/

-- `errorFree`: `single` may fail on two matches (ceiling: no row-count check of its
-- right side); every other kind is error-free when its inputs and condition are.
#guard (Plan.join .semi L R eqXY : Plan P [] _).errorFree = true
#guard (Plan.depJoin .mark L R eqXY : Plan P [] _).errorFree = true
#guard (Plan.join .single L R eqXY : Plan P [] _).errorFree = false
#guard (Plan.depJoin .single L R eqXY : Plan P [] _).errorFree = false
#guard (Plan.join .semi L R eqXDivY : Plan P [] _).errorFree = false
#guard (Plan.letRel L (.relRef .here) : Plan P [] _).errorFree = true
#guard (Plan.letRel errR (.relRef .here) : Plan P [] _).errorFree = false
-- `notNull`: the left columns carry over, `mark2`'s flag is never `NULL`, `mark`'s may
-- be, and no right column is tracked.
#guard notNulls (.join .semi (vals [vi 1]) R eqXY) = [true]
#guard notNulls (.join .mark (vals [vi 1]) R eqXY) = [true, false]
#guard notNulls (.join .mark2 (vals [vi 1]) R eqXY) = [true, true]
#guard notNulls (.depJoin .single (vals [vi 1]) (vals [vi 1]) eqXY) = [true, false]
#guard notNulls (.join .mark2 L R eqXY) = [false, true]
#guard notNulls (Plan.letRel (vals [vi 1]) (.relRef .here) : Plan P [] [.int]) = [false]
#guard notNullsHold (.join .mark2 L R eqXY) && notNullsHold (.join .mark (vals [vi 1]) R eqXY)
-- `atMostOneRow`: at most one row per left row for every kind but `inner` and `left`,
-- whose `depJoin` needs a right side with at most one row.
#guard (Plan.join .single (vals [vi 1]) R eqXY : Plan P [] _).atMostOneRow [] = true
#guard (Plan.join .single L R eqXY : Plan P [] _).atMostOneRow [] = false
#guard (Plan.depJoin .inner (vals [vi 1]) (vals [vi 2]) eqXY : Plan P [] _).atMostOneRow [] = true
#guard (Plan.depJoin .inner (vals [vi 1]) R eqXY : Plan P [] _).atMostOneRow [] = false
#guard (Plan.letRel R (.relRef .here) : Plan P [] [.int]).atMostOneRow [] = false
-- `uniqueKeys`: `semi`, `anti`, `antiNA`, `mark`, `mark2`, and `single` joins
-- (dependent or not) preserve their left input's unique keys.
#guard (Plan.join .semi (vals [vi 1]) R eqXY : Plan P [] [.int]).uniqueKeys [] (.cons .here .nil)
#guard (Plan.depJoin .antiNA (vals [vi 1]) R eqXY : Plan P [] [.int]).uniqueKeys []
  (.cons .here .nil)
#guard (Plan.join .mark (vals [vi 1]) R eqXY : Plan P [] _).uniqueKeys [] (.cons .here .nil)
#guard (Plan.depJoin .single (vals [vi 1]) R eqXY : Plan P [] _).uniqueKeys [] (.cons .here .nil)
#guard !(Plan.join .mark L R eqXY : Plan P [] _).uniqueKeys [] (.cons .here .nil)
-- `deterministic`: joins and `letRel` are deterministic when their parts are.
#guard (Plan.join .mark L R eqXY : Plan P [] _).deterministic = true
#guard (Plan.depJoin .single L R eqXY : Plan P [] _).deterministic = true
#guard (Plan.letRel L (.relRef .here) : Plan P [] [.int]).deterministic = true
#guard (Plan.letRel (.limit L [] (some 1) 0) (.relRef .here) : Plan P [] [.int]).deterministic = false

/-! ## The runner's row bound

A `depJoin`'s right side counts once per left row; a `relRef` has its binding's
bound. -/

#guard Runner.Plan.rowBound (fun _ => 0) [] (Plan.depJoin .inner L R eqXY : Plan P [] _) = (16, 16)
#guard Runner.Plan.rowBound (fun _ => 0) [] (Plan.depJoin .semi L R eqXY : Plan P [] _) = (4, 16)
#guard Runner.Plan.rowBound (fun _ => 0) [] (Plan.join .mark L R eqXY : Plan P [] _) = (4, 4)
#guard Runner.Plan.rowBound (fun _ => 0) [] (Plan.letRel L (.relRef .here) : Plan P [] [.int]) =
  (4, 4)
#guard Runner.Plan.rowBound (fun _ => 0) []
  (Plan.letRel L (.join .inner (.relRef .here) (.relRef .here) eqXY) : Plan P [] _) = (16, 16)

end Sqlemma.Tests.JoinKinds
