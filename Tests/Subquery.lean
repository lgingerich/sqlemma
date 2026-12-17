import Sqlemma.Rewrite.Aggregate
import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Limit
import Sqlemma.Rewrite.Project
import Tests.Guards

/-!
# `#guard` tests of subqueries

`exec` on `scalar` and `quant` (`SPEC.md` §6.4) over `NULL`s, duplicates, empty
subqueries and erroring rows and predicates, uncorrelated and correlated; the
analyses on them (each on an accepted case and a near miss); and the rules that
must not fire on a non-deterministic expression, which the analysis
`Expr.deterministic` now guards.
-/

namespace Sqlemma.Tests.Subquery

open Sqlemma.Tests

/-- A one-column integer `values` plan in any context. -/
def vals {Γ : Ctx P} : List (Option (Postgres.Val .int)) → Plan P Γ [.int]
  | xs => .values (xs.foldr (fun x rs => .cons (.cons (.lit x) .nil) rs) .nil)

/-! ## `scalar` -/

-- No row is `NULL`, one row its value, two rows an error under `errorOnMany`, even
-- when the two rows are equal; `anyRow` takes the first row `exec` produces.
#guard runE (.scalar .errorOnMany (vals [])) = some [["NULL"]]
#guard runE (.scalar .errorOnMany (vals [vi 7])) = some [["7"]]
#guard runE (.scalar .errorOnMany (vals [none])) = some [["NULL"]]
#guard runE (.scalar .errorOnMany (vals [vi 7, vi 7])) = none
#guard runE (.scalar .anyRow (vals [vi 7, vi 8])) = some [["7"]]
-- An error in the subquery is the expression's error; a failing filter predicate on
-- an empty input is never evaluated.
#guard runE (.scalar .errorOnMany errOne) = none
#guard runE (.scalar .errorOnMany (.filter (vals []) boomB)) = some [["NULL"]]

/-! ## `quant` -/

-- `EXISTS`: `quant any` with a `TRUE` predicate; a row of `NULL`s exists.
#guard runE (.quant .any (vals []) (bool true)) = some [["false"]]
#guard runE (.quant .any (vals [none]) (bool true)) = some [["true"]]
-- `1 IN (q)`: Kleene `or` of `1 = y`, so `NULL` when no row matches and one is `NULL`.
#guard runE (.quant .any (vals [vi 2, none]) (.eq (int 1) c0)) = some [["NULL"]]
#guard runE (.quant .any (vals [vi 1, none]) (.eq (int 1) c0)) = some [["true"]]
#guard runE (.quant .any (vals [vi 2, vi 2]) (.eq (int 1) c0)) = some [["false"]]
-- `1 NOT IN (q)` is the negation: `NULL` with a `NULL` row and no match.
#guard runE (.not (.quant .any (vals [vi 2, none]) (.eq (int 1) c0))) = some [["NULL"]]
-- `ALL`: `TRUE` over no row, Kleene `and` otherwise; duplicates count once each.
#guard runE (.quant .all (vals []) (.eq (int 1) c0)) = some [["true"]]
#guard runE (.quant .all (vals [vi 1, vi 1]) (.eq (int 1) c0)) = some [["true"]]
#guard runE (.quant .all (vals [vi 1, none]) (.eq (int 1) c0)) = some [["NULL"]]
#guard runE (.quant .all (vals [vi 2, none]) (.eq (int 1) c0)) = some [["false"]]
-- Errors are strict (`SPEC.md` §6.3): the predicate is evaluated on every row, even
-- after a `TRUE`; on no row it is not evaluated.
#guard runE (.quant .any (vals [vi 1, vi 0]) (.eq (call2 .div (int 1) c0) (int 1))) = none
#guard runE (.quant .any (vals []) boomB) = some [["false"]]
#guard runE (.quant .any errOne (bool true)) = none

/-! ## Correlation

The subquery is evaluated once per outer row: in a predicate of the subquery, the
outer row is one frame further out. `t` is `(1, a), (2, NULL), (NULL, c), (1, a),
(NULL, c)`. -/

/-- Column `a` of `t`, seen from a predicate over a one-column row inside a
subquery of an expression over `t`'s rows. -/
def outerA : Expr P [.row [.int], .row IT] .int := .var (.there (.here .here))

-- `SELECT (SELECT y FROM (VALUES (1), (3)) v(y) WHERE y = t.a) FROM t`
#guard run (.project scanT (.cons (.scalar .errorOnMany (.filter (vals [vi 1, vi 3]) (.eq c0 outerA)))
    .nil)) = some [["1"], ["NULL"], ["NULL"], ["1"], ["NULL"]]
-- `SELECT * FROM t WHERE EXISTS (SELECT y FROM (VALUES (1), (3)) v(y) WHERE y = t.a)`
#guard run (.filter scanT (.quant .any (.filter (vals [vi 1, vi 3]) (.eq c0 outerA)) (bool true)))
  = some [["1", "a"], ["1", "a"]]
-- `SELECT * FROM t WHERE a IN (VALUES (1), (2))`: the predicate reads `t.a`.
#guard run (.filter scanT (.quant .any (vals [vi 1, vi 2]) (.eq outerA c0)))
  = some [["1", "a"], ["2", "NULL"], ["1", "a"]]
-- `SELECT * FROM t WHERE a NOT IN (VALUES (1), (NULL))`: never `TRUE`.
#guard run (.filter scanT (.not (.quant .any (vals [vi 1, none]) (.eq outerA c0)))) = some []
-- A scalar subquery with two rows fails only for the outer rows it is evaluated on.
#guard run (.project (.filter scanT (.eq c0 (int 2)))
    (.cons (.scalar .errorOnMany (.filter (vals [vi 2, vi 2]) (.eq c0 outerA))) .nil)) = none
#guard run (.project (.filter scanT (.eq c0 (int 1)))
    (.cons (.scalar .errorOnMany (.filter (vals [vi 2, vi 2]) (.eq c0 outerA))) .nil))
  = some [["NULL"], ["NULL"]]

/-! ## Uncorrelated subqueries computed once

`execQ` puts a subquery that does not read its row through `Plan.hoistSub`: a
`values` plan of its rows when it succeeds, the subquery itself when it fails, so
an erroring subquery still fails only where it is evaluated. -/

/-- `errOne` in any context: one row whose expression fails. -/
def errAny {Γ : Ctx P} : Plan P Γ [.int] := .values (.cons (.cons boom .nil) .nil)

/-- A plan over `t`'s columns as a query returning all of them, unordered. -/
def whole (p : Plan P [.row []] IT) : Query P [] IT where
  full := IT
  plan := p
  order := []
  fetch := none
  offset := 0
  output := .cons .here (.cons (.there .here) .nil)

/-- Whether `Plan.hoistSub` replaced a subquery by its rows. -/
def hoisted (q : Plan P [.row IT] [.int]) : Bool :=
  match Plan.hoistSub ({} : Postgres.Env) db .nil q with
  | .values _ => true
  | _ => false

-- A subquery that does not read its row is replaced by its rows; one that reads it,
-- or fails, is left in place.
#guard hoisted (.filter (vals [vi 1, vi 3]) (.eq c0 (int 1)))
#guard !hoisted (.filter (vals [vi 1, vi 3]) (.eq c0 outerA))
#guard !hoisted (.filter errAny (bool true))
-- Through `execQ`: the same rows as `exec`, and a failing uncorrelated subquery
-- over an empty input still does not fail.
#guard runQ (whole (.filter (.filter (.scan tT) (bool false)) (.quant .any errAny (bool true))))
  = some []
#guard runQ (whole (.filter (.scan tT) (.quant .any errAny (bool true)))) = none
#guard runQ (whole (.filter (.scan tT) (.quant .any (.filter (vals [vi 1, vi 3]) (.eq c0 (int 1)))
    (.eq (.var (.there (.here .here))) c0)))) = some [["1", "a"], ["1", "a"]]
#guard runQ (whole (.filter (.scan tT) (.eq c0 (.scalar .errorOnMany
    (.filter (vals [vi 2, vi 3]) (.eq c0 (int 2))))))) = some [["2", "NULL"]]
-- Parameterized query with a subquery referencing `$1` (hoisted under `.row args .nil`)
def qParamSub : Query P [.int] [.int, .text] where
  full := IT
  plan := .filter (.scan tT) (.eq c0 (.scalar .errorOnMany
    (.filter (vals [vi 1, vi 2]) (.eq c0 (.var (.there (.there (.here .here))))))))
  order := []
  fetch := none
  offset := 0
  output := .cons .here (.cons (.there .here) .nil)

#guard runQP qParamSub (.cons (vi 2) .nil) = some [["2", "NULL"]]
#guard runQP qParamSub (.cons none .nil) = some []

/-! ## Analyses -/

/-- A subquery that may return either of two rows. -/
def anyOf12 {Γ : Ctx P} : Expr P Γ .int := .scalar .anyRow (vals [vi 1, vi 2])

-- Determinism: `errorOnMany` is deterministic when its plan is, `anyRow` is not.
#guard (Expr.scalar .errorOnMany (vals [vi 1, vi 2]) : Expr P [] .int).deterministic = true
#guard (anyOf12 : Expr P [] .int).deterministic = false
#guard (Expr.quant .any scanT (bool true) : Expr P [] .bool).deterministic = true
#guard (Expr.quant .any scanT (.eq c0 anyOf12) : Expr P [] .bool).deterministic = false
#guard (Plan.filter scanT (.eq c0 anyOf12)).deterministic = false
-- Error-freedom: `errorOnMany` is error-free on a 1-row `VALUES` (`atMostOneRowSimple`),
-- and `false` on a 2-row `VALUES`; `anyRow` cannot fail; a quantifier fails only if its plan or predicate can.
#guard (Expr.scalar .errorOnMany (vals [vi 1]) : Expr P [] .int).errorFree = true
#guard (Expr.scalar .errorOnMany (vals [vi 1, vi 2]) : Expr P [] .int).errorFree = false
#guard (anyOf12 : Expr P [] .int).errorFree = true
#guard (Expr.quant .any scanT (bool true) : Expr P [] .bool).errorFree = true
#guard (Expr.quant .any scanT boomB : Expr P [] .bool).errorFree = false
#guard (Expr.quant .any errOne (bool true) : Expr P [] .bool).errorFree = false

/-! ## Rules whose law needs determinism check it -/

def anyProj : Exprs P [.row IT] [.int] := .cons anyOf12 .nil
def detProj : Exprs P [.row IT] [.int] := .cons (.scalar .errorOnMany (vals [vi 1])) .nil

#guard (filterPushProject (.filter (.project scanT detProj) (.eq c0 (int 1)))).isSome
#guard (filterPushProject (.filter (.project scanT anyProj) (.eq c0 (int 1)))).isNone
#guard (projectFuse (.project (.project scanT detProj) (.cons c0 (.cons c0 .nil)))).isSome
#guard (projectFuse (.project (.project scanT anyProj) (.cons c0 (.cons c0 .nil)))).isNone
-- `limit_project` needs no determinism: each output row pairs an input row with one
-- value of the projection on it, on either side, so the rule fires on both.
#guard (limitProject (.limit (.project scanT (.cons c0 detProj)) [⟨.int, .here, false, false⟩]
    (some 1) 0)).isSome
#guard (limitProject (.limit (.project scanT (.cons c0 anyProj)) [⟨.int, .here, false, false⟩]
    (some 1) 0)).isSome

/-- `TRUE` and `FALSE`, as a one-column plan in any context. -/
def trueFalse {Γ : Ctx P} : Plan P Γ [.bool] :=
  .values (.cons (.cons (bool true) .nil) (.cons (.cons (bool false) .nil) .nil))

-- `filter_push_aggregate` is false for a non-deterministic filter (its docstring):
-- `σ[ANY ROW OF (TRUE), (FALSE)](γ[a; count(a)](t))` evaluates the filter once per
-- group, the pushed form once per row, which can split a group's count. `exec` resolves
-- `anyRow` to the first row, so it cannot show the second outcome; the rule refuses the
-- plan.
#guard (filterPushAggregate (.filter (.aggregate scanT (.keys (.cons .here .nil))
    (.cons ⟨[.int], .count .int, .cons .here .nil, false, none, []⟩ .nil))
    (.scalar .anyRow trueFalse))).isNone

-- An expression rule reaches a quantifier's predicate, not its subquery.
#guard (Plan.rewriteExpr andTrue
    (.filter scanT (.quant .any (vals [vi 1]) (.and (.eq c0 (int 1)) (bool true))))).isSome
#guard (Plan.rewriteExpr andTrue
    (.filter scanT (.quant .any (.filter (vals [vi 1]) (.and (.eq c0 (int 1)) (bool true)))
      (bool true)))).isNone

end Sqlemma.Tests.Subquery
