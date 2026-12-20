import Sqlemma.Analyses.Static
import Sqlemma.Analyses.Unique
import Sqlemma.Core.Exec
import Sqlemma.Dialects.Postgres

/-!
# `#guard` tests of `exec` and the static analyses

Each constructor is pinned on `NULL`s, duplicates, empty inputs and erroring rows
(`SPEC.md` §6.6). The conformance suites barely exercise errors, so the error
cases here are the main evidence for the reading of `SPEC.md` §6.3.

Each static analysis is tested on a case it accepts and on a near miss, and
what it accepts is checked against `exec`.

The helpers here (the dialect `P`, the base table, `run`, `runBag`, literals and
columns) are shared by every test file. The rewrite rules are tested with their
laws, one file per family (`Tests/README.md`).

Results are rendered as strings, `NULL` as `"NULL"`; an error is `none`.
-/

namespace Sqlemma.Tests

open Postgres

/-! ## Helpers -/

abbrev P := Postgres

/-- A non-null integer value. -/
def vi (n : Int) : Option (Postgres.Val .int) := some (Int64.ofInt n)
/-- A non-null text value. -/
def vt (s : String) : Option (Postgres.Val .text) := some s
/-- A non-null Boolean value. -/
def vb (b : Bool) : Option (Postgres.Val .bool) := some b
/-- A non-null 16-bit integer value. -/
def vi2 (n : Int) : Option (Postgres.Val .int2) := some (Int16.ofInt n)
/-- A non-null 32-bit integer value. -/
def vi4 (n : Int) : Option (Postgres.Val .int4) := some (Int32.ofInt n)
/-- A non-null floating-point value. -/
def vr (x : Float) : Option (Postgres.Val .real) := some x
/-- A non-null blank-padded character string value. -/
def vbpc (s : String) : Option (Postgres.Val .bpchar) := some s
/-- A non-null exact decimal value (`coeff * 10^(-scale)`). -/
def vnum (c : Int) (s : Nat) : Option (Postgres.Val .numeric) := some (.finite c s)
/-- A non-null date value (civil `(y, m, d)`). -/
def vdate (y : Int) (m d : Nat) : Option (Postgres.Val .date) := some (daysFromCivil y m d)
/-- A non-null timestamp value (microseconds since `2000-01-01 00:00:00`). -/
def vts (us : Int) : Option (Postgres.Val .timestamp) := some us
/-- A non-null interval value (`months`, `days`, `usec`). -/
def viv (m d u : Int) : Option (Postgres.Val .interval) := some ⟨m, d, u⟩

def showVal : (t : Postgres.Ty) → Option (Postgres.Val t) → String
  | _, none => "NULL"
  | .int, some x => toString (Int64.toInt x)
  | .text, some x => x
  | .bool, some x => toString (α := Bool) x
  | .int2, some x => toString (Int16.toInt x)
  | .int4, some x => toString (Int32.toInt x)
  | .float4, some x => toString (α := Float) x.toFloat
  | .real, some x => toString (α := Float) x
  | .bpchar, some x => x
  | .numeric, some x => x.toString
  | .date, some x => formatDate x
  | .time, some x => formatTime x
  | .timestamp, some x => formatTimestamp x
  | .timestamptz, some x => formatTimestamptz x
  | .interval, some x => s!"{x.months}m {x.days}d {x.usec}us"

def showRow : {s : Schema P} → Row P s → List String
  | [], .nil => []
  | t :: _, .cons x xs => showVal t x :: showRow xs

/-- Rows rendered as strings, or `none` for an error. -/
def render {s : Schema P} : Except ExecErr (List (Row P s)) → Option (List (List String))
  | .ok rows => some (rows.map showRow)
  | .error _ => none

/-- Two-column rows `(int, text)`. -/
abbrev IT : Schema P := [.int, .text]

def r2 (a : Option (Postgres.Val .int)) (b : Option (Postgres.Val .text)) : Row P IT :=
  .cons a (.cons b .nil)

/-- `t` has duplicates and `NULL`s in both columns; `e` is empty. -/
def tT : Table P := ⟨"t", IT⟩
def tE : Table P := ⟨"e", IT⟩

def tRows : List (Row P IT) :=
  [r2 (vi 1) (vt "a"), r2 (vi 2) none, r2 none (vt "c"), r2 (vi 1) (vt "a"), r2 none (vt "c")]

def db : DB P where
  rows t := if h : t.name = "t" ∧ t.schema = IT then h.2 ▸ tRows else []

def run {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  render (exec ({} : Postgres.Env) db .nil p)

def runQ {s : Schema P} (q : Query P [] s) : Option (List (List String)) :=
  render (execQ ({} : Postgres.Env) db q .nil)

def runQP {params s : Schema P} (q : Query P params s) (args : Row P params) :
    Option (List (List String)) :=
  render (execQ ({} : Postgres.Env) db q args)

/-- Evaluate one closed expression, as a one-column `values` plan. -/
def runE {t : Postgres.Ty} (e : Expr P [] t) : Option (List (List String)) :=
  run (.values (.cons (.cons e .nil) .nil))

def int {Γ : Ctx P} (n : Int) : Expr P Γ .int := .lit (vi n)
def txt {Γ : Ctx P} (s : String) : Expr P Γ .text := .lit (vt s)
def bool {Γ : Ctx P} (b : Bool) : Expr P Γ .bool := .lit (vb b)
def int2 {Γ : Ctx P} (n : Int) : Expr P Γ .int2 := .lit (vi2 n)
def int4 {Γ : Ctx P} (n : Int) : Expr P Γ .int4 := .lit (vi4 n)
def f4 {Γ : Ctx P} (x : Float32) : Expr P Γ .float4 := .lit (some x)
def real {Γ : Ctx P} (x : Float) : Expr P Γ .real := .lit (vr x)
def bpchar {Γ : Ctx P} (s : String) : Expr P Γ .bpchar := .lit (vbpc s)
def num {Γ : Ctx P} (c : Int) (s : Nat) : Expr P Γ .numeric := .lit (vnum c s)
def null {Γ : Ctx P} (t : Postgres.Ty) : Expr P Γ t := .lit none

def call2 {Γ : Ctx P} {a b r : Postgres.Ty} (f : Postgres.Op [a, b] r) (x : Expr P Γ a)
    (y : Expr P Γ b) : Expr P Γ r :=
  .call f (.cons x (.cons y .nil))

/-- `1 / 0`: an expression that always fails by division by zero. -/
def boom {Γ : Ctx P} : Expr P Γ .int := call2 .div (int 1) (int 0)
/-- A Boolean expression that always fails. -/
def boomB {Γ : Ctx P} : Expr P Γ .bool := .eq boom (int 1)

/-- Column 0 and column 1 of the current row. -/
def c0 {s : Schema P} {t : Postgres.Ty} {Γ : Ctx P} : Expr P (.row (t :: s) :: Γ) t :=
  .var (.here .here)
def c1 {s : Schema P} {t u : Postgres.Ty} {Γ : Ctx P} : Expr P (.row (u :: t :: s) :: Γ) t :=
  .var (.here (.there .here))

/-- The three truth values, as a one-column plan. -/
def truths : Plan P [] [.bool] :=
  .values (.cons (.cons (bool true) .nil) (.cons (.cons (bool false) .nil)
    (.cons (.cons (null .bool) .nil) .nil)))

/-- All nine pairs of truth values. -/
def truthPairs : Plan P [] [.bool, .bool] :=
  .project (.join .inner truths truths (bool true)) (.cons c0 (.cons c1 .nil))

/-! ## Expressions -/

-- `var`, `lit`
#guard run (.project (.scan tT) (.cons c0 .nil)) = some [["1"], ["2"], ["NULL"], ["1"], ["NULL"]]
#guard runE (int 7) = some [["7"]]
#guard runE (null .text) = some [["NULL"]]

-- `call`: strict, checked arithmetic; division and remainder by zero error
#guard runE (.call .pos (.cons (int 5) .nil)) = some [["5"]]
#guard runE (.call .pos (.cons (int (-9223372036854775808)) .nil)) = some [["-9223372036854775808"]]
#guard runE (.call .pos (.cons (null .int) .nil)) = some [["NULL"]]
#guard runE (.call .pos (.cons boom .nil)) = none
#guard runE (call2 .add (int 1) (int 2)) = some [["3"]]
#guard runE (call2 .add (int 1) (null .int)) = some [["NULL"]]
#guard runE (call2 .add (int 9223372036854775807) (int 1)) = none
#guard runE (call2 .sub (int (-9223372036854775808)) (int 1)) = none
#guard runE (.call .neg (.cons (int (-9223372036854775808)) .nil)) = none
#guard runE (call2 .mul (int 4294967296) (int 4294967296)) = none
#guard runE (call2 .div (int (-7)) (int 2)) = some [["-3"]]
#guard runE (call2 .mod (int (-7)) (int 2)) = some [["-1"]]
#guard runE (call2 .div (int (-9223372036854775808)) (int (-1))) = none
#guard runE (call2 .mod (int (-9223372036854775808)) (int (-1))) = some [["0"]]
#guard runE (call2 .div (int 1) (int 0)) = none
#guard runE (call2 .mod (int 1) (int 0)) = none
#guard runE (call2 .div (null .int) (int 0)) = some [["NULL"]]
#guard runE (call2 .concat (txt "ab") (txt "c")) = some [["abc"]]
#guard runE (call2 (.lt .text) (txt "B") (txt "a")) = some [["true"]]
#guard runE (call2 (.lt .text) (txt "ab") (txt "abc")) = some [["true"]]
#guard runE (call2 (.lt .bool) (bool false) (bool true)) = some [["true"]]
#guard runE (call2 (.ge .int) (int 2) (int 2)) = some [["true"]]
#guard runE (call2 (.ne .int) (int 2) (null .int)) = some [["NULL"]]


-- `int4`: 32-bit checked arithmetic, division/remainder by zero and `INT32_MIN`
#guard runE (.call .pos4 (.cons (int4 (-2147483648)) .nil)) = some [["-2147483648"]]
#guard runE (.call .neg4 (.cons (int4 (-2147483648)) .nil)) = none
#guard runE (call2 .add4 (int4 2147483647) (int4 1)) = none
#guard runE (call2 .sub4 (int4 (-2147483648)) (int4 1)) = none
#guard runE (call2 .mul4 (int4 65536) (int4 65536)) = none
#guard runE (call2 .div4 (int4 (-7)) (int4 2)) = some [["-3"]]
#guard runE (call2 .mod4 (int4 (-7)) (int4 2)) = some [["-1"]]
#guard runE (call2 .div4 (int4 (-2147483648)) (int4 (-1))) = none
#guard runE (call2 .mod4 (int4 (-2147483648)) (int4 (-1))) = some [["0"]]
#guard runE (call2 .div4 (int4 1) (int4 0)) = none
#guard runE (call2 .mod4 (int4 1) (int4 0)) = none
#guard runE (call2 .div4 (null .int4) (int4 0)) = some [["NULL"]]

-- `real`: PostgreSQL `float8` equality (`NaN = NaN`, `-0.0 = +0.0`), ordering
-- (`-Inf < finite < +Inf < NaN`), arithmetic overflow/underflow/div0, and casts
def posInf : Float := 1.0 / 0.0
def negInf : Float := -1.0 / 0.0
def nanVal : Float := 0.0 / 0.0
#guard runE (.eq (real (-0.0)) (real 0.0)) = some [["true"]]
#guard runE (.eq (real nanVal) (real nanVal)) = some [["true"]]
#guard runE (call2 (.lt .real) (real negInf) (real (-1.0))) = some [["true"]]
#guard runE (call2 (.lt .real) (real posInf) (real nanVal)) = some [["true"]]
#guard runE (call2 (.le .real) (real nanVal) (real nanVal)) = some [["true"]]
#guard runE (call2 (.ne .real) (real (-0.0)) (real 0.0)) = some [["false"]]
#guard runE (call2 .divR (real 1.0) (real 0.0)) = none
#guard runE (call2 .divR (real 0.0) (real 0.0)) = none
#guard runE (call2 .divR (real nanVal) (real 0.0)) = some [[toString nanVal]]
#guard runE (call2 .addR (real 1.0e308) (real 1.0e308)) = none
#guard runE (call2 .mulR (real 1.0e-300) (real 1.0e-300)) = none
#guard runE (call2 .divR (real 1.0e-300) (real 1.0e300)) = none
#guard runE (.call .negR (.cons (real 1.5) .nil)) = some [["-1.500000"]]
-- Numeric casts: widening is exact/error-free; narrowing checks range and rounds half-to-even
#guard runE (.call .int4ToInt (.cons (int4 (-2147483648)) .nil)) = some [["-2147483648"]]
#guard runE (.call .intToInt4 (.cons (int 2147483648) .nil)) = none
#guard runE (.call .intToInt4 (.cons (int (-2147483648)) .nil)) = some [["-2147483648"]]
#guard runE (.call .realToInt4 (.cons (real 2.5) .nil)) = some [["2"]]
#guard runE (.call .realToInt4 (.cons (real 3.5) .nil)) = some [["4"]]
#guard runE (.call .realToInt4 (.cons (real (-2.5)) .nil)) = some [["-2"]]
#guard runE (.call .realToInt4 (.cons (real (-3.5)) .nil)) = some [["-4"]]
#guard runE (.call .realToInt4 (.cons (real 0.5) .nil)) = some [["0"]]
#guard runE (.call .realToInt4 (.cons (real (-0.5)) .nil)) = some [["0"]]
#guard runE (.call .realToInt4 (.cons (real nanVal) .nil)) = none
#guard runE (.call .realToInt4 (.cons (real posInf) .nil)) = none
#guard runE (.call .realToInt4 (.cons (real 3.0e9) .nil)) = none
#guard runE (.call .realToInt (.cons (real 3.0e9) .nil)) = some [["3000000000"]]
#guard runE (.call .realToInt (.cons (real 1.0e20) .nil)) = none
-- `distinct` on `-0.0` and `+0.0` collapses them into one grouping class
#guard (run (.distinct (.values (.cons (.cons (real (-0.0)) .nil) (.cons (.cons (real 0.0) .nil) .nil))))).map List.length = some 1
-- `opErrorFree`: widening casts and `negR` are error-free; narrowing casts and float binary ops are not
#guard (Expr.call .int4ToInt (.cons (int4 1) .nil) : Expr P [] .int).errorFree = true
#guard (Expr.call .int4ToReal (.cons (int4 1) .nil) : Expr P [] .real).errorFree = true
#guard (Expr.call .intToReal (.cons (int 1) .nil) : Expr P [] .real).errorFree = true
#guard (Expr.call .negR (.cons (real 1.0) .nil) : Expr P [] .real).errorFree = true
#guard (Expr.call .intToInt4 (.cons (int 1) .nil) : Expr P [] .int4).errorFree = false
#guard (Expr.call .realToInt4 (.cons (real 1.0) .nil) : Expr P [] .int4).errorFree = false
#guard (call2 .addR (real 1.0) (real 2.0) : Expr P [] .real).errorFree = false

-- `and`, `or`, `not`: Kleene truth tables
#guard run (.project truthPairs (.cons (.and c0 c1) .nil)) =
  some [["true"], ["false"], ["NULL"], ["false"], ["false"], ["false"], ["NULL"], ["false"], ["NULL"]]
#guard run (.project truthPairs (.cons (.or c0 c1) .nil)) =
  some [["true"], ["true"], ["true"], ["true"], ["false"], ["NULL"], ["true"], ["NULL"], ["NULL"]]
#guard run (.project truths (.cons (.not c0) .nil)) = some [["false"], ["true"], ["NULL"]]

-- `and` and `or` evaluate both operands, in either order
#guard runE (.and (bool false) boomB) = none
#guard runE (.and boomB (bool false)) = none
#guard runE (.or (bool true) boomB) = none
#guard runE (.not boomB) = none

-- `ite`: only the chosen branch is evaluated; `NULL` takes the `ELSE` branch
#guard runE (.ite (bool true) (int 1) boom) = some [["1"]]
#guard runE (.ite (bool false) boom (int 2)) = some [["2"]]
#guard runE (.ite (null .bool) boom (int 3)) = some [["3"]]
#guard runE (.ite (bool true) boom (int 1)) = none
#guard runE (.ite boomB (int 1) (int 2)) = none

-- `coalesce`: the second operand only when the first is `NULL`
#guard runE (.coalesce (int 1) boom) = some [["1"]]
#guard runE (.coalesce (null .int) (int 2)) = some [["2"]]
#guard runE (.coalesce (null .int) (null .int)) = some [["NULL"]]
#guard runE (.coalesce (null .int) boom) = none

-- `isNull`
#guard runE (.isNull (null .int)) = some [["true"]]
#guard runE (.isNull (int 0)) = some [["false"]]
#guard runE (.isNull boom) = none

-- `eq`: `NULL` if either side is `NULL`
#guard runE (.eq (int 1) (int 1)) = some [["true"]]
#guard runE (.eq (txt "a") (txt "b")) = some [["false"]]
#guard runE (.eq (int 1) (null .int)) = some [["NULL"]]
#guard runE (.eq (null .int) (null .int)) = some [["NULL"]]
#guard runE (.eq (null .int) boom) = none

-- `notDistinct`: `NULL` equals `NULL`; never `NULL` itself
#guard runE (.notDistinct (null .int) (null .int)) = some [["true"]]
#guard runE (.notDistinct (int 1) (null .int)) = some [["false"]]
#guard runE (.notDistinct (int 1) (int 1)) = some [["true"]]
#guard runE (.notDistinct (null .int) boom) = none

/-! ## Plans -/

-- `scan`
#guard run (.scan tT) =
  some [["1", "a"], ["2", "NULL"], ["NULL", "c"], ["1", "a"], ["NULL", "c"]]
#guard run (.scan tE) = some []

-- `values`
#guard run (.values (.nil : Rows P [] IT)) = some []
#guard run (.values (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil) .nil))) =
  some [["1"], ["1"]]
#guard run (.values (.cons (.cons (int 1) .nil) (.cons (.cons boom .nil) .nil))) = none

-- `filter`: keeps `TRUE` rows only, so `NULL` rows go
#guard run (.filter (.scan tT) (.eq c0 (int 1))) = some [["1", "a"], ["1", "a"]]
#guard run (.filter (.scan tT) (.not (.eq c0 (int 1)))) = some [["2", "NULL"]]
#guard run (.filter (.scan tT) (.isNull c1)) = some [["2", "NULL"]]
#guard run (.filter (.scan tT) (bool true)) = run (.scan tT)
#guard run (.filter (.scan tT) (null .bool)) = some []
-- an error on one row fails the plan, even if that row would be filtered out
#guard run (.filter (.scan tT) (.eq (call2 .div (int 1) (call2 .sub c0 (int 2))) (int 1))) = none
-- no rows, no evaluation
#guard run (.filter (.scan tE) boomB) = some []

-- `project`
#guard run (.project (.scan tT) (.cons (call2 .add c0 (int 10)) (.cons c1 .nil))) =
  some [["11", "a"], ["12", "NULL"], ["NULL", "c"], ["11", "a"], ["NULL", "c"]]
#guard run (.project (.scan tT) (.cons (call2 .div (int 6) c0) .nil)) =
  some [["6"], ["3"], ["NULL"], ["6"], ["NULL"]]
#guard run (.project (.scan tT) (.cons (call2 .div (int 1) (call2 .sub c0 (int 2))) .nil)) = none
#guard run (.project (.scan tE) (.cons boom .nil)) = some []
#guard run (.project (.scan tT) (.nil : Exprs P _ [])) = some [[], [], [], [], []]

-- `distinct`: the first row of each key class; `NULL`s form one class
#guard run (.distinct (.scan tT)) = some [["1", "a"], ["2", "NULL"], ["NULL", "c"]]
#guard run (.distinct (.project (.scan tT) (.cons c0 .nil))) = some [["1"], ["2"], ["NULL"]]
#guard run (.distinct (.scan tE)) = some []
#guard run (.distinct (.values (.cons (.cons boom .nil) .nil))) = none

-- `join inner`: pairs on which the condition is `TRUE`; `NULL` keys never match
def selfJoin (c : Expr P [.row (IT ++ IT)] .bool) : Plan P [] (IT ++ IT) :=
  .join .inner (.scan tT) (.scan tT) c

def key0 : Expr P [.row (IT ++ IT)] .int := c0
def key2 : Expr P [.row (IT ++ IT)] .int := .var (.here (.there (.there .here)))

#guard run (selfJoin (.eq key0 key2)) = some [
  ["1", "a", "1", "a"], ["1", "a", "1", "a"], ["2", "NULL", "2", "NULL"],
  ["1", "a", "1", "a"], ["1", "a", "1", "a"]]
#guard (run (selfJoin (.notDistinct key0 key2))).map List.length = some 9
#guard (run (selfJoin (bool true))).map List.length = some 25
#guard run (selfJoin (.eq (call2 .div (int 1) (call2 .sub key0 (int 2))) (int 1))) = none
#guard run (.join .inner (.scan tE) (.scan tT) boomB) = some []
#guard run (.join .inner (.scan tT) (.scan tE) boomB) = some []

-- `setOp union`: `ALL` keeps duplicates; the distinct form keeps one per key class
#guard run (.setOp .union true (.scan tT) (.scan tE)) = run (.scan tT)
#guard (run (.setOp .union true (.scan tT) (.scan tT))).map List.length = some 10
#guard run (.setOp .union false (.scan tT) (.scan tT)) = run (.distinct (.scan tT))
#guard run (.setOp .union true (.scan tE) (.values (.cons (.cons boom (.cons (txt "x") .nil)) .nil))) = none

-- `join left` and `join full`: NULL padding for unmatched rows, NULL keys never match, errors fail
def smallL : Plan P [] [.int] :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) (.cons (.cons (null .int) .nil) .nil)))
def smallR : Plan P [] [.int] :=
  .values (.cons (.cons (int 2) .nil) (.cons (.cons (int 2) .nil) (.cons (.cons (int 3) .nil)
    (.cons (.cons (null .int) .nil) .nil))))
def jKey0 : Expr P [.row [.int, .int]] .int := c0
def jKey1 : Expr P [.row [.int, .int]] .int := c1

#guard run (.join .left smallL smallR (.eq jKey0 jKey1)) = some [
  ["2", "2"], ["2", "2"], ["1", "NULL"], ["NULL", "NULL"]]
#guard run (.join .full smallL smallR (.eq jKey0 jKey1)) = some [
  ["2", "2"], ["2", "2"], ["1", "NULL"], ["NULL", "NULL"], ["NULL", "3"], ["NULL", "NULL"]]
#guard run (.join .left smallL (.values (.nil : Rows P [] [.int])) boomB) = some [
  ["1", "NULL"], ["2", "NULL"], ["NULL", "NULL"]]
#guard run (.join .full (.values (.nil : Rows P [] [.int])) smallR boomB) = some [
  ["NULL", "2"], ["NULL", "2"], ["NULL", "3"], ["NULL", "NULL"]]
#guard run (.join .left (.values (.nil : Rows P [] [.int])) smallR boomB) = some []
#guard run (.join .left smallL smallR (.eq (call2 .div (int 1) (call2 .sub jKey0 (int 2))) (int 1))) = none
#guard run (.join .full smallL smallR (.eq (call2 .div (int 1) (call2 .sub jKey0 (int 2))) (int 1))) = none

-- `setOp intersect` and `setOp except`: `ALL` uses min/monus multiplicities; `DISTINCT` deduplicates
-- (note `EXCEPT DISTINCT` removes any key present at all on the right, even with lower multiplicity)
def bagA : Plan P [] [.int] :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil)
    (.cons (.cons (int 2) .nil) (.cons (.cons (null .int) .nil) (.cons (.cons (null .int) .nil) .nil))))))
def bagB : Plan P [] [.int] :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 3) .nil) (.cons (.cons (null .int) .nil) .nil)))
def errOne : Plan P [] [.int] := .values (.cons (.cons boom .nil) .nil)

#guard run (.setOp .intersect true bagA bagB) = some [["1"], ["NULL"]]
#guard run (.setOp .intersect false bagA bagB) = some [["1"], ["NULL"]]
#guard run (.setOp .except true bagA bagB) = some [["1"], ["1"], ["2"], ["NULL"]]
#guard run (.setOp .except false bagA bagB) = some [["2"]]
#guard run (.setOp .intersect true (.values (.nil : Rows P [] [.int])) errOne) = none
#guard run (.setOp .except true (.values (.nil : Rows P [] [.int])) errOne) = none
-- Non-injective `.real` keys: `-0.0` and `+0.0` share a key class in `INTERSECT`/`EXCEPT`
def realNeg : Plan P [] [.real] := .values (.cons (.cons (real (-0.0)) .nil) .nil)
def realPos : Plan P [] [.real] := .values (.cons (.cons (real 0.0) .nil) .nil)
#guard (run (.setOp .intersect false realNeg realPos)).map List.length = some 1
#guard run (.setOp .except false realNeg realPos) = some []

-- inner `limit`: sorts, skips offset, takes fetch; errors propagate even on empty slice
#guard run (.limit (.scan tT) [⟨.int, .here, false, false⟩] (some 2) 1)
  = some [["1", "a"], ["2", "NULL"]]
#guard run (.limit (.scan tT) [⟨.int, .here, true, true⟩] (some 2) 0)
  = some [["NULL", "c"], ["NULL", "c"]]
#guard run (.limit (.scan tT) [] (some 0) 0) = some []
#guard run (.limit (.scan tE) [] (some 5) 0) = some []
#guard run (.limit errOne [] (some 0) 0) = none

/-! ## Queries -/

def q (order : List (SortKey IT)) (fetch : Option Nat) (offset : Nat) :
    Query P [] [.int, .text] where
  full := IT
  plan := .scan tT
  order := order
  fetch := fetch
  offset := offset
  output := .cons .here (.cons (.there .here) .nil)

def k0 (desc nullsFirst : Bool) : SortKey IT := ⟨.int, .here, desc, nullsFirst⟩
def k1 (desc nullsFirst : Bool) : SortKey IT := ⟨.text, .there .here, desc, nullsFirst⟩

-- no ordering: plan order
#guard runQ (q [] none 0) = run (.scan tT)
-- `NULLS FIRST` / `NULLS LAST` are explicit and independent of direction
#guard runQ (q [k0 false true] none 0) =
  some [["NULL", "c"], ["NULL", "c"], ["1", "a"], ["1", "a"], ["2", "NULL"]]
#guard runQ (q [k0 false false] none 0) =
  some [["1", "a"], ["1", "a"], ["2", "NULL"], ["NULL", "c"], ["NULL", "c"]]
#guard runQ (q [k0 true false] none 0) =
  some [["2", "NULL"], ["1", "a"], ["1", "a"], ["NULL", "c"], ["NULL", "c"]]
#guard runQ (q [k1 true true] none 0) =
  some [["2", "NULL"], ["NULL", "c"], ["NULL", "c"], ["1", "a"], ["1", "a"]]
-- `LIMIT` and `OFFSET`
#guard runQ (q [k0 false false] (some 2) 1) = some [["1", "a"], ["2", "NULL"]]
#guard runQ (q [k0 false false] (some 0) 0) = some []
#guard runQ (q [k0 false false] none 10) = some []
-- the output columns are selected after sorting, so a query can sort by a dropped column
#guard runQ { q [k1 false false] none 0 with output := .cons .here .nil } =
  some [["1"], ["1"], ["NULL"], ["NULL"], ["2"]]

-- Parameterized queries (`params := [.int, .text]`): `$1` and `$2` live in the outermost row frame
def qParam : Query P [.int, .text] [.int, .text] where
  full := IT
  plan := .filter (.scan tT)
    (.or (.eq (.var (.here .here)) (.var (.there (.here .here))))
         (.eq (.var (.here (.there .here))) (.var (.there (.here (.there .here))))))
  order := [k0 false false, k1 false false]
  fetch := none
  offset := 0
  output := .cons .here (.cons (.there .here) .nil)

#guard runQP qParam (.cons (vi 1) (.cons (vt "c") .nil)) =
  some [["1", "a"], ["1", "a"], ["NULL", "c"], ["NULL", "c"]]
#guard runQP qParam (.cons (vi 2) (.cons none .nil)) =
  some [["2", "NULL"]]
#guard runQP qParam (.cons none (.cons none .nil)) = some []

/-! ## Static analyses

Each analysis answers `true` on a matching case and `false` on a near miss. Where
it answers `true`, the claim is also checked against `exec`; where it answers
`false` although the property holds, the test says so, since that is the
analysis's documented ceiling rather than a bug. -/

/-- Compare rendered bags up to row order by sorting rendered rows lexicographically. -/
def runBag {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (run p).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

def scanT : Plan P [] IT := .scan tT

def col0 : Col IT .int := .here
def col1 : Col IT .text := .there .here

/-- Rows whose column 0 is `NULL`, with and without a `NULL` in column 1. -/
def nullCol0Rows : List (Row P IT) := [r2 none (vt "a"), r2 none none]

/-! ### `Expr.errorFree` -/

#guard (Expr.eq (c0 : Expr P [.row IT] .int) (int 1)).errorFree = true
#guard (Expr.and (Expr.isNull (c1 : Expr P [.row IT] .text))
  (call2 (.lt .int) c0 (int 5))).errorFree = true
#guard (call2 .concat (c1 : Expr P [.row IT] .text) (txt "!")).errorFree = true
#guard (boomB (Γ := [.row IT])).errorFree = false
#guard (call2 .add (c0 : Expr P [.row IT] .int) (int 1)).errorFree = false
#guard (Expr.ite (bool true) (c0 : Expr P [.row IT] .int) boom).errorFree = false

/-! ### `Plan.errorFree` -/

#guard (Plan.filter scanT (.eq c0 (int 1))).errorFree = true
#guard (Plan.project scanT (.cons (call2 .concat c1 (txt "!")) .nil)).errorFree = true
#guard (Plan.distinct (selfJoin (.eq key0 key2))).errorFree = true
#guard (Plan.setOp .union false scanT (.values (.cons (.cons (int 1) (.cons (null .text) .nil)) .nil))).errorFree
  = true
#guard (Plan.values (.nil : Rows P [] IT)).errorFree = true
-- An error-free plan does not fail, here on `NULL`s and duplicates.
#guard (run (.distinct (selfJoin (.eq key0 key2)))).isSome
-- Near misses: one expression that can fail, in any operator.
#guard (Plan.filter scanT (.eq (call2 .div (int 1) (call2 .sub c0 (int 2))) (int 1))).errorFree = false
#guard run (.filter scanT (.eq (call2 .div (int 1) (call2 .sub c0 (int 2))) (int 1))) = none
#guard (Plan.project scanT (.cons (call2 .add c0 (int 1)) .nil)).errorFree = false
#guard (selfJoin boomB).errorFree = false
#guard (.distinct (.values (.cons (.cons boom .nil) .nil)) : Plan P [] [.int]).errorFree = false
#guard (Plan.setOp .union true scanT (.filter scanT boomB)).errorFree = false
-- Ceiling: a failing predicate over an empty input cannot fail, but the analysis
-- looks at expressions only, not at the rows that reach them.
#guard (.filter (.scan tE) boomB : Plan P [] IT).errorFree = false
#guard run (.filter (.scan tE) boomB) = some []

/-! ### `Expr.nullRejects` -/

/-- Whether `e` is in fact not `TRUE` on the rows whose column 0 is `NULL`. -/
def notTrueOnNullCol0 (e : Expr P [.row IT] .bool) : Bool :=
  nullCol0Rows.all fun r =>
    match execE ({} : Postgres.Env) db (.row r .nil) e with
    | .ok (some true) => false
    | _ => true

-- Comparisons and strict functions are `NULL` on a `NULL` operand.
#guard (Expr.eq (c0 : Expr P [.row IT] .int) (int 1)).nullRejects col0 = true
#guard (call2 (.lt .int) (c0 : Expr P [.row IT] .int) (int 5)).nullRejects col0 = true
#guard (Expr.not (.isNull (c0 : Expr P [.row IT] .int))).nullRejects col0 = true
-- `AND` rejects if one side does; `OR` needs both.
#guard (Expr.and (.isNull c1) (.eq (c0 : Expr P [.row IT] .int) (int 1))).nullRejects col0 = true
#guard (Expr.or (.eq (c0 : Expr P [.row IT] .int) (int 1)) (call2 (.lt .int) c0 (int 5))).nullRejects col0
  = true
#guard (Expr.ite (.isNull (c0 : Expr P [.row IT] .int)) (null .bool) (bool true)).nullRejects col0 = true
-- A row that fails is not `TRUE` either: `1 / x = 1` fails at `x = 0` and rejects a `NULL` `x`.
#guard (Expr.eq (call2 .div (int 1) (c0 : Expr P [.row IT] .int)) (int 1)).nullRejects col0 = true
#guard notTrueOnNullCol0 (.eq c0 (int 1))
#guard notTrueOnNullCol0 (.not (.isNull c0))
#guard notTrueOnNullCol0 (.and (.isNull c1) (.eq c0 (int 1)))
#guard notTrueOnNullCol0 (.or (.eq c0 (int 1)) (call2 (.lt .int) c0 (int 5)))
#guard notTrueOnNullCol0 (.ite (.isNull c0) (null .bool) (bool true))
#guard notTrueOnNullCol0 (.eq (call2 .div (int 1) c0) (int 1))
-- A predicate that is `NULL` on every row rejects every column; one that is `TRUE` rejects none.
#guard (null .bool : Expr P [.row IT] .bool).nullRejects col0 = true
#guard (bool true : Expr P [.row IT] .bool).nullRejects col0 = false
-- Near misses: the predicate is `TRUE` on a row whose column 0 is `NULL`.
#guard (Expr.eq (c0 : Expr P [.row IT] .int) (int 1)).nullRejects col1 = false
#guard (Expr.isNull (c0 : Expr P [.row IT] .int)).nullRejects col0 = false
#guard notTrueOnNullCol0 (.isNull c0) = false
#guard (Expr.or (.eq (c0 : Expr P [.row IT] .int) (int 1)) (.isNull c1)).nullRejects col0 = false
#guard notTrueOnNullCol0 (.or (.eq c0 (int 1)) (.isNull c1)) = false
#guard (Expr.coalesce (.eq (c0 : Expr P [.row IT] .int) (int 1)) (bool true)).nullRejects col0 = false
#guard notTrueOnNullCol0 (.coalesce (.eq c0 (int 1)) (bool true)) = false
#guard (Expr.notDistinct (c0 : Expr P [.row IT] .int) (null .int)).nullRejects col0 = false
#guard notTrueOnNullCol0 (.notDistinct c0 (null .int)) = false
-- Ceilings: these are never `TRUE` on such a row, but a literal is read as non-`NULL` only, and
-- an expression that always fails is not known to.
#guard (Expr.ite (.isNull (c0 : Expr P [.row IT] .int)) (bool false) (bool true)).nullRejects col0 = false
#guard notTrueOnNullCol0 (.ite (.isNull c0) (bool false) (bool true))
#guard (boomB (Γ := [.row IT])).nullRejects col0 = false
#guard notTrueOnNullCol0 boomB

/-! ### `Plan.notNull` -/

def colFlags : {s : Schema P} → ColSet s → List Bool
  | [], .nil => []
  | _ :: _, .cons b bs => b :: colFlags bs

/-- The answer of `Plan.notNull` for each column, in order. -/
def notNulls {s : Schema P} (p : Plan P [] s) : List Bool := colFlags p.notNullCols

/-- Whether `exec` returns no `NULL` in any column that `Plan.notNull` answers `true` for. -/
def notNullsHold {s : Schema P} (p : Plan P [] s) : Bool :=
  match run p with
  | none => true
  | some rows => rows.all fun row => (row.zip (notNulls p)).all fun (v, flag) => !flag || v != "NULL"

/-- `t` without the rows whose column 0 is `NULL`. -/
def scanT0 : Plan P [] IT := .filter scanT (.not (.isNull c0))

-- `scan`: Core has no `NOT NULL` constraints, and `t` has `NULL`s in both columns.
#guard notNulls scanT = [false, false]
-- `filter`: the columns its predicate rejects `NULL`s of.
#guard notNulls scanT0 = [true, false]
#guard run scanT0 = some [["1", "a"], ["2", "NULL"], ["1", "a"]]
#guard scanT0.notNull col0 = true
#guard scanT0.notNull col1 = false
#guard notNulls (.filter scanT (.and (.eq c0 (int 1)) (.not (.isNull c1)))) = [true, true]
#guard notNulls (.filter scanT0 (.not (.isNull c1))) = [true, true]
#guard notNulls (.filter scanT (.isNull c0)) = [false, false]
#guard notNulls (.filter scanT (.or (.eq c0 (int 1)) (.isNull c1))) = [false, false]
-- `project`: literals, `IS NULL`, `COALESCE` with a non-`NULL` default, and non-`NULL` input columns.
#guard notNulls (.project scanT
    (.cons (int 7) (.cons c0 (.cons (.coalesce c0 (int 0)) (.cons (.isNull c1) .nil))))) =
  [true, false, true, true]
#guard notNulls (.project scanT0 (.cons c1 (.cons c0 (.cons (.eq c0 (int 1)) .nil)))) =
  [false, true, true]
#guard run (.project scanT0 (.cons c1 (.cons c0 (.cons (.eq c0 (int 1)) .nil)))) =
  some [["a", "1", "true"], ["NULL", "2", "false"], ["a", "1", "true"]]
-- Ceiling: `x + 1` is not `NULL` when `x` is not, but a function is only known to be strict.
#guard notNulls (.project scanT0 (.cons (call2 .add c0 (int 1)) .nil)) = [false]
-- `values`: a column is non-`NULL` if it is in every row, so in all of no rows.
#guard notNulls (.values (.cons (.cons (int 1) (.cons (txt "a") .nil))
    (.cons (.cons (int 2) (.cons (null .text) .nil)) .nil))) = [true, false]
#guard notNulls (.values (.nil : Rows P [] IT)) = [true, true]
#guard notNulls (.values (.cons (.cons boom .nil) .nil)) = [false]
-- `distinct` keeps its input's columns.
#guard notNulls (.distinct scanT0) = [true, false]
-- `join`: each side's columns, and the columns the condition rejects `NULL`s of.
#guard notNulls (selfJoin (.eq key0 key2)) = [true, false, true, false]
#guard notNulls (selfJoin (bool true)) = [false, false, false, false]
#guard notNulls (.join .inner scanT0 scanT (bool true)) = [true, false, false, false]
#guard notNulls (.join .inner scanT scanT0 (bool true)) = [false, false, true, false]
#guard notNulls (.join .inner (.scan tE) scanT0 boomB) = [false, false, true, false]
-- `union`: non-`NULL` on both sides, in either form.
#guard notNulls (.setOp .union true scanT0 (.filter scanT (.eq c0 (int 1)))) = [true, false]
#guard notNulls (.setOp .union false scanT0 scanT0) = [true, false]
#guard notNulls (.setOp .union true scanT0 scanT) = [false, false]
#guard notNulls (.setOp .union true scanT0 (.scan tE)) = [false, false]
-- `left` and `full` outer joins: padded side loses `notNull`; `left` keeps the left side's `notNull`
#guard notNulls (.join .left scanT0 scanT0 (.eq key0 key2)) = [true, false, false, false]
#guard notNulls (.join .full scanT0 scanT0 (.eq key0 key2)) = [false, false, false, false]
-- `intersect` (either side's `notNull`), `except` (left side's `notNull`), `limit` (preserves `notNull`)
#guard notNulls (.setOp .intersect true scanT0 scanT) = [true, false]
#guard notNulls (.setOp .intersect false scanT scanT0) = [true, false]
#guard notNulls (.setOp .except true scanT0 scanT) = [true, false]
#guard notNulls (.setOp .except false scanT scanT0) = [false, false]
#guard notNulls (.limit scanT0 [⟨.int, .here, false, false⟩] (some 1) 0) = [true, false]
-- `Plan.errorFree` on M2.2 constructors
#guard (Plan.join .left scanT scanT (.eq key0 key2)).errorFree = true
#guard (Plan.join .full scanT scanT boomB).errorFree = false
#guard (Plan.setOp .intersect false scanT scanT).errorFree = true
#guard (Plan.setOp .except true scanT (.filter scanT boomB)).errorFree = false
#guard (Plan.limit scanT [⟨.int, .here, false, false⟩] (some 2) 1).errorFree = true
#guard (Plan.limit (.filter scanT boomB) [] (some 0) 0).errorFree = false
-- Every `true` above holds of what `exec` returns.
#guard notNullsHold scanT0
#guard notNullsHold (.filter scanT (.and (.eq c0 (int 1)) (.not (.isNull c1))))
#guard notNullsHold (.project scanT
  (.cons (int 7) (.cons c0 (.cons (.coalesce c0 (int 0)) (.cons (.isNull c1) .nil)))))
#guard notNullsHold (.project scanT0 (.cons c1 (.cons c0 (.cons (.eq c0 (int 1)) .nil))))
#guard notNullsHold (.distinct scanT0)
#guard notNullsHold (selfJoin (.eq key0 key2))
#guard notNullsHold (.join .inner scanT scanT0 (bool true))
#guard notNullsHold (.setOp .union true scanT0 (.filter scanT (.eq c0 (int 1))))
-- The check is not vacuous: it fails for a column that does hold a `NULL`.
#guard (run scanT).map (·.all fun row => (row.zip [true, false]).all fun (v, flag) => !flag || v != "NULL")
  = some false

/-! ### `Expr.respectsKeys`

`Postgres` keys are the values themselves, so every Core `Postgres` expression
respects them. The near misses need keys that are not injective. -/

#guard (Expr.and (.eq (c0 : Expr P [.row IT] .int) (int 1)) (call2 (.lt .text) c1 (txt "b"))).respectsKeys
  = true

/-- `Postgres` with text grouped without regard to case, while `=` and `<` stay
exact: at text, grouping keys are not injective and `=` is not key equality. -/
def CI : Dialect := { Postgres with
  gkey := fun (t : Postgres.Ty) (v : Postgres.Val t) =>
    (match t, v with
      | .text, v => String.toLower v
      | .int, v => v
      | .bool, v => v
      | .int2, v => v
      | .int4, v => v
      | .float4, v => Postgres.float4OrderKey v
      | .real, v => Postgres.realOrderKey v
      | .bpchar, v => Postgres.stripTrailingSpaces v
      | .numeric, v => Postgres.Numeric.normalize v
      | .date, v => v
      | .time, v => v
      | .timestamp, v => v
      | .timestamptz, v => v
      | .interval, v => Postgres.intervalKey v : Postgres.GKey t)
  eqIsKeyEq := fun (t : Postgres.Ty) => t != .text
  keyIsId := fun (t : Postgres.Ty) =>
    t != .text && t != .float4 && t != .real && t != .bpchar && t != .numeric && t != .interval }

abbrev ITci : Schema CI := [Postgres.Ty.int, Postgres.Ty.text]

/-- An expression of `CI` over one `(int, text)` row. -/
abbrev ECI (t : Postgres.Ty) := Expr CI [.row ITci] t

def ciInt : ECI .int := .var (.here .here)
def ciText : ECI .text := .var (.here (.there .here))
def ciLit (s : String) : ECI .text := .lit (some s)
def ciOne : ECI .int := .lit (vi 1)
def ciLt {t : Postgres.Ty} (x y : ECI t) : ECI .bool := .call (Postgres.Op.lt t) (.cons x (.cons y .nil))
def ciConcat (x y : ECI .text) : ECI .text := .call Postgres.Op.concat (.cons x (.cons y .nil))

/-- Two rows of `CI` that are key-equal and differ in case. -/
def ciLower : Row CI ITci := .cons (vi 1) (.cons (vt "a") .nil)
def ciUpper : Row CI ITci := .cons (vi 1) (.cons (vt "A") .nil)
#guard Row.keyEq ciLower ciUpper
#guard ciLower != ciUpper

/-- Whether `e` in fact gives key-equal results on the two key-equal rows. -/
def keyEqualOnCase {t : Postgres.Ty} (e : ECI t) : Bool :=
  match execE ({} : Postgres.Env) ⟨fun _ => []⟩ (.row ciLower .nil) e,
      execE ({} : Postgres.Env) ⟨fun _ => []⟩ (.row ciUpper .nil) e with
  | .ok x, .ok y => Row.keyEqVal (D := CI) t x y
  | .error _, .error _ => true
  | _, _ => false

-- A column, `IS NULL`, `IS NOT DISTINCT FROM` and `COALESCE` respect any keys.
#guard ciText.respectsKeys = true
#guard (Expr.isNull ciText).respectsKeys = true
#guard (Expr.notDistinct ciText (ciLit "a")).respectsKeys = true
#guard (Expr.coalesce ciText (ciLit "b")).respectsKeys = true
-- `=` where it is key equality, and functions of arguments with injective keys.
#guard (Expr.and (.eq ciInt ciOne) (ciLt ciInt ciOne)).respectsKeys = true
#guard keyEqualOnCase ciText
#guard keyEqualOnCase (.isNull ciText)
#guard keyEqualOnCase (.notDistinct ciText (ciLit "a"))
#guard keyEqualOnCase (.coalesce ciText (ciLit "b"))
#guard keyEqualOnCase (.and (.eq ciInt ciOne) (ciLt ciInt ciOne))
-- A `NULL` operand and a failing function respect keys too: both rows give `FALSE`, both fail.
#guard (Expr.notDistinct ciText (.lit none)).respectsKeys = true
#guard keyEqualOnCase (.notDistinct ciText (.lit none))
def ciDivZero : ECI .int := .call Postgres.Op.div (.cons ciInt (.cons (.lit (vi 0)) .nil))
#guard ciDivZero.respectsKeys = true
#guard keyEqualOnCase ciDivZero
#guard execE ({} : Postgres.Env) ⟨fun _ => []⟩ (.row ciLower .nil) ciDivZero matches .error _
-- Near misses: exact `=` and `<` tell `'a'` from `'A'`, which have one key.
#guard (Expr.eq ciText (ciLit "a")).respectsKeys = false
#guard keyEqualOnCase (.eq ciText (ciLit "a")) = false
#guard (ciLt ciText (ciLit "B")).respectsKeys = false
#guard keyEqualOnCase (ciLt ciText (ciLit "B")) = false
#guard (Expr.ite (.eq ciText (ciLit "a")) ciOne ciInt).respectsKeys = false
-- Ceiling: `||` keeps key equality here, but a function is only trusted on injective keys.
#guard (ciConcat ciText (ciLit "!")).respectsKeys = false
#guard keyEqualOnCase (ciConcat ciText (ciLit "!"))
-- `AND`, `OR`, `NOT` and `CASE` need Boolean keys to be injective: with no key declared
-- injective, only `=` at a key-equality type and the constructors above remain.
def noId : Dialect := { Postgres with keyIsId := fun _ => false }
def noIdTrue : Expr noId [] Postgres.Ty.bool := .lit (vb true)
#guard (Expr.eq noIdTrue noIdTrue).respectsKeys = true
#guard (Expr.notDistinct noIdTrue noIdTrue).respectsKeys = true
#guard (Expr.not noIdTrue).respectsKeys = false
#guard (Expr.and noIdTrue noIdTrue).respectsKeys = false
#guard (Expr.ite noIdTrue noIdTrue noIdTrue).respectsKeys = false

/-! ### M2.3: `Plan.aggregate` (`exec`, `errorFree`, `notNullCols`, `deterministic`) -/

def aggCountStar {s : Schema P} : AggCall P s .int :=
  { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] }
def aggCount0 {s : Schema P} {t : Postgres.Ty} (c : Col s t) (dist : Bool := false)
    (flt : Option (Col s .bool) := none) : AggCall P s .int :=
  { args := [t], op := .count t, argCols := .cons c .nil, distinct := dist, filter := flt, order := [] }
def aggSum4 {s : Schema P} (c : Col s .int4) (dist : Bool := false) : AggCall P s .int :=
  { args := [.int4], op := .sum4, argCols := .cons c .nil, distinct := dist, filter := none, order := [] }
def aggAvg4 {s : Schema P} (c : Col s .int4) : AggCall P s .numeric :=
  { args := [.int4], op := .avg4, argCols := .cons c .nil, distinct := false, filter := none, order := [] }
def aggMin {s : Schema P} {t : Postgres.Ty} (c : Col s t) : AggCall P s t :=
  { args := [t], op := .min t, argCols := .cons c .nil, distinct := false, filter := none, order := [] }
def aggMax {s : Schema P} {t : Postgres.Ty} (c : Col s t) : AggCall P s t :=
  { args := [t], op := .max t, argCols := .cons c .nil, distinct := false, filter := none, order := [] }

-- Scalar aggregate on `t` (`(1,a), (2,NULL), (NULL,c), (1,a), (NULL,c)`):
-- COUNT(*) = 5, COUNT(col0) = 3, COUNT(DISTINCT col0) = 2, MIN(col0) = 1, MAX(col1) = c.
#guard run (.aggregate scanT .scalar
  (.cons aggCountStar (.cons (aggCount0 .here) (.cons (aggCount0 .here true)
    (.cons (aggMin .here) (.cons (aggMax (.there .here)) .nil))))))
  = some [["5", "3", "2", "1", "c"]]
-- Scalar aggregate on empty input: produces 1 row `[0, 0, NULL, NULL]`.
#guard run (.aggregate (.values (.nil : Rows P [] IT)) .scalar
  (.cons aggCountStar (.cons (aggCount0 .here) (.cons (aggMin .here) (.cons (aggMax (.there .here)) .nil)))))
  = some [["0", "0", "NULL", "NULL"]]
-- Grouped aggregate on `t` by col0: 3 groups (`1`, `2`, `NULL`).
#guard run (.aggregate scanT (.keys (.cons .here .nil))
  (.cons aggCountStar (.cons (aggCount0 (.there .here)) (.cons (aggMax (.there .here)) .nil))))
  = some [["1", "2", "2", "a"], ["2", "1", "0", "NULL"], ["NULL", "2", "2", "c"]]
-- Grouped aggregate on empty input: produces 0 rows.
#guard run (.aggregate (.values (.nil : Rows P [] IT)) (.keys (.cons .here .nil))
  (.cons aggCountStar .nil))
  = some []
-- `FILTER (WHERE ...)` keeps only rows where the filter column is `TRUE` (drops `FALSE` and `NULL`).
def aggFltPlan : Plan P [] [.int, .bool] :=
  .values (.cons (.cons (int 10) (.cons (bool true) .nil))
    (.cons (.cons (int 20) (.cons (bool false) .nil))
      (.cons (.cons (int 30) (.cons (.lit none) .nil)) .nil)))
#guard run (.aggregate aggFltPlan .scalar
  (.cons (aggCount0 .here false (some (.there .here)))
    (.cons (aggCount0 .here false none) .nil)))
  = some [["1", "3"]]
-- `SUM(int4)` and `AVG(int4)` with duplicates, `DISTINCT`, and `NULL`s.
def i4Plan : Plan P [] [.int4] :=
  .values (.cons (.cons (.lit (some (1 : Int32))) .nil)
    (.cons (.cons (.lit (some (1 : Int32))) .nil)
      (.cons (.cons (.lit (some (4 : Int32))) .nil)
        (.cons (.cons (.lit none) .nil) .nil))))
#guard run (.aggregate i4Plan .scalar
  (.cons (aggSum4 .here false) (.cons (aggSum4 .here true) (.cons (aggAvg4 .here) .nil))))
  = some [["6", "5", "2.0000000000000000"]]
-- `SUM(int8)` stays exact as `numeric` past `2^53` and `INT64_MAX`.
def bigInt8Plan : Plan P [] [.int] :=
  .values (.cons (.cons (.lit (some (9223372036854775807 : Int64))) .nil)
    (.cons (.cons (.lit (some (1 : Int64))) .nil) .nil))
#guard run (.aggregate bigInt8Plan .scalar
  (.cons { args := [.int], op := .sum8, argCols := .cons .here .nil,
           distinct := false, filter := none, order := [] }
    (.cons { args := [.int], op := .avg8, argCols := .cons .here .nil,
             distinct := false, filter := none, order := [] } .nil)))
  = some [["9223372036854775808", "4611686018427387904"]]
-- `SUM(real)` overflow propagates `.error ()`.
def bigRealPlan : Plan P [] [.real] :=
  .values (.cons (.cons (.lit (some (1.0e308 : Float))) .nil)
    (.cons (.cons (.lit (some (1.0e308 : Float))) .nil) .nil))
#guard run (.aggregate bigRealPlan .scalar
  (.cons { args := [.real], op := .sumR, argCols := .cons .here .nil,
           distinct := false, filter := none, order := [] } .nil))
  = none
-- Erroring input plan propagates `.error ()` even on scalar `COUNT(*)`.
#guard run (.aggregate (.filter scanT boomB) .scalar (.cons aggCountStar .nil)) = none
-- Static analyses on `Plan.aggregate`: `errorFree`, `notNullCols`, `deterministic`.
#guard (Plan.aggregate scanT .scalar (.cons aggCountStar (.cons (aggMin .here) .nil))).errorFree = true
#guard (Plan.aggregate i4Plan .scalar (.cons (aggSum4 .here) .nil)).errorFree = false
#guard notNulls (.aggregate scanT0 (.keys (.cons .here .nil)) (.cons aggCountStar .nil)) = [true, false]
#guard notNulls (.aggregate scanT0 .scalar (.cons aggCountStar .nil)) = [false]
#guard (Plan.aggregate scanT (.keys (.cons .here .nil)) (.cons aggCountStar (.cons (aggMin .here) .nil))).deterministic = true
-- Non-injective `.real` grouping key or `SUM(real)` makes `Plan.deterministic` return `false`.
#guard (Plan.aggregate bigRealPlan (.keys (.cons .here .nil)) (.cons aggCountStar .nil)).deterministic = false
#guard (Plan.aggregate bigRealPlan .scalar
  (.cons { args := [.real], op := .sumR, argCols := .cons .here .nil,
           distinct := false, filter := none, order := [] } .nil)).deterministic = false
#guard (Plan.aggregate bigRealPlan .scalar (.cons (aggMin .here) .nil)).deterministic = false
#guard (Plan.aggregate bigRealPlan .scalar (.cons (aggCount0 .here true) .nil)).deterministic = false
#guard (Plan.aggregate bigRealPlan .scalar (.cons (aggCount0 .here false) .nil)).deterministic = true

-- The other analyses read the same flags: at a type where `=` is not key equality it may fail
-- or be `NULL` as far as the dialect promises.
#guard (Expr.eq ciText (ciLit "a")).errorFree = false
#guard (Expr.eq ciInt ciOne).errorFree = true
#guard (Expr.eq (ciLit "a") (ciLit "b")).notNull (fun _ => false) = false
#guard (Expr.eq ciOne ciOne).notNull (fun _ => false) = true

/-! ### M2.4: `Constraint`, `notNullWith`, `atMostOneRow`, `uniqueKeys`, `funcDeps` -/

def cNotNull0 : List (Constraint P) := [.notNull tT .here]
def cPk0 : List (Constraint P) := [.primaryKey tT (.cons .here .nil)]
def cUnique0NullsDist : List (Constraint P) := [.unique tT (.cons .here .nil) false]
def cUnique0NullsNotDist : List (Constraint P) := [.unique tT (.cons .here .nil) true]
def cUnique0AndNotNull : List (Constraint P) :=
  [.unique tT (.cons .here .nil) false, .notNull tT .here]
def cEmptyKey : List (Constraint P) := [.unique tT .nil false]

def cols0 : Cols IT [.int] := .cons .here .nil
def cols1 : Cols IT [.text] := .cons (.there .here) .nil
def cols01 : Cols IT IT := Cols.id IT

-- `notNullWith`: picks up `notNull` and `primaryKey` constraints on base tables
#guard colFlags (scanT.notNullColsWith []) = [false, false]
#guard colFlags (scanT.notNullColsWith cNotNull0) = [true, false]
#guard colFlags (scanT.notNullColsWith cPk0) = [true, false]
#guard colFlags (scanT.notNullColsWith cUnique0NullsDist) = [false, false]
#guard scanT.notNullWith cPk0 col0 = true
#guard scanT.notNullWith cPk0 col1 = false
#guard colFlags ((Plan.join .left scanT scanT (.eq key0 key2)).notNullColsWith cPk0) =
  [true, false, false, false]
#guard colFlags ((Plan.setOp .intersect true scanT (.scan tE)).notNullColsWith cPk0) =
  [true, false]

-- `atMostOneRow`
#guard scanT.atMostOneRow [] = false
#guard scanT.atMostOneRow cPk0 = false
#guard scanT.atMostOneRow cEmptyKey = true
#guard (Plan.values (.nil : Rows P [] IT)).atMostOneRow [] = true
#guard (Plan.values (.cons (.cons (int 1) .nil) .nil) : Plan P [] [.int]).atMostOneRow [] = true
#guard (Plan.values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) .nil)) : Plan P [] [.int]).atMostOneRow [] = false
#guard (Plan.limit scanT [] (some 1) 0).atMostOneRow [] = true
#guard (Plan.limit scanT [] (some 0) 0).atMostOneRow [] = true
#guard (Plan.limit scanT [] (some 2) 0).atMostOneRow [] = false
#guard (Plan.aggregate scanT .scalar (.cons aggCountStar .nil)).atMostOneRow [] = true
#guard (Plan.aggregate scanT (.keys cols0) (.cons aggCountStar .nil)).atMostOneRow [] = false
#guard (Plan.aggregate (Plan.limit scanT [] (some 1) 0) (.keys cols0) (.cons aggCountStar .nil)).atMostOneRow [] = true
#guard (Plan.setOp .intersect true scanT (Plan.limit scanT [] (some 1) 0)).atMostOneRow [] = true
#guard (Plan.setOp .except true (Plan.limit scanT [] (some 1) 0) scanT).atMostOneRow [] = true
#guard (Plan.setOp .union true (.values .nil) (Plan.limit scanT [] (some 1) 0)).atMostOneRow [] = true
#guard (Plan.join .left (Plan.limit scanT [] (some 1) 0) (Plan.limit scanT [] (some 1) 0) (bool true)).atMostOneRow [] = true
#guard (Plan.join .full (Plan.limit scanT [] (some 1) 0) (Plan.limit scanT [] (some 1) 0) (bool true)).atMostOneRow [] = false

-- `uniqueKeys`: primary key, NULLS NOT DISTINCT, NULLS DISTINCT + NOT NULL, superkeys, operators
#guard scanT.uniqueKeys [] cols0 = false
#guard scanT.uniqueKeys cPk0 cols0 = true
#guard scanT.uniqueKeys cPk0 cols01 = true
#guard scanT.uniqueKeys cPk0 cols1 = false
-- NULLS DISTINCT without NOT NULL is NOT a unique key (two NULLs may coexist in the table!)
#guard scanT.uniqueKeys cUnique0NullsDist cols0 = false
-- NULLS NOT DISTINCT IS a unique key even without NOT NULL
#guard scanT.uniqueKeys cUnique0NullsNotDist cols0 = true
-- NULLS DISTINCT + NOT NULL IS a unique key
#guard scanT.uniqueKeys cUnique0AndNotNull cols0 = true
-- Operators preserving/creating uniqueness
#guard (Plan.distinct scanT).uniqueKeys [] cols01 = true
#guard (Plan.distinct scanT).uniqueKeys [] cols0 = false
#guard (Plan.distinct scanT).uniqueKeys cPk0 cols0 = true
#guard (Plan.setOp .union false scanT scanT).uniqueKeys [] cols01 = true
#guard (Plan.setOp .union true scanT scanT).uniqueKeys cPk0 cols0 = false
#guard (Plan.setOp .intersect true scanT scanT).uniqueKeys cPk0 cols0 = true
#guard (Plan.setOp .except false scanT scanT).uniqueKeys [] cols01 = true
#guard (Plan.aggregate scanT (.keys cols0) (.cons aggCountStar .nil)).uniqueKeys [] (.cons .here .nil) = true
#guard (Plan.aggregate scanT (.keys cols0) (.cons aggCountStar .nil)).uniqueKeys [] (.cons (.there .here) .nil) = false
#guard (Plan.project scanT (.cons c1 (.cons c0 .nil))).uniqueKeys cPk0 (.cons (.there .here) .nil) = true
#guard (Plan.project scanT (.cons c1 (.cons c0 .nil))).uniqueKeys cPk0 (.cons .here .nil) = false
#guard (Plan.join .left scanT scanT (.eq key0 key2)).uniqueKeys cPk0
  (.cons .here (.cons (.there (.there .here)) .nil)) = true
-- Wave 6A-2: PK/FK equi-join propagates left uniqueness when right join key is unique,
-- and stays false when joining on a non-unique right column.
#guard (Plan.join .left scanT scanT (.eq key0 key2)).uniqueKeys cPk0 (.cons .here .nil) = true
#guard (Plan.join .inner scanT scanT (.eq key0 key2)).uniqueKeys cPk0 (.cons .here .nil) = true
#guard (Plan.join .inner scanT scanT (.eq key0 key2)).uniqueKeys cPk0 (.cons (.there (.there .here)) .nil) = true
#guard (Plan.join .left scanT scanT (.eq (.var (.here (.there .here))) (.var (.here (.there (.there (.there .here))))))).uniqueKeys cPk0 (.cons .here .nil) = false

-- `funcDeps`: reflexivity, key implication, constant projection, inner/left join propagation
#guard scanT.funcDeps [] cols0 cols0 = true
#guard scanT.funcDeps [] cols0 cols1 = false
#guard scanT.funcDeps cPk0 cols0 cols1 = true
#guard (Plan.project scanT (.cons c0 (.cons (txt "const") .nil))).funcDeps [] (.cons .here .nil) (.cons (.there .here) .nil) = true
#guard (Plan.join .inner scanT scanT (.eq key0 key2)).funcDeps cPk0
  (.cons .here .nil) (.cons (.there .here) .nil) = true
#guard (Plan.join .left scanT scanT (.eq key0 key2)).funcDeps cPk0
  (.cons .here .nil) (.cons (.there .here) .nil) = true
#guard (Plan.join .left scanT scanT (.eq key0 key2)).funcDeps cPk0
  (.cons (.there (.there .here)) .nil) (.cons (.there (.there (.there .here))) .nil) = false

/-! ## Blank-padded text (`bpchar` / `CHAR(n)`, M5.1) -/

-- Trailing-space-insensitive equality and ordering
#guard runE (.eq (bpchar "a") (bpchar "a   ")) = some [["true"]]
#guard runE (.eq (bpchar "   ") (bpchar "")) = some [["true"]]
#guard runE (.eq (bpchar "a\t") (bpchar "a  ")) = some [["false"]]
#guard runE (.eq (bpchar "a ") (null .bpchar)) = some [["NULL"]]
#guard runE (call2 (.ne .bpchar) (bpchar "a") (bpchar "a  ")) = some [["false"]]
#guard runE (call2 (.lt .bpchar) (bpchar "a  ") (bpchar "b")) = some [["true"]]
#guard runE (call2 (.lt .bpchar) (bpchar "a  ") (bpchar "a")) = some [["false"]]
#guard runE (call2 (.le .bpchar) (bpchar "a  ") (bpchar "a")) = some [["true"]]
#guard runE (call2 (.gt .bpchar) (bpchar "b") (bpchar "a   ")) = some [["true"]]
#guard runE (call2 (.ge .bpchar) (bpchar "a") (bpchar "a  ")) = some [["true"]]
#guard runE (call2 (.lt .bpchar) (bpchar "a") (null .bpchar)) = some [["NULL"]]

-- Casts: `bpcharToText`, `textToBpchar`, `padBpchar`
#guard runE (.call .bpcharToText (.cons (bpchar "a   ") .nil)) = some [["a"]]
#guard runE (.call .bpcharToText (.cons (bpchar "a b  ") .nil)) = some [["a b"]]
#guard runE (.call .bpcharToText (.cons (bpchar "   ") .nil)) = some [[""]]
#guard runE (.call .bpcharToText (.cons (null .bpchar) .nil)) = some [["NULL"]]
#guard runE (.call .textToBpchar (.cons (txt "a ") .nil)) = some [["a "]]
#guard runE (.call .textToBpchar (.cons (null .text) .nil)) = some [["NULL"]]
#guard runE (.call (.padBpchar 5) (.cons (bpchar "ab") .nil)) = some [["ab   "]]
#guard runE (.call (.padBpchar 3) (.cons (bpchar "ab    ") .nil)) = some [["ab "]]
#guard runE (.call (.padBpchar 2) (.cons (bpchar "abc") .nil)) = none
#guard runE (.call (.padBpchar 2) (.cons (null .bpchar) .nil)) = some [["NULL"]]

-- `DISTINCT`, `GROUP BY`, and aggregates on `bpchar`
def bpcharPlan : Plan P [] [.bpchar] :=
  .values (.cons (.cons (bpchar "a") .nil)
    (.cons (.cons (bpchar "a  ") .nil)
    (.cons (.cons (bpchar "b ") .nil)
    (.cons (.cons (null .bpchar) .nil) .nil))))

#guard (run (.distinct bpcharPlan)).map List.length = some 3
#guard run (.aggregate bpcharPlan (.keys (.cons .here .nil))
  (.cons { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] } .nil))
  = some [["a", "2"], ["b ", "1"], ["NULL", "1"]]
#guard run (.aggregate bpcharPlan .scalar
  (.cons { args := [.bpchar], op := .count .bpchar, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.bpchar], op := .min .bpchar, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.bpchar], op := .max .bpchar, argCols := .cons .here .nil, distinct := false, filter := none, order := [] } .nil))))
  = some [["3", "a", "b "]]

-- Flags: non-injective `gkey`, `min`/`max` not perm-invariant or dup-insensitive, `padBpchar` fallible
#guard Postgres.keyIsId .bpchar = false
#guard Postgres.aggPermInvariant (.min .bpchar) = false
#guard Postgres.aggDupInsensitive (.min .bpchar) = false
#guard Postgres.aggPermInvariant (.max .bpchar) = false
#guard Postgres.aggDupInsensitive (.max .bpchar) = false
#guard Postgres.opErrorFree .bpcharToText = true
#guard Postgres.opErrorFree .textToBpchar = true
#guard Postgres.opErrorFree (.padBpchar 5) = false
#guard (Plan.distinct bpcharPlan).deterministic = false

/-! ## Exact decimals (`numeric` / `DECIMAL`, M5.2) -/

-- Scale preservation, trailing-zero-insensitive equality, and exact ordering
#guard runE (num 10 1) = some [["1.0"]]
#guard runE (num 100 2) = some [["1.00"]]
#guard runE (num (-5) 2) = some [["-0.05"]]
#guard runE (.eq (num 10 1) (num 100 2)) = some [["true"]]
#guard runE (.eq (num 0 0) (num 0 3)) = some [["true"]]
#guard runE (.eq (num (-150) 2) (num (-15) 1)) = some [["true"]]
#guard runE (.eq (num 10 1) (null .numeric)) = some [["NULL"]]
#guard runE (call2 (.ne .numeric) (num 10 1) (num 100 2)) = some [["false"]]
#guard runE (call2 (.lt .numeric) (num 15 1) (num 151 2)) = some [["true"]]
#guard runE (call2 (.le .numeric) (num 10 1) (num 100 2)) = some [["true"]]
#guard runE (call2 (.gt .numeric) (num 2 0) (num 199 2)) = some [["true"]]
#guard runE (call2 (.ge .numeric) (num 100 2) (num 10 1)) = some [["true"]]
#guard runE (call2 (.lt .numeric) (num 1 0) (null .numeric)) = some [["NULL"]]

-- Exact arithmetic (`+`, `-`, `*`, `/`, `%`), scale rules, and division by zero
#guard runE (.call .posN (.cons (num 150 2) .nil)) = some [["1.50"]]
#guard runE (.call .negN (.cons (num 150 2) .nil)) = some [["-1.50"]]
#guard runE (call2 .addN (num 10 1) (num 25 2)) = some [["1.25"]]
#guard runE (call2 .subN (num 10 1) (num 25 2)) = some [["0.75"]]
#guard runE (call2 .mulN (num 12 1) (num 345 2)) = some [["4.140"]]
#guard runE (call2 .divN (num 1 0) (num 3 0)) = some [["0.33333333333333333333"]]
#guard runE (call2 .divN (num 2 0) (num 3 0)) = some [["0.66666666666666666667"]]
#guard runE (call2 .divN (num (-1) 0) (num 2 0)) = some [["-0.50000000000000000000"]]
#guard runE (call2 .divN (num 1 0) (num 0 2)) = none
#guard runE (call2 .divN (null .numeric) (num 0 0)) = some [["NULL"]]
#guard runE (call2 .modN (num (-75) 1) (num 20 1)) = some [["-1.5"]]
#guard runE (call2 .modN (num 75 1) (num 2 0)) = some [["1.5"]]
#guard runE (call2 .modN (num 1 0) (num 0 0)) = none
#guard runE (call2 .addN (num 1 0) (null .numeric)) = some [["NULL"]]

-- Casts: widening (`int4`/`int` → `numeric` → `real`) and checked narrowing (`numeric` → `int4`/`int`, `real` → `numeric`, `castNumeric`)
#guard runE (.call .int4ToNumeric (.cons (int4 (-42)) .nil)) = some [["-42"]]
#guard runE (.call .intToNumeric (.cons (int 10000000000) .nil)) = some [["10000000000"]]
#guard runE (.call .numericToReal (.cons (num 15 1) .nil)) = some [["1.500000"]]
#guard runE (.call .numericToInt4 (.cons (num 25 1) .nil)) = some [["3"]]
#guard runE (.call .numericToInt4 (.cons (num (-25) 1) .nil)) = some [["-3"]]
#guard runE (.call .numericToInt4 (.cons (num 24 1) .nil)) = some [["2"]]
#guard runE (.call .numericToInt4 (.cons (num 3000000000 0) .nil)) = none
#guard runE (.call .numericToInt (.cons (num 3000000000 0) .nil)) = some [["3000000000"]]
#guard runE (.call .realToNumeric (.cons (real 1.5) .nil)) = some [["1.5"]]
#guard runE (.call .realToNumeric (.cons (real (-0.0)) .nil)) = some [["0"]]
#guard runE (.call .realToNumeric (.cons (real posInf) .nil)) = some [["Infinity"]]
#guard runE (.call .realToNumeric (.cons (real (-posInf)) .nil)) = some [["-Infinity"]]
#guard runE (.call .realToNumeric (.cons (real nanVal) .nil)) = some [["NaN"]]
#guard Postgres.opErrorFree .realToNumeric = true
#guard runE (.call (.castNumeric 5 2) (.cons (num 12345 3) .nil)) = some [["12.35"]]
#guard runE (.call (.castNumeric 4 2) (.cons (num 12345 2) .nil)) = none

-- `DISTINCT`, `GROUP BY`, and aggregates (`sumN`, `avgN`, `count`, `min`, `max`) on `numeric`
def numPlan : Plan P [] [.numeric] :=
  .values (.cons (.cons (num 10 1) .nil)
    (.cons (.cons (num 100 2) .nil)
    (.cons (.cons (num 25 1) .nil)
    (.cons (.cons (null .numeric) .nil) .nil))))

#guard (run (.distinct numPlan)).map List.length = some 3
#guard run (.aggregate numPlan (.keys (.cons .here .nil))
  (.cons { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] } .nil))
  = some [["1.0", "2"], ["2.5", "1"], ["NULL", "1"]]
#guard run (.aggregate numPlan .scalar
  (.cons { args := [.numeric], op := .count .numeric, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.numeric], op := .sumN, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.numeric], op := .avgN, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.numeric], op := .min .numeric, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.numeric], op := .max .numeric, argCols := .cons .here .nil, distinct := false, filter := none, order := [] } .nil))))))
  = some [["3", "4.50", "1.5000000000000000", "1.0", "2.5"]]
-- Empty `sumN` / `avgN` yield `NULL`
#guard run (.aggregate (.values (.nil : Rows P [] [.numeric])) .scalar
  (.cons { args := [.numeric], op := .sumN, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
  (.cons { args := [.numeric], op := .avgN, argCols := .cons .here .nil, distinct := false, filter := none, order := [] } .nil)))
  = some [["NULL", "NULL"]]

-- Flags: non-injective `gkey`, `sumN`/`avgN` perm-invariant and fallible (PG NUMERIC bounds), `min`/`max` not perm-invariant
#guard Postgres.keyIsId .numeric = false
#guard Postgres.aggPermInvariant .sumN = true
#guard Postgres.aggPermInvariant .avgN = true
#guard Postgres.aggErrorFree .sumN = false
#guard Postgres.aggErrorFree .avgN = false
#guard Postgres.aggPermInvariant (.min .numeric) = false
#guard Postgres.aggDupInsensitive (.min .numeric) = false
#guard Postgres.opErrorFree .posN = true
#guard Postgres.opErrorFree .negN = true
#guard Postgres.opErrorFree .absN = true
#guard Postgres.opErrorFree .addN = false
#guard Postgres.opErrorFree .subN = false
#guard Postgres.opErrorFree .mulN = false
#guard Postgres.opErrorFree .divN = false
#guard Postgres.opErrorFree .int4ToNumeric = true
#guard Postgres.opErrorFree .intToNumeric = true
#guard Postgres.opErrorFree .numericToReal = false
#guard Postgres.opErrorFree .numericToInt4 = false
#guard (Plan.distinct numPlan).deterministic = false

/-! ### M5.3: `DATE`, `TIMESTAMP`, `INTERVAL`, and `EXTRACT` (`Postgres`) -/

def dt {Γ : Ctx P} (y : Int) (m d : Nat) : Expr P Γ .date := .lit (vdate y m d)
def tsLit {Γ : Ctx P} (us : Int) : Expr P Γ .timestamp := .lit (vts us)
def ivLit {Γ : Ctx P} (m d u : Int) : Expr P Γ .interval := .lit (viv m d u)

-- Calendar round-trip and epoch
#guard daysFromCivil 2000 1 1 = 0
#guard civilFromDays 0 = (2000, 1, 1)
#guard formatDate (daysFromCivil 1998 12 1) = "1998-12-01"
#guard formatDate (daysFromCivil 2024 2 29) = "2024-02-29"
#guard formatDate (daysFromCivil 1970 1 1) = "1970-01-01"

-- `date ± interval`: leap-year clamping, TPC-H Q1 (`1998-12-01 - 90 days`), Q12 (`1994-01-01 + 1 year`)
#guard runE (call2 .dateAddInterval (dt 2024 1 31) (ivLit 1 0 0)) = some [["2024-02-29 00:00:00"]]
#guard runE (call2 .dateAddInterval (dt 2023 1 31) (ivLit 1 0 0)) = some [["2023-02-28 00:00:00"]]
#guard runE (call2 .dateSubInterval (dt 1998 12 1) (ivLit 0 90 0)) = some [["1998-09-02 00:00:00"]]
#guard runE (call2 .dateAddInterval (dt 1994 1 1) (ivLit 12 0 0)) = some [["1995-01-01 00:00:00"]]
#guard runE (call2 .dateAddInterval (dt 2024 1 1) (null .interval)) = some [["NULL"]]
#guard runE (call2 .dateSubInterval (null .date) (ivLit 0 1 0)) = some [["NULL"]]

-- `date ± int4` and `date - date`
#guard runE (call2 .dateAddInt4 (dt 2024 2 28) (int4 1)) = some [["2024-02-29"]]
#guard runE (call2 .dateSubInt4 (dt 2024 3 1) (int4 1)) = some [["2024-02-29"]]
#guard runE (call2 .dateSubDate (dt 2024 3 1) (dt 2024 2 28)) = some [["2"]]
#guard runE (call2 .dateSubDate (dt 2024 1 1) (null .date)) = some [["NULL"]]

-- `date ↔ timestamp` casts and `date ≤ timestamp` implicit widening
#guard runE (.call .dateToTimestamp (.cons (dt 1998 9 2) .nil)) = some [["1998-09-02 00:00:00"]]
#guard runE (.call .timestampToDate (.cons (tsLit (daysFromCivil 1998 9 2 * usecPerDay + 3600000000)) .nil))
  = some [["1998-09-02"]]
#guard runE (call2 (.le .timestamp) (.call .dateToTimestamp (.cons (dt 1998 9 2) .nil))
  (call2 .dateSubInterval (dt 1998 12 1) (ivLit 0 90 0))) = some [["true"]]
#guard runE (call2 (.le .timestamp) (.call .dateToTimestamp (.cons (dt 1998 9 3) .nil))
  (call2 .dateSubInterval (dt 1998 12 1) (ivLit 0 90 0))) = some [["false"]]

-- `timestamp ± interval` and `interval` arithmetic
#guard runE (call2 .timestampAddInterval (tsLit (12 * usecPerHour + 500000)) (ivLit 0 1 (30 * usecPerMin)))
  = some [["2000-01-02 12:30:00.5"]]
#guard runE (call2 .timestampSubInterval (tsLit (12 * usecPerHour)) (ivLit 0 0 (13 * usecPerHour)))
  = some [["1999-12-31 23:00:00"]]
#guard runE (.call .negIntervalOp (.cons (ivLit 1 2 3) .nil)) = some [["-1m -2d -3us"]]
#guard runE (call2 .addInterval (ivLit 1 2 3) (ivLit 4 5 6)) = some [["5m 7d 9us"]]
#guard runE (call2 .subInterval (ivLit 5 7 9) (ivLit 1 2 3)) = some [["4m 5d 6us"]]

-- `EXTRACT` on `date` and `timestamp`
#guard runE (.call (.extractDate .year) (.cons (dt 1995 7 15) .nil)) = some [["1995"]]
#guard runE (.call (.extractDate .month) (.cons (dt 1995 7 15) .nil)) = some [["7"]]
#guard runE (.call (.extractDate .day) (.cons (dt 1995 7 15) .nil)) = some [["15"]]
#guard runE (.call (.extractDate .quarter) (.cons (dt 1995 7 15) .nil)) = some [["3"]]
#guard runE (.call (.extractDate .dow) (.cons (dt 2000 1 1) .nil)) = some [["6"]]
#guard runE (.call (.extractDate .dow) (.cons (dt 2000 1 2) .nil)) = some [["0"]]
#guard runE (.call (.extractDate .doy) (.cons (dt 2000 12 31) .nil)) = some [["366"]]
#guard runE (.call (.extractDate .year) (.cons (null .date) .nil)) = some [["NULL"]]
#guard runE (.call (.extractTimestamp .hour) (.cons (tsLit (14 * usecPerHour + 35 * usecPerMin + 42 * usecPerSec + 250000)) .nil))
  = some [["14"]]
#guard runE (.call (.extractTimestamp .minute) (.cons (tsLit (14 * usecPerHour + 35 * usecPerMin + 42 * usecPerSec + 250000)) .nil))
  = some [["35"]]
#guard runE (.call (.extractTimestamp .second) (.cons (tsLit (14 * usecPerHour + 35 * usecPerMin + 42 * usecPerSec + 250000)) .nil))
  = some [["42.250000"]]
#guard runE (.call (.extractTimestamp .second) (.cons (tsLit (14 * usecPerHour + 35 * usecPerMin + 42 * usecPerSec)) .nil))
  = some [["42.000000"]]

-- `interval` grouping: `1 day` and `24 hours` share a grouping key (`keyIsId .interval = false`)
def ivPlan : Plan P [] [.interval] :=
  .values (.cons (.cons (ivLit 0 1 0) .nil)
    (.cons (.cons (ivLit 0 0 usecPerDay) .nil)
    (.cons (.cons (ivLit 1 0 0) .nil)
    (.cons (.cons (null .interval) .nil) .nil))))

#guard runE (.eq (ivLit 0 1 0) (ivLit 0 0 usecPerDay)) = some [["true"]]
#guard (run (.distinct ivPlan)).map List.length = some 3
#guard run (.aggregate ivPlan (.keys (.cons .here .nil))
  (.cons { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] } .nil))
  = some [["0m 1d 0us", "2"], ["1m 0d 0us", "1"], ["NULL", "1"]]
#guard Postgres.keyIsId .date = true
#guard Postgres.keyIsId .timestamp = true
#guard Postgres.keyIsId .interval = false
#guard Postgres.opErrorFree .dateSubDate = false
#guard Postgres.opErrorFree .dateAddInterval = false
#guard Postgres.opErrorFree .timestampToDate = true
#guard Postgres.opErrorFree (.extractDate .year) = true
#guard (Plan.distinct ivPlan).deterministic = false

/-! ### M5.4: `LIKE` / `LIKE ... ESCAPE` and `SUBSTRING` (`Postgres`) -/

def call3 {Γ : Ctx P} {a b c r : Postgres.Ty} (f : Postgres.Op [a, b, c] r)
    (x : Expr P Γ a) (y : Expr P Γ b) (z : Expr P Γ c) : Expr P Γ r :=
  .call f (.cons x (.cons y (.cons z .nil)))

-- `LIKE`: `%`, `_`, literal match/mismatch, multiple `%` (TPC-H Q13), default backslash escape, errors, `NULL`s
#guard runE (call2 .like (txt "hello") (txt "hello")) = some [["true"]]
#guard runE (call2 .like (txt "hello") (txt "hell")) = some [["false"]]
#guard runE (call2 .like (txt "hello") (txt "h%o")) = some [["true"]]
#guard runE (call2 .like (txt "hello") (txt "h_llo")) = some [["true"]]
#guard runE (call2 .like (txt "hello") (txt "h_lo")) = some [["false"]]
#guard runE (call2 .like (txt "") (txt "%")) = some [["true"]]
#guard runE (call2 .like (txt "") (txt "_")) = some [["false"]]
#guard runE (call2 .like (txt "unusual special customer requests!") (txt "%special%requests%")) = some [["true"]]
#guard runE (call2 .like (txt "unusual requests special") (txt "%special%requests%")) = some [["false"]]
#guard runE (call2 .like (txt "a%b") (txt "a\\%b")) = some [["true"]]
#guard runE (call2 .like (txt "axxb") (txt "a\\%b")) = some [["false"]]
#guard runE (call2 .like (txt "a_b") (txt "a\\_b")) = some [["true"]]
#guard runE (call2 .like (txt "axb") (txt "a\\_b")) = some [["false"]]
#guard runE (call2 .like (txt "a\\b") (txt "a\\\\b")) = some [["true"]]
#guard runE (call2 .like (txt "a") (txt "a\\")) = some [["false"]]
#guard runE (call2 .like (txt "ab") (txt "a\\")) = none
#guard runE (call2 .like (null .text) (txt "%")) = some [["NULL"]]
#guard runE (call2 .like (txt "a") (null .text)) = some [["NULL"]]
#guard runE (call2 .like (null .text) (txt "a\\")) = some [["NULL"]]

-- `LIKE ... ESCAPE`: custom escape, empty escape (disables escaping), invalid multi-char escape, `NULL`s
#guard runE (call3 .likeEscape (txt "a%b") (txt "a!%b") (txt "!")) = some [["true"]]
#guard runE (call3 .likeEscape (txt "axb") (txt "a!%b") (txt "!")) = some [["false"]]
#guard runE (call3 .likeEscape (txt "a") (txt "a!") (txt "!")) = some [["false"]]
#guard runE (call3 .likeEscape (txt "ab") (txt "a!") (txt "!")) = none
#guard runE (call3 .likeEscape (txt "a\\b") (txt "a\\%") (txt "")) = some [["true"]]
#guard runE (call3 .likeEscape (txt "a\\") (txt "a\\") (txt "")) = some [["true"]]
#guard runE (call3 .likeEscape (txt "a") (txt "a") (txt "ab")) = none
#guard runE (call3 .likeEscape (txt "a") (txt "a") (null .text)) = some [["NULL"]]
#guard runE (call3 .likeEscape (null .text) (txt "a") (txt "ab")) = some [["NULL"]]

-- `SUBSTRING`: 1-based indexing (TPC-H Q22), non-positive `start` clamping, `len = 0`, negative `len` error,
-- out-of-bounds `start`/`len`, 2-arg `substringFrom`, `bpchar` promotion, and `NULL`s
#guard runE (call3 .substringFromFor (txt "13-555") (int4 1) (int4 2)) = some [["13"]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 0) (int4 2)) = some [["a"]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 (-1)) (int4 3)) = some [["a"]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 (-1)) (int4 2)) = some [[""]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 2) (int4 0)) = some [[""]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 2) (int4 10)) = some [["bc"]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 10) (int4 2)) = some [[""]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 1) (int4 (-1))) = none
#guard runE (call3 .substringFromFor (null .text) (int4 1) (int4 (-1))) = some [["NULL"]]
#guard runE (call3 .substringFromFor (txt "abc") (null .int4) (int4 2)) = some [["NULL"]]
#guard runE (call3 .substringFromFor (txt "abc") (int4 1) (null .int4)) = some [["NULL"]]
#guard runE (call2 .substringFrom (txt "abc") (int4 2)) = some [["bc"]]
#guard runE (call2 .substringFrom (txt "abc") (int4 0)) = some [["abc"]]
#guard runE (call2 .substringFrom (txt "abc") (int4 (-5))) = some [["abc"]]
#guard runE (call2 .substringFrom (txt "abc") (int4 10)) = some [[""]]
#guard runE (call2 .substringFrom (null .text) (int4 2)) = some [["NULL"]]
#guard runE (call2 .substringFrom (txt "abc") (null .int4)) = some [["NULL"]]
-- `bpchar` promotion strips trailing spaces before `LIKE` / `SUBSTRING`
#guard runE (call2 .like (.call .bpcharToText (.cons (bpchar "BRASS   ") .nil)) (txt "%BRASS")) = some [["true"]]
#guard runE (call3 .substringFromFor (.call .bpcharToText (.cons (bpchar "13-555   ") .nil)) (int4 1) (int4 2)) = some [["13"]]

-- Flags
#guard Postgres.opErrorFree .like = false
#guard Postgres.opErrorFree .likeEscape = false
#guard Postgres.opErrorFree .substringFrom = true
#guard Postgres.opErrorFree .substringFromFor = false

/-! ### M5.6: `text → date`, `ROUND`, `UPPER`, `LOWER` (`Postgres`) -/

-- `textToDate`: ISO `YYYY-MM-DD`, 1-digit month/day (TPC-DS Q94/Q95), whitespace, errors, `NULL`
#guard runE (.call .textToDate (.cons (txt "2000-01-01") .nil)) = some [["2000-01-01"]]
#guard runE (.call .textToDate (.cons (txt "1999-2-01") .nil)) = some [["1999-02-01"]]
#guard runE (.call .textToDate (.cons (txt "2000-1-5") .nil)) = some [["2000-01-05"]]
#guard runE (.call .textToDate (.cons (txt "  2024-02-29 \t ") .nil)) = some [["2024-02-29"]]
#guard runE (.call .textToDate (.cons (txt "2023-02-29") .nil)) = none
#guard runE (.call .textToDate (.cons (txt "2000-13-01") .nil)) = none
#guard runE (.call .textToDate (.cons (txt "not-a-date") .nil)) = none
#guard runE (.call .textToDate (.cons (txt "") .nil)) = none
#guard runE (.call .textToDate (.cons (null .text) .nil)) = some [["NULL"]]

-- `ROUND`: `roundN1` (half away from zero, scale 0), `roundN2` (pos/zero/neg scale, bounds, `NULL`), `roundR1` (half to even)
#guard runE (.call .roundN1 (.cons (num 424 1) .nil)) = some [["42"]]
#guard runE (.call .roundN1 (.cons (num 425 1) .nil)) = some [["43"]]
#guard runE (.call .roundN1 (.cons (num (-425) 1) .nil)) = some [["-43"]]
#guard runE (.call .roundN1 (.cons (num 4200 2) .nil)) = some [["42"]]
#guard runE (.call .roundN1 (.cons (null .numeric) .nil)) = some [["NULL"]]
#guard runE (call2 .roundN2 (num 424382 4) (int4 2)) = some [["42.44"]]
#guard runE (call2 .roundN2 (num 42435 3) (int4 2)) = some [["42.44"]]
#guard runE (call2 .roundN2 (num (-42435) 3) (int4 2)) = some [["-42.44"]]
#guard runE (call2 .roundN2 (num 424 1) (int4 2)) = some [["42.40"]]
#guard runE (call2 .roundN2 (num 425 1) (int4 0)) = some [["43"]]
#guard runE (call2 .roundN2 (num 1234 0) (int4 (-2))) = some [["1200"]]
#guard runE (call2 .roundN2 (num 1250 0) (int4 (-2))) = some [["1300"]]
#guard runE (call2 .roundN2 (num (-12500) 1) (int4 (-2))) = some [["-1300"]]
#guard runE (call2 .roundN2 (num 499 1) (int4 (-2))) = some [["0"]]
#guard runE (call2 .roundN2 (num 1 0) (int4 (-1001))) = some [["0"]]
#guard runE (call2 .roundN2 (num 1 0) (int4 (-200000))) = some [["0"]]
#guard runE (call2 .roundN2 (null .numeric) (int4 1001)) = some [["NULL"]]
#guard runE (call2 .roundN2 (num 1 0) (null .int4)) = some [["NULL"]]
#guard runE (.call .roundR1 (.cons (real 2.5) .nil)) = some [["2.000000"]]
#guard runE (.call .roundR1 (.cons (real 3.5) .nil)) = some [["4.000000"]]
#guard runE (.call .roundR1 (.cons (real (-2.5)) .nil)) = some [["-2.000000"]]
#guard runE (.call .roundR1 (.cons (null .real) .nil)) = some [["NULL"]]

-- `UPPER` and `LOWER`: ASCII `C` collation, `bpchar` promotion, `NULL`
#guard runE (.call .upper (.cons (txt "hello World! 123") .nil)) = some [["HELLO WORLD! 123"]]
#guard runE (.call .lower (.cons (txt "HELLO World! 123") .nil)) = some [["hello world! 123"]]
#guard runE (.call .upper (.cons (txt "café") .nil)) = some [["CAFé"]]
#guard runE (.call .lower (.cons (txt "CAFÉ") .nil)) = some [["cafÉ"]]
#guard runE (.call .upper (.cons (.call .bpcharToText (.cons (bpchar "us  ") .nil)) .nil)) = some [["US"]]
#guard runE (.call .upper (.cons (null .text) .nil)) = some [["NULL"]]
#guard runE (.call .lower (.cons (null .text) .nil)) = some [["NULL"]]

-- Flags
#guard Postgres.opErrorFree .textToDate = false
#guard Postgres.opErrorFree .roundN1 = false
#guard Postgres.opErrorFree .roundN2 = false
#guard Postgres.opErrorFree .roundR1 = true
#guard Postgres.opErrorFree .upper = true
#guard Postgres.opErrorFree .lower = true

/-! ### M5.7: Statistical aggregates (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`) -/

def statCall {t ret : Postgres.Ty} (op : Postgres.AggOp [t] ret) : AggCall P [t] ret :=
  { args := [t], op := op, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }

def statEmpty (t : Postgres.Ty) : Plan P [] [t] := .values .nil

def statOne4 : Plan P [] [.int4] := .values (.cons (.cons (int4 7) .nil) .nil)

def statSample8 : Plan P [] [.int] :=
  .values
    (.cons (.cons (int 2) .nil)
    (.cons (.cons (int 4) .nil)
    (.cons (.cons (int 4) .nil)
    (.cons (.cons (int 4) .nil)
    (.cons (.cons (int 5) .nil)
    (.cons (.cons (int 5) .nil)
    (.cons (.cons (int 7) .nil)
    (.cons (.cons (int 9) .nil)
    (.cons (.cons (null .int) .nil) .nil)))))))))

def statSample4 : Plan P [] [.int4] :=
  .values
    (.cons (.cons (int4 2) .nil)
    (.cons (.cons (int4 4) .nil)
    (.cons (.cons (int4 4) .nil)
    (.cons (.cons (int4 4) .nil)
    (.cons (.cons (int4 5) .nil)
    (.cons (.cons (int4 5) .nil)
    (.cons (.cons (int4 7) .nil)
    (.cons (.cons (int4 9) .nil) .nil))))))))

def statSampleN : Plan P [] [.numeric] :=
  .values
    (.cons (.cons (num 20 1) .nil)
    (.cons (.cons (num 40 1) .nil)
    (.cons (.cons (num 40 1) .nil)
    (.cons (.cons (num 40 1) .nil)
    (.cons (.cons (num 50 1) .nil)
    (.cons (.cons (num 50 1) .nil)
    (.cons (.cons (num 70 1) .nil)
    (.cons (.cons (num 90 1) .nil)
    (.cons (.cons (null .numeric) .nil) .nil)))))))))

def statSampleR : Plan P [] [.real] :=
  .values
    (.cons (.cons (real 2.0) .nil)
    (.cons (.cons (real 4.0) .nil)
    (.cons (.cons (real 4.0) .nil)
    (.cons (.cons (real 4.0) .nil)
    (.cons (.cons (real 5.0) .nil)
    (.cons (.cons (real 5.0) .nil)
    (.cons (.cons (real 7.0) .nil)
    (.cons (.cons (real 9.0) .nil) .nil))))))))

-- Empty input: all four return `NULL`
#guard run (.aggregate (statEmpty .int4) .scalar
  (.cons (statCall (.stat4 .varPop))
  (.cons (statCall (.stat4 .stddevPop))
  (.cons (statCall (.stat4 .varSamp))
  (.cons (statCall (.stat4 .stddevSamp)) .nil)))))
  = some [["NULL", "NULL", "NULL", "NULL"]]

-- Single non-null row: `var_pop` / `stddev_pop` return `0`, `var_samp` / `stddev_samp` return `NULL`
#guard run (.aggregate statOne4 .scalar
  (.cons (statCall (.stat4 .varPop))
  (.cons (statCall (.stat4 .stddevPop))
  (.cons (statCall (.stat4 .varSamp))
  (.cons (statCall (.stat4 .stddevSamp)) .nil)))))
  = some [["0", "0", "NULL", "NULL"]]

-- `[2, 4, 4, 4, 5, 5, 7, 9]` (+ `NULL` ignored): `var_pop = 4`, `stddev_pop = 2` (exact `Numeric` for int4/int8/numeric, `float8` for real)
#guard run (.aggregate statSample8 .scalar
  (.cons (statCall (.stat8 .varPop))
  (.cons (statCall (.stat8 .stddevPop)) .nil)))
  = some [["4.0000000000000000", "2.0000000000000000"]]

#guard run (.aggregate statSample4 .scalar
  (.cons (statCall (.stat4 .varPop))
  (.cons (statCall (.stat4 .stddevPop)) .nil)))
  = some [["4.0000000000000000", "2.0000000000000000"]]

#guard run (.aggregate statSampleN .scalar
  (.cons (statCall (.statN .varPop))
  (.cons (statCall (.statN .stddevPop)) .nil)))
  = some [["4.0000000000000000", "2.0000000000000000"]]

#guard run (.aggregate statSampleR .scalar
  (.cons (statCall (.statR .varPop))
  (.cons (statCall (.statR .stddevPop)) .nil)))
  = some [["4.000000", "2.000000"]]

-- Sample variance & stddev on `[0, 4]` → `var_samp = 8`, `var_pop = 4`, `stddev_pop = 2`
#guard run (.aggregate (.values (.cons (.cons (int4 0) .nil) (.cons (.cons (int4 4) .nil) .nil))) .scalar
  (.cons (statCall (.stat4 .varSamp))
  (.cons (statCall (.stat4 .varPop))
  (.cons (statCall (.stat4 .stddevPop)) .nil))))
  = some [["8.0000000000000000", "4.0000000000000000", "2.0000000000000000"]]

-- Flags
#guard Postgres.aggOnEmpty (.stat4 .stddevSamp) = none
#guard Postgres.aggPermInvariant (.stat4 .stddevSamp) = true
#guard Postgres.aggPermInvariant (.stat8 .varSamp) = true
#guard Postgres.aggPermInvariant (.statN .varPop) = true
#guard Postgres.aggPermInvariant (.statR .stddevPop) = false
#guard Postgres.aggDupInsensitive (.stat4 .varPop) = false
#guard Postgres.aggErrorFree (.stat4 .varPop) = true
#guard Postgres.aggErrorFree (.statN .varPop) = false
#guard Postgres.aggErrorFree (.statR .varPop) = false

/-! ## Window functions (`Plan.window`) and `abs` (M5.9) -/

-- `abs` on `int`, `int4`, `real`, `numeric`, `NULL`, and min-int overflow errors
#guard runE (.call .abs (.cons (int (-42)) .nil)) = some [["42"]]
#guard runE (.call .abs (.cons (int 0) .nil)) = some [["0"]]
#guard runE (.call .abs (.cons (null .int) .nil)) = some [["NULL"]]
#guard runE (.call .abs (.cons (int (-9223372036854775808)) .nil)) = none
#guard runE (.call .abs4 (.cons (int4 (-7)) .nil)) = some [["7"]]
#guard runE (.call .abs4 (.cons (int4 (-2147483648)) .nil)) = none
#guard runE (.call .absR (.cons (.lit (some (-3.5 : Float))) .nil)) = some [["3.500000"]]
#guard runE (.call .absN (.cons (.lit (some (Postgres.Numeric.finite (-125) 2))) .nil)) = some [["1.25"]]

-- Schema `[int, int]` = `(grp, val)` with ties, duplicates, and `NULL`s
abbrev II : Schema P := [.int, .int]
def winInput : Plan P [] II :=
  .values
    (.cons (.cons (int 1) (.cons (int 10) .nil))
    (.cons (.cons (int 1) (.cons (int 10) .nil))
    (.cons (.cons (int 1) (.cons (int 20) .nil))
    (.cons (.cons (int 2) (.cons (int 5) .nil))
    (.cons (.cons (null .int) (.cons (int 7) .nil))
    (.cons (.cons (null .int) (.cons (null .int) .nil)) .nil))))))

def winEmpty : Plan P [] II := .values .nil
def colGrp : Col II .int := .here
def colVal : Col II .int := .there .here
def skValAsc : SortKey II := ⟨.int, colVal, false, false⟩
def skGrpAsc : SortKey II := ⟨.int, colGrp, false, false⟩
def defaultFrame : WinFrame := .range .unboundedPreceding .currentRow
def rowsUnbCur : WinFrame := .rows .unboundedPreceding .currentRow
def rowsWin11 : WinFrame := .rows (.preceding 1) (.following 1)

-- Empty input produces empty output
#guard run (.window winEmpty
  (.cons ⟨.rowNumber, [.int], .cons colGrp .nil, [skValAsc], defaultFrame⟩ .nil))
  = some []

-- Ties & `NULL`s: `row_number()`, `rank()`, `dense_rank()` partitioned by `grp` ordered by `val`
#guard run (.window winInput
  (.cons ⟨.rowNumber, [.int], .cons colGrp .nil, [skValAsc], defaultFrame⟩
  (.cons ⟨.rank, [.int], .cons colGrp .nil, [skValAsc], defaultFrame⟩
  (.cons ⟨.denseRank, [.int], .cons colGrp .nil, [skValAsc], defaultFrame⟩ .nil))))
  = some [
      ["1", "10", "1", "1", "1"],
      ["1", "10", "2", "1", "1"],
      ["1", "20", "3", "3", "2"],
      ["2", "5", "1", "1", "1"],
      ["NULL", "7", "1", "1", "1"],
      ["NULL", "NULL", "2", "2", "2"]]

-- `ROWS` vs `RANGE` peer framing on tied rows `(1, 10), (1, 10), (1, 20)`:
-- `ROWS` gives running sums 10, 20, 40; `RANGE` includes peers giving 20, 20, 40
#guard run (.window winInput
  (.cons ⟨.agg .sum8 (.cons colVal .nil) none, [.int], .cons colGrp .nil, [skValAsc], rowsUnbCur⟩
  (.cons ⟨.agg .sum8 (.cons colVal .nil) none, [.int], .cons colGrp .nil, [skValAsc], defaultFrame⟩ .nil)))
  = some [
      ["1", "10", "10", "20"],
      ["1", "10", "20", "20"],
      ["1", "20", "40", "40"],
      ["2", "5", "5", "5"],
      ["NULL", "7", "7", "7"],
      ["NULL", "NULL", "7", "7"]]

-- Sliding frame `ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING` and multiple calls with different
-- `PARTITION BY` / `ORDER BY` re-attached to the same input row
#guard run (.window winInput
  (.cons ⟨.agg (.max .int) (.cons colVal .nil) none, [.int], .cons colGrp .nil, [skValAsc], rowsWin11⟩
  (.cons ⟨.rank, [], .nil, [skValAsc], defaultFrame⟩ .nil)))
  = some [
      ["1", "10", "10", "3"],
      ["1", "10", "20", "3"],
      ["1", "20", "20", "5"],
      ["2", "5", "5", "1"],
      ["NULL", "7", "7", "2"],
      ["NULL", "NULL", "7", "6"]]

-- Erroring aggregate inside a window propagates `.error ()`
def errAggDialect : Dialect := { Postgres with
  evalAgg := fun _ _ _ => throw ()
}

#guard (exec ({} : Postgres.Env) ⟨fun _ => []⟩ .nil
  (.window (D := errAggDialect)
    (.values (.cons (.cons (.lit (D := errAggDialect) (t := .int) (some (1 : Int64))) .nil) .nil))
    (.cons ⟨.agg .countStar .nil none, [], .nil, [], defaultFrame⟩ .nil))).isOk = false

/-! ## Regression tests: `EXTRACT` on `date`, `numericToReal` range checks, Welford `statCountReal` -/

-- `EXTRACT(HOUR|MINUTE|SECOND FROM date)` raises an error (SQLSTATE 0A000)
#guard Postgres.evalExtractDate .hour (Postgres.daysFromCivil 2024 1 1) matches .error ()
#guard Postgres.evalExtractDate .minute (Postgres.daysFromCivil 2024 1 1) matches .error ()
#guard Postgres.evalExtractDate .second (Postgres.daysFromCivil 2024 1 1) matches .error ()
#guard Postgres.opErrorFree (.extractDate .hour) = false
#guard Postgres.opErrorFree (.extractDate .year) = true

-- `numericToReal` raises an error on overflow (`1e400`) and underflow (`1e-400`)
#guard Postgres.evalNumericToReal (.finite (Int.ofNat (10 ^ 400)) 0) matches .error ()
#guard Postgres.evalNumericToReal (.finite 1 400) matches .error ()
#guard Postgres.evalNumericToReal (.finite 0 400) matches .ok (some 0.0)
#guard Postgres.opErrorFree .numericToReal = false

-- Youngs-Cramer `statCountReal`: finite values whose square would underflow/overflow succeed,
-- and large-offset inputs match PostgreSQL `float8_accum` without cancellation/drift
#guard Postgres.evalAgg {} (.statR .stddevSamp) [.cons (some (1e-200 : Float)) .nil] matches .ok none
#guard (match Postgres.evalAgg {} (.statR .varPop) [.cons (some (1e-200 : Float)) .nil] with
  | .ok (some (v : Float)) => v == 0.0 | _ => false)
#guard (match Postgres.evalAgg {} (.statR .varPop)
  [.cons (some (1e160 : Float)) .nil, .cons (some (1e160 : Float)) .nil] with
  | .ok (some (v : Float)) => v == 0.0 | _ => false)
#guard (match Postgres.evalAgg {} (.statR .varPop)
  [.cons (some (100000003.0 : Float)) .nil,
   .cons (some (100000004.0 : Float)) .nil,
   .cons (some (100000006.0 : Float)) .nil,
   .cons (some (100000007.0 : Float)) .nil] with
  | .ok (some (v : Float)) => v == 2.5 | _ => false)

-- `select_div_scale` matches PostgreSQL `numeric.c` (`f1 ≤ f2` gives 20 decimals for `1 / 1`)
#guard (Postgres.divNumericNonZero (.finite 5 3) (.finite 3 0)).toString = "0.00166666666666666667"
#guard (Postgres.divNumericNonZero (.finite 1 0) (.finite 3 0)).toString = "0.33333333333333333333"
#guard (Postgres.divNumericNonZero (.finite 1 0) (.finite 1 0)).toString = "1.00000000000000000000"
#guard (Postgres.divNumericNonZero (.finite 2 0) (.finite 1 0)).toString = "2.0000000000000000"
#guard (Postgres.divNumericNonZero (.finite 10 0) (.finite 3 0)).toString = "3.3333333333333333"
#guard (Postgres.divNumericNonZero (.finite 1 4) (.finite 3 0)).toString = "0.000033333333333333333333"

-- `floatToNumeric` matches PostgreSQL `float8_numeric` (`DBL_DIG = 15` significant digits)
#guard (Postgres.floatToNumeric (0.1 : Float)).toString = "0.1"
#guard (Postgres.floatToNumeric (1.0 / 3.0)).toString = "0.333333333333333"
#guard (Postgres.floatToNumeric (0.30000000000000004 : Float)).toString = "0.3"
#guard Postgres.floatToNumeric (1e-100 : Float) = .finite 1 100
#guard Postgres.floatToNumeric (1e100 : Float) = .finite (Int.ofNat (10 ^ 100)) 0
#guard (Postgres.floatToNumeric (5e-324 : Float)) = .finite 494065645841247 338
#guard (Postgres.floatToNumeric (1.5 : Float)).toString = "1.5"
#guard Postgres.floatToNumeric (1.0 / 0.0) = .posInf
#guard Postgres.floatToNumeric (-1.0 / 0.0) = .negInf
#guard Postgres.floatToNumeric (0.0 / 0.0) = .nan

-- `EXTRACT(SECOND FROM timestamp)` preserves microsecond scale 6 (`0.000000`, `59.500000`)
#guard (Postgres.evalExtractTimestamp .second 0).toString = "0.000000"
#guard (Postgres.evalExtractTimestamp .second 59500000).toString = "59.500000"

-- `LIKE` trailing escape errors only when reached with remaining input (`like_match.c`)
#guard Postgres.evalLike "a" "a\\" matches .ok (some false)
#guard Postgres.evalLike "" "\\" matches .ok (some false)
#guard Postgres.evalLike "ab" "a\\" matches .error ()
#guard Postgres.evalLike "a" "%\\" matches .error ()

-- `bpchar LIKE text` preserves trailing spaces on `CHAR(n)` (`bpcharlike`)
#guard runE (call2 .likeBpchar (bpchar "ab  ") (txt "ab")) = some [["false"]]
#guard runE (call2 .likeBpchar (bpchar "ab  ") (txt "ab  ")) = some [["true"]]

-- Exact `Numeric` statistical aggregates return `"0"` (scale 0) when variance is zero (`numeric_stddev_internal`)
#guard (match Postgres.evalAgg {} (.stat4 .stddevSamp)
  [.cons (some (2 : Int32)) .nil, .cons (some (2 : Int32)) .nil] with
  | .ok (some n) => n.toString == "0" | _ => false)
#guard (match Postgres.evalAgg {} (.stat4 .varSamp)
  [.cons (some (2 : Int32)) .nil, .cons (some (2 : Int32)) .nil] with
  | .ok (some n) => n.toString == "0" | _ => false)

-- `NUMERIC` special values (`NaN`, `±Infinity`): ordering, arithmetic, casts, and aggregates
#guard Postgres.cmpNumeric .nan .nan = .eq
#guard Postgres.cmpNumeric .nan .posInf = .gt
#guard Postgres.cmpNumeric .posInf (.finite 999999 0) = .gt
#guard Postgres.cmpNumeric .negInf (.finite (-999999) 0) = .lt
#guard Postgres.addNumeric .posInf .negInf = .nan
#guard Postgres.mulNumeric .posInf (.finite 0 0) = .nan
#guard Postgres.divNumeric .nan (.finite 0 0) matches .ok (some .nan)
#guard Postgres.modNumeric .nan (.finite 0 0) matches .ok (some .nan)
#guard Postgres.divNumeric .posInf (.finite 0 0) matches .error ()
#guard Postgres.modNumeric (.finite 123 2) .posInf matches .ok (some (.finite 123 2))
#guard Postgres.evalCastNumeric 5 2 .nan matches .ok (some .nan)
#guard Postgres.evalCastNumeric 5 2 .posInf matches .error ()
#guard Postgres.evalAgg {} (.statN .varPop) [.cons (some .posInf) .nil] matches .ok (some .nan)
#guard Postgres.evalAgg {} (.statN .varSamp) [.cons (some .posInf) .nil] matches .ok none

-- Exact `Numeric` `stddev_samp` on extreme `int4` matches PostgreSQL (`2147483647`)
#guard (match Postgres.evalAgg {} (.stat4 .stddevSamp)
  [.cons (some (-1 : Int32)) .nil, .cons (some (2147483647 : Int32)) .nil, .cons (some (-2147483648 : Int32)) .nil] with
  | .ok (some n) => n.toString == "2147483647" | _ => false)

/-! ## Regression tests: temporal bounds, BC dates & 2-digit year rejection, `NUMERIC` strict soundness -/

-- Temporal bounds: `dateToTimestamp`, `dateAddInt4`/`dateSubInt4`, `addInterval`/`subInterval`, `negIntervalOp`
#guard runE (.call .dateToTimestamp (.cons (dt 300000 1 1) .nil)) = none
#guard runE (.call .dateToTimestamp (.cons (dt 294276 12 31) .nil)) = some [["294276-12-31 00:00:00"]]
#guard runE (call2 .dateAddInt4 (dt 5874897 12 31) (int4 1)) = none
#guard runE (call2 .dateSubInt4 (dt (-4713) 11 24) (int4 1)) = none
#guard runE (call2 .addInterval (ivLit 0 2147483647 0) (ivLit 0 1 0)) = none
#guard runE (call2 .subInterval (ivLit (-2147483648) 0 0) (ivLit 1 0 0)) = none
#guard runE (.call .negIntervalOp (.cons (ivLit (-2147483648) 0 0) .nil)) = none
#guard runE (.call .negIntervalOp (.cons (ivLit 0 (-2147483648) 0) .nil)) = none
#guard runE (.call .negIntervalOp (.cons (ivLit 0 0 (-9223372036854775808)) .nil)) = none
#guard runE (call2 .dateSubInterval (dt 2000 1 1) (ivLit (-2147483648) 0 0)) = none
#guard runE (call2 .timestampSubInterval (tsLit 0) (ivLit 0 (-2147483648) 0)) = none
#guard Postgres.parseDate "5874898-01-01" = none
#guard Postgres.parseDate "4714-11-23 BC" = none
#guard Postgres.parseDate "4714-11-24 BC" = some Postgres.dateMinDays
#guard Postgres.parseDate "5874897-12-31" = some Postgres.dateMaxDays
#guard Postgres.parseDate "epoch" = some (Postgres.daysFromCivil 1970 1 1)
#guard Postgres.parseDate "  EPOCH  " = some (Postgres.daysFromCivil 1970 1 1)
#guard runE (.call .textToDate (.cons (txt "epoch") .nil)) = some [["1970-01-01"]]
#guard Postgres.opErrorFree .dateToTimestamp = false
#guard Postgres.opErrorFree .dateAddInterval = false
#guard Postgres.opErrorFree .dateSubInterval = false
#guard Postgres.opErrorFree .timestampAddInterval = false
#guard Postgres.opErrorFree .timestampSubInterval = false
#guard Postgres.opErrorFree .dateAddInt4 = false
#guard Postgres.opErrorFree .dateSubInt4 = false
#guard Postgres.opErrorFree .negIntervalOp = false
#guard Postgres.opErrorFree .addInterval = false
#guard Postgres.opErrorFree .subInterval = false
#guard Postgres.opErrorFree .timestampToDate = true

-- BC date/timestamp formatting, parsing, `EXTRACT(YEAR)`, and 2-digit year rejection
#guard runE (call2 .dateAddInt4 (dt 1 1 1) (int4 (-10))) = some [["0001-12-22 BC"]]
#guard Postgres.formatTimestamp (Postgres.daysFromCivil 0 12 22 * Postgres.usecPerDay + 12 * Postgres.usecPerHour + 30 * Postgres.usecPerMin)
  = "0001-12-22 12:30:00 BC"
#guard Postgres.formatTimestamp (Postgres.daysFromCivil 0 12 22 * Postgres.usecPerDay + 12 * Postgres.usecPerHour + 30 * Postgres.usecPerMin + 500000)
  = "0001-12-22 12:30:00.5 BC"
#guard runE (.call (.extractDate .year) (.cons (dt 0 12 22) .nil)) = some [["-1"]]
#guard runE (.call (.extractDate .year) (.cons (dt (-4712) 1 1) .nil)) = some [["-4713"]]
#guard runE (.call (.extractTimestamp .year) (.cons (tsLit (Postgres.daysFromCivil 0 12 22 * Postgres.usecPerDay)) .nil)) = some [["-1"]]
#guard Postgres.parseDate "0001-12-22 BC" = some (Postgres.daysFromCivil 0 12 22)
#guard Postgres.parseDate "0001-12-22 bc" = some (Postgres.daysFromCivil 0 12 22)
#guard Postgres.parseDate "0001-12-22 AD" = some (Postgres.daysFromCivil 1 12 22)
#guard Postgres.parseDate "0001-02-29 BC" = some (Postgres.daysFromCivil 0 2 29)
#guard Postgres.parseDate "0001-02-29 AD" = none
#guard Postgres.parseDate "0000-01-01" = none
#guard Postgres.parseDate "99-01-08" = none
#guard runE (.call .textToDate (.cons (txt "99-01-08") .nil)) = none

-- `NUMERIC` strict bounds & `opErrorFree`/`aggErrorFree`
#guard Postgres.isValidNumeric (.finite 1 16383) = true
#guard Postgres.isValidNumeric (.finite 1 16384) = false
#guard runE (call2 .mulN (num 1 10000) (num 1 10000)) = none
-- `round(numeric, int4)` at PostgreSQL's real `NUMERIC` bounds (`131072` int digits, `16383` scale)
#guard (Postgres.evalRoundN2 (.finite (44 * (10 : Int) ^ 131070) 0) (-131071 : Int32)).toOption
  = some (some (.finite (4 * (10 : Int) ^ 131071) 0))
#guard (Postgres.evalRoundN2 (.finite (55 * (10 : Int) ^ 131070) 0) (-131072 : Int32)).toOption
  = none
#guard (Postgres.evalRoundN2 (.finite 5 16383) (1000000 : Int32)).toOption
  = some (some (.finite 5 16383))
#guard (Postgres.evalRoundN2 (.finite 5 16383) (16383 : Int32)).toOption
  = some (some (.finite 5 16383))
#guard (Postgres.evalRoundN2 (.finite 12345 2) (-2147483648 : Int32)).toOption
  = some (some (.finite 0 0))

-- `SMALLINT` (`int2`, M5.11): arithmetic, overflow, casts, aggregates, `opErrorFree`/`aggErrorFree`
#guard runE (.call .pos2 (.cons (int2 (-32768)) .nil)) = some [["-32768"]]
#guard runE (.call .neg2 (.cons (int2 32767) .nil)) = some [["-32767"]]
#guard runE (.call .neg2 (.cons (int2 (-32768)) .nil)) = none
#guard runE (.call .abs2 (.cons (int2 (-32767)) .nil)) = some [["32767"]]
#guard runE (.call .abs2 (.cons (int2 (-32768)) .nil)) = none
#guard runE (call2 .add2 (int2 32767) (int2 1)) = none
#guard runE (call2 .sub2 (int2 (-32768)) (int2 1)) = none
#guard runE (call2 .mul2 (int2 200) (int2 200)) = none
#guard runE (call2 .div2 (int2 (-32768)) (int2 (-1))) = none
#guard runE (call2 .div2 (int2 7) (int2 0)) = none
#guard runE (call2 .mod2 (int2 (-32768)) (int2 (-1))) = some [["0"]]
#guard runE (call2 .mod2 (int2 7) (int2 0)) = none
#guard runE (call2 .add2 (int2 1) (null .int2)) = some [["NULL"]]
#guard runE (.call .int2ToInt4 (.cons (int2 (-32768)) .nil)) = some [["-32768"]]
#guard runE (.call .int2ToInt (.cons (int2 32767) .nil)) = some [["32767"]]
#guard runE (.call .int2ToNumeric (.cons (int2 (-32768)) .nil)) = some [["-32768"]]
#guard runE (.call .int2ToReal (.cons (int2 42) .nil)) = some [["42.000000"]]
#guard runE (.call .int4ToInt2 (.cons (int4 32767) .nil)) = some [["32767"]]
#guard runE (.call .int4ToInt2 (.cons (int4 32768) .nil)) = none
#guard runE (.call .intToInt2 (.cons (int (-32768)) .nil)) = some [["-32768"]]
#guard runE (.call .intToInt2 (.cons (int (-32769)) .nil)) = none
#guard runE (.call .numericToInt2 (.cons (num 25 1) .nil)) = some [["3"]]
#guard runE (.call .numericToInt2 (.cons (num (-25) 1) .nil)) = some [["-3"]]
#guard runE (.call .numericToInt2 (.cons (num 32768 0) .nil)) = none
#guard runE (.call .numericToInt2 (.cons (.lit (some .nan)) .nil)) = none
#guard runE (.call .realToInt2 (.cons (real 2.5) .nil)) = some [["2"]]
#guard runE (.call .realToInt2 (.cons (real 3.5) .nil)) = some [["4"]]
#guard runE (.call .realToInt2 (.cons (real 32768.0) .nil)) = none
#guard Postgres.opErrorFree .pos2 = true
#guard Postgres.opErrorFree .int2ToInt4 = true
#guard Postgres.opErrorFree .int2ToInt = true
#guard Postgres.opErrorFree .int2ToNumeric = true
#guard Postgres.opErrorFree .int2ToReal = true
#guard Postgres.opErrorFree .neg2 = false
#guard Postgres.opErrorFree .abs2 = false
#guard Postgres.opErrorFree .add2 = false
#guard Postgres.opErrorFree .sub2 = false
#guard Postgres.opErrorFree .mul2 = false
#guard Postgres.opErrorFree .div2 = false
#guard Postgres.opErrorFree .mod2 = false
#guard Postgres.opErrorFree .int4ToInt2 = false
#guard Postgres.opErrorFree .intToInt2 = false
#guard Postgres.opErrorFree .numericToInt2 = false
#guard Postgres.opErrorFree .realToInt2 = false
#guard Postgres.aggErrorFree .sum2 = false
#guard Postgres.aggErrorFree .avg2 = true
#guard Postgres.aggErrorFree (.stat2 .stddevSamp) = true
#guard Postgres.aggErrorFree (.stat2 .varPop) = true
#guard Postgres.aggPermInvariant .sum2 = true
#guard Postgres.aggPermInvariant .avg2 = true
#guard Postgres.aggPermInvariant (.stat2 .stddevPop) = true
#guard Postgres.keyIsId .int2 = true

private def int2Vals : Plan P [] [.int2] :=
  .values (.cons (.cons (int2 10) .nil) (.cons (.cons (int2 20) .nil) (.cons (.cons (null .int2) .nil) .nil)))

#guard run (.aggregate int2Vals .scalar
    (.cons ⟨[.int2], .sum2, .cons .here .nil, false, none, []⟩
      (.cons ⟨[.int2], .avg2, .cons .here .nil, false, none, []⟩
        (.cons ⟨[.int2], .stat2 .varPop, .cons .here .nil, false, none, []⟩ .nil))))
  = some [["30", "15.0000000000000000", "25.0000000000000000"]]

-- `FLOAT4` (`float4` / 32-bit IEEE-754 `Float32`, M5.12): equality/ordering (`NaN`/`±Inf`/`-0.0`),
-- overflow/underflow, casts (including `CAST(4567890123456789 AS float4)`), aggregates, `opErrorFree`.
#guard runE (.eq (f4 (0.0 : Float32)) (f4 (-(0.0 : Float32)))) = some [["true"]]
#guard runE (.eq (f4 ((0.0 : Float32) / (0.0 : Float32))) (f4 ((0.0 : Float32) / (0.0 : Float32)))) = some [["true"]]
#guard Postgres.cmp .float4 ((1.0 : Float32) / (0.0 : Float32)) ((0.0 : Float32) / (0.0 : Float32)) = .lt
#guard Postgres.cmp .float4 ((-1.0 : Float32) / (0.0 : Float32)) ((1.0 : Float32) / (0.0 : Float32)) = .lt
#guard Postgres.keyIsId .float4 = false
#guard runE (.call .posF4 (.cons (f4 (-1.5 : Float32)) .nil)) = some [["-1.500000"]]
#guard runE (.call .negF4 (.cons (f4 (1.5 : Float32)) .nil)) = some [["-1.500000"]]
#guard runE (.call .absF4 (.cons (f4 (-2.5 : Float32)) .nil)) = some [["2.500000"]]
#guard runE (call2 .addF4 (f4 (3.0e38 : Float32)) (f4 (3.0e38 : Float32))) = none
#guard runE (call2 .mulF4 (f4 (1.0e-30 : Float32)) (f4 (1.0e-30 : Float32))) = none
#guard runE (call2 .divF4 (f4 (1.0 : Float32)) (f4 (0.0 : Float32))) = none
#guard runE (call2 .addF4 (f4 (1.0 : Float32)) (null .float4)) = some [["NULL"]]
#guard runE (.call .realToFloat4 (.cons (real 1.0e40) .nil)) = none
#guard runE (.call .realToFloat4 (.cons (real 1.0e-46) .nil)) = none
#guard runE (.call .realToFloat4 (.cons (real 0.0) .nil)) = some [["0.000000"]]
#guard runE (.call .numericToFloat4 (.cons (num 1 46) .nil)) = none
#guard runE (.call .float4ToInt4 (.cons (f4 (2.5 : Float32)) .nil)) = some [["2"]]
#guard runE (.call .float4ToInt4 (.cons (f4 (3.5 : Float32)) .nil)) = some [["4"]]
#guard runE (.call .float4ToInt4 (.cons (f4 ((0.0 : Float32) / (0.0 : Float32))) .nil)) = none
#guard runE (.call .float4ToNumeric (.cons (f4 (1.5 : Float32)) .nil)) = some [["1.5"]]
#guard runE (.call .float4ToNumeric (.cons (f4 ((0.0 : Float32) / (0.0 : Float32))) .nil)) = some [["NaN"]]
#guard (Float32.ofInt 4567890123456789).toBits = 1501680582
#guard Postgres.opErrorFree .posF4 = true
#guard Postgres.opErrorFree .negF4 = true
#guard Postgres.opErrorFree .absF4 = true
#guard Postgres.opErrorFree .int2ToFloat4 = true
#guard Postgres.opErrorFree .int4ToFloat4 = true
#guard Postgres.opErrorFree .intToFloat4 = true
#guard Postgres.opErrorFree .float4ToReal = true
#guard Postgres.opErrorFree .float4ToNumeric = true
#guard Postgres.opErrorFree .addF4 = false
#guard Postgres.opErrorFree .subF4 = false
#guard Postgres.opErrorFree .mulF4 = false
#guard Postgres.opErrorFree .divF4 = false
#guard Postgres.opErrorFree .realToFloat4 = false
#guard Postgres.opErrorFree .numericToFloat4 = false
#guard Postgres.opErrorFree .float4ToInt2 = false
#guard Postgres.opErrorFree .float4ToInt4 = false
#guard Postgres.opErrorFree .float4ToInt = false
#guard Postgres.aggErrorFree .sumF4 = false
#guard Postgres.aggErrorFree .avgF4 = false
#guard Postgres.aggErrorFree (.statF4 .varPop) = false
#guard Postgres.aggPermInvariant .sumF4 = false
#guard Postgres.aggPermInvariant .avgF4 = false
#guard Postgres.aggPermInvariant (.statF4 .stddevSamp) = false

private def float4Vals : Plan P [] [.float4] :=
  .values (.cons (.cons (f4 (1.5 : Float32)) .nil)
    (.cons (.cons (f4 (2.5 : Float32)) .nil)
      (.cons (.cons (f4 (3.5 : Float32)) .nil)
        (.cons (.cons (null .float4) .nil) .nil))))

#guard run (.aggregate float4Vals .scalar
    (.cons ⟨[.float4], .sumF4, .cons .here .nil, false, none, []⟩
      (.cons ⟨[.float4], .avgF4, .cons .here .nil, false, none, []⟩
        (.cons ⟨[.float4], .statF4 .varSamp, .cons .here .nil, false, none, []⟩ .nil))))
  = some [["7.500000", "2.500000", "1.000000"]]

/-! ## `TIME` (`time without time zone`, M5.13) -/

private def tm {Γ : Ctx P} (us : Int) : Expr P Γ .time := .lit (some us)

#guard parseTime "00:00" = some 0
#guard parseTime "12:34:56.789" = some (12 * usecPerHour + 34 * usecPerMin + 56 * usecPerSec + 789000)
#guard parseTime "24:00:00" = some usecPerDay
#guard parseTime "24:00:00.000000" = some usecPerDay
#guard parseTime "24:00" = some usecPerDay
#guard parseTime "2020-05-26 13:30:25.575401" = some (13 * usecPerHour + 30 * usecPerMin + 25 * usecPerSec + 575401)
#guard parseTime "24:00:00.000001" = none
#guard parseTime "24:01:00" = none
#guard parseTime "25:00:00" = none
#guard parseTime "2020-02-30 13:30:25" = none

#guard formatTime 0 = "00:00:00"
#guard formatTime usecPerDay = "24:00:00"
#guard formatTime (12 * usecPerHour + 34 * usecPerMin + 56 * usecPerSec + 789000) = "12:34:56.789"
#guard formatTime (5) = "00:00:00.000005"

-- Ordering, `24:00:00 > 00:00:00`, `NULL` strictness
#guard runE (call2 (.gt .time) (tm usecPerDay) (tm 0)) = some [["true"]]
#guard runE (.eq (tm usecPerDay) (tm usecPerDay)) = some [["true"]]
#guard runE (call2 (.lt .time) (tm 0) (null .time)) = some [["NULL"]]

-- `time ± interval`, `interval + time`, `time - time`, `date + time`, `time + date`
#guard runE (call2 .timeAddInterval (tm (23 * usecPerHour)) (ivLit 0 0 (2 * usecPerHour))) = some [["01:00:00"]]
#guard runE (call2 .timeSubInterval (tm 0) (ivLit 0 0 usecPerSec)) = some [["23:59:59"]]
#guard runE (call2 .timeAddInterval (tm usecPerDay) (ivLit 0 0 0)) = some [["00:00:00"]]
#guard runE (call2 .intervalAddTime (ivLit 0 0 usecPerHour) (tm (12 * usecPerHour))) = some [["13:00:00"]]
#guard runE (call2 .timeSubTime (tm (12 * usecPerHour)) (tm (14 * usecPerHour))) = some [["0m 0d -7200000000us"]]
#guard runE (call2 .dateAddTime (dt 2024 1 1) (tm usecPerDay)) = some [["2024-01-02 00:00:00"]]
#guard runE (call2 .timeAddDate (tm (12 * usecPerHour + 30 * usecPerMin)) (dt 2024 1 1)) = some [["2024-01-01 12:30:00"]]
#guard runE (call2 .dateAddTime (dt 294276 12 31) (tm usecPerDay)) = none
#guard runE (call2 .dateAddTime (dt 2024 1 1) (null .time)) = some [["NULL"]]

-- Casts: `timestamp → time`, `time → interval`, `interval → time`
#guard runE (.call .timestampToTime (.cons (tsLit (-500000)) .nil)) = some [["23:59:59.5"]]
#guard runE (.call .timeToInterval (.cons (tm usecPerDay) .nil)) = some [["0m 0d 86400000000us"]]
#guard runE (.call .intervalToTime (.cons (ivLit 0 1 (-usecPerHour)) .nil)) = some [["23:00:00"]]

-- `EXTRACT` from `time`
#guard runE (.call (.extractTime .hour) (.cons (tm usecPerDay) .nil)) = some [["24"]]
#guard runE (.call (.extractTime .minute) (.cons (tm (12 * usecPerHour + 34 * usecPerMin)) .nil)) = some [["34"]]
#guard runE (.call (.extractTime .second) (.cons (tm (56 * usecPerSec + 789000)) .nil)) = some [["56.789000"]]
#guard runE (.call (.extractTime .year) (.cons (tm 0) .nil)) = none
#guard runE (.call (.extractTime .day) (.cons (tm 0) .nil)) = none

-- Dialect flags
#guard Postgres.keyIsId .time = true
#guard Postgres.opErrorFree .timestampToTime = true
#guard Postgres.opErrorFree .timeToInterval = true
#guard Postgres.opErrorFree .intervalToTime = true
#guard Postgres.opErrorFree .timeSubTime = true
#guard Postgres.opErrorFree .timeAddInterval = true
#guard Postgres.opErrorFree .intervalAddTime = true
#guard Postgres.opErrorFree .timeSubInterval = true
#guard Postgres.opErrorFree .dateAddTime = false
#guard Postgres.opErrorFree .timeAddDate = false
#guard Postgres.opErrorFree (.extractTime .hour) = true
#guard Postgres.opErrorFree (.extractTime .minute) = true
#guard Postgres.opErrorFree (.extractTime .second) = true
#guard Postgres.opErrorFree (.extractTime .year) = false
#guard Postgres.opErrorFree (.extractTime .day) = false

/-! ## `TIMESTAMPTZ` (`timestamp with time zone`, M5.14) -/

private def tzLit {Γ : Ctx P} (us : Int) : Expr P Γ .timestamptz := .lit (some us)

-- Parsing: explicit offsets, Z, short time, 24:00:00, BC, epoch, session tz offset, rejection
#guard (parseTimestamptz 0 "2024-01-01 00:00:00+02").map formatTimestamptz = some "2023-12-31 22:00:00+00"
#guard (parseTimestamptz 0 "2024-01-01 00:00:00-05:30").map formatTimestamptz = some "2024-01-01 05:30:00+00"
#guard (parseTimestamptz 0 "2024-01-01 00:00:00+02:30:15").map formatTimestamptz = some "2023-12-31 21:29:45+00"
#guard (parseTimestamptz 0 "2024-01-01T00:00:00Z").map formatTimestamptz = some "2024-01-01 00:00:00+00"
#guard (parseTimestamptz 0 "294276-12-31 23:59:59 UTC").map formatTimestamptz = some "294276-12-31 23:59:59+00"
#guard (parseTimestamptz 0 "1999-12-23 19:59:04.224193 GMT").map formatTimestamptz = some "1999-12-23 19:59:04.224193+00"
#guard (parseTimestamptz 0 "1999-12-31 24:00:00+00").map formatTimestamptz = some "2000-01-01 00:00:00+00"
#guard (parseTimestamptz 0 "4714-11-24 00:00:00+00 BC").map formatTimestamptz = some "4714-11-24 00:00:00+00 BC"
#guard (parseTimestamptz 0 "0001-12-22 12:30:00.500+00 BC").map formatTimestamptz = some "0001-12-22 12:30:00.5+00 BC"
#guard (parseTimestamptz 0 "epoch").map formatTimestamptz = some "1970-01-01 00:00:00+00"
#guard (parseTimestamptz 7200 "2024-01-01 00:00:00").map formatTimestamptz = some "2023-12-31 22:00:00+00"
#guard parseTimestamptz 0 "2024-01-01 00:00:00+16:00" = none
#guard parseTimestamptz 0 "4714-11-24 00:00:00+02 BC" = none

-- Ordering, equality, `NULL` strictness
#guard runE (call2 (.lt .timestamptz) (tzLit 0) (tzLit usecPerSec)) = some [["true"]]
#guard runE (.eq (tzLit 0) (tzLit 0)) = some [["true"]]
#guard runE (call2 (.lt .timestamptz) (tzLit 0) (null .timestamptz)) = some [["NULL"]]

-- Casts: `date/timestamp ↔ timestamptz`, `timestamptz → time`
#guard runE (.call .dateToTimestamptz (.cons (dt 2024 1 1) .nil)) = some [["2024-01-01 00:00:00+00"]]
#guard runE (.call .timestampToTimestamptz (.cons (tsLit usecPerHour) .nil)) = some [["2000-01-01 01:00:00+00"]]
#guard runE (.call .timestamptzToTimestamp (.cons (tzLit usecPerHour) .nil)) = some [["2000-01-01 01:00:00"]]
#guard runE (.call .timestamptzToDate (.cons (tzLit (-usecPerSec)) .nil)) = some [["1999-12-31"]]
#guard runE (.call .timestamptzToTime (.cons (tzLit (-500000)) .nil)) = some [["23:59:59.5"]]
#guard runE (.call .dateToTimestamptz (.cons (dt 300000 1 1) .nil)) = none

-- Non-UTC session `Env` shifts wall-clock conversions and `EXTRACT`
#guard (render (exec ({ tzOffsetSec := 7200 } : Postgres.Env) db .nil
    (.values (.cons (.cons (.call .timestamptzToTimestamp (.cons (tzLit 0) .nil)) .nil) .nil))))
  = some [["2000-01-01 02:00:00"]]
#guard (render (exec ({ tzOffsetSec := 7200 } : Postgres.Env) db .nil
    (.values (.cons (.cons (.call (.extractTimestamptz .hour) (.cons (tzLit 0) .nil)) .nil) .nil))))
  = some [["2"]]

-- Arithmetic: `timestamptz ± interval`, `interval + timestamptz`, `timestamptz - timestamptz`
#guard runE (call2 .timestamptzAddInterval (tzLit 0) (ivLit 1 2 usecPerHour)) = some [["2000-02-03 01:00:00+00"]]
#guard runE (call2 .intervalAddTimestamptz (ivLit 0 1 0) (tzLit 0)) = some [["2000-01-02 00:00:00+00"]]
#guard runE (call2 .timestamptzSubInterval (tzLit 0) (ivLit 0 1 0)) = some [["1999-12-31 00:00:00+00"]]
#guard runE (call2 .timestamptzSub (tzLit (9 * usecPerDay + 6 * usecPerHour)) (tzLit 0)) = some [["0m 9d 21600000000us"]]
#guard runE (call2 .timestamptzSub (tzLit 0) (tzLit (9 * usecPerDay + 6 * usecPerHour))) = some [["0m -9d -21600000000us"]]
#guard runE (call2 .timestamptzSub (tzLit tsMaxUsec) (tzLit tsMinUsec)) = none

-- `EXTRACT` from `timestamptz`
#guard runE (.call (.extractTimestamptz .year) (.cons (tzLit 0) .nil)) = some [["2000"]]
#guard runE (.call (.extractTimestamptz .second) (.cons (tzLit (56 * usecPerSec + 789000)) .nil)) = some [["56.789000"]]

-- Dialect flags
#guard Postgres.keyIsId .timestamptz = true
#guard Postgres.opErrorFree .timestampToTimestamptz = false
#guard Postgres.opErrorFree .timestamptzToTimestamp = false
#guard Postgres.opErrorFree .dateToTimestamptz = false
#guard Postgres.opErrorFree .timestamptzToDate = false
#guard Postgres.opErrorFree .timestamptzToTime = true
#guard Postgres.opErrorFree .timestamptzAddInterval = false
#guard Postgres.opErrorFree .intervalAddTimestamptz = false
#guard Postgres.opErrorFree .timestamptzSubInterval = false
#guard Postgres.opErrorFree .timestamptzSub = false
#guard Postgres.opErrorFree (.extractTimestamptz .hour) = true
#guard Postgres.opErrorFree (.extractTimestamptz .year) = true

/-! ## Recursive CTEs (`Plan.letRec`, M5.16a) -/

private def recBase1 : Plan P [] [.int] :=
  .values (.cons (.cons (int 1) .nil) .nil)

private def recCol0 : Expr P [.row [.int], .rel [.int]] .int :=
  .var (.here .here)

-- `WITH RECURSIVE t(n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM t WHERE n < 5) SELECT * FROM t`
private def recCount5 : Plan P [] [.int] :=
  .letRec true recBase1
    (.project (.filter (.relRef .here) (call2 (.lt .int) recCol0 (int 5)))
      (.cons (call2 .add recCol0 (int 1)) .nil))
    (.relRef .here)

#guard run recCount5 = some [["1"], ["2"], ["3"], ["4"], ["5"]]

-- `WITH RECURSIVE t(n) AS (VALUES (1) UNION SELECT CASE WHEN n = 1 THEN 2 ELSE 1 END FROM t) SELECT * FROM t`
private def recCycleUnion : Plan P [] [.int] :=
  .letRec false recBase1
    (.project (.relRef .here)
      (.cons (.ite (.eq recCol0 (int 1)) (int 2) (int 1)) .nil))
    (.relRef .here)

#guard run recCycleUnion = some [["1"], ["2"]]

-- Non-terminating `UNION ALL` cycle hits `.error .outOfFuel` at small fuel
private def recInfinite : Plan P [] [.int] :=
  .letRec true recBase1 (.relRef .here) (.relRef .here)

#guard exec ({} : Postgres.Env) db .nil recInfinite 5 matches .error .outOfFuel

-- Errors in `base`, `step`, and `body` return `.error .sql`
private def recErrBase : Plan P [] [.int] :=
  .letRec true (.values (.cons (.cons boom .nil) .nil)) (.values .nil) (.relRef .here)

private def recErrStep : Plan P [] [.int] :=
  .letRec true recBase1
    (.project (.relRef .here) (.cons boom .nil))
    (.relRef .here)

private def recErrBody : Plan P [] [.int] :=
  .letRec true recBase1 (.values .nil)
    (.project (.relRef .here) (.cons boom .nil))

#guard exec ({} : Postgres.Env) db .nil recErrBase matches .error .sql
#guard exec ({} : Postgres.Env) db .nil recErrStep matches .error .sql
#guard exec ({} : Postgres.Env) db .nil recErrBody matches .error .sql

-- Static analyses on `letRec`
#guard recCount5.errorFree = false
#guard recCount5.deterministic = false
#guard notNulls (.letRec true recBase1 (.values .nil)
    (.values (.cons (.cons (int 7) .nil) .nil))) = [true]

/-! ## Regression tests: `divN` bounds, `addIntervalToTimestamp` overflow, temporal parsing -/

-- `divN` enforces PostgreSQL `NUMERIC` integer-digit bounds (H11)
#guard Postgres.evalOp {} .divN
  (.cons (some (.finite (10 ^ 131071) 0)) (.cons (some (.finite 1 10)) .nil)) matches .error ()

-- `addIntervalToTimestamp` checks intermediate month-addition range and `days * usecPerDay` int64 overflow (M8)
#guard Postgres.addIntervalToTimestamp 0 ⟨0, 107000000, -9000000000000000000⟩ = none
#guard Postgres.addIntervalToTimestamp 0 ⟨3600000, 0, -9000000000000000000⟩ = none
#guard Postgres.evalOp {} .timestampAddInterval
  (.cons (some (0 : Int)) (.cons (some ⟨0, 107000000, -9000000000000000000⟩) .nil)) matches .error ()
#guard Postgres.evalOp {} .timestampAddInterval
  (.cons (some (0 : Int)) (.cons (some ⟨3600000, 0, -9000000000000000000⟩) .nil)) matches .error ()

-- Temporal literal parsing: `HH:MM`, multiple spaces, and > 6 fractional digits rounded half to even (`rint`, PG `datetime.c`)
#guard (Postgres.parseTimestamp "2020-01-01 12:30").map Postgres.formatTimestamp = some "2020-01-01 12:30:00"
#guard (Postgres.parseTimestamp "2020-01-01  12:00:00").map Postgres.formatTimestamp = some "2020-01-01 12:00:00"
#guard (Postgres.parseTimestamptz 0 "2020-01-01  12:00:00+00").map Postgres.formatTimestamptz = some "2020-01-01 12:00:00+00"
#guard (Postgres.parseTimestamp "2020-01-01 12:00:00.1234567").map Postgres.formatTimestamp = some "2020-01-01 12:00:00.123457"
#guard (Postgres.parseTimestamp "2020-01-01 23:59:59.9999995").map Postgres.formatTimestamp = some "2020-01-02 00:00:00"
-- Half-to-even (`rint`): `.0000005` rounds to `0` (even), `.0000015` rounds to `2` (even)
#guard (Postgres.parseTime "00:00:00.0000005").map Postgres.formatTime = some "00:00:00"
#guard (Postgres.parseTime "00:00:00.0000015").map Postgres.formatTime = some "00:00:00.000002"
-- `time_overflows` (`date.c`) checks `hh == 24` against rounded `fsec`
#guard (Postgres.parseTimestamp "2020-01-01 24:00:00.0000001").map Postgres.formatTimestamp = some "2020-01-02 00:00:00"
#guard (Postgres.parseTime "24:00:00.0000004").map Postgres.formatTime = some "24:00:00"
#guard Postgres.parseTime "24:00:00.0000006" = none
#guard Postgres.parseTimestamp "2020-01-01 24:00:00.0000006" = none
-- `parseTime` accepts ISO `'T'`/`'t'` date-time separators
#guard (Postgres.parseTime "2024-01-01T12:00:00").map Postgres.formatTime = some "12:00:00"
#guard (Postgres.parseTime "2024-01-01t12:34:56.5").map Postgres.formatTime = some "12:34:56.5"
-- `parseTimestamptz` checks UTC bounds after applying offset (so local 4714-11-23 BC at `-01` is valid UTC 4714-11-24 BC)
#guard (Postgres.parseTimestamptz 0 "4714-11-23 23:30:00-01 BC").map Postgres.formatTimestamptz =
  some "4714-11-24 00:30:00+00 BC"
#guard Postgres.parseTimestamptz 0 "4714-11-23 22:30:00-01 BC" = none
-- `timestamptz ± interval` checks UTC bounds, not local wall-clock bounds
#guard (Postgres.evalOp { tzOffsetSec := 3600 } .timestamptzAddInterval
  (.cons (some Postgres.tsMaxUsec) (.cons (some ⟨0, 0, 0⟩) .nil))).toOption ==
  some (some Postgres.tsMaxUsec)
#guard (Postgres.evalOp { tzOffsetSec := -3600 } .timestamptzAddInterval
  (.cons (some Postgres.tsMinUsec) (.cons (some ⟨0, 0, 0⟩) .nil))).toOption ==
  some (some Postgres.tsMinUsec)
#guard (Postgres.evalOp { tzOffsetSec := 3600 } .timestamptzSubInterval
  (.cons (some Postgres.tsMaxUsec) (.cons (some ⟨0, 0, 0⟩) .nil))).toOption ==
  some (some Postgres.tsMaxUsec)
-- `selectDivScale` never drops below `max(sa, sb)` even when `max(sa, sb) > 1000` (PG `numeric.c`)
#guard Postgres.selectDivScale 1 1500 1 0 = 1500
#guard (Postgres.evalOp {} .divN
  (.cons (some (.finite 1 1500)) (.cons (some (.finite 1 0)) .nil))).toOption =
  some (some (.finite 1 1500))

-- `addIntervalToTimestamptz`: intermediate UTC range check after calendar shift, exact day arithmetic
#guard Postgres.addIntervalToTimestamptz 0 Postgres.tsMinUsec ⟨0, -1, 86400000000⟩ = none
#guard Postgres.addIntervalToTimestamptz 0 Postgres.tsMaxUsec ⟨0, 1, -86400000000⟩ = none
#guard (Postgres.addIntervalToTimestamptz 0 Postgres.tsMinUsec ⟨0, 107000000, 0⟩).isSome = true

-- Wave 6A-1: `Postgres.opEnvIndependent`, `Postgres.constFoldOp`, `Postgres.opErrorFreeArgs`
#guard Postgres.opEnvIndependent .add = true
#guard Postgres.opEnvIndependent .concat = true
#guard Postgres.opEnvIndependent .timestamptzAddInterval = false
#guard Postgres.opEnvIndependent .timestampToTimestamptz = false
#guard (Postgres.constFoldOp .div (.cons (some (10 : Int64)) (.cons (some (2 : Int64)) .nil)) == some (some (5 : Int64)))
#guard (Postgres.constFoldOp .div (.cons (some (10 : Int64)) (.cons (some (0 : Int64)) .nil))).isNone
#guard (Postgres.constFoldOp .upper (.cons (some "abc") .nil) == some (some "ABC"))
#guard (Postgres.constFoldOp .timestamptzAddInterval (.cons (some (0 : Int)) (.cons (some ⟨0, 0, 0⟩) .nil))).isNone
#guard Postgres.opErrorFreeArgs .div (.cons none (.cons (some (some (2 : Int64))) .nil)) = true
#guard Postgres.opErrorFreeArgs .div (.cons none (.cons (some (some (0 : Int64))) .nil)) = false
#guard Postgres.opErrorFreeArgs .div (.cons none (.cons (some (some (-1 : Int64))) .nil)) = false
#guard Postgres.opErrorFreeArgs .mod (.cons none (.cons (some (some (-1 : Int64))) .nil)) = true
#guard Postgres.opErrorFreeArgs .mod (.cons none (.cons (some (some (0 : Int64))) .nil)) = false
#guard Postgres.opErrorFreeArgs .likeEscape (.cons none (.cons (some (some "a%")) (.cons (some (some "!")) .nil))) = true
#guard Postgres.opErrorFreeArgs .likeEscape (.cons none (.cons (some (some "a!")) (.cons (some (some "!")) .nil))) = false
#guard Postgres.opErrorFreeArgs .likeEscape (.cons none (.cons (some (some "a")) (.cons (some (some "!!")) .nil))) = false

end Sqlemma.Tests
