import Sqlemma.Core.Exec
import Sqlemma.Dialects.Postgres
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join

/-!
# `#guard` tests of `exec` and rewrite rules

Each constructor is pinned on `NULL`s, duplicates, empty inputs and erroring rows
(`SPEC.md` §6.6). The conformance suites barely exercise errors, so the error
cases here are the main evidence for the reading of `SPEC.md` §6.3.

Each rewrite rule is tested for firing, near misses, bag agreement under `exec`
across `NULL`s, duplicates and empty tables, and error-removal counterexamples.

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

def showVal : (t : Postgres.Ty) → Option (Postgres.Val t) → String
  | _, none => "NULL"
  | .int, some x => toString (Int64.toInt x)
  | .text, some x => x
  | .bool, some x => toString (α := Bool) x

def showRow : {s : Schema P} → Row P s → List String
  | [], .nil => []
  | t :: _, .cons x xs => showVal t x :: showRow xs

/-- Rows rendered as strings, or `none` for an error. -/
def render {s : Schema P} : Except Unit (List (Row P s)) → Option (List (List String))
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
  render (exec () db .nil p)

def runQ {s : Schema P} (q : Query P s) : Option (List (List String)) :=
  render (execQ () db q)

/-- Evaluate one closed expression, as a one-column `values` plan. -/
def runE {t : Postgres.Ty} (e : Expr P [] t) : Option (List (List String)) :=
  run (.values (.cons (.cons e .nil) .nil))

def int {Γ : Ctx P} (n : Int) : Expr P Γ .int := .lit (vi n)
def txt {Γ : Ctx P} (s : String) : Expr P Γ .text := .lit (vt s)
def bool {Γ : Ctx P} (b : Bool) : Expr P Γ .bool := .lit (vb b)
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

/-! ## Queries -/

def q (order : List (SortKey IT)) (fetch : Option Nat) (offset : Nat) : Query P [.int, .text] where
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

/-! ## Static analyses & rewrite rules (M1 Step 4) -/

/-- Compare rendered bags up to row order by sorting rendered rows lexicographically. -/
def runBag {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (run p).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

def scanT : Plan P [] IT := .scan tT

-- `Expr.errorFree` static check
#guard (Expr.eq (c0 : Expr P [.row IT] .int) (int 1)).errorFree = true
#guard (Expr.and (Expr.isNull (c1 : Expr P [.row IT] .text))
  (call2 (.lt .int) c0 (int 5))).errorFree = true
#guard (call2 .concat (c1 : Expr P [.row IT] .text) (txt "!")).errorFree = true
#guard (boomB (Γ := [.row IT])).errorFree = false
#guard (call2 .add (c0 : Expr P [.row IT] .int) (int 1)).errorFree = false
#guard (Expr.ite (bool true) (c0 : Expr P [.row IT] .int) boom).errorFree = false

-- `filterSplit`, `filterSplitEquiv`, `filterMerge`: firing and near misses
def filterAndSafe : Plan P [] IT :=
  .filter scanT (.and (.eq c0 (int 1)) (.not (.isNull c1)))

def filterAndErrB : Plan P [] IT :=
  .filter scanT (.and (.eq c0 (int 1))
    (.eq (call2 .div (int 1) (call2 .sub (int 2) c0)) (int 1)))

#guard (filterSplit filterAndSafe).isSome = true
#guard (filterSplitEquiv filterAndSafe).isSome = true
#guard (filterSplit (.filter scanT (.eq c0 (int 1)))).isNone = true
#guard (filterSplit scanT).isNone = true

-- When `b` can error: `filterSplit` fires (`RefinesRemoveErr`), `filterSplitEquiv` does not (`Equiv`).
#guard (filterSplit filterAndErrB).isSome = true
#guard (filterSplitEquiv filterAndErrB).isNone = true

-- Counterexample: `filterSplit` removes an error on row `(2, NULL)` when `a` rejects it!
#guard run filterAndErrB = none
#guard (filterSplit filterAndErrB).bind run = some [["1", "a"], ["1", "a"]]

-- Bag agreement on `filterSplitEquiv` and round-trip `filterMerge`
#guard (filterSplitEquiv filterAndSafe).bind runBag = runBag filterAndSafe
#guard ((filterSplitEquiv filterAndSafe).bind filterMerge).bind runBag = runBag filterAndSafe
#guard (filterSplitEquiv (.filter (.scan tE) (.and (.eq c0 (int 1)) (.isNull c1)))).bind runBag =
  some []

-- `filterMerge` refuses when outer predicate can error, or when input is not stacked filters
#guard ((filterSplit filterAndErrB).bind filterMerge).isNone = true
#guard (filterMerge filterAndSafe).isNone = true
#guard (filterMerge scanT).isNone = true

-- `joinComm`: firing, near misses, bag & error agreement, column-order preservation
def joinNonEmpty : Plan P [] (IT ++ IT) := selfJoin (.eq key0 key2)
def joinWithErr : Plan P [] (IT ++ IT) :=
  selfJoin (.eq (call2 .div (int 1) (call2 .sub (int 2) key0)) (int 1))

#guard (joinComm joinNonEmpty).isSome = true
#guard (joinComm scanT).isNone = true
#guard (joinComm joinNonEmpty).bind runBag = runBag joinNonEmpty
#guard (joinComm (selfJoin (.notDistinct key0 key2))).bind runBag =
  runBag (selfJoin (.notDistinct key0 key2))
#guard (joinComm (.join .inner (.scan tE) (.scan tT) (bool true))).bind runBag = some []
-- `joinComm` preserves errors unconditionally (`Equiv`)
#guard run joinWithErr = none
#guard (joinComm joinWithErr).bind run = none

-- `joinAssocRight`, `joinAssocRightEquiv`, `joinAssocLeft`, `joinAssocLeftEquiv`
abbrev T1 : Schema P := [.int]
abbrev T2 : Schema P := [.int]
abbrev T3 : Schema P := [.int]

def p1 : Plan P [] T1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil)
    (.cons (.cons (null .int) .nil) (.cons (.cons (int 1) .nil) .nil))))
def p2 : Plan P [] T2 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil)
    (.cons (.cons (null .int) .nil) .nil)))
def p3 : Plan P [] T3 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 3) .nil) .nil))
def pEmpty1 : Plan P [] T1 := .values .nil

-- Column helpers for `(T1 ++ T2) ++ T3` and `T1 ++ (T2 ++ T3)` (all 3 columns are `.int`)
def colL0 : Expr P [.row ((T1 ++ T2) ++ T3)] .int := .var (.here .here)
def colL1 : Expr P [.row ((T1 ++ T2) ++ T3)] .int := .var (.here (.there .here))
def colL2 : Expr P [.row ((T1 ++ T2) ++ T3)] .int := .var (.here (.there (.there .here)))
def colR0 : Expr P [.row (T1 ++ (T2 ++ T3))] .int := .var (.here .here)
def colR1 : Expr P [.row (T1 ++ (T2 ++ T3))] .int := .var (.here (.there .here))
def colR2 : Expr P [.row (T1 ++ (T2 ++ T3))] .int := .var (.here (.there (.there .here)))

-- Safe left-nested join: `(p1 ⋈[c0 = c1] p2) ⋈[c1 = c2] p3`
def leftNestedSafe : Plan P [] ((T1 ++ T2) ++ T3) :=
  .join .inner (.join .inner p1 p2 (.eq c0 c1)) p3 (.eq colL1 colL2)

-- Near miss: outer condition mentions `p1` (`colL0 = colL2`), so `dropLeftAssoc` fails
def leftNestedCoupled : Plan P [] ((T1 ++ T2) ++ T3) :=
  .join .inner (.join .inner p1 p2 (.eq c0 c1)) p3 (.eq colL0 colL2)

-- Erroring inner condition `1 / (2 - c1) = 1` with outer condition `c1 = c2` (`c1 = 2` doesn't match `p3`)
def leftNestedErrInner : Plan P [] ((T1 ++ T2) ++ T3) :=
  .join .inner
    (.join .inner p1 p2 (.eq (call2 .div (int 1) (call2 .sub (int 2) c1)) (int 1)))
    p3
    (.eq colL1 colL2)

-- Erroring outer condition `1 / (2 - c1) = 1` (must NOT move inward!)
def leftNestedErrOuter : Plan P [] ((T1 ++ T2) ++ T3) :=
  .join .inner
    (.join .inner p1 p2 (.eq c0 (int 1)))
    p3
    (.eq (call2 .div (int 1) (call2 .sub (int 2) colL1)) (int 1))

#guard (joinAssocRight leftNestedSafe).isSome = true
#guard (joinAssocRightEquiv leftNestedSafe).isSome = true
#guard (joinAssocRight leftNestedSafe).bind runBag = runBag leftNestedSafe
#guard (joinAssocRightEquiv leftNestedSafe).bind runBag = runBag leftNestedSafe
#guard (joinAssocRight (.join .inner (.join .inner pEmpty1 p2 (.eq c0 c1)) p3 (.eq colL1 colL2))).bind runBag =
  some []
-- Near misses
#guard (joinAssocRight leftNestedCoupled).isNone = true
#guard (joinAssocRightEquiv leftNestedCoupled).isNone = true
#guard (joinAssocRight leftNestedErrOuter).isNone = true
#guard (joinAssocRightEquiv leftNestedErrOuter).isNone = true
#guard (joinAssocRight scanT).isNone = true
-- Erroring inner condition: `joinAssocRight` fires (`RefinesRemoveErr`), `joinAssocRightEquiv` refuses (`Equiv`)
#guard (joinAssocRight leftNestedErrInner).isSome = true
#guard (joinAssocRightEquiv leftNestedErrInner).isNone = true
-- Counterexample: `leftNestedErrInner` errors (on `c1 = 2`), while right-associated plan filters `c1 = 2` out first!
#guard run leftNestedErrInner = none
#guard (joinAssocRight leftNestedErrInner).bind runBag =
  some [["1", "1", "1"], ["1", "1", "1"], ["2", "1", "1"], ["NULL", "1", "1"]]

-- Safe right-nested join: `p1 ⋈[c0 = c1] (p2 ⋈[c1 = c2] p3)`
def rightNestedSafe : Plan P [] (T1 ++ (T2 ++ T3)) :=
  .join .inner p1 (.join .inner p2 p3 (.eq c0 c1)) (.eq colR0 colR1)

-- Near miss: outer condition mentions `p3` (`colR0 = colR2`)
def rightNestedCoupled : Plan P [] (T1 ++ (T2 ++ T3)) :=
  .join .inner p1 (.join .inner p2 p3 (.eq c0 c1)) (.eq colR0 colR2)

-- Erroring inner condition `1 / (2 - c0) = 1` with outer condition `c0 = c1` where `p1` only has `1`
def p1Only1 : Plan P [] T1 := .values (.cons (.cons (int 1) .nil) .nil)
def rightNestedErrInner : Plan P [] (T1 ++ (T2 ++ T3)) :=
  .join .inner p1Only1
    (.join .inner p2 p3 (.eq (call2 .div (int 1) (call2 .sub (int 2) c0)) (int 1)))
    (.eq colR0 colR1)

-- Erroring outer condition (must NOT move inward!)
def rightNestedErrOuter : Plan P [] (T1 ++ (T2 ++ T3)) :=
  .join .inner p1 (.join .inner p2 p3 (.eq c0 (int 1)))
    (.eq (call2 .div (int 1) (call2 .sub (int 2) colR0)) (int 1))

#guard (joinAssocLeft rightNestedSafe).isSome = true
#guard (joinAssocLeftEquiv rightNestedSafe).isSome = true
#guard (joinAssocLeft rightNestedSafe).bind runBag = runBag rightNestedSafe
#guard (joinAssocLeftEquiv rightNestedSafe).bind runBag = runBag rightNestedSafe
#guard (joinAssocLeft (.join .inner pEmpty1 (.join .inner p2 p3 (.eq c0 c1)) (.eq colR0 colR1))).bind runBag =
  some []
-- Near misses
#guard (joinAssocLeft rightNestedCoupled).isNone = true
#guard (joinAssocLeftEquiv rightNestedCoupled).isNone = true
#guard (joinAssocLeft rightNestedErrOuter).isNone = true
#guard (joinAssocLeftEquiv rightNestedErrOuter).isNone = true
#guard (joinAssocLeft scanT).isNone = true
-- Erroring inner condition: `joinAssocLeft` fires (`RefinesRemoveErr`), `joinAssocLeftEquiv` refuses (`Equiv`)
#guard (joinAssocLeft rightNestedErrInner).isSome = true
#guard (joinAssocLeftEquiv rightNestedErrInner).isNone = true
-- Counterexample: `rightNestedErrInner` errors (on `p2` row `2`), while left-associated plan filters `c0 = c1` (`1 = 2` false) first!
#guard run rightNestedErrInner = none
#guard (joinAssocLeft rightNestedErrInner).bind runBag =
  some [["1", "1", "1"], ["1", "1", "3"]]

end Sqlemma.Tests
