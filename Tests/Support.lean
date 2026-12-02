import Sqlemma.Core.Subst
import Sqlemma.Rewrite.Rule
import Tests.Guards

/-!
# Shared helpers of the law tests

What `Tests/Filter.lean`, `Tests/FilterPush.lean`, `Tests/Project.lean` and
`Tests/JoinUnionDistinct.lean` evaluate both sides of a law on: one-column inputs
with `NULL`s, duplicate rows, an empty input and a row that fails; predicates that
can and cannot fail; join conditions and predicates over a join of two such
inputs; projections that can and cannot fail. And how they compare the sides: as
bags, errors included, or differing only where the original fails.
-/

namespace Sqlemma.Tests.Support

open Sqlemma.Tests

/-! ## Inputs and predicates -/

/-- One integer column. -/
abbrev I1 : Schema P := [.int]

/-- A one-column `values` plan of the given integers; `none` is `NULL`. -/
def vals (xs : List (Option Int)) : Plan P [] I1 :=
  .values (xs.foldr (fun x rs => .cons (.cons (.lit (x.bind vi)) .nil) rs) .nil)

/-- Duplicates and a `NULL`; no zero. -/
def nums : Plan P [] I1 := vals [some 1, some 2, none, some 1]
/-- `nums` with a zero, on which `inv` fails. -/
def numsZ : Plan P [] I1 := vals [some 1, some 2, none, some 1, some 0]
/-- The empty input. -/
def none0 : Plan P [] I1 := .values .nil
/-- An input that fails. -/
def boomP : Plan P [] I1 := .values (.cons (.cons boom .nil) .nil)

def inputs : List (Plan P [] I1) := [nums, numsZ, none0, boomP]

/-- `c₀ = 1`: `TRUE`, `FALSE` or `NULL`; never fails. -/
def isOne : Expr P [.row I1] .bool := .eq c0 (int 1)
/-- `c₀ > 1`: never fails. -/
def gtOne : Expr P [.row I1] .bool := call2 (.gt .int) c0 (int 1)
/-- `c₀ <> 0`: never fails, and rejects the row on which `inv` fails. -/
def nonZero : Expr P [.row I1] .bool := call2 (.ne .int) c0 (int 0)
/-- `1 / c₀ = 1`: fails on zero. -/
def inv : Expr P [.row I1] .bool := .eq (call2 .div (int 1) c0) (int 1)

def safePreds : List (Expr P [.row I1] .bool) := [isOne, gtOne, nonZero, bool true, null .bool]
def preds : List (Expr P [.row I1] .bool) := safePreds ++ [inv]

/-! ## Comparing the two sides -/

/-- The two sides agree as bags, errors included. -/
def same {s s' : Schema P} (p : Plan P [] s) (q : Plan P [] s') : Bool := runBag p == runBag q

/-- Over all (original, rewritten) cases, the two sides differ only where the
original fails, and on some case the original fails while the rewrite succeeds:
the law holds at `RefinesRemoveErr` on these cases, and not at `Equiv`. -/
def differOnError {s : Schema P} (cases : List (Plan P [] s × Plan P [] s)) : Bool :=
  (cases.all fun (p, q) => (run p).isNone || same p q) &&
    cases.any fun (p, q) => (run p).isNone && (run q).isSome

/-- What a rule makes of a plan, evaluated as a bag, paired with its certified
guarantee; `none` if it does not fire. -/
def fires {s : Schema P} (r : Rule P) (p : Plan P [] s) :
    Option (Option (List (List String)) × Guarantee) :=
  (r p).map fun (q, g) => (runBag q, g)

/-- Every ordered pair of elements of `xs`. -/
def pairsOf {α : Type} (xs : List α) : List (α × α) := xs.flatMap fun x => xs.map (x, ·)

/-! ## Joins of two inputs -/

/-- Columns of a join of two `I1` inputs. -/
def jl : Expr P [.row (I1 ++ I1)] .int := c0
def jr : Expr P [.row (I1 ++ I1)] .int := c1

/-- A predicate over one input, read on the join's left or right column. -/
def onLeft (e : Expr P [.row I1] .bool) : Expr P [.row (I1 ++ I1)] .bool :=
  e.rename (Ren.mapHead (Col.inl (b := I1)))
def onRight (e : Expr P [.row I1] .bool) : Expr P [.row (I1 ++ I1)] .bool :=
  e.rename (Ren.mapHead (Col.inr (a := I1)))

/-- Join conditions: an equi-join, a cross join, and one that fails on a zero on the left. -/
def eqLR : Expr P [.row (I1 ++ I1)] .bool := .eq jl jr
def joinConds : List (Expr P [.row (I1 ++ I1)] .bool) := [eqLR, bool true, onLeft inv]

/-- Join predicates that cannot fail: on the left, on the right, on both. -/
def safeJoinPreds : List (Expr P [.row (I1 ++ I1)] .bool) :=
  [onLeft isOne, onRight gtOne, call2 (.lt .int) jl jr, bool true]

/-! ## Projections -/

/-- Two integer columns. -/
abbrev I2 : Schema P := [.int, .int]

/-- `c₀, COALESCE(c₀, 0)`: never fails. -/
def safeEs : Exprs P [.row I1] I2 := .cons c0 (.cons (.coalesce c0 (int 0)) .nil)
/-- `c₀, 1 / c₀`: the second fails on zero. -/
def riskyEs : Exprs P [.row I1] I2 := .cons c0 (.cons (call2 .div (int 1) c0) .nil)

end Sqlemma.Tests.Support
