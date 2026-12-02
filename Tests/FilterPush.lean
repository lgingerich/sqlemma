import Sqlemma.Rewrite.Filter
import Tests.Filter
import Tests.Guards

/-!
# `#guard` tests of the filter pushdown below `distinct` and `project`

For each law of `Laws/FilterPush.lean`, both sides are evaluated with `exec` on
the inputs of `Tests/Filter.lean` (`NULL`s, duplicate rows, an empty input and a
row on which a predicate fails), over predicates that can and cannot fail. Each
rule is shown to fire on a match, agreeing with `exec`, and to return `none` on a
near miss.

The non-laws are pinned as counterexamples: below `distinct`, a predicate that
does not respect keys, on the `CI` dialect of `Tests/Guards.lean`, whose text
grouping keys ignore case; below `project`, a projected expression that fails on
a row the pushed filter rejects.
-/

namespace Sqlemma.Tests.FilterPush

open Sqlemma.Tests Sqlemma.Tests.Filter

/-! ## Below `distinct`: `σ[e](δ(p)) → δ(σ[e](p))` -/

-- Under `Postgres` every key class is one value, so the two sides agree, errors included.
#guard preds.all fun e => inputs.all fun p =>
  same (.filter (.distinct p) e) (.distinct (.filter p e))
-- The row on which `inv` fails survives `distinct`, so both sides fail.
#guard run (.filter (.distinct numsZ) inv) = none
#guard run (.distinct (.filter numsZ inv)) = none
#guard runBag (.filter (.distinct nums) gtOne) = some [["2"]]

#guard fires filterPushDistinct (.filter (.distinct nums) isOne) = some (some [["1"]])
#guard fires filterPushDistinct (.filter (.distinct numsZ) inv) = some none
#guard fires filterPushDistinctEquiv (.filter (.distinct nums) isOne) = some (some [["1"]])
#guard fires filterPushDistinctEquiv (.filter (.distinct numsZ) inv) = some none
-- Near misses: the filter is below `distinct` already, or there is no `distinct`.
#guard fires filterPushDistinct (.distinct (.filter nums isOne)) = none
#guard fires filterPushDistinct (.filter nums isOne) = none
#guard fires filterPushDistinctEquiv (.filter (.filter nums isOne) isOne) = none

/-! ### Non-injective keys -/

/-- One text column of `CI`. -/
abbrev T1 : Schema CI := [Postgres.Ty.text]

/-- A one-column `values` plan of `CI` of the given strings; `none` is `NULL`. -/
def ciVals (xs : List (Option String)) : Plan CI [] T1 :=
  .values (xs.foldr (fun x rs => .cons (.cons (.lit x) .nil) rs) .nil)

/-- Evaluate a `CI` plan; rows rendered as in `Tests/Guards.lean`, sorted. -/
def ciRun {s : Schema CI} (p : Plan CI [] s) : Option (List (List String)) :=
  (render (s := s) (exec (D := CI) () ⟨fun _ => []⟩ .nil p)).map fun rows =>
    rows.mergeSort fun a b => decide (a ≤ b)

/-- `'a'` and `'A'`: one key class under `CI`, two values. -/
def aA : Plan CI [] T1 := ciVals [some "a", some "A"]
/-- The same rows in the other order, so that `exec`'s `distinct` keeps `'A'`. -/
def Aa : Plan CI [] T1 := ciVals [some "A", some "a"]

/-- The current text column. -/
def ciCol : Expr CI [.row T1] Postgres.Ty.text := .var (.here .here)

/-- `c₀ < 'a'`: exact comparison, true on `'A'` and false on `'a'`, so it does not
respect keys. -/
def ltA : Expr CI [.row T1] Postgres.Ty.bool :=
  .call (Postgres.Op.lt .text) (.cons ciCol (.cons (.lit (some "a")) .nil))

/-- `c₀ IS NOT DISTINCT FROM 'a'`: grouping equality, so it respects keys. -/
def ndA : Expr CI [.row T1] Postgres.Ty.bool := .notDistinct ciCol (.lit (some "a"))

-- Non-law at `Equiv`: `distinct` keeps `'a'` (the first row), which `c₀ < 'a'` rejects,
-- while the pushed filter keeps `'A'` before `distinct` sees it. The two sides differ.
#guard ciRun (.filter (.distinct aA) ltA) = some []
#guard ciRun (.distinct (.filter aA ltA)) = some [["A"]]
-- This is still `Refines`: the rewrite's result is the original's under the other
-- representative of the key class, which `eval` also allows.
#guard ciRun (.filter (.distinct Aa) ltA) = some [["A"]]
#guard ltA.respectsKeys = false
#guard (filterPushDistinct (.filter (.distinct aA) ltA)).isSome
#guard (filterPushDistinctEquiv (.filter (.distinct aA) ltA)).isNone
-- A key-respecting predicate has one truth value per key class: the sides agree, and the
-- `Equiv` rule fires (`CI`'s Boolean keys are injective).
#guard ndA.respectsKeys = true
#guard CI.keyIsId Postgres.Ty.bool = true
#guard ciRun (.filter (.distinct aA) ndA) = some [["a"]]
#guard ciRun (.distinct (.filter aA ndA)) = some [["a"]]
#guard (filterPushDistinctEquiv (.filter (.distinct aA) ndA)).isSome
/-- `TRUE IS NOT DISTINCT FROM TRUE` over a Boolean row of `noId`, whose keys are
never declared injective: it respects keys. -/
def noIdNd : Expr noId [.row [Postgres.Ty.bool]] Postgres.Ty.bool :=
  let t : Expr noId [.row [Postgres.Ty.bool]] Postgres.Ty.bool := .lit (vb true)
  .notDistinct t t

-- Without injective Boolean keys the `Equiv` rule does not fire, even on a predicate that
-- respects keys.
#guard noIdNd.respectsKeys = true
#guard (filterPushDistinctEquiv (.filter (.distinct (.values .nil)) noIdNd)).isNone
#guard (filterPushDistinct (.filter (.distinct (.values .nil)) noIdNd)).isSome

/-! ## Below `project`: `σ[e](π[es](p)) → π[es](σ[e[es]](p))` -/

/-- Two integer columns. -/
abbrev I2 : Schema P := [.int, .int]

/-- `c₀, COALESCE(c₀, 0)`: never fails. -/
def safeEs : Exprs P [.row I1] I2 := .cons c0 (.cons (.coalesce c0 (int 0)) .nil)
/-- `c₀, 1 / c₀`: fails on zero. -/
def riskyEs : Exprs P [.row I1] I2 := .cons c0 (.cons (call2 .div (int 1) c0) .nil)

/-- Predicates over the projected row: on the first column, on the second, on both,
and one that fails on a zero in the first. -/
def preds2 : List (Expr P [.row I2] .bool) :=
  [.eq c0 (int 1), call2 (.ne .int) c0 (int 0), call2 (.gt .int) c1 (int 0), .isNull c1,
    .eq c1 c0, .eq (call2 .div (int 1) c0) (int 1), bool true]

/-- Both sides of the pushdown below `project`. -/
def pushed (p : Plan P [] I1) (es : Exprs P [.row I1] I2) (e : Expr P [.row I2] .bool) :
    Plan P [] I2 × Plan P [] I2 :=
  (.filter (.project p es) e, .project (.filter p (e.subst (Sub.ofExprs es))) es)

-- `Equiv` when `es` cannot fail, whatever the predicate does.
#guard safeEs.errorFree
#guard preds2.all fun e => inputs.all fun p => let (a, b) := pushed p safeEs e; same a b
-- `RefinesRemoveErr` when `es` can fail: the sides differ only where the original fails,
-- and on some case the original fails while the rewrite succeeds.
#guard !riskyEs.errorFree
#guard differOnError (preds2.flatMap fun e => inputs.map fun p => pushed p riskyEs e)

-- Non-law at `Equiv`: `1 / c₀` fails on the zero, which `c₀ <> 0` rejects and which the
-- predicate does not read otherwise. The original projects every row and fails; the
-- rewrite drops the zero first and succeeds.
#guard run (pushed numsZ riskyEs (call2 (.ne .int) c0 (int 0))).1 = none
#guard runBag (pushed numsZ riskyEs (call2 (.ne .int) c0 (int 0))).2 =
  some [["1", "1"], ["1", "1"], ["2", "0"]]
-- A predicate that reads the failing column fails on both sides.
#guard run (pushed numsZ riskyEs (.isNull c1)).1 = none
#guard run (pushed numsZ riskyEs (.isNull c1)).2 = none

#guard fires filterPushProject (.filter (.project numsZ riskyEs) (call2 (.ne .int) c0 (int 0))) =
  some (some [["1", "1"], ["1", "1"], ["2", "0"]])
#guard fires filterPushProjectEquiv (.filter (.project nums safeEs) (.isNull c0)) =
  some (some [["NULL", "0"]])
#guard fires filterPushProjectEquiv (.filter (.project numsZ riskyEs) (call2 (.ne .int) c0 (int 0)))
  = none
-- Near misses: a `project` with no filter above it, a filter below the `project`.
#guard fires filterPushProject (.project nums safeEs) = none
#guard fires filterPushProject (.project (.filter nums isOne) safeEs) = none
#guard fires filterPushProjectEquiv (.filter nums isOne) = none

/-! ### `Sub.ofExprs` -/

-- Substituting reads each projected column as its expression: `c₁ = 1` over
-- `(c₀, 1 / c₀)` is `1 / c₀ = 1` over the input, errors included.
#guard ((Expr.eq c1 (int 1) : Expr P [.row I2] .bool).subst (Sub.ofExprs riskyEs)).errorFree = false
#guard inputs.all fun p =>
  same (.filter p ((Expr.eq c1 (int 1) : Expr P [.row I2] .bool).subst (Sub.ofExprs riskyEs)))
    (.filter p (.eq (call2 .div (int 1) c0) (int 1)))
#guard runBag (.filter nums ((Expr.eq c1 (int 1) : Expr P [.row I2] .bool).subst (Sub.ofExprs riskyEs)))
  = some [["1"], ["1"]]
-- A predicate on the second column of `(c₀, COALESCE(c₀, 0))` reads the `COALESCE`.
#guard runBag (.filter nums ((Expr.eq c1 (int 0) : Expr P [.row I2] .bool).subst (Sub.ofExprs safeEs)))
  = some [["NULL"]]

end Sqlemma.Tests.FilterPush
