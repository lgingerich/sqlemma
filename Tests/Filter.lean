import Sqlemma.Rewrite.Filter
import Tests.Guards

/-!
# `#guard` tests of the filter laws and rules

For each filter law of `Laws/Filter.lean`, both sides are evaluated with `exec`
on inputs with `NULL`s, duplicate rows, an empty input and a row on which a
predicate fails, over predicates that can and cannot fail. A law that is `Equiv`
only under a side condition is shown to differ only where the original fails,
and to remove an error on some case.
Each rule of `Rewrite/Filter.lean` added with these laws is shown to fire on a
match, agreeing with `exec`, and to return `none` on a near miss.

The non-laws that explain the side conditions are pinned as counterexamples.
-/

namespace Sqlemma.Tests.Filter

open Sqlemma.Tests

/-! ## Helpers -/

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

/-- The two sides agree as bags, errors included. -/
def same {s s' : Schema P} (p : Plan P [] s) (q : Plan P [] s') : Bool := runBag p == runBag q

/-- Over all (original, rewritten) cases, the two sides differ only where the
original fails, and on some case the original fails while the rewrite succeeds:
the law holds at `RefinesRemoveErr` on these cases, and not at `Equiv`. -/
def differOnError {s : Schema P} (cases : List (Plan P [] s × Plan P [] s)) : Bool :=
  (cases.all fun (p, q) => (run p).isNone || same p q) &&
    cases.any fun (p, q) => (run p).isNone && (run q).isSome

/-- What a rule makes of a plan, evaluated as a bag; `none` if it does not fire. -/
def fires {s : Schema P} (r : Rule P) (p : Plan P [] s) : Option (Option (List (List String))) :=
  (r p).map runBag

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

/-- Every ordered pair of elements of `xs`. -/
def pairsOf {α : Type} (xs : List α) : List (α × α) := xs.flatMap fun x => xs.map (x, ·)

/-! ## Commuting stacked filters: `σ[b](σ[a](p)) → σ[a](σ[b](p))` -/

-- `Equiv` when both predicates cannot fail.
#guard inputs.all fun p => (pairsOf safePreds).all fun (a, b) =>
  same (.filter (.filter p a) b) (.filter (.filter p b) a)
-- `RefinesRemoveErr` when only the inner `a` can fail: differ only where the original fails.
#guard differOnError (inputs.flatMap fun p => safePreds.map fun b =>
  ((.filter (.filter p inv) b : Plan P [] I1), (.filter (.filter p b) inv)))
-- On `numsZ`, `c₀ > 1` rejects the zero first after commuting: the error is removed.
#guard run (.filter (.filter numsZ inv) gtOne) = none
#guard runBag (.filter (.filter numsZ gtOne) inv) = some []

-- Non-law: an outer `b` that fails on a row the inner `a` rejects. The original is
-- `[1, 2, 1]` (the zero never reaches `b`); the commuted plan fails on it.
#guard runBag (.filter (.filter numsZ nonZero) inv) = some [["1"], ["1"]]
#guard run (.filter (.filter numsZ inv) nonZero) = none

-- `filterComm` checks the predicate that moves inward; `filterCommEquiv` both.
#guard fires filterComm (.filter (.filter numsZ inv) gtOne) = some (some [])
#guard fires filterComm (.filter (.filter numsZ nonZero) inv) = none
#guard fires filterComm (.filter numsZ inv) = none
#guard fires filterCommEquiv (.filter (.filter nums isOne) gtOne) =
  some (runBag (.filter (.filter nums isOne) gtOne))
#guard fires filterCommEquiv (.filter (.filter numsZ inv) gtOne) = none
#guard fires filterCommEquiv (.filter (.filter numsZ gtOne) inv) = none

/-! ## Literal predicates -/

-- `σ[TRUE](p) = p`, errors included.
#guard inputs.all fun p => same (.filter p (bool true)) p
#guard fires filterTrue (.filter nums (bool true)) = some (runBag nums)
#guard fires filterTrue (.filter boomP (bool true)) = some none
#guard fires filterTrue (.filter nums (bool false)) = none
#guard fires filterTrue (.filter nums (null .bool)) = none
#guard fires filterTrue (.filter nums (.not (bool false))) = none
#guard fires filterTrue nums = none

-- `σ[FALSE](p)` and `σ[NULL](p)` are empty unless `p` fails.
#guard [bool false, null .bool].all fun f => [nums, numsZ, none0].all fun p =>
  same (.filter p f) none0
-- Non-law at `Equiv`: over a failing input the original fails and `∅` does not.
#guard run (.filter boomP (bool false)) = none
#guard runBag none0 = some []
#guard differOnError (inputs.flatMap fun p =>
  [((.filter p (bool false) : Plan P [] I1), none0), (.filter p (null .bool), none0)])

#guard fires filterFalse (.filter boomP (bool false)) = some (some [])
#guard fires filterFalse (.filter nums (null .bool)) = some (some [])
#guard fires filterFalse (.filter nums (bool true)) = none
#guard fires filterFalse (.filter nums isOne) = none
#guard fires filterFalseEquiv (.filter nums (bool false)) = some (some [])
#guard fires filterFalseEquiv (.filter numsZ (null .bool)) = some (some [])
#guard fires filterFalseEquiv (.filter boomP (bool false)) = none
#guard fires filterFalseEquiv (.filter nums (bool true)) = none

/-! ## Through `UNION ALL` -/

-- `Equiv` unconditionally, errors in either input or the predicate included.
#guard preds.all fun e => (pairsOf inputs).all fun (l, r) =>
  same (.filter (.setOp .union true l r) e) (.setOp .union true (.filter l e) (.filter r e))
#guard run (.filter (.setOp .union true nums numsZ) inv) = none

#guard fires filterPushUnion (.filter (.setOp .union true nums nums) isOne) =
  some (some [["1"], ["1"], ["1"], ["1"]])
#guard fires filterPushUnion (.filter (.setOp .union false nums nums) isOne) = none
#guard fires filterPushUnion (.filter nums isOne) = none
#guard fires filterPushUnion (.setOp .union true nums nums) = none

/-! ## Into an inner join's condition: `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r` -/

/-- Join predicates to move into the condition: on the left, on the right, on both. -/
def safeJoinPreds : List (Expr P [.row (I1 ++ I1)] .bool) :=
  [onLeft isOne, onRight gtOne, call2 (.lt .int) jl jr, bool true]

-- `Equiv` when `e` cannot fail, whatever `c` does.
#guard safeJoinPreds.all fun e => joinConds.all fun c => (pairsOf inputs).all fun (l, r) =>
  same (.filter (.join .inner l r c) e) (.join .inner l r (.and c e))
-- Non-law: `e` fails on the pair `(0, 1)`, which `c` rejects. The original keeps
-- `(1, 1)` twice; the merged condition evaluates `e` on every pair and fails.
#guard runBag (.filter (.join .inner numsZ nums eqLR) (onLeft inv)) =
  some [["1", "1"], ["1", "1"], ["1", "1"], ["1", "1"]]
#guard run (.join .inner numsZ nums (.and eqLR (onLeft inv))) = none

#guard fires filterIntoJoin (.filter (.join .inner nums nums eqLR) (onRight gtOne)) =
  some (some [["2", "2"]])
#guard fires filterIntoJoin (.filter (.join .inner numsZ nums eqLR) (onLeft inv)) = none
#guard fires filterIntoJoin (.join .inner nums nums eqLR) = none

/-! ## Below one side of an inner join -/

-- `Equiv` when `e` and `c` cannot fail.
#guard safePreds.all fun e => [eqLR, bool true].all fun c => (pairsOf inputs).all fun (l, r) =>
  same (.filter (.join .inner l r c) (onLeft e)) (.join .inner (.filter l e) r c) &&
    same (.filter (.join .inner l r c) (onRight e)) (.join .inner l (.filter r e) c)
-- `RefinesRemoveErr` when `c` can fail: differ only where the original fails.
#guard differOnError ((pairsOf inputs).flatMap fun (l, r) => safePreds.map fun e =>
  ((.filter (.join .inner l r (onLeft inv)) (onLeft e) : Plan P [] (I1 ++ I1)),
    .join .inner (.filter l e) r (onLeft inv)))
#guard differOnError ((pairsOf inputs).flatMap fun (l, r) => safePreds.map fun e =>
  ((.filter (.join .inner l r (onRight inv)) (onRight e) : Plan P [] (I1 ++ I1)),
    .join .inner l (.filter r e) (onRight inv)))

-- Non-law: an `e` that fails on a left row while the right input is empty. The
-- join is empty, so the original never evaluates `e`; the pushed filter fails.
#guard runBag (.filter (.join .inner numsZ none0 eqLR) (onLeft inv)) = some []
#guard run (.join .inner (.filter numsZ inv) none0 eqLR) = none
#guard runBag (.filter (.join .inner none0 numsZ eqLR) (onRight inv)) = some []
#guard run (.join .inner none0 (.filter numsZ inv) eqLR) = none
-- Non-law at `Equiv`: `c` fails on the pair `(0, 1)`, whose left row `e` rejects.
-- The original fails; the pushed filter drops the zero first and succeeds.
#guard run (.filter (.join .inner numsZ nums (onLeft inv)) (onLeft nonZero)) = none
#guard runBag (.join .inner (.filter numsZ nonZero) nums (onLeft inv)) =
  some [["1", "1"], ["1", "1"], ["1", "1"], ["1", "1"], ["1", "2"], ["1", "2"],
    ["1", "NULL"], ["1", "NULL"]]

#guard fires filterPushJoinLeft (.filter (.join .inner numsZ nums (onLeft inv)) (onLeft nonZero)) =
  some (runBag (.join .inner (.filter numsZ nonZero) nums (onLeft inv)))
#guard fires filterPushJoinLeftEquiv
  (.filter (.join .inner numsZ nums (onLeft inv)) (onLeft nonZero)) = none
#guard fires filterPushJoinLeftEquiv (.filter (.join .inner nums nums eqLR) (onLeft isOne)) =
  some (runBag (.filter (.join .inner nums nums eqLR) (onLeft isOne)))
-- Near misses: a predicate on the right or on both sides, or one that can fail.
#guard fires filterPushJoinLeft (.filter (.join .inner nums nums eqLR) (onRight isOne)) = none
#guard fires filterPushJoinLeft (.filter (.join .inner nums nums eqLR) (call2 (.lt .int) jl jr)) = none
#guard fires filterPushJoinLeft (.filter (.join .inner numsZ none0 eqLR) (onLeft inv)) = none
#guard fires filterPushJoinRight (.filter (.join .inner nums nums eqLR) (onRight gtOne)) =
  some (some [["2", "2"]])
#guard fires filterPushJoinRight (.filter (.join .inner nums numsZ (onRight inv)) (onRight nonZero))
  = some (runBag (.join .inner nums (.filter numsZ nonZero) (onRight inv)))
#guard fires filterPushJoinRightEquiv
  (.filter (.join .inner nums numsZ (onRight inv)) (onRight nonZero)) = none
#guard fires filterPushJoinRightEquiv (.filter (.join .inner nums nums eqLR) (onRight gtOne)) =
  some (some [["2", "2"]])
#guard fires filterPushJoinRight (.filter (.join .inner nums nums eqLR) (onLeft isOne)) = none
#guard fires filterPushJoinRight (.filter (.join .inner none0 numsZ eqLR) (onRight inv)) = none
-- A predicate on no column pushes either way.
#guard (filterPushJoinLeft (.filter (.join .inner nums nums eqLR) (bool true))).isSome
#guard (filterPushJoinRight (.filter (.join .inner nums nums eqLR) (bool true))).isSome

/-! ## Ternary partition: `(σ[e](p) ∪ σ[¬e](p)) ∪ σ[e IS NULL](p) → p` -/

/-- The union of the rows of `p` where `e` is true, false and `NULL`. -/
def partition (p : Plan P [] I1) (e : Expr P [.row I1] .bool) : Plan P [] I1 :=
  .setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e))) (.filter p (.isNull e))

-- `Equiv` when `e` cannot fail (every Core plan is deterministic under `Postgres`).
#guard safePreds.all fun e => inputs.all fun p => same (partition p e) p
-- `RefinesRemoveErr` when `e` can fail: differ only where the partition fails.
#guard differOnError (inputs.map fun p => (partition p inv, p))
#guard run (partition numsZ inv) = none
#guard runBag numsZ = some [["0"], ["1"], ["1"], ["2"], ["NULL"]]

end Sqlemma.Tests.Filter
