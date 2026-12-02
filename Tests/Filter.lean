import Sqlemma.Rewrite.Filter
import Tests.Support

/-!
# `#guard` tests of the filter laws and rules

For each law of `Laws/Filter.lean`, of `Laws/FilterPartition.lean` and of the join
pushdowns of `Laws/FilterPush.lean`, both sides are evaluated with `exec` on the
inputs of `Tests/Support.lean`: `NULL`s, duplicate rows, an empty input and a row
on which a predicate fails, over predicates that can and cannot fail. A law that
is `Equiv` only under a side condition is shown to differ only where the original
fails, and to remove an error on some case. Each of these rules of
`Rewrite/Filter.lean` is shown to fire on a match, agreeing with `exec`, and to
return `none` on a near miss.

The non-laws that explain the side conditions are pinned as counterexamples.
-/

namespace Sqlemma.Tests.Filter

open Sqlemma.Tests Sqlemma.Tests.Support

/-! ## Split and merge: `σ[a ∧ b](p) ↔ σ[b](σ[a](p))`, on the base table -/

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
