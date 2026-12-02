import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.Distinct
import Sqlemma.Rewrite.Union
import Tests.Filter
import Tests.FilterPush
import Tests.Guards

/-!
# `#guard` tests of the join condition, union and distinct laws and rules

For each law of `Laws/Join.lean` (condition simplification), `Laws/Union.lean`
and `Laws/Distinct.lean`, both sides are evaluated with `exec` on the inputs of
`Tests/Filter.lean` (`NULL`s, duplicate rows, an empty input and a row on which an
expression fails). A law that is `Equiv` only under a side condition is shown to
differ only where the original fails, and to remove an error on some case. Each
rule is shown to fire on a match, agreeing with `exec`, and to return `none` on a
near miss.

The non-laws that explain the side conditions are pinned as counterexamples.
-/

namespace Sqlemma.Tests.JoinUnionDistinct

open Sqlemma.Tests Sqlemma.Tests.Filter

/-! ## Join condition: a literal other than `TRUE`: `l ⋈[FALSE] r → ∅` -/

/-- The literals other than `TRUE`. -/
def rejectLits : List (Expr P [.row (I1 ++ I1)] .bool) := [bool false, null .bool]

-- Empty over inputs that cannot fail, `NULL`s and duplicates included.
#guard rejectLits.all fun f => (pairsOf [nums, numsZ, none0]).all fun (l, r) =>
  same (.join .inner l r f) none0
-- Over every input: the sides differ only where the original fails, and do on some case.
#guard differOnError (rejectLits.flatMap fun f => (pairsOf inputs).map fun (l, r) =>
  ((.join .inner l r f : Plan P [] (I1 ++ I1)), (.values .nil)))
-- Non-law at `Equiv`: an input fails. Both inputs are evaluated, even beside an empty one,
-- so the original fails; `∅` does not.
#guard run (.join .inner boomP nums (bool false)) = none
#guard run (.join .inner none0 boomP (null .bool)) = none
#guard runBag (.values .nil : Plan P [] (I1 ++ I1)) = some []

#guard fires joinFalse (.join .inner boomP nums (bool false)) = some (some [])
#guard fires joinFalse (.join .inner nums nums (null .bool)) = some (some [])
#guard fires joinFalseEquiv (.join .inner nums numsZ (bool false)) = some (some [])
#guard fires joinFalseEquiv (.join .inner none0 nums (null .bool)) = some (some [])
-- Near misses: a `TRUE` or non-literal condition, an input that may fail, not a join.
#guard fires joinFalse (.join .inner nums nums (bool true)) = none
#guard fires joinFalse (.join .inner nums nums eqLR) = none
#guard fires joinFalse (.join .inner nums nums (.not (bool true))) = none
#guard fires joinFalseEquiv (.join .inner boomP nums (bool false)) = none
#guard fires joinFalseEquiv (.join .inner nums boomP (null .bool)) = none
#guard fires joinFalseEquiv (.join .inner nums nums (bool true)) = none
#guard fires joinFalse (.filter nums (bool false)) = none

/-! ## Join condition: split a conjunct off: `l ⋈[c ∧ e] r → σ[e](l ⋈[c] r)` -/

-- `Equiv` when `e` cannot fail, whatever `c` does.
#guard safeJoinPreds.all fun e => joinConds.all fun c => (pairsOf inputs).all fun (l, r) =>
  same (.join .inner l r (.and c e)) (.filter (.join .inner l r c) e)
-- `RefinesRemoveErr` when `e` can fail: differ only where the original fails.
#guard differOnError (joinConds.flatMap fun c => (pairsOf inputs).map fun (l, r) =>
  ((.join .inner l r (.and c (onLeft inv)) : Plan P [] (I1 ++ I1)),
    .filter (.join .inner l r c) (onLeft inv)))
-- Non-law at `Equiv`: `e` fails on the pair `(0, 1)`, which `c` rejects. The original
-- evaluates `e` on every pair and fails; the split filter sees only the four pairs `(1, 1)`.
#guard run (.join .inner numsZ nums (.and eqLR (onLeft inv))) = none
#guard runBag (.filter (.join .inner numsZ nums eqLR) (onLeft inv)) =
  some [["1", "1"], ["1", "1"], ["1", "1"], ["1", "1"]]

#guard fires joinCondSplit (.join .inner numsZ nums (.and eqLR (onLeft inv))) =
  some (runBag (.filter (.join .inner numsZ nums eqLR) (onLeft inv)))
#guard fires joinCondSplit (.join .inner nums nums (.and eqLR (onRight gtOne))) =
  some (some [["2", "2"]])
#guard fires joinCondSplitEquiv (.join .inner nums nums (.and eqLR (onRight gtOne))) =
  some (some [["2", "2"]])
#guard fires joinCondSplitEquiv (.join .inner numsZ nums (.and (onLeft inv) eqLR)) = some none
-- Near misses: the conjunct that would move can fail, the condition is not a
-- conjunction, the conjunction is a filter's.
#guard fires joinCondSplitEquiv (.join .inner numsZ nums (.and eqLR (onLeft inv))) = none
#guard fires joinCondSplit (.join .inner nums nums eqLR) = none
#guard fires joinCondSplit (.join .inner nums nums (.or eqLR (bool true))) = none
#guard fires joinCondSplit (.filter nums (.and isOne gtOne)) = none

/-! ## Join condition: Boolean simplification through the lift

A Boolean rule simplifies a join condition through `Plan.rewriteExpr`, with the
rule's own relation (`Plan.rewriteExpr_sound`); `andTrue` is `Equiv`. -/

#guard fires (Plan.rewriteExpr andTrue) (.join .inner nums numsZ (.and eqLR (bool true))) =
  some (runBag (.join .inner nums numsZ eqLR))
#guard fires (Plan.rewriteExpr andTrue) (.join .inner numsZ nums (.and (bool true) (onLeft inv))) =
  some none
-- Near misses: no `TRUE` conjunct in the condition, and a `TRUE` conjunct in an input's filter,
-- which the lift does not descend into.
#guard fires (Plan.rewriteExpr andTrue) (.join .inner nums nums (.and eqLR (bool false))) = none
#guard fires (Plan.rewriteExpr andTrue)
  (.join .inner (.filter nums (.and isOne (bool true))) nums eqLR) = none

/-! ## `UNION ALL` -/

/-- `l ∪ r`, `UNION ALL`. -/
def uAll (l r : Plan P [] I1) : Plan P [] I1 := .setOp .union true l r
/-- `l ∪ r` without `ALL`: the `DISTINCT` form, out of stage. -/
def uDistinct (l r : Plan P [] I1) : Plan P [] I1 := .setOp .union false l r

-- Commutation is `Equiv`: duplicates and `NULL`s are kept, and an error on either side fails both.
#guard (pairsOf inputs).all fun (l, r) => same (uAll l r) (uAll r l)
#guard runBag (uAll nums nums) =
  some [["1"], ["1"], ["1"], ["1"], ["2"], ["2"], ["NULL"], ["NULL"]]
#guard run (uAll none0 boomP) = none
#guard run (uAll boomP none0) = none
-- Association is `Equiv`.
#guard inputs.all fun a => (pairsOf inputs).all fun (b, c) =>
  same (uAll (uAll a b) c) (uAll a (uAll b c))
-- The empty identity is `Equiv` on either side, errors included.
#guard inputs.all fun p => same (uAll p none0) p && same (uAll none0 p) p

#guard fires unionComm (uAll nums numsZ) = some (runBag (uAll numsZ nums))
#guard fires unionComm (uAll boomP nums) = some none
#guard fires unionAssoc (uAll (uAll nums numsZ) none0) = some (runBag (uAll nums numsZ))
#guard fires unionEmpty (uAll nums none0) = some (runBag nums)
#guard fires unionEmpty (uAll none0 boomP) = some none
-- Near misses: `UNION` without `ALL` never fires (`SPEC.md` §2); association wants a left-nested
-- union; the empty identity wants an empty `values` input, not one that is empty at runtime.
#guard fires unionComm (uDistinct nums numsZ) = none
#guard fires unionAssoc (uDistinct (uAll nums nums) nums) = none
#guard fires unionAssoc (uAll (uDistinct nums nums) nums) = none
#guard fires unionAssoc (uAll nums (uAll nums nums)) = none
#guard fires unionEmpty (uDistinct nums none0) = none
#guard fires unionEmpty (uDistinct none0 nums) = none
#guard fires unionEmpty (uAll nums (.filter nums (bool false))) = none
#guard fires unionEmpty (uAll nums nums) = none
#guard fires unionComm (.distinct nums) = none

-- The `DISTINCT` form gets no law in M1, and the empty identity would be false for it:
-- `UNION` removes duplicates, so dropping an empty input changes the bag.
#guard runBag (uDistinct nums none0) = some [["1"], ["2"], ["NULL"]]
#guard runBag nums = some [["1"], ["1"], ["2"], ["NULL"]]

/-! ## `DISTINCT` -/

-- Idempotence is `Equiv`: duplicates collapse once, `NULL` is one class, an error fails both.
#guard inputs.all fun p => same (.distinct (.distinct p)) (.distinct p)
#guard runBag (.distinct (.distinct nums)) = some [["1"], ["2"], ["NULL"]]
#guard run (.distinct (.distinct boomP)) = none
#guard runBag (.distinct (.distinct none0)) = some []

-- With grouping keys that are not injective (`CI`, `Tests/FilterPush.lean`), `'a'` and `'A'`
-- are one class: `exec` keeps the first row either way, and `δ` of its result keeps it again.
#guard FilterPush.ciRun (.distinct (.distinct FilterPush.aA)) = some [["a"]]
#guard FilterPush.ciRun (.distinct FilterPush.aA) = some [["a"]]
#guard FilterPush.ciRun (.distinct (.distinct FilterPush.Aa)) = some [["A"]]
#guard FilterPush.ciRun (.distinct FilterPush.Aa) = some [["A"]]

/-- One-row inputs: a value, `NULL`, and a row that fails. -/
def oneRows : List (Plan P [] I1) := [vals [some 1], vals [none], boomP]

-- `δ` over `values` of zero rows or one row is the identity, errors included.
#guard (none0 :: oneRows).all fun p => same (.distinct p) p
#guard run (.distinct boomP) = none

-- Non-law: over two rows `δ` is not the identity; duplicate rows collapse.
#guard runBag (.distinct (vals [some 1, some 1])) = some [["1"]]
#guard runBag (vals [some 1, some 1]) = some [["1"], ["1"]]

#guard fires distinctIdem (.distinct (.distinct nums)) = some (some [["1"], ["2"], ["NULL"]])
#guard fires distinctIdem (.distinct (.distinct boomP)) = some none
#guard fires distinctValues (.distinct none0) = some (some [])
#guard fires distinctValues (.distinct (vals [some 1])) = some (some [["1"]])
#guard fires distinctValues (.distinct boomP) = some none
-- Near misses: one `distinct`, or another node between the two; two rows; no `distinct`.
#guard fires distinctIdem (.distinct nums) = none
#guard fires distinctIdem (.distinct (.filter (.distinct nums) isOne)) = none
#guard fires distinctValues (.distinct (vals [some 1, some 1])) = none
#guard fires distinctValues (.distinct (vals [some 1, some 2])) = none
#guard fires distinctValues (vals [some 1]) = none
#guard fires distinctValues (.distinct (.filter (vals [some 1]) isOne)) = none

end Sqlemma.Tests.JoinUnionDistinct
