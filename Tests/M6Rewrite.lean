import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Core.ExecSound
import Sqlemma.Core.JoinRows
import Sqlemma.Core.Outcomes
import Sqlemma.Core.Semantics
import Sqlemma.Dialects.PostgresLawful
import Sqlemma.EquivSearch
import Sqlemma.Rewrite.Boolean
import Sqlemma.Rewrite.DepJoinPush
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.LetRec
import Sqlemma.Rewrite.LetRel
import Sqlemma.Rewrite.Limit
import Sqlemma.Rewrite.Project
import Sqlemma.Rewrite.SetOp
import Sqlemma.Rewrite.Subquery
import Sqlemma.Rewrite.Window
import Tests.Support

/-!
# `#guard` tests of M6 rewrite rules

Tests for `Plan.letRel` (`Rewrite/LetRel.lean`, `SPEC.md` §12 M6.1),
`Plan.window` (`Rewrite/Window.lean`, `SPEC.md` §12 M6.2), and
`Plan.letRec` (`Rewrite/LetRec.lean`, `SPEC.md` §12 M6.3) rules:
each rule fires on matching plans with the expected `Guarantee` and agrees with
the original under `exec` (as a bag), returns `none` on near misses, and has
counterexample regression tests pinning why side conditions (`ErrorFree`,
`Deterministic`, `RespectsKeys`, partition-key containment, and divergence for
`letRec`) are necessary.
-/

namespace Sqlemma.Tests.M6Rewrite

open Sqlemma.Tests
open Sqlemma.Tests.Support (I1 vals nums numsZ none0 boomP isOne gtOne inv fires same)

/-- Whether a rule fires on `p` with guarantee `g` and a result with `p`'s rows. -/
private def agrees {s : Schema P} (r : Rule P) (p : Plan P [] s) (g : Guarantee) : Bool :=
  fires r p == some (runBag p, g)

/-- Whether a rule does not fire on `p`. -/
private def misses {s : Schema P} (r : Rule P) (p : Plan P [] s) : Bool :=
  (r p).isNone

/-- A nondeterministic plan: `LIMIT 1` with no `ORDER BY` over two distinct rows. -/
private def nondetP : Plan P [] I1 := .limit (vals [some 1, some 2]) [] (some 1) 0

/-! ## `Plan.countRel` -/

#guard (Plan.values .nil : Plan P [.rel I1] I1).countRel .here == 0
#guard (Plan.relRef .here : Plan P [.rel I1] I1).countRel .here == 1
#guard (Plan.setOp .union true (.relRef .here) (.relRef .here) : Plan P [.rel I1] I1).countRel
  .here == 2
-- Shadowing by an inner `letRel` does not count inner `.here` as outer `.here`.
#guard (Plan.letRel (.relRef .here) (.relRef .here) : Plan P [.rel I1] I1).countRel .here == 1
#guard (Plan.letRel (.relRef .here) (.relRef (.there .here)) : Plan P [.rel I1] I1).countRel
  .here == 2

/-! ## `letRelId` -/

#guard agrees letRelId (.letRel nums (.relRef .here)) .equiv
#guard agrees letRelId (.letRel none0 (.relRef .here)) .equiv
#guard agrees letRelId (.letRel boomP (.relRef .here)) .equiv
-- Near misses: body is not a bare `relRef .here`, or outer `relRef`, or not a `letRel`.
#guard misses letRelId (.letRel nums (.filter (.relRef .here) (bool true)))
#guard misses letRelId (.letRel nums (.letRel (.relRef .here) (.relRef (.there .here))))
#guard misses letRelId nums

/-! ## `letRelUnused` -/

private def unusedBody : Plan P [.rel I1] I1 := nums.rename (Ren.weaken [] (.rel I1))

#guard agrees letRelUnused (.letRel nums unusedBody) .equiv
#guard agrees letRelUnused (.letRel none0 unusedBody) .equiv
-- Erroring binding certifies `.refinesRemoveErr`, not `.equiv`.
#guard (letRelUnused (.letRel boomP unusedBody)).map (·.2) == some .refinesRemoveErr
-- Counterexample regression: `letRel boomP unusedBody` fails while `nums` succeeds,
-- so `ErrorFree` is required for `.equiv`.
#guard run (.letRel boomP unusedBody) == none
#guard run nums == some [["1"], ["2"], ["NULL"], ["1"]]
-- Near misses: body mentions the bound relation, or not a `letRel`.
#guard misses letRelUnused (.letRel nums (.relRef .here))
#guard misses letRelUnused nums

/-! ## `letRelInline` -/

private def bodyOnce : Plan P [.rel I1] I1 :=
  .filter (.relRef .here) (.eq c0 (int 1))

#guard agrees letRelInline (.letRel nums bodyOnce) .equiv
#guard agrees letRelInline (.letRel none0 bodyOnce) .equiv
-- Strict single-use inlining preserves errors, so `boomP` certifies `.equiv`.
#guard agrees letRelInline (.letRel boomP bodyOnce) .equiv
-- Counterexample regression: inlining an erroring `b` into an unused (non-strict) body removes
-- the error, so `.refinesRemoveErr` is required there (original fails, inlined succeeds).
#guard (letRelInline (.letRel boomP unusedBody)).map (·.2) == some .refinesRemoveErr
#guard run (.letRel boomP unusedBody) == none
#guard run (unusedBody.substRel (RelSub.single boomP)) == some [["1"], ["2"], ["NULL"], ["1"]]
-- Counterexample regression (nondeterminism): `letRelInline` refuses nondeterministic `b`.
-- (Semantically, `letRel (LIMIT 1 {1, 2}) (ref × ref)` only yields `{(1,1)}` or `{(2,2)}`,
-- whereas inlining yields `{(1,2)}` and `{(2,1)}` as well.)
#guard nondetP.deterministic == false
#guard misses letRelInline (.letRel nondetP bodyOnce)
-- Trivial leaf CTEs (`isSmall`) inline even when referenced twice.
#guard agrees letRelInline (.letRel nums (.setOp .union true (.relRef .here) (.relRef .here))) .equiv
-- Near miss: non-small `b` referenced twice is blocked by the single-use guard `countRel .here ≤ 1`.
#guard misses letRelInline
  (.letRel (.filter nums (.eq c0 (int 1))) (.setOp .union true (.relRef .here) (.relRef .here)))
#guard misses letRelInline nums

/-! ## `letRelAssoc` -/

private def assocPlan (b₁ : Plan P [] I1) : Plan P [] I1 :=
  .letRel (.letRel b₁ (.filter (.relRef .here) (.eq c0 (int 1))))
    (.project (.relRef .here) (.cons (call2 .add c0 (int 10)) .nil))

#guard agrees letRelAssoc (assocPlan nums) .equiv
#guard agrees letRelAssoc (assocPlan none0) .equiv
#guard agrees letRelAssoc (assocPlan boomP) .equiv
-- Near misses: binding is not a `letRel`, or plan is not a `letRel`.
#guard misses letRelAssoc (.letRel nums (.relRef .here))
#guard misses letRelAssoc nums

/-! ## `filterPushLetRel` -/

#guard agrees filterPushLetRel (.filter (.letRel nums (.relRef .here)) isOne) .equiv
#guard agrees filterPushLetRel (.filter (.letRel nums (.relRef .here)) gtOne) .equiv
#guard agrees filterPushLetRel (.filter (.letRel numsZ (.relRef .here)) inv) .equiv
#guard agrees filterPushLetRel (.filter (.letRel none0 (.relRef .here)) inv) .equiv
#guard agrees filterPushLetRel (.filter (.letRel boomP (.relRef .here)) isOne) .equiv
-- Near misses: filter input is not a `letRel`, or plan is not a `filter`.
#guard misses filterPushLetRel (.filter nums isOne)
#guard misses filterPushLetRel (.letRel nums (.relRef .here))

/-! ## `projectPushLetRel` -/

private def addOne : Exprs P [.row I1] I1 := .cons (call2 .add c0 (int 1)) .nil
private def divOne : Exprs P [.row I1] I1 := .cons (call2 .div (int 1) c0) .nil

#guard agrees projectPushLetRel (.project (.letRel nums (.relRef .here)) addOne) .equiv
#guard agrees projectPushLetRel (.project (.letRel numsZ (.relRef .here)) divOne) .equiv
#guard agrees projectPushLetRel (.project (.letRel none0 (.relRef .here)) divOne) .equiv
#guard agrees projectPushLetRel (.project (.letRel boomP (.relRef .here)) addOne) .equiv
-- Near misses: project input is not a `letRel`, or plan is not a `project`.
#guard misses projectPushLetRel (.project nums addOne)
#guard misses projectPushLetRel (.letRel nums (.relRef .here))

/-! ## `Plan.window` error-freedom analysis (M6.2) -/

private abbrev I2 : Schema P := [.int, .int]
private abbrev IR : Schema P := [.int, .real]
private abbrev B1 : Schema P := [.bpchar]

private def winFrameAll : WinFrame := .rows .unboundedPreceding .unboundedFollowing

private def rnOverNone {s : Schema P} : WinCall P s .int :=
  ⟨.rowNumber, [], .nil, [], .rows .unboundedPreceding .currentRow⟩

private def rnOverCol0 : WinCall P I2 .int :=
  ⟨.rowNumber, [.int], .cons .here .nil, [⟨.int, .there .here, false, false⟩],
    .rows .unboundedPreceding .currentRow⟩

private def rankOverCol01 : WinCall P I2 .int :=
  ⟨.rank, I2, .cons .here (.cons (.there .here) .nil), [], winFrameAll⟩

private def rnOverCol1 : WinCall P I2 .int :=
  ⟨.rowNumber, [.int], .cons (.there .here) .nil, [], winFrameAll⟩

private def sumROverCol0 : WinCall P IR .real :=
  ⟨.agg .sumR (.cons (.there .here) .nil) none, [.int], .cons .here .nil, [], winFrameAll⟩

private def twoCols : Plan P [] I2 :=
  .values
    (.cons (.cons (int 1) (.cons (int 10) .nil))
      (.cons (.cons (int 1) (.cons (int 20) .nil))
        (.cons (.cons (int 2) (.cons (int 30) .nil)) .nil)))

private def overflowWinInput : Plan P [] IR :=
  .values
    (.cons (.cons (int 1) (.cons (real 1.0) .nil))
      (.cons (.cons (int 2) (.cons (real 1.0e308) .nil))
        (.cons (.cons (int 2) (.cons (real 1.0e308) .nil)) .nil)))

#guard (Plan.window nums (.cons rnOverNone .nil)).errorFree == true
#guard (Plan.window twoCols (.cons rnOverCol0 (.cons rankOverCol01 .nil))).errorFree == true
#guard (Plan.window boomP (.cons rnOverNone .nil)).errorFree == false
#guard (Plan.window overflowWinInput (.cons sumROverCol0 .nil)).errorFree == false

/-! ## `windowNil` -/

#guard agrees windowNil (.window nums .nil) .equiv
#guard agrees windowNil (.window none0 .nil) .equiv
#guard agrees windowNil (.window boomP .nil) .equiv
-- Near misses: non-empty window calls, or not a `window`.
#guard misses windowNil (.window nums (.cons rnOverNone .nil))
#guard misses windowNil nums

/-! ## `windowEmpty` -/

#guard agrees windowEmpty (.window none0 (.cons rnOverNone .nil)) .equiv
#guard agrees windowEmpty (.window (Plan.values .nil : Plan P [] IR) (.cons sumROverCol0 .nil)) .equiv
-- Near misses: non-empty `values`, or not a `values` input, or not a `window`.
#guard misses windowEmpty (.window nums (.cons rnOverNone .nil))
#guard misses windowEmpty (.window (.filter none0 (bool true)) (.cons rnOverNone .nil))
#guard misses windowEmpty none0

/-! ## `projectDropWindow` -/

private def projCol0 {ws : Schema P} : Exprs P [.row (I1 ++ ws)] I1 :=
  .cons (.var (.here (Col.inl .here))) .nil

private def projWinOut : Exprs P [.row (I1 ++ [.int])] I1 :=
  .cons (.var (.here (Col.inr .here))) .nil

private def projIRCol0 : Exprs P [.row (IR ++ [.real])] I1 :=
  .cons (.var (.here (Col.inl .here))) .nil

#guard agrees projectDropWindow (.project (.window nums (.cons rnOverNone .nil)) projCol0) .equiv
#guard agrees projectDropWindow (.project (.window none0 (.cons rnOverNone .nil)) projCol0) .equiv
-- Potentially failing window aggregate certifies `.refinesRemoveErr`, not `.equiv`.
#guard (projectDropWindow (.project (.window overflowWinInput (.cons sumROverCol0 .nil)) projIRCol0)).map
  (·.2) == some .refinesRemoveErr
-- Counterexample regression: dropping a failing window call removes the runtime overflow error,
-- so `calls.ErrorFree` is required for `.equiv`.
#guard run (.project (.window overflowWinInput (.cons sumROverCol0 .nil)) projIRCol0) == none
#guard run (.project overflowWinInput (.cons (.var (.here .here)) .nil)) ==
  some [["1"], ["2"], ["2"]]
-- Near misses: projection reads the window output column, or input is not a `window`.
#guard misses projectDropWindow (.project (.window nums (.cons rnOverNone .nil)) projWinOut)
#guard misses projectDropWindow (.project nums (.cons c0 .nil))
#guard misses projectDropWindow (.window nums (.cons rnOverNone .nil))

/-! ## `filterPushWindow` -/

private def eqI2Col0 {ws : Schema P} (n : Int) : Expr P [.row (I2 ++ ws)] .bool :=
  .eq (.var (.here (Col.inl .here))) (int n)

private def eqI2Col1 {ws : Schema P} (n : Int) : Expr P [.row (I2 ++ ws)] .bool :=
  .eq (.var (.here (Col.inl (.there .here)))) (int n)

private def eqIRCol0 (n : Int) : Expr P [.row (IR ++ [.real])] .bool :=
  .eq (.var (.here (Col.inl .here))) (int n)

-- Single call partitioned by col 0: filter on col 0 pushes with `.equiv`.
#guard agrees filterPushWindow (.filter (.window twoCols (.cons rnOverCol0 .nil)) (eqI2Col0 1)) .equiv
-- Multiple calls with `partitionBy` `(col 0, col 1)` and `(col 1)`:
-- filter on intersection (`col 1`) pushes, while filter on `col 0` misses.
#guard agrees filterPushWindow
  (.filter (.window twoCols (.cons rankOverCol01 (.cons rnOverCol1 .nil))) (eqI2Col1 10)) .equiv
#guard misses filterPushWindow
  (.filter (.window twoCols (.cons rankOverCol01 (.cons rnOverCol1 .nil))) (eqI2Col0 1))
-- Constant predicate pushes through unpartitioned window.
#guard agrees filterPushWindow (.filter (.window nums (.cons rnOverNone .nil)) (bool true)) .equiv
-- Potentially failing window aggregate certifies `.refinesRemoveErr`, not `.equiv`.
#guard (filterPushWindow (.filter (.window overflowWinInput (.cons sumROverCol0 .nil)) (eqIRCol0 1))).map
  (·.2) == some .refinesRemoveErr
-- Counterexample regression (`calls.ErrorFree` needed for `.equiv`):
-- partition 2 overflows in `sumR`; pushing `col 0 = 1` drops partition 2 before evaluating `sumR`.
#guard run (.filter (.window overflowWinInput (.cons sumROverCol0 .nil)) (eqIRCol0 1)) == none
#guard (run (.window (.filter overflowWinInput (.eq (.var (.here .here)) (int 1)))
  (.cons sumROverCol0 .nil))).isSome == true

-- Counterexample regression (partition-key containment required):
-- `row_number() OVER ()` over `[1, 2]` with filter `col 0 = 2` gives `[2, 2]` originally,
-- but `[2, 1]` when pushed below the window.
private def win12 : Plan P [] I1 := vals [some 1, some 2]
#guard misses filterPushWindow
  (.filter (.window win12 (.cons rnOverNone .nil)) (.eq (.var (.here (Col.inl .here))) (int 2)))
#guard run (.filter (.window win12 (.cons rnOverNone .nil))
  (.eq (.var (.here (Col.inl .here))) (int 2))) == some [["2", "2"]]
#guard run (.window (.filter win12 (.eq c0 (int 2))) (.cons rnOverNone .nil)) == some [["2", "1"]]

-- Counterexample regression (`RespectsKeys` required):
-- `bpchar` `'a'` and `'a '` share the same grouping/partition key (`"a"`),
-- so `row_number() OVER (PARTITION BY col 0)` puts both in one partition (`('a', 1), ('a ', 2)`).
-- Filtering by `col 0 LIKE 'a '` (which preserves trailing spaces and fails `respectsKeys`)
-- gives `('a ', 2)` above the window, but `('a ', 1)` below the window.
private def bpcharRows : Plan P [] B1 :=
  .values (.cons (.cons (.lit (some "a")) .nil) (.cons (.cons (.lit (some "a ")) .nil) .nil))
private def rnOverBpchar : WinCall P B1 .int :=
  ⟨.rowNumber, B1, .cons .here .nil, [], .rows .unboundedPreceding .currentRow⟩
private def likeBpcharSpace {ws : Schema P} : Expr P [.row (B1 ++ ws)] .bool :=
  .call .likeBpchar (.cons (.var (.here (Col.inl .here))) (.cons (txt "a ") .nil))
private def likeBpcharSpaceIn : Expr P [.row B1] .bool :=
  .call .likeBpchar (.cons (.var (.here .here)) (.cons (txt "a ") .nil))

#guard misses filterPushWindow (.filter (.window bpcharRows (.cons rnOverBpchar .nil)) likeBpcharSpace)
#guard run (.filter (.window bpcharRows (.cons rnOverBpchar .nil)) likeBpcharSpace) ==
  some [["a ", "2"]]
#guard run (.window (.filter bpcharRows likeBpcharSpaceIn) (.cons rnOverBpchar .nil)) ==
  some [["a ", "1"]]

-- Near misses: filter reads window output column, nondeterministic predicate, or not a `window`.
#guard misses filterPushWindow
  (.filter (.window twoCols (.cons rnOverCol0 .nil)) (.eq (.var (.here (Col.inr .here))) (int 1)))
#guard misses filterPushWindow
  (.filter (.window twoCols (.cons rnOverCol0 .nil))
    (.eq (.scalar .anyRow (nondetP.rename (Ren.weaken [] (.row (I2 ++ [.int]))))) (int 1)))
#guard misses filterPushWindow (.filter nums isOne)
#guard misses filterPushWindow (.window nums (.cons rnOverNone .nil))

/-! ## `Plan.letRec` rewrite rules (M6.3) -/

/-- A terminating recursive step: `SELECT n + 1 FROM rec WHERE n < 3`. -/
private def recStepInc3 : Plan P [.rel I1] I1 :=
  .project (.filter (.relRef .here) (call2 (.lt .int) c0 (int 3)))
    (.cons (call2 .add c0 (int 1)) .nil)

/-- A terminating recursive CTE generating `{1, 2, 3}` (from base `{1}`). -/
private def recCount3 (all : Bool) : Plan P [] I1 :=
  .letRec all (vals [some 1]) recStepInc3 (.relRef .here)

/-! ### `letRecUnused` -/

#guard agrees letRecUnused (.letRec true nums (.values .nil) unusedBody) .equiv
#guard agrees letRecUnused (.letRec true none0 (.relRef .here) unusedBody) .equiv
#guard misses letRecUnused (.letRec false (vals [some 1]) recStepInc3 unusedBody)
#guard (letRecUnused (.letRec true boomP (.values .nil) unusedBody)).map (·.2) ==
  some .refinesRemoveErr

-- Counterexample regression: `letRecUnused` refuses a potentially diverging recursive CTE
-- even when `base` and `step` are both error-free, because dropping divergence is not
-- even `RefinesRemoveErr`.
private def recDivergeUnused : Plan P [] I1 :=
  .letRec true (vals [some 1]) (.relRef .here)
    ((vals [some 42]).rename (Ren.weaken [] (.rel I1)))

#guard (vals [some 1]).errorFree == true
#guard (Plan.relRef .here : Plan P [.rel I1] I1).errorFree == true
#guard misses letRecUnused recDivergeUnused
#guard exec ({} : Postgres.Env) db .nil recDivergeUnused 5 matches .error .outOfFuel
#guard run (vals [some 42]) == some [["42"]]

-- Near misses: body mentions the bound relation, or plan is not a `letRec`.
#guard misses letRecUnused (recCount3 true)
#guard misses letRecUnused (.letRel nums unusedBody)
#guard misses letRecUnused nums

/-! ### `letRecEmptyBase` -/

#guard agrees letRecEmptyBase (.letRec true none0 recStepInc3 (.relRef .here)) .equiv
#guard agrees letRecEmptyBase (.letRec false none0 (.relRef .here) (.relRef .here)) .equiv
#guard agrees letRecEmptyBase
  (.letRec true none0 (.values (.cons (.cons boom .nil) .nil)) (.relRef .here)) .equiv
-- Near misses: non-empty `values` base, non-`values` base, or not a `letRec`.
#guard misses letRecEmptyBase (recCount3 true)
#guard misses letRecEmptyBase (.letRec true (.filter none0 (bool true)) recStepInc3 (.relRef .here))
#guard misses letRecEmptyBase (.letRel none0 (.relRef .here))

/-! ### `letRecEmptyStep` -/

#guard agrees letRecEmptyStep (.letRec true nums (.values .nil) (.relRef .here)) .equiv
#guard agrees letRecEmptyStep (.letRec false nums (.values .nil) (.relRef .here)) .equiv
#guard agrees letRecEmptyStep (.letRec true none0 (.values .nil) (.relRef .here)) .equiv
#guard agrees letRecEmptyStep (.letRec false none0 (.values .nil) (.relRef .here)) .equiv
#guard agrees letRecEmptyStep (.letRec true boomP (.values .nil) (.relRef .here)) .equiv
#guard agrees letRecEmptyStep (.letRec false boomP (.values .nil) (.relRef .here)) .equiv
-- `all = false` deduplicates the base bag, whereas `all = true` preserves duplicates.
#guard runBag (.letRec true nums (.values .nil) (.relRef .here)) ==
  some [["1"], ["1"], ["2"], ["NULL"]]
#guard runBag (.letRec false nums (.values .nil) (.relRef .here)) ==
  some [["1"], ["2"], ["NULL"]]
-- Near misses: non-empty `values` step, non-`values` step, or not a `letRec`.
#guard misses letRecEmptyStep (recCount3 true)
#guard misses letRecEmptyStep
  (.letRec true nums (.values (.cons (.cons (int 1) .nil) .nil)) (.relRef .here))
#guard misses letRecEmptyStep (.letRec true nums (.filter (.relRef .here) (bool false)) (.relRef .here))
#guard misses letRecEmptyStep (.letRel nums (.relRef .here))

-- Counterexample regressions: a non-recursive `step` is NOT equivalent to `base UNION [ALL] step`.
-- 1. With `all = false` and empty `base`, the step never runs (LHS = `[]`, RHS = `[[1]]`).
private def nonRecStep1 : Plan P [.rel I1] I1 :=
  .values (.cons (.cons (int 1) .nil) .nil)
#guard runBag (.letRec false none0 nonRecStep1 (.relRef .here)) == some []
#guard runBag (.setOp .union false none0 (vals [some 1])) == some [["1"]]
-- 2. With `all = true` and non-empty `base`, a constant non-empty `step` diverges (`outOfFuel`),
-- whereas `base UNION ALL step` returns `[[0], [1]]`.
private def nonRecStepDiverge : Plan P [] I1 :=
  .letRec true (vals [some 0]) nonRecStep1 (.relRef .here)
#guard exec ({} : Postgres.Env) db .nil nonRecStepDiverge 5 matches .error .outOfFuel
#guard runBag (.setOp .union true (vals [some 0]) (vals [some 1])) == some [["0"], ["1"]]

/-! ### `filterPushLetRec` -/

#guard agrees filterPushLetRec (.filter (recCount3 true) gtOne) .equiv
#guard agrees filterPushLetRec (.filter (recCount3 false) isOne) .equiv
#guard agrees filterPushLetRec
  (.filter (.letRec true numsZ (.values .nil) (.relRef .here)) inv) .equiv
#guard agrees filterPushLetRec
  (.filter (.letRec true none0 recStepInc3 (.relRef .here)) inv) .equiv
#guard agrees filterPushLetRec
  (.filter (.letRec true boomP (.values .nil) (.relRef .here)) isOne) .equiv
-- Near misses: filter input is not a `letRec`, or plan is not a `filter`.
#guard misses filterPushLetRec (.filter (.letRel nums (.relRef .here)) isOne)
#guard misses filterPushLetRec (.filter nums isOne)
#guard misses filterPushLetRec (recCount3 true)

/-! ### `projectPushLetRec` -/

#guard agrees projectPushLetRec (.project (recCount3 true) addOne) .equiv
#guard agrees projectPushLetRec (.project (recCount3 false) addOne) .equiv
#guard agrees projectPushLetRec
  (.project (.letRec true numsZ (.values .nil) (.relRef .here)) divOne) .equiv
#guard agrees projectPushLetRec
  (.project (.letRec true none0 recStepInc3 (.relRef .here)) divOne) .equiv
#guard agrees projectPushLetRec
  (.project (.letRec true boomP (.values .nil) (.relRef .here)) addOne) .equiv
-- Near misses: project input is not a `letRec`, or plan is not a `project`.
#guard misses projectPushLetRec (.project (.letRel nums (.relRef .here)) addOne)
#guard misses projectPushLetRec (.project nums addOne)
#guard misses projectPushLetRec (recCount3 true)

/-! ## Wave 3B: `Outcome.diverge` vs `Outcome.err` regressions -/

/-- A concrete diverging recursive CTE:
`WITH RECURSIVE r AS (VALUES (1) UNION ALL SELECT * FROM r) SELECT * FROM r`. -/
private def divergingPlan : Plan P [] I1 :=
  .letRec true (vals [some 1]) (.relRef .here) (.relRef .here)

/-- A diverging boolean expression (`EXISTS (divergingPlan)`). -/
private def divergingBool : Expr P [.row I1] P.boolTy :=
  .quant .any (divergingPlan.rename (Ren.weaken [] (.row I1))) (bool true)

-- Rules that drop an operand or subplan must refuse a diverging `letRec`.
#guard misses letRecUnused recDivergeUnused
#guard misses filterFalse (.filter divergingPlan (bool false))
#guard misses limitZero (.limit divergingPlan [] (some 0) 0)
#guard misses joinFalse (.join .inner divergingPlan nums (bool false))
#guard misses joinFalse (.join .inner nums divergingPlan (bool false))
#guard (andFalse (.and divergingBool (bool false))).isNone
#guard (orTrue (.or divergingBool (bool true))).isNone
#guard (iteSelf (.ite divergingBool (int 1) (int 1))).isNone
#guard (isNullNotNull (.isNull (.ite divergingBool (int 1) (int 2)))).isNone
#guard misses letRelUnused (.letRel divergingPlan unusedBody)
#guard misses exceptSelf (.setOp .except true divergingPlan divergingPlan)
#guard misses intersectEmpty (.setOp .intersect true divergingPlan none0)
#guard misses intersectEmpty (.setOp .intersect true none0 divergingPlan)
#guard misses exceptEmptyLeft (.setOp .except true none0 divergingPlan)

private theorem evalRecSteps_id_eq_empty {s : Schema P} :
    ∀ (n : Nat) (acc work : Bag P s), work ≠ 0 →
      evalRecSteps true (fun w => Outcomes.pure w) n acc work = ∅
  | 0, _, _, hne => by simp only [evalRecSteps, hne, ↓reduceIte]
  | n + 1, acc, work, hne => by
    simp only [evalRecSteps, hne, ↓reduceIte, Outcomes.bind_pure]
    exact evalRecSteps_id_eq_empty n (acc + work) work hne

/-- Separating `Outcome.diverge` from `Outcome.err` ensures that a diverging
`letRec` cannot be refined (even under `RefinesRemoveErr`) to an empty table. -/
theorem divergingPlan_not_refinesRemoveErr_empty :
    ¬ RefinesRemoveErr ([] : List (Constraint P)) divergingPlan (.values .nil) := by
  intro href
  let M : Model P := { db := ⟨fun _ => []⟩, env := {} }
  have hrel := href M (fun _ hc => nomatch hc) .nil
  let r₁ : Row P I1 := .cons (some (1 : Int64)) .nil
  have hbase : eval M .nil (vals [some 1]) = Outcomes.pure ({r₁} : Bag P I1) := by
    simp only [vals, List.foldr, eval, evalRows, evalEs, evalE, Outcomes.both_pure_right,
      Outcomes.bind_pure]
    rfl
  have hstep : (fun w : Bag P I1 => overLists w fun xs =>
      eval M (.rel xs .nil) (.relRef .here)) = fun w => Outcomes.pure w := by
    funext w
    simp only [eval, Valuation.lookupRel, overLists_eq]
  have hsub : eval M .nil divergingPlan ⊆ {.diverge} := by
    have heval : eval M .nil divergingPlan =
        evalRec true (Outcomes.pure ({r₁} : Bag P I1)) (fun w => Outcomes.pure w) := by
      change (evalRec true (eval M .nil (vals [some 1]))
          (fun w => overLists w fun xs => eval M (.rel xs .nil) (.relRef .here))).bind
          (fun res => overLists res fun xs => eval M (.rel xs .nil) (.relRef .here)) = _
      rw [hbase, hstep, Outcomes.bind_pure_self]
    rw [heval]
    rintro r hr
    simp only [evalRec, Outcomes.bind_pure, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hr
    rcases hr with ⟨n, hn⟩ | ⟨rfl, _⟩
    · have hne : ({r₁} : Bag P I1) ≠ 0 := Multiset.singleton_ne_zero r₁
      rw [evalRecSteps_id_eq_empty n {r₁} {r₁} hne] at hn
      exact False.elim hn
    · rfl
  have hnoerr : .err ∉ eval M .nil divergingPlan := fun herr => by cases hsub herr
  have hok : .ok (0 : Bag P I1) ∈ eval M .nil divergingPlan := hrel hnoerr rfl
  cases hsub hok

/-! ## Wave 3C: Symmetric `Outcomes.both` (`.err` + `.diverge`) regressions -/

-- `letRelInline` must NOT certify `.equiv` when the single reference sits beside
-- a diverging sibling (`letRel (1/0) (join divergingPlan (relRef 0))` errors
-- immediately, whereas inlining `join divergingPlan (1/0)` can diverge).
#guard (letRelInline (.letRel boomP
    (.join .inner (divergingPlan.rename (Ren.weaken [] (.rel I1))) (.relRef .here) (bool true)))).map (·.2) ==
  some .refinesRemoveErr

-- `filterPushUnion` and `projectPushUnion` must refuse pushing a diverging
-- expression through a union whose branch can error.
#guard misses filterPushUnion (.filter (.setOp .union true boomP nums) divergingBool)
#guard misses projectPushUnion (.project (.setOp .union true boomP nums)
    (.cons (.ite divergingBool (int 1) (int 2)) .nil))

-- `subqueryToDepJoin` must refuse extracting an erroring scalar subquery out of
-- an expression whose sibling can diverge.
#guard misses subqueryToDepJoin
    (.filter nums (.and (.eq (.scalar .errorOnMany (boomP.rename (Ren.weaken [] (.row I1)))) (int 1))
      divergingBool))

-- `depJoinFilter`, `depJoinDomain`, `depJoinProjectExprs`, `depJoinValues` must
-- refuse mixing an erroring operand with a diverging operand.
private def divergingRow2 : Expr P [.row (I1 ++ I1)] P.boolTy :=
  .quant .any (divergingPlan.rename (Ren.weaken [] (.row (I1 ++ I1)))) (bool true)
private def boomBool2 : Expr P [.row I1, .row I1] P.boolTy :=
  .eq (boom.rename (Ren.weaken [] (.row I1) |>.lift (.row I1))) (int 1)
private def boomExprs1 : Exprs P [.row I1] I1 :=
  .cons (boom.rename (Ren.weaken [] (.row I1))) .nil
private def divergingExprs2 : Exprs P [.row I1, .row I1] I1 :=
  .cons (.ite (divergingBool.rename ((Ren.weaken [] (.row I1)).lift (.row I1))) (int 1) (int 2)) .nil

#guard misses depJoinFilter
    (.depJoin .inner nums (.filter (nums.rename (Ren.weaken [] (.row I1))) boomBool2) divergingRow2)
#guard misses (depJoinDomain ([] : List (Constraint P)))
    (.depJoin .inner nums (.filter (nums.rename (Ren.weaken [] (.row I1)))
      (.eq (.var (.here .here)) (.var (.there (.here .here))) |> (.and · boomBool2))) divergingRow2)
#guard misses depJoinProjectExprs
    (.depJoin .inner nums (.project (boomP.rename (Ren.weaken [] (.row I1))) divergingExprs2) (bool true))
#guard misses depJoinValues
    (.depJoin .inner nums (.values (.cons boomExprs1 .nil)) divergingRow2)

/-- Under symmetric `Outcomes.both`, `divergingPlan UNION ALL boomP` has both
`.err` and `.diverge` as outcomes, so it is NOT equivalent to `boomP` alone
(which only has `.err`). -/
theorem union_diverge_err_not_equiv_err :
    ¬ Equiv ([] : List (Constraint P)) (.setOp .union true divergingPlan boomP) boomP := by
  intro heq
  let M : Model P := { db := ⟨fun _ => []⟩, env := {} }
  have hrel : eval M .nil boomP = eval M .nil (.setOp .union true divergingPlan boomP) :=
    heq M (fun _ hc => nomatch hc) .nil
  let r₁ : Row P I1 := .cons (some (1 : Int64)) .nil
  have hbase : eval M .nil (vals [some 1]) = Outcomes.pure ({r₁} : Bag P I1) := by
    simp only [vals, List.foldr, eval, evalRows, evalEs, evalE, Outcomes.both_pure_right,
      Outcomes.bind_pure]
    rfl
  have hstep : (fun w : Bag P I1 => overLists w fun xs =>
      eval M (.rel xs .nil) (.relRef .here)) = fun w => Outcomes.pure w := by
    funext w
    simp only [eval, Valuation.lookupRel, overLists_eq]
  have hdiv_in : .diverge ∈ eval M .nil divergingPlan := by
    change .diverge ∈ (evalRec true (eval M .nil (vals [some 1]))
        (fun w => overLists w fun xs => eval M (.rel xs .nil) (.relRef .here))).bind
        (fun res => overLists res fun xs => eval M (.rel xs .nil) (.relRef .here))
    rw [hbase, hstep, Outcomes.bind_pure_self]
    simp only [evalRec, Outcomes.bind_pure, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    refine Or.inr ⟨trivial, ?_⟩
    exact ⟨fun n => (n + 1) • ({r₁} : Bag P I1), fun _ => {r₁}, one_nsmul _, rfl, fun n =>
      ⟨Multiset.singleton_ne_zero r₁, {r₁}, rfl, succ_nsmul _ _, rfl⟩⟩
  have hboom_ne : (eval M .nil boomP).Nonempty := eval_nonempty M .nil boomP
  have hdiv_union : .diverge ∈ eval M .nil (.setOp .union true divergingPlan boomP) := by
    change .diverge ∈ Outcomes.both (eval M .nil divergingPlan) (eval M .nil boomP) _
    exact Outcomes.diverge_mem_both_left hboom_ne hdiv_in
  rw [← hrel] at hdiv_union
  exact Plan.terminates_sound (C := ([] : List (Constraint P))) (p := boomP) rfl M
    (fun _ hc => nomatch hc) .nil hdiv_union

/-! ## Wave 5A regressions: canonicalizer termination, sort keys, guards, normalizer -/

-- Catalog rule names must all be distinct so `verifyTrace` resolves every step unambiguously.
#guard
  let names := (catalog (D := P) []).map (·.name)
  names.eraseDups.length == names.length

-- `Expr.sortKey` distinguishes distinct non-null literals and distinct scalar ops.
private def xCol1 : Expr P [.row I1] .int := .var (.here .here)
private def xEq1 : Expr P [.row I1] P.boolTy := .eq xCol1 (int 1)
private def xEq2 : Expr P [.row I1] P.boolTy := .eq xCol1 (int 2)
private def xGt1 : Expr P [.row I1] P.boolTy := .call (.gt .int) (.cons xCol1 (.cons (int 1) .nil))
private def xLt10 : Expr P [.row I1] P.boolTy := .call (.lt .int) (.cons xCol1 (.cons (int 10) .nil))

#guard xEq1.sortKey != xEq2.sortKey
#guard xGt1.sortKey != xLt10.sortKey
#guard (Plan.filter nums xEq1).leafKey != (Plan.filter nums xEq2).leafKey

-- Stacked filters with distinct literals or ops canonicalize to `.equal` via `checkEquivWithTrace`.
#guard (checkEquivWithTrace [] 20 (.filter (.filter nums xEq1) xEq2)
    (.filter (.filter nums xEq2) xEq1)).result == .equal
#guard (checkEquivWithTrace [] 20 (.filter (.filter nums xGt1) xLt10)
    (.filter (.filter nums xLt10) xGt1)).result == .equal

-- 3-way `.call` conjunction on `.join .semi` must NOT cycle between `andComm` and `andAssoc`.
private def jCol0 : Expr P [.row (I1 ++ I1)] .int := .var (.here .here)
private def jGt1 : Expr P [.row (I1 ++ I1)] P.boolTy := .call (.gt .int) (.cons jCol0 (.cons (int 1) .nil))
private def jGt2 : Expr P [.row (I1 ++ I1)] P.boolTy := .call (.gt .int) (.cons jCol0 (.cons (int 2) .nil))
private def jGt3 : Expr P [.row (I1 ++ I1)] P.boolTy := .call (.gt .int) (.cons jCol0 (.cons (int 3) .nil))
private def semi3A : Plan P [] I1 := .join .semi nums nums (.and jGt3 (.and jGt1 jGt2))
private def semi3B : Plan P [] I1 := .join .semi nums nums (.and (.and jGt2 jGt3) jGt1)

#guard
  let table := catalog (D := P) []
  let flat := resolvePhaseRules table canonFlatRuleNames
  let lift := resolvePhaseRules table projLiftRuleNames
  let eq := resolvePhaseRules table canonEqRuleNames
  let (_, stepsA) := canonicalizeLoop table flat lift eq 20 100 semi3A
  let (_, stepsB) := canonicalizeLoop table flat lift eq 20 100 semi3B
  stepsA.length < 20 && stepsB.length < 20

-- `filterPushSemiAntiLeft` fires during `normalize`.
#guard
  let p : Plan P [] I1 := .filter (.join .semi nums nums (bool true)) xEq1
  (normalize [] .equiv 20 p).1 == .join .semi (.filter nums xEq1) nums (bool true)

-- `limitPushUnionAll` does not stack limits once both branches already carry the bound.
#guard
  let p : Plan P [] I1 := .limit (.setOp .union true nums nums) [] (some 5) 2
  match limitPushUnionAll p with
  | some (q, .equiv) => (limitPushUnionAll q).isNone
  | _ => false

-- `Plan.isSmall` caps `values` row count at 4.
#guard (vals [some 1, some 2, some 3, some 4]).isSmall == true
#guard (vals [some 1, some 2, some 3, some 4, some 5]).isSmall == false

-- `normalizeRule` reports the actual weakest trace guarantee (`.equiv`, not requested `.refinesRemoveErr`).
#guard (normalizeRule [] .refinesRemoveErr 20 (.filter nums (bool true))).map (·.2) == some .equiv

-- `iteTrueFalseCond` fires on `JoinKind.boolOnly` `depJoin` and misses `antiNA` `depJoin`.
#guard iteTrueFalseCond
    (.depJoin .semi nums (nums.rename (Ren.weaken [] (.row I1)))
      (.ite jGt1 (bool true) (bool false))) ==
  some (.depJoin .semi nums (nums.rename (Ren.weaken [] (.row I1))) jGt1, .equiv)
#guard misses iteTrueFalseCond
    (.depJoin .antiNA nums (nums.rename (Ren.weaken [] (.row I1)))
      (.ite jGt1 (bool true) (bool false)))

-- Wave 6A-2: order-insensitive and arbitrarily parenthesized `matchesExactFKCond`
private def fkChild : Table P := ⟨"ch", [.int, .int, .int]⟩
private def fkParent : Table P := ⟨"pa", [.int, .int, .int]⟩
private def fkC : List (Constraint P) :=
  [.notNull fkChild .here,
   .notNull fkChild (.there .here),
   .notNull fkChild (.there (.there .here)),
   .primaryKey fkParent (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil))),
   .foreignKey fkChild fkParent
     (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil)))
     (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil)))]

private def fkEq0 : Expr P [.row (fkChild.schema ++ fkParent.schema)] P.boolTy :=
  .eq (.var (.here .here)) (.var (.here (.there (.there (.there .here)))))
private def fkEq1 : Expr P [.row (fkChild.schema ++ fkParent.schema)] P.boolTy :=
  .eq (.var (.here (.there .here))) (.var (.here (.there (.there (.there (.there .here))))))
private def fkEq2 : Expr P [.row (fkChild.schema ++ fkParent.schema)] P.boolTy :=
  .eq (.var (.here (.there (.there .here)))) (.var (.here (.there (.there (.there (.there (.there .here)))))))

-- Reversed order, left-nested conjunction, and redundant TRUE all fire `leftJoinToInnerFK`.
#guard (leftJoinToInnerFK fkC (.join .left (.scan fkChild) (.scan fkParent)
    (.and (.and fkEq2 fkEq0) (.and (bool true) fkEq1)))).isSome == true
-- Extra non-FK conjunct or missing FK pair is rejected.
#guard (leftJoinToInnerFK fkC (.join .left (.scan fkChild) (.scan fkParent)
    (.and (.and fkEq0 fkEq1) (.and fkEq2 (bool false))))).isNone == true
#guard (leftJoinToInnerFK fkC (.join .left (.scan fkChild) (.scan fkParent)
    (.and fkEq0 fkEq1))).isNone == true

end Sqlemma.Tests.M6Rewrite
