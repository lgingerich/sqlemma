import Sqlemma.Rewrite.LetRel
import Tests.Support

/-!
# `#guard` tests of M6 rewrite rules

Tests for `Plan.letRel` rules (`Rewrite/LetRel.lean`, `SPEC.md` §12 M6.1):
each rule fires on matching plans with the expected `Guarantee` and agrees with
the original under `exec` (as a bag), returns `none` on near misses, and has
counterexample regression tests pinning why `ErrorFree` and `Deterministic`
side conditions are necessary.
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
#guard agrees letRelInline (.letRel boomP bodyOnce) .refinesRemoveErr
-- Counterexample regression: inlining an erroring `b` into an unused body removes the error,
-- so `ErrorFree` is required for `.equiv` (original fails, inlined succeeds).
#guard (letRelInline (.letRel boomP unusedBody)).map (·.2) == some .refinesRemoveErr
#guard run (.letRel boomP unusedBody) == none
#guard run (unusedBody.substRel (RelSub.single boomP)) == some [["1"], ["2"], ["NULL"], ["1"]]
-- Counterexample regression (nondeterminism): `letRelInline` refuses nondeterministic `b`.
-- (Semantically, `letRel (LIMIT 1 {1, 2}) (ref × ref)` only yields `{(1,1)}` or `{(2,2)}`,
-- whereas inlining yields `{(1,2)}` and `{(2,1)}` as well.)
#guard nondetP.deterministic == false
#guard misses letRelInline (.letRel nondetP bodyOnce)
-- Near miss: `b` referenced twice is blocked by the single-use guard `countRel .here ≤ 1`.
#guard misses letRelInline (.letRel nums (.setOp .union true (.relRef .here) (.relRef .here)))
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

end Sqlemma.Tests.M6Rewrite
