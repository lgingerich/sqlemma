import Sqlemma.EquivSearch
import Sqlemma.Normalize

/-!
# M4 tests: IR equality, catalog, `applyAt`, `normalize`, `checkEquiv`

`#guard` tests exercising every M4 deliverable (`SPEC.md` §8.3, §12):
* `DecidableEq` on `Expr`, `Plan` and `Query`;
* syntactic-equality rewrite rules (`andSelf`, `orSelf`, `iteSelf`,
  `coalesceSelf`, `unionDistinctSelf`, `intersectDistinctSelf`, `exceptSelf`);
* `catalog` (unique names, every phase rule present) and `catalogLookup`;
* `applyAt` at root and nested paths (`.input`, `.left`, `.right`, `.bound`,
  `.body`), plus `.noMatch` and `.badPath`;
* `normalize` across phases, guarantee-level filtering (`.equiv` vs `.refines`
  vs `.refinesRemoveErr`), and traces;
* `checkEquiv` answering `.equal` on semantically equivalent plans and
  `.unknown` on distinct plans.
-/

namespace Sqlemma.Tests.Normalize

abbrev P := Postgres

private def tA : Table P := ⟨"a", [.int]⟩
private def tB : Table P := ⟨"b", [.int]⟩
private def scanA : Plan P [] [.int] := .scan tA
private def scanB : Plan P [] [.int] := .scan tB
private def c0 {Γ : Ctx P} {s : Schema P} {t : P.Ty} : Expr P (.row (t :: s) :: Γ) t :=
  .var (.here .here)
private def intLit {Γ : Ctx P} (n : Int) : Expr P Γ .int := .lit (some (Int64.ofInt n))
private def boolLit {Γ : Ctx P} (b : Bool) : Expr P Γ P.boolTy := .lit (some b)
private def isOne : Expr P [.row [.int]] P.boolTy := .eq c0 (intLit 1)
private def isTwo : Expr P [.row [.int]] P.boolTy := .eq c0 (intLit 2)
private def invIsOne : Expr P [.row [.int]] P.boolTy :=
  .eq (.call .div (.cons (intLit 1) (.cons c0 .nil))) (intLit 1)

/-! ## `DecidableEq` on `Expr`, `Plan` and `Query` -/

#guard decide (isOne = isOne) = true
#guard decide (isOne = isTwo) = false
#guard decide (scanA = scanA) = true
#guard decide (scanA = scanB) = false
#guard decide ((.filter scanA isOne : Plan P [] [.int]) = .filter scanA isOne) = true
#guard decide ((.filter scanA isOne : Plan P [] [.int]) = .filter scanA isTwo) = false
#guard decide ((.join .inner scanA scanB (boolLit true) : Plan P [] [.int, .int]) =
  .join .inner scanA scanB (boolLit true)) = true
#guard decide ((.join .inner scanA scanB (boolLit true) : Plan P [] [.int, .int]) =
  .join .left scanA scanB (boolLit true)) = false

/-! ## Syntactic-equality rules (M4.1) -/

#guard andSelf (.and isOne isOne) = some (isOne, .equiv)
#guard andSelf (.and isOne isTwo) = none
#guard orSelf (.or isOne isOne) = some (isOne, .equiv)
#guard orSelf (.or isOne isTwo) = none
#guard coalesceSelf (.coalesce isOne isOne) = some (isOne, .equiv)
#guard coalesceSelf (.coalesce isOne isTwo) = none
private def volatileBool : Expr P [.row [.int]] .bool :=
  .opaqueOp { name := "volatile_bool", errorFree := true, deterministic := false } .nil
#guard andSelf (.and volatileBool volatileBool) = none
#guard orSelf (.or volatileBool volatileBool) = none
#guard coalesceSelf (.coalesce volatileBool volatileBool) = none
#guard iteSelf (.ite isOne isTwo isTwo) = some (isTwo, .equiv)
#guard iteSelf (.ite invIsOne isTwo isTwo) = some (isTwo, .refinesRemoveErr)
#guard iteSelf (.ite isOne isOne isTwo) = none

#guard unionDistinctSelf (.setOp .union false scanA scanA) = some (.distinct scanA, .equiv)
#guard unionDistinctSelf (.setOp .union false (.limit scanA [] (some 1) 0) (.limit scanA [] (some 1) 0))
  = some (.distinct (.limit scanA [] (some 1) 0), .refines)
#guard unionDistinctSelf (.setOp .union false scanA scanB) = none
#guard unionDistinctSelf (.setOp .union true scanA scanA) = none

#guard intersectDistinctSelf (.setOp .intersect false scanA scanA) = some (.distinct scanA, .equiv)
#guard intersectDistinctSelf (.setOp .intersect false (.limit scanA [] (some 1) 0) (.limit scanA [] (some 1) 0))
  = some (.distinct (.limit scanA [] (some 1) 0), .refines)
#guard intersectDistinctSelf (.setOp .intersect false scanA scanB) = none

#guard exceptSelf (.setOp .except true scanA scanA) = some (.values .nil, .equiv)
#guard exceptSelf (.setOp .except false (.filter scanA invIsOne) (.filter scanA invIsOne))
  = some (.values .nil, .refinesRemoveErr)
#guard exceptSelf (.setOp .except true scanA scanB) = none

#guard distinctSetOpAbsorb (.setOp .intersect false (.distinct scanA) scanB)
  = some (.setOp .intersect false scanA scanB, .equiv)
#guard distinctSetOpAbsorb (.setOp .intersect false scanA (.distinct scanB))
  = some (.setOp .intersect false scanA scanB, .equiv)
#guard distinctSetOpAbsorb (.setOp .union false (.distinct scanA) scanB)
  = some (.setOp .union false scanA scanB, .equiv)
#guard distinctSetOpAbsorb (.setOp .except false scanA (.distinct scanB))
  = some (.setOp .except false scanA scanB, .equiv)
#guard distinctSetOpAbsorb (.setOp .intersect true (.distinct scanA) scanB) = none
#guard distinctSetOpAbsorb (.setOp .intersect false scanA scanB) = none

/-! ## Catalog and `applyAt` (M4.2) -/

-- All catalog names are unique (126 verified rules).
private def catNames : List String := (catalog (D := P) []).map (·.name)
#guard catNames.length = 138
#guard catNames.eraseDups.length = catNames.length
#guard (catalogLookup (D := P) [] "filterTrue").isSome = true
#guard (catalogLookup (D := P) [] "decorrelate").isSome = true
#guard (catalogLookup (D := P) [] "letRelInline").isSome = true
#guard (catalogLookup (D := P) [] "filterPushWindow").isSome = true
#guard (catalogLookup (D := P) [] "letRecEmptyStep").isSome = true
#guard (catalogLookup (D := P) [] "noSuchRule").isNone = true

-- Every rule name referenced by any normalization phase exists in `catalog`.
#guard (simplifyRules ++ decorrelateRules ++ filterPushRules ++ projectRules).all
  (fun n => (catalogLookup (D := P) [] n).isSome) = true

-- `applyAt` at root, nested `.input`, `.left`, `.right`, `.bound`, `.body`, plus `.noMatch` and `.badPath`.
#guard match applyAt [] filterTrue (.filter scanA (boolLit true)) with
  | .applied q .equiv => decide (q = scanA)
  | _ => false

#guard match applyAt [.input] filterTrue (.distinct (.filter scanA (boolLit true))) with
  | .applied q .equiv => decide (q = .distinct scanA)
  | _ => false

#guard match applyAt [.left] filterTrue (.setOp .union true (.filter scanA (boolLit true)) scanB) with
  | .applied q .equiv => decide (q = .setOp .union true scanA scanB)
  | _ => false

#guard match applyAt [.right] filterTrue (.setOp .union true scanA (.filter scanB (boolLit true))) with
  | .applied q .equiv => decide (q = .setOp .union true scanA scanB)
  | _ => false

#guard match applyAt [.bound] filterTrue (.letRel (.filter scanA (boolLit true)) (.relRef .here)) with
  | .applied q .equiv => decide (q = .letRel scanA (.relRef .here))
  | _ => false

#guard match applyAt [.body] filterTrue (.letRel scanA (.filter (.relRef .here) (boolLit true))) with
  | .applied q .equiv => decide (q = .letRel scanA (.relRef .here))
  | _ => false

#guard match applyAt [] filterTrue scanA with
  | .noMatch => true
  | _ => false

#guard match applyAt [.left] filterTrue (.distinct scanA) with
  | .badPath => true
  | _ => false

/-! ## `normalize` and guarantee-level filtering (M4.3) -/

-- Simplification: `NOT NOT (a.0 = 1) AND TRUE` under `DISTINCT (DISTINCT ...)` with identity projection.
private def messyPlan : Plan P [] [.int] :=
  .project (.distinct (.distinct (.filter scanA (.and (.not (.not isOne)) (boolLit true)))))
    (.cons c0 .nil)

#guard (normalize [] .equiv 20 messyPlan).1 = .distinct (.filter scanA isOne)
#guard !(normalize [] .equiv 20 messyPlan).2.isEmpty

-- Guarantee filtering: `a.0 = 1/a.0 AND FALSE` simplifies to `VALUES ()` at `.refinesRemoveErr`
-- (dropping the erroring operand); at `.equiv` and `.refines`, `andFalse` does not fire (only
-- `filterSplit` splits off the error-free `FALSE` conjunct), so the erroring filter stays.
private def errAndFalse : Plan P [] [.int] :=
  .filter scanA (.and invIsOne (boolLit false))

#guard (normalize [] .equiv 20 errAndFalse).1 = .filter (.filter scanA invIsOne) (boolLit false)
#guard (normalize [] .refines 20 errAndFalse).1 = .filter (.filter scanA invIsOne) (boolLit false)
#guard (normalize [] .refinesRemoveErr 20 errAndFalse).1 = .values .nil

-- Guarantee filtering at `.refines`: `UNION DISTINCT` of a nondeterministic `LIMIT 1` with itself
-- simplifies at `.refines` (`unionDistinctSelf` → `DISTINCT (LIMIT 1)`, then `distinctUnique` →
-- `LIMIT 1`), and stays unchanged at `.equiv`.
private def nondetUnionSelf : Plan P [] [.int] :=
  .setOp .union false (.limit scanA [] (some 1) 0) (.limit scanA [] (some 1) 0)

#guard (normalize [] .equiv 20 nondetUnionSelf).1 = nondetUnionSelf
#guard (normalize [] .refines 20 nondetUnionSelf).1 = .limit scanA [] (some 1) 0

-- Multi-phase normalization: simplify + filter pushdown through `UNION ALL` + projection pruning.
private def multiPhasePlan : Plan P [] [.int] :=
  .project (.project (.filter (.setOp .union true scanA scanB) (.and isOne (boolLit true)))
      (.cons c0 (.cons (intLit 99) .nil)))
    (.cons c0 .nil)

private def multiPhaseExpected : Plan P [] [.int] :=
  .setOp .union true (.filter scanA isOne) (.filter scanB isOne)

#guard (normalize [] .equiv 20 multiPhasePlan).1 = multiPhaseExpected

-- Phase 2 decorrelates a correlated `EXISTS` subquery inside `normalize`.
private def corrExists : Plan P [] [.int] :=
  .filter scanA (.quant .any (.filter (.scan tB) (.eq (.var (.there (.here .here))) c0)) (boolLit true))

#guard (normalize [] .equiv 20 corrExists).1.hasDepJoin 20 = false
#guard (normalize [] .equiv 20 corrExists).1 ≠ corrExists

-- `normalize` preserves subquery `ORDER BY` (`Plan.limit p keys none 0`) at all guarantee levels
-- so PostgreSQL queries whose outer `LIMIT` relies on inner ordering are not changed.
private def orderedSubquery : Plan P [] [.int] :=
  .limit scanA [⟨.int, .here, false, false⟩] none 0

#guard (normalize [] .equiv 20 orderedSubquery).1 = orderedSubquery
#guard (normalize [] .refines 20 orderedSubquery).1 = orderedSubquery
#guard (normalize [] .refinesRemoveErr 20 orderedSubquery).1 = orderedSubquery

/-! ## `checkEquiv` (M4.3) -/

#guard checkEquiv [] 20 messyPlan (.distinct (.filter scanA isOne)) = .equal
#guard checkEquiv [] 20 multiPhasePlan multiPhaseExpected = .equal
#guard checkEquiv [] 20
  (.filter scanA (.or isOne isOne))
  (.filter scanA (.not (.not isOne))) = .equal
#guard checkEquiv [] 20 scanA scanB = .unknown
#guard checkEquiv [] 20 (.filter scanA isOne) (.filter scanA isTwo) = .unknown
-- Error-removing rewrites are not accepted by `checkEquiv` (which normalizes at `.equiv`).
#guard checkEquiv [] 20 errAndFalse (.values .nil) = .unknown

/-! ## M6 normalization: `letRel`, `window`, `letRec` -/

-- Nested `letRel` with outer filter simplifies end to end (`letRelAssoc`, `letRelId`, `letRelInline`).
private def letRelPlan : Plan P [] [.int] :=
  .filter (.letRel (.letRel scanA (.relRef .here)) (.relRef .here)) isOne

#guard (normalize [] .equiv 20 letRelPlan).1 = .filter scanA isOne
#guard checkEquiv [] 20 letRelPlan (.filter scanA isOne) = .equal

-- Unused `window` below projection is dropped; partition-key filter pushes below `window`.
private def rnPart0 : WinCall P [.int] .int :=
  ⟨.rowNumber, [.int], .cons .here .nil, [], .rows .unboundedPreceding .currentRow⟩

private def dropWinPlan : Plan P [] [.int] :=
  .project (.window scanA (.cons rnPart0 .nil))
    (.cons (.var (.here (Col.inl (D := P) (b := [.int]) .here))) .nil)

#guard (normalize [] .equiv 20 dropWinPlan).1 = scanA
#guard checkEquiv [] 20 dropWinPlan scanA = .equal

private def pushWinPlan : Plan P [] [.int, .int] :=
  .filter (.window scanA (.cons rnPart0 .nil)) (.not (.isNull c0))

#guard (normalize [] .equiv 20 pushWinPlan).1 =
  .window (.filter scanA (.not (.isNull c0))) (.cons rnPart0 .nil)

-- Empty-step `letRec` collapses to `letRel` and then eliminates to `scanA` (`letRecEmptyStep` → `letRelId`).
private def emptyStepRec : Plan P [] [.int] :=
  .letRec true scanA (.values .nil) (.relRef .here)

#guard (normalize [] .equiv 20 emptyStepRec).1 = scanA
#guard checkEquiv [] 20 emptyStepRec scanA = .equal

-- Potentially diverging dead `letRec` stays at both `.equiv` and `.refinesRemoveErr`
-- (dropping a diverging CTE is not even `.refinesRemoveErr` now that `.diverge` is distinct from `.err`).
private def deadRec : Plan P [] [.int] :=
  .letRec true scanA (.relRef .here) (scanB.rename (Ren.weaken (D := P) [] (.rel [.int])))

#guard (normalize [] .equiv 20 deadRec).1 = deadRec
#guard (normalize [] .refinesRemoveErr 20 deadRec).1 = deadRec

-- Terminating dead `letRec` with a failing base collapses to `letRel` at `.equiv`
-- (keeping the failing base) and drops to `scanB` at `.refinesRemoveErr`.
private def deadRecFailing : Plan P [] [.int] :=
  .letRec true
    (.filter scanA (.eq (.call .div (.cons (intLit 1) (.cons (intLit 0) .nil))) (intLit 1)))
    (.values .nil)
    (scanB.rename (Ren.weaken (D := P) [] (.rel [.int])))

#guard (normalize [] .equiv 20 deadRecFailing).1 != scanB
#guard (normalize [] .refinesRemoveErr 20 deadRecFailing).1 = scanB

-- `checkEquivWithTrace` does not apply `limitNoneZero` (`LIMIT ALL OFFSET 0` is not in `equivSearchRules`,
-- so a plan with `ORDER BY` + `LIMIT ALL OFFSET 0` is not collapsed into the bare input by search).
private def orderedLimitNoneZero : Plan P [] [.int] :=
  .limit scanA [⟨.int, .here, false, false⟩] none 0

#guard (checkEquivWithTrace [] 20 orderedLimitNoneZero scanA).result = .unknown

/-! ## Bidirectional equivalence search (`checkEquivWithTrace`) -/

private def tC : Table P := ⟨"c", [.int]⟩
private def scanC : Plan P [] [.int] := .scan tC
private def isThree : Expr P [.row [.int]] P.boolTy := .eq c0 (intLit 3)
private def c1 {Γ : Ctx P} {t u : P.Ty} {s : Schema P} : Expr P (.row (t :: u :: s) :: Γ) u :=
  .var (.here (.there .here))
private def c2 {Γ : Ctx P} {t u v : P.Ty} {s : Schema P} : Expr P (.row (t :: u :: v :: s) :: Γ) v :=
  .var (.here (.there (.there .here)))

-- Join commutation: `A ⋈[a = b] B` ≡ `π[swap](B ⋈[b = a] A)` (unknown to single-pass `checkEquiv`,
-- certified `.equal` by `checkEquivWithTrace`).
private def joinAB : Plan P [] [.int, .int] :=
  .join .inner scanA scanB (.eq c0 c1)
private def joinBA : Plan P [] [.int, .int] :=
  .project (.join .inner scanB scanA (.eq c0 c1))
    (Exprs.ofCols (Cols.swap (D := P) [.int] [.int]))

#guard checkEquiv [] 20 joinAB joinBA = .unknown
#guard (checkEquivWithTrace [] 20 joinAB joinBA).result = .equal

-- Projected join commutation: `π[a.0](A ⋈[a = b] B)` ≡ `π[a.0](B ⋈[b = a] A)`.
private def projJoinAB : Plan P [] [.int] := .project joinAB (.cons c0 .nil)
private def projJoinBA : Plan P [] [.int] := .project (.join .inner scanB scanA (.eq c1 c0)) (.cons c1 .nil)

#guard (checkEquivWithTrace [] 20 projJoinAB projJoinBA).result = .equal

-- 3-way join reassociation: `π[a, c]((A ⋈[a = b] B) ⋈[b = c] C)` ≡ `π[a, c](A ⋈[a = b] (B ⋈[b = c] C))`.
private def join3Left : Plan P [] [.int, .int] :=
  .project (.join .inner (.join .inner scanA scanB (.eq c0 c1)) scanC (.eq c1 c2))
    (.cons c0 (.cons c2 .nil))
private def join3Right : Plan P [] [.int, .int] :=
  .project (.join .inner scanA (.join .inner scanB scanC (.eq c0 c1)) (.eq c0 c1))
    (.cons c0 (.cons c2 .nil))

#guard checkEquiv [] 20 join3Left join3Right = .unknown
#guard (checkEquivWithTrace [] 20 join3Left join3Right).result = .equal

-- Full 3-way join reordering: `π[a, c]((A ⋈[a = b] B) ⋈[a = c] C)` ≡ `π[a, c]((A ⋈[a = c] C) ⋈[a = b] B)`.
-- Requires `joinComm` + `projectPullJoinLeft` + `joinAssocRight` + `projectFuse` + `joinComm`.
private def join3AB_C : Plan P [] [.int, .int] :=
  .project (.join .inner (.join .inner scanA scanB (.eq c0 c1)) scanC (.eq c0 c2))
    (.cons c0 (.cons c2 .nil))
private def join3AC_B : Plan P [] [.int, .int] :=
  .project (.join .inner (.join .inner scanA scanC (.eq c0 c1)) scanB (.eq c0 c2))
    (.cons c0 (.cons c1 .nil))

#guard (checkEquivWithTrace [] 20 join3AB_C join3AC_B).result = .equal

-- Stacked filter commutation and conjunctive predicate commutation.
#guard (checkEquivWithTrace [] 20
  (.filter (.filter scanA isOne) isTwo)
  (.filter (.filter scanA isTwo) isOne)).result = .equal
#guard (checkEquivWithTrace [] 20
  (.filter scanA (.and isOne isTwo))
  (.filter scanA (.and isTwo isOne))).result = .equal

-- Join condition conjunction commutation: `A ⋈[a=b ∧ a=1] B` ≡ `A ⋈[a=1 ∧ a=b] B`.
#guard (checkEquivWithTrace [] 20
  (.join .inner scanA scanB (.and (.eq c0 c1) (.eq c0 (intLit 1))))
  (.join .inner scanA scanB (.and (.eq c0 (intLit 1)) (.eq c0 c1)))).result = .equal

-- 3-way disjunction odd permutation (`orSwap`) and full reversal (`orComm` + `orAssoc` + `orSwap`).
#guard (checkEquivWithTrace [] 20
  (.filter scanA (.or isOne (.or isTwo isThree)))
  (.filter scanA (.or isTwo (.or isOne isThree)))).result = .equal
#guard (checkEquivWithTrace [] 20
  (.filter scanA (.or isOne (.or isTwo isThree)))
  (.filter scanA (.or isThree (.or isTwo isOne)))).result = .equal

-- Set-operation commutation and reassociation (`UNION ALL`, `UNION DISTINCT`, `INTERSECT`).
#guard (checkEquivWithTrace [] 20
  (.setOp .union true scanA scanB)
  (.setOp .union true scanB scanA)).result = .equal
#guard (checkEquivWithTrace [] 20
  (.setOp .union true (.setOp .union true scanA scanB) scanC)
  (.setOp .union true scanC (.setOp .union true scanB scanA))).result = .equal
#guard (checkEquivWithTrace [] 20
  (.setOp .union false scanA scanB)
  (.setOp .union false scanB scanA)).result = .equal
#guard (checkEquivWithTrace [] 20
  (.setOp .intersect true scanA scanB)
  (.setOp .intersect true scanB scanA)).result = .equal

-- Non-equivalences remain `.unknown`: distinct scans, error-removing rewrites, and non-commutative LEFT JOIN.
#guard (checkEquivWithTrace [] 20 scanA scanB).result = .unknown
#guard (checkEquivWithTrace [] 20 errAndFalse (.values .nil)).result = .unknown
#guard (checkEquivWithTrace [] 20
  (.join .left scanA scanB (.eq c0 c1))
  (.project (.join .left scanB scanA (.eq c0 c1))
    (Exprs.ofCols (Cols.swap (D := P) [.int] [.int])))).result = .unknown

-- `NOT IN` vs `NOT EXISTS`: `.unknown` without `NOT NULL` constraints, certified `.equal`
-- when both columns are `NOT NULL` (via constraint-aware `antiNAToAnti`).
private def notInPlan : Plan P [] [.int] :=
  .filter scanA (.not (.quant .any (.scan tB) (.eq (.var (.there (.here .here))) c0)))
private def notExistsPlan : Plan P [] [.int] :=
  .filter scanA (.not (.quant .any (.filter (.scan tB) (.eq c0 (.var (.there (.here .here))))) (boolLit true)))
private def bothNotNull : List (Constraint P) :=
  [.notNull tA .here, .notNull tB .here]

#guard (checkEquivWithTrace [] 20 notInPlan notExistsPlan).result = .unknown
#guard (checkEquivWithTrace bothNotNull 20 notInPlan notExistsPlan).result = .equal

-- `innerJoinUniqueToSemi`: fires when right join key is unique and projection reads only left cols;
-- returns `none` without uniqueness or when projection reads a right col.
private def pkB : List (Constraint P) := [.primaryKey tB (.cons .here .nil)]
private def projInnerAB : Plan P [] [.int] :=
  .project (.join .inner scanA scanB (.eq c0 c1)) (.cons c0 .nil)
private def projInnerABRight : Plan P [] [.int] :=
  .project (.join .inner scanA scanB (.eq c0 c1)) (.cons c1 .nil)

#guard (innerJoinUniqueToSemi pkB projInnerAB).isSome = true
#guard (innerJoinUniqueToSemi [] projInnerAB).isNone = true
#guard (innerJoinUniqueToSemi pkB projInnerABRight).isNone = true

-- `leftJoinNullToAnti`: fires when right col in `IS NULL` is `NOT NULL` and projection reads only left cols;
-- returns `none` without `NOT NULL` or when projection reads a right col.
private def nnB : List (Constraint P) := [.notNull tB .here]
private def leftNullPlan : Plan P [] [.int] :=
  .project (.filter (.join .left scanA scanB (.eq c0 c1)) (.isNull c1)) (.cons c0 .nil)
private def leftNullPlanRight : Plan P [] [.int] :=
  .project (.filter (.join .left scanA scanB (.eq c0 c1)) (.isNull c1)) (.cons c1 .nil)

#guard (leftJoinNullToAnti nnB leftNullPlan).isSome = true
#guard (leftJoinNullToAnti [] leftNullPlan).isNone = true
#guard (leftJoinNullToAnti nnB leftNullPlanRight).isNone = true
#guard (checkEquivWithTrace nnB 20 leftNullPlan notExistsPlan).result = .equal
#guard (checkEquivWithTrace bothNotNull 20 leftNullPlan notInPlan).result = .equal

-- `semiAntiDropDistinct`: fires on `.semi`/`.anti` with `.distinct` right child; `none` on `.inner`.
#guard (semiAntiDropDistinct (.join .semi scanA (.distinct scanB) (.eq c0 c1))).isSome = true
#guard (semiAntiDropDistinct (.join .anti scanA (.distinct scanB) (.eq c0 c1))).isSome = true
#guard (semiAntiDropDistinct (.join .inner scanA (.distinct scanB) (.eq c0 c1))).isNone = true

-- `semiAntiPullProjectRight`: fires when right projection is error-free & deterministic; `none` on `.inner`.
#guard (semiAntiPullProjectRight (.join .semi scanA (.project scanB (.cons c0 .nil)) (.eq c0 c1))).isSome = true
#guard (semiAntiPullProjectRight (.join .anti scanA (.project scanB (.cons (intLit 1) .nil)) (.eq c0 c1))).isSome = true
#guard (semiAntiPullProjectRight (.join .inner scanA (.project scanB (.cons c0 .nil)) (.eq c0 c1))).isNone = true

-- `semiAntiPullFilterRight`: fires when condition and right filter are error-free & deterministic;
-- `none` when right filter may error.
#guard (semiAntiPullFilterRight (.join .semi scanA (.filter scanB isOne) (.eq c0 c1))).isSome = true
#guard (semiAntiPullFilterRight (.join .semi scanA (.filter scanB invIsOne) (.eq c0 c1))).isNone = true

-- `aggInnerJoinUniqueToSemi`: fires when aggregate reads only left cols and right join key is unique;
-- `none` without uniqueness or when aggregate reads a right col.
private def aggInnerLeft : Plan P [] [.int] :=
  .aggregate (.join .inner scanA scanB (.eq c0 c1)) (.keys (.cons .here .nil)) .nil
private def aggInnerRight : Plan P [] [.int] :=
  .aggregate (.join .inner scanA scanB (.eq c0 c1)) (.keys (.cons (.there .here) .nil)) .nil

#guard (aggInnerJoinUniqueToSemi pkB aggInnerLeft).isSome = true
#guard (aggInnerJoinUniqueToSemi [] aggInnerLeft).isNone = true
#guard (aggInnerJoinUniqueToSemi pkB aggInnerRight).isNone = true

-- `depJoinProjectExprs` on `.semi`/`.anti`/`.antiNA` (e.g. `EXISTS (SELECT 1 FROM ...)`):
-- fires on error-free deterministic right projection, returns `none` when right projection may error.
private def depSemiLit : Plan P [] [.int] :=
  .depJoin .semi scanA (.project (.scan tB) (.cons (intLit 1) .nil)) (boolLit true)
private def depAntiErr : Plan P [] [.int] :=
  .depJoin .anti scanA
    (.project (.scan tB) (.cons (.call .div (.cons (intLit 1) (.cons c0 .nil))) .nil)) (boolLit true)

#guard (depJoinProjectExprs depSemiLit).isSome = true
#guard (depJoinProjectExprs depAntiErr).isNone = true

-- `aggProjectCols`: fuses column-selection projection below aggregate; `none` on non-column expr.
private def aggOverColProj : Plan P [] [.int] :=
  .aggregate (.project (.join .inner scanA scanB (.eq c0 c1)) (.cons c1 .nil))
    (.keys (.cons .here .nil)) .nil
private def aggOverLitProj : Plan P [] [.int] :=
  .aggregate (.project scanA (.cons (intLit 1) .nil)) (.keys (.cons .here .nil)) .nil

#guard (aggProjectCols aggOverColProj).isSome = true
#guard (aggProjectCols aggOverLitProj).isNone = true

-- `neToNotEq`: fires on `Op.ne`, returns `none` on `Op.lt`.
private def neZero : Expr P [.row [.int]] P.boolTy :=
  .call (Postgres.Op.ne .int) (.cons c0 (.cons (intLit 0) .nil))
private def ltZero : Expr P [.row [.int]] P.boolTy :=
  .call (Postgres.Op.lt .int) (.cons c0 (.cons (intLit 0) .nil))

#guard neToNotEq neZero = some (.not (.eq c0 (intLit 0)), .equiv)
#guard neToNotEq ltZero = none

-- `filterPullJoinLeft` and `filterPullJoinRight`: lift error-free deterministic filters out of inner joins;
-- return `none` on error-prone filters or `.left` joins.
#guard (filterPullJoinLeft (.join .inner (.filter scanA isOne) scanB (boolLit true))).isSome = true
#guard (filterPullJoinLeft (.join .inner (.filter scanA invIsOne) scanB (boolLit true))).isNone = true
#guard (filterPullJoinLeft (.join .left (.filter scanA isOne) scanB (boolLit true))).isNone = true
#guard (filterPullJoinRight (.join .inner scanA (.filter scanB isOne) (boolLit true))).isSome = true
#guard (filterPullJoinRight (.join .inner scanA (.filter scanB invIsOne) (boolLit true))).isNone = true

-- `filterIsNullNotNull`: fires on `IS NOT NULL` when column is `NOT NULL`; `none` without constraint.
private def nnA : List (Constraint P) := [.notNull tA .here]
#guard (filterIsNullNotNull nnA (.filter scanA (.not (.isNull c0)))).isSome = true
#guard (filterIsNullNotNull [] (.filter scanA (.not (.isNull c0)))).isNone = true

-- `joinCondToFilter`: fires on non-TRUE inner join condition; `none` on `TRUE` or `.left` join.
#guard (joinCondToFilter (.join .inner scanA scanB (.eq c0 c1))).isSome = true
#guard (joinCondToFilter (.join .inner scanA scanB (boolLit true))).isNone = true
#guard (joinCondToFilter (.join .left scanA scanB (.eq c0 c1))).isNone = true

-- `leftJoinToInnerFK`: fires on `NOT NULL` FK child → parent; `none` without FK.
private def fkAB : List (Constraint P) :=
  [.notNull tA .here, .foreignKey tA tB (.cons .here .nil) (.cons .here .nil)]
#guard (leftJoinToInnerFK fkAB (.join .left scanA scanB (.eq c0 c1))).isSome = true
#guard (leftJoinToInnerFK [] (.join .left scanA scanB (.eq c0 c1))).isNone = true

-- `constFold`: folds literal `1 + 2 → 3`; `none` when an argument is a variable.
private def addLit : Expr P [.row [.int]] .int :=
  .call Postgres.Op.add (.cons (intLit 1) (.cons (intLit 2) .nil))
private def addVar : Expr P [.row [.int]] .int :=
  .call Postgres.Op.add (.cons c0 (.cons (intLit 2) .nil))
#guard match constFold addLit with
  | some (e, .equiv) => e.beq (intLit 3)
  | _ => false
#guard (constFold addVar).isNone = true

-- `filterRedundantEq` and `filterEqRewrite`: transitive equality elimination and
-- star-tree canonicalization on stacked equality filters; near-miss on `x = x` without inner edge.
private def t3 : Table P := ⟨"t3", [.int, .int, .int]⟩
private def c0_3 : Expr P [.row [.int, .int, .int]] .int := .var (.here .here)
private def c1_3 : Expr P [.row [.int, .int, .int]] .int := .var (.here (.there .here))
private def c2_3 : Expr P [.row [.int, .int, .int]] .int := .var (.here (.there (.there .here)))
private def transBase : Plan P [] [.int, .int, .int] :=
  .filter (.filter (.scan t3) (.eq c0_3 c1_3)) (.eq c1_3 c2_3)

#guard filterRedundantEq (.filter transBase (.eq c0_3 c2_3)) = some (transBase, .equiv)
#guard filterRedundantEq (.filter (.scan t3) (.eq c0_3 c0_3)) = none
#guard filterEqRewrite (.filter (.filter (.scan t3) (.eq c0_3 c1_3)) (.eq c1_3 c2_3))
  = some (.filter (.filter (.scan t3) (.eq c0_3 c1_3)) (.eq c0_3 c2_3), .equiv)
#guard filterEqRewrite (.filter (.filter (.scan t3) (.eq c0_3 c1_3)) (.eq c0_3 c2_3)) = none

-- Regression (L1): `findCanonReorder` descends into `Plan.opaquePlan` children.
private def dummyOp : OpaquePlan P [[.int, .int]] [.int, .int] :=
  ⟨"op", "", true, true⟩
private def opaqueJoinBA : Plan P [] [.int, .int] :=
  .opaquePlan dummyOp (.cons (.join .inner scanB scanA (boolLit true)) .nil)
private def opaqueJoinAB : Plan P [] [.int, .int] :=
  .opaquePlan dummyOp (.cons (.project (.join .inner scanA scanB (boolLit true))
    (Exprs.ofCols (Cols.swap (D := P) [.int] [.int]))) .nil)

#guard (checkEquivWithTrace [] 20 opaqueJoinBA opaqueJoinAB).result = .equal

-- Regression (M4): composite-key FK join elimination fires in `normalize` before
-- `joinCondSplit` splits `c1 = p1 AND c2 = p2`.
private def tChild : Table P := ⟨"child", [.int, .int]⟩
private def tParent : Table P := ⟨"parent", [.int, .int]⟩
private def fkComposite : List (Constraint P) :=
  [ .notNull tChild .here
  , .notNull tChild (.there .here)
  , .primaryKey tParent (.cons .here (.cons (.there .here) .nil))
  , .foreignKey tChild tParent
      (.cons .here (.cons (.there .here) .nil))
      (.cons .here (.cons (.there .here) .nil))
  ]
private def compositeFKJoin : Plan P [] [.int] :=
  .project
    (.join .inner (.scan tChild) (.scan tParent)
      (.and
        (.eq (.var (.here .here)) (.var (.here (.there (.there .here)))))
        (.eq (.var (.here (.there .here))) (.var (.here (.there (.there (.there .here))))))))
    (.cons (.var (.here .here)) .nil)

#guard (normalize fkComposite .equiv 20 compositeFKJoin).1 =
  .project (.scan tChild) (.cons (.var (.here .here)) .nil)

-- Regression (L2): `Plan.window` propagates `notNullColsWith`, `atMostOneRow`,
-- `uniqueKeys`, and `funcDepCol` on the input-schema prefix.
private def winRowNum : WinCalls P [.int] [P.rankTy] :=
  .cons ⟨.rowNumber, [], .nil, [], .rows .unboundedPreceding .currentRow⟩ .nil
private def winScanA : Plan P [] [.int, P.rankTy] :=
  .window scanA winRowNum
private def winOneRow : Plan P [] [.int, P.rankTy] :=
  .window (.limit scanA [] (some 1) 0) winRowNum

#guard winScanA.notNullWith nnA .here = true
#guard winScanA.notNullWith nnA (.there .here) = false
#guard winOneRow.atMostOneRow [] = true
#guard winScanA.atMostOneRow [] = false
#guard winScanA.uniqueKeys [.primaryKey tA (.cons .here .nil)] (.cons .here .nil) = true
#guard winScanA.uniqueKeys [] (.cons .here .nil) = false
#guard winScanA.funcDepCol [.primaryKey tA (.cons .here .nil)] (.cons .here .nil) .here = true

-- Regression (L2): `depJoinJoin` falls back to commuting `r₁` when `r₂` is uncorrelated
-- but not error-free, and `r₁` is uncorrelated and error-free.
private def invIsOneUnderOuter : Expr P [.row [.int], .row [.int]] P.boolTy :=
  .eq (.call Postgres.Op.div (.cons (intLit 1) (.cons (.var (.here .here)) .nil))) (intLit 1)
private def depJoinFallbackPlan : Plan P [] [.int, .int, .int] :=
  .depJoin .inner scanA
    (.join .inner (.scan tB) (.filter (.scan tC) invIsOneUnderOuter) (boolLit true))
    (boolLit true)

#guard (depJoinJoin depJoinFallbackPlan).isSome = true

-- Regression: `opErrorFreeArgs` certifies literal-pattern `LIKE` (without trailing `\`)
-- and literal-length `SUBSTRING` (with non-negative length) as error-free.
private def txtCol : Expr P [.row [.text]] .text := .var (.here .here)
private def txtLit (s : String) : Expr P [.row [.text]] .text := .lit (some s)
private def i4Lit (n : Int) : Expr P [.row [.text]] .int4 := .lit (some (Int32.ofInt n))

#guard (Expr.call Postgres.Op.like (.cons txtCol (.cons (txtLit "B%") .nil))).errorFree = true
#guard (Expr.call Postgres.Op.like (.cons txtCol (.cons (txtLit "abc\\") .nil))).errorFree = false
#guard (Expr.call Postgres.Op.like (.cons txtCol (.cons (Expr.lit (D := P) (t := .text) none) .nil))).errorFree = true
#guard (Expr.call Postgres.Op.like (.cons txtCol (.cons txtCol .nil))).errorFree = false
#guard (Expr.call Postgres.Op.substringFromFor
  (.cons txtCol (.cons (i4Lit 1) (.cons (i4Lit 5) .nil)))).errorFree = true
#guard (Expr.call Postgres.Op.substringFromFor
  (.cons txtCol (.cons (i4Lit 1) (.cons (i4Lit (-1)) .nil)))).errorFree = false
#guard (Expr.call Postgres.Op.substringFromFor
  (.cons txtCol (.cons (i4Lit 1) (.cons (Expr.lit (D := P) (t := .int4) none) .nil)))).errorFree = true

-- Fire and near-miss tests for `projectPullSemiAntiLeft` and `filterPushSemiAntiLeft`.
private def projSemiPlan : Plan P [] [.int] :=
  .join .semi (.project scanA (.cons c0 .nil)) scanB (boolLit true)
private def projAntiPlan : Plan P [] [.int] :=
  .join .anti (.project scanA (.cons c0 .nil)) scanB (boolLit true)
private def projSemiNonColPlan : Plan P [] [.int] :=
  .join .semi (.project scanA (.cons (intLit 1) .nil)) scanB (boolLit true)

#guard (projectPullSemiAntiLeft projSemiPlan).isSome = true
#guard (projectPullSemiAntiLeft projAntiPlan).isSome = true
#guard (projectPullSemiAntiLeft projSemiNonColPlan).isNone = true
#guard (projectPullSemiAntiLeft (.join .semi scanA scanB (boolLit true))).isNone = true

private def fltSemiPlan : Plan P [] [.int] :=
  .filter (.join .semi scanA scanB (boolLit true)) isOne
private def fltAntiPlan : Plan P [] [.int] :=
  .filter (.join .anti scanA scanB (boolLit true)) isOne
private def fltSemiErrPlan : Plan P [] [.int] :=
  .filter (.join .semi scanA scanB (boolLit true)) invIsOne
private def fltSemiCondErrPlan : Plan P [] [.int] :=
  .filter (.join .semi scanA scanB
    (.eq (.call .div (.cons (intLit 1) (.cons (.var (.here .here)) .nil))) (intLit 1))) isOne

#guard ((filterPushSemiAntiLeft fltSemiPlan).map Prod.snd) = some .equiv
#guard ((filterPushSemiAntiLeft fltAntiPlan).map Prod.snd) = some .equiv
#guard ((filterPushSemiAntiLeft fltSemiCondErrPlan).map Prod.snd) = some .refinesRemoveErr
#guard (filterPushSemiAntiLeft fltSemiErrPlan).isNone = true

-- Fire and near-miss tests for `semiAntiPullJoinLeft` and `semiAntiPullJoinRight`.
private def semiJoinLeftPlan : Plan P [] [.int, .int] :=
  .join .inner (.join .semi scanA scanB (.eq c0 c1)) scanC (.eq c0 c1)
private def antiJoinLeftPlan : Plan P [] [.int, .int] :=
  .join .inner (.join .anti scanA scanB (.eq c0 c1)) scanC (.eq c0 c1)
private def semiJoinRightPlan : Plan P [] [.int, .int] :=
  .join .inner scanA (.join .semi scanB scanC (.eq c0 c1)) (.eq c0 c1)
private def antiJoinRightPlan : Plan P [] [.int, .int] :=
  .join .inner scanA (.join .anti scanB scanC (.eq c0 c1)) (.eq c0 c1)
private def semiJoinErrPlan : Plan P [] [.int, .int] :=
  .join .inner (.join .semi scanA scanB
    (.eq (.call .div (.cons (intLit 1) (.cons c0 .nil))) c1)) scanC (.eq c0 c1)

#guard ((semiAntiPullJoinLeft semiJoinLeftPlan).map Prod.snd) = some .equiv
#guard ((semiAntiPullJoinLeft antiJoinLeftPlan).map Prod.snd) = some .equiv
#guard (semiAntiPullJoinLeft semiJoinErrPlan).isNone = true
#guard (semiAntiPullJoinLeft (.join .left (.join .semi scanA scanB (.eq c0 c1)) scanC (.eq c0 c1))).isNone = true
#guard ((semiAntiPullJoinRight semiJoinRightPlan).map Prod.snd) = some .equiv
#guard ((semiAntiPullJoinRight antiJoinRightPlan).map Prod.snd) = some .equiv
#guard (semiAntiPullJoinRight (.join .left scanA (.join .semi scanB scanC (.eq c0 c1)) (.eq c0 c1))).isNone = true

-- End-to-end TPC-H Q18-shaped 4-way join:
-- `agg ((((c ⋈ o) ⋈ big_l) ⋈ l))` ↔ `agg ((c ⋈ o ⋈ l) ⋉ big_l)` where `big_l` is unique on its key.
private def tOrders : Table P := ⟨"o", [.int, .int]⟩
private def scanO : Plan P [] [.int, .int] := .scan tOrders
private def q18BigL : Plan P [] [.int] :=
  .project
    (.filter
      (.aggregate scanC (.keys (.cons .here .nil))
        (.cons ⟨[], .countStar, .nil, false, none, []⟩ .nil))
      (.call (.gt .int) (.cons (.var (.here (.there .here))) (.cons (intLit 300) .nil))))
    (.cons (.var (.here .here)) .nil)

private def q18PlanInner : Plan P [] [.int] :=
  .aggregate
    (.join .inner
      (.join .inner
        (.join .inner scanA scanO (.eq (.var (.here .here)) (.var (.here (.there .here)))))
        q18BigL
        (.eq (.var (.here (.there (.there .here)))) (.var (.here (.there (.there (.there .here)))))))
      scanC
      (.eq (.var (.here (.there (.there .here)))) (.var (.here (.there (.there (.there (.there .here))))))))
    (.keys (.cons .here .nil)) .nil

private def q18PlanSemi : Plan P [] [.int] :=
  .aggregate
    (.join .semi
      (.join .inner
        (.join .inner scanA scanO (.eq (.var (.here .here)) (.var (.here (.there .here)))))
        scanC
        (.eq (.var (.here (.there (.there .here)))) (.var (.here (.there (.there (.there .here)))))))
      q18BigL
      (.eq (.var (.here (.there (.there .here)))) (.var (.here (.there (.there (.there (.there .here))))))))
    (.keys (.cons .here .nil)) .nil

#guard (checkEquivWithTrace [] 20 q18PlanInner q18PlanSemi).result = .equal

-- TPC-DS Q01-shaped multi-reference CTE (`letRel`) + correlated scalar aggregate subquery
-- + filter/project pushdown: when the scalar aggregate subquery is error-free (e.g. `MAX`),
-- `Expr.errorFree` recognizes `scalar .errorOnMany` over `.aggregate _ .scalar _` and
-- `checkEquivWithTrace` certifies `.equal`.
private def q01CteA : Plan P [] [.int, .int] :=
  .aggregate
    (.filter (.join .inner scanO scanA (boolLit true))
      (.and (.eq (.var (.here .here)) (.var (.here (.there (.there .here)))))
            (.eq (.var (.here (.there (.there .here)))) (intLit 2000))))
    (.keys (.cons .here .nil))
    (.cons ⟨[.int], .max .int, .cons (.there .here) .nil, false, none, []⟩ .nil)

private def q01CteB : Plan P [] [.int, .int] :=
  .aggregate
    (.join .inner scanO
      (.project (.filter scanA (.eq c0 (intLit 2000))) (.cons c0 .nil))
      (.eq (.var (.here .here)) (.var (.here (.there (.there .here))))))
    (.keys (.cons .here .nil))
    (.cons ⟨[.int], .max .int, .cons (.there .here) .nil, false, none, []⟩ .nil)

private def q01CorrSubq : Expr P [.row [.int, .int, .int], .rel [.int, .int]] .int :=
  .scalar .errorOnMany
    (.aggregate
      (.filter (.relRef (.there .here))
        (.eq (.var (.there (.here .here))) (.var (.here .here))))
      .scalar
      (.cons ⟨[.int], .max .int, .cons (.there .here) .nil, false, none, []⟩ .nil))

private def q01PlanA : Plan P [] [.int] :=
  .letRel q01CteA
    (.project
      (.filter (.join .inner (.relRef .here) (.scan tB) (boolLit true))
        (.and (.call (.gt .int) (.cons (.var (.here (.there .here))) (.cons q01CorrSubq .nil)))
              (.and (.eq (.var (.here .here)) (.var (.here (.there (.there .here)))))
                    (.eq (.var (.here (.there (.there .here)))) (intLit 7)))))
      (.cons (.var (.here .here)) .nil))

private def q01PlanB : Plan P [] [.int] :=
  .letRel q01CteB
    (.project
      (.filter
        (.join .inner (.relRef .here)
          (.project (.filter (.scan tB) (.eq c0 (intLit 7))) (.cons c0 .nil))
          (.eq (.var (.here .here)) (.var (.here (.there (.there .here))))))
        (.call (.gt .int) (.cons (.var (.here (.there .here))) (.cons q01CorrSubq .nil))))
      (.cons (.var (.here .here)) .nil))

#guard q01CorrSubq.errorFree = true
#guard (checkEquivWithTrace [] 20 q01PlanA q01PlanB).result = .equal

-- Counterexample regression tests for `tpch_q01_arith_distribute` (`a * (1 - b) ↔ a - a * b`):
-- unsound on PostgreSQL `NUMERIC` due to `±Infinity` (`+Inf * (1 - 2) = -Inf ≠ NaN = +Inf - +Inf * 2`)
-- and `numeric_value_out_of_range` overflow (`10^131071 * (1 - 10)` succeeds, `10^131071 * 10` overflows).
private def pgEnv : Postgres.Env := { tzOffsetSec := 0 }
private def evalNumDistLhs (a b : Postgres.Numeric) : Except Unit (Option Postgres.Numeric) :=
  match Postgres.evalOp pgEnv .subN (.cons (some (.finite 1 0)) (.cons (some b) .nil)) with
  | .error e => .error e
  | .ok d => Postgres.evalOp pgEnv .mulN (.cons (some a) (.cons d .nil))
private def evalNumDistRhs (a b : Postgres.Numeric) : Except Unit (Option Postgres.Numeric) :=
  match Postgres.evalOp pgEnv .mulN (.cons (some a) (.cons (some b) .nil)) with
  | .error e => .error e
  | .ok prod => Postgres.evalOp pgEnv .subN (.cons (some a) (.cons prod .nil))

#guard (match evalNumDistLhs .posInf (.finite 2 0) with | .ok (some .negInf) => true | _ => false)
#guard (match evalNumDistRhs .posInf (.finite 2 0) with | .ok (some .nan) => true | _ => false)
#guard (match evalNumDistLhs (.finite (10 ^ 131071) 0) (.finite 10 0) with
  | .ok (some (.finite c 0)) => c == -9 * (10 ^ 131071)
  | _ => false)
#guard (match evalNumDistRhs (.finite (10 ^ 131071) 0) (.finite 10 0) with | .error () => true | _ => false)

-- Counterexample regression test for `tpcds_q01_push_filters` (`avg(numeric) * 1.2` overflow):
-- `9 * 10^131071` is a valid `NUMERIC`, but `(9 * 10^131071) * 1.2` raises `numeric_value_out_of_range`.
#guard Postgres.isValidNumeric (.finite (9 * 10 ^ 131071) 0) = true
#guard (match Postgres.evalOp pgEnv .mulN
  (.cons (some (.finite (9 * 10 ^ 131071) 0)) (.cons (some (.finite 12 1)) .nil)) with
  | .error () => true | _ => false)

-- Fire and near-miss tests for `filterPushLeftJoinLeft`.
private def fltLeftJoinLeftCol : Plan P [] [.int, .int] :=
  .filter (.join .left scanA scanB (.eq c0 c1)) (.eq c0 (intLit 1))
private def fltLeftJoinRightCol : Plan P [] [.int, .int] :=
  .filter (.join .left scanA scanB (.eq c0 c1)) (.eq c1 (intLit 1))
#guard ((filterPushLeftJoinLeft fltLeftJoinLeftCol).map Prod.snd) = some .equiv
#guard (filterPushLeftJoinLeft fltLeftJoinRightCol).isNone = true

-- Fire and near-miss tests for `CASE`/`COALESCE`/`NULLIF` rules.
private def eCol0 : Expr P [.row [.int, .int]] .int := .var (.here .here)
private def eCol1 : Expr P [.row [.int, .int]] .int := .var (.here (.there .here))
private def eCond : Expr P [.row [.int, .int]] .bool := .eq eCol0 (intLit 0)

private def checkExprRule (res : Option (Expr P [.row [.int, .int]] .int × Guarantee))
    (expected : Expr P [.row [.int, .int]] .int) (g : Guarantee := .equiv) : Bool :=
  match res with
  | some (e, g') => e.beq expected && g' == g
  | none => false

#guard checkExprRule (iteIsNullToCoalesce (.ite (.isNull eCol0) eCol1 eCol0)) (.coalesce eCol0 eCol1)
#guard checkExprRule (iteIsNullToCoalesce (.ite (.not (.isNull eCol0)) eCol0 eCol1)) (.coalesce eCol0 eCol1)
#guard (iteIsNullToCoalesce (.ite (.isNull eCol0) eCol0 eCol1)).isNone = true

#guard checkExprRule (iteNullIfSelf (.ite (.eq eCol0 eCol0) (.lit none) eCol0)) (.lit none)
#guard (iteNullIfSelf (.ite (.eq eCol0 eCol1) (.lit none) eCol0)).isNone = true

#guard checkExprRule (iteNestedSameCond (.ite eCond (.ite eCond eCol0 eCol1) (intLit 2)))
  (.ite eCond eCol0 (intLit 2))
#guard checkExprRule (iteNestedSameCond (.ite eCond (intLit 2) (.ite eCond eCol0 eCol1)))
  (.ite eCond (intLit 2) eCol1)
#guard (iteNestedSameCond (.ite eCond eCol0 eCol1)).isNone = true

private def eCondNN : Expr P [.row [.int, .int]] .bool := .notDistinct eCol0 (intLit 0)
#guard checkExprRule (iteNotCond (.ite (.not eCondNN) eCol0 eCol1)) (.ite eCondNN eCol1 eCol0)
#guard (iteNotCond (.ite (.not eCond) eCol0 eCol1)).isNone = true
#guard (iteNotCond (.ite eCondNN eCol0 eCol1)).isNone = true

-- Fire and near-miss tests for `aggEmptyValues` and `aggDistinctDrop`.
private def aggEmptyPlan : Plan P [] [.int] :=
  .aggregate (.values (s := ([.int] : Schema P)) .nil) (.keys (.cons .here .nil)) .nil
private def aggScalarEmptyPlan : Plan P [] [] :=
  .aggregate (.values (s := ([.int] : Schema P)) .nil) .scalar .nil
#guard (aggEmptyValues aggEmptyPlan) == some (.values .nil, .equiv)
#guard (aggEmptyValues aggScalarEmptyPlan).isNone = true

private def aggDistDropPlan : Plan P [] [.int] :=
  .aggregate (.distinct scanA) (.keys (.cons .here .nil)) .nil
private def aggDistCountCall : AggCall P [.int] .int :=
  ⟨[], .countStar, .nil, false, none, []⟩
private def aggDistNoDropPlan : Plan P [] [.int, .int] :=
  .aggregate (.distinct scanA) (.keys (.cons .here .nil)) (.cons aggDistCountCall .nil)
#guard (aggDistinctDrop aggDistDropPlan) ==
  some (.aggregate scanA (.keys (.cons .here .nil)) .nil, .equiv)
#guard (aggDistinctDrop aggDistNoDropPlan).isNone = true

-- Fire and near-miss tests for `windowUniqueDropOrder` and `windowUniqueDropPartition`.
private def tPair : Table P := ⟨"tp", [.int, .int]⟩
private def cPairUniq : List (Constraint P) := [.unique tPair (.cons .here .nil) true]
private def winCallOrder : WinCall P [.int, .int] P.rankTy :=
  ⟨.rowNumber, [.int], .cons .here .nil, [⟨.int, .there .here, true, false⟩],
    .rows .unboundedPreceding .currentRow⟩
private def winCallExtraPart : WinCall P [.int, .int] P.rankTy :=
  ⟨.rowNumber, [.int, .int], .cons .here (.cons (.there .here) .nil), [],
    .rows .unboundedPreceding .currentRow⟩
private def winPlanOrder : Plan P [] [.int, .int, P.rankTy] :=
  .window (.scan tPair) (.cons winCallOrder .nil)
private def winPlanNoOrder : Plan P [] [.int, .int, P.rankTy] :=
  .window (.scan tPair) (.cons { winCallOrder with orderBy := [] } .nil)
private def winPlanExtraPart : Plan P [] [.int, .int, P.rankTy] :=
  .window (.scan tPair) (.cons winCallExtraPart .nil)
#guard ((windowUniqueDropOrder cPairUniq winPlanOrder).map Prod.snd) = some .equiv
#guard (windowUniqueDropOrder [] winPlanOrder).isNone = true
#guard ((windowUniqueDropPartition cPairUniq winPlanExtraPart).map Prod.snd) = some .equiv
#guard (windowUniqueDropPartition [] winPlanExtraPart).isNone = true

-- End-to-end `checkEquivWithTrace` checks exercising the new rules.
#guard (checkEquivWithTrace [] 20
  (.project scanA (.cons (.ite (.isNull (.var (.here .here))) (intLit 0) (.var (.here .here))) .nil))
  (.project scanA (.cons (.coalesce (.var (.here .here)) (intLit 0)) .nil))).result = .equal
#guard (checkEquivWithTrace cPairUniq 20 winPlanOrder winPlanNoOrder).result = .equal

end Sqlemma.Tests.Normalize
