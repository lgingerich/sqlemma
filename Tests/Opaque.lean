import Sqlemma.Core.Exec
import Sqlemma.Dialects.Postgres
import Sqlemma.Normalize

/-!
# M7.1 tests: Opaque operators and uninterpreted functions

`#guard` tests exercising `OpaqueOp`, `OpaquePlan`, `Expr.opaqueOp`,
`Plan.opaquePlan`, and `Plans` (`SPEC.md` §4.2, §6.1, §12 M7.1):

* `DecidableEq` on `OpaqueOp`, `OpaquePlan`, `Expr.opaqueOp`, `Plan.opaquePlan`, `Plans`;
* `Subst` (`rename`, `subst`, `strengthen`, `substRel`) through opaque nodes;
* `Exec` returning `.error .opaqueOp` on `Expr.opaqueOp` and `Plan.opaquePlan`;
* `Static` analyses (`errorFree`, `deterministic`, `nullRejects` on strict opaque UDFs,
  `respectsKeys`, `notNullWith`) and `Unique` analyses (`atMostOneRow`, `uniqueKeys`);
* `applyAt` descending via `Step.child` (valid index, `.noMatch`, out-of-range `.badPath`);
* `normalize` optimizing relational subtrees both above and below `Plan.opaquePlan`,
  and preserving volatile (`deterministic := false`) opaque expressions;
* `leftJoinToInner` on a strict opaque predicate and `filterSplit` on an error-free
  opaque predicate.
-/

namespace Sqlemma.Tests.Opaque

abbrev P := Postgres

private def tA : Table P := ⟨"a", [.int]⟩
private def tB : Table P := ⟨"b", [.int]⟩
private def scanA : Plan P [] [.int] := .scan tA
private def scanB : Plan P [] [.int] := .scan tB
private def c0 {Γ : Ctx P} {s : Schema P} {t : P.Ty} : Expr P (.row (t :: s) :: Γ) t :=
  .var (.here .here)
private def c1 {Γ : Ctx P} {s : Schema P} {t u : P.Ty} : Expr P (.row (t :: u :: s) :: Γ) u :=
  .var (.here (.there .here))
private def boolLit {Γ : Ctx P} (b : Bool) : Expr P Γ P.boolTy := .lit (some b)
private def intLit {Γ : Ctx P} (n : Int) : Expr P Γ .int := .lit (some (Int64.ofInt n))

-- Opaque scalar operators with various flag combinations.
private def udfVolatile : OpaqueOp P [.int] P.boolTy :=
  { name := "my_volatile_pred", payload := "v1" }

private def udfStrictEF : OpaqueOp P [.int] P.boolTy :=
  { name := "my_strict_pred", payload := "v1", errorFree := true, strict := true,
    deterministic := true }

private def udfStrictMayErr : OpaqueOp P [.int] P.boolTy :=
  { name := "my_strict_err_pred", payload := "v1", errorFree := false, strict := true,
    deterministic := true }

private def udfRealArg : OpaqueOp P [.real] .int :=
  { name := "float_bits", payload := "", errorFree := true, strict := true, deterministic := true }

-- Opaque relational operator taking two `[.int]` inputs and producing `[.int]`.
private def opMerge : OpaquePlan P [[.int], [.int]] [.int] :=
  { name := "custom_merge", payload := "algo=fast", errorFree := true, deterministic := true }

private def opVolatilePlan : OpaquePlan P [[.int]] [.int] :=
  { name := "custom_sample", payload := "rate=0.1", errorFree := false, deterministic := false }

private def eVolatile {Γ : Ctx P} : Expr P (.row [.int] :: Γ) P.boolTy :=
  .opaqueOp udfVolatile (.cons c0 .nil)

private def eStrictEF {Γ : Ctx P} : Expr P (.row [.int] :: Γ) P.boolTy :=
  .opaqueOp udfStrictEF (.cons c0 .nil)

private def eStrictRight {Γ : Ctx P} : Expr P (.row [.int, .int] :: Γ) P.boolTy :=
  .opaqueOp udfStrictEF (.cons c1 .nil)

private def eStrictRightErr {Γ : Ctx P} : Expr P (.row [.int, .int] :: Γ) P.boolTy :=
  .opaqueOp udfStrictMayErr (.cons c1 .nil)

private def pMerge : Plan P [] [.int] :=
  .opaquePlan opMerge (.cons scanA (.cons scanB .nil))

/-! ## `DecidableEq` -/

#guard decide (udfVolatile = udfVolatile) = true
#guard decide (udfVolatile = udfStrictEF) = false
#guard decide (opMerge = opMerge) = true
#guard decide ((eVolatile : Expr P [.row [.int]] P.boolTy) = eVolatile) = true
#guard decide ((eVolatile : Expr P [.row [.int]] P.boolTy) = eStrictEF) = false
#guard decide (pMerge = pMerge) = true
#guard decide (pMerge = .opaquePlan opMerge (.cons scanB (.cons scanA .nil))) = false

/-! ## `Subst` (`rename`, `subst`, `strengthen`, `substRel`) -/

#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).rename (Ren.id _) = eStrictEF
#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).subst (Sub.id _) = eStrictEF
#guard pMerge.rename (Ren.id _) = pMerge
#guard pMerge.subst (Sub.id _) = pMerge
#guard (pMerge.rename (Ren.weaken [] (.row [Postgres.Ty.int]))).strengthen = some pMerge

private def pMergeWithRel : Plan P [.rel [.int]] [.int] :=
  .opaquePlan opMerge (.cons (.relRef .here) (.cons (.scan tB) .nil))

#guard pMergeWithRel.substRel (RelSub.single scanA) = pMerge
#guard pMergeWithRel.countRel .here = 1

/-! ## `Exec` returns `.error .opaqueOp` -/

private def emptyDB : DB P := ⟨fun _ => []⟩
private def defaultEnv : P.Env := {}

private def row1 : Row P [.int] := .cons (some (Int64.ofInt 1)) .nil

#guard match execE defaultEnv emptyDB (.row row1 .nil) eStrictEF with
  | .error .opaqueOp => true
  | _ => false
#guard match exec defaultEnv emptyDB .nil pMerge with
  | .error .opaqueOp => true
  | _ => false

/-! ## Static and uniqueness analyses -/

-- `errorFree`
#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).errorFree = true
#guard (eVolatile : Expr P [.row [.int]] P.boolTy).errorFree = false
#guard pMerge.errorFree = true
#guard (.opaquePlan opVolatilePlan (.cons scanA .nil) : Plan P [] [.int]).errorFree = false

-- `deterministic`
#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).deterministic = true
#guard (eVolatile : Expr P [.row [.int]] P.boolTy).deterministic = false
#guard pMerge.deterministic = true
#guard (.opaquePlan opVolatilePlan (.cons scanA .nil) : Plan P [] [.int]).deterministic = false

-- `nullRejects` on strict opaque UDF
#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).nullRejects .here = true
#guard (eVolatile : Expr P [.row [.int]] P.boolTy).nullRejects .here = false
#guard (eStrictRight : Expr P [.row [.int, .int]] P.boolTy).nullRejects (.there .here) = true
#guard (eStrictRight : Expr P [.row [.int, .int]] P.boolTy).nullRejects .here = false

-- `respectsKeys` (requires `deterministic` and `keyIsId` on all argument types)
#guard (eStrictEF : Expr P [.row [.int]] P.boolTy).respectsKeys = true
#guard (eVolatile : Expr P [.row [.int]] P.boolTy).respectsKeys = false
#guard (Expr.opaqueOp udfRealArg (.cons c0 .nil) : Expr P [.row [.real]] .int).respectsKeys = false

-- `notNullWith`, `atMostOneRow`, `uniqueKeys` are conservative `false` on `Plan.opaquePlan`
#guard pMerge.notNullWith [] .here = false
#guard pMerge.atMostOneRow [] = false
#guard pMerge.uniqueKeys [] (.cons .here .nil) = false

/-! ## `applyAt` with `Step.child` -/

private def pNested : Plan P [] [.int] :=
  .opaquePlan opMerge
    (.cons (.filter scanA (boolLit true)) (.cons (.distinct (.distinct scanB)) .nil))

#guard match applyAt [.child 0] filterTrue pNested with
  | .applied (.opaquePlan _ (.cons (.scan t) (.cons (.distinct (.distinct _)) .nil))) .equiv =>
    t == tA
  | _ => false

#guard match applyAt [.child 1] distinctIdem pNested with
  | .applied (.opaquePlan _ (.cons (.filter _ _) (.cons (.distinct (.scan t)) .nil))) .equiv =>
    t == tB
  | _ => false

#guard match applyAt [.child 0] distinctIdem pNested with
  | .noMatch => true
  | _ => false

#guard match applyAt [.child 2] filterTrue pNested with
  | .badPath => true
  | _ => false

/-! ## `normalize` optimizes above and below `Plan.opaquePlan` -/

private def pAboveAndBelow : Plan P [] [.int] :=
  .filter
    (.opaquePlan opMerge
      (.cons (.filter scanA (.not (.not (boolLit true))))
        (.cons (.distinct (.distinct scanB)) .nil)))
    (.and (boolLit true) (boolLit true))

private def pExpectedNorm : Plan P [] [.int] :=
  .opaquePlan opMerge (.cons scanA (.cons (.distinct scanB) .nil))

#guard (normalize [] .equiv 20 pAboveAndBelow).1 = pExpectedNorm
#guard (normalize [] .equiv 20 pAboveAndBelow).2.any fun s => s.path.head? == some (.child 0)
#guard (normalize [] .equiv 20 pAboveAndBelow).2.any fun s => s.path.head? == some (.child 1)

/-! ## `normalize` preserves volatile (`deterministic := false`) opaque expressions -/

-- `filterPushProject` must NOT fire when the projection computes a volatile opaque UDF,
-- because `Sub.ofExprs` requires deterministic projected expressions.
private def udfVolatileInt : OpaqueOp P [.int] .int :=
  { name := "rand_offset", payload := "", errorFree := true, strict := false,
    deterministic := false }

private def pVolatileProj : Plan P [] [.int] :=
  .filter
    (.project scanA (.cons (.opaqueOp udfVolatileInt (.cons c0 .nil)) .nil))
    (.eq c0 (intLit 0))

#guard filterPushProject pVolatileProj = none
#guard (normalize [] .equiv 20 pVolatileProj).1 = pVolatileProj

/-! ## Rewrite rules using `OpaqueOp` flags -/

-- `LEFT JOIN` → `INNER JOIN` on a strict opaque predicate over the right column:
-- `.equiv` when error-free, `.refinesRemoveErr` when it may error.
private def pLeftStrictEF : Plan P [] [.int, .int] :=
  .filter (.join .left scanA scanB (boolLit true)) eStrictRight

private def pLeftStrictErr : Plan P [] [.int, .int] :=
  .filter (.join .left scanA scanB (boolLit true)) eStrictRightErr

#guard leftJoinToInner pLeftStrictEF =
  some (.filter (.join .inner scanA scanB (boolLit true)) eStrictRight, .equiv)

#guard leftJoinToInner pLeftStrictErr =
  some (.filter (.join .inner scanA scanB (boolLit true)) eStrictRightErr, .refinesRemoveErr)

-- `filterSplit` on an error-free opaque predicate certifies `.equiv`.
private def pFilterSplitEF : Plan P [] [.int] :=
  .filter scanA (.and (.eq c0 (intLit 1)) eStrictEF)

#guard filterSplit pFilterSplitEF =
  some (.filter (.filter scanA (.eq c0 (intLit 1))) eStrictEF, .equiv)

end Sqlemma.Tests.Opaque
