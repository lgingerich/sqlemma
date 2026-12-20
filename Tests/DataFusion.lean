import Sqlemma.Dialects.DataFusion
import Sqlemma.Core.Exec
import Sqlemma.EquivSearch
import Sqlemma.Normalize

/-!
# `DataFusion` dialect `#guard` tests (M8.1)

Pins `DataFusion` semantics and rewrite behavior:
* IEEE-754 non-trapping float division (`1.0 / 0.0 = +Inf`, `0.0 / 0.0 = NaN`);
* DataFusion 56 / Arrow 60 float equality and `DISTINCT` grouping
  (`-NaN < -Inf < -finite < -0.0 = +0.0 < +finite < +Inf < +NaN`, `NaN = NaN` is `true`,
  `-0.0 = +0.0` is `true`, `-0.0 < +0.0` is `false`, while `cmp` (`ORDER BY`) sorts `-0.0 < +0.0`;
  `eqIsKeyEq`/`keyIsId` kept conservatively `false`);
* Wrapping integer `+`/`-`/`*`/unary `-` (`uint8`, `int8`) and checked `/`/`%` trapping on
  div-by-zero and `MIN / -1` / `MIN % -1` (`int32`, `int8`);
* `Decimal128` scale normalization (`1.0` and `1.00` share grouping key, `DISTINCT` deduplicates);
* Widening vs. narrowing casts;
* `filterSplit` certifying `.equiv` on `float64` division (vs. `.refinesRemoveErr` on `int32` division)
  and `normalize` simplifying `DataFusion` plans.
-/

namespace Sqlemma.Tests.DataFusion

abbrev DF := DataFusion

private def env : DF.Env := {}

private def posInf : Float := 1.0 / 0.0
private def negZero : Float := -(0.0 : Float)
private def nanF : Float := 0.0 / 0.0

private def isOkSome {α : Type} [DecidableEq α] (e : Except Unit (Option α)) (v : α) : Bool :=
  match e with
  | .ok (some x) => decide (x = v)
  | _ => false

private def isErr {α : Type} (e : Except Unit α) : Bool :=
  match e with
  | .error () => true
  | .ok _ => false

/-! ## IEEE-754 non-trapping float arithmetic -/

#guard match DataFusion.evalOp env (.divFloat .f64)
    (.cons (some (1.0 : Float)) (.cons (some (0.0 : Float)) .nil)) with
  | .ok (some (v : Float)) => v.isInf && v > 0.0
  | _ => false

#guard match DataFusion.evalOp env (.divFloat .f64)
    (.cons (some (0.0 : Float)) (.cons (some (0.0 : Float)) .nil)) with
  | .ok (some (v : Float)) => v.isNaN
  | _ => false

#guard match DataFusion.evalOp env (.divFloat .f32)
    (.cons (some (1.0 : Float32)) (.cons (some (0.0 : Float32)) .nil)) with
  | .ok (some (v : Float32)) => v.isInf && v > (0.0 : Float32)
  | _ => false

#guard DataFusion.opErrorFree (.divFloat .f64) = true
#guard DataFusion.opErrorFree (.divFloat .f32) = true

/-! ## DataFusion 56 normalized `total_cmp` float equality & `DISTINCT` grouping -/

#guard DataFusion.eqIsKeyEq .float64 = false
#guard DataFusion.eqIsKeyEq .float32 = false
#guard isOkSome (DataFusion.evalEq .float64 nanF nanF) true
#guard isOkSome (DataFusion.evalEq .float64 negZero (0.0 : Float)) true
#guard isOkSome (DataFusion.evalOp env (.ne .float64)
    (.cons (some nanF) (.cons (some nanF) .nil))) false
#guard isOkSome (DataFusion.evalOp env (.lt .float64)
    (.cons (some negZero) (.cons (some (0.0 : Float)) .nil))) false
#guard DataFusion.cmp .float64 negZero (0.0 : Float) = .lt
#guard isOkSome (DataFusion.evalOp env (.gt .float64)
    (.cons (some nanF) (.cons (some (1.0 : Float)) .nil))) true

private def fTable : Table DF := ⟨"f", [.float64]⟩
private def fDb : DB DF := ⟨fun t =>
  match t with
  | ⟨"f", [.float64]⟩ =>
    [ .cons (some (0.0 : Float)) .nil,
      .cons (some negZero) .nil,
      .cons (some nanF) .nil,
      .cons (some nanF) .nil ]
  | _ => []⟩

-- `DISTINCT` collapses `-0.0` with `+0.0` and deduplicates identical `NaN`s (4 rows → 2).
#guard match exec env fDb .nil (.distinct (.scan fTable)) defaultRecFuel with
  | .ok rows => rows.length == 2
  | .error _ => false

/-! ## Wrapping `+`/`-`/`*`/unary `-` and checked `/`/`%` (`uint8`, `int32`, `int8`) -/

#guard isOkSome (DataFusion.evalOp env (.addInt .u8)
    (.cons (some (255 : UInt8)) (.cons (some (1 : UInt8)) .nil))) (0 : UInt8)

#guard isOkSome (DataFusion.evalOp env (.subInt .u8)
    (.cons (some (0 : UInt8)) (.cons (some (1 : UInt8)) .nil))) (255 : UInt8)

#guard isOkSome (DataFusion.evalOp env (.addInt .u8)
    (.cons (some (200 : UInt8)) (.cons (some (55 : UInt8)) .nil))) (255 : UInt8)

#guard isErr (DataFusion.evalOp env (.divInt .i32)
    (.cons (some (10 : Int32)) (.cons (some (0 : Int32)) .nil)))

#guard isOkSome (DataFusion.evalOp env (.divInt .i32)
    (.cons (some (10 : Int32)) (.cons (some (3 : Int32)) .nil))) (3 : Int32)

#guard isErr (DataFusion.evalOp env (.modInt .i32)
    (.cons (some Int32.minValue) (.cons (some (-1 : Int32)) .nil)))

#guard isErr (DataFusion.evalOp env (.modInt .i8)
    (.cons (some Int8.minValue) (.cons (some (-1 : Int8)) .nil)))

#guard isOkSome (DataFusion.evalOp env (.negInt .i8)
    (.cons (some Int8.minValue) .nil)) Int8.minValue

/-! ## `Decimal128` scale normalization and `DISTINCT` -/

private def dec10 : DataFusion.Decimal128 := ⟨10, 1⟩   -- 1.0
private def dec100 : DataFusion.Decimal128 := ⟨100, 2⟩ -- 1.00

#guard DataFusion.gkey .decimal128 dec10 = DataFusion.gkey .decimal128 dec100
#guard isOkSome (DataFusion.evalEq .decimal128 dec10 dec100) true
#guard DataFusion.keyIsId .decimal128 = false
#guard DataFusion.eqIsKeyEq .decimal128 = true

private def decTable : Table DF := ⟨"d", [.decimal128]⟩
private def decDb : DB DF := ⟨fun t =>
  match t with
  | ⟨"d", [.decimal128]⟩ =>
    [ .cons (some dec10) .nil, .cons (some dec100) .nil ]
  | _ => []⟩

#guard match exec env decDb .nil (.distinct (.scan decTable)) defaultRecFuel with
  | .ok rows => rows.length == 1
  | .error _ => false

/-! ## Casts and aggregates -/

#guard DataFusion.opErrorFree (.cast .int8 .int64) = true
#guard DataFusion.opErrorFree (.cast .uint8 .int16) = true
#guard DataFusion.opErrorFree (.cast .int32 .float64) = true
#guard DataFusion.opErrorFree (.cast .int32 .uint8) = false
#guard DataFusion.opErrorFree (.cast .int32 .decimal128) = false
#guard DataFusion.opErrorFree (.cast .decimal128 .decimal128) = false

#guard isOkSome (DataFusion.evalOp env (.cast .int8 .int64) (.cons (some (-5 : Int8)) .nil)) (-5 : Int64)
#guard isErr (DataFusion.evalOp env (.cast .int32 .uint8) (.cons (some (-1 : Int32)) .nil))

-- Single-rounding `Decimal128 → Float64/Float32` casts at scale ≥ 23 (exact `3.0` / `-3.0`).
#guard match DataFusion.evalOp env (.cast .decimal128 .float64)
    (.cons (some (⟨3 * (10 : Int) ^ 23, 23⟩ : DataFusion.Decimal128)) .nil) with
  | .ok (some (v : Float)) => v.toBits == 0x4008000000000000
  | _ => false
#guard match DataFusion.evalOp env (.cast .decimal128 .float64)
    (.cons (some (⟨-(3 * (10 : Int) ^ 23), 23⟩ : DataFusion.Decimal128)) .nil) with
  | .ok (some (v : Float)) => v.toBits == 0xc008000000000000
  | _ => false
#guard match DataFusion.evalOp env (.cast .decimal128 .float32)
    (.cons (some (⟨3 * (10 : Int) ^ 23, 23⟩ : DataFusion.Decimal128)) .nil) with
  | .ok (some (v : Float32)) => v.toBits == (3.0 : Float32).toBits
  | _ => false

#guard isOkSome (DataFusion.evalAgg env .countStar []) (0 : Int64)
#guard isOkSome (DataFusion.evalAgg env (.sumInt .u8)
    [.cons (some (200 : UInt8)) .nil, .cons (some (100 : UInt8)) .nil]) (300 : UInt64)

-- Wrapping `SUM` on `int64`, `uint64`, and `decimal128` matches DataFusion 56 `add_wrapping`
-- and is total (`aggErrorFree = true`) and abelian (`aggPermInvariant = true`).
#guard DataFusion.aggErrorFree (.sumInt .i64) = true
#guard DataFusion.aggPermInvariant (.sumInt .i64) = true
#guard DataFusion.aggErrorFree .sumDec = true
#guard DataFusion.aggPermInvariant .sumDec = true
#guard isOkSome (DataFusion.evalAgg env (.sumInt .i64)
    [.cons (some Int64.maxValue) .nil, .cons (some (1 : Int64)) .nil]) Int64.minValue
#guard isOkSome (DataFusion.evalAgg env (.sumInt .i64)
    [.cons (some Int64.maxValue) .nil, .cons (some (1 : Int64)) .nil, .cons (some (-1 : Int64)) .nil])
    Int64.maxValue
#guard isOkSome (DataFusion.evalAgg env (.sumInt .u64)
    [.cons (some (UInt64.ofNat (2 ^ 64 - 1))) .nil, .cons (some (1 : UInt64)) .nil]) (0 : UInt64)
#guard isOkSome (DataFusion.evalAgg env .sumDec
    [.cons (some (⟨Int.ofNat (2 ^ 127 - 1), 2⟩ : DataFusion.Decimal128)) .nil,
     .cons (some (⟨1, 2⟩ : DataFusion.Decimal128)) .nil])
    (⟨-(Int.ofNat (2 ^ 127)), 2⟩ : DataFusion.Decimal128)

/-! ## Rewrites and `normalize` on `DataFusion` -/

private def c0f : Expr DF [.row [.float64]] .float64 := .var (.here .here)
private def xPos : Expr DF [.row [.float64]] DF.boolTy :=
  .call (.gt .float64) (.cons c0f (.cons (.lit (some (0.0 : Float))) .nil))
private def invGtTwo : Expr DF [.row [.float64]] DF.boolTy :=
  .call (.gt .float64)
    (.cons (.call (.divFloat .f64) (.cons (.lit (some (1.0 : Float))) (.cons c0f .nil)))
      (.cons (.lit (some (2.0 : Float))) .nil))

-- `filterSplit` certifies `.equiv` on `float64` division in `DataFusion`!
#guard filterSplit (.filter (.scan fTable) (.and xPos invGtTwo)) =
  some (.filter (.filter (.scan fTable) xPos) invGtTwo, .equiv)

-- By contrast, `int32` division is checked (`opErrorFree = false`), so `filterSplit` certifies `.refinesRemoveErr`.
private def iTable : Table DF := ⟨"i", [.int32]⟩
private def c0i : Expr DF [.row [.int32]] .int32 := .var (.here .here)
private def iPos : Expr DF [.row [.int32]] DF.boolTy :=
  .call (.gt .int32) (.cons c0i (.cons (.lit (some (0 : Int32))) .nil))
private def iInvGtTwo : Expr DF [.row [.int32]] DF.boolTy :=
  .call (.gt .int32)
    (.cons (.call (.divInt .i32) (.cons (.lit (some (10 : Int32))) (.cons c0i .nil)))
      (.cons (.lit (some (2 : Int32))) .nil))

#guard filterSplit (.filter (.scan iTable) (.and iPos iInvGtTwo)) =
  some (.filter (.filter (.scan iTable) iPos) iInvGtTwo, .refinesRemoveErr)

-- `normalize` simplifies DataFusion plans (e.g. `filter true` and `andSelf`).
#guard (normalize (D := DF) (Γ := []) [] .equiv 10 (.filter (.scan fTable) (.lit (some true)))).1 =
  .scan fTable

#guard (normalize (D := DF) (Γ := []) [] .equiv 10 (.filter (.scan fTable) (.and xPos xPos))).1 =
  .filter (.scan fTable) xPos

-- Regression (H9): `findCanonReorder` respects `D.eqIsKeyEq` on `float64` equality, so
-- canonicalization does not abort on `col1 = col0` and still commutes `t2 ⋈ t1` to `t1 ⋈ t2`.
private def fTable1 : Table DF := ⟨"f1", [.float64]⟩
private def fTable2 : Table DF := ⟨"f2", [.float64]⟩
private def fCol0 : Expr DF [.row [.float64, .float64]] .float64 := .var (.here .here)
private def fCol1 : Expr DF [.row [.float64, .float64]] .float64 := .var (.here (.there .here))
private def fJoin21 : Plan DF [] [.float64, .float64] :=
  .filter (.join .inner (.scan fTable2) (.scan fTable1) (.lit (some true))) (.eq fCol1 fCol0)

#guard
  let table := catalog (D := DF) []
  let flat := resolvePhaseRules table canonFlatRuleNames
  let lift := resolvePhaseRules table projLiftRuleNames
  let eq := resolvePhaseRules table canonEqRuleNames
  let (canon, steps) := canonicalizeLoop table flat lift eq 20 50 fJoin21
  steps.any (fun s => s.rule == "joinComm") &&
    !(steps.any (fun s => s.rule == "eqComm")) &&
    canon != fJoin21

/-! ## Regression tests: exact IEEE-754 `fmod`, `intToFloat32`, `avgInt` -/

-- Exact IEEE-754 `float64Rem` / `float32Rem` on large quotients, `|x/y| ≥ 2^53`, and `-0.0` (H10)
#guard
  let r := DataFusion.float64Rem 1e300 1e-100
  !r.isNaN && !r.isInf && r >= 0.0 && r < 1e-100
#guard DataFusion.float64Rem 1e17 3.0 == 1.0
#guard (DataFusion.float64Rem (-4.0) 2.0).toBits == 0x8000000000000000
#guard
  let r := DataFusion.float32Rem (1e30 : Float32) (1e-20 : Float32)
  !r.isNaN && !r.isInf && r >= (0.0 : Float32) && r < (1e-20 : Float32)

-- Direct `Int → Float32` rounding without intermediate `Float64` double-rounding (M7)
#guard (DataFusion.intToFloat32 4611686843061108735).toBits == 0x5e800001

-- `avgInt` accumulates left-to-right in `Float64` and is not permutation-invariant (M9)
#guard DataFusion.aggPermInvariant (.avgInt .i64) = false
#guard
  let big : Int64 := Int64.ofInt (2 ^ 53)
  let one : Int64 := 1
  let r1 := DataFusion.evalAgg env (.avgInt .i64)
    [.cons (some big) .nil, .cons (some one) .nil, .cons (some one) .nil]
  let r2 := DataFusion.evalAgg env (.avgInt .i64)
    [.cons (some one) .nil, .cons (some one) .nil, .cons (some big) .nil]
  match r1, r2 with
  | .ok (some v1), .ok (some v2) => v1.toBits != v2.toBits
  | _, _ => false

-- Wave 6A-1: `DataFusion.constFoldOp` and `DataFusion.opErrorFreeArgs`
#guard (DataFusion.constFoldOp (.addInt .i64)
  (.cons (some (3 : Int64)) (.cons (some (4 : Int64)) .nil)) == some (some (7 : Int64)))
#guard (DataFusion.constFoldOp (.divInt .i64)
  (.cons (some (7 : Int64)) (.cons (some (0 : Int64)) .nil))).isNone
-- `upper`/`lower` stay unfolded in `constFoldOp` (ASCII-only approximation vs full Unicode)
#guard (DataFusion.constFoldOp .upper (.cons (some "abc") .nil)).isNone
#guard (DataFusion.constFoldOp .lower (.cons (some "ABC") .nil)).isNone
#guard DataFusion.opErrorFreeArgs (.divInt .i64)
  (.cons none (.cons (some (some (2 : Int64))) .nil)) = true
#guard DataFusion.opErrorFreeArgs (.divInt .i64)
  (.cons none (.cons (some (some (-1 : Int64))) .nil)) = false
#guard DataFusion.opErrorFreeArgs (.divInt .i64)
  (.cons none (.cons (some (some (0 : Int64))) .nil)) = false
#guard DataFusion.opErrorFreeArgs (.modInt .i64)
  (.cons none (.cons (some (some (3 : Int64))) .nil)) = true
#guard DataFusion.opErrorFreeArgs (.modInt .i64)
  (.cons none (.cons (some (some (-1 : Int64))) .nil)) = false
#guard DataFusion.opErrorFreeArgs (.divInt .u32)
  (.cons none (.cons (some (some (1 : UInt32))) .nil)) = true
#guard DataFusion.opErrorFreeArgs (.divInt .u32)
  (.cons none (.cons (some (some (0 : UInt32))) .nil)) = false

end Sqlemma.Tests.DataFusion
