module

public import Sqlemma.Core.Dialect
public import Sqlemma.Dialects.Common

/-!
# The `DataFusion` dialect

Apache DataFusion / Apache Arrow SQL semantics (`SPEC.md` §5, §12 M8).

This is the second lawful dialect in `sqlemma`, demonstrating that the polymorphic
IR, semantics, static analyses, rewrite rules, and normalizer work unchanged across
genuinely different SQL engines.

Key semantic differences from `Postgres` (`Sqlemma/Dialects/Postgres.lean`):

* **Floating-point equality, ordering, and grouping (`float32`, `float64`):**
  Apache DataFusion 56 (`datafusion-common::float_semantics`, `datafusion-physical-expr-common::datum`)
  over Arrow 60 (`arrow-ord`, `arrow-array::ArrowNativeTypeOp`) uses IEEE-754 `totalOrder`
  with one normalization: **`-0.0` is normalized to `+0.0`** before equality, scalar comparisons
  (`<`, `<=`, `>`, `>=`, `=`, `<>`, `IS [NOT] DISTINCT FROM`), hashing, `GROUP BY`, `DISTINCT`,
  and equijoins (`-NaN < -Infinity < -finite < -0.0 = +0.0 < +finite < +Infinity < +NaN`,
  so `-0.0 = +0.0` is `TRUE`, `-0.0 < +0.0` is `FALSE`, and identical `NaN` bit patterns compare
  equal while distinct `NaN` sign/payload bits — e.g. `-NaN` vs `+NaN` — remain distinct under
  `total_cmp`, matching `float_semantics::normalize_float`).
  `ORDER BY` / `MIN` / `MAX` (`cmp`) still follow unnormalized `totalOrder` (`compare_floats`),
  sorting `-0.0` before `+0.0`.
  `eqIsKeyEq` and `keyIsId` are kept conservatively `false` on `float32`/`float64`
  (strictly weaker than `true`, so rewrites remain sound even under engines or
  configurations that use IEEE-754 `==` on floats, and architecture-independent with respect to
  CPU-produced `NaN` sign bits).
* **Non-trapping IEEE-754 floating-point arithmetic (`float32`, `float64`):**
  In DataFusion / Arrow, floating-point `+`, `-`, `*`, `/`, `%`, unary `-`, and
  `abs` follow IEEE-754 non-trapping arithmetic: `1.0 / 0.0 = +Infinity`,
  `0.0 / 0.0 = NaN`, and overflow produces `±Infinity` without raising an error.
  Hence **`opErrorFree = true`** for all floating-point arithmetic operators (and
  `aggErrorFree = true` for `sumFloat`, `avgFloat`), whereas `Postgres` traps on
  division by zero and overflow (`opErrorFree = false`). Consequently, rewrite
  rules such as `filter_split` certify `.equiv` on float division predicates in
  `DataFusion` where they can only certify `.refinesRemoveErr` in `Postgres`.
* **Signed and unsigned fixed-width integers (`int8`..`int64`, `uint8`..`uint64`):**
  Arrow integer types include 8/16/32/64-bit signed and unsigned integers.
  In Apache DataFusion 56's default configuration (`datafusion-physical-expr`
  `BinaryExpr` with `fail_on_overflow = false` and `NegativeExpr`), integer
  `+`, `-`, `*`, and unary `-` use two's-complement wrapping arithmetic
  (`add_wrapping`, `sub_wrapping`, `mul_wrapping`, `neg_wrapping`), whereas
  `/` and `%` use checked arithmetic (`div`, `rem`, trapping on division/remainder
  by zero and `MIN / -1` / `MIN % -1`). `opErrorFree` is kept conservatively `false`
  on all integer arithmetic operators so rewrites stay sound even if
  `fail_on_overflow = true` is enabled.
  `SUM` on signed integers returns `int64`, on unsigned integers returns `uint64`, and on
  `decimal128` returns `decimal128`; in Apache DataFusion 56 (`datafusion-functions-aggregate`
  `src/sum.rs`, `PrimitiveGroupsAccumulator`, `SumAccumulator`, `SlidingSumAccumulator`,
  `DistinctSumAccumulator`, and `arrow::compute::sum`), `SUM` has no `fail_on_overflow` mode and
  unconditionally accumulates via two's-complement `add_wrapping` (`i64`/`u64` mod `2^64`,
  `i128` mod `2^128`), which is total (`aggErrorFree = true`) and abelian (`aggPermInvariant = true`).
  `AVG` on integers returns `float64` (`aggErrorFree = true`).
  Window ranking (`rankTy`) is `uint64` (`UInt64`).
* **Exact decimals (`decimal128`):**
  Arrow `Decimal128` stores a signed 128-bit coefficient (`|coeff| ≤ 10^38 - 1`)
  and scale (`scale ≤ 38`). `Val .decimal128` preserves scale so `1.0` (`⟨10, 1⟩`)
  and `1.00` (`⟨100, 2⟩`) are distinct values, while `gkey` (`Decimal128.normalize`)
  strips trailing fractional zeros and maps zero to `⟨0, 0⟩` (`keyIsId .decimal128 = false`,
  `eqIsKeyEq .decimal128 = true`).
* **Temporal types (`date32`, `timestamp`):**
  `date32` is `Int32` days since Unix epoch `1970-01-01`; `timestamp` is `Int64`
  ticks since `1970-01-01 00:00:00 UTC`. Both have `keyIsId = true` and `eqIsKeyEq = true`.
* **Strings (`utf8`):**
  UTF-8 strings compared lexicographically by Unicode scalar value (`keyIsId = true`,
  `eqIsKeyEq = true`). `concat`, `upper`, and `lower` are strict and error-free.
  Simplification ceiling for `upper`/`lower`: `DataFusion.evalOp` implements ASCII-only case
  mapping (`asciiUpper`/`asciiLower`), whereas DataFusion 56 uses Rust's Unicode
  `str::to_uppercase`/`str::to_lowercase`; `sqlemma-datafusion` therefore lowers SQL
  `UPPER`/`LOWER` as `opaqueOp` with `errorFree`/`strict`/`deterministic` flags, and
  `DataFusion.constFoldOp` must not fold `.upper`/`.lower`. Upgrade path: implement full Unicode
  case mapping in `Dialects/Common.lean`.
-/

@[expose] public section

namespace Sqlemma

namespace DataFusion

open Dialects

/-- Session environment for `DataFusion` (`SPEC.md` §5). -/
structure Env where
  deriving DecidableEq, Repr

/-- Exact Arrow `Decimal128` value (`coeff × 10^(-scale)`). -/
structure Decimal128 where
  coeff : Int
  scale : Nat
  deriving DecidableEq, Repr

namespace Decimal128

/-- Maximum absolute coefficient for Arrow `Decimal128` (38 decimal digits: `10^38 - 1`). -/
def maxCoeff : Int := (10 : Int) ^ 38 - 1

/-- Maximum scale for Arrow `Decimal128`. -/
def maxScale : Nat := 38

/-- Strip trailing fractional zeros by structural recursion on the scale. -/
def stripTrailingZeros (c : Int) : Nat → Int × Nat
  | 0 => (c, 0)
  | s + 1 =>
    if c % 10 == 0 then stripTrailingZeros (c / 10) s
    else (c, s + 1)

/-- Canonical grouping key for `Decimal128`: strips trailing fractional zeros and
normalizes every zero representation to `⟨0, 0⟩`. -/
def normalize (d : Decimal128) : Decimal128 :=
  if d.coeff == 0 then ⟨0, 0⟩
  else
    let (c, s) := stripTrailingZeros d.coeff d.scale
    ⟨c, s⟩

/-- Exact total preorder on `Decimal128`: compares `a.coeff * 10^b.scale` with
`b.coeff * 10^a.scale`. -/
def cmp (a b : Decimal128) : Ordering :=
  compare (a.coeff * Int.ofNat (10 ^ b.scale)) (b.coeff * Int.ofNat (10 ^ a.scale))

/-- Unchecked exact addition of two `Decimal128` values (result scale `max a.scale b.scale`). -/
def addRaw (a b : Decimal128) : Decimal128 :=
  let s := max a.scale b.scale
  ⟨a.coeff * Int.ofNat (10 ^ (s - a.scale)) + b.coeff * Int.ofNat (10 ^ (s - b.scale)), s⟩

/-- Checked `Decimal128` constructor enforcing Arrow's 38-digit precision and scale bounds. -/
def checked (d : Decimal128) : Except Unit (Option Decimal128) :=
  if -maxCoeff ≤ d.coeff ∧ d.coeff ≤ maxCoeff ∧ d.scale ≤ maxScale then
    .ok (some d)
  else
    .error ()

end Decimal128

/-- Column types of `DataFusion` (Apache Arrow SQL types). -/
inductive Ty where
  | bool
  | int8
  | int16
  | int32
  | int64
  | uint8
  | uint16
  | uint32
  | uint64
  | float32
  | float64
  | utf8
  | decimal128
  | date32
  | timestamp
  deriving DecidableEq, Repr

/-- Non-null values for each `DataFusion` column type. -/
def Val : Ty → Type
  | .bool => Bool
  | .int8 => Int8
  | .int16 => Int16
  | .int32 => Int32
  | .int64 => Int64
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .float32 => Float32
  | .float64 => Float
  | .utf8 => String
  | .decimal128 => Decimal128
  | .date32 => Int32
  | .timestamp => Int64

instance valDecEq : (t : Ty) → DecidableEq (Val t)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int8 => inferInstanceAs (DecidableEq Int8)
  | .int16 => inferInstanceAs (DecidableEq Int16)
  | .int32 => inferInstanceAs (DecidableEq Int32)
  | .int64 => inferInstanceAs (DecidableEq Int64)
  | .uint8 => inferInstanceAs (DecidableEq UInt8)
  | .uint16 => inferInstanceAs (DecidableEq UInt16)
  | .uint32 => inferInstanceAs (DecidableEq UInt32)
  | .uint64 => inferInstanceAs (DecidableEq UInt64)
  | .float32 => float32DecEq
  | .float64 => floatDecEq
  | .utf8 => inferInstanceAs (DecidableEq String)
  | .decimal128 => inferInstanceAs (DecidableEq Decimal128)
  | .date32 => inferInstanceAs (DecidableEq Int32)
  | .timestamp => inferInstanceAs (DecidableEq Int64)

/-- Exact IEEE-754 `totalOrder` key for binary32 (`float32`), matching Rust `f32::total_cmp`
and DataFusion 56 `float_semantics::compare_floats` (`ORDER BY` / `MIN` / `MAX`):
`-NaN < -Infinity < -finite < -0.0 < +0.0 < +finite < +Infinity < +NaN`. -/
def float32OrderKey (x : Float32) : Int :=
  let bits := x.toBits
  if (bits >>> 31) == 0 then Int.ofNat bits.toNat
  else -(Int.ofNat (bits &&& 0x7fffffff).toNat) - 1

/-- Normalized `totalOrder` key for binary32 (`float32`), matching DataFusion 56
`float_semantics::normalize_float` (`-0.0` normalized to `+0.0`, all other bit patterns
ordered by `totalOrder`). Used for `=`, `<>`, `<`, `<=`, `>`, `>=`, `IS [NOT] DISTINCT FROM`,
`GROUP BY`, `DISTINCT`, and equijoins. -/
def float32NormKey (x : Float32) : Int :=
  if x.toBits == 0x80000000 then 0 else float32OrderKey x

/-- Exact IEEE-754 `totalOrder` key for binary64 (`float64`), matching Rust `f64::total_cmp`
and DataFusion 56 `float_semantics::compare_floats` (`ORDER BY` / `MIN` / `MAX`):
`-NaN < -Infinity < -finite < -0.0 < +0.0 < +finite < +Infinity < +NaN`. -/
def float64OrderKey (x : Float) : Int :=
  let bits := x.toBits
  if (bits >>> 63) == 0 then Int.ofNat bits.toNat
  else -(Int.ofNat (bits &&& 0x7fffffffffffffff).toNat) - 1

/-- Normalized `totalOrder` key for binary64 (`float64`), matching DataFusion 56
`float_semantics::normalize_float` (`-0.0` normalized to `+0.0`, all other bit patterns
ordered by `totalOrder`). Used for `=`, `<>`, `<`, `<=`, `>`, `>=`, `IS [NOT] DISTINCT FROM`,
`GROUP BY`, `DISTINCT`, and equijoins. -/
def float64NormKey (x : Float) : Int :=
  if x.toBits == 0x8000000000000000 then 0 else float64OrderKey x

/-- Grouping-key type: `Int` order keys for `float32`/`float64`, normalized `Decimal128`
for `decimal128`, and value identity for all other types. -/
def GKey : Ty → Type
  | .bool => Bool
  | .int8 => Int8
  | .int16 => Int16
  | .int32 => Int32
  | .int64 => Int64
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .float32 => Int
  | .float64 => Int
  | .utf8 => String
  | .decimal128 => Decimal128
  | .date32 => Int32
  | .timestamp => Int64

instance keyDecEq : (t : Ty) → DecidableEq (GKey t)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int8 => inferInstanceAs (DecidableEq Int8)
  | .int16 => inferInstanceAs (DecidableEq Int16)
  | .int32 => inferInstanceAs (DecidableEq Int32)
  | .int64 => inferInstanceAs (DecidableEq Int64)
  | .uint8 => inferInstanceAs (DecidableEq UInt8)
  | .uint16 => inferInstanceAs (DecidableEq UInt16)
  | .uint32 => inferInstanceAs (DecidableEq UInt32)
  | .uint64 => inferInstanceAs (DecidableEq UInt64)
  | .float32 => inferInstanceAs (DecidableEq Int)
  | .float64 => inferInstanceAs (DecidableEq Int)
  | .utf8 => inferInstanceAs (DecidableEq String)
  | .decimal128 => inferInstanceAs (DecidableEq Decimal128)
  | .date32 => inferInstanceAs (DecidableEq Int32)
  | .timestamp => inferInstanceAs (DecidableEq Int64)

/-- Grouping key of a non-null `DataFusion` value. -/
def gkey : (t : Ty) → Val t → GKey t
  | .bool, v => v
  | .int8, v => v
  | .int16, v => v
  | .int32, v => v
  | .int64, v => v
  | .uint8, v => v
  | .uint16, v => v
  | .uint32, v => v
  | .uint64, v => v
  | .float32, v => float32NormKey v
  | .float64, v => float64NormKey v
  | .utf8, v => v
  | .decimal128, v => Decimal128.normalize v
  | .date32, v => v
  | .timestamp, v => v

/-- Total preorder on non-null `DataFusion` values (`ORDER BY` / `MIN` / `MAX`):
booleans `FALSE < TRUE`, integers numerically, floats by `float32OrderKey`/`float64OrderKey`
(DataFusion 56 `float_semantics::compare_floats` / `total_cmp`:
`-NaN < -Inf < -finite < -0.0 < +0.0 < +finite < +Inf < +NaN`), UTF-8 strings by code point,
and `decimal128` by exact rational value. -/
def cmp : (t : Ty) → Val t → Val t → Ordering
  | .bool, x, y => compare (α := Bool) x y
  | .int8, x, y => compare x.toInt y.toInt
  | .int16, x, y => compare x.toInt y.toInt
  | .int32, x, y => compare x.toInt y.toInt
  | .int64, x, y => compare x.toInt y.toInt
  | .uint8, x, y => compare (Int.ofNat x.toNat) (Int.ofNat y.toNat)
  | .uint16, x, y => compare (Int.ofNat x.toNat) (Int.ofNat y.toNat)
  | .uint32, x, y => compare (Int.ofNat x.toNat) (Int.ofNat y.toNat)
  | .uint64, x, y => compare (Int.ofNat x.toNat) (Int.ofNat y.toNat)
  | .float32, x, y => compare (float32OrderKey x) (float32OrderKey y)
  | .float64, x, y => compare (float64OrderKey x) (float64OrderKey y)
  | .utf8, x, y => cmpText x.toList y.toList
  | .decimal128, x, y => Decimal128.cmp x y
  | .date32, x, y => compare x.toInt y.toInt
  | .timestamp, x, y => compare x.toInt y.toInt

/-- SQL `=` on non-null `DataFusion` values:
Matches DataFusion 56 `datum.rs` / `float_semantics::normalize_float` (`-0.0 = +0.0` and
`NaN = NaN` on floats, grouping-key equality on all other types). -/
def evalEq : (t : Ty) → Val t → Val t → Except Unit (Option Bool)
  | t, x, y => .ok (some (decide (gkey t x = gkey t y)))

/-- Whether SQL `=` coincides with grouping-key equality at `t`.
Kept conservatively `false` for `float32` and `float64` (even though DataFusion 56
`evalEq` uses normalized `total_cmp` / `gkey` equality, keeping `eqIsKeyEq = false` ensures rewrites
remain sound under engines or configurations using IEEE-754 `==`), `true` for all other types. -/
def eqIsKeyEq : Ty → Bool
  | .float32 | .float64 => false
  | .bool | .int8 | .int16 | .int32 | .int64
  | .uint8 | .uint16 | .uint32 | .uint64
  | .utf8 | .decimal128 | .date32 | .timestamp => true

/-- Whether `gkey t` is injective on `Val t`.
`false` for `float32`/`float64` (`-0.0` and `+0.0` share key `0` in DataFusion 56),
`false` for `decimal128` (`1.0` and `1.00` share key `1`), and `true` for all other types. -/
def keyIsId : Ty → Bool
  | .float32 | .float64 | .decimal128 => false
  | .bool | .int8 | .int16 | .int32 | .int64
  | .uint8 | .uint16 | .uint32 | .uint64
  | .utf8 | .date32 | .timestamp => true

/-! ## Parameterized scalar operators -/

/-- Signed fixed-width integer widths in `DataFusion`. -/
inductive SignedIntTy where
  | i8
  | i16
  | i32
  | i64
  deriving DecidableEq, Repr

/-- The `Ty` corresponding to a `SignedIntTy`. -/
def SignedIntTy.toTy : SignedIntTy → Ty
  | .i8 => .int8
  | .i16 => .int16
  | .i32 => .int32
  | .i64 => .int64

/-- All fixed-width integer widths (signed and unsigned) in `DataFusion`. -/
inductive IntTy where
  | i8
  | i16
  | i32
  | i64
  | u8
  | u16
  | u32
  | u64
  deriving DecidableEq, Repr

/-- The `Ty` corresponding to an `IntTy`. -/
def IntTy.toTy : IntTy → Ty
  | .i8 => .int8
  | .i16 => .int16
  | .i32 => .int32
  | .i64 => .int64
  | .u8 => .uint8
  | .u16 => .uint16
  | .u32 => .uint32
  | .u64 => .uint64

/-- Floating-point widths in `DataFusion`. -/
inductive FloatTy where
  | f32
  | f64
  deriving DecidableEq, Repr

/-- The `Ty` corresponding to a `FloatTy`. -/
def FloatTy.toTy : FloatTy → Ty
  | .f32 => .float32
  | .f64 => .float64

/-- Compact parameterized scalar operators of `DataFusion`. -/
inductive Op : List Ty → Ty → Type where
  /-- `<` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
  | lt (t : Ty) : Op [t, t] .bool
  /-- `<=` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
  | le (t : Ty) : Op [t, t] .bool
  /-- `>` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
  | gt (t : Ty) : Op [t, t] .bool
  /-- `>=` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
  | ge (t : Ty) : Op [t, t] .bool
  /-- `<>` at any type via `gkey` inequality (DataFusion 56 normalized `total_cmp` on floats). -/
  | ne (t : Ty) : Op [t, t] .bool
  /-- Two's-complement wrapping `+` on signed or unsigned integers (`opErrorFree` kept conservatively `false`). -/
  | addInt (w : IntTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Two's-complement wrapping `-` on signed or unsigned integers (`opErrorFree` kept conservatively `false`). -/
  | subInt (w : IntTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Two's-complement wrapping `*` on signed or unsigned integers (`opErrorFree` kept conservatively `false`). -/
  | mulInt (w : IntTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Checked `/` on signed or unsigned integers (truncating toward zero; traps on div-by-zero and `MIN / -1`). -/
  | divInt (w : IntTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Checked `%` on signed or unsigned integers (sign of dividend; traps on mod-by-zero and `MIN % -1`). -/
  | modInt (w : IntTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Two's-complement wrapping unary `-` on signed integers (`opErrorFree` kept conservatively `false`). -/
  | negInt (w : SignedIntTy) : Op [w.toTy] w.toTy
  /-- Checked `ABS` on signed integers (`MIN` overflows). -/
  | absInt (w : SignedIntTy) : Op [w.toTy] w.toTy
  /-- IEEE-754 non-trapping unary `-` on floats. -/
  | negFloat (w : FloatTy) : Op [w.toTy] w.toTy
  /-- IEEE-754 non-trapping `ABS` on floats. -/
  | absFloat (w : FloatTy) : Op [w.toTy] w.toTy
  /-- IEEE-754 non-trapping `+` on floats. -/
  | addFloat (w : FloatTy) : Op [w.toTy, w.toTy] w.toTy
  /-- IEEE-754 non-trapping `-` on floats. -/
  | subFloat (w : FloatTy) : Op [w.toTy, w.toTy] w.toTy
  /-- IEEE-754 non-trapping `*` on floats. -/
  | mulFloat (w : FloatTy) : Op [w.toTy, w.toTy] w.toTy
  /-- IEEE-754 non-trapping `/` on floats (`1.0 / 0.0 = +Inf`, `0.0 / 0.0 = NaN`). -/
  | divFloat (w : FloatTy) : Op [w.toTy, w.toTy] w.toTy
  /-- IEEE-754 non-trapping `%` on floats (`x % 0.0 = NaN`). -/
  | modFloat (w : FloatTy) : Op [w.toTy, w.toTy] w.toTy
  /-- Checked unary `-` on `decimal128`. -/
  | negDec : Op [.decimal128] .decimal128
  /-- Checked `ABS` on `decimal128`. -/
  | absDec : Op [.decimal128] .decimal128
  /-- Checked `+` on `decimal128`. -/
  | addDec : Op [.decimal128, .decimal128] .decimal128
  /-- Checked `-` on `decimal128`. -/
  | subDec : Op [.decimal128, .decimal128] .decimal128
  /-- Checked `*` on `decimal128`. -/
  | mulDec : Op [.decimal128, .decimal128] .decimal128
  /-- Checked `/` on `decimal128`. -/
  | divDec : Op [.decimal128, .decimal128] .decimal128
  /-- Checked `%` on `decimal128`. -/
  | modDec : Op [.decimal128, .decimal128] .decimal128
  /-- String concatenation `||`. -/
  | concat : Op [.utf8, .utf8] .utf8
  /-- ASCII `UPPER(utf8)`. -/
  | upper : Op [.utf8] .utf8
  /-- ASCII `LOWER(utf8)`. -/
  | lower : Op [.utf8] .utf8
  /-- Type cast `src → dst` (`opErrorFree = isTotalCast src dst`). -/
  | cast (src dst : Ty) : Op [src] dst

/-- Unindexed representation of `DataFusion.Op` for O(n) decidable equality. -/
inductive OpRepr where
  | lt (t : Ty) | le (t : Ty) | gt (t : Ty) | ge (t : Ty) | ne (t : Ty)
  | addInt (w : IntTy) | subInt (w : IntTy) | mulInt (w : IntTy)
  | divInt (w : IntTy) | modInt (w : IntTy)
  | negInt (w : SignedIntTy) | absInt (w : SignedIntTy)
  | negFloat (w : FloatTy) | absFloat (w : FloatTy)
  | addFloat (w : FloatTy) | subFloat (w : FloatTy) | mulFloat (w : FloatTy)
  | divFloat (w : FloatTy) | modFloat (w : FloatTy)
  | negDec | absDec | addDec | subDec | mulDec | divDec | modDec
  | concat | upper | lower
  | cast (src dst : Ty)
  deriving DecidableEq

/-- Forget the type indices of `DataFusion.Op`. -/
def opToRepr {args : List Ty} {ret : Ty} : Op args ret → OpRepr
  | .lt t => .lt t
  | .le t => .le t
  | .gt t => .gt t
  | .ge t => .ge t
  | .ne t => .ne t
  | .addInt w => .addInt w
  | .subInt w => .subInt w
  | .mulInt w => .mulInt w
  | .divInt w => .divInt w
  | .modInt w => .modInt w
  | .negInt w => .negInt w
  | .absInt w => .absInt w
  | .negFloat w => .negFloat w
  | .absFloat w => .absFloat w
  | .addFloat w => .addFloat w
  | .subFloat w => .subFloat w
  | .mulFloat w => .mulFloat w
  | .divFloat w => .divFloat w
  | .modFloat w => .modFloat w
  | .negDec => .negDec
  | .absDec => .absDec
  | .addDec => .addDec
  | .subDec => .subDec
  | .mulDec => .mulDec
  | .divDec => .divDec
  | .modDec => .modDec
  | .concat => .concat
  | .upper => .upper
  | .lower => .lower
  | .cast src dst => .cast src dst

/-- Reconstruct a typed `DataFusion.Op` from its unindexed `OpRepr`. -/
def opFromRepr : OpRepr → Σ (args : List Ty) (ret : Ty), Op args ret
  | .lt t => ⟨[t, t], .bool, .lt t⟩
  | .le t => ⟨[t, t], .bool, .le t⟩
  | .gt t => ⟨[t, t], .bool, .gt t⟩
  | .ge t => ⟨[t, t], .bool, .ge t⟩
  | .ne t => ⟨[t, t], .bool, .ne t⟩
  | .addInt w => ⟨[w.toTy, w.toTy], w.toTy, .addInt w⟩
  | .subInt w => ⟨[w.toTy, w.toTy], w.toTy, .subInt w⟩
  | .mulInt w => ⟨[w.toTy, w.toTy], w.toTy, .mulInt w⟩
  | .divInt w => ⟨[w.toTy, w.toTy], w.toTy, .divInt w⟩
  | .modInt w => ⟨[w.toTy, w.toTy], w.toTy, .modInt w⟩
  | .negInt w => ⟨[w.toTy], w.toTy, .negInt w⟩
  | .absInt w => ⟨[w.toTy], w.toTy, .absInt w⟩
  | .negFloat w => ⟨[w.toTy], w.toTy, .negFloat w⟩
  | .absFloat w => ⟨[w.toTy], w.toTy, .absFloat w⟩
  | .addFloat w => ⟨[w.toTy, w.toTy], w.toTy, .addFloat w⟩
  | .subFloat w => ⟨[w.toTy, w.toTy], w.toTy, .subFloat w⟩
  | .mulFloat w => ⟨[w.toTy, w.toTy], w.toTy, .mulFloat w⟩
  | .divFloat w => ⟨[w.toTy, w.toTy], w.toTy, .divFloat w⟩
  | .modFloat w => ⟨[w.toTy, w.toTy], w.toTy, .modFloat w⟩
  | .negDec => ⟨[.decimal128], .decimal128, .negDec⟩
  | .absDec => ⟨[.decimal128], .decimal128, .absDec⟩
  | .addDec => ⟨[.decimal128, .decimal128], .decimal128, .addDec⟩
  | .subDec => ⟨[.decimal128, .decimal128], .decimal128, .subDec⟩
  | .mulDec => ⟨[.decimal128, .decimal128], .decimal128, .mulDec⟩
  | .divDec => ⟨[.decimal128, .decimal128], .decimal128, .divDec⟩
  | .modDec => ⟨[.decimal128, .decimal128], .decimal128, .modDec⟩
  | .concat => ⟨[.utf8, .utf8], .utf8, .concat⟩
  | .upper => ⟨[.utf8], .utf8, .upper⟩
  | .lower => ⟨[.utf8], .utf8, .lower⟩
  | .cast src dst => ⟨[src], dst, .cast src dst⟩

theorem opFromRepr_toRepr {args : List Ty} {ret : Ty} (x : Op args ret) :
    opFromRepr (opToRepr x) = ⟨args, ret, x⟩ := by
  cases x <;> rfl

/-- Decidable equality on `DataFusion.Op`. -/
def opDecEq {args : List Ty} {ret : Ty} (a b : Op args ret) : Decidable (a = b) :=
  if h : opToRepr a = opToRepr b then
    isTrue (by
      have h1 : (⟨args, ret, a⟩ : Σ (as : List Ty) (r : Ty), Op as r) = ⟨args, ret, b⟩ := by
        rw [← opFromRepr_toRepr a, ← opFromRepr_toRepr b, h]
      cases h1; rfl)
  else
    isFalse (fun heq => h (congrArg opToRepr heq))

instance {args : List Ty} {ret : Ty} : DecidableEq (Op args ret) := opDecEq

/-! ## Scalar operator evaluation helpers -/

/-- Exact integer value of any `IntTy` value. -/
def intValToInt : (w : IntTy) → Val w.toTy → Int
  | .i8, x => x.toInt
  | .i16, x => x.toInt
  | .i32, x => x.toInt
  | .i64, x => x.toInt
  | .u8, x => Int.ofNat x.toNat
  | .u16, x => Int.ofNat x.toNat
  | .u32, x => Int.ofNat x.toNat
  | .u64, x => Int.ofNat x.toNat

/-- Checked conversion from `Int` to `Val w.toTy`. -/
def checkedInt : (w : IntTy) → Int → Except Unit (Option (Val w.toTy))
  | .i8, r =>
    if Int8.minValue.toInt ≤ r ∧ r ≤ Int8.maxValue.toInt then .ok (some (Int8.ofInt r)) else .error ()
  | .i16, r =>
    if Int16.minValue.toInt ≤ r ∧ r ≤ Int16.maxValue.toInt then .ok (some (Int16.ofInt r)) else .error ()
  | .i32, r =>
    if Int32.minValue.toInt ≤ r ∧ r ≤ Int32.maxValue.toInt then .ok (some (Int32.ofInt r)) else .error ()
  | .i64, r =>
    if Int64.minValue.toInt ≤ r ∧ r ≤ Int64.maxValue.toInt then .ok (some (Int64.ofInt r)) else .error ()
  | .u8, r =>
    if 0 ≤ r ∧ r ≤ Int.ofNat (UInt8.size - 1) then .ok (some (UInt8.ofNat r.toNat)) else .error ()
  | .u16, r =>
    if 0 ≤ r ∧ r ≤ Int.ofNat (UInt16.size - 1) then .ok (some (UInt16.ofNat r.toNat)) else .error ()
  | .u32, r =>
    if 0 ≤ r ∧ r ≤ Int.ofNat (UInt32.size - 1) then .ok (some (UInt32.ofNat r.toNat)) else .error ()
  | .u64, r =>
    if 0 ≤ r ∧ r ≤ Int.ofNat (UInt64.size - 1) then .ok (some (UInt64.ofNat r.toNat)) else .error ()

/-- Two's-complement wrapping conversion from `Int` to `Val w.toTy`, matching Arrow
`add_wrapping` / `sub_wrapping` / `mul_wrapping`. -/
def wrappingInt : (w : IntTy) → Int → Val w.toTy
  | .i8, r => Int8.ofInt r
  | .i16, r => Int16.ofInt r
  | .i32, r => Int32.ofInt r
  | .i64, r => Int64.ofInt r
  | .u8, r => UInt8.ofNat (r.emod (Int.ofNat UInt8.size)).toNat
  | .u16, r => UInt16.ofNat (r.emod (Int.ofNat UInt16.size)).toNat
  | .u32, r => UInt32.ofNat (r.emod (Int.ofNat UInt32.size)).toNat
  | .u64, r => UInt64.ofNat (r.emod (Int.ofNat UInt64.size)).toNat

/-- Two's-complement wrapping conversion from `Int` to `Val w.toTy` for a `SignedIntTy`,
matching Arrow `neg_wrapping`. -/
def wrappingSignedInt : (w : SignedIntTy) → Int → Val w.toTy
  | .i8, r => Int8.ofInt r
  | .i16, r => Int16.ofInt r
  | .i32, r => Int32.ofInt r
  | .i64, r => Int64.ofInt r

/-- Exact integer value of any `SignedIntTy` value. -/
def signedIntValToInt : (w : SignedIntTy) → Val w.toTy → Int
  | .i8, x => x.toInt
  | .i16, x => x.toInt
  | .i32, x => x.toInt
  | .i64, x => x.toInt

/-- Checked conversion from `Int` to `Val w.toTy` for a `SignedIntTy`. -/
def checkedSignedInt : (w : SignedIntTy) → Int → Except Unit (Option (Val w.toTy))
  | .i8, r => checkedInt .i8 r
  | .i16, r => checkedInt .i16 r
  | .i32, r => checkedInt .i32 r
  | .i64, r => checkedInt .i64 r

/-- Convert an exact `Int` to `Float` (total, rounding to nearest IEEE-754 binary64). -/
def intToFloat : Int → Float
  | .ofNat k => Float.ofNat k
  | .negSucc k => -(Float.ofNat (k + 1))

/-- Convert an exact `Int` to `Float32` (total, rounding directly to nearest IEEE-754 binary32
without intermediate `Float` double-rounding). -/
def intToFloat32 (n : Int) : Float32 := Float32.ofInt n

/-- Compute `(acc * base ^ e) % m` by binary exponentiation using explicit `fuel`. -/
def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc, _ => acc
  | fuel + 1, e, base, acc, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * base) % m else acc
      powModAux fuel (e / 2) ((base * base) % m) acc' m

/-- Compute `(2 ^ e) % m` (for `m > 0`) in `O(log e)` steps (`e < 2^16`). -/
def pow2Mod (e m : Nat) : Nat :=
  powModAux 16 e (2 % m) (1 % m) m

/-- Exact IEEE-754 non-trapping floating-point remainder (`x % y`, matching Rust `f64::rem` / C `fmod`).
Uses exact binary significand arithmetic with modular exponentiation so arbitrarily large quotients
and negative zero (`-4.0 % 2.0 = -0.0`) are exact with zero intermediate rounding. -/
def float64Rem (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0.0 then 0.0 / 0.0
  else if y.isInf then x
  else
    let xBits := x.toBits
    let sx : UInt64 := xBits >>> 63
    let xExpBits := ((xBits >>> 52) &&& 0x7ff).toNat
    let xFrac := (xBits &&& 0xfffffffffffff).toNat
    if xExpBits == 0 && xFrac == 0 then x
    else
      let (mx, ex) : Nat × Int :=
        if xExpBits == 0 then (xFrac, -1074)
        else ((1 <<< 52) + xFrac, Int.ofNat xExpBits - 1075)
      let yBits := y.toBits
      let yExpBits := ((yBits >>> 52) &&& 0x7ff).toNat
      let yFrac := (yBits &&& 0xfffffffffffff).toNat
      let (my, ey) : Nat × Int :=
        if yExpBits == 0 then (yFrac, -1074)
        else ((1 <<< 52) + yFrac, Int.ofNat yExpBits - 1075)
      if ex < ey && (ey - ex).toNat ≥ 53 then x
      else
        let (rem, eRes) : Nat × Int :=
          if ex ≥ ey then
            ((mx * pow2Mod (ex - ey).toNat my) % my, ey)
          else
            (mx % (my <<< (ey - ex).toNat), ex)
        if rem == 0 then Float.ofBits (sx <<< 63)
        else
          let k := Nat.log2 rem
          let biased : Int := eRes + Int.ofNat k + 1023
          if biased ≤ 0 then
            let frac := rem <<< (eRes + 1074).toNat
            Float.ofBits ((sx <<< 63) ||| UInt64.ofNat frac)
          else
            let sig := rem <<< (52 - k)
            let frac := sig - (1 <<< 52)
            Float.ofBits ((sx <<< 63) ||| (UInt64.ofNat biased.toNat <<< 52) ||| UInt64.ofNat frac)

/-- IEEE-754 non-trapping 32-bit floating-point remainder (`x % y`, matching Rust `f32::rem` / C `fmodf`).
Exact via `float64Rem` because every binary32 operand and its exact IEEE-754 remainder are
representable without rounding in binary64. -/
def float32Rem (x y : Float32) : Float32 :=
  (float64Rem x.toFloat y.toFloat).toFloat32

/-- Truncate a finite `Float` toward zero into `Int`, or `none` for `NaN`, `±Infinity`,
or magnitudes `≥ 2^65`. -/
def floatToIntTrunc (x : Float) : Option Int :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then none
  else if expBits < 1023 then some 0
  else
    let exp := expBits - 1023
    if exp ≥ 65 then none
    else
      let sig := (1 <<< 52) + frac
      let mag : Nat :=
        if exp ≥ 52 then sig <<< (exp - 52)
        else sig >>> (52 - exp)
      some (if sign then -(Int.ofNat mag) else Int.ofNat mag)

/-- Two's-complement 128-bit signed wrap (`[-2^127, 2^127 - 1]`), matching Arrow's
`i128::add_wrapping` used by DataFusion 56 `SUM` accumulators on `Decimal128`. -/
def wrappingI128 (n : Int) : Int :=
  let m : Int := Int.ofNat (2 ^ 128)
  let r := n % m
  if r ≥ Int.ofNat (2 ^ 127) then r - m else r

/-- Correctly-rounded `Decimal128 → Float` conversion (single rounding via `Float.ofScientific`,
matching Arrow 60 `cast_decimal_to_f64` without intermediate double-rounding at scale ≥ 23). -/
def decimal128ToFloat64 (d : Decimal128) : Float :=
  let v := Float.ofScientific d.coeff.natAbs true d.scale
  if d.coeff < 0 then -v else v

/-- Correctly-rounded `Decimal128 → Float32` conversion (single rounding via `Float32.ofScientific`,
matching Arrow 60 `cast_decimal_to_f32` without intermediate double-rounding). -/
def decimal128ToFloat32 (d : Decimal128) : Float32 :=
  let v := Float32.ofScientific d.coeff.natAbs true d.scale
  if d.coeff < 0 then -v else v

/-- Whether `cast src dst` is total (widening or identity, never fails).
`decimal128 → decimal128` is `false` because `Ty.decimal128` erases Arrow `(precision, scale)`,
and rescaling `Decimal128(p1, s1)` to `Decimal128(p2, s2)` can overflow. -/
def isTotalCast (src dst : Ty) : Bool :=
  if src == dst then src != .decimal128
  else
    match src, dst with
    | .int8, .int16 | .int8, .int32 | .int8, .int64 => true
    | .int16, .int32 | .int16, .int64 => true
    | .int32, .int64 => true
    | .uint8, .uint16 | .uint8, .uint32 | .uint8, .uint64
    | .uint8, .int16 | .uint8, .int32 | .uint8, .int64 => true
    | .uint16, .uint32 | .uint16, .uint64 | .uint16, .int32 | .uint16, .int64 => true
    | .uint32, .uint64 | .uint32, .int64 => true
    | .int8, .float32 | .int16, .float32 | .int32, .float32 | .int64, .float32
    | .uint8, .float32 | .uint16, .float32 | .uint32, .float32 | .uint64, .float32 => true
    | .int8, .float64 | .int16, .float64 | .int32, .float64 | .int64, .float64
    | .uint8, .float64 | .uint16, .float64 | .uint32, .float64 | .uint64, .float64 => true
    | .float32, .float64 => true
    -- Note: `int*`/`uint* → decimal128` and `decimal128 → decimal128` are NOT total in
    -- Arrow/DataFusion because narrowing or rescaling `Decimal128(p, s)` can trap on overflow.
    | _, _ => false

/-- Evaluate a cast `src → dst` on a non-null value. Every pair with `isTotalCast src dst = true`
returns `.ok (some _)`; narrowing and fallible casts check bounds and return `.error ()` on
overflow or unrepresentable values. -/
def evalCast : (src dst : Ty) → Val src → Except Unit (Option (Val dst))
  -- Identity casts
  | .bool, .bool, x => .ok (some x)
  | .int8, .int8, x => .ok (some x)
  | .int16, .int16, x => .ok (some x)
  | .int32, .int32, x => .ok (some x)
  | .int64, .int64, x => .ok (some x)
  | .uint8, .uint8, x => .ok (some x)
  | .uint16, .uint16, x => .ok (some x)
  | .uint32, .uint32, x => .ok (some x)
  | .uint64, .uint64, x => .ok (some x)
  | .float32, .float32, x => .ok (some x)
  | .float64, .float64, x => .ok (some x)
  | .utf8, .utf8, x => .ok (some x)
  | .decimal128, .decimal128, x => .ok (some x)
  | .date32, .date32, x => .ok (some x)
  | .timestamp, .timestamp, x => .ok (some x)
  -- Widening signed integer casts (total)
  | .int8, .int16, x => .ok (some (Int16.ofInt x.toInt))
  | .int8, .int32, x => .ok (some (Int32.ofInt x.toInt))
  | .int8, .int64, x => .ok (some (Int64.ofInt x.toInt))
  | .int16, .int32, x => .ok (some (Int32.ofInt x.toInt))
  | .int16, .int64, x => .ok (some (Int64.ofInt x.toInt))
  | .int32, .int64, x => .ok (some (Int64.ofInt x.toInt))
  -- Widening unsigned integer casts (total)
  | .uint8, .uint16, x => .ok (some (UInt16.ofNat x.toNat))
  | .uint8, .uint32, x => .ok (some (UInt32.ofNat x.toNat))
  | .uint8, .uint64, x => .ok (some (UInt64.ofNat x.toNat))
  | .uint8, .int16, x => .ok (some (Int16.ofInt (Int.ofNat x.toNat)))
  | .uint8, .int32, x => .ok (some (Int32.ofInt (Int.ofNat x.toNat)))
  | .uint8, .int64, x => .ok (some (Int64.ofInt (Int.ofNat x.toNat)))
  | .uint16, .uint32, x => .ok (some (UInt32.ofNat x.toNat))
  | .uint16, .uint64, x => .ok (some (UInt64.ofNat x.toNat))
  | .uint16, .int32, x => .ok (some (Int32.ofInt (Int.ofNat x.toNat)))
  | .uint16, .int64, x => .ok (some (Int64.ofInt (Int.ofNat x.toNat)))
  | .uint32, .uint64, x => .ok (some (UInt64.ofNat x.toNat))
  | .uint32, .int64, x => .ok (some (Int64.ofInt (Int.ofNat x.toNat)))
  -- Integer to float casts (total)
  | .int8, .float32, x => .ok (some (intToFloat32 x.toInt))
  | .int16, .float32, x => .ok (some (intToFloat32 x.toInt))
  | .int32, .float32, x => .ok (some (intToFloat32 x.toInt))
  | .int64, .float32, x => .ok (some (intToFloat32 x.toInt))
  | .uint8, .float32, x => .ok (some (intToFloat32 (Int.ofNat x.toNat)))
  | .uint16, .float32, x => .ok (some (intToFloat32 (Int.ofNat x.toNat)))
  | .uint32, .float32, x => .ok (some (intToFloat32 (Int.ofNat x.toNat)))
  | .uint64, .float32, x => .ok (some (intToFloat32 (Int.ofNat x.toNat)))
  | .int8, .float64, x => .ok (some (intToFloat x.toInt))
  | .int16, .float64, x => .ok (some (intToFloat x.toInt))
  | .int32, .float64, x => .ok (some (intToFloat x.toInt))
  | .int64, .float64, x => .ok (some (intToFloat x.toInt))
  | .uint8, .float64, x => .ok (some (intToFloat (Int.ofNat x.toNat)))
  | .uint16, .float64, x => .ok (some (intToFloat (Int.ofNat x.toNat)))
  | .uint32, .float64, x => .ok (some (intToFloat (Int.ofNat x.toNat)))
  | .uint64, .float64, x => .ok (some (intToFloat (Int.ofNat x.toNat)))
  -- Float32 to Float64 (total)
  | .float32, .float64, x => .ok (some x.toFloat)
  -- Integer to Decimal128 (total: every 64-bit integer fits in 38 digits)
  | .int8, .decimal128, x => .ok (some ⟨x.toInt, 0⟩)
  | .int16, .decimal128, x => .ok (some ⟨x.toInt, 0⟩)
  | .int32, .decimal128, x => .ok (some ⟨x.toInt, 0⟩)
  | .int64, .decimal128, x => .ok (some ⟨x.toInt, 0⟩)
  | .uint8, .decimal128, x => .ok (some ⟨Int.ofNat x.toNat, 0⟩)
  | .uint16, .decimal128, x => .ok (some ⟨Int.ofNat x.toNat, 0⟩)
  | .uint32, .decimal128, x => .ok (some ⟨Int.ofNat x.toNat, 0⟩)
  | .uint64, .decimal128, x => .ok (some ⟨Int.ofNat x.toNat, 0⟩)
  -- Narrowing / cross-sign integer casts (checked)
  | .int8, .uint8, x => checkedInt .u8 x.toInt
  | .int8, .uint16, x => checkedInt .u16 x.toInt
  | .int8, .uint32, x => checkedInt .u32 x.toInt
  | .int8, .uint64, x => checkedInt .u64 x.toInt
  | .int16, .int8, x => checkedInt .i8 x.toInt
  | .int16, .uint8, x => checkedInt .u8 x.toInt
  | .int16, .uint16, x => checkedInt .u16 x.toInt
  | .int16, .uint32, x => checkedInt .u32 x.toInt
  | .int16, .uint64, x => checkedInt .u64 x.toInt
  | .int32, .int8, x => checkedInt .i8 x.toInt
  | .int32, .int16, x => checkedInt .i16 x.toInt
  | .int32, .uint8, x => checkedInt .u8 x.toInt
  | .int32, .uint16, x => checkedInt .u16 x.toInt
  | .int32, .uint32, x => checkedInt .u32 x.toInt
  | .int32, .uint64, x => checkedInt .u64 x.toInt
  | .int64, .int8, x => checkedInt .i8 x.toInt
  | .int64, .int16, x => checkedInt .i16 x.toInt
  | .int64, .int32, x => checkedInt .i32 x.toInt
  | .int64, .uint8, x => checkedInt .u8 x.toInt
  | .int64, .uint16, x => checkedInt .u16 x.toInt
  | .int64, .uint32, x => checkedInt .u32 x.toInt
  | .int64, .uint64, x => checkedInt .u64 x.toInt
  | .uint8, .int8, x => checkedInt .i8 (Int.ofNat x.toNat)
  | .uint16, .int8, x => checkedInt .i8 (Int.ofNat x.toNat)
  | .uint16, .int16, x => checkedInt .i16 (Int.ofNat x.toNat)
  | .uint16, .uint8, x => checkedInt .u8 (Int.ofNat x.toNat)
  | .uint32, .int8, x => checkedInt .i8 (Int.ofNat x.toNat)
  | .uint32, .int16, x => checkedInt .i16 (Int.ofNat x.toNat)
  | .uint32, .int32, x => checkedInt .i32 (Int.ofNat x.toNat)
  | .uint32, .uint8, x => checkedInt .u8 (Int.ofNat x.toNat)
  | .uint32, .uint16, x => checkedInt .u16 (Int.ofNat x.toNat)
  | .uint64, .int8, x => checkedInt .i8 (Int.ofNat x.toNat)
  | .uint64, .int16, x => checkedInt .i16 (Int.ofNat x.toNat)
  | .uint64, .int32, x => checkedInt .i32 (Int.ofNat x.toNat)
  | .uint64, .int64, x => checkedInt .i64 (Int.ofNat x.toNat)
  | .uint64, .uint8, x => checkedInt .u8 (Int.ofNat x.toNat)
  | .uint64, .uint16, x => checkedInt .u16 (Int.ofNat x.toNat)
  | .uint64, .uint32, x => checkedInt .u32 (Int.ofNat x.toNat)
  -- Float narrowing & float-to-int casts
  | .float64, .float32, x => .ok (some x.toFloat32)
  | .float32, .int8, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .i8 n | none => .error ()
  | .float32, .int16, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .i16 n | none => .error ()
  | .float32, .int32, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .i32 n | none => .error ()
  | .float32, .int64, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .i64 n | none => .error ()
  | .float32, .uint8, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .u8 n | none => .error ()
  | .float32, .uint16, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .u16 n | none => .error ()
  | .float32, .uint32, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .u32 n | none => .error ()
  | .float32, .uint64, x => match floatToIntTrunc x.toFloat with | some n => checkedInt .u64 n | none => .error ()
  | .float64, .int8, x => match floatToIntTrunc x with | some n => checkedInt .i8 n | none => .error ()
  | .float64, .int16, x => match floatToIntTrunc x with | some n => checkedInt .i16 n | none => .error ()
  | .float64, .int32, x => match floatToIntTrunc x with | some n => checkedInt .i32 n | none => .error ()
  | .float64, .int64, x => match floatToIntTrunc x with | some n => checkedInt .i64 n | none => .error ()
  | .float64, .uint8, x => match floatToIntTrunc x with | some n => checkedInt .u8 n | none => .error ()
  | .float64, .uint16, x => match floatToIntTrunc x with | some n => checkedInt .u16 n | none => .error ()
  | .float64, .uint32, x => match floatToIntTrunc x with | some n => checkedInt .u32 n | none => .error ()
  | .float64, .uint64, x => match floatToIntTrunc x with | some n => checkedInt .u64 n | none => .error ()
  -- Decimal128 to float / int (single-rounding `ofScientific` for floats)
  | .decimal128, .float64, d =>
    .ok (some (decimal128ToFloat64 d))
  | .decimal128, .float32, d =>
    .ok (some (decimal128ToFloat32 d))
  | .decimal128, .int8, d => checkedInt .i8 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .int16, d => checkedInt .i16 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .int32, d => checkedInt .i32 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .int64, d => checkedInt .i64 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .uint8, d => checkedInt .u8 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .uint16, d => checkedInt .u16 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .uint32, d => checkedInt .u32 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  | .decimal128, .uint64, d => checkedInt .u64 (d.coeff.tdiv (Int.ofNat (10 ^ d.scale)))
  -- Unmodeled cast pairs (e.g., string/date/timestamp/bool conversions) evaluate to `.error ()`
  -- in `evalCast` and have `isTotalCast = false`. `sqlemma-datafusion` keeps them as `opaqueOp`;
  -- direct `sqlemma-api --dialect datafusion` callers should only emit modeled cast pairs.
  | _, _, _ => .error ()

/-- An argument list for a `DataFusion` operator. -/
abbrev Args (args : List Ty) := HList (fun t => Option (Val t)) args

abbrev strict1 {a r : Ty} := @Dialects.strict1 Ty Val a r
abbrev strict2 {a b r : Ty} := @Dialects.strict2 Ty Val a b r

/-- Scalar comparison order matching DataFusion 56 `datum.rs`: normalizes `-0.0` to `+0.0`
on floats before comparing via `total_cmp`, and matches `cmp` on all other types. -/
def cmpScalar : (t : Ty) → Val t → Val t → Ordering
  | .float32, x, y => compare (float32NormKey x) (float32NormKey y)
  | .float64, x, y => compare (float64NormKey x) (float64NormKey y)
  | t, x, y => cmp t x y

/-- `<` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
def evalLt : (t : Ty) → Val t → Val t → Bool
  | t, x, y => cmpScalar t x y == .lt

/-- `<=` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
def evalLe : (t : Ty) → Val t → Val t → Bool
  | t, x, y => cmpScalar t x y != .gt

/-- `>` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
def evalGt : (t : Ty) → Val t → Val t → Bool
  | t, x, y => cmpScalar t x y == .gt

/-- `>=` at any type via `cmpScalar` (DataFusion 56 normalized `total_cmp` on floats). -/
def evalGe : (t : Ty) → Val t → Val t → Bool
  | t, x, y => cmpScalar t x y != .lt

/-- `<>` at any type via `gkey` inequality (DataFusion 56 normalized `total_cmp` on floats). -/
def evalNe : (t : Ty) → Val t → Val t → Bool
  | t, x, y => decide (gkey t x ≠ gkey t y)

/-- Evaluate a `DataFusion` scalar operator. -/
def evalOp {args : List Ty} {ret : Ty} (_ : Env) :
    Op args ret → Args args → Except Unit (Option (Val ret))
  | .lt t, xs => strict2 (fun x y => .ok (some (evalLt t x y))) xs
  | .le t, xs => strict2 (fun x y => .ok (some (evalLe t x y))) xs
  | .gt t, xs => strict2 (fun x y => .ok (some (evalGt t x y))) xs
  | .ge t, xs => strict2 (fun x y => .ok (some (evalGe t x y))) xs
  | .ne t, xs => strict2 (fun x y => .ok (some (evalNe t x y))) xs
  | .addInt w, xs => strict2 (fun x y => .ok (some (wrappingInt w (intValToInt w x + intValToInt w y)))) xs
  | .subInt w, xs => strict2 (fun x y => .ok (some (wrappingInt w (intValToInt w x - intValToInt w y)))) xs
  | .mulInt w, xs => strict2 (fun x y => .ok (some (wrappingInt w (intValToInt w x * intValToInt w y)))) xs
  | .divInt w, xs => strict2 (fun x y =>
      let yi := intValToInt w y
      if yi == 0 then .error () else checkedInt w ((intValToInt w x).tdiv yi)) xs
  | .modInt w, xs => strict2 (fun x y =>
      let yi := intValToInt w y
      if yi == 0 then .error ()
      else match checkedInt w ((intValToInt w x).tdiv yi) with
        | .error () => .error ()
        | .ok _ => checkedInt w ((intValToInt w x).tmod yi)) xs
  | .negInt w, xs => strict1 (fun x => .ok (some (wrappingSignedInt w (-(signedIntValToInt w x))))) xs
  | .absInt w, xs => strict1 (fun x => checkedSignedInt w (Int.ofNat (signedIntValToInt w x).natAbs)) xs
  | .negFloat .f32, xs => strict1 (a := .float32) (r := .float32) (fun (x : Float32) => .ok (some (-x))) xs
  | .negFloat .f64, xs => strict1 (a := .float64) (r := .float64) (fun (x : Float) => .ok (some (-x))) xs
  | .absFloat .f32, xs => strict1 (a := .float32) (r := .float32) (fun (x : Float32) => .ok (some x.abs)) xs
  | .absFloat .f64, xs => strict1 (a := .float64) (r := .float64) (fun (x : Float) => .ok (some x.abs)) xs
  | .addFloat .f32, xs => strict2 (a := .float32) (b := .float32) (r := .float32) (fun (x y : Float32) => .ok (some (x + y))) xs
  | .addFloat .f64, xs => strict2 (a := .float64) (b := .float64) (r := .float64) (fun (x y : Float) => .ok (some (x + y))) xs
  | .subFloat .f32, xs => strict2 (a := .float32) (b := .float32) (r := .float32) (fun (x y : Float32) => .ok (some (x - y))) xs
  | .subFloat .f64, xs => strict2 (a := .float64) (b := .float64) (r := .float64) (fun (x y : Float) => .ok (some (x - y))) xs
  | .mulFloat .f32, xs => strict2 (a := .float32) (b := .float32) (r := .float32) (fun (x y : Float32) => .ok (some (x * y))) xs
  | .mulFloat .f64, xs => strict2 (a := .float64) (b := .float64) (r := .float64) (fun (x y : Float) => .ok (some (x * y))) xs
  | .divFloat .f32, xs => strict2 (a := .float32) (b := .float32) (r := .float32) (fun (x y : Float32) => .ok (some (x / y))) xs
  | .divFloat .f64, xs => strict2 (a := .float64) (b := .float64) (r := .float64) (fun (x y : Float) => .ok (some (x / y))) xs
  | .modFloat .f32, xs => strict2 (a := .float32) (b := .float32) (r := .float32) (fun (x y : Float32) => .ok (some (float32Rem x y))) xs
  | .modFloat .f64, xs => strict2 (a := .float64) (b := .float64) (r := .float64) (fun (x y : Float) => .ok (some (float64Rem x y))) xs
  | .negDec, xs => strict1 (a := .decimal128) (r := .decimal128) (fun (d : Decimal128) => Decimal128.checked ⟨-d.coeff, d.scale⟩) xs
  | .absDec, xs => strict1 (a := .decimal128) (r := .decimal128) (fun (d : Decimal128) => Decimal128.checked ⟨Int.ofNat d.coeff.natAbs, d.scale⟩) xs
  | .addDec, xs => strict2 (a := .decimal128) (b := .decimal128) (r := .decimal128) (fun (a b : Decimal128) => Decimal128.checked (Decimal128.addRaw a b)) xs
  | .subDec, xs => strict2 (a := .decimal128) (b := .decimal128) (r := .decimal128) (fun (a b : Decimal128) => Decimal128.checked (Decimal128.addRaw a ⟨-b.coeff, b.scale⟩)) xs
  | .mulDec, xs => strict2 (a := .decimal128) (b := .decimal128) (r := .decimal128) (fun (a b : Decimal128) => Decimal128.checked ⟨a.coeff * b.coeff, a.scale + b.scale⟩) xs
  -- Simplification ceiling: Arrow/DataFusion `Decimal128(p1, s1) / Decimal128(p2, s2)` derives the
  -- result scale from schema-level `p2` (typically `max(6, s1 + p2 + 1)` clamped to precision 38),
  -- which `DataFusion.Ty.decimal128` does not currently carry; here `divDec` uses `max a.scale b.scale`.
  -- Upgrade path: parameterize `Ty.decimal128` or `Op.divDec` by target `(precision, scale)`.
  | .divDec, xs => strict2 (a := .decimal128) (b := .decimal128) (r := .decimal128) (fun (a b : Decimal128) =>
      if b.coeff == 0 then .error ()
      else
        let s := max a.scale b.scale
        let num := a.coeff * Int.ofNat (10 ^ (s + b.scale - a.scale))
        Decimal128.checked ⟨num.tdiv b.coeff, s⟩) xs
  | .modDec, xs => strict2 (a := .decimal128) (b := .decimal128) (r := .decimal128) (fun (a b : Decimal128) =>
      if b.coeff == 0 then .error ()
      else
        let s := max a.scale b.scale
        let a' := a.coeff * Int.ofNat (10 ^ (s - a.scale))
        let b' := b.coeff * Int.ofNat (10 ^ (s - b.scale))
        Decimal128.checked ⟨a'.tmod b', s⟩) xs
  | .concat, xs => strict2 (a := .utf8) (b := .utf8) (r := .utf8) (fun (a b : String) => .ok (some (a ++ b))) xs
  | .upper, xs => strict1 (a := .utf8) (r := .utf8) (fun (s : String) => .ok (some (asciiUpper s))) xs
  | .lower, xs => strict1 (a := .utf8) (r := .utf8) (fun (s : String) => .ok (some (asciiLower s))) xs
  | .cast src dst, xs => strict1 (evalCast src dst) xs

/-- Every `DataFusion` scalar operator is strict (`NULL` in → `NULL` out). -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Whether a `DataFusion` scalar operator never fails:
* `true` for comparisons, IEEE-754 float arithmetic (non-trapping), string operators,
  and widening/identity casts (`isTotalCast src dst`);
* `false` for integer arithmetic (kept conservatively `false` even for wrapping
  `+`/`-`/`*`/unary `-` so rewrites stay sound if `fail_on_overflow = true` is enabled),
  checked `decimal128` arithmetic, and narrowing/fallible casts. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .lt _ | .le _ | .gt _ | .ge _ | .ne _ => true
  | .addInt _ | .subInt _ | .mulInt _ | .divInt _ | .modInt _
  | .negInt _ | .absInt _ => false
  | .negFloat _ | .absFloat _
  | .addFloat _ | .subFloat _ | .mulFloat _ | .divFloat _ | .modFloat _ => true
  | .negDec | .absDec | .addDec | .subDec | .mulDec | .divDec | .modDec => false
  | .concat | .upper | .lower => true
  | .cast src dst => isTotalCast src dst

/-! ## Aggregate operators -/

/-- Result type of `SUM` on an integer type in `DataFusion`: `int64` for signed
integers, `uint64` for unsigned integers. -/
def sumIntRet : IntTy → Ty
  | .i8 | .i16 | .i32 | .i64 => .int64
  | .u8 | .u16 | .u32 | .u64 => .uint64

/-- Aggregate operators of `DataFusion`. -/
inductive AggOp : List Ty → Ty → Type where
  | countStar : AggOp [] .int64
  | count (t : Ty) : AggOp [t] .int64
  | sumInt (w : IntTy) : AggOp [w.toTy] (sumIntRet w)
  | sumFloat (w : FloatTy) : AggOp [w.toTy] w.toTy
  | sumDec : AggOp [.decimal128] .decimal128
  | avgInt (w : IntTy) : AggOp [w.toTy] .float64
  | avgFloat (w : FloatTy) : AggOp [w.toTy] .float64
  | min (t : Ty) : AggOp [t] t
  | max (t : Ty) : AggOp [t] t

/-- Unindexed representation of `DataFusion.AggOp` for O(n) decidable equality. -/
inductive AggOpRepr where
  | countStar
  | count (t : Ty)
  | sumInt (w : IntTy)
  | sumFloat (w : FloatTy)
  | sumDec
  | avgInt (w : IntTy)
  | avgFloat (w : FloatTy)
  | min (t : Ty)
  | max (t : Ty)
  deriving DecidableEq

/-- Forget the type indices of `DataFusion.AggOp`. -/
def aggOpToRepr {args : List Ty} {ret : Ty} : AggOp args ret → AggOpRepr
  | .countStar => .countStar
  | .count t => .count t
  | .sumInt w => .sumInt w
  | .sumFloat w => .sumFloat w
  | .sumDec => .sumDec
  | .avgInt w => .avgInt w
  | .avgFloat w => .avgFloat w
  | .min t => .min t
  | .max t => .max t

/-- Reconstruct a typed `DataFusion.AggOp` from its unindexed `AggOpRepr`. -/
def aggOpFromRepr : AggOpRepr → Σ (args : List Ty) (ret : Ty), AggOp args ret
  | .countStar => ⟨[], .int64, .countStar⟩
  | .count t => ⟨[t], .int64, .count t⟩
  | .sumInt w => ⟨[w.toTy], sumIntRet w, .sumInt w⟩
  | .sumFloat w => ⟨[w.toTy], w.toTy, .sumFloat w⟩
  | .sumDec => ⟨[.decimal128], .decimal128, .sumDec⟩
  | .avgInt w => ⟨[w.toTy], .float64, .avgInt w⟩
  | .avgFloat w => ⟨[w.toTy], .float64, .avgFloat w⟩
  | .min t => ⟨[t], t, .min t⟩
  | .max t => ⟨[t], t, .max t⟩

theorem aggOpFromRepr_toRepr {args : List Ty} {ret : Ty} (x : AggOp args ret) :
    aggOpFromRepr (aggOpToRepr x) = ⟨args, ret, x⟩ := by
  cases x <;> rfl

/-- Decidable equality on `DataFusion.AggOp`. -/
def aggOpDecEq {args : List Ty} {ret : Ty} (a b : AggOp args ret) : Decidable (a = b) :=
  if h : aggOpToRepr a = aggOpToRepr b then
    isTrue (by
      have h1 : (⟨args, ret, a⟩ : Σ (as : List Ty) (r : Ty), AggOp as r) = ⟨args, ret, b⟩ := by
        rw [← aggOpFromRepr_toRepr a, ← aggOpFromRepr_toRepr b, h]
      cases h1; rfl)
  else
    isFalse (fun heq => h (congrArg aggOpToRepr heq))

instance {args : List Ty} {ret : Ty} : DecidableEq (AggOp args ret) := aggOpDecEq

/-- Two's-complement wrapping conversion of an integer sum to `Val (sumIntRet w)`, matching
DataFusion 56 `SumAccumulator` / `PrimitiveGroupsAccumulator` / `DistinctSumAccumulator`
(`add_wrapping` in `i64`/`u64`, with no overflow check in any DataFusion 56 execution path). -/
def wrappingSumInt (w : IntTy) (s : Int) : Val (sumIntRet w) :=
  match w with
  | .i8 | .i16 | .i32 | .i64 => wrappingInt .i64 s
  | .u8 | .u16 | .u32 | .u64 => wrappingInt .u64 s

/-- Exact `Decimal128` sum and non-`NULL` count (tail-recursive via `foldl`). -/
def sumCountDec (xs : List (Args [.decimal128])) : Decimal128 × Nat :=
  xs.foldl (init := (⟨0, 0⟩, 0)) fun (s, n) row =>
    match row with
    | .cons none .nil => (s, n)
    | .cons (some x) .nil => (Decimal128.addRaw s x, n + 1)

/-- Left-to-right IEEE-754 non-trapping sum and non-`NULL` count for `Float32`. -/
def sumCountFloat32 (xs : List (Args [.float32])) : Option (Float32 × Nat) :=
  xs.foldl (init := none) fun acc row =>
    match row with
    | .cons none .nil => acc
    | .cons (some (x : Float32)) .nil =>
      match acc with
      | none => some (x, 1)
      | some (s, n) => some (s + x, n + 1)

/-- Left-to-right IEEE-754 non-trapping sum and non-`NULL` count for `Float`. -/
def sumCountFloat64 (xs : List (Args [.float64])) : Option (Float × Nat) :=
  xs.foldl (init := none) fun acc row =>
    match row with
    | .cons none .nil => acc
    | .cons (some (x : Float)) .nil =>
      match acc with
      | none => some (x, 1)
      | some (s, n) => some (s + x, n + 1)

/-- Widen integer aggregate argument rows to `float64` for `avgInt` (matching DataFusion's
`Float64` accumulator for `AVG` on integer columns). -/
def widenIntArgs (w : IntTy) (xs : List (Args [w.toTy])) : List (Args [.float64]) :=
  xs.map fun
    | .cons none .nil => .cons none .nil
    | .cons (some x) .nil => .cons (some (intToFloat (intValToInt w x))) .nil

/-- Widen `float32` aggregate argument rows to `float64` for `avgFloat .f32`. -/
def widenFloat32Args (xs : List (Args [.float32])) : List (Args [.float64]) :=
  xs.map fun
    | .cons none .nil => .cons none .nil
    | .cons (some x) .nil => .cons (some x.toFloat) .nil

/-- Evaluate a `DataFusion` aggregate function. -/
def evalAgg {args : List Ty} {ret : Ty} (_ : Env) :
    AggOp args ret → List (Args args) → Except Unit (Option (Val ret))
  | .countStar, xs => .ok (some (Int64.ofInt (Int.ofNat xs.length)))
  | .count _, xs => .ok (some (Int64.ofInt (Int.ofNat (countNonNull xs))))
  | .sumInt w, xs =>
    let (s, n) := sumCountInt (intValToInt w) xs
    if n == 0 then .ok none else .ok (some (wrappingSumInt w s))
  | .sumFloat .f32, xs =>
    match sumCountFloat32 xs with
    | none => .ok none
    | some (s, _) => .ok (some s)
  | .sumFloat .f64, xs =>
    match sumCountFloat64 xs with
    | none => .ok none
    | some (s, _) => .ok (some s)
  | .sumDec, xs =>
    let (s, n) := sumCountDec xs
    if n == 0 then .ok none else .ok (some ⟨wrappingI128 s.coeff, s.scale⟩)
  | .avgInt w, xs =>
    match sumCountFloat64 (widenIntArgs w xs) with
    | none => .ok none
    | some (s, n) => .ok (some (s / Float.ofNat n))
  | .avgFloat .f32, xs =>
    match sumCountFloat64 (widenFloat32Args xs) with
    | none => .ok none
    | some (s, n) => .ok (some (s / Float.ofNat n))
  | .avgFloat .f64, xs =>
    match sumCountFloat64 xs with
    | none => .ok none
    | some (s, n) => .ok (some (s / Float.ofNat n))
  | .min t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs)
  | .max t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs)

/-- Value of each `DataFusion` aggregate on an empty group (`0` for `count`, `NULL` for others). -/
def aggOnEmpty {args : List Ty} {ret : Ty} : AggOp args ret → Option (Val ret)
  | .countStar | .count _ => some (Int64.ofInt 0)
  | .sumInt _ | .sumFloat _ | .sumDec | .avgInt _ | .avgFloat _ | .min _ | .max _ => none

/-- Whether `evalAgg` is invariant under row permutations. -/
def aggPermInvariant {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sumInt _ | .sumDec => true
  | .sumFloat _ | .avgInt _ | .avgFloat _ => false
  | .min t | .max t => keyIsId t

/-- Whether `evalAgg` depends only on the set of input rows (insensitive to duplicates and order). -/
def aggDupInsensitive {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .min t | .max t => keyIsId t
  | .countStar | .count _ | .sumInt _ | .sumFloat _ | .sumDec | .avgInt _ | .avgFloat _ => false

/-- Whether `evalAgg` never fails. Every modeled DataFusion 56 aggregate is total: `SUM` on
integers and `Decimal128` unconditionally accumulates via two's-complement `add_wrapping`. -/
def aggErrorFree {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sumInt _ | .sumFloat _ | .sumDec
  | .avgInt _ | .avgFloat _ | .min _ | .max _ => true

/-- Whether an operator is `<>` (the Kleene negation of `=`). -/
def isNotEqOp {t : Ty} (f : Op [t, t] .bool) : Bool :=
  decide (f = .ne t)

/-- Constant-fold a `DataFusion` operator on literal arguments when `evalOp` succeeds.
Excludes `.upper` and `.lower` (ASCII-only simplification ceiling; `sqlemma-datafusion`
lowers Unicode `UPPER`/`LOWER` as `opaqueOp`). -/
def constFoldOp {args : List Ty} {ret : Ty} (f : Op args ret) (xs : Args args) :
    Option (Option (Val ret)) :=
  match f, xs with
  | .upper, _ | .lower, _ => none
  | f, xs =>
    match evalOp {} f xs with
    | .ok v => some v
    | .error _ => none

/-- Whether a literal integer divisor `y` of width `w` is guaranteed not to trigger
division-by-zero or `MIN / -1` overflow. -/
def isSafeIntDivisor (w : IntTy) (y : Val w.toTy) : Bool :=
  let yi := intValToInt w y
  match w with
  | .u8 | .u16 | .u32 | .u64 => decide (yi > 0)
  | .i8 | .i16 | .i32 | .i64 => decide (yi ≠ 0 ∧ yi ≠ -1)

/-- Argument-aware error-freedom for `DataFusion` integer division and remainder
(`divInt`/`modInt`) when the divisor is a literal `NULL` or a safe non-zero,
non-`(-1)` (for signed widths) constant. -/
def opErrorFreeArgs {args : List Ty} {ret : Ty} :
    Op args ret → HList (fun t => Option (Option (Val t))) args → Bool
  | .divInt w, lits | .modInt w, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => isSafeIntDivisor w y
    | .cons _ (.cons none .nil) => false
  | _, _ => false

/-- Structural sort key for a non-null `DataFusion` value (used by `Expr.sortKey` in
canonicalization and equivalence search; never affects `eval`). -/
def valSortKey : (t : Ty) → Val t → List Nat
  | .bool, (v : Bool) => [0, if v then 1 else 0]
  | .int8, (v : Int8) => 1 :: intSortKey v.toInt
  | .int16, (v : Int16) => 2 :: intSortKey v.toInt
  | .int32, (v : Int32) => 3 :: intSortKey v.toInt
  | .int64, (v : Int64) => 4 :: intSortKey v.toInt
  | .uint8, (v : UInt8) => [5, v.toNat]
  | .uint16, (v : UInt16) => [6, v.toNat]
  | .uint32, (v : UInt32) => [7, v.toNat]
  | .uint64, (v : UInt64) => [8, v.toNat]
  | .float32, (v : Float32) => [9, v.toBits.toNat]
  | .float64, (v : Float) => [10, v.toBits.toNat]
  | .utf8, (v : String) => 11 :: strSortKey v
  | .decimal128, (v : Decimal128) => 12 :: v.scale :: intSortKey v.coeff
  | .date32, (v : Int32) => 13 :: intSortKey v.toInt
  | .timestamp, (v : Int64) => 14 :: intSortKey v.toInt

/-- Structural sort key for a `DataFusion.Op` (used by `Expr.sortKey` in canonicalization
and equivalence search; never affects `eval`). -/
def opSortKey {args : List Ty} {ret : Ty} (f : Op args ret) : List Nat :=
  match f with
  | .lt t | .le t | .gt t | .ge t | .ne t => [f.ctorIdx, t.ctorIdx]
  | .addInt w | .subInt w | .mulInt w | .divInt w | .modInt w => [f.ctorIdx, w.ctorIdx]
  | .negInt w | .absInt w => [f.ctorIdx, w.ctorIdx]
  | .negFloat w | .absFloat w | .addFloat w | .subFloat w
  | .mulFloat w | .divFloat w | .modFloat w => [f.ctorIdx, w.ctorIdx]
  | .cast src dst => [f.ctorIdx, src.ctorIdx, dst.ctorIdx]
  | _ => [f.ctorIdx]

end DataFusion

/-- The `DataFusion` dialect (Apache DataFusion 56 / Arrow 60 SQL semantics).
Floating-point arithmetic is IEEE-754 non-trapping (`opErrorFree = true`).
Floating-point `=`, `<>`, `<`, `<=`, `>`, `>=`, `IS [NOT] DISTINCT FROM`, and `GROUP BY`/`DISTINCT`
follow DataFusion 56 `float_semantics::normalize_float` + `total_cmp` (`-0.0 = +0.0`, `NaN = NaN`),
while `ORDER BY`/`MIN`/`MAX` (`cmp`) follow unnormalized `total_cmp` (`-0.0 < +0.0`).
Integer `+`/`-`/`*`/unary `-` wrap in two's complement while `/`/`%` trap on div-by-zero and
`MIN / -1` / `MIN % -1`. `eqIsKeyEq` and `keyIsId` on floats and `opErrorFree` on integer ops
are kept conservatively `false`. -/
def DataFusion : Dialect where
  Ty := DataFusion.Ty
  tyDecEq := inferInstance
  boolTy := .bool
  Val := DataFusion.Val
  valDecEq := DataFusion.valDecEq
  ofBool b := b
  toBool b := b
  GKey := DataFusion.GKey
  keyDecEq := DataFusion.keyDecEq
  gkey := DataFusion.gkey
  cmp := DataFusion.cmp
  evalEq := DataFusion.evalEq
  eqIsKeyEq := DataFusion.eqIsKeyEq
  keyIsId := DataFusion.keyIsId
  Env := DataFusion.Env
  Op := DataFusion.Op
  opDecEq := inferInstance
  evalOp := DataFusion.evalOp
  opStrict := DataFusion.opStrict
  opErrorFree := DataFusion.opErrorFree
  opErrorFreeArgs := DataFusion.opErrorFreeArgs
  constFoldOp := DataFusion.constFoldOp
  isNotEqOp := DataFusion.isNotEqOp
  AggOp := DataFusion.AggOp
  aggOpDecEq := inferInstance
  evalAgg := DataFusion.evalAgg
  aggOnEmpty := DataFusion.aggOnEmpty
  aggPermInvariant := DataFusion.aggPermInvariant
  aggDupInsensitive := DataFusion.aggDupInsensitive
  aggErrorFree := DataFusion.aggErrorFree
  rankTy := .uint64
  ofRank n := UInt64.ofNat n
  valSortKey := DataFusion.valSortKey
  opSortKey := DataFusion.opSortKey

end Sqlemma
