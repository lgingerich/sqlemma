import Api.Codec
import Sqlemma.Dialects.DataFusion

/-!
# `DataFusion` `DialectCodec`

Bidirectional, strict, lossless JSON codec for `DataFusion` types, values,
scalar operators, and aggregate operators (`SPEC.md` §11, §12 M8.2).
-/

namespace Sqlemma.Api

open Lean (Json)

namespace DataFusionCodec

open Sqlemma.DataFusion

/-- Encode a `DataFusion.Ty` to its canonical JSON string. -/
def encodeTy : Ty → Json
  | .bool => .str "bool"
  | .int8 => .str "int8"
  | .int16 => .str "int16"
  | .int32 => .str "int32"
  | .int64 => .str "int64"
  | .uint8 => .str "uint8"
  | .uint16 => .str "uint16"
  | .uint32 => .str "uint32"
  | .uint64 => .str "uint64"
  | .float32 => .str "float32"
  | .float64 => .str "float64"
  | .utf8 => .str "utf8"
  | .decimal128 => .str "decimal128"
  | .date32 => .str "date32"
  | .timestamp => .str "timestamp"

/-- Decode a canonical `DataFusion.Ty` name. -/
def decodeTy (j : Json) : DecodeM Ty := do
  match ← j.getStr? with
  | "bool" => pure .bool
  | "int8" => pure .int8
  | "int16" => pure .int16
  | "int32" => pure .int32
  | "int64" => pure .int64
  | "uint8" => pure .uint8
  | "uint16" => pure .uint16
  | "uint32" => pure .uint32
  | "uint64" => pure .uint64
  | "float32" => pure .float32
  | "float64" => pure .float64
  | "utf8" => pure .utf8
  | "decimal128" => pure .decimal128
  | "date32" => pure .date32
  | "timestamp" => pure .timestamp
  | s => throw s!"unknown DataFusion type `{s}`"

/-- Encode a `DataFusion.IntTy` width as its canonical type name. -/
def encodeIntTy (w : IntTy) : Json := encodeTy w.toTy

/-- Decode a `DataFusion.IntTy` width from its canonical type name. -/
def decodeIntTy (j : Json) : DecodeM IntTy := do
  match ← j.getStr? with
  | "int8" => pure .i8
  | "int16" => pure .i16
  | "int32" => pure .i32
  | "int64" => pure .i64
  | "uint8" => pure .u8
  | "uint16" => pure .u16
  | "uint32" => pure .u32
  | "uint64" => pure .u64
  | s => throw s!"unknown DataFusion integer type `{s}`"

/-- Encode a `DataFusion.SignedIntTy` width as its canonical type name. -/
def encodeSignedIntTy (w : SignedIntTy) : Json := encodeTy w.toTy

/-- Decode a `DataFusion.SignedIntTy` width from its canonical type name. -/
def decodeSignedIntTy (j : Json) : DecodeM SignedIntTy := do
  match ← j.getStr? with
  | "int8" => pure .i8
  | "int16" => pure .i16
  | "int32" => pure .i32
  | "int64" => pure .i64
  | s => throw s!"unknown DataFusion signed integer type `{s}`"

/-- Encode a `DataFusion.FloatTy` width as its canonical type name. -/
def encodeFloatTy (w : FloatTy) : Json := encodeTy w.toTy

/-- Decode a `DataFusion.FloatTy` width from its canonical type name. -/
def decodeFloatTy (j : Json) : DecodeM FloatTy := do
  match ← j.getStr? with
  | "float32" => pure .f32
  | "float64" => pure .f64
  | s => throw s!"unknown DataFusion float type `{s}`"

/-- Encode a non-null `DataFusion.Val t` losslessly to JSON. -/
def encodeVal : (t : Ty) → Val t → Json
  | .bool, (v : Bool) => .bool v
  | .int8, (v : Int8) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .int16, (v : Int16) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .int32, (v : Int32) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .int64, (v : Int64) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .uint8, (v : UInt8) => encodeNat v.toNat
  | .uint16, (v : UInt16) => encodeNat v.toNat
  | .uint32, (v : UInt32) => encodeNat v.toNat
  | .uint64, (v : UInt64) => encodeNat v.toNat
  | .float32, (v : Float32) => encodeNat v.toBits.toNat
  | .float64, (v : Float) => encodeNat v.toBits.toNat
  | .utf8, (v : String) => .str v
  | .decimal128, (v : Decimal128) =>
    Json.mkObj [("coeff", .num (Lean.JsonNumber.fromInt v.coeff)),
                ("scale", encodeNat v.scale)]
  | .date32, (v : Int32) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .timestamp, (v : Int64) => .num (Lean.JsonNumber.fromInt v.toInt)

/-- Decode a non-null `DataFusion.Val t` from JSON. -/
def decodeVal : (t : Ty) → Json → DecodeM (Val t)
  | .bool, j => j.getBool?
  | .int8, j => do
    let n ← j.getInt?
    if Int8.minValue.toInt ≤ n && n ≤ Int8.maxValue.toInt then pure (Int8.ofInt n)
    else throw s!"int8 value {n} out of range"
  | .int16, j => do
    let n ← j.getInt?
    if Int16.minValue.toInt ≤ n && n ≤ Int16.maxValue.toInt then pure (Int16.ofInt n)
    else throw s!"int16 value {n} out of range"
  | .int32, j => do
    let n ← j.getInt?
    if Int32.minValue.toInt ≤ n && n ≤ Int32.maxValue.toInt then pure (Int32.ofInt n)
    else throw s!"int32 value {n} out of range"
  | .int64, j => do
    let n ← j.getInt?
    if Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
    else throw s!"int64 value {n} out of range"
  | .uint8, j => do
    let n ← j.getNat?
    if n < UInt8.size then pure (UInt8.ofNat n)
    else throw s!"uint8 value {n} out of range"
  | .uint16, j => do
    let n ← j.getNat?
    if n < UInt16.size then pure (UInt16.ofNat n)
    else throw s!"uint16 value {n} out of range"
  | .uint32, j => do
    let n ← j.getNat?
    if n < UInt32.size then pure (UInt32.ofNat n)
    else throw s!"uint32 value {n} out of range"
  | .uint64, j => do
    let n ← j.getNat?
    if n < UInt64.size then pure (UInt64.ofNat n)
    else throw s!"uint64 value {n} out of range"
  | .float32, j => do
    let n ← j.getNat?
    if n < UInt32.size then pure (Float32.ofBits (UInt32.ofNat n))
    else throw s!"float32 bit pattern {n} out of 32-bit range"
  | .float64, j => do
    let n ← j.getNat?
    if n < UInt64.size then pure (Float.ofBits (UInt64.ofNat n))
    else throw s!"float64 bit pattern {n} out of 64-bit range"
  | .utf8, j => j.getStr?
  | .decimal128, j => do
    onlyFields "a decimal128 value" j ["coeff", "scale"]
    pure { coeff := ← reqInt j "coeff", scale := ← reqNat j "scale" }
  | .date32, j => do
    let n ← j.getInt?
    if Int32.minValue.toInt ≤ n && n ≤ Int32.maxValue.toInt then pure (Int32.ofInt n)
    else throw s!"date32 value {n} out of range"
  | .timestamp, j => do
    let n ← j.getInt?
    if Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
    else throw s!"timestamp value {n} out of range"

/-- Encode a `DataFusion.Op` to a canonical JSON object. -/
def encodeOp {ts : List Ty} {t : Ty} : Op ts t → Json
  | .lt u => Json.mkObj [("name", .str "lt"), ("ty", encodeTy u)]
  | .le u => Json.mkObj [("name", .str "le"), ("ty", encodeTy u)]
  | .gt u => Json.mkObj [("name", .str "gt"), ("ty", encodeTy u)]
  | .ge u => Json.mkObj [("name", .str "ge"), ("ty", encodeTy u)]
  | .ne u => Json.mkObj [("name", .str "ne"), ("ty", encodeTy u)]
  | .addInt w => Json.mkObj [("name", .str "addInt"), ("ty", encodeIntTy w)]
  | .subInt w => Json.mkObj [("name", .str "subInt"), ("ty", encodeIntTy w)]
  | .mulInt w => Json.mkObj [("name", .str "mulInt"), ("ty", encodeIntTy w)]
  | .divInt w => Json.mkObj [("name", .str "divInt"), ("ty", encodeIntTy w)]
  | .modInt w => Json.mkObj [("name", .str "modInt"), ("ty", encodeIntTy w)]
  | .negInt w => Json.mkObj [("name", .str "negInt"), ("ty", encodeSignedIntTy w)]
  | .absInt w => Json.mkObj [("name", .str "absInt"), ("ty", encodeSignedIntTy w)]
  | .negFloat w => Json.mkObj [("name", .str "negFloat"), ("ty", encodeFloatTy w)]
  | .absFloat w => Json.mkObj [("name", .str "absFloat"), ("ty", encodeFloatTy w)]
  | .addFloat w => Json.mkObj [("name", .str "addFloat"), ("ty", encodeFloatTy w)]
  | .subFloat w => Json.mkObj [("name", .str "subFloat"), ("ty", encodeFloatTy w)]
  | .mulFloat w => Json.mkObj [("name", .str "mulFloat"), ("ty", encodeFloatTy w)]
  | .divFloat w => Json.mkObj [("name", .str "divFloat"), ("ty", encodeFloatTy w)]
  | .modFloat w => Json.mkObj [("name", .str "modFloat"), ("ty", encodeFloatTy w)]
  | .negDec => Json.mkObj [("name", .str "negDec")]
  | .absDec => Json.mkObj [("name", .str "absDec")]
  | .addDec => Json.mkObj [("name", .str "addDec")]
  | .subDec => Json.mkObj [("name", .str "subDec")]
  | .mulDec => Json.mkObj [("name", .str "mulDec")]
  | .divDec => Json.mkObj [("name", .str "divDec")]
  | .modDec => Json.mkObj [("name", .str "modDec")]
  | .concat => Json.mkObj [("name", .str "concat")]
  | .upper => Json.mkObj [("name", .str "upper")]
  | .lower => Json.mkObj [("name", .str "lower")]
  | .cast src dst =>
    Json.mkObj [("name", .str "cast"), ("src", encodeTy src), ("dst", encodeTy dst)]

/-- Decode a `DataFusion.Op` together with its argument and return types. -/
def decodeOp (j : Json) : DecodeM (Σ ts t, Op ts t) := do
  let name ← reqStr j "name"
  let only (extra : List String) : DecodeM Unit := onlyFields s!"op `{name}`" j ("name" :: extra)
  match name with
  | "lt" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .lt u⟩
  | "le" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .le u⟩
  | "gt" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .gt u⟩
  | "ge" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .ge u⟩
  | "ne" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .ne u⟩
  | "addInt" => only ["ty"]; let w ← decodeIntTy (← reqField j "ty"); pure ⟨_, _, .addInt w⟩
  | "subInt" => only ["ty"]; let w ← decodeIntTy (← reqField j "ty"); pure ⟨_, _, .subInt w⟩
  | "mulInt" => only ["ty"]; let w ← decodeIntTy (← reqField j "ty"); pure ⟨_, _, .mulInt w⟩
  | "divInt" => only ["ty"]; let w ← decodeIntTy (← reqField j "ty"); pure ⟨_, _, .divInt w⟩
  | "modInt" => only ["ty"]; let w ← decodeIntTy (← reqField j "ty"); pure ⟨_, _, .modInt w⟩
  | "negInt" => only ["ty"]; let w ← decodeSignedIntTy (← reqField j "ty"); pure ⟨_, _, .negInt w⟩
  | "absInt" => only ["ty"]; let w ← decodeSignedIntTy (← reqField j "ty"); pure ⟨_, _, .absInt w⟩
  | "negFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .negFloat w⟩
  | "absFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .absFloat w⟩
  | "addFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .addFloat w⟩
  | "subFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .subFloat w⟩
  | "mulFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .mulFloat w⟩
  | "divFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .divFloat w⟩
  | "modFloat" => only ["ty"]; let w ← decodeFloatTy (← reqField j "ty"); pure ⟨_, _, .modFloat w⟩
  | "negDec" => only []; pure ⟨_, _, .negDec⟩
  | "absDec" => only []; pure ⟨_, _, .absDec⟩
  | "addDec" => only []; pure ⟨_, _, .addDec⟩
  | "subDec" => only []; pure ⟨_, _, .subDec⟩
  | "mulDec" => only []; pure ⟨_, _, .mulDec⟩
  | "divDec" => only []; pure ⟨_, _, .divDec⟩
  | "modDec" => only []; pure ⟨_, _, .modDec⟩
  | "concat" => only []; pure ⟨_, _, .concat⟩
  | "upper" => only []; pure ⟨_, _, .upper⟩
  | "lower" => only []; pure ⟨_, _, .lower⟩
  | "cast" =>
    only ["src", "dst"]
    let src ← decodeTy (← reqField j "src")
    let dst ← decodeTy (← reqField j "dst")
    pure ⟨_, _, .cast src dst⟩
  | _ => throw s!"unknown DataFusion op `{name}`"

/-- Encode a `DataFusion.AggOp` to a canonical JSON object. -/
def encodeAggOp {args : List Ty} {ret : Ty} : AggOp args ret → Json
  | .countStar => Json.mkObj [("name", .str "countStar")]
  | .count t => Json.mkObj [("name", .str "count"), ("ty", encodeTy t)]
  | .sumInt w => Json.mkObj [("name", .str "sumInt"), ("ty", encodeIntTy w)]
  | .sumFloat w => Json.mkObj [("name", .str "sumFloat"), ("ty", encodeFloatTy w)]
  | .sumDec => Json.mkObj [("name", .str "sumDec")]
  | .avgInt w => Json.mkObj [("name", .str "avgInt"), ("ty", encodeIntTy w)]
  | .avgFloat w => Json.mkObj [("name", .str "avgFloat"), ("ty", encodeFloatTy w)]
  | .min t => Json.mkObj [("name", .str "min"), ("ty", encodeTy t)]
  | .max t => Json.mkObj [("name", .str "max"), ("ty", encodeTy t)]

/-- Decode a `DataFusion.AggOp` together with its argument and return types. -/
def decodeAggOp (j : Json) : DecodeM (Σ args ret, AggOp args ret) := do
  let name ← reqStr j "name"
  let only (extra : List String) : DecodeM Unit := onlyFields s!"aggOp `{name}`" j ("name" :: extra)
  match name with
  | "countStar" => only []; pure ⟨_, _, .countStar⟩
  | "count" => only ["ty"]; pure ⟨_, _, .count (← decodeTy (← reqField j "ty"))⟩
  | "sumInt" => only ["ty"]; pure ⟨_, _, .sumInt (← decodeIntTy (← reqField j "ty"))⟩
  | "sumFloat" => only ["ty"]; pure ⟨_, _, .sumFloat (← decodeFloatTy (← reqField j "ty"))⟩
  | "sumDec" => only []; pure ⟨_, _, .sumDec⟩
  | "avgInt" => only ["ty"]; pure ⟨_, _, .avgInt (← decodeIntTy (← reqField j "ty"))⟩
  | "avgFloat" => only ["ty"]; pure ⟨_, _, .avgFloat (← decodeFloatTy (← reqField j "ty"))⟩
  | "min" => only ["ty"]; pure ⟨_, _, .min (← decodeTy (← reqField j "ty"))⟩
  | "max" => only ["ty"]; pure ⟨_, _, .max (← decodeTy (← reqField j "ty"))⟩
  | _ => throw s!"unknown DataFusion aggOp `{name}`"

end DataFusionCodec

/-- Bidirectional JSON `DialectCodec` for the `DataFusion` dialect. -/
def dataFusionCodec : DialectCodec DataFusion where
  name := "datafusion"
  defaultEnv := {}
  encodeTy := DataFusionCodec.encodeTy
  decodeTy := DataFusionCodec.decodeTy
  encodeVal := DataFusionCodec.encodeVal
  decodeVal := DataFusionCodec.decodeVal
  encodeOp := DataFusionCodec.encodeOp
  decodeOp := DataFusionCodec.decodeOp
  encodeAggOp := DataFusionCodec.encodeAggOp
  decodeAggOp := DataFusionCodec.decodeAggOp

end Sqlemma.Api
