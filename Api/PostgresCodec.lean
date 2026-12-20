import Api.Codec
import Sqlemma.Dialects.Postgres

/-!
# `Postgres` `DialectCodec`

Bidirectional, strict, lossless JSON codec for `Postgres` types, values,
scalar operators, and aggregate operators (`SPEC.md` §11, §12 M7.2, M8.2).
-/

namespace Sqlemma.Api

open Lean (Json)

namespace PostgresCodec

open Sqlemma.Postgres

/-- Encode a `Postgres.Ty` to its canonical JSON string. -/
def encodeTy : Ty → Json
  | .int => .str "int"
  | .int2 => .str "int2"
  | .int4 => .str "int4"
  | .text => .str "text"
  | .bool => .str "bool"
  | .float4 => .str "float4"
  | .real => .str "real"
  | .bpchar => .str "bpchar"
  | .numeric => .str "numeric"
  | .date => .str "date"
  | .time => .str "time"
  | .timestamp => .str "timestamp"
  | .timestamptz => .str "timestamptz"
  | .interval => .str "interval"

/-- Decode a canonical `Postgres.Ty` name. -/
def decodeTy (j : Json) : DecodeM Ty := do
  match ← j.getStr? with
  | "int" => pure .int
  | "int2" => pure .int2
  | "int4" => pure .int4
  | "text" => pure .text
  | "bool" => pure .bool
  | "float4" => pure .float4
  | "real" => pure .real
  | "bpchar" => pure .bpchar
  | "numeric" => pure .numeric
  | "date" => pure .date
  | "time" => pure .time
  | "timestamp" => pure .timestamp
  | "timestamptz" => pure .timestamptz
  | "interval" => pure .interval
  | s => throw s!"unknown Postgres type `{s}`"

/-- Encode a non-null `Postgres.Val t` losslessly to JSON. -/
def encodeVal : (t : Ty) → Val t → Json
  | .int, (v : Int64) => encodeInt v.toInt
  | .int2, (v : Int16) => encodeInt v.toInt
  | .int4, (v : Int32) => encodeInt v.toInt
  | .text, (v : String) => .str v
  | .bpchar, (v : String) => .str v
  | .bool, (v : Bool) => .bool v
  | .float4, (v : Float32) => encodeNat v.toBits.toNat
  | .real, (v : Float) => encodeNat v.toBits.toNat
  | .numeric, .finite coeff scale =>
    Json.mkObj [("coeff", encodeInt coeff), ("scale", encodeNat scale)]
  | .numeric, .posInf => .str "Infinity"
  | .numeric, .negInf => .str "-Infinity"
  | .numeric, .nan => .str "NaN"
  | .date, (v : Int) => encodeInt v
  | .time, (v : Int) => encodeInt v
  | .timestamp, (v : Int) => encodeInt v
  | .timestamptz, (v : Int) => encodeInt v
  | .interval, (v : Interval) =>
    Json.mkObj [("months", encodeInt v.months),
                ("days", encodeInt v.days),
                ("usec", encodeInt v.usec)]

/-- Decode a non-null `Postgres.Val t` from JSON. -/
def decodeVal : (t : Ty) → Json → DecodeM (Val t)
  | .int, j => decodeBoundedInt "int64" Int64.minValue.toInt Int64.maxValue.toInt Int64.ofInt j
  | .int2, j => decodeBoundedInt "int2" Int16.minValue.toInt Int16.maxValue.toInt Int16.ofInt j
  | .int4, j => decodeBoundedInt "int4" Int32.minValue.toInt Int32.maxValue.toInt Int32.ofInt j
  | .text, j => j.getStr?
  | .bpchar, j => j.getStr?
  | .bool, j => j.getBool?
  | .float4, j => decodeFloat32Bits "float4" j
  | .real, j => decodeFloat64Bits "real" j
  | .numeric, j =>
    match j with
    | .str "Infinity" => pure .posInf
    | .str "-Infinity" => pure .negInf
    | .str "NaN" => pure .nan
    | .str s => throw s!"unknown numeric special value `{s}`"
    | .obj _ => do
      onlyFields "a numeric value" j ["coeff", "scale"]
      let n : Numeric := .finite (← reqInt j "coeff") (← reqNat j "scale")
      if isValidNumeric n then pure n
      else throw "numeric value is out of range"
    | _ => throw "expected a numeric object or special string"
  | .date, j => do
    let d ← j.getInt?
    if isValidDate d then pure d
    else throw s!"date value {d} is out of range"
  | .time, j => do
    let t ← j.getInt?
    if isValidTime t then pure t
    else throw s!"time value {t} is out of range"
  | .timestamp, j => do
    let ts ← j.getInt?
    if isValidTimestamp ts then pure ts
    else throw s!"timestamp value {ts} is out of range"
  | .timestamptz, j => do
    let ts ← j.getInt?
    if isValidTimestamp ts then pure ts
    else throw s!"timestamptz value {ts} is out of range"
  | .interval, j => do
    onlyFields "an interval value" j ["months", "days", "usec"]
    let iv : Interval := { months := ← reqInt j "months", days := ← reqInt j "days", usec := ← reqInt j "usec" }
    if isValidInterval iv then pure iv
    else throw "interval value is out of range"

/-- Encode a `DatePart`. -/
def encodeDatePart : DatePart → Json
  | .year => .str "year"
  | .month => .str "month"
  | .day => .str "day"
  | .quarter => .str "quarter"
  | .dow => .str "dow"
  | .doy => .str "doy"
  | .hour => .str "hour"
  | .minute => .str "minute"
  | .second => .str "second"

/-- Decode a `DatePart`. -/
def decodeDatePart (j : Json) : DecodeM DatePart := do
  match ← j.getStr? with
  | "year" => pure .year
  | "month" => pure .month
  | "day" => pure .day
  | "quarter" => pure .quarter
  | "dow" => pure .dow
  | "doy" => pure .doy
  | "hour" => pure .hour
  | "minute" => pure .minute
  | "second" => pure .second
  | s => throw s!"unknown date part `{s}`"

/-- Encode a `StatKind`. -/
def encodeStatKind : StatKind → Json
  | .stddevSamp => .str "stddevSamp"
  | .stddevPop => .str "stddevPop"
  | .varSamp => .str "varSamp"
  | .varPop => .str "varPop"

/-- Decode a `StatKind`. -/
def decodeStatKind (j : Json) : DecodeM StatKind := do
  match ← j.getStr? with
  | "stddevSamp" => pure .stddevSamp
  | "stddevPop" => pure .stddevPop
  | "varSamp" => pure .varSamp
  | "varPop" => pure .varPop
  | s => throw s!"unknown stat kind `{s}`"

/-- Encode a `Postgres.Op` to a canonical JSON object. -/
def encodeOp {ts : List Ty} {t : Ty} : Op ts t → Json
  | .pos => Json.mkObj [("name", .str "pos")]
  | .neg => Json.mkObj [("name", .str "neg")]
  | .add => Json.mkObj [("name", .str "add")]
  | .sub => Json.mkObj [("name", .str "sub")]
  | .mul => Json.mkObj [("name", .str "mul")]
  | .div => Json.mkObj [("name", .str "div")]
  | .mod => Json.mkObj [("name", .str "mod")]
  | .lt u => Json.mkObj [("name", .str "lt"), ("ty", encodeTy u)]
  | .le u => Json.mkObj [("name", .str "le"), ("ty", encodeTy u)]
  | .gt u => Json.mkObj [("name", .str "gt"), ("ty", encodeTy u)]
  | .ge u => Json.mkObj [("name", .str "ge"), ("ty", encodeTy u)]
  | .ne u => Json.mkObj [("name", .str "ne"), ("ty", encodeTy u)]
  | .concat => Json.mkObj [("name", .str "concat")]
  | .pos4 => Json.mkObj [("name", .str "pos4")]
  | .neg4 => Json.mkObj [("name", .str "neg4")]
  | .abs => Json.mkObj [("name", .str "abs")]
  | .abs4 => Json.mkObj [("name", .str "abs4")]
  | .absR => Json.mkObj [("name", .str "absR")]
  | .absN => Json.mkObj [("name", .str "absN")]
  | .add4 => Json.mkObj [("name", .str "add4")]
  | .sub4 => Json.mkObj [("name", .str "sub4")]
  | .mul4 => Json.mkObj [("name", .str "mul4")]
  | .div4 => Json.mkObj [("name", .str "div4")]
  | .mod4 => Json.mkObj [("name", .str "mod4")]
  | .posR => Json.mkObj [("name", .str "posR")]
  | .negR => Json.mkObj [("name", .str "negR")]
  | .addR => Json.mkObj [("name", .str "addR")]
  | .subR => Json.mkObj [("name", .str "subR")]
  | .mulR => Json.mkObj [("name", .str "mulR")]
  | .divR => Json.mkObj [("name", .str "divR")]
  | .int4ToInt => Json.mkObj [("name", .str "int4ToInt")]
  | .int4ToReal => Json.mkObj [("name", .str "int4ToReal")]
  | .intToReal => Json.mkObj [("name", .str "intToReal")]
  | .intToInt4 => Json.mkObj [("name", .str "intToInt4")]
  | .realToInt4 => Json.mkObj [("name", .str "realToInt4")]
  | .realToInt => Json.mkObj [("name", .str "realToInt")]
  | .bpcharToText => Json.mkObj [("name", .str "bpcharToText")]
  | .textToBpchar => Json.mkObj [("name", .str "textToBpchar")]
  | .padBpchar n => Json.mkObj [("name", .str "padBpchar"), ("n", encodeNat n)]
  | .posN => Json.mkObj [("name", .str "posN")]
  | .negN => Json.mkObj [("name", .str "negN")]
  | .addN => Json.mkObj [("name", .str "addN")]
  | .subN => Json.mkObj [("name", .str "subN")]
  | .mulN => Json.mkObj [("name", .str "mulN")]
  | .divN => Json.mkObj [("name", .str "divN")]
  | .modN => Json.mkObj [("name", .str "modN")]
  | .int4ToNumeric => Json.mkObj [("name", .str "int4ToNumeric")]
  | .intToNumeric => Json.mkObj [("name", .str "intToNumeric")]
  | .numericToReal => Json.mkObj [("name", .str "numericToReal")]
  | .numericToInt4 => Json.mkObj [("name", .str "numericToInt4")]
  | .numericToInt => Json.mkObj [("name", .str "numericToInt")]
  | .realToNumeric => Json.mkObj [("name", .str "realToNumeric")]
  | .castNumeric p s =>
    Json.mkObj [("name", .str "castNumeric"),
                ("p", encodeNat p),
                ("s", encodeNat s)]
  | .dateToTimestamp => Json.mkObj [("name", .str "dateToTimestamp")]
  | .timestampToDate => Json.mkObj [("name", .str "timestampToDate")]
  | .dateAddInterval => Json.mkObj [("name", .str "dateAddInterval")]
  | .dateSubInterval => Json.mkObj [("name", .str "dateSubInterval")]
  | .timestampAddInterval => Json.mkObj [("name", .str "timestampAddInterval")]
  | .timestampSubInterval => Json.mkObj [("name", .str "timestampSubInterval")]
  | .dateAddInt4 => Json.mkObj [("name", .str "dateAddInt4")]
  | .dateSubInt4 => Json.mkObj [("name", .str "dateSubInt4")]
  | .dateSubDate => Json.mkObj [("name", .str "dateSubDate")]
  | .negIntervalOp => Json.mkObj [("name", .str "negIntervalOp")]
  | .addInterval => Json.mkObj [("name", .str "addInterval")]
  | .subInterval => Json.mkObj [("name", .str "subInterval")]
  | .extractDate p => Json.mkObj [("name", .str "extractDate"), ("part", encodeDatePart p)]
  | .extractTimestamp p => Json.mkObj [("name", .str "extractTimestamp"), ("part", encodeDatePart p)]
  | .like => Json.mkObj [("name", .str "like")]
  | .likeBpchar => Json.mkObj [("name", .str "likeBpchar")]
  | .likeEscape => Json.mkObj [("name", .str "likeEscape")]
  | .likeBpcharEscape => Json.mkObj [("name", .str "likeBpcharEscape")]
  | .substringFrom => Json.mkObj [("name", .str "substringFrom")]
  | .substringFromFor => Json.mkObj [("name", .str "substringFromFor")]
  | .textToDate => Json.mkObj [("name", .str "textToDate")]
  | .roundN1 => Json.mkObj [("name", .str "roundN1")]
  | .roundN2 => Json.mkObj [("name", .str "roundN2")]
  | .roundR1 => Json.mkObj [("name", .str "roundR1")]
  | .upper => Json.mkObj [("name", .str "upper")]
  | .lower => Json.mkObj [("name", .str "lower")]
  | .pos2 => Json.mkObj [("name", .str "pos2")]
  | .neg2 => Json.mkObj [("name", .str "neg2")]
  | .abs2 => Json.mkObj [("name", .str "abs2")]
  | .add2 => Json.mkObj [("name", .str "add2")]
  | .sub2 => Json.mkObj [("name", .str "sub2")]
  | .mul2 => Json.mkObj [("name", .str "mul2")]
  | .div2 => Json.mkObj [("name", .str "div2")]
  | .mod2 => Json.mkObj [("name", .str "mod2")]
  | .int2ToInt4 => Json.mkObj [("name", .str "int2ToInt4")]
  | .int2ToInt => Json.mkObj [("name", .str "int2ToInt")]
  | .int2ToNumeric => Json.mkObj [("name", .str "int2ToNumeric")]
  | .int2ToReal => Json.mkObj [("name", .str "int2ToReal")]
  | .int4ToInt2 => Json.mkObj [("name", .str "int4ToInt2")]
  | .intToInt2 => Json.mkObj [("name", .str "intToInt2")]
  | .numericToInt2 => Json.mkObj [("name", .str "numericToInt2")]
  | .realToInt2 => Json.mkObj [("name", .str "realToInt2")]
  | .posF4 => Json.mkObj [("name", .str "posF4")]
  | .negF4 => Json.mkObj [("name", .str "negF4")]
  | .absF4 => Json.mkObj [("name", .str "absF4")]
  | .addF4 => Json.mkObj [("name", .str "addF4")]
  | .subF4 => Json.mkObj [("name", .str "subF4")]
  | .mulF4 => Json.mkObj [("name", .str "mulF4")]
  | .divF4 => Json.mkObj [("name", .str "divF4")]
  | .int2ToFloat4 => Json.mkObj [("name", .str "int2ToFloat4")]
  | .int4ToFloat4 => Json.mkObj [("name", .str "int4ToFloat4")]
  | .intToFloat4 => Json.mkObj [("name", .str "intToFloat4")]
  | .float4ToReal => Json.mkObj [("name", .str "float4ToReal")]
  | .float4ToNumeric => Json.mkObj [("name", .str "float4ToNumeric")]
  | .realToFloat4 => Json.mkObj [("name", .str "realToFloat4")]
  | .numericToFloat4 => Json.mkObj [("name", .str "numericToFloat4")]
  | .float4ToInt2 => Json.mkObj [("name", .str "float4ToInt2")]
  | .float4ToInt4 => Json.mkObj [("name", .str "float4ToInt4")]
  | .float4ToInt => Json.mkObj [("name", .str "float4ToInt")]
  | .timestampToTime => Json.mkObj [("name", .str "timestampToTime")]
  | .timeToInterval => Json.mkObj [("name", .str "timeToInterval")]
  | .intervalToTime => Json.mkObj [("name", .str "intervalToTime")]
  | .dateAddTime => Json.mkObj [("name", .str "dateAddTime")]
  | .timeAddDate => Json.mkObj [("name", .str "timeAddDate")]
  | .timeSubTime => Json.mkObj [("name", .str "timeSubTime")]
  | .timeAddInterval => Json.mkObj [("name", .str "timeAddInterval")]
  | .intervalAddTime => Json.mkObj [("name", .str "intervalAddTime")]
  | .timeSubInterval => Json.mkObj [("name", .str "timeSubInterval")]
  | .extractTime p => Json.mkObj [("name", .str "extractTime"), ("part", encodeDatePart p)]
  | .timestampToTimestamptz => Json.mkObj [("name", .str "timestampToTimestamptz")]
  | .timestamptzToTimestamp => Json.mkObj [("name", .str "timestamptzToTimestamp")]
  | .dateToTimestamptz => Json.mkObj [("name", .str "dateToTimestamptz")]
  | .timestamptzToDate => Json.mkObj [("name", .str "timestamptzToDate")]
  | .timestamptzToTime => Json.mkObj [("name", .str "timestamptzToTime")]
  | .timestamptzAddInterval => Json.mkObj [("name", .str "timestamptzAddInterval")]
  | .intervalAddTimestamptz => Json.mkObj [("name", .str "intervalAddTimestamptz")]
  | .timestamptzSubInterval => Json.mkObj [("name", .str "timestamptzSubInterval")]
  | .timestamptzSub => Json.mkObj [("name", .str "timestamptzSub")]
  | .extractTimestamptz p => Json.mkObj [("name", .str "extractTimestamptz"), ("part", encodeDatePart p)]

/-- Decode a `Postgres.Op` together with its argument and return types. -/
def decodeOp (j : Json) : DecodeM (Σ ts t, Op ts t) := do
  let name ← reqStr j "name"
  let only (extra : List String) : DecodeM Unit := onlyFields s!"op `{name}`" j ("name" :: extra)
  match name with
  | "pos" => only []; pure ⟨_, _, .pos⟩
  | "neg" => only []; pure ⟨_, _, .neg⟩
  | "add" => only []; pure ⟨_, _, .add⟩
  | "sub" => only []; pure ⟨_, _, .sub⟩
  | "mul" => only []; pure ⟨_, _, .mul⟩
  | "div" => only []; pure ⟨_, _, .div⟩
  | "mod" => only []; pure ⟨_, _, .mod⟩
  | "lt" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .lt u⟩
  | "le" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .le u⟩
  | "gt" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .gt u⟩
  | "ge" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .ge u⟩
  | "ne" => only ["ty"]; let u ← decodeTy (← reqField j "ty"); pure ⟨_, _, .ne u⟩
  | "concat" => only []; pure ⟨_, _, .concat⟩
  | "pos4" => only []; pure ⟨_, _, .pos4⟩
  | "neg4" => only []; pure ⟨_, _, .neg4⟩
  | "abs" => only []; pure ⟨_, _, .abs⟩
  | "abs4" => only []; pure ⟨_, _, .abs4⟩
  | "absR" => only []; pure ⟨_, _, .absR⟩
  | "absN" => only []; pure ⟨_, _, .absN⟩
  | "add4" => only []; pure ⟨_, _, .add4⟩
  | "sub4" => only []; pure ⟨_, _, .sub4⟩
  | "mul4" => only []; pure ⟨_, _, .mul4⟩
  | "div4" => only []; pure ⟨_, _, .div4⟩
  | "mod4" => only []; pure ⟨_, _, .mod4⟩
  | "posR" => only []; pure ⟨_, _, .posR⟩
  | "negR" => only []; pure ⟨_, _, .negR⟩
  | "addR" => only []; pure ⟨_, _, .addR⟩
  | "subR" => only []; pure ⟨_, _, .subR⟩
  | "mulR" => only []; pure ⟨_, _, .mulR⟩
  | "divR" => only []; pure ⟨_, _, .divR⟩
  | "int4ToInt" => only []; pure ⟨_, _, .int4ToInt⟩
  | "int4ToReal" => only []; pure ⟨_, _, .int4ToReal⟩
  | "intToReal" => only []; pure ⟨_, _, .intToReal⟩
  | "intToInt4" => only []; pure ⟨_, _, .intToInt4⟩
  | "realToInt4" => only []; pure ⟨_, _, .realToInt4⟩
  | "realToInt" => only []; pure ⟨_, _, .realToInt⟩
  | "bpcharToText" => only []; pure ⟨_, _, .bpcharToText⟩
  | "textToBpchar" => only []; pure ⟨_, _, .textToBpchar⟩
  | "padBpchar" =>
    only ["n"]
    let n ← reqNat j "n"
    if n ≤ 10485760 then pure ⟨_, _, .padBpchar n⟩
    else throw s!"padBpchar length {n} exceeds maximum 10485760"
  | "posN" => only []; pure ⟨_, _, .posN⟩
  | "negN" => only []; pure ⟨_, _, .negN⟩
  | "addN" => only []; pure ⟨_, _, .addN⟩
  | "subN" => only []; pure ⟨_, _, .subN⟩
  | "mulN" => only []; pure ⟨_, _, .mulN⟩
  | "divN" => only []; pure ⟨_, _, .divN⟩
  | "modN" => only []; pure ⟨_, _, .modN⟩
  | "int4ToNumeric" => only []; pure ⟨_, _, .int4ToNumeric⟩
  | "intToNumeric" => only []; pure ⟨_, _, .intToNumeric⟩
  | "numericToReal" => only []; pure ⟨_, _, .numericToReal⟩
  | "numericToInt4" => only []; pure ⟨_, _, .numericToInt4⟩
  | "numericToInt" => only []; pure ⟨_, _, .numericToInt⟩
  | "realToNumeric" => only []; pure ⟨_, _, .realToNumeric⟩
  | "castNumeric" =>
    only ["p", "s"]
    let p ← reqNat j "p"
    let s ← reqNat j "s"
    if 1 ≤ p && s ≤ p && p ≤ 1000 then pure ⟨_, _, .castNumeric p s⟩
    else throw s!"castNumeric precision/scale ({p}, {s}) is out of range"
  | "dateToTimestamp" => only []; pure ⟨_, _, .dateToTimestamp⟩
  | "timestampToDate" => only []; pure ⟨_, _, .timestampToDate⟩
  | "dateAddInterval" => only []; pure ⟨_, _, .dateAddInterval⟩
  | "dateSubInterval" => only []; pure ⟨_, _, .dateSubInterval⟩
  | "timestampAddInterval" => only []; pure ⟨_, _, .timestampAddInterval⟩
  | "timestampSubInterval" => only []; pure ⟨_, _, .timestampSubInterval⟩
  | "dateAddInt4" => only []; pure ⟨_, _, .dateAddInt4⟩
  | "dateSubInt4" => only []; pure ⟨_, _, .dateSubInt4⟩
  | "dateSubDate" => only []; pure ⟨_, _, .dateSubDate⟩
  | "negIntervalOp" => only []; pure ⟨_, _, .negIntervalOp⟩
  | "addInterval" => only []; pure ⟨_, _, .addInterval⟩
  | "subInterval" => only []; pure ⟨_, _, .subInterval⟩
  | "extractDate" => only ["part"]; pure ⟨_, _, .extractDate (← decodeDatePart (← reqField j "part"))⟩
  | "extractTimestamp" => only ["part"]; pure ⟨_, _, .extractTimestamp (← decodeDatePart (← reqField j "part"))⟩
  | "like" => only []; pure ⟨_, _, .like⟩
  | "likeBpchar" => only []; pure ⟨_, _, .likeBpchar⟩
  | "likeEscape" => only []; pure ⟨_, _, .likeEscape⟩
  | "likeBpcharEscape" => only []; pure ⟨_, _, .likeBpcharEscape⟩
  | "substringFrom" => only []; pure ⟨_, _, .substringFrom⟩
  | "substringFromFor" => only []; pure ⟨_, _, .substringFromFor⟩
  | "textToDate" => only []; pure ⟨_, _, .textToDate⟩
  | "roundN1" => only []; pure ⟨_, _, .roundN1⟩
  | "roundN2" => only []; pure ⟨_, _, .roundN2⟩
  | "roundR1" => only []; pure ⟨_, _, .roundR1⟩
  | "upper" => only []; pure ⟨_, _, .upper⟩
  | "lower" => only []; pure ⟨_, _, .lower⟩
  | "pos2" => only []; pure ⟨_, _, .pos2⟩
  | "neg2" => only []; pure ⟨_, _, .neg2⟩
  | "abs2" => only []; pure ⟨_, _, .abs2⟩
  | "add2" => only []; pure ⟨_, _, .add2⟩
  | "sub2" => only []; pure ⟨_, _, .sub2⟩
  | "mul2" => only []; pure ⟨_, _, .mul2⟩
  | "div2" => only []; pure ⟨_, _, .div2⟩
  | "mod2" => only []; pure ⟨_, _, .mod2⟩
  | "int2ToInt4" => only []; pure ⟨_, _, .int2ToInt4⟩
  | "int2ToInt" => only []; pure ⟨_, _, .int2ToInt⟩
  | "int2ToNumeric" => only []; pure ⟨_, _, .int2ToNumeric⟩
  | "int2ToReal" => only []; pure ⟨_, _, .int2ToReal⟩
  | "int4ToInt2" => only []; pure ⟨_, _, .int4ToInt2⟩
  | "intToInt2" => only []; pure ⟨_, _, .intToInt2⟩
  | "numericToInt2" => only []; pure ⟨_, _, .numericToInt2⟩
  | "realToInt2" => only []; pure ⟨_, _, .realToInt2⟩
  | "posF4" => only []; pure ⟨_, _, .posF4⟩
  | "negF4" => only []; pure ⟨_, _, .negF4⟩
  | "absF4" => only []; pure ⟨_, _, .absF4⟩
  | "addF4" => only []; pure ⟨_, _, .addF4⟩
  | "subF4" => only []; pure ⟨_, _, .subF4⟩
  | "mulF4" => only []; pure ⟨_, _, .mulF4⟩
  | "divF4" => only []; pure ⟨_, _, .divF4⟩
  | "int2ToFloat4" => only []; pure ⟨_, _, .int2ToFloat4⟩
  | "int4ToFloat4" => only []; pure ⟨_, _, .int4ToFloat4⟩
  | "intToFloat4" => only []; pure ⟨_, _, .intToFloat4⟩
  | "float4ToReal" => only []; pure ⟨_, _, .float4ToReal⟩
  | "float4ToNumeric" => only []; pure ⟨_, _, .float4ToNumeric⟩
  | "realToFloat4" => only []; pure ⟨_, _, .realToFloat4⟩
  | "numericToFloat4" => only []; pure ⟨_, _, .numericToFloat4⟩
  | "float4ToInt2" => only []; pure ⟨_, _, .float4ToInt2⟩
  | "float4ToInt4" => only []; pure ⟨_, _, .float4ToInt4⟩
  | "float4ToInt" => only []; pure ⟨_, _, .float4ToInt⟩
  | "timestampToTime" => only []; pure ⟨_, _, .timestampToTime⟩
  | "timeToInterval" => only []; pure ⟨_, _, .timeToInterval⟩
  | "intervalToTime" => only []; pure ⟨_, _, .intervalToTime⟩
  | "dateAddTime" => only []; pure ⟨_, _, .dateAddTime⟩
  | "timeAddDate" => only []; pure ⟨_, _, .timeAddDate⟩
  | "timeSubTime" => only []; pure ⟨_, _, .timeSubTime⟩
  | "timeAddInterval" => only []; pure ⟨_, _, .timeAddInterval⟩
  | "intervalAddTime" => only []; pure ⟨_, _, .intervalAddTime⟩
  | "timeSubInterval" => only []; pure ⟨_, _, .timeSubInterval⟩
  | "extractTime" => only ["part"]; pure ⟨_, _, .extractTime (← decodeDatePart (← reqField j "part"))⟩
  | "timestampToTimestamptz" => only []; pure ⟨_, _, .timestampToTimestamptz⟩
  | "timestamptzToTimestamp" => only []; pure ⟨_, _, .timestamptzToTimestamp⟩
  | "dateToTimestamptz" => only []; pure ⟨_, _, .dateToTimestamptz⟩
  | "timestamptzToDate" => only []; pure ⟨_, _, .timestamptzToDate⟩
  | "timestamptzToTime" => only []; pure ⟨_, _, .timestamptzToTime⟩
  | "timestamptzAddInterval" => only []; pure ⟨_, _, .timestamptzAddInterval⟩
  | "intervalAddTimestamptz" => only []; pure ⟨_, _, .intervalAddTimestamptz⟩
  | "timestamptzSubInterval" => only []; pure ⟨_, _, .timestamptzSubInterval⟩
  | "timestamptzSub" => only []; pure ⟨_, _, .timestamptzSub⟩
  | "extractTimestamptz" => only ["part"]; pure ⟨_, _, .extractTimestamptz (← decodeDatePart (← reqField j "part"))⟩
  | _ => throw s!"unknown Postgres op `{name}`"

/-- Encode a `Postgres.AggOp` to a canonical JSON object. -/
def encodeAggOp {args : List Ty} {ret : Ty} : AggOp args ret → Json
  | .countStar => Json.mkObj [("name", .str "countStar")]
  | .count t => Json.mkObj [("name", .str "count"), ("ty", encodeTy t)]
  | .sum2 => Json.mkObj [("name", .str "sum2")]
  | .sum4 => Json.mkObj [("name", .str "sum4")]
  | .sum8 => Json.mkObj [("name", .str "sum8")]
  | .sumF4 => Json.mkObj [("name", .str "sumF4")]
  | .sumR => Json.mkObj [("name", .str "sumR")]
  | .sumN => Json.mkObj [("name", .str "sumN")]
  | .avg2 => Json.mkObj [("name", .str "avg2")]
  | .avg4 => Json.mkObj [("name", .str "avg4")]
  | .avg8 => Json.mkObj [("name", .str "avg8")]
  | .avgF4 => Json.mkObj [("name", .str "avgF4")]
  | .avgR => Json.mkObj [("name", .str "avgR")]
  | .avgN => Json.mkObj [("name", .str "avgN")]
  | .min t => Json.mkObj [("name", .str "min"), ("ty", encodeTy t)]
  | .max t => Json.mkObj [("name", .str "max"), ("ty", encodeTy t)]
  | .stat2 k => Json.mkObj [("name", .str "stat2"), ("kind", encodeStatKind k)]
  | .stat4 k => Json.mkObj [("name", .str "stat4"), ("kind", encodeStatKind k)]
  | .stat8 k => Json.mkObj [("name", .str "stat8"), ("kind", encodeStatKind k)]
  | .statN k => Json.mkObj [("name", .str "statN"), ("kind", encodeStatKind k)]
  | .statF4 k => Json.mkObj [("name", .str "statF4"), ("kind", encodeStatKind k)]
  | .statR k => Json.mkObj [("name", .str "statR"), ("kind", encodeStatKind k)]

/-- Decode a `Postgres.AggOp` together with its argument and return types. -/
def decodeAggOp (j : Json) : DecodeM (Σ args ret, AggOp args ret) := do
  let name ← reqStr j "name"
  let only (extra : List String) : DecodeM Unit := onlyFields s!"aggOp `{name}`" j ("name" :: extra)
  match name with
  | "countStar" => only []; pure ⟨_, _, .countStar⟩
  | "count" => only ["ty"]; pure ⟨_, _, .count (← decodeTy (← reqField j "ty"))⟩
  | "sum2" => only []; pure ⟨_, _, .sum2⟩
  | "sum4" => only []; pure ⟨_, _, .sum4⟩
  | "sum8" => only []; pure ⟨_, _, .sum8⟩
  | "sumF4" => only []; pure ⟨_, _, .sumF4⟩
  | "sumR" => only []; pure ⟨_, _, .sumR⟩
  | "sumN" => only []; pure ⟨_, _, .sumN⟩
  | "avg2" => only []; pure ⟨_, _, .avg2⟩
  | "avg4" => only []; pure ⟨_, _, .avg4⟩
  | "avg8" => only []; pure ⟨_, _, .avg8⟩
  | "avgF4" => only []; pure ⟨_, _, .avgF4⟩
  | "avgR" => only []; pure ⟨_, _, .avgR⟩
  | "avgN" => only []; pure ⟨_, _, .avgN⟩
  | "min" => only ["ty"]; pure ⟨_, _, .min (← decodeTy (← reqField j "ty"))⟩
  | "max" => only ["ty"]; pure ⟨_, _, .max (← decodeTy (← reqField j "ty"))⟩
  | "stat2" => only ["kind"]; pure ⟨_, _, .stat2 (← decodeStatKind (← reqField j "kind"))⟩
  | "stat4" => only ["kind"]; pure ⟨_, _, .stat4 (← decodeStatKind (← reqField j "kind"))⟩
  | "stat8" => only ["kind"]; pure ⟨_, _, .stat8 (← decodeStatKind (← reqField j "kind"))⟩
  | "statN" => only ["kind"]; pure ⟨_, _, .statN (← decodeStatKind (← reqField j "kind"))⟩
  | "statF4" => only ["kind"]; pure ⟨_, _, .statF4 (← decodeStatKind (← reqField j "kind"))⟩
  | "statR" => only ["kind"]; pure ⟨_, _, .statR (← decodeStatKind (← reqField j "kind"))⟩
  | _ => throw s!"unknown Postgres aggOp `{name}`"

end PostgresCodec

/-- Bidirectional JSON `DialectCodec` for the `Postgres` dialect. -/
def postgresCodec : DialectCodec Postgres where
  name := "postgres"
  defaultEnv := {}
  encodeTy := PostgresCodec.encodeTy
  decodeTy := PostgresCodec.decodeTy
  encodeVal := PostgresCodec.encodeVal
  decodeVal := PostgresCodec.decodeVal
  encodeOp := PostgresCodec.encodeOp
  decodeOp := PostgresCodec.decodeOp
  encodeAggOp := PostgresCodec.encodeAggOp
  decodeAggOp := PostgresCodec.decodeAggOp

end Sqlemma.Api
