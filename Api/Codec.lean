import Lean.Data.Json
import Sqlemma.Catalog
import Sqlemma.Dialects.Postgres

/-!
# Bidirectional typed IR JSON codec (`Postgres`)

Lossless, strict JSON encoder and decoder for the `Postgres` typed IR,
constraints, guarantees, rule groups, and paths (`SPEC.md` §11, §12 M7.2).

* **Strict decoding:** every JSON object rejects unknown fields (`onlyFields`),
  types and operators are explicit (no implicit casting or overload resolution),
  and dependent indices (schemas, contexts, argument types) are checked strictly.
* **Lossless round-trip:** every `Plan Postgres Γ s` encoded to JSON decodes
  back to the exact same `⟨s, p⟩` under `DecidableEq`, including IEEE-754 bit
  patterns (`float4`, `real`), `numeric` scale, `bpchar` padding, `interval`
  components, and `opaqueOp`/`opaquePlan` metadata and flags.
* **Total recursion:** decoders take explicit `fuel : Nat` (the caller passes
  the input length), importing no Mathlib and using no `partial` or panicking
  accessors.
-/

namespace Sqlemma.Api

open Lean (Json)
open Sqlemma.Postgres

/-! ## Strict decoding helpers -/

/-- Decoding monad: `Except String` with descriptive error messages. -/
abbrev DecodeM := Except String

/-- Require an object with exactly one key, returning `(key, value)`. -/
def decodeSingle (j : Json) : DecodeM (String × Json) := do
  match (← j.getObj?).toList with
  | [kv] => pure kv
  | _ => throw "expected a JSON object with exactly one key"

/-- Reject any field in object `j` not listed in `keys`. -/
def onlyFields (what : String) (j : Json) (keys : List String) : DecodeM Unit := do
  match (← j.getObj?).toList.find? fun (k, _) => !keys.contains k with
  | some (k, _) => throw s!"unknown field `{k}` in {what}"
  | none => pure ()

/-- Required field of a JSON object. -/
def reqField (j : Json) (k : String) : DecodeM Json := j.getObjVal? k

/-- Required string field of a JSON object. -/
def reqStr (j : Json) (k : String) : DecodeM String := do (← reqField j k).getStr?

/-- Required natural-number field of a JSON object. -/
def reqNat (j : Json) (k : String) : DecodeM Nat := do (← reqField j k).getNat?

/-- Required integer field of a JSON object. -/
def reqInt (j : Json) (k : String) : DecodeM Int := do (← reqField j k).getInt?

/-- Required Boolean field of a JSON object. -/
def reqBool (j : Json) (k : String) : DecodeM Bool := do (← reqField j k).getBool?

/-- Elements of a JSON array as a `List`. -/
def reqElems (j : Json) : DecodeM (List Json) := do pure (← j.getArr?).toList

/-- JSON array of natural numbers. -/
def reqNats (j : Json) : DecodeM (List Nat) := do (← reqElems j).mapM (·.getNat?)

/-- Optional natural-number field (`null` → `none`, nat → `some n`). -/
def reqOptNat (j : Json) (k : String) : DecodeM (Option Nat) := do
  match ← reqField j k with
  | .null => pure none
  | v => some <$> v.getNat?

/-! ## Types, schemas, contexts, and indices -/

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

/-- Encode a `Schema Postgres` as a JSON array of type names. -/
def encodeSchema (s : Schema Postgres) : Json :=
  .arr (s.map encodeTy).toArray

/-- Decode a `Schema Postgres` from a JSON array of type names. -/
def decodeSchema (j : Json) : DecodeM (Schema Postgres) := do
  (← reqElems j).mapM decodeTy

/-- Convert a `Col s t` to its 0-based column index. -/
def colToNat : {s : Schema Postgres} → {t : Ty} → Col s t → Nat
  | _, _, .here => 0
  | _, _, .there c => colToNat c + 1

/-- Convert a `Cols s ts` to a list of 0-based column indices. -/
def colsToNats {s : Schema Postgres} : {ts : Schema Postgres} → Cols s ts → List Nat
  | _, .nil => []
  | _, .cons c cs => colToNat c :: colsToNats cs

/-- Decode a 0-based column index in schema `s`. -/
def colOfNat : (s : Schema Postgres) → Nat → DecodeM (Σ t, Col s t)
  | [], n => throw s!"column index {n} out of range"
  | t :: _, 0 => pure ⟨t, .here⟩
  | _ :: s, n + 1 => do
    let ⟨t, c⟩ ← colOfNat s n
    pure ⟨t, .there c⟩

/-- Decode a 0-based column index in schema `s`, checking it has expected type `t`. -/
def colOfNatTyped (s : Schema Postgres) (t : Ty) (n : Nat) : DecodeM (Col s t) := do
  let ⟨u, c⟩ ← colOfNat s n
  match Postgres.tyDecEq u t with
  | isTrue h => pure (h ▸ c)
  | isFalse _ => throw s!"column {n} has type `{encodeTy u}`, expected `{encodeTy t}`"

/-- Decode a list of 0-based column indices in schema `s`. -/
def colsOfNats (s : Schema Postgres) : List Nat → DecodeM (Σ ts, Cols s ts)
  | [] => pure ⟨[], .nil⟩
  | n :: ns => do
    let ⟨t, c⟩ ← colOfNat s n
    let ⟨ts, cs⟩ ← colsOfNats s ns
    pure ⟨t :: ts, .cons c cs⟩

/-- Decode a list of 0-based column indices in schema `s`, checking exact target schema `ts`. -/
def colsOfNatsTyped (s : Schema Postgres) (ts : Schema Postgres) (ns : List Nat) :
    DecodeM (Cols s ts) := do
  let ⟨us, cs⟩ ← colsOfNats s ns
  if h : us = ts then pure (h ▸ cs)
  else throw s!"column list has schema {encodeSchema us}, expected {encodeSchema ts}"

/-- Convert a `Var Γ t` to `(depth, colIdx)` where `depth` counts all bindings in `Γ`. -/
def varToDepthCol : {Γ : Ctx Postgres} → {t : Ty} → Var Γ t → Nat × Nat
  | _, _, .here c => (0, colToNat c)
  | _, _, .there v =>
    let (d, i) := varToDepthCol v
    (d + 1, i)

/-- Decode `(depth, colIdx)` into a typed `Var Γ t`. -/
def varOfDepthCol : (Γ : Ctx Postgres) → Nat → Nat → DecodeM (Σ t, Var Γ t)
  | [], d, _ => throw s!"variable depth {d} out of range"
  | .row s :: _, 0, i => do
    let ⟨t, c⟩ ← colOfNat s i
    pure ⟨t, .here c⟩
  | .rel _ :: _, 0, _ => throw "variable depth 0 points to a relation binding, not a row"
  | _ :: Γ, d + 1, i => do
    let ⟨t, v⟩ ← varOfDepthCol Γ d i
    pure ⟨t, .there v⟩

/-- Convert a `RelVar Γ s` to its 0-based binding depth. -/
def relVarToNat : {Γ : Ctx Postgres} → {s : Schema Postgres} → RelVar Γ s → Nat
  | _, _, .here => 0
  | _, _, .there v => relVarToNat v + 1

/-- Decode a 0-based binding depth into a typed `RelVar Γ s`. -/
def relVarOfNat : (Γ : Ctx Postgres) → Nat → DecodeM (Σ s, RelVar Γ s)
  | [], d => throw s!"relation variable depth {d} out of range"
  | .rel s :: _, 0 => pure ⟨s, .here⟩
  | .row _ :: _, 0 => throw "relation variable depth 0 points to a row binding, not a relation"
  | _ :: Γ, d + 1 => do
    let ⟨s, v⟩ ← relVarOfNat Γ d
    pure ⟨s, .there v⟩

/-! ## Values -/

/-- Encode a non-null `Postgres.Val t` losslessly to JSON. -/
def encodeVal : (t : Ty) → Val t → Json
  | .int, (v : Int64) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .int2, (v : Int16) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .int4, (v : Int32) => .num (Lean.JsonNumber.fromInt v.toInt)
  | .text, (v : String) => .str v
  | .bpchar, (v : String) => .str v
  | .bool, (v : Bool) => .bool v
  | .float4, (v : Float32) => .num (Lean.JsonNumber.fromInt (Int.ofNat v.toBits.toNat))
  | .real, (v : Float) => .num (Lean.JsonNumber.fromInt (Int.ofNat v.toBits.toNat))
  | .numeric, .finite coeff scale =>
    Json.mkObj [("coeff", .num (Lean.JsonNumber.fromInt coeff)),
                ("scale", .num (Lean.JsonNumber.fromInt (Int.ofNat scale)))]
  | .numeric, .posInf => .str "Infinity"
  | .numeric, .negInf => .str "-Infinity"
  | .numeric, .nan => .str "NaN"
  | .date, (v : Int) => .num (Lean.JsonNumber.fromInt v)
  | .time, (v : Int) => .num (Lean.JsonNumber.fromInt v)
  | .timestamp, (v : Int) => .num (Lean.JsonNumber.fromInt v)
  | .timestamptz, (v : Int) => .num (Lean.JsonNumber.fromInt v)
  | .interval, (v : Interval) =>
    Json.mkObj [("months", .num (Lean.JsonNumber.fromInt v.months)),
                ("days", .num (Lean.JsonNumber.fromInt v.days)),
                ("usec", .num (Lean.JsonNumber.fromInt v.usec))]

/-- Decode a non-null `Postgres.Val t` from JSON. -/
def decodeVal : (t : Ty) → Json → DecodeM (Val t)
  | .int, j => do
    let n ← j.getInt?
    if Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
    else throw s!"int64 value {n} out of range"
  | .int2, j => do
    let n ← j.getInt?
    if Int16.minValue.toInt ≤ n && n ≤ Int16.maxValue.toInt then pure (Int16.ofInt n)
    else throw s!"int2 value {n} out of range"
  | .int4, j => do
    let n ← j.getInt?
    if Int32.minValue.toInt ≤ n && n ≤ Int32.maxValue.toInt then pure (Int32.ofInt n)
    else throw s!"int4 value {n} out of range"
  | .text, j => j.getStr?
  | .bpchar, j => j.getStr?
  | .bool, j => j.getBool?
  | .float4, j => do
    let n ← j.getNat?
    if n < UInt32.size then pure (Float32.ofBits (UInt32.ofNat n))
    else throw s!"float4 bit pattern {n} out of 32-bit range"
  | .real, j => do
    let n ← j.getNat?
    if n < UInt64.size then pure (Float.ofBits (UInt64.ofNat n))
    else throw s!"real bit pattern {n} out of 64-bit range"
  | .numeric, j =>
    match j with
    | .str "Infinity" => pure .posInf
    | .str "-Infinity" => pure .negInf
    | .str "NaN" => pure .nan
    | .str s => throw s!"unknown numeric special value `{s}`"
    | .obj _ => do
      onlyFields "a numeric value" j ["coeff", "scale"]
      pure (.finite (← reqInt j "coeff") (← reqNat j "scale"))
    | _ => throw "expected a numeric object or special string"
  | .date, j => j.getInt?
  | .time, j => j.getInt?
  | .timestamp, j => j.getInt?
  | .timestamptz, j => j.getInt?
  | .interval, j => do
    onlyFields "an interval value" j ["months", "days", "usec"]
    pure { months := ← reqInt j "months", days := ← reqInt j "days", usec := ← reqInt j "usec" }

/-- Encode a possibly-`NULL` `Option (Val t)`. -/
def encodeOptVal (t : Ty) : Option (Val t) → Json
  | none => .null
  | some v => encodeVal t v

/-- Decode a possibly-`NULL` `Option (Val t)`. -/
def decodeOptVal (t : Ty) : Json → DecodeM (Option (Val t))
  | .null => pure none
  | j => some <$> decodeVal t j

/-! ## Enumerations (`DatePart`, `StatKind`, `Guarantee`, `RuleGroup`, `Step`, etc.) -/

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

/-- Encode a `Guarantee`. -/
def encodeGuarantee : Guarantee → Json
  | .equiv => .str "equiv"
  | .refines => .str "refines"
  | .refinesRemoveErr => .str "refinesRemoveErr"

/-- Decode a `Guarantee`. -/
def decodeGuarantee (j : Json) : DecodeM Guarantee := do
  match ← j.getStr? with
  | "equiv" => pure .equiv
  | "refines" => pure .refines
  | "refinesRemoveErr" => pure .refinesRemoveErr
  | s => throw s!"unknown guarantee `{s}`"

/-- Encode a `RuleGroup`. -/
def encodeRuleGroup : RuleGroup → Json
  | .alwaysWin => .str "alwaysWin"
  | .joinReorder => .str "joinReorder"
  | .filterPlacement => .str "filterPlacement"
  | .decorrelate => .str "decorrelate"
  | .outerToInner => .str "outerToInner"
  | .setOp => .str "setOp"
  | .aggregate => .str "aggregate"
  | .limit => .str "limit"

/-- Decode a `RuleGroup`. -/
def decodeRuleGroup (j : Json) : DecodeM RuleGroup := do
  match ← j.getStr? with
  | "alwaysWin" => pure .alwaysWin
  | "joinReorder" => pure .joinReorder
  | "filterPlacement" => pure .filterPlacement
  | "decorrelate" => pure .decorrelate
  | "outerToInner" => pure .outerToInner
  | "setOp" => pure .setOp
  | "aggregate" => pure .aggregate
  | "limit" => pure .limit
  | s => throw s!"unknown rule group `{s}`"

/-- Encode a `Step`. -/
def encodeStep : Step → Json
  | .input => .str "input"
  | .left => .str "left"
  | .right => .str "right"
  | .bound => .str "bound"
  | .step => .str "step"
  | .body => .str "body"
  | .child idx => Json.mkObj [("child", .num (Lean.JsonNumber.fromInt (Int.ofNat idx)))]

/-- Decode a `Step`. -/
def decodeStep : Json → DecodeM Step
  | .str "input" => pure .input
  | .str "left" => pure .left
  | .str "right" => pure .right
  | .str "bound" => pure .bound
  | .str "step" => pure .step
  | .str "body" => pure .body
  | .str s => throw s!"unknown path step `{s}`"
  | j@(.obj _) => do
    onlyFields "a child path step" j ["child"]
    pure (.child (← reqNat j "child"))
  | _ => throw "expected a path step string or `{\"child\": N}`"

/-- Encode a `Path`. -/
def encodePath (p : Path) : Json :=
  .arr (p.map encodeStep).toArray

/-- Decode a `Path`. -/
def decodePath (j : Json) : DecodeM Path := do
  (← reqElems j).mapM decodeStep

/-- Encode a `JoinKind`. -/
def encodeJoinKind : JoinKind → Json
  | .inner => .str "inner"
  | .left => .str "left"
  | .full => .str "full"
  | .semi => .str "semi"
  | .anti => .str "anti"
  | .antiNA => .str "antiNA"
  | .mark => .str "mark"
  | .mark2 => .str "mark2"
  | .single => .str "single"

/-- Decode a `JoinKind`. -/
def decodeJoinKind (j : Json) : DecodeM JoinKind := do
  match ← j.getStr? with
  | "inner" => pure .inner
  | "left" => pure .left
  | "full" => pure .full
  | "semi" => pure .semi
  | "anti" => pure .anti
  | "antiNA" => pure .antiNA
  | "mark" => pure .mark
  | "mark2" => pure .mark2
  | "single" => pure .single
  | s => throw s!"unknown join kind `{s}`"

/-- Encode a `DepKind`. -/
def encodeDepKind : DepKind → Json
  | .inner => .str "inner"
  | .left => .str "left"
  | .semi => .str "semi"
  | .anti => .str "anti"
  | .antiNA => .str "antiNA"
  | .mark => .str "mark"
  | .mark2 => .str "mark2"
  | .single => .str "single"

/-- Decode a `DepKind`. -/
def decodeDepKind (j : Json) : DecodeM DepKind := do
  match ← j.getStr? with
  | "inner" => pure .inner
  | "left" => pure .left
  | "semi" => pure .semi
  | "anti" => pure .anti
  | "antiNA" => pure .antiNA
  | "mark" => pure .mark
  | "mark2" => pure .mark2
  | "single" => pure .single
  | s => throw s!"unknown depJoin kind `{s}`"

/-- Encode a `SetOp`. -/
def encodeSetOp : SetOp → Json
  | .union => .str "union"
  | .intersect => .str "intersect"
  | .except => .str "except"

/-- Decode a `SetOp`. -/
def decodeSetOp (j : Json) : DecodeM SetOp := do
  match ← j.getStr? with
  | "union" => pure .union
  | "intersect" => pure .intersect
  | "except" => pure .except
  | s => throw s!"unknown setOp `{s}`"

/-- Encode a `ScalarMode`. -/
def encodeScalarMode : ScalarMode → Json
  | .errorOnMany => .str "errorOnMany"
  | .anyRow => .str "anyRow"

/-- Decode a `ScalarMode`. -/
def decodeScalarMode (j : Json) : DecodeM ScalarMode := do
  match ← j.getStr? with
  | "errorOnMany" => pure .errorOnMany
  | "anyRow" => pure .anyRow
  | s => throw s!"unknown scalar mode `{s}`"

/-- Encode a `Quant`. -/
def encodeQuant : Quant → Json
  | .any => .str "any"
  | .all => .str "all"

/-- Decode a `Quant`. -/
def decodeQuant (j : Json) : DecodeM Quant := do
  match ← j.getStr? with
  | "any" => pure .any
  | "all" => pure .all
  | s => throw s!"unknown quantifier `{s}`"

/-! ## Scalar and aggregate operators -/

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
  | .padBpchar n => Json.mkObj [("name", .str "padBpchar"), ("n", .num (Lean.JsonNumber.fromInt (Int.ofNat n)))]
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
                ("p", .num (Lean.JsonNumber.fromInt (Int.ofNat p))),
                ("s", .num (Lean.JsonNumber.fromInt (Int.ofNat s)))]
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
  | "padBpchar" => only ["n"]; pure ⟨_, _, .padBpchar (← reqNat j "n")⟩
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
  | "castNumeric" => only ["p", "s"]; pure ⟨_, _, .castNumeric (← reqNat j "p") (← reqNat j "s")⟩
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

/-! ## Tables, constraints, sort keys, aggregates, windows, and opaque descriptors -/

/-- Encode a `Table Postgres`. -/
def encodeTable (t : Table Postgres) : Json :=
  Json.mkObj [("name", .str t.name), ("schema", encodeSchema t.schema)]

/-- Decode a `Table Postgres`. -/
def decodeTable (j : Json) : DecodeM (Table Postgres) := do
  onlyFields "a table" j ["name", "schema"]
  pure { name := ← reqStr j "name", schema := ← decodeSchema (← reqField j "schema") }

/-- Encode a `Constraint Postgres`. -/
def encodeConstraint : Constraint Postgres → Json
  | .notNull t col =>
    Json.mkObj [("notNull", Json.mkObj [
      ("table", encodeTable t),
      ("col", .num (Lean.JsonNumber.fromInt (Int.ofNat (colToNat col))))])]
  | .unique t cols nnd =>
    Json.mkObj [("unique", Json.mkObj [
      ("table", encodeTable t),
      ("cols", .arr ((colsToNats cols).map fun n => .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray),
      ("nullsNotDistinct", .bool nnd)])]
  | .primaryKey t cols =>
    Json.mkObj [("primaryKey", Json.mkObj [
      ("table", encodeTable t),
      ("cols", .arr ((colsToNats cols).map fun n => .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray)])]
  | .foreignKey child parent childCols parentCols =>
    Json.mkObj [("foreignKey", Json.mkObj [
      ("child", encodeTable child),
      ("parent", encodeTable parent),
      ("childCols", .arr ((colsToNats childCols).map fun n => .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray),
      ("parentCols", .arr ((colsToNats parentCols).map fun n => .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray)])]

/-- Decode a `Constraint Postgres`. -/
def decodeConstraint (j : Json) : DecodeM (Constraint Postgres) := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "notNull" =>
    onlyFields "a `notNull` constraint" body ["table", "col"]
    let t ← decodeTable (← reqField body "table")
    let ⟨_, col⟩ ← colOfNat t.schema (← reqNat body "col")
    pure (.notNull t col)
  | "unique" =>
    onlyFields "a `unique` constraint" body ["table", "cols", "nullsNotDistinct"]
    let t ← decodeTable (← reqField body "table")
    let ⟨_, cols⟩ ← colsOfNats t.schema (← reqNats (← reqField body "cols"))
    let nnd ← reqBool body "nullsNotDistinct"
    pure (.unique t cols nnd)
  | "primaryKey" =>
    onlyFields "a `primaryKey` constraint" body ["table", "cols"]
    let t ← decodeTable (← reqField body "table")
    let ⟨_, cols⟩ ← colsOfNats t.schema (← reqNats (← reqField body "cols"))
    pure (.primaryKey t cols)
  | "foreignKey" =>
    onlyFields "a `foreignKey` constraint" body ["child", "parent", "childCols", "parentCols"]
    let child ← decodeTable (← reqField body "child")
    let parent ← decodeTable (← reqField body "parent")
    let ⟨ks, cCols⟩ ← colsOfNats child.schema (← reqNats (← reqField body "childCols"))
    let pCols ← colsOfNatsTyped parent.schema ks (← reqNats (← reqField body "parentCols"))
    pure (.foreignKey child parent cCols pCols)
  | _ => throw s!"unknown constraint kind `{tag}`"

/-- Encode a `SortKey s`. -/
def encodeSortKey {s : Schema Postgres} (k : SortKey s) : Json :=
  Json.mkObj [
    ("col", .num (Lean.JsonNumber.fromInt (Int.ofNat (colToNat k.col)))),
    ("desc", .bool k.desc),
    ("nullsFirst", .bool k.nullsFirst)]

/-- Decode a `SortKey s`. -/
def decodeSortKey (s : Schema Postgres) (j : Json) : DecodeM (SortKey s) := do
  onlyFields "a sort key" j ["col", "desc", "nullsFirst"]
  let ⟨ty, col⟩ ← colOfNat s (← reqNat j "col")
  pure { ty, col, desc := ← reqBool j "desc", nullsFirst := ← reqBool j "nullsFirst" }

/-- Encode a `Group s ks`. -/
def encodeGroup {s ks : Schema Postgres} : Group s ks → Json
  | .scalar => Json.mkObj [("scalar", .null)]
  | .keys cols =>
    Json.mkObj [("keys", .arr ((colsToNats cols).map fun n =>
      .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray)]

/-- Decode a `Group s ks`. -/
def decodeGroup (s : Schema Postgres) (j : Json) : DecodeM (Σ ks, Group s ks) := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "scalar" =>
    match body with
    | .null => pure ⟨[], .scalar⟩
    | _ => throw "expected `null` for `scalar` group"
  | "keys" =>
    let ⟨ks, cols⟩ ← colsOfNats s (← reqNats body)
    pure ⟨ks, .keys cols⟩
  | _ => throw s!"unknown group kind `{tag}`"

/-- Encode an `AggCall Postgres s r`. -/
def encodeAggCall {s : Schema Postgres} {r : Ty} (c : AggCall Postgres s r) : Json :=
  Json.mkObj [
    ("op", encodeAggOp c.op),
    ("args", .arr ((colsToNats c.argCols).map fun n =>
      .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray),
    ("distinct", .bool c.distinct),
    ("filter", match c.filter with
      | none => .null
      | some col => .num (Lean.JsonNumber.fromInt (Int.ofNat (colToNat col)))),
    ("order", .arr (c.order.map encodeSortKey).toArray)]

/-- Decode an `AggCall Postgres s r`. -/
def decodeAggCall (s : Schema Postgres) (j : Json) : DecodeM (Σ r, AggCall Postgres s r) := do
  onlyFields "an aggregate call" j ["op", "args", "distinct", "filter", "order"]
  let ⟨args, ret, op⟩ ← decodeAggOp (← reqField j "op")
  let argCols ← colsOfNatsTyped s args (← reqNats (← reqField j "args"))
  let distinct ← reqBool j "distinct"
  let filter ← match ← reqOptNat j "filter" with
    | none => pure none
    | some n => some <$> colOfNatTyped s .bool n
  let order ← (← reqElems (← reqField j "order")).mapM (decodeSortKey s)
  pure ⟨ret, { args, op, argCols, distinct, filter, order }⟩

/-- Encode an `AggCalls Postgres s as`. -/
def encodeAggCalls {s : Schema Postgres} : {as : Schema Postgres} → AggCalls Postgres s as → List Json
  | _, .nil => []
  | _, .cons c cs => encodeAggCall c :: encodeAggCalls cs

/-- Decode an `AggCalls Postgres s as` from a list of JSON elements. -/
def decodeAggCalls (s : Schema Postgres) : List Json → DecodeM (Σ as, AggCalls Postgres s as)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨r, c⟩ ← decodeAggCall s j
    let ⟨rs, cs⟩ ← decodeAggCalls s js
    pure ⟨r :: rs, .cons c cs⟩

/-- Encode a `FrameBound`. -/
def encodeFrameBound : FrameBound → Json
  | .unboundedPreceding => .str "unboundedPreceding"
  | .preceding n => Json.mkObj [("preceding", .num (Lean.JsonNumber.fromInt (Int.ofNat n)))]
  | .currentRow => .str "currentRow"
  | .following n => Json.mkObj [("following", .num (Lean.JsonNumber.fromInt (Int.ofNat n)))]
  | .unboundedFollowing => .str "unboundedFollowing"

/-- Decode a `FrameBound`. -/
def decodeFrameBound : Json → DecodeM FrameBound
  | .str "unboundedPreceding" => pure .unboundedPreceding
  | .str "currentRow" => pure .currentRow
  | .str "unboundedFollowing" => pure .unboundedFollowing
  | .str s => throw s!"unknown frame bound `{s}`"
  | j@(.obj _) => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "preceding" => pure (.preceding (← body.getNat?))
    | "following" => pure (.following (← body.getNat?))
    | _ => throw s!"unknown frame bound `{tag}`"
  | _ => throw "expected a frame bound string or object"

/-- Encode a `RangeBound`. -/
def encodeRangeBound : RangeBound → Json
  | .unboundedPreceding => .str "unboundedPreceding"
  | .currentRow => .str "currentRow"
  | .unboundedFollowing => .str "unboundedFollowing"

/-- Decode a `RangeBound`. -/
def decodeRangeBound (j : Json) : DecodeM RangeBound := do
  match ← j.getStr? with
  | "unboundedPreceding" => pure .unboundedPreceding
  | "currentRow" => pure .currentRow
  | "unboundedFollowing" => pure .unboundedFollowing
  | s => throw s!"unknown range bound `{s}`"

/-- Encode a `WinFrame`. -/
def encodeWinFrame : WinFrame → Json
  | .rows sb eb => Json.mkObj [("rows", Json.mkObj [("start", encodeFrameBound sb), ("end", encodeFrameBound eb)])]
  | .range sb eb => Json.mkObj [("range", Json.mkObj [("start", encodeRangeBound sb), ("end", encodeRangeBound eb)])]

/-- Decode a `WinFrame`. -/
def decodeWinFrame (j : Json) : DecodeM WinFrame := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "rows" =>
    onlyFields "a `rows` window frame" body ["start", "end"]
    pure (.rows (← decodeFrameBound (← reqField body "start")) (← decodeFrameBound (← reqField body "end")))
  | "range" =>
    onlyFields "a `range` window frame" body ["start", "end"]
    pure (.range (← decodeRangeBound (← reqField body "start")) (← decodeRangeBound (← reqField body "end")))
  | _ => throw s!"unknown window frame kind `{tag}`"

/-- Encode a `WinFn Postgres s ret`. -/
def encodeWinFn {s : Schema Postgres} {ret : Ty} : WinFn Postgres s ret → Json
  | .rowNumber => .str "rowNumber"
  | .rank => .str "rank"
  | .denseRank => .str "denseRank"
  | .agg op argCols flt =>
    Json.mkObj [("agg", Json.mkObj [
      ("op", encodeAggOp op),
      ("args", .arr ((colsToNats argCols).map fun n =>
        .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray),
      ("filter", match flt with
        | none => .null
        | some col => .num (Lean.JsonNumber.fromInt (Int.ofNat (colToNat col))))])]

/-- Decode a `WinFn Postgres s ret`. -/
def decodeWinFn (s : Schema Postgres) : Json → DecodeM (Σ ret, WinFn Postgres s ret)
  | .str "rowNumber" => pure ⟨Postgres.rankTy, .rowNumber⟩
  | .str "rank" => pure ⟨Postgres.rankTy, .rank⟩
  | .str "denseRank" => pure ⟨Postgres.rankTy, .denseRank⟩
  | .str k => throw s!"unknown window function `{k}`"
  | j@(.obj _) => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "agg" =>
      onlyFields "a window aggregate" body ["op", "args", "filter"]
      let ⟨args, ret, op⟩ ← decodeAggOp (← reqField body "op")
      let argCols ← colsOfNatsTyped s args (← reqNats (← reqField body "args"))
      let flt ← match ← reqOptNat body "filter" with
        | none => pure none
        | some n => some <$> colOfNatTyped s .bool n
      pure ⟨ret, .agg op argCols flt⟩
    | _ => throw s!"unknown window function `{tag}`"
  | _ => throw "expected a window function string or object"

/-- Encode a `WinCall Postgres s ret`. -/
def encodeWinCall {s : Schema Postgres} {ret : Ty} (c : WinCall Postgres s ret) : Json :=
  Json.mkObj [
    ("fn", encodeWinFn c.fn),
    ("partitionBy", .arr ((colsToNats c.partitionBy).map fun n =>
      .num (Lean.JsonNumber.fromInt (Int.ofNat n))).toArray),
    ("orderBy", .arr (c.orderBy.map encodeSortKey).toArray),
    ("frame", encodeWinFrame c.frame)]

/-- Decode a `WinCall Postgres s ret`. -/
def decodeWinCall (s : Schema Postgres) (j : Json) : DecodeM (Σ ret, WinCall Postgres s ret) := do
  onlyFields "a window call" j ["fn", "partitionBy", "orderBy", "frame"]
  let ⟨ret, fn⟩ ← decodeWinFn s (← reqField j "fn")
  let ⟨partSchema, partitionBy⟩ ← colsOfNats s (← reqNats (← reqField j "partitionBy"))
  let orderBy ← (← reqElems (← reqField j "orderBy")).mapM (decodeSortKey s)
  let frame ← decodeWinFrame (← reqField j "frame")
  pure ⟨ret, { fn, partSchema, partitionBy, orderBy, frame }⟩

/-- Encode a `WinCalls Postgres s ws`. -/
def encodeWinCalls {s : Schema Postgres} : {ws : Schema Postgres} → WinCalls Postgres s ws → List Json
  | _, .nil => []
  | _, .cons c cs => encodeWinCall c :: encodeWinCalls cs

/-- Decode a `WinCalls Postgres s ws`. -/
def decodeWinCalls (s : Schema Postgres) : List Json → DecodeM (Σ ws, WinCalls Postgres s ws)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨t, c⟩ ← decodeWinCall s j
    let ⟨ts, cs⟩ ← decodeWinCalls s js
    pure ⟨t :: ts, .cons c cs⟩

/-- Encode an `OpaqueOp Postgres args ret`. -/
def encodeOpaqueOp {args : Schema Postgres} {ret : Ty} (op : OpaqueOp Postgres args ret) : Json :=
  Json.mkObj [
    ("name", .str op.name),
    ("payload", .str op.payload),
    ("args", encodeSchema args),
    ("ret", encodeTy ret),
    ("errorFree", .bool op.errorFree),
    ("strict", .bool op.strict),
    ("deterministic", .bool op.deterministic)]

/-- Decode an `OpaqueOp Postgres args ret`. -/
def decodeOpaqueOp (j : Json) : DecodeM (Σ args ret, OpaqueOp Postgres args ret) := do
  onlyFields "an opaqueOp descriptor" j
    ["name", "payload", "args", "ret", "errorFree", "strict", "deterministic"]
  let name ← reqStr j "name"
  let payload ← reqStr j "payload"
  let args ← decodeSchema (← reqField j "args")
  let ret ← decodeTy (← reqField j "ret")
  let errorFree ← reqBool j "errorFree"
  let strict ← reqBool j "strict"
  let deterministic ← reqBool j "deterministic"
  pure ⟨args, ret, { name, payload, errorFree, strict, deterministic }⟩

/-- Encode an `OpaquePlan Postgres ins out`. -/
def encodeOpaquePlan {ins : List (Schema Postgres)} {out : Schema Postgres}
    (op : OpaquePlan Postgres ins out) : Json :=
  Json.mkObj [
    ("name", .str op.name),
    ("payload", .str op.payload),
    ("ins", .arr (ins.map encodeSchema).toArray),
    ("out", encodeSchema out),
    ("errorFree", .bool op.errorFree),
    ("deterministic", .bool op.deterministic)]

/-- Decode an `OpaquePlan Postgres ins out`. -/
def decodeOpaquePlan (j : Json) : DecodeM (Σ ins out, OpaquePlan Postgres ins out) := do
  onlyFields "an opaquePlan descriptor" j
    ["name", "payload", "ins", "out", "errorFree", "deterministic"]
  let name ← reqStr j "name"
  let payload ← reqStr j "payload"
  let ins ← (← reqElems (← reqField j "ins")).mapM decodeSchema
  let out ← decodeSchema (← reqField j "out")
  let errorFree ← reqBool j "errorFree"
  let deterministic ← reqBool j "deterministic"
  pure ⟨ins, out, { name, payload, errorFree, deterministic }⟩

/-! ## Mutual IR encoding (`Expr`, `Exprs`, `Plan`, `Plans`, `Rows`) -/

mutual

/-- Encode a typed `Expr Postgres Γ t` to JSON. -/
def encodeExpr {Γ : Ctx Postgres} {t : Ty} : Expr Postgres Γ t → Json
  | .var v =>
    let (d, i) := varToDepthCol v
    Json.mkObj [("var", Json.mkObj [
      ("depth", .num (Lean.JsonNumber.fromInt (Int.ofNat d))),
      ("col", .num (Lean.JsonNumber.fromInt (Int.ofNat i)))])]
  | .lit v =>
    Json.mkObj [("lit", Json.mkObj [("ty", encodeTy t), ("value", encodeOptVal t v)])]
  | .call op es =>
    Json.mkObj [("call", Json.mkObj [("op", encodeOp op), ("args", .arr (encodeExprs es).toArray)])]
  | .and a b =>
    Json.mkObj [("and", Json.mkObj [("left", encodeExpr a), ("right", encodeExpr b)])]
  | .or a b =>
    Json.mkObj [("or", Json.mkObj [("left", encodeExpr a), ("right", encodeExpr b)])]
  | .not a =>
    Json.mkObj [("not", encodeExpr a)]
  | .ite c a b =>
    Json.mkObj [("ite", Json.mkObj [("cond", encodeExpr c), ("then", encodeExpr a), ("else", encodeExpr b)])]
  | .coalesce a b =>
    Json.mkObj [("coalesce", Json.mkObj [("first", encodeExpr a), ("second", encodeExpr b)])]
  | .isNull a =>
    Json.mkObj [("isNull", encodeExpr a)]
  | .eq a b =>
    Json.mkObj [("eq", Json.mkObj [("left", encodeExpr a), ("right", encodeExpr b)])]
  | .notDistinct a b =>
    Json.mkObj [("notDistinct", Json.mkObj [("left", encodeExpr a), ("right", encodeExpr b)])]
  | .scalar mode q =>
    Json.mkObj [("scalar", Json.mkObj [("mode", encodeScalarMode mode), ("plan", encodePlan q)])]
  | .quant q p pred =>
    Json.mkObj [("quant", Json.mkObj [("quant", encodeQuant q), ("plan", encodePlan p), ("pred", encodeExpr pred)])]
  | .opaqueOp op es =>
    Json.mkObj [("opaqueOp", Json.mkObj [("op", encodeOpaqueOp op), ("args", .arr (encodeExprs es).toArray)])]

/-- Encode a typed `Exprs Postgres Γ ts` to a list of JSON values. -/
def encodeExprs {Γ : Ctx Postgres} : {ts : Schema Postgres} → Exprs Postgres Γ ts → List Json
  | _, .nil => []
  | _, .cons e es => encodeExpr e :: encodeExprs es

/-- Encode a typed `Plan Postgres Γ s` to JSON. -/
def encodePlan {Γ : Ctx Postgres} {s : Schema Postgres} : Plan Postgres Γ s → Json
  | .scan t => Json.mkObj [("scan", encodeTable t)]
  | .values rs =>
    Json.mkObj [("values", Json.mkObj [
      ("schema", encodeSchema s),
      ("rows", .arr ((encodeRows rs).map fun r => .arr r.toArray).toArray)])]
  | .filter p e =>
    Json.mkObj [("filter", Json.mkObj [("input", encodePlan p), ("pred", encodeExpr e)])]
  | .project p es =>
    Json.mkObj [("project", Json.mkObj [("input", encodePlan p), ("exprs", .arr (encodeExprs es).toArray)])]
  | .distinct p =>
    Json.mkObj [("distinct", encodePlan p)]
  | .join k l r c =>
    Json.mkObj [("join", Json.mkObj [
      ("kind", encodeJoinKind k), ("left", encodePlan l),
      ("right", encodePlan r), ("cond", encodeExpr c)])]
  | .setOp op all l r =>
    Json.mkObj [("setOp", Json.mkObj [
      ("op", encodeSetOp op), ("all", .bool all),
      ("left", encodePlan l), ("right", encodePlan r)])]
  | .limit p ks fetch offset =>
    Json.mkObj [("limit", Json.mkObj [
      ("input", encodePlan p),
      ("order", .arr (ks.map encodeSortKey).toArray),
      ("fetch", match fetch with
        | none => .null
        | some n => .num (Lean.JsonNumber.fromInt (Int.ofNat n))),
      ("offset", .num (Lean.JsonNumber.fromInt (Int.ofNat offset)))])]
  | .aggregate p grp aggs =>
    Json.mkObj [("aggregate", Json.mkObj [
      ("input", encodePlan p),
      ("group", encodeGroup grp),
      ("aggs", .arr (encodeAggCalls aggs).toArray)])]
  | .window p calls =>
    Json.mkObj [("window", Json.mkObj [
      ("input", encodePlan p),
      ("calls", .arr (encodeWinCalls calls).toArray)])]
  | .depJoin k l r c =>
    Json.mkObj [("depJoin", Json.mkObj [
      ("kind", encodeDepKind k), ("left", encodePlan l),
      ("right", encodePlan r), ("cond", encodeExpr c)])]
  | .letRel b body =>
    Json.mkObj [("letRel", Json.mkObj [("bound", encodePlan b), ("body", encodePlan body)])]
  | .letRec all base step body =>
    Json.mkObj [("letRec", Json.mkObj [
      ("all", .bool all), ("base", encodePlan base),
      ("step", encodePlan step), ("body", encodePlan body)])]
  | .relRef v =>
    Json.mkObj [("relRef", .num (Lean.JsonNumber.fromInt (Int.ofNat (relVarToNat v))))]
  | .opaquePlan op ps =>
    Json.mkObj [("opaquePlan", Json.mkObj [
      ("op", encodeOpaquePlan op),
      ("inputs", .arr (encodePlans ps).toArray)])]

/-- Encode a typed `Plans Postgres Γ ss` to a list of JSON values. -/
def encodePlans {Γ : Ctx Postgres} : {ss : List (Schema Postgres)} → Plans Postgres Γ ss → List Json
  | _, .nil => []
  | _, .cons p ps => encodePlan p :: encodePlans ps

/-- Encode a typed `Rows Postgres Γ s` to a list of JSON rows. -/
def encodeRows {Γ : Ctx Postgres} {s : Schema Postgres} : Rows Postgres Γ s → List (List Json)
  | .nil => []
  | .cons es rs => encodeExprs es :: encodeRows rs

end

/-! ## Mutual IR decoding (`Expr`, `Exprs`, `Plan`, `Plans`, `Rows`) -/

mutual

/-- Decode a typed `Expr Postgres Γ t` from JSON with explicit recursion `fuel`. -/
def decodeExpr (fuel : Nat) (Γ : Ctx Postgres) (j : Json) :
    DecodeM (Σ t, Expr Postgres Γ t) :=
  match fuel with
  | 0 => throw "expression nesting limit exceeded"
  | fuel + 1 => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "var" =>
      onlyFields "a `var` expression" body ["depth", "col"]
      let ⟨t, v⟩ ← varOfDepthCol Γ (← reqNat body "depth") (← reqNat body "col")
      pure ⟨t, .var v⟩
    | "lit" =>
      onlyFields "a `lit` expression" body ["ty", "value"]
      let t ← decodeTy (← reqField body "ty")
      let v ← decodeOptVal t (← reqField body "value")
      pure ⟨t, .lit v⟩
    | "call" =>
      onlyFields "a `call` expression" body ["op", "args"]
      let ⟨ts, t, op⟩ ← decodeOp (← reqField body "op")
      let es ← decodeExprsTyped fuel Γ ts (← reqElems (← reqField body "args"))
      pure ⟨t, .call op es⟩
    | "and" =>
      onlyFields "an `and` expression" body ["left", "right"]
      let a ← decodeExprTyped fuel Γ .bool (← reqField body "left")
      let b ← decodeExprTyped fuel Γ .bool (← reqField body "right")
      pure ⟨.bool, .and a b⟩
    | "or" =>
      onlyFields "an `or` expression" body ["left", "right"]
      let a ← decodeExprTyped fuel Γ .bool (← reqField body "left")
      let b ← decodeExprTyped fuel Γ .bool (← reqField body "right")
      pure ⟨.bool, .or a b⟩
    | "not" =>
      let a ← decodeExprTyped fuel Γ .bool body
      pure ⟨.bool, .not a⟩
    | "ite" =>
      onlyFields "an `ite` expression" body ["cond", "then", "else"]
      let c ← decodeExprTyped fuel Γ .bool (← reqField body "cond")
      let ⟨t, a⟩ ← decodeExpr fuel Γ (← reqField body "then")
      let b ← decodeExprTyped fuel Γ t (← reqField body "else")
      pure ⟨t, .ite c a b⟩
    | "coalesce" =>
      onlyFields "a `coalesce` expression" body ["first", "second"]
      let ⟨t, a⟩ ← decodeExpr fuel Γ (← reqField body "first")
      let b ← decodeExprTyped fuel Γ t (← reqField body "second")
      pure ⟨t, .coalesce a b⟩
    | "isNull" =>
      let ⟨_, a⟩ ← decodeExpr fuel Γ body
      pure ⟨.bool, .isNull a⟩
    | "eq" =>
      onlyFields "an `eq` expression" body ["left", "right"]
      let ⟨t, a⟩ ← decodeExpr fuel Γ (← reqField body "left")
      let b ← decodeExprTyped fuel Γ t (← reqField body "right")
      pure ⟨.bool, .eq a b⟩
    | "notDistinct" =>
      onlyFields "a `notDistinct` expression" body ["left", "right"]
      let ⟨t, a⟩ ← decodeExpr fuel Γ (← reqField body "left")
      let b ← decodeExprTyped fuel Γ t (← reqField body "right")
      pure ⟨.bool, .notDistinct a b⟩
    | "scalar" =>
      onlyFields "a `scalar` expression" body ["mode", "plan"]
      let mode ← decodeScalarMode (← reqField body "mode")
      let ⟨s, q⟩ ← decodePlan fuel Γ (← reqField body "plan")
      match s, q with
      | [t], q => pure ⟨t, .scalar mode q⟩
      | _, _ => throw s!"scalar subquery must have 1 column, got schema {encodeSchema s}"
    | "quant" =>
      onlyFields "a `quant` expression" body ["quant", "plan", "pred"]
      let q ← decodeQuant (← reqField body "quant")
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "plan")
      let pred ← decodeExprTyped fuel (.row s :: Γ) .bool (← reqField body "pred")
      pure ⟨.bool, .quant q p pred⟩
    | "opaqueOp" =>
      onlyFields "an `opaqueOp` expression" body ["op", "args"]
      let ⟨ts, t, op⟩ ← decodeOpaqueOp (← reqField body "op")
      let es ← decodeExprsTyped fuel Γ ts (← reqElems (← reqField body "args"))
      pure ⟨t, .opaqueOp op es⟩
    | _ => throw s!"unknown expression kind `{tag}`"

/-- Decode an expression and require exact type `t`. -/
def decodeExprTyped (fuel : Nat) (Γ : Ctx Postgres) (t : Ty) (j : Json) :
    DecodeM (Expr Postgres Γ t) := do
  let ⟨u, e⟩ ← decodeExpr fuel Γ j
  match Postgres.tyDecEq u t with
  | isTrue h => pure (h ▸ e)
  | isFalse _ => throw s!"expression has type `{encodeTy u}`, expected `{encodeTy t}`"

/-- Decode an `Exprs Postgres Γ ts` of arbitrary inferred schema `ts`. -/
def decodeExprs (fuel : Nat) (Γ : Ctx Postgres) :
    List Json → DecodeM (Σ ts, Exprs Postgres Γ ts)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨t, e⟩ ← decodeExpr fuel Γ j
    let ⟨ts, es⟩ ← decodeExprs fuel Γ js
    pure ⟨t :: ts, .cons e es⟩

/-- Decode an `Exprs Postgres Γ ts` with exact expected schema `ts`. -/
def decodeExprsTyped (fuel : Nat) (Γ : Ctx Postgres) :
    (ts : Schema Postgres) → List Json → DecodeM (Exprs Postgres Γ ts)
  | [], [] => pure .nil
  | t :: ts, j :: js => do
    let e ← decodeExprTyped fuel Γ t j
    let es ← decodeExprsTyped fuel Γ ts js
    pure (.cons e es)
  | ts, js => throw s!"expected {ts.length} expressions, got {js.length}"

/-- Decode a typed `Plan Postgres Γ s` from JSON with explicit recursion `fuel`. -/
def decodePlan (fuel : Nat) (Γ : Ctx Postgres) (j : Json) :
    DecodeM (Σ s, Plan Postgres Γ s) :=
  match fuel with
  | 0 => throw "plan nesting limit exceeded"
  | fuel + 1 => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "scan" =>
      let t ← decodeTable body
      pure ⟨t.schema, .scan t⟩
    | "values" =>
      onlyFields "a `values` plan" body ["schema", "rows"]
      let s ← decodeSchema (← reqField body "schema")
      let rs ← decodeRows fuel Γ s (← reqElems (← reqField body "rows"))
      pure ⟨s, .values rs⟩
    | "filter" =>
      onlyFields "a `filter` plan" body ["input", "pred"]
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "input")
      let e ← decodeExprTyped fuel (.row s :: Γ) .bool (← reqField body "pred")
      pure ⟨s, .filter p e⟩
    | "project" =>
      onlyFields "a `project` plan" body ["input", "exprs"]
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "input")
      let ⟨s', es⟩ ← decodeExprs fuel (.row s :: Γ) (← reqElems (← reqField body "exprs"))
      pure ⟨s', .project p es⟩
    | "distinct" =>
      let ⟨s, p⟩ ← decodePlan fuel Γ body
      pure ⟨s, .distinct p⟩
    | "join" =>
      onlyFields "a `join` plan" body ["kind", "left", "right", "cond"]
      let k ← decodeJoinKind (← reqField body "kind")
      let ⟨a, l⟩ ← decodePlan fuel Γ (← reqField body "left")
      let ⟨b, r⟩ ← decodePlan fuel Γ (← reqField body "right")
      let c ← decodeExprTyped fuel (.row (a ++ b) :: Γ) .bool (← reqField body "cond")
      pure ⟨k.out Postgres a b, .join k l r c⟩
    | "setOp" =>
      onlyFields "a `setOp` plan" body ["op", "all", "left", "right"]
      let op ← decodeSetOp (← reqField body "op")
      let all ← reqBool body "all"
      let ⟨s, l⟩ ← decodePlan fuel Γ (← reqField body "left")
      let r ← decodePlanTyped fuel Γ s (← reqField body "right")
      pure ⟨s, .setOp op all l r⟩
    | "limit" =>
      onlyFields "a `limit` plan" body ["input", "order", "fetch", "offset"]
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "input")
      let order ← (← reqElems (← reqField body "order")).mapM (decodeSortKey s)
      let fetch ← reqOptNat body "fetch"
      let offset ← reqNat body "offset"
      pure ⟨s, .limit p order fetch offset⟩
    | "aggregate" =>
      onlyFields "an `aggregate` plan" body ["input", "group", "aggs"]
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "input")
      let ⟨ks, grp⟩ ← decodeGroup s (← reqField body "group")
      let ⟨as, aggs⟩ ← decodeAggCalls s (← reqElems (← reqField body "aggs"))
      pure ⟨ks ++ as, .aggregate p grp aggs⟩
    | "window" =>
      onlyFields "a `window` plan" body ["input", "calls"]
      let ⟨s, p⟩ ← decodePlan fuel Γ (← reqField body "input")
      let ⟨ws, calls⟩ ← decodeWinCalls s (← reqElems (← reqField body "calls"))
      pure ⟨s ++ ws, .window p calls⟩
    | "depJoin" =>
      onlyFields "a `depJoin` plan" body ["kind", "left", "right", "cond"]
      let k ← decodeDepKind (← reqField body "kind")
      let ⟨a, l⟩ ← decodePlan fuel Γ (← reqField body "left")
      let ⟨b, r⟩ ← decodePlan fuel (.row a :: Γ) (← reqField body "right")
      let c ← decodeExprTyped fuel (.row (a ++ b) :: Γ) .bool (← reqField body "cond")
      pure ⟨k.toJoin.out Postgres a b, .depJoin k l r c⟩
    | "letRel" =>
      onlyFields "a `letRel` plan" body ["bound", "body"]
      let ⟨a, b⟩ ← decodePlan fuel Γ (← reqField body "bound")
      let ⟨s, bd⟩ ← decodePlan fuel (.rel a :: Γ) (← reqField body "body")
      pure ⟨s, .letRel b bd⟩
    | "letRec" =>
      onlyFields "a `letRec` plan" body ["all", "base", "step", "body"]
      let all ← reqBool body "all"
      let ⟨a, base⟩ ← decodePlan fuel Γ (← reqField body "base")
      let step ← decodePlanTyped fuel (.rel a :: Γ) a (← reqField body "step")
      let ⟨s, bd⟩ ← decodePlan fuel (.rel a :: Γ) (← reqField body "body")
      pure ⟨s, .letRec all base step bd⟩
    | "relRef" =>
      let ⟨s, v⟩ ← relVarOfNat Γ (← body.getNat?)
      pure ⟨s, .relRef v⟩
    | "opaquePlan" =>
      onlyFields "an `opaquePlan` plan" body ["op", "inputs"]
      let ⟨ins, out, op⟩ ← decodeOpaquePlan (← reqField body "op")
      let ps ← decodePlansTyped fuel Γ ins (← reqElems (← reqField body "inputs"))
      pure ⟨out, .opaquePlan op ps⟩
    | _ => throw s!"unknown plan kind `{tag}`"

/-- Decode a plan and require exact schema `s`. -/
def decodePlanTyped (fuel : Nat) (Γ : Ctx Postgres) (s : Schema Postgres) (j : Json) :
    DecodeM (Plan Postgres Γ s) := do
  let ⟨u, p⟩ ← decodePlan fuel Γ j
  if h : u = s then pure (h ▸ p)
  else throw s!"plan has schema {encodeSchema u}, expected {encodeSchema s}"

/-- Decode a `Plans Postgres Γ ss` with exact expected schemas `ss`. -/
def decodePlansTyped (fuel : Nat) (Γ : Ctx Postgres) :
    (ss : List (Schema Postgres)) → List Json → DecodeM (Plans Postgres Γ ss)
  | [], [] => pure .nil
  | s :: ss, j :: js => do
    let p ← decodePlanTyped fuel Γ s j
    let ps ← decodePlansTyped fuel Γ ss js
    pure (.cons p ps)
  | ss, js => throw s!"expected {ss.length} input plans, got {js.length}"

/-- Decode a `Rows Postgres Γ s` with exact expected schema `s`. -/
def decodeRows (fuel : Nat) (Γ : Ctx Postgres) (s : Schema Postgres) :
    List Json → DecodeM (Rows Postgres Γ s)
  | [] => pure .nil
  | j :: js => do
    let es ← decodeExprsTyped fuel Γ s (← reqElems j)
    let rs ← decodeRows fuel Γ s js
    pure (.cons es rs)

end

end Sqlemma.Api
