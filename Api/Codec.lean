import Lean.Data.Json
import Sqlemma.Catalog

/-!
# Dialect-polymorphic bidirectional typed IR JSON codec

Lossless, strict JSON encoder and decoder for the typed IR, constraints,
guarantees, rule groups, and paths, parameterized by a `DialectCodec D`
(`SPEC.md` §11, §12 M7.2, M8.2).

* **Strict decoding:** every JSON object rejects unknown fields (`onlyFields`),
  types and operators are explicit (no implicit casting or overload resolution),
  and dependent indices (schemas, contexts, argument types) are checked strictly.
* **Lossless round-trip:** every `Plan D Γ s` encoded to JSON decodes back to
  the exact same `⟨s, p⟩` under `DecidableEq`, including `opaqueOp`/`opaquePlan`
  metadata and flags, provided the supplied `DialectCodec D` round-trips dialect
  types, values, scalar operators, and aggregate operators.
* **Total recursion:** decoders take explicit `fuel : Nat` (the caller passes
  the input length), importing no Mathlib and using no `partial` or panicking
  accessors.
-/

namespace Sqlemma.Api

open Lean (Json)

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

/-- Encode a `Nat` as a JSON number. -/
def encodeNat (n : Nat) : Json :=
  .num (Lean.JsonNumber.fromInt (Int.ofNat n))

/-- Encode an `Int` as a JSON number. -/
def encodeInt (n : Int) : Json :=
  .num (Lean.JsonNumber.fromInt n)

/-- Decode a signed integer within `[lo, hi]` and convert with `ofInt`. -/
def decodeBoundedInt {α : Type} (label : String) (lo hi : Int) (ofInt : Int → α)
    (j : Json) : DecodeM α := do
  let n ← j.getInt?
  if lo ≤ n && n ≤ hi then pure (ofInt n)
  else throw s!"{label} value {n} out of range"

/-- Decode an unsigned integer `< bound` and convert with `ofNat`. -/
def decodeBoundedNat {α : Type} (label : String) (bound : Nat) (ofNat : Nat → α)
    (j : Json) : DecodeM α := do
  let n ← j.getNat?
  if n < bound then pure (ofNat n)
  else throw s!"{label} value {n} out of range"

/-- Decode a 32-bit IEEE-754 float from its raw `UInt32` bit pattern. -/
def decodeFloat32Bits (label : String) (j : Json) : DecodeM Float32 := do
  let n ← j.getNat?
  if n < UInt32.size then pure (Float32.ofBits (UInt32.ofNat n))
  else throw s!"{label} bit pattern {n} out of 32-bit range"

/-- Decode a 64-bit IEEE-754 float from its raw `UInt64` bit pattern. -/
def decodeFloat64Bits (label : String) (j : Json) : DecodeM Float := do
  let n ← j.getNat?
  if n < UInt64.size then pure (Float.ofBits (UInt64.ofNat n))
  else throw s!"{label} bit pattern {n} out of 64-bit range"

/-- Optional natural-number field (`null` → `none`, nat → `some n`). -/
def reqOptNat (j : Json) (k : String) : DecodeM (Option Nat) := do
  match ← reqField j k with
  | .null => pure none
  | v => some <$> v.getNat?

/-! ## Dialect codec interface -/

/-- Dialect-specific JSON encoding and decoding for types, values, scalar
operators, and aggregate operators. -/
structure DialectCodec (D : Dialect) where
  name : String
  defaultEnv : D.Env
  encodeTy : D.Ty → Json
  decodeTy : Json → DecodeM D.Ty
  encodeVal : (t : D.Ty) → D.Val t → Json
  decodeVal : (t : D.Ty) → Json → DecodeM (D.Val t)
  encodeOp : {ts : List D.Ty} → {t : D.Ty} → D.Op ts t → Json
  decodeOp : Json → DecodeM (Σ ts t, D.Op ts t)
  encodeAggOp : {args : List D.Ty} → {ret : D.Ty} → D.AggOp args ret → Json
  decodeAggOp : Json → DecodeM (Σ args ret, D.AggOp args ret)

/-! ## Schemas, contexts, indices, and optional values -/

/-- Encode a `Schema D` as a JSON array of type names. -/
def encodeSchema {D : Dialect} (C : DialectCodec D) (s : Schema D) : Json :=
  .arr (s.map C.encodeTy).toArray

/-- Decode a `Schema D` from a JSON array of type names. -/
def decodeSchema {D : Dialect} (C : DialectCodec D) (j : Json) : DecodeM (Schema D) := do
  (← reqElems j).mapM C.decodeTy

/-- Convert a `Col s t` to its 0-based column index. -/
def colToNat {D : Dialect} : {s : Schema D} → {t : D.Ty} → Col s t → Nat
  | _, _, .here => 0
  | _, _, .there c => colToNat c + 1

/-- Convert a `Cols s ts` to a list of 0-based column indices. -/
def colsToNats {D : Dialect} {s : Schema D} : {ts : Schema D} → Cols s ts → List Nat
  | _, .nil => []
  | _, .cons c cs => colToNat c :: colsToNats cs

/-- Encode a `Cols s ts` as a JSON array of 0-based column indices. -/
def encodeCols {D : Dialect} {s ts : Schema D} (cs : Cols s ts) : Json :=
  .arr ((colsToNats cs).map encodeNat).toArray

/-- Encode an optional `Col s t` as `null` or its 0-based column index. -/
def encodeOptCol {D : Dialect} {s : Schema D} {t : D.Ty} : Option (Col s t) → Json
  | none => .null
  | some c => encodeNat (colToNat c)

/-- Decode a 0-based column index in schema `s`. -/
def colOfNat {D : Dialect} : (s : Schema D) → Nat → DecodeM (Σ t, Col s t)
  | [], n => throw s!"column index {n} out of range"
  | t :: _, 0 => pure ⟨t, .here⟩
  | _ :: s, n + 1 => do
    let ⟨t, c⟩ ← colOfNat s n
    pure ⟨t, .there c⟩

/-- Decode a 0-based column index in schema `s`, checking it has expected type `t`. -/
def colOfNatTyped {D : Dialect} (C : DialectCodec D) (s : Schema D) (t : D.Ty) (n : Nat) :
    DecodeM (Col s t) := do
  let ⟨u, c⟩ ← colOfNat s n
  match D.tyDecEq u t with
  | isTrue h => pure (h ▸ c)
  | isFalse _ => throw s!"column {n} has type `{C.encodeTy u}`, expected `{C.encodeTy t}`"

/-- Decode a list of 0-based column indices in schema `s`. -/
def colsOfNats {D : Dialect} (s : Schema D) : List Nat → DecodeM (Σ ts, Cols s ts)
  | [] => pure ⟨[], .nil⟩
  | n :: ns => do
    let ⟨t, c⟩ ← colOfNat s n
    let ⟨ts, cs⟩ ← colsOfNats s ns
    pure ⟨t :: ts, .cons c cs⟩

/-- Decode a list of 0-based column indices in schema `s`, checking exact target schema `ts`. -/
def colsOfNatsTyped {D : Dialect} (C : DialectCodec D) (s : Schema D) (ts : Schema D)
    (ns : List Nat) : DecodeM (Cols s ts) := do
  have : DecidableEq D.Ty := D.tyDecEq
  let ⟨us, cs⟩ ← colsOfNats s ns
  if h : us = ts then pure (h ▸ cs)
  else throw s!"column list has schema {encodeSchema C us}, expected {encodeSchema C ts}"

/-- Convert a `Var Γ t` to `(depth, colIdx)` where `depth` counts all bindings in `Γ`. -/
def varToDepthCol {D : Dialect} : {Γ : Ctx D} → {t : D.Ty} → Var Γ t → Nat × Nat
  | _, _, .here c => (0, colToNat c)
  | _, _, .there v =>
    let (d, i) := varToDepthCol v
    (d + 1, i)

/-- Decode `(depth, colIdx)` into a typed `Var Γ t`. -/
def varOfDepthCol {D : Dialect} : (Γ : Ctx D) → Nat → Nat → DecodeM (Σ t, Var Γ t)
  | [], d, _ => throw s!"variable depth {d} out of range"
  | .row s :: _, 0, i => do
    let ⟨t, c⟩ ← colOfNat s i
    pure ⟨t, .here c⟩
  | .rel _ :: _, 0, _ => throw "variable depth 0 points to a relation binding, not a row"
  | _ :: Γ, d + 1, i => do
    let ⟨t, v⟩ ← varOfDepthCol Γ d i
    pure ⟨t, .there v⟩

/-- Convert a `RelVar Γ s` to its 0-based binding depth. -/
def relVarToNat {D : Dialect} : {Γ : Ctx D} → {s : Schema D} → RelVar Γ s → Nat
  | _, _, .here => 0
  | _, _, .there v => relVarToNat v + 1

/-- Decode a 0-based binding depth into a typed `RelVar Γ s`. -/
def relVarOfNat {D : Dialect} : (Γ : Ctx D) → Nat → DecodeM (Σ s, RelVar Γ s)
  | [], d => throw s!"relation variable depth {d} out of range"
  | .rel s :: _, 0 => pure ⟨s, .here⟩
  | .row _ :: _, 0 => throw "relation variable depth 0 points to a row binding, not a relation"
  | _ :: Γ, d + 1 => do
    let ⟨s, v⟩ ← relVarOfNat Γ d
    pure ⟨s, .there v⟩

/-- Encode a possibly-`NULL` `Option (D.Val t)`. -/
def encodeOptVal {D : Dialect} (C : DialectCodec D) (t : D.Ty) : Option (D.Val t) → Json
  | none => .null
  | some v => C.encodeVal t v

/-- Decode a possibly-`NULL` `Option (D.Val t)`. -/
def decodeOptVal {D : Dialect} (C : DialectCodec D) (t : D.Ty) : Json → DecodeM (Option (D.Val t))
  | .null => pure none
  | j => some <$> C.decodeVal t j

/-- Encode a typed `Row D s` as a list of JSON values. -/
def encodeRow {D : Dialect} (C : DialectCodec D) : {s : Schema D} → Row D s → List Json
  | [], .nil => []
  | t :: _, .cons v r => encodeOptVal C t v :: encodeRow C r

/-- Decode a typed `Row D s` from a list of JSON values with strict arity checking. -/
def decodeRow {D : Dialect} (C : DialectCodec D) : (s : Schema D) → List Json → DecodeM (Row D s)
  | [], [] => pure .nil
  | t :: ts, j :: js => do
    let v ← decodeOptVal C t j
    let r ← decodeRow C ts js
    pure (.cons v r)
  | ts, js => throw s!"expected {ts.length} row values, got {js.length}"

/-- A base table together with its concrete list of rows for execution. -/
structure TableData (D : Dialect) where
  table : Table D
  rows : List (Row D table.schema)

/-- Decode a `TableData D` from a JSON object `{"name", "schema", "rows"}`. -/
def decodeTableData {D : Dialect} (C : DialectCodec D) (j : Json) : DecodeM (TableData D) := do
  onlyFields "a table dataset" j ["name", "schema", "rows"]
  let name ← reqStr j "name"
  let schema ← decodeSchema C (← reqField j "schema")
  let rawRows ← reqElems (← reqField j "rows")
  let rows ← rawRows.mapM fun r => do decodeRow C schema (← reqElems r)
  pure { table := { name, schema }, rows }

/-- Build a `DB D` from a list of `TableData D`, returning `[]` for unlisted tables. -/
def dbOfTables {D : Dialect} (tables : List (TableData D)) : DB D :=
  { rows := fun t =>
      let rec go : List (TableData D) → List (Row D t.schema)
        | [] => []
        | td :: rest =>
          if h : td.table = t then h ▸ td.rows else go rest
      go tables }

/-! ## Dialect-independent enumerations (`Guarantee`, `RuleGroup`, `Step`, etc.) -/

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
  | .child idx => Json.mkObj [("child", encodeNat idx)]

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

/-! ## Tables, constraints, sort keys, aggregates, windows, and opaque descriptors -/

/-- Encode a `Table D`. -/
def encodeTable {D : Dialect} (C : DialectCodec D) (t : Table D) : Json :=
  Json.mkObj [("name", .str t.name), ("schema", encodeSchema C t.schema)]

/-- Decode a `Table D`. -/
def decodeTable {D : Dialect} (C : DialectCodec D) (j : Json) : DecodeM (Table D) := do
  onlyFields "a table" j ["name", "schema"]
  pure { name := ← reqStr j "name", schema := ← decodeSchema C (← reqField j "schema") }

/-- Encode a `Constraint D`. -/
def encodeConstraint {D : Dialect} (C : DialectCodec D) : Constraint D → Json
  | .notNull t col =>
    Json.mkObj [("notNull", Json.mkObj [
      ("table", encodeTable C t),
      ("col", encodeNat (colToNat col))])]
  | .unique t cols nnd =>
    Json.mkObj [("unique", Json.mkObj [
      ("table", encodeTable C t),
      ("cols", encodeCols cols),
      ("nullsNotDistinct", .bool nnd)])]
  | .primaryKey t cols =>
    Json.mkObj [("primaryKey", Json.mkObj [
      ("table", encodeTable C t),
      ("cols", encodeCols cols)])]
  | .foreignKey child parent childCols parentCols =>
    Json.mkObj [("foreignKey", Json.mkObj [
      ("child", encodeTable C child),
      ("parent", encodeTable C parent),
      ("childCols", encodeCols childCols),
      ("parentCols", encodeCols parentCols)])]

/-- Decode a `Constraint D`. -/
def decodeConstraint {D : Dialect} (C : DialectCodec D) (j : Json) : DecodeM (Constraint D) := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "notNull" =>
    onlyFields "a `notNull` constraint" body ["table", "col"]
    let t ← decodeTable C (← reqField body "table")
    let ⟨_, col⟩ ← colOfNat t.schema (← reqNat body "col")
    pure (.notNull t col)
  | "unique" =>
    onlyFields "a `unique` constraint" body ["table", "cols", "nullsNotDistinct"]
    let t ← decodeTable C (← reqField body "table")
    let ⟨_, cols⟩ ← colsOfNats t.schema (← reqNats (← reqField body "cols"))
    let nnd ← reqBool body "nullsNotDistinct"
    pure (.unique t cols nnd)
  | "primaryKey" =>
    onlyFields "a `primaryKey` constraint" body ["table", "cols"]
    let t ← decodeTable C (← reqField body "table")
    let ⟨_, cols⟩ ← colsOfNats t.schema (← reqNats (← reqField body "cols"))
    pure (.primaryKey t cols)
  | "foreignKey" =>
    onlyFields "a `foreignKey` constraint" body ["child", "parent", "childCols", "parentCols"]
    let child ← decodeTable C (← reqField body "child")
    let parent ← decodeTable C (← reqField body "parent")
    let ⟨ks, cCols⟩ ← colsOfNats child.schema (← reqNats (← reqField body "childCols"))
    let pCols ← colsOfNatsTyped C parent.schema ks (← reqNats (← reqField body "parentCols"))
    pure (.foreignKey child parent cCols pCols)
  | _ => throw s!"unknown constraint kind `{tag}`"

/-- Encode a `SortKey s`. -/
def encodeSortKey {D : Dialect} {s : Schema D} (k : SortKey s) : Json :=
  Json.mkObj [
    ("col", encodeNat (colToNat k.col)),
    ("desc", .bool k.desc),
    ("nullsFirst", .bool k.nullsFirst)]

/-- Decode a `SortKey s`. -/
def decodeSortKey {D : Dialect} (s : Schema D) (j : Json) : DecodeM (SortKey s) := do
  onlyFields "a sort key" j ["col", "desc", "nullsFirst"]
  let ⟨ty, col⟩ ← colOfNat s (← reqNat j "col")
  pure { ty, col, desc := ← reqBool j "desc", nullsFirst := ← reqBool j "nullsFirst" }

/-- Encode a `Group s ks`. -/
def encodeGroup {D : Dialect} {s ks : Schema D} : Group s ks → Json
  | .scalar => Json.mkObj [("scalar", .null)]
  | .keys cols => Json.mkObj [("keys", encodeCols cols)]

/-- Decode a `Group s ks`. -/
def decodeGroup {D : Dialect} (s : Schema D) (j : Json) : DecodeM (Σ ks, Group s ks) := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "scalar" =>
    match body with
    | .null => pure ⟨[], .scalar⟩
    | _ => throw "expected `null` for `scalar` group"
  | "keys" =>
    let nats ← reqNats body
    if nats.isEmpty then
      throw "empty `keys` group: use `{\"scalar\": null}` for 0 grouping keys"
    let ⟨ks, cols⟩ ← colsOfNats s nats
    pure ⟨ks, .keys cols⟩
  | _ => throw s!"unknown group kind `{tag}`"

/-- Encode an `AggCall D s r`. -/
def encodeAggCall {D : Dialect} (C : DialectCodec D) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) : Json :=
  Json.mkObj [
    ("op", C.encodeAggOp c.op),
    ("args", encodeCols c.argCols),
    ("distinct", .bool c.distinct),
    ("filter", encodeOptCol c.filter),
    ("order", .arr (c.order.map encodeSortKey).toArray)]

/-- Decode an `AggCall D s r`. -/
def decodeAggCall {D : Dialect} (C : DialectCodec D) (s : Schema D) (j : Json) :
    DecodeM (Σ r, AggCall D s r) := do
  onlyFields "an aggregate call" j ["op", "args", "distinct", "filter", "order"]
  let ⟨args, ret, op⟩ ← C.decodeAggOp (← reqField j "op")
  let argCols ← colsOfNatsTyped C s args (← reqNats (← reqField j "args"))
  let distinct ← reqBool j "distinct"
  let filter ← match ← reqOptNat j "filter" with
    | none => pure none
    | some n => some <$> colOfNatTyped C s D.boolTy n
  let order ← (← reqElems (← reqField j "order")).mapM (decodeSortKey s)
  pure ⟨ret, { args, op, argCols, distinct, filter, order }⟩

/-- Encode an `AggCalls D s as`. -/
def encodeAggCalls {D : Dialect} (C : DialectCodec D) {s : Schema D} :
    {as : Schema D} → AggCalls D s as → List Json
  | _, .nil => []
  | _, .cons c cs => encodeAggCall C c :: encodeAggCalls C cs

/-- Decode an `AggCalls D s as` from a list of JSON elements. -/
def decodeAggCalls {D : Dialect} (C : DialectCodec D) (s : Schema D) :
    List Json → DecodeM (Σ as, AggCalls D s as)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨r, c⟩ ← decodeAggCall C s j
    let ⟨rs, cs⟩ ← decodeAggCalls C s js
    pure ⟨r :: rs, .cons c cs⟩

/-- Encode a `FrameBound`. -/
def encodeFrameBound : FrameBound → Json
  | .unboundedPreceding => .str "unboundedPreceding"
  | .preceding n => Json.mkObj [("preceding", encodeNat n)]
  | .currentRow => .str "currentRow"
  | .following n => Json.mkObj [("following", encodeNat n)]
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

/-- Whether a `ROWS` window frame's `(start, end)` bounds satisfy ISO SQL:2016
§7.15 Syntax Rule 13 (disallowing `UNBOUNDED FOLLOWING` start, `UNBOUNDED PRECEDING`
end, `CURRENT ROW`..`PRECEDING`, and `FOLLOWING`..`PRECEDING`/`CURRENT ROW`). -/
def rowsFrameValid : FrameBound → FrameBound → Bool
  | .unboundedFollowing, _ => false
  | _, .unboundedPreceding => false
  | .currentRow, .preceding _ => false
  | .following _, .preceding _ => false
  | .following _, .currentRow => false
  | _, _ => true

/-- Whether a `RANGE` window frame's `(start, end)` bounds satisfy ISO SQL:2016
§7.15 Syntax Rule 13. -/
def rangeFrameValid : RangeBound → RangeBound → Bool
  | .unboundedFollowing, _ => false
  | _, .unboundedPreceding => false
  | _, _ => true

/-- Decode a `WinFrame`. -/
def decodeWinFrame (j : Json) : DecodeM WinFrame := do
  let (tag, body) ← decodeSingle j
  match tag with
  | "rows" =>
    onlyFields "a `rows` window frame" body ["start", "end"]
    let sb ← decodeFrameBound (← reqField body "start")
    let eb ← decodeFrameBound (← reqField body "end")
    unless rowsFrameValid sb eb do
      throw "invalid `rows` window frame bounds"
    pure (.rows sb eb)
  | "range" =>
    onlyFields "a `range` window frame" body ["start", "end"]
    let sb ← decodeRangeBound (← reqField body "start")
    let eb ← decodeRangeBound (← reqField body "end")
    unless rangeFrameValid sb eb do
      throw "invalid `range` window frame bounds"
    pure (.range sb eb)
  | _ => throw s!"unknown window frame kind `{tag}`"

/-- Encode a `WinFn D s ret`. -/
def encodeWinFn {D : Dialect} (C : DialectCodec D) {s : Schema D} {ret : D.Ty} :
    WinFn D s ret → Json
  | .rowNumber => .str "rowNumber"
  | .rank => .str "rank"
  | .denseRank => .str "denseRank"
  | .agg op argCols flt =>
    Json.mkObj [("agg", Json.mkObj [
      ("op", C.encodeAggOp op),
      ("args", encodeCols argCols),
      ("filter", encodeOptCol flt)])]

/-- Decode a `WinFn D s ret`. -/
def decodeWinFn {D : Dialect} (C : DialectCodec D) (s : Schema D) :
    Json → DecodeM (Σ ret, WinFn D s ret)
  | .str "rowNumber" => pure ⟨D.rankTy, .rowNumber⟩
  | .str "rank" => pure ⟨D.rankTy, .rank⟩
  | .str "denseRank" => pure ⟨D.rankTy, .denseRank⟩
  | .str k => throw s!"unknown window function `{k}`"
  | j@(.obj _) => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "agg" =>
      onlyFields "a window aggregate" body ["op", "args", "filter"]
      let ⟨args, ret, op⟩ ← C.decodeAggOp (← reqField body "op")
      let argCols ← colsOfNatsTyped C s args (← reqNats (← reqField body "args"))
      let flt ← match ← reqOptNat body "filter" with
        | none => pure none
        | some n => some <$> colOfNatTyped C s D.boolTy n
      pure ⟨ret, .agg op argCols flt⟩
    | _ => throw s!"unknown window function `{tag}`"
  | _ => throw "expected a window function string or object"

/-- Encode a `WinCall D s ret`. -/
def encodeWinCall {D : Dialect} (C : DialectCodec D) {s : Schema D} {ret : D.Ty}
    (c : WinCall D s ret) : Json :=
  Json.mkObj [
    ("fn", encodeWinFn C c.fn),
    ("partitionBy", encodeCols c.partitionBy),
    ("orderBy", .arr (c.orderBy.map encodeSortKey).toArray),
    ("frame", encodeWinFrame c.frame)]

/-- Decode a `WinCall D s ret`. -/
def decodeWinCall {D : Dialect} (C : DialectCodec D) (s : Schema D) (j : Json) :
    DecodeM (Σ ret, WinCall D s ret) := do
  onlyFields "a window call" j ["fn", "partitionBy", "orderBy", "frame"]
  let ⟨ret, fn⟩ ← decodeWinFn C s (← reqField j "fn")
  let ⟨partSchema, partitionBy⟩ ← colsOfNats s (← reqNats (← reqField j "partitionBy"))
  let orderBy ← (← reqElems (← reqField j "orderBy")).mapM (decodeSortKey s)
  let frame ← decodeWinFrame (← reqField j "frame")
  pure ⟨ret, { fn, partSchema, partitionBy, orderBy, frame }⟩

/-- Encode a `WinCalls D s ws`. -/
def encodeWinCalls {D : Dialect} (C : DialectCodec D) {s : Schema D} :
    {ws : Schema D} → WinCalls D s ws → List Json
  | _, .nil => []
  | _, .cons c cs => encodeWinCall C c :: encodeWinCalls C cs

/-- Decode a `WinCalls D s ws`. -/
def decodeWinCalls {D : Dialect} (C : DialectCodec D) (s : Schema D) :
    List Json → DecodeM (Σ ws, WinCalls D s ws)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨t, c⟩ ← decodeWinCall C s j
    let ⟨ts, cs⟩ ← decodeWinCalls C s js
    pure ⟨t :: ts, .cons c cs⟩

/-- Encode an `OpaqueOp D args ret`. -/
def encodeOpaqueOp {D : Dialect} (C : DialectCodec D) {args : Schema D} {ret : D.Ty}
    (op : OpaqueOp D args ret) : Json :=
  Json.mkObj [
    ("name", .str op.name),
    ("payload", .str op.payload),
    ("args", encodeSchema C args),
    ("ret", C.encodeTy ret),
    ("errorFree", .bool op.errorFree),
    ("strict", .bool op.strict),
    ("deterministic", .bool op.deterministic)]

/-- Decode an `OpaqueOp D args ret`. -/
def decodeOpaqueOp {D : Dialect} (C : DialectCodec D) (j : Json) :
    DecodeM (Σ args ret, OpaqueOp D args ret) := do
  onlyFields "an opaqueOp descriptor" j
    ["name", "payload", "args", "ret", "errorFree", "strict", "deterministic"]
  let name ← reqStr j "name"
  let payload ← reqStr j "payload"
  let args ← decodeSchema C (← reqField j "args")
  let ret ← C.decodeTy (← reqField j "ret")
  let errorFree ← reqBool j "errorFree"
  let strict ← reqBool j "strict"
  let deterministic ← reqBool j "deterministic"
  pure ⟨args, ret, { name, payload, errorFree, strict, deterministic }⟩

/-- Encode an `OpaquePlan D ins out`. -/
def encodeOpaquePlan {D : Dialect} (C : DialectCodec D)
    {ins : List (Schema D)} {out : Schema D} (op : OpaquePlan D ins out) : Json :=
  Json.mkObj [
    ("name", .str op.name),
    ("payload", .str op.payload),
    ("ins", .arr (ins.map (encodeSchema C)).toArray),
    ("out", encodeSchema C out),
    ("errorFree", .bool op.errorFree),
    ("deterministic", .bool op.deterministic)]

/-- Decode an `OpaquePlan D ins out`. -/
def decodeOpaquePlan {D : Dialect} (C : DialectCodec D) (j : Json) :
    DecodeM (Σ ins out, OpaquePlan D ins out) := do
  onlyFields "an opaquePlan descriptor" j
    ["name", "payload", "ins", "out", "errorFree", "deterministic"]
  let name ← reqStr j "name"
  let payload ← reqStr j "payload"
  let ins ← (← reqElems (← reqField j "ins")).mapM (decodeSchema C)
  let out ← decodeSchema C (← reqField j "out")
  let errorFree ← reqBool j "errorFree"
  let deterministic ← reqBool j "deterministic"
  pure ⟨ins, out, { name, payload, errorFree, deterministic }⟩

/-! ## Mutual IR encoding (`Expr`, `Exprs`, `Plan`, `Plans`, `Rows`) -/

mutual

/-- Encode a typed `Expr D Γ t` to JSON. -/
def encodeExpr {D : Dialect} (C : DialectCodec D) {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Json
  | .var v =>
    let (d, i) := varToDepthCol v
    Json.mkObj [("var", Json.mkObj [
      ("depth", encodeNat d),
      ("col", encodeNat i)])]
  | .lit v =>
    Json.mkObj [("lit", Json.mkObj [("ty", C.encodeTy t), ("value", encodeOptVal C t v)])]
  | .call op es =>
    Json.mkObj [("call", Json.mkObj [("op", C.encodeOp op), ("args", .arr (encodeExprs C es).toArray)])]
  | .and a b =>
    Json.mkObj [("and", Json.mkObj [("left", encodeExpr C a), ("right", encodeExpr C b)])]
  | .or a b =>
    Json.mkObj [("or", Json.mkObj [("left", encodeExpr C a), ("right", encodeExpr C b)])]
  | .not a =>
    Json.mkObj [("not", encodeExpr C a)]
  | .ite c a b =>
    Json.mkObj [("ite", Json.mkObj [("cond", encodeExpr C c), ("then", encodeExpr C a), ("else", encodeExpr C b)])]
  | .coalesce a b =>
    Json.mkObj [("coalesce", Json.mkObj [("first", encodeExpr C a), ("second", encodeExpr C b)])]
  | .isNull a =>
    Json.mkObj [("isNull", encodeExpr C a)]
  | .eq a b =>
    Json.mkObj [("eq", Json.mkObj [("left", encodeExpr C a), ("right", encodeExpr C b)])]
  | .notDistinct a b =>
    Json.mkObj [("notDistinct", Json.mkObj [("left", encodeExpr C a), ("right", encodeExpr C b)])]
  | .scalar mode q =>
    Json.mkObj [("scalar", Json.mkObj [("mode", encodeScalarMode mode), ("plan", encodePlan C q)])]
  | .quant q p pred =>
    Json.mkObj [("quant", Json.mkObj [("quant", encodeQuant q), ("plan", encodePlan C p), ("pred", encodeExpr C pred)])]
  | .opaqueOp op es =>
    Json.mkObj [("opaqueOp", Json.mkObj [("op", encodeOpaqueOp C op), ("args", .arr (encodeExprs C es).toArray)])]

/-- Encode a typed `Exprs D Γ ts` to a list of JSON values. -/
def encodeExprs {D : Dialect} (C : DialectCodec D) {Γ : Ctx D} :
    {ts : Schema D} → Exprs D Γ ts → List Json
  | _, .nil => []
  | _, .cons e es => encodeExpr C e :: encodeExprs C es

/-- Encode a typed `Plan D Γ s` to JSON. -/
def encodePlan {D : Dialect} (C : DialectCodec D) {Γ : Ctx D} {s : Schema D} : Plan D Γ s → Json
  | .scan t => Json.mkObj [("scan", encodeTable C t)]
  | .values rs =>
    Json.mkObj [("values", Json.mkObj [
      ("schema", encodeSchema C s),
      ("rows", .arr ((encodeRows C rs).map fun r => .arr r.toArray).toArray)])]
  | .filter p e =>
    Json.mkObj [("filter", Json.mkObj [("input", encodePlan C p), ("pred", encodeExpr C e)])]
  | .project p es =>
    Json.mkObj [("project", Json.mkObj [("input", encodePlan C p), ("exprs", .arr (encodeExprs C es).toArray)])]
  | .distinct p =>
    Json.mkObj [("distinct", encodePlan C p)]
  | .join k l r c =>
    Json.mkObj [("join", Json.mkObj [
      ("kind", encodeJoinKind k), ("left", encodePlan C l),
      ("right", encodePlan C r), ("cond", encodeExpr C c)])]
  | .setOp op all l r =>
    Json.mkObj [("setOp", Json.mkObj [
      ("op", encodeSetOp op), ("all", .bool all),
      ("left", encodePlan C l), ("right", encodePlan C r)])]
  | .limit p ks fetch offset =>
    Json.mkObj [("limit", Json.mkObj [
      ("input", encodePlan C p),
      ("order", .arr (ks.map encodeSortKey).toArray),
      ("fetch", match fetch with
        | none => .null
        | some n => encodeNat n),
      ("offset", encodeNat offset)])]
  | .aggregate p grp aggs =>
    Json.mkObj [("aggregate", Json.mkObj [
      ("input", encodePlan C p),
      ("group", encodeGroup grp),
      ("aggs", .arr (encodeAggCalls C aggs).toArray)])]
  | .window p calls =>
    Json.mkObj [("window", Json.mkObj [
      ("input", encodePlan C p),
      ("calls", .arr (encodeWinCalls C calls).toArray)])]
  | .depJoin k l r c =>
    Json.mkObj [("depJoin", Json.mkObj [
      ("kind", encodeDepKind k), ("left", encodePlan C l),
      ("right", encodePlan C r), ("cond", encodeExpr C c)])]
  | .letRel b body =>
    Json.mkObj [("letRel", Json.mkObj [("bound", encodePlan C b), ("body", encodePlan C body)])]
  | .letRec all base step body =>
    Json.mkObj [("letRec", Json.mkObj [
      ("all", .bool all), ("base", encodePlan C base),
      ("step", encodePlan C step), ("body", encodePlan C body)])]
  | .relRef v =>
    Json.mkObj [("relRef", encodeNat (relVarToNat v))]
  | .opaquePlan op ps =>
    Json.mkObj [("opaquePlan", Json.mkObj [
      ("op", encodeOpaquePlan C op),
      ("inputs", .arr (encodePlans C ps).toArray)])]

/-- Encode a typed `Plans D Γ ss` to a list of JSON values. -/
def encodePlans {D : Dialect} (C : DialectCodec D) {Γ : Ctx D} :
    {ss : List (Schema D)} → Plans D Γ ss → List Json
  | _, .nil => []
  | _, .cons p ps => encodePlan C p :: encodePlans C ps

/-- Encode a typed `Rows D Γ s` to a list of JSON rows. -/
def encodeRows {D : Dialect} (C : DialectCodec D) {Γ : Ctx D} {s : Schema D} :
    Rows D Γ s → List (List Json)
  | .nil => []
  | .cons es rs => encodeExprs C es :: encodeRows C rs

end

/-! ## Mutual IR decoding (`Expr`, `Exprs`, `Plan`, `Plans`, `Rows`) -/

mutual

/-- Decode a typed `Expr D Γ t` from JSON with explicit recursion `fuel`. -/
def decodeExpr {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) (j : Json) :
    DecodeM (Σ t, Expr D Γ t) :=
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
      let t ← C.decodeTy (← reqField body "ty")
      let v ← decodeOptVal C t (← reqField body "value")
      pure ⟨t, .lit v⟩
    | "call" =>
      onlyFields "a `call` expression" body ["op", "args"]
      let ⟨ts, t, op⟩ ← C.decodeOp (← reqField body "op")
      let es ← decodeExprsTyped C fuel Γ ts (← reqElems (← reqField body "args"))
      pure ⟨t, .call op es⟩
    | "and" =>
      onlyFields "an `and` expression" body ["left", "right"]
      let a ← decodeExprTyped C fuel Γ D.boolTy (← reqField body "left")
      let b ← decodeExprTyped C fuel Γ D.boolTy (← reqField body "right")
      pure ⟨D.boolTy, .and a b⟩
    | "or" =>
      onlyFields "an `or` expression" body ["left", "right"]
      let a ← decodeExprTyped C fuel Γ D.boolTy (← reqField body "left")
      let b ← decodeExprTyped C fuel Γ D.boolTy (← reqField body "right")
      pure ⟨D.boolTy, .or a b⟩
    | "not" =>
      let a ← decodeExprTyped C fuel Γ D.boolTy body
      pure ⟨D.boolTy, .not a⟩
    | "ite" =>
      onlyFields "an `ite` expression" body ["cond", "then", "else"]
      let c ← decodeExprTyped C fuel Γ D.boolTy (← reqField body "cond")
      let ⟨t, a⟩ ← decodeExpr C fuel Γ (← reqField body "then")
      let b ← decodeExprTyped C fuel Γ t (← reqField body "else")
      pure ⟨t, .ite c a b⟩
    | "coalesce" =>
      onlyFields "a `coalesce` expression" body ["first", "second"]
      let ⟨t, a⟩ ← decodeExpr C fuel Γ (← reqField body "first")
      let b ← decodeExprTyped C fuel Γ t (← reqField body "second")
      pure ⟨t, .coalesce a b⟩
    | "isNull" =>
      let ⟨_, a⟩ ← decodeExpr C fuel Γ body
      pure ⟨D.boolTy, .isNull a⟩
    | "eq" =>
      onlyFields "an `eq` expression" body ["left", "right"]
      let ⟨t, a⟩ ← decodeExpr C fuel Γ (← reqField body "left")
      let b ← decodeExprTyped C fuel Γ t (← reqField body "right")
      pure ⟨D.boolTy, .eq a b⟩
    | "notDistinct" =>
      onlyFields "a `notDistinct` expression" body ["left", "right"]
      let ⟨t, a⟩ ← decodeExpr C fuel Γ (← reqField body "left")
      let b ← decodeExprTyped C fuel Γ t (← reqField body "right")
      pure ⟨D.boolTy, .notDistinct a b⟩
    | "scalar" =>
      onlyFields "a `scalar` expression" body ["mode", "plan"]
      let mode ← decodeScalarMode (← reqField body "mode")
      let ⟨s, q⟩ ← decodePlan C fuel Γ (← reqField body "plan")
      match s, q with
      | [t], q => pure ⟨t, .scalar mode q⟩
      | _, _ => throw s!"scalar subquery must have 1 column, got schema {encodeSchema C s}"
    | "quant" =>
      onlyFields "a `quant` expression" body ["quant", "plan", "pred"]
      let q ← decodeQuant (← reqField body "quant")
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "plan")
      let pred ← decodeExprTyped C fuel (.row s :: Γ) D.boolTy (← reqField body "pred")
      pure ⟨D.boolTy, .quant q p pred⟩
    | "opaqueOp" =>
      onlyFields "an `opaqueOp` expression" body ["op", "args"]
      let ⟨ts, t, op⟩ ← decodeOpaqueOp C (← reqField body "op")
      let es ← decodeExprsTyped C fuel Γ ts (← reqElems (← reqField body "args"))
      pure ⟨t, .opaqueOp op es⟩
    | _ => throw s!"unknown expression kind `{tag}`"

/-- Decode an expression and require exact type `t`. -/
def decodeExprTyped {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D)
    (t : D.Ty) (j : Json) : DecodeM (Expr D Γ t) := do
  let ⟨u, e⟩ ← decodeExpr C fuel Γ j
  match D.tyDecEq u t with
  | isTrue h => pure (h ▸ e)
  | isFalse _ => throw s!"expression has type `{C.encodeTy u}`, expected `{C.encodeTy t}`"

/-- Decode an `Exprs D Γ ts` of arbitrary inferred schema `ts`. -/
def decodeExprs {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) :
    List Json → DecodeM (Σ ts, Exprs D Γ ts)
  | [] => pure ⟨[], .nil⟩
  | j :: js => do
    let ⟨t, e⟩ ← decodeExpr C fuel Γ j
    let ⟨ts, es⟩ ← decodeExprs C fuel Γ js
    pure ⟨t :: ts, .cons e es⟩

/-- Decode an `Exprs D Γ ts` with exact expected schema `ts`. -/
def decodeExprsTyped {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) :
    (ts : Schema D) → List Json → DecodeM (Exprs D Γ ts)
  | [], [] => pure .nil
  | t :: ts, j :: js => do
    let e ← decodeExprTyped C fuel Γ t j
    let es ← decodeExprsTyped C fuel Γ ts js
    pure (.cons e es)
  | ts, js => throw s!"expected {ts.length} expressions, got {js.length}"

/-- Decode a typed `Plan D Γ s` from JSON with explicit recursion `fuel`. -/
def decodePlan {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) (j : Json) :
    DecodeM (Σ s, Plan D Γ s) :=
  match fuel with
  | 0 => throw "plan nesting limit exceeded"
  | fuel + 1 => do
    let (tag, body) ← decodeSingle j
    match tag with
    | "scan" =>
      let t ← decodeTable C body
      pure ⟨t.schema, .scan t⟩
    | "values" =>
      onlyFields "a `values` plan" body ["schema", "rows"]
      let s ← decodeSchema C (← reqField body "schema")
      let rs ← decodeRows C fuel Γ s (← reqElems (← reqField body "rows"))
      pure ⟨s, .values rs⟩
    | "filter" =>
      onlyFields "a `filter` plan" body ["input", "pred"]
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "input")
      let e ← decodeExprTyped C fuel (.row s :: Γ) D.boolTy (← reqField body "pred")
      pure ⟨s, .filter p e⟩
    | "project" =>
      onlyFields "a `project` plan" body ["input", "exprs"]
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "input")
      let ⟨s', es⟩ ← decodeExprs C fuel (.row s :: Γ) (← reqElems (← reqField body "exprs"))
      pure ⟨s', .project p es⟩
    | "distinct" =>
      let ⟨s, p⟩ ← decodePlan C fuel Γ body
      pure ⟨s, .distinct p⟩
    | "join" =>
      onlyFields "a `join` plan" body ["kind", "left", "right", "cond"]
      let k ← decodeJoinKind (← reqField body "kind")
      let ⟨a, l⟩ ← decodePlan C fuel Γ (← reqField body "left")
      let ⟨b, r⟩ ← decodePlan C fuel Γ (← reqField body "right")
      let c ← decodeExprTyped C fuel (.row (a ++ b) :: Γ) D.boolTy (← reqField body "cond")
      pure ⟨k.out D a b, .join k l r c⟩
    | "setOp" =>
      onlyFields "a `setOp` plan" body ["op", "all", "left", "right"]
      let op ← decodeSetOp (← reqField body "op")
      let all ← reqBool body "all"
      let ⟨s, l⟩ ← decodePlan C fuel Γ (← reqField body "left")
      let r ← decodePlanTyped C fuel Γ s (← reqField body "right")
      pure ⟨s, .setOp op all l r⟩
    | "limit" =>
      onlyFields "a `limit` plan" body ["input", "order", "fetch", "offset"]
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "input")
      let order ← (← reqElems (← reqField body "order")).mapM (decodeSortKey s)
      let fetch ← reqOptNat body "fetch"
      let offset ← reqNat body "offset"
      pure ⟨s, .limit p order fetch offset⟩
    | "aggregate" =>
      onlyFields "an `aggregate` plan" body ["input", "group", "aggs"]
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "input")
      let ⟨ks, grp⟩ ← decodeGroup s (← reqField body "group")
      let ⟨as, aggs⟩ ← decodeAggCalls C s (← reqElems (← reqField body "aggs"))
      pure ⟨ks ++ as, .aggregate p grp aggs⟩
    | "window" =>
      onlyFields "a `window` plan" body ["input", "calls"]
      let ⟨s, p⟩ ← decodePlan C fuel Γ (← reqField body "input")
      let ⟨ws, calls⟩ ← decodeWinCalls C s (← reqElems (← reqField body "calls"))
      pure ⟨s ++ ws, .window p calls⟩
    | "depJoin" =>
      onlyFields "a `depJoin` plan" body ["kind", "left", "right", "cond"]
      let k ← decodeDepKind (← reqField body "kind")
      let ⟨a, l⟩ ← decodePlan C fuel Γ (← reqField body "left")
      let ⟨b, r⟩ ← decodePlan C fuel (.row a :: Γ) (← reqField body "right")
      let c ← decodeExprTyped C fuel (.row (a ++ b) :: Γ) D.boolTy (← reqField body "cond")
      pure ⟨k.toJoin.out D a b, .depJoin k l r c⟩
    | "letRel" =>
      onlyFields "a `letRel` plan" body ["bound", "body"]
      let ⟨a, b⟩ ← decodePlan C fuel Γ (← reqField body "bound")
      let ⟨s, bd⟩ ← decodePlan C fuel (.rel a :: Γ) (← reqField body "body")
      pure ⟨s, .letRel b bd⟩
    | "letRec" =>
      onlyFields "a `letRec` plan" body ["all", "base", "step", "body"]
      let all ← reqBool body "all"
      let ⟨a, base⟩ ← decodePlan C fuel Γ (← reqField body "base")
      let step ← decodePlanTyped C fuel (.rel a :: Γ) a (← reqField body "step")
      let ⟨s, bd⟩ ← decodePlan C fuel (.rel a :: Γ) (← reqField body "body")
      pure ⟨s, .letRec all base step bd⟩
    | "relRef" =>
      let ⟨s, v⟩ ← relVarOfNat Γ (← body.getNat?)
      pure ⟨s, .relRef v⟩
    | "opaquePlan" =>
      onlyFields "an `opaquePlan` plan" body ["op", "inputs"]
      let ⟨ins, out, op⟩ ← decodeOpaquePlan C (← reqField body "op")
      let ps ← decodePlansTyped C fuel Γ ins (← reqElems (← reqField body "inputs"))
      pure ⟨out, .opaquePlan op ps⟩
    | _ => throw s!"unknown plan kind `{tag}`"

/-- Decode a plan and require exact schema `s`. -/
def decodePlanTyped {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D)
    (s : Schema D) (j : Json) : DecodeM (Plan D Γ s) := do
  have : DecidableEq D.Ty := D.tyDecEq
  let ⟨u, p⟩ ← decodePlan C fuel Γ j
  if h : u = s then pure (h ▸ p)
  else throw s!"plan has schema {encodeSchema C u}, expected {encodeSchema C s}"

/-- Decode a `Plans D Γ ss` with exact expected schemas `ss`. -/
def decodePlansTyped {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) :
    (ss : List (Schema D)) → List Json → DecodeM (Plans D Γ ss)
  | [], [] => pure .nil
  | s :: ss, j :: js => do
    let p ← decodePlanTyped C fuel Γ s j
    let ps ← decodePlansTyped C fuel Γ ss js
    pure (.cons p ps)
  | ss, js => throw s!"expected {ss.length} input plans, got {js.length}"

/-- Decode a `Rows D Γ s` with exact expected schema `s`. -/
def decodeRows {D : Dialect} (C : DialectCodec D) (fuel : Nat) (Γ : Ctx D) (s : Schema D) :
    List Json → DecodeM (Rows D Γ s)
  | [] => pure .nil
  | j :: js => do
    let es ← decodeExprsTyped C fuel Γ s (← reqElems j)
    let rs ← decodeRows C fuel Γ s js
    pure (.cons es rs)

end

end Sqlemma.Api
