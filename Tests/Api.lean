import Api.Handler
import Api.PostgresCodec
import Api.DataFusionCodec

/-!
# `#guard` tests for M7.2 & M8.2 (`RuleGroup`, `verifyTrace`, `expandAt`, `Api.Codec`, `PostgresCodec`, `DataFusionCodec`, `Api.Handler`)
-/

namespace Sqlemma.Tests.Api

open Lean (Json)
open Sqlemma Sqlemma.Api

private abbrev P := Postgres

private def t1 : Table P := ⟨"t1", [.int, .text]⟩
private def t2 : Table P := ⟨"t2", [.int, .bool]⟩

private def scanT1 {Γ : Ctx P} : Plan P Γ [.int, .text] := .scan t1
private def scanT2 {Γ : Ctx P} : Plan P Γ [.int, .bool] := .scan t2

private def litTrue {Γ : Ctx P} : Expr P Γ .bool := .lit (some true)
private def litFalse {Γ : Ctx P} : Expr P Γ .bool := .lit (some false)
private def litInt {Γ : Ctx P} (n : Int) : Expr P Γ .int := .lit (some (Int64.ofInt n))

/-! ## `catalog` rule groups, `verifyTrace`, and `expandAt` -/

-- All 138 catalog entries are present and every `RuleGroup` is populated.
#guard (catalog (D := P) []).length == 138
#guard (catalog (D := P) []).any (·.group == .alwaysWin)
#guard (catalog (D := P) []).any (·.group == .joinReorder)
#guard (catalog (D := P) []).any (·.group == .filterPlacement)
#guard (catalog (D := P) []).any (·.group == .decorrelate)
#guard (catalog (D := P) []).any (·.group == .outerToInner)
#guard (catalog (D := P) []).any (·.group == .setOp)
#guard (catalog (D := P) []).any (·.group == .aggregate)
#guard (catalog (D := P) []).any (·.group == .limit)

-- Multi-step `verifyTrace`: `filter (filter scanT1 TRUE) (NOT (NOT TRUE))` → `scanT1`.
private def vtBefore : Plan P [] [.int, .text] :=
  .filter (.filter scanT1 litTrue) (.not (.not litTrue))

#guard verifyTrace []
  [([.input], "filterTrue"), ([], "notNot"), ([], "filterTrue")]
  vtBefore scanT1 == .certified .equiv

-- `verifyTrace` tracks weakest guarantee: `letRecUnused` on a failing base with empty step
-- certifies `.refinesRemoveErr`, and refuses a potentially diverging recursive CTE.
private def vtRecBefore : Plan P [] [.int, .text] :=
  .letRec true
    (.filter scanT1 (.eq (.call .div (.cons (.lit (some (1 : Int64))) (.cons (.lit (some (0 : Int64))) .nil))) (.lit (some (1 : Int64)))))
    (.values .nil) scanT1

#guard verifyTrace []
  [([], "letRecUnused")]
  vtRecBefore scanT1 == .certified .refinesRemoveErr

private def vtRecDiverge : Plan P [] [.int, .text] :=
  .letRec true scanT1 (.relRef .here) scanT1

#guard match verifyTrace [] [([], "letRecUnused")] vtRecDiverge scanT1 with
  | .failed 0 _ => true
  | _ => false

-- `verifyTrace` failure cases: unknown rule, noMatch, badPath, final mismatch.
#guard match verifyTrace [] [([], "noSuchRule")] vtBefore scanT1 with
  | .failed 0 _ => true
  | _ => false

#guard match verifyTrace [] [([.input], "filterTrue"), ([], "joinComm")] vtBefore scanT1 with
  | .failed 1 _ => true
  | _ => false

#guard match verifyTrace [] [([.left], "filterTrue")] vtBefore scanT1 with
  | .failed 0 _ => true
  | _ => false

#guard match verifyTrace [] [([.input], "filterTrue")] vtBefore scanT1 with
  | .failed 1 _ => true
  | _ => false

-- `expandAt`: group filtering and empty-group (all) expansion.
private def joinPlan : Plan P [] [.int, .text, .int, .bool] :=
  .join .inner scanT1 scanT2 (.eq (.var (.here .here)) (.var (.here (.there (.there .here)))))

#guard (expandAt [] [.joinReorder] [] joinPlan).any (·.rule == "joinComm")
#guard !(expandAt [] [.alwaysWin] [] joinPlan).any (·.rule == "joinComm")
#guard (expandAt [] [] [] joinPlan).any (·.rule == "joinComm")
#guard (expandAt [] [] [.body] joinPlan).isEmpty

/-! ## Lossless bidirectional JSON codec round-trips -/

/-- Round-trip a closed `Plan Postgres [] s` through JSON text and check exact `DecidableEq`. -/
private def roundTripPlan {s : Schema P} (p : Plan P [] s) : Bool :=
  let text := (encodePlan postgresCodec p).compress
  match Json.parse text >>= decodePlan postgresCodec text.length [] with
  | .ok ⟨s', p'⟩ =>
    if h : s' = s then (h ▸ p') == p else false
  | .error _ => false

/-- Round-trip a `Constraint Postgres` through JSON text (encode → parse → decode → re-encode). -/
private def roundTripConstraint (c : Constraint P) : Bool :=
  let text := (encodeConstraint postgresCodec c).compress
  match Json.parse text >>= decodeConstraint postgresCodec with
  | .ok c' => (encodeConstraint postgresCodec c').compress == text
  | .error _ => false

-- 1. `scan`
#guard roundTripPlan scanT1

-- 2. `values` exercising every `Postgres.Ty` (including `-0.0`, `NaN`, `bpchar` spaces, `numeric` scale & specials, `interval`, `NULL`)
private def allTypesSchema : Schema P :=
  [.int, .int2, .int4, .text, .bool, .float4, .real, .bpchar, .numeric,
   .date, .time, .timestamp, .timestamptz, .interval]

private def allTypesValues : Plan P [] allTypesSchema :=
  .values (.cons
    (.cons (.lit (some (Int64.ofInt (-42))))
    (.cons (.lit (some (Int16.ofInt 7)))
    (.cons (.lit (some (Int32.ofInt 1000)))
    (.cons (.lit (some "hello"))
    (.cons (.lit (some true))
    (.cons (.lit (some (-0.0 : Float32)))
    (.cons (.lit (some (-0.0 : Float)))
    (.cons (.lit (some "a   "))
    (.cons (.lit (some (.finite 100 2)))
    (.cons (.lit (some (123 : Int)))
    (.cons (.lit (some (45000000 : Int)))
    (.cons (.lit (some (999999 : Int)))
    (.cons (.lit (some (-500000 : Int)))
    (.cons (.lit (some ⟨1, 2, 300⟩)) .nil))))))))))))))
    (.cons
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit (some (Float32.ofBits 0x7fc00000)))
      (.cons (.lit (some (Float.ofBits 0x7ff8000000000000)))
      (.cons (.lit none)
      (.cons (.lit (some .posInf))
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none) .nil))))))))))))))
      .nil))

#guard roundTripPlan allTypesValues

-- 3. `filter` with `and`, `or`, `not`, `ite`, `coalesce`, `isNull`, `eq`, `notDistinct`, `call` (simple & parameterized), `scalar`, `quant`
private def richFilter : Plan P [] [.int, .text] :=
  let c0 : Expr P [.row [.int, .text]] .int := .var (.here .here)
  let c1 : Expr P [.row [.int, .text]] .text := .var (.here (.there .here))
  let pred : Expr P [.row [.int, .text]] .bool :=
    .and
      (.or (.eq c0 (.coalesce (.call .add (.cons c0 (.cons (litInt 1) .nil))) (litInt 0)))
           (.notDistinct c1 (.ite (.isNull c0) (.lit (some "x")) c1)))
      (.and
        (.call (.lt .int) (.cons c0 (.cons (.scalar .errorOnMany (.project scanT2 (.cons (.var (.here .here)) .nil))) .nil)))
        (.not (.quant .any scanT2 (.eq (.var (.here .here)) (.var (.there (.here .here)))))))
  .filter scanT1 pred

#guard roundTripPlan richFilter

-- 4. `project`, `distinct`, `join`, `setOp`, `limit`
private def richProject : Plan P [] [.int, .bpchar, .numeric] :=
  .project scanT1
    (.cons (.var (.here .here))
    (.cons (.call (.padBpchar 5) (.cons (.call .textToBpchar (.cons (.var (.here (.there .here))) .nil)) .nil))
    (.cons (.call (.castNumeric 10 2) (.cons (.call .intToNumeric (.cons (.var (.here .here)) .nil)) .nil))
      .nil)))

#guard roundTripPlan richProject
#guard roundTripPlan (.distinct scanT1)
#guard roundTripPlan joinPlan
#guard roundTripPlan (.join .left scanT1 scanT2 litTrue)
#guard roundTripPlan (.join .semi scanT1 scanT2 litTrue)
#guard roundTripPlan (.join .mark scanT1 scanT2 litTrue)
#guard roundTripPlan (.setOp .union true scanT1 scanT1)
#guard roundTripPlan (.setOp .except false scanT1 scanT1)
#guard roundTripPlan (.limit scanT1 [⟨.int, .here, true, false⟩, ⟨.text, .there .here, false, true⟩] (some 10) 5)
#guard roundTripPlan (.limit scanT1 [] none 0)

-- 5. `aggregate` (both `scalar` and `keys`, with `distinct`, `filter`, `order`, `countStar`, `count`, `min`, `stat4`)
private def richAggScalar : Plan P [] [.int, .int, .text] :=
  .aggregate scanT1 .scalar
    (.cons { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.int], op := .count .int, argCols := .cons .here .nil, distinct := true, filter := none, order := [⟨.int, .here, false, false⟩] }
    (.cons { args := [.text], op := .min .text, argCols := .cons (.there .here) .nil, distinct := false, filter := none, order := [] }
      .nil)))

private def richAggKeys : Plan P [] [.int, .numeric] :=
  .aggregate scanT2 (.keys (.cons .here .nil))
    (.cons { args := [.int], op := .stat8 .stddevSamp, argCols := .cons .here .nil,
             distinct := false, filter := some (.there .here), order := [] } .nil)

#guard roundTripPlan richAggScalar
#guard roundTripPlan richAggKeys

-- 6. `window` (`rowNumber`, `rank`, `denseRank`, `agg`, `rows` and `range` frames)
private def richWindow : Plan P [] [.int, .bool, .int, .int, .int, .int] :=
  .window scanT2
    (.cons { fn := .rowNumber, partSchema := [.int], partitionBy := .cons .here .nil,
             orderBy := [⟨.bool, .there .here, false, true⟩],
             frame := .rows .unboundedPreceding .currentRow }
    (.cons { fn := .rank, partSchema := [], partitionBy := .nil, orderBy := [],
             frame := .rows (.preceding 2) (.following 3) }
    (.cons { fn := .denseRank, partSchema := [], partitionBy := .nil, orderBy := [],
             frame := .range .unboundedPreceding .unboundedFollowing }
    (.cons { fn := .agg .countStar .nil (some (.there .here)),
             partSchema := [], partitionBy := .nil, orderBy := [],
             frame := .range .currentRow .currentRow }
      .nil))))

#guard roundTripPlan richWindow

-- 7. `depJoin`, `letRel`, `letRec`, `relRef`
private def richDepJoin : Plan P [] [.int, .text, .int, .bool] :=
  .depJoin .left scanT1
    (.filter scanT2 (.eq (.var (.here .here)) (.var (.there (.here .here)))))
    litTrue

private def richLetRel : Plan P [] [.int, .text] :=
  .letRel scanT1 (.setOp .union true (.relRef .here) (.relRef .here))

private def richLetRec : Plan P [] [.int, .text] :=
  .letRec false scanT1 (.filter (.relRef .here) litFalse) (.relRef .here)

#guard roundTripPlan richDepJoin
#guard roundTripPlan richLetRel
#guard roundTripPlan richLetRec

-- 8. `opaqueOp` and `opaquePlan` (preserving `payload` and all semantic flags)
private def sampleOpaqueOp : OpaqueOp P [.int, .text] .bool :=
  { name := "my_udf", payload := "v1:custom-bytes", errorFree := true, strict := true, deterministic := false }

private def sampleOpaquePlan : OpaquePlan P [[.int, .text], [.int, .bool]] [.int] :=
  { name := "custom_hash_probe", payload := "{\"buckets\":64}", errorFree := false, deterministic := true }

private def richOpaque : Plan P [] [.int] :=
  .opaquePlan sampleOpaquePlan
    (.cons (.filter scanT1 (.opaqueOp sampleOpaqueOp (.cons (.var (.here .here)) (.cons (.var (.here (.there .here))) .nil))))
    (.cons scanT2 .nil))

#guard roundTripPlan richOpaque

-- 9. `Constraint`s (`notNull`, `unique`, `primaryKey`, `foreignKey`)
#guard roundTripConstraint (.notNull t1 .here)
#guard roundTripConstraint (.unique t1 (.cons .here .nil) true)
#guard roundTripConstraint (.primaryKey t1 (.cons .here (.cons (.there .here) .nil)))
#guard roundTripConstraint (.foreignKey t2 t1 (.cons .here .nil) (.cons .here .nil))

/-! ## `handleLine` tests for all 7 API endpoints + error rejection -/

private def parseObj (s : String) : Option Json :=
  match Json.parse s with
  | .ok j => some j
  | .error _ => none

private def fieldEq (j : Json) (k : String) (v : Json) : Bool :=
  match j.getObjVal? k with
  | .ok x => x == v
  | .error _ => false

private def scanT1Closed : Plan P [] [.int, .text] := scanT1
private def scanT2Closed : Plan P [] [.int, .bool] := scanT2

-- 1. `hello`
#guard match parseObj (handleLine postgresCodec "{\"op\":\"hello\"}") with
  | some j =>
    match j.getObjVal? "hello" with
    | .ok h =>
      fieldEq h "apiVersion" (.num 1) &&
      fieldEq h "dialect" (.str "postgres") &&
      fieldEq h "ruleCount" (.num 138)
    | .error _ => false
  | none => false

-- 2. `catalog`
#guard match parseObj (handleLine postgresCodec "{\"op\":\"catalog\"}") with
  | some j =>
    match j.getObjVal? "catalog" >>= (·.getArr?) with
    | .ok arr => arr.size == 138 && arr.all fun item =>
      (item.getObjVal? "name").isOk && (item.getObjVal? "group").isOk
    | .error _ => false
  | none => false

-- 3. `normalize`
private def normReq : String :=
  (Json.mkObj [
    ("op", .str "normalize"),
    ("constraints", .arr #[]),
    ("plan", encodePlan postgresCodec vtBefore),
    ("level", .str "equiv"),
    ("fuel", .num 20)]).compress

#guard match parseObj (handleLine postgresCodec normReq) with
  | some j =>
    match j.getObjVal? "normalized" with
    | .ok n =>
      fieldEq n "plan" (encodePlan postgresCodec scanT1Closed) &&
      fieldEq n "guarantee" (.str "equiv") &&
      (match n.getObjVal? "analyses" with
       | .ok a => fieldEq a "errorFree" (.bool true) &&
                  fieldEq a "deterministic" (.bool true)
       | .error _ => false) &&
      (match n.getObjVal? "trace" >>= (·.getArr?) with
       | .ok arr => !arr.isEmpty
       | .error _ => false)
    | .error _ => false
  | none => false

-- 4. `checkEquiv`: equal, unknown, and schema mismatch
private def equivEqualReq : String :=
  (Json.mkObj [
    ("op", .str "checkEquiv"),
    ("constraints", .arr #[]),
    ("planA", encodePlan postgresCodec vtBefore),
    ("planB", encodePlan postgresCodec scanT1Closed),
    ("fuel", .num 20)]).compress

private def equivUnknownReq : String :=
  (Json.mkObj [
    ("op", .str "checkEquiv"),
    ("constraints", .arr #[]),
    ("planA", encodePlan postgresCodec scanT1Closed),
    ("planB", encodePlan postgresCodec (.distinct scanT1Closed)),
    ("fuel", .num 20)]).compress

private def equivMismatchReq : String :=
  (Json.mkObj [
    ("op", .str "checkEquiv"),
    ("constraints", .arr #[]),
    ("planA", encodePlan postgresCodec scanT1Closed),
    ("planB", encodePlan postgresCodec scanT2Closed),
    ("fuel", .num 20)]).compress

#guard match parseObj (handleLine postgresCodec equivEqualReq) with
  | some j =>
    match j.getObjVal? "equiv" with
    | .ok e => fieldEq e "result" (.str "equal")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec equivUnknownReq) with
  | some j =>
    match j.getObjVal? "equiv" with
    | .ok e => fieldEq e "result" (.str "unknown")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec equivMismatchReq) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

-- 5. `applyAt`: applied, noMatch, badPath, unknown rule
private def applyReq (path : Path) (rule : String) : String :=
  (Json.mkObj [
    ("op", .str "applyAt"),
    ("constraints", .arr #[]),
    ("plan", encodePlan postgresCodec vtBefore),
    ("path", encodePath path),
    ("rule", .str rule)]).compress

#guard match parseObj (handleLine postgresCodec (applyReq [.input] "filterTrue")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "applied") &&
               fieldEq a "guarantee" (.str "equiv")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec (applyReq [] "joinComm")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "noMatch")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec (applyReq [.left] "filterTrue")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "badPath")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec (applyReq [] "noSuchRule")) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

-- 6. `verifyTrace`: certified and failed
private def verifyOkReq : String :=
  (Json.mkObj [
    ("op", .str "verifyTrace"),
    ("constraints", .arr #[]),
    ("before", encodePlan postgresCodec vtBefore),
    ("after", encodePlan postgresCodec scanT1Closed),
    ("trace", .arr #[
      Json.mkObj [("path", encodePath [.input]), ("rule", .str "filterTrue")],
      Json.mkObj [("path", encodePath []), ("rule", .str "notNot")],
      Json.mkObj [("path", encodePath []), ("rule", .str "filterTrue")]])]).compress

private def verifyFailReq : String :=
  (Json.mkObj [
    ("op", .str "verifyTrace"),
    ("constraints", .arr #[]),
    ("before", encodePlan postgresCodec vtBefore),
    ("after", encodePlan postgresCodec scanT1Closed),
    ("trace", .arr #[
      Json.mkObj [("path", encodePath [.input]), ("rule", .str "filterTrue")]])]).compress

#guard match parseObj (handleLine postgresCodec verifyOkReq) with
  | some j =>
    match j.getObjVal? "verified" with
    | .ok v => fieldEq v "verdict" (.str "certified") &&
               fieldEq v "guarantee" (.str "equiv")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine postgresCodec verifyFailReq) with
  | some j =>
    match j.getObjVal? "verified" with
    | .ok v => fieldEq v "verdict" (.str "failed") &&
               fieldEq v "step" (.num 1)
    | .error _ => false
  | none => false

-- 7. `expand`: group filtering
private def expandReq (groups : List RuleGroup) : String :=
  (Json.mkObj [
    ("op", .str "expand"),
    ("constraints", .arr #[]),
    ("plan", encodePlan postgresCodec joinPlan),
    ("path", encodePath []),
    ("groups", .arr (groups.map encodeRuleGroup).toArray)]).compress

#guard match parseObj (handleLine postgresCodec (expandReq [.joinReorder])) with
  | some j =>
    match j.getObjVal? "expanded" >>= (·.getObjVal? "moves") >>= (·.getArr?) with
    | .ok arr => arr.any fun m =>
      fieldEq m "rule" (.str "joinComm") &&
      fieldEq m "group" (.str "joinReorder")
    | .error _ => false
  | none => false

-- 8. Malformed JSON, unknown op, and unknown field rejection
#guard match parseObj (handleLine postgresCodec "{not valid json") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

#guard match parseObj (handleLine postgresCodec "{\"op\":\"bogus\"}") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

#guard match parseObj (handleLine postgresCodec "{\"op\":\"hello\",\"extra\":1}") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

/-! ## `DataFusion` `dataFusionCodec` round-trips and `handleLine` tests (M8.2) -/

private abbrev DF := DataFusion

/-- Round-trip a closed `Plan DataFusion [] s` through JSON text and check exact `DecidableEq`. -/
private def roundTripDFPlan {s : Schema DF} (p : Plan DF [] s) : Bool :=
  let text := (encodePlan dataFusionCodec p).compress
  match Json.parse text >>= decodePlan dataFusionCodec text.length [] with
  | .ok ⟨s', p'⟩ =>
    if h : s' = s then (h ▸ p') == p else false
  | .error _ => false

/-- Round-trip a `Constraint DataFusion` through JSON text. -/
private def roundTripDFConstraint (c : Constraint DF) : Bool :=
  let text := (encodeConstraint dataFusionCodec c).compress
  match Json.parse text >>= decodeConstraint dataFusionCodec with
  | .ok c' => (encodeConstraint dataFusionCodec c').compress == text
  | .error _ => false

-- 1. `values` exercising all 15 `DataFusion.Ty` values including `-0.0`, `NaN`, `+Inf`, `Decimal128`,
--    `int8..int64`, `uint8..uint64`, `date32`, `timestamp`, `utf8`, `bool`, and `NULL`s.
private def dfAllTypesSchema : Schema DF :=
  [.bool, .int8, .int16, .int32, .int64,
   .uint8, .uint16, .uint32, .uint64,
   .float32, .float64, .utf8, .decimal128, .date32, .timestamp]

private def dfAllTypesValues : Plan DF [] dfAllTypesSchema :=
  .values (.cons
    (.cons (.lit (some true))
    (.cons (.lit (some (Int8.ofInt (-128))))
    (.cons (.lit (some (Int16.ofInt (-32000))))
    (.cons (.lit (some (Int32.ofInt (-100000))))
    (.cons (.lit (some (Int64.ofInt (-9000000000))))
    (.cons (.lit (some (UInt8.ofNat 255)))
    (.cons (.lit (some (UInt16.ofNat 65535)))
    (.cons (.lit (some (UInt32.ofNat 4000000000)))
    (.cons (.lit (some (UInt64.ofNat 18446744073709551615)))
    (.cons (.lit (some (-0.0 : Float32)))
    (.cons (.lit (some (-0.0 : Float)))
    (.cons (.lit (some "arrow-utf8"))
    (.cons (.lit (some ⟨-123456, 3⟩))
    (.cons (.lit (some (Int32.ofInt 19723)))
    (.cons (.lit (some (Int64.ofInt 1700000000000000))) .nil)))))))))))))))
    (.cons
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit none)
      (.cons (.lit (some (Float32.ofBits 0x7fc00000)))
      (.cons (.lit (some (Float.ofBits 0x7ff8000000000000)))
      (.cons (.lit none)
      (.cons (.lit (some ⟨0, 0⟩))
      (.cons (.lit none)
      (.cons (.lit none) .nil)))))))))))))))
      (.cons
        (.cons (.lit (some false))
        (.cons (.lit (some (Int8.ofInt 127)))
        (.cons (.lit (some (Int16.ofInt 32767)))
        (.cons (.lit (some (Int32.ofInt 2147483647)))
        (.cons (.lit (some (Int64.ofInt 9223372036854775807)))
        (.cons (.lit (some (UInt8.ofNat 0)))
        (.cons (.lit (some (UInt16.ofNat 0)))
        (.cons (.lit (some (UInt32.ofNat 0)))
        (.cons (.lit (some (UInt64.ofNat 0)))
        (.cons (.lit (some (Float32.ofBits 0x7f800000)))
        (.cons (.lit (some (Float.ofBits 0x7ff0000000000000)))
        (.cons (.lit (some ""))
        (.cons (.lit (some ⟨999999999999999999999999999999, 10⟩))
        (.cons (.lit (some (Int32.ofInt (-100))))
        (.cons (.lit (some (Int64.ofInt (-5000000)))) .nil)))))))))))))))
        .nil)))

#guard roundTripDFPlan dfAllTypesValues

-- 2. `DataFusion.Op`s (comparisons, int/uint, float, decimal, string, cast) and `AggOp`s
private def dfTbl : Table DF := ⟨"df_t", [.int32, .uint64, .float64, .decimal128, .utf8, .bool]⟩
private def dfScan {Γ : Ctx DF} : Plan DF Γ [.int32, .uint64, .float64, .decimal128, .utf8, .bool] :=
  .scan dfTbl

private def dfRichOps : Plan DF [] [.int32, .uint64, .float64, .decimal128, .utf8, .bool] :=
  let cI32 : Expr DF [.row dfTbl.schema] .int32 := .var (.here .here)
  let cU64 : Expr DF [.row dfTbl.schema] .uint64 := .var (.here (.there .here))
  let cF64 : Expr DF [.row dfTbl.schema] .float64 := .var (.here (.there (.there .here)))
  let cDec : Expr DF [.row dfTbl.schema] .decimal128 := .var (.here (.there (.there (.there .here))))
  let cStr : Expr DF [.row dfTbl.schema] .utf8 := .var (.here (.there (.there (.there (.there .here)))))
  let cBool : Expr DF [.row dfTbl.schema] .bool := .var (.here (.there (.there (.there (.there (.there .here))))))
  .project dfScan
    (.cons (.call (.addInt .i32) (.cons (.call (.absInt .i32) (.cons (.call (.negInt .i32) (.cons cI32 .nil)) .nil))
                                        (.cons (.call (.divInt .i32) (.cons cI32 (.cons (.lit (some (Int32.ofInt 2))) .nil))) .nil)))
    (.cons (.call (.modInt .u64) (.cons (.call (.mulInt .u64) (.cons cU64 (.cons (.lit (some (UInt64.ofNat 3))) .nil)))
                                        (.cons (.lit (some (UInt64.ofNat 5))) .nil)))
    (.cons (.call (.divFloat .f64) (.cons (.call (.negFloat .f64) (.cons (.call (.absFloat .f64) (.cons cF64 .nil)) .nil))
                                          (.cons (.call (.cast .int32 .float64) (.cons cI32 .nil)) .nil)))
    (.cons (.call .addDec (.cons (.call .negDec (.cons cDec .nil)) (.cons (.call .absDec (.cons cDec .nil)) .nil)))
    (.cons (.call .concat (.cons (.call .upper (.cons cStr .nil)) (.cons (.call .lower (.cons cStr .nil)) .nil)))
    (.cons (.and cBool (.call (.lt .float64) (.cons cF64 (.cons (.lit (some (1.0 : Float))) .nil))))
      .nil))))))

#guard roundTripDFPlan dfRichOps

private def dfRichAgg : Plan DF [] [.int64, .int64, .int64, .uint64, .float64, .decimal128, .float64, .float64, .utf8, .int32] :=
  .aggregate dfScan .scalar
    (.cons { args := [], op := .countStar, argCols := .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.int32], op := .count .int32, argCols := .cons .here .nil, distinct := true, filter := none, order := [] }
    (.cons { args := [.int32], op := .sumInt .i32, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.uint64], op := .sumInt .u64, argCols := .cons (.there .here) .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.float64], op := .sumFloat .f64, argCols := .cons (.there (.there .here)) .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.decimal128], op := .sumDec, argCols := .cons (.there (.there (.there .here))) .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.int32], op := .avgInt .i32, argCols := .cons .here .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.float64], op := .avgFloat .f64, argCols := .cons (.there (.there .here)) .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.utf8], op := .min .utf8, argCols := .cons (.there (.there (.there (.there .here)))) .nil, distinct := false, filter := none, order := [] }
    (.cons { args := [.int32], op := .max .int32, argCols := .cons .here .nil, distinct := false,
             filter := some (.there (.there (.there (.there (.there .here))))), order := [] }
      .nil))))))))))

#guard roundTripDFPlan dfRichAgg

-- 3. `opaqueOp`, `opaquePlan`, `window` (with `rankTy = .uint64`), and `Constraint` on `DataFusion`
private def dfOpaqueOp : OpaqueOp DF [.float64, .utf8] .bool :=
  { name := "df.udf_match", payload := "arrow-v1", errorFree := true, strict := true, deterministic := true }

private def dfOpaquePlan : OpaquePlan DF [dfTbl.schema] [.uint64] :=
  { name := "df.parquet_exec", payload := "row_groups=4", errorFree := true, deterministic := true }

private def dfRichOpaque : Plan DF [] [.uint64] :=
  .opaquePlan dfOpaquePlan
    (.cons (.filter dfScan (.opaqueOp dfOpaqueOp
      (.cons (.var (.here (.there (.there .here))))
      (.cons (.var (.here (.there (.there (.there (.there .here)))))) .nil)))) .nil)

#guard roundTripDFPlan dfRichOpaque
#guard roundTripDFConstraint (.primaryKey dfTbl (.cons .here .nil))

-- 4. `handleLine dataFusionCodec`: `hello` reports `"dialect": "datafusion"` and `ruleCount: 100`
#guard match parseObj (handleLine dataFusionCodec "{\"op\":\"hello\"}") with
  | some j =>
    match j.getObjVal? "hello" with
    | .ok h =>
      fieldEq h "apiVersion" (.num 1) &&
      fieldEq h "dialect" (.str "datafusion") &&
      fieldEq h "ruleCount" (.num 138)
    | .error _ => false
  | none => false

-- 5. `handleLine dataFusionCodec`: `normalize` splits `filter` on `float64` division at `.equiv`
--    (non-trapping IEEE-754 float division has `opErrorFree = true` in `DataFusion`),
--    while `int32` division stays unsplit at `.equiv`.
private def dfDivTbl : Table DF := ⟨"nums", [.float64, .float64, .int32, .int32]⟩

private def dfFloatDivFilter : Plan DF [] dfDivTbl.schema :=
  let f0 : Expr DF [.row dfDivTbl.schema] .float64 := .var (.here .here)
  let f1 : Expr DF [.row dfDivTbl.schema] .float64 := .var (.here (.there .here))
  let p1 : Expr DF [.row dfDivTbl.schema] .bool :=
    .call (.gt .float64) (.cons f0 (.cons (.lit (some (0.0 : Float))) .nil))
  let p2 : Expr DF [.row dfDivTbl.schema] .bool :=
    .call (.gt .float64) (.cons (.call (.divFloat .f64) (.cons f0 (.cons f1 .nil)))
                                (.cons (.lit (some (1.0 : Float))) .nil))
  .filter (.scan dfDivTbl) (.and p1 p2)

private def dfIntDivFilter : Plan DF [] dfDivTbl.schema :=
  let i0 : Expr DF [.row dfDivTbl.schema] .int32 := .var (.here (.there (.there .here)))
  let i1 : Expr DF [.row dfDivTbl.schema] .int32 := .var (.here (.there (.there (.there .here))))
  let p1 : Expr DF [.row dfDivTbl.schema] .bool :=
    .call (.gt .int32) (.cons i0 (.cons (.lit (some (Int32.ofInt 0))) .nil))
  let p2 : Expr DF [.row dfDivTbl.schema] .bool :=
    .call (.gt .int32) (.cons (.call (.divInt .i32) (.cons i0 (.cons i1 .nil)))
                              (.cons (.lit (some (Int32.ofInt 1))) .nil))
  .filter (.scan dfDivTbl) (.and p1 p2)

private def dfNormReq {s : Schema DF} (p : Plan DF [] s) : String :=
  (Json.mkObj [
    ("op", .str "normalize"),
    ("constraints", .arr #[]),
    ("plan", encodePlan dataFusionCodec p),
    ("level", .str "equiv"),
    ("fuel", .num 20)]).compress

#guard match parseObj (handleLine dataFusionCodec (dfNormReq dfFloatDivFilter)) with
  | some j =>
    match j.getObjVal? "normalized" with
    | .ok n =>
      fieldEq n "guarantee" (.str "equiv") &&
      (match n.getObjVal? "trace" >>= (·.getArr?) with
       | .ok arr => arr.any fun step => fieldEq step "rule" (.str "filterSplit")
       | .error _ => false)
    | .error _ => false
  | none => false

#guard match parseObj (handleLine dataFusionCodec (dfNormReq dfIntDivFilter)) with
  | some j =>
    match j.getObjVal? "normalized" with
    | .ok n =>
      fieldEq n "plan" (encodePlan dataFusionCodec dfIntDivFilter) &&
      (match n.getObjVal? "trace" >>= (·.getArr?) with
       | .ok arr => arr.isEmpty
       | .error _ => false)
    | .error _ => false
  | none => false

-- 6. `handleLine dataFusionCodec`: `verifyTrace` and `expand`
private def dfVtBefore : Plan DF [] dfDivTbl.schema :=
  .filter (.filter (.scan dfDivTbl) (.lit (some true))) (.not (.not (.lit (some true))))

private def dfVerifyReq : String :=
  (Json.mkObj [
    ("op", .str "verifyTrace"),
    ("constraints", .arr #[]),
    ("before", encodePlan dataFusionCodec dfVtBefore),
    ("after", encodePlan dataFusionCodec (.scan dfDivTbl : Plan DF [] dfDivTbl.schema)),
    ("trace", .arr #[
      Json.mkObj [("path", encodePath [.input]), ("rule", .str "filterTrue")],
      Json.mkObj [("path", encodePath []), ("rule", .str "notNot")],
      Json.mkObj [("path", encodePath []), ("rule", .str "filterTrue")]])]).compress

#guard match parseObj (handleLine dataFusionCodec dfVerifyReq) with
  | some j =>
    match j.getObjVal? "verified" with
    | .ok v => fieldEq v "verdict" (.str "certified") &&
               fieldEq v "guarantee" (.str "equiv")
    | .error _ => false
  | none => false

private def dfJoinPlan : Plan DF [] (dfDivTbl.schema ++ dfDivTbl.schema) :=
  .join .inner (.scan dfDivTbl) (.scan dfDivTbl) (.lit (some true))

private def dfExpandReq : String :=
  (Json.mkObj [
    ("op", .str "expand"),
    ("constraints", .arr #[]),
    ("plan", encodePlan dataFusionCodec dfJoinPlan),
    ("path", encodePath []),
    ("groups", .arr #[encodeRuleGroup .joinReorder])]).compress

#guard match parseObj (handleLine dataFusionCodec dfExpandReq) with
  | some j =>
    match j.getObjVal? "expanded" >>= (·.getObjVal? "moves") >>= (·.getArr?) with
    | .ok arr => arr.any fun m =>
      fieldEq m "rule" (.str "joinComm") &&
      fieldEq m "group" (.str "joinReorder")
    | .error _ => false
  | none => false

/-! ## `exec` endpoint tests (`postgresCodec` and `dataFusionCodec`) -/

private def execReq {D : Dialect} (C : DialectCodec D) (tables : List Json)
    {s : Schema D} (p : Plan D [] s) : String :=
  (Json.mkObj [
    ("op", .str "exec"),
    ("tables", .arr tables.toArray),
    ("plan", encodePlan C p)]).compress

-- 1. Postgres `exec`: normal rows with filter (`status: "ok"`, `errorFree: true`)
private def pgExecTable : Json :=
  Json.mkObj [
    ("name", .str "t1"),
    ("schema", .arr #[.str "int", .str "text"]),
    ("rows", .arr #[
      .arr #[.num 1, .str "a"],
      .arr #[.num 2, .null],
      .arr #[.num 3, .str "c"]])]

private def pgExecFilterPlan : Plan P [] [.int, .text] :=
  .filter scanT1 (.call (.gt .int) (.cons (.var (.here .here)) (.cons (litInt 1) .nil)))

#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [pgExecTable] pgExecFilterPlan)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "ok") &&
      fieldEq e "errorFree" (.bool true) &&
      fieldEq e "rows" (.arr #[.arr #[.num 2, .null], .arr #[.num 3, .str "c"]])
    | .error _ => false
  | none => false

-- 2. Postgres `exec`: `int4` div-by-zero → `status: "runtimeError"`, `errorFree: false`
private def pgDivTbl : Table P := ⟨"d", [.int4, .int4]⟩

private def pgDivTableJson : Json :=
  Json.mkObj [
    ("name", .str "d"),
    ("schema", .arr #[.str "int4", .str "int4"]),
    ("rows", .arr #[.arr #[.num 10, .num 0]])]

private def pgDivPlan : Plan P [] [.int4] :=
  .project (.scan pgDivTbl)
    (.cons (.call .div4 (.cons (.var (.here .here)) (.cons (.var (.here (.there .here))) .nil))) .nil)

#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [pgDivTableJson] pgDivPlan)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "runtimeError") &&
      fieldEq e "errorFree" (.bool false)
    | .error _ => false
  | none => false

-- 3. Postgres `exec`: `opaqueOp` → `status: "opaqueOp"`, `errorFree: true` (since `sampleOpaqueOp.errorFree = true`)
private def pgOpaqueExecPlan : Plan P [] [.int, .text] :=
  .filter scanT1 (.opaqueOp sampleOpaqueOp
    (.cons (.var (.here .here)) (.cons (.var (.here (.there .here))) .nil)))

#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [pgExecTable] pgOpaqueExecPlan)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "opaqueOp") &&
      fieldEq e "errorFree" (.bool true)
    | .error _ => false
  | none => false

-- 4. DataFusion `exec`: normal rows with non-trapping `float64` `1.0 / 0.0` → `status: "ok"`, `errorFree: true`
private def dfDivDataJson : Json :=
  Json.mkObj [
    ("name", .str "nums"),
    ("schema", .arr #[.str "float64", .str "float64", .str "int32", .str "int32"]),
    ("rows", .arr #[
      .arr #[encodeNat (1.0 : Float).toBits.toNat, encodeNat (0.0 : Float).toBits.toNat, .num 10, .num 2],
      .arr #[encodeNat (6.0 : Float).toBits.toNat, encodeNat (2.0 : Float).toBits.toNat, .num 9, .num 3]])]

private def dfFloatDivProj : Plan DF [] [.float64] :=
  .project (.scan dfDivTbl)
    (.cons (.call (.divFloat .f64)
      (.cons (.var (.here .here)) (.cons (.var (.here (.there .here))) .nil))) .nil)

#guard match parseObj (handleLine dataFusionCodec (execReq dataFusionCodec [dfDivDataJson] dfFloatDivProj)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "ok") &&
      fieldEq e "errorFree" (.bool true) &&
      fieldEq e "rows" (.arr #[
        .arr #[encodeNat (1.0 / 0.0 : Float).toBits.toNat],
        .arr #[encodeNat (3.0 : Float).toBits.toNat]])
    | .error _ => false
  | none => false

-- 5. DataFusion `exec`: `int32` division on safe rows (`status: "ok"`, `errorFree: false`)
private def dfIntDivProj : Plan DF [] [.int32] :=
  .project (.scan dfDivTbl)
    (.cons (.call (.divInt .i32)
      (.cons (.var (.here (.there (.there .here))))
        (.cons (.var (.here (.there (.there (.there .here))))) .nil))) .nil)

#guard match parseObj (handleLine dataFusionCodec (execReq dataFusionCodec [dfDivDataJson] dfIntDivProj)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "ok") &&
      fieldEq e "errorFree" (.bool false) &&
      fieldEq e "rows" (.arr #[.arr #[.num 5], .arr #[.num 3]])
    | .error _ => false
  | none => false

-- 6. DataFusion `exec`: `int32` div-by-zero → `status: "runtimeError"`, `errorFree: false`
private def dfIntDivZeroJson : Json :=
  Json.mkObj [
    ("name", .str "nums"),
    ("schema", .arr #[.str "float64", .str "float64", .str "int32", .str "int32"]),
    ("rows", .arr #[
      .arr #[encodeNat (1.0 : Float).toBits.toNat, encodeNat (2.0 : Float).toBits.toNat, .num 10, .num 0]])]

#guard match parseObj (handleLine dataFusionCodec (execReq dataFusionCodec [dfIntDivZeroJson] dfIntDivProj)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "runtimeError") &&
      fieldEq e "errorFree" (.bool false)
    | .error _ => false
  | none => false

-- 7. DataFusion `exec`: `opaqueOp` → `status: "opaqueOp"`, `errorFree: true`
private def dfOpaqueExecPlan : Plan DF [] dfTbl.schema :=
  .filter dfScan (.opaqueOp dfOpaqueOp
    (.cons (.var (.here (.there (.there .here))))
      (.cons (.var (.here (.there (.there (.there (.there .here)))))) .nil)))

private def dfTblDataJson : Json :=
  Json.mkObj [
    ("name", .str "df_t"),
    ("schema", .arr #[.str "int32", .str "uint64", .str "float64", .str "decimal128", .str "utf8", .str "bool"]),
    ("rows", .arr #[
      .arr #[.num 1, .num 2, encodeNat (1.5 : Float).toBits.toNat, Json.mkObj [("coeff", .num 10), ("scale", .num 1)], .str "hi", .bool true]])]

#guard match parseObj (handleLine dataFusionCodec (execReq dataFusionCodec [dfTblDataJson] dfOpaqueExecPlan)) with
  | some j =>
    match j.getObjVal? "exec" with
    | .ok e =>
      fieldEq e "status" (.str "opaqueOp") &&
      fieldEq e "errorFree" (.bool true)
    | .error _ => false
  | none => false

-- 8. `exec`: strict table dataset validation rejects wrong row arity and unknown fields
#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [
    Json.mkObj [("name", .str "t1"), ("schema", .arr #[.str "int", .str "text"]), ("rows", .arr #[.arr #[.num 1]])]] scanT1Closed)) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [
    Json.mkObj [("name", .str "t1"), ("schema", .arr #[.str "int", .str "text"]), ("rows", .arr #[]), ("extra", .num 1)]] scanT1Closed)) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

-- 9. Codec value and operator bounds validation (M5)
#guard !(PostgresCodec.decodeVal .time (.num (-1))).isOk
#guard !(PostgresCodec.decodeVal .time (.num 86400000001)).isOk
#guard (PostgresCodec.decodeVal .time (.num 0)).isOk
#guard !(PostgresCodec.decodeVal .date (.num (-999999999999))).isOk
#guard !(PostgresCodec.decodeVal .timestamp (.num (-99999999999999999999))).isOk
#guard !(PostgresCodec.decodeVal .timestamptz (.num 99999999999999999999)).isOk
#guard !(PostgresCodec.decodeVal .numeric (Json.mkObj [("coeff", .num 1), ("scale", .num 20000)])).isOk
#guard !(PostgresCodec.decodeVal .interval
  (Json.mkObj [("months", .num 999999999999999), ("days", .num 0), ("usec", .num 0)])).isOk
#guard !(PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "castNumeric"), ("p", .num 0), ("s", .num 0)])).isOk
#guard !(PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "castNumeric"), ("p", .num 5), ("s", .num 6)])).isOk
#guard !(PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "castNumeric"), ("p", .num 1001), ("s", .num 2)])).isOk
#guard (PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "castNumeric"), ("p", .num 5), ("s", .num 2)])).isOk
#guard !(DataFusionCodec.decodeVal .decimal128
  (Json.mkObj [("coeff", .num 1), ("scale", .num 100)])).isOk
#guard !(DataFusionCodec.decodeVal .decimal128
  (Json.mkObj [("coeff", encodeInt ((10 : Int) ^ 38)), ("scale", .num 0)])).isOk
#guard (DataFusionCodec.decodeVal .decimal128
  (Json.mkObj [("coeff", encodeInt ((10 : Int) ^ 38 - 1)), ("scale", .num 38)])).isOk

-- 10. Wave 1 codec validation: empty `keys` group, illegal window frames, duplicate
-- `exec` table names, and bounded `padBpchar`.
#guard !(decodeGroup (D := P) [.int] (Json.mkObj [("keys", .arr #[])])).isOk
#guard (decodeGroup (D := P) [.int] (Json.mkObj [("scalar", .null)])).isOk
#guard !(decodeWinFrame (Json.mkObj [("rows", Json.mkObj [
  ("start", .str "unboundedFollowing"), ("end", .str "unboundedFollowing")])])).isOk
#guard !(decodeWinFrame (Json.mkObj [("rows", Json.mkObj [
  ("start", .str "unboundedPreceding"), ("end", .str "unboundedPreceding")])])).isOk
#guard !(decodeWinFrame (Json.mkObj [("rows", Json.mkObj [
  ("start", .str "currentRow"), ("end", Json.mkObj [("preceding", .num 1)])])])).isOk
#guard !(decodeWinFrame (Json.mkObj [("rows", Json.mkObj [
  ("start", Json.mkObj [("following", .num 1)]), ("end", .str "currentRow")])])).isOk
#guard !(decodeWinFrame (Json.mkObj [("range", Json.mkObj [
  ("start", .str "unboundedFollowing"), ("end", .str "currentRow")])])).isOk
#guard (decodeWinFrame (Json.mkObj [("rows", Json.mkObj [
  ("start", .str "unboundedPreceding"), ("end", .str "currentRow")])])).isOk
#guard !(PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "padBpchar"), ("n", .num 20000000)])).isOk
#guard (PostgresCodec.decodeOp
  (Json.mkObj [("name", .str "padBpchar"), ("n", .num 16)])).isOk
#guard match parseObj (handleLine postgresCodec (execReq postgresCodec [
    Json.mkObj [("name", .str "t1"), ("schema", .arr #[.str "int", .str "text"]), ("rows", .arr #[])],
    Json.mkObj [("name", .str "t1"), ("schema", .arr #[.str "int"]), ("rows", .arr #[])]] scanT1Closed)) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

end Sqlemma.Tests.Api
