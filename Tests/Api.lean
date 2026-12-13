import Api.Handler

/-!
# `#guard` tests for M7.2 (`RuleGroup`, `verifyTrace`, `expandAt`, `Api.Codec`, `Api.Handler`)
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

-- All 100 catalog entries are present and every `RuleGroup` is populated.
#guard (catalog (D := P) []).length == 100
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

-- `verifyTrace` tracks weakest guarantee: `letRecUnused` certifies `.refinesRemoveErr`.
private def vtRecBefore : Plan P [] [.int, .text] :=
  .letRec true scanT1 (.relRef .here) scanT1

#guard verifyTrace []
  [([], "letRecUnused")]
  vtRecBefore scanT1 == .certified .refinesRemoveErr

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
  let text := (encodePlan p).compress
  match Json.parse text >>= decodePlan text.length [] with
  | .ok ⟨s', p'⟩ =>
    if h : s' = s then (h ▸ p') == p else false
  | .error _ => false

/-- Round-trip a `Constraint Postgres` through JSON text (encode → parse → decode → re-encode). -/
private def roundTripConstraint (c : Constraint P) : Bool :=
  let text := (encodeConstraint c).compress
  match Json.parse text >>= decodeConstraint with
  | .ok c' => (encodeConstraint c').compress == text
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
#guard match parseObj (handleLine "{\"op\":\"hello\"}") with
  | some j =>
    match j.getObjVal? "hello" with
    | .ok h =>
      fieldEq h "apiVersion" (.num 1) &&
      fieldEq h "dialect" (.str "postgres") &&
      fieldEq h "ruleCount" (.num 100)
    | .error _ => false
  | none => false

-- 2. `catalog`
#guard match parseObj (handleLine "{\"op\":\"catalog\"}") with
  | some j =>
    match j.getObjVal? "catalog" >>= (·.getArr?) with
    | .ok arr => arr.size == 100 && arr.all fun item =>
      (item.getObjVal? "name").isOk && (item.getObjVal? "group").isOk
    | .error _ => false
  | none => false

-- 3. `normalize`
private def normReq : String :=
  (Json.mkObj [
    ("op", .str "normalize"),
    ("constraints", .arr #[]),
    ("plan", encodePlan vtBefore),
    ("level", .str "equiv"),
    ("fuel", .num 20)]).compress

#guard match parseObj (handleLine normReq) with
  | some j =>
    match j.getObjVal? "normalized" with
    | .ok n =>
      fieldEq n "plan" (encodePlan scanT1Closed) &&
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
    ("planA", encodePlan vtBefore),
    ("planB", encodePlan scanT1Closed),
    ("fuel", .num 20)]).compress

private def equivUnknownReq : String :=
  (Json.mkObj [
    ("op", .str "checkEquiv"),
    ("constraints", .arr #[]),
    ("planA", encodePlan scanT1Closed),
    ("planB", encodePlan (.distinct scanT1Closed)),
    ("fuel", .num 20)]).compress

private def equivMismatchReq : String :=
  (Json.mkObj [
    ("op", .str "checkEquiv"),
    ("constraints", .arr #[]),
    ("planA", encodePlan scanT1Closed),
    ("planB", encodePlan scanT2Closed),
    ("fuel", .num 20)]).compress

#guard match parseObj (handleLine equivEqualReq) with
  | some j =>
    match j.getObjVal? "equiv" with
    | .ok e => fieldEq e "result" (.str "equal")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine equivUnknownReq) with
  | some j =>
    match j.getObjVal? "equiv" with
    | .ok e => fieldEq e "result" (.str "unknown")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine equivMismatchReq) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

-- 5. `applyAt`: applied, noMatch, badPath, unknown rule
private def applyReq (path : Path) (rule : String) : String :=
  (Json.mkObj [
    ("op", .str "applyAt"),
    ("constraints", .arr #[]),
    ("plan", encodePlan vtBefore),
    ("path", encodePath path),
    ("rule", .str rule)]).compress

#guard match parseObj (handleLine (applyReq [.input] "filterTrue")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "applied") &&
               fieldEq a "guarantee" (.str "equiv")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine (applyReq [] "joinComm")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "noMatch")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine (applyReq [.left] "filterTrue")) with
  | some j =>
    match j.getObjVal? "applied" with
    | .ok a => fieldEq a "status" (.str "badPath")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine (applyReq [] "noSuchRule")) with
  | some j => (j.getObjVal? "error").isOk
  | none => false

-- 6. `verifyTrace`: certified and failed
private def verifyOkReq : String :=
  (Json.mkObj [
    ("op", .str "verifyTrace"),
    ("constraints", .arr #[]),
    ("before", encodePlan vtBefore),
    ("after", encodePlan scanT1Closed),
    ("trace", .arr #[
      Json.mkObj [("path", encodePath [.input]), ("rule", .str "filterTrue")],
      Json.mkObj [("path", encodePath []), ("rule", .str "notNot")],
      Json.mkObj [("path", encodePath []), ("rule", .str "filterTrue")]])]).compress

private def verifyFailReq : String :=
  (Json.mkObj [
    ("op", .str "verifyTrace"),
    ("constraints", .arr #[]),
    ("before", encodePlan vtBefore),
    ("after", encodePlan scanT1Closed),
    ("trace", .arr #[
      Json.mkObj [("path", encodePath [.input]), ("rule", .str "filterTrue")]])]).compress

#guard match parseObj (handleLine verifyOkReq) with
  | some j =>
    match j.getObjVal? "verified" with
    | .ok v => fieldEq v "verdict" (.str "certified") &&
               fieldEq v "guarantee" (.str "equiv")
    | .error _ => false
  | none => false

#guard match parseObj (handleLine verifyFailReq) with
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
    ("plan", encodePlan joinPlan),
    ("path", encodePath []),
    ("groups", .arr (groups.map encodeRuleGroup).toArray)]).compress

#guard match parseObj (handleLine (expandReq [.joinReorder])) with
  | some j =>
    match j.getObjVal? "expanded" >>= (·.getObjVal? "moves") >>= (·.getArr?) with
    | .ok arr => arr.any fun m =>
      fieldEq m "rule" (.str "joinComm") &&
      fieldEq m "group" (.str "joinReorder")
    | .error _ => false
  | none => false

-- 8. Malformed JSON, unknown op, and unknown field rejection
#guard match parseObj (handleLine "{not valid json") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

#guard match parseObj (handleLine "{\"op\":\"bogus\"}") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

#guard match parseObj (handleLine "{\"op\":\"hello\",\"extra\":1}") with
  | some j => (j.getObjVal? "error").isOk
  | none => false

end Sqlemma.Tests.Api
