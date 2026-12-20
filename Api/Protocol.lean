import Api.Codec
import Sqlemma.Core.Exec
import Sqlemma.Normalize

/-!
# Public API wire protocol (`sqlemma-api`)

Versioned (`apiVersion = 1`) dialect-polymorphic JSON-lines request and response
types for the public `sqlemma-api` executable (`SPEC.md` §11, §12 M7.2, M8.2).

Requests are dispatched by `"op"` and reject any unknown field (`onlyFields`).
Responses are single-key JSON objects whose top-level key identifies the
response kind (`hello`, `catalog`, `normalized`, `equiv`, `applied`,
`verified`, `expanded`, `exec`, or `error`).
-/

namespace Sqlemma.Api

open Lean (Json)

/-- The version of the public API wire protocol. -/
def apiVersion : Nat := 1

/-- A closed `D` plan packaged with its output schema. -/
abbrev ClosedPlan (D : Dialect) := Σ s : Schema D, Plan D [] s

/-- A request to `sqlemma-api` for dialect `D`. -/
inductive Request (D : Dialect) where
  | hello
  | catalog
  | normalize (constraints : List (Constraint D)) (plan : ClosedPlan D)
      (level : Guarantee) (fuel : Nat)
  | checkEquiv (constraints : List (Constraint D))
      (planA planB : ClosedPlan D) (fuel : Nat)
  | applyAt (constraints : List (Constraint D)) (plan : ClosedPlan D)
      (path : Path) (rule : String)
  | verifyTrace (constraints : List (Constraint D))
      (before after : ClosedPlan D) (trace : List (Path × String))
  | expand (constraints : List (Constraint D)) (plan : ClosedPlan D)
      (path : Path) (groups : List RuleGroup)
  | exec (tables : List (TableData D)) (plan : ClosedPlan D)

/-- A catalog summary entry returned by `catalog`. -/
structure CatalogItem where
  name : String
  group : RuleGroup

/-- Static analyses reported alongside a normalized plan. -/
structure PlanAnalyses where
  errorFree : Bool
  deterministic : Bool

/-- A response from `sqlemma-api` for dialect `D`. -/
inductive Response (D : Dialect) where
  | hello (version : Nat) (dialect : String) (ruleCount : Nat)
  | catalog (items : List CatalogItem)
  | normalized (plan : ClosedPlan D) (guarantee : Guarantee)
      (trace : List TraceStep) (analyses : PlanAnalyses)
  | equiv (result : EquivResult) (traceA traceB : List TraceStep)
  | applied (plan : ClosedPlan D) (guarantee : Guarantee)
  | appliedNoMatch
  | appliedBadPath
  | verified (result : VerifyTraceResult)
  | expanded {s : Schema D} (moves : List (Move D [] s))
  | execOk {s : Schema D} (rows : List (Row D s)) (errorFree : Bool)
  | execErr (err : ExecErr) (errorFree : Bool)
  | error (message : String)

/-! ## Request decoding -/

/-- Decode a list of `Constraint D` from a JSON array. -/
def decodeConstraints {D : Dialect} (C : DialectCodec D) (j : Json) :
    DecodeM (List (Constraint D)) := do
  (← reqElems j).mapM (decodeConstraint C)

/-- Decode one `(path, rule)` trace entry for `verifyTrace`. -/
def decodeVerifyStep (j : Json) : DecodeM (Path × String) := do
  onlyFields "a trace step" j ["path", "rule"]
  pure (← decodePath (← reqField j "path"), ← reqStr j "rule")

/-- Decode a `Request D` from a parsed JSON value, rejecting unknown fields. -/
def decodeRequest {D : Dialect} (C : DialectCodec D) (fuel : Nat) (j : Json) :
    DecodeM (Request D) := do
  let op ← reqStr j "op"
  let only (extra : List String) : DecodeM Unit := onlyFields s!"request `{op}`" j ("op" :: extra)
  match op with
  | "hello" =>
    only []
    pure .hello
  | "catalog" =>
    only []
    pure .catalog
  | "normalize" =>
    only ["constraints", "plan", "level", "fuel"]
    let cs ← decodeConstraints C (← reqField j "constraints")
    let plan ← decodePlan C fuel [] (← reqField j "plan")
    let level ← decodeGuarantee (← reqField j "level")
    let f ← reqNat j "fuel"
    pure (.normalize cs plan level f)
  | "checkEquiv" =>
    only ["constraints", "planA", "planB", "fuel"]
    let cs ← decodeConstraints C (← reqField j "constraints")
    let planA ← decodePlan C fuel [] (← reqField j "planA")
    let planB ← decodePlan C fuel [] (← reqField j "planB")
    let f ← reqNat j "fuel"
    pure (.checkEquiv cs planA planB f)
  | "applyAt" =>
    only ["constraints", "plan", "path", "rule"]
    let cs ← decodeConstraints C (← reqField j "constraints")
    let plan ← decodePlan C fuel [] (← reqField j "plan")
    let path ← decodePath (← reqField j "path")
    let rule ← reqStr j "rule"
    pure (.applyAt cs plan path rule)
  | "verifyTrace" =>
    only ["constraints", "before", "after", "trace"]
    let cs ← decodeConstraints C (← reqField j "constraints")
    let before ← decodePlan C fuel [] (← reqField j "before")
    let after ← decodePlan C fuel [] (← reqField j "after")
    let trace ← (← reqElems (← reqField j "trace")).mapM decodeVerifyStep
    pure (.verifyTrace cs before after trace)
  | "expand" =>
    only ["constraints", "plan", "path", "groups"]
    let cs ← decodeConstraints C (← reqField j "constraints")
    let plan ← decodePlan C fuel [] (← reqField j "plan")
    let path ← decodePath (← reqField j "path")
    let groups ← (← reqElems (← reqField j "groups")).mapM decodeRuleGroup
    pure (.expand cs plan path groups)
  | "exec" =>
    only ["tables", "plan"]
    let tables ← (← reqElems (← reqField j "tables")).mapM (decodeTableData C)
    let names := tables.map (·.table.name)
    if names.eraseDups.length != names.length then
      throw "duplicate table name in `exec` tables"
    let plan ← decodePlan C fuel [] (← reqField j "plan")
    pure (.exec tables plan)
  | _ => throw s!"unknown op `{op}`"

/-- Parse one JSON request line using its length as the recursion fuel. -/
def parseRequest {D : Dialect} (C : DialectCodec D) (line : String) : DecodeM (Request D) := do
  decodeRequest C line.length (← Json.parse line)

/-! ## Response encoding -/

/-- Encode a `TraceStep`. -/
def encodeTraceStep (t : TraceStep) : Json :=
  Json.mkObj [
    ("rule", .str t.rule),
    ("path", encodePath t.path),
    ("guarantee", encodeGuarantee t.guarantee)]

/-- Encode an `EquivResult`. -/
def encodeEquivResult : EquivResult → Json
  | .equal => .str "equal"
  | .unknown => .str "unknown"

/-- Encode a `Move D [] s`. -/
def encodeMove {D : Dialect} (C : DialectCodec D) {s : Schema D} (m : Move D [] s) : Json :=
  Json.mkObj [
    ("rule", .str m.rule),
    ("group", encodeRuleGroup m.group),
    ("path", encodePath m.path),
    ("plan", encodePlan C m.plan),
    ("guarantee", encodeGuarantee m.guarantee)]

/-- Encode a `Response D` as a single-key JSON object. -/
def Response.toJson {D : Dialect} (C : DialectCodec D) : Response D → Json
  | .hello version dialect ruleCount =>
    Json.mkObj [("hello", Json.mkObj [
      ("apiVersion", encodeNat version),
      ("dialect", .str dialect),
      ("ruleCount", encodeNat ruleCount)])]
  | .catalog items =>
    Json.mkObj [("catalog", .arr (items.map fun i =>
      Json.mkObj [("name", .str i.name), ("group", encodeRuleGroup i.group)]).toArray)]
  | .normalized ⟨_, p⟩ g trace analyses =>
    Json.mkObj [("normalized", Json.mkObj [
      ("plan", encodePlan C p),
      ("guarantee", encodeGuarantee g),
      ("trace", .arr (trace.map encodeTraceStep).toArray),
      ("analyses", Json.mkObj [
        ("errorFree", .bool analyses.errorFree),
        ("deterministic", .bool analyses.deterministic)])])]
  | .equiv res traceA traceB =>
    Json.mkObj [("equiv", Json.mkObj [
      ("result", encodeEquivResult res),
      ("traceA", .arr (traceA.map encodeTraceStep).toArray),
      ("traceB", .arr (traceB.map encodeTraceStep).toArray)])]
  | .applied ⟨_, p⟩ g =>
    Json.mkObj [("applied", Json.mkObj [
      ("status", .str "applied"),
      ("plan", encodePlan C p),
      ("guarantee", encodeGuarantee g)])]
  | .appliedNoMatch =>
    Json.mkObj [("applied", Json.mkObj [("status", .str "noMatch")])]
  | .appliedBadPath =>
    Json.mkObj [("applied", Json.mkObj [("status", .str "badPath")])]
  | .verified (.certified g) =>
    Json.mkObj [("verified", Json.mkObj [
      ("verdict", .str "certified"),
      ("guarantee", encodeGuarantee g)])]
  | .verified (.failed step reason) =>
    Json.mkObj [("verified", Json.mkObj [
      ("verdict", .str "failed"),
      ("step", encodeNat step),
      ("reason", .str reason)])]
  | .expanded moves =>
    Json.mkObj [("expanded", Json.mkObj [
      ("moves", .arr (moves.map (encodeMove C)).toArray)])]
  | .execOk rows errorFree =>
    Json.mkObj [("exec", Json.mkObj [
      ("status", .str "ok"),
      ("rows", .arr (rows.map fun r => .arr (encodeRow C r).toArray).toArray),
      ("errorFree", .bool errorFree)])]
  | .execErr .sql errorFree =>
    Json.mkObj [("exec", Json.mkObj [
      ("status", .str "runtimeError"),
      ("errorFree", .bool errorFree)])]
  | .execErr .outOfFuel errorFree =>
    Json.mkObj [("exec", Json.mkObj [
      ("status", .str "outOfFuel"),
      ("errorFree", .bool errorFree)])]
  | .execErr .opaqueOp errorFree =>
    Json.mkObj [("exec", Json.mkObj [
      ("status", .str "opaqueOp"),
      ("errorFree", .bool errorFree)])]
  | .error msg =>
    Json.mkObj [("error", .str msg)]

end Sqlemma.Api
