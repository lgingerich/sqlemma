import Api.Codec
import Sqlemma.Normalize

/-!
# Public API wire protocol (`sqlemma-api`)

Versioned (`apiVersion = 1`) JSON-lines request and response types for the
public `sqlemma-api` executable (`SPEC.md` §11, §12 M7.2).

Requests are dispatched by `"op"` and reject any unknown field (`onlyFields`).
Responses are single-key JSON objects whose top-level key identifies the
response kind (`hello`, `catalog`, `normalized`, `equiv`, `applied`,
`verified`, `expanded`, or `error`).
-/

namespace Sqlemma.Api

open Lean (Json)

/-- The version of the public API wire protocol. -/
def apiVersion : Nat := 1

/-- A closed `Postgres` plan packaged with its output schema. -/
abbrev ClosedPlan := Σ s : Schema Postgres, Plan Postgres [] s

/-- A request to `sqlemma-api`. -/
inductive Request where
  | hello
  | catalog
  | normalize (constraints : List (Constraint Postgres)) (plan : ClosedPlan)
      (level : Guarantee) (fuel : Nat)
  | checkEquiv (constraints : List (Constraint Postgres))
      (planA planB : ClosedPlan) (fuel : Nat)
  | applyAt (constraints : List (Constraint Postgres)) (plan : ClosedPlan)
      (path : Path) (rule : String)
  | verifyTrace (constraints : List (Constraint Postgres))
      (before after : ClosedPlan) (trace : List (Path × String))
  | expand (constraints : List (Constraint Postgres)) (plan : ClosedPlan)
      (path : Path) (groups : List RuleGroup)

/-- A catalog summary entry returned by `catalog`. -/
structure CatalogItem where
  name : String
  group : RuleGroup

/-- Static analyses reported alongside a normalized plan. -/
structure PlanAnalyses where
  errorFree : Bool
  deterministic : Bool

/-- A response from `sqlemma-api`. -/
inductive Response where
  | hello (version : Nat) (dialect : String) (ruleCount : Nat)
  | catalog (items : List CatalogItem)
  | normalized (plan : ClosedPlan) (guarantee : Guarantee)
      (trace : List TraceStep) (analyses : PlanAnalyses)
  | equiv (result : EquivResult) (traceA traceB : List TraceStep)
  | applied (plan : ClosedPlan) (guarantee : Guarantee)
  | appliedNoMatch
  | appliedBadPath
  | verified (result : VerifyTraceResult)
  | expanded {s : Schema Postgres} (moves : List (Move Postgres [] s))
  | error (message : String)

/-! ## Request decoding -/

/-- Decode a list of `Constraint Postgres` from a JSON array. -/
def decodeConstraints (j : Json) : DecodeM (List (Constraint Postgres)) := do
  (← reqElems j).mapM decodeConstraint

/-- Decode one `(path, rule)` trace entry for `verifyTrace`. -/
def decodeVerifyStep (j : Json) : DecodeM (Path × String) := do
  onlyFields "a trace step" j ["path", "rule"]
  pure (← decodePath (← reqField j "path"), ← reqStr j "rule")

/-- Decode a `Request` from a parsed JSON value, rejecting unknown fields. -/
def decodeRequest (fuel : Nat) (j : Json) : DecodeM Request := do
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
    let cs ← decodeConstraints (← reqField j "constraints")
    let plan ← decodePlan fuel [] (← reqField j "plan")
    let level ← decodeGuarantee (← reqField j "level")
    let f ← reqNat j "fuel"
    pure (.normalize cs plan level f)
  | "checkEquiv" =>
    only ["constraints", "planA", "planB", "fuel"]
    let cs ← decodeConstraints (← reqField j "constraints")
    let planA ← decodePlan fuel [] (← reqField j "planA")
    let planB ← decodePlan fuel [] (← reqField j "planB")
    let f ← reqNat j "fuel"
    pure (.checkEquiv cs planA planB f)
  | "applyAt" =>
    only ["constraints", "plan", "path", "rule"]
    let cs ← decodeConstraints (← reqField j "constraints")
    let plan ← decodePlan fuel [] (← reqField j "plan")
    let path ← decodePath (← reqField j "path")
    let rule ← reqStr j "rule"
    pure (.applyAt cs plan path rule)
  | "verifyTrace" =>
    only ["constraints", "before", "after", "trace"]
    let cs ← decodeConstraints (← reqField j "constraints")
    let before ← decodePlan fuel [] (← reqField j "before")
    let after ← decodePlan fuel [] (← reqField j "after")
    let trace ← (← reqElems (← reqField j "trace")).mapM decodeVerifyStep
    pure (.verifyTrace cs before after trace)
  | "expand" =>
    only ["constraints", "plan", "path", "groups"]
    let cs ← decodeConstraints (← reqField j "constraints")
    let plan ← decodePlan fuel [] (← reqField j "plan")
    let path ← decodePath (← reqField j "path")
    let groups ← (← reqElems (← reqField j "groups")).mapM decodeRuleGroup
    pure (.expand cs plan path groups)
  | _ => throw s!"unknown op `{op}`"

/-- Parse one JSON request line using its length as the recursion fuel. -/
def parseRequest (line : String) : DecodeM Request := do
  decodeRequest line.length (← Json.parse line)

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

/-- Encode a `Move Postgres [] s`. -/
def encodeMove {s : Schema Postgres} (m : Move Postgres [] s) : Json :=
  Json.mkObj [
    ("rule", .str m.rule),
    ("group", encodeRuleGroup m.group),
    ("path", encodePath m.path),
    ("plan", encodePlan m.plan),
    ("guarantee", encodeGuarantee m.guarantee)]

/-- Encode a `Response` as a single-key JSON object. -/
def Response.toJson : Response → Json
  | .hello version dialect ruleCount =>
    Json.mkObj [("hello", Json.mkObj [
      ("apiVersion", .num (Lean.JsonNumber.fromInt (Int.ofNat version))),
      ("dialect", .str dialect),
      ("ruleCount", .num (Lean.JsonNumber.fromInt (Int.ofNat ruleCount)))])]
  | .catalog items =>
    Json.mkObj [("catalog", .arr (items.map fun i =>
      Json.mkObj [("name", .str i.name), ("group", encodeRuleGroup i.group)]).toArray)]
  | .normalized ⟨_, p⟩ g trace analyses =>
    Json.mkObj [("normalized", Json.mkObj [
      ("plan", encodePlan p),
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
      ("plan", encodePlan p),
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
      ("step", .num (Lean.JsonNumber.fromInt (Int.ofNat step))),
      ("reason", .str reason)])]
  | .expanded moves =>
    Json.mkObj [("expanded", Json.mkObj [
      ("moves", .arr (moves.map encodeMove).toArray)])]
  | .error msg =>
    Json.mkObj [("error", .str msg)]

end Sqlemma.Api
