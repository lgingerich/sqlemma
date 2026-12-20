import Lean.Data.Json
import Runner.Falsify.Check
import Runner.RawPlan
import Sqlemma.EquivSearch

/-!
# The wire protocol

The messages between the Rust harness and `sqlemma-run` (`SPEC.md` §9.2): one
JSON object per line in each direction. Requests are decoded and responses are
encoded here; the plans a request carries are decoded by `Runner/RawPlan.lean`.
The Rust half is `conformance/src/protocol.rs`, with `conformance/src/raw.rs` for
the plans. `Tests/Runner.lean` pins this half, and
`conformance/tests/contract.rs` sends every request shape Rust can serialize to
the built `sqlemma-run`.

**Version.** `protocolVersion` names the protocol. A runner answers
`{"op":"hello"}` with `{"hello":{"protocol":N}}`, and the harness refuses a runner
whose `N` is not its own (`conformance/src/runner.rs`), so a stale binary is one
clear error rather than a run of malformed answers. A change to any message shape
bumps the version on both sides.

**Probe filter (protocol 8).** A `falsify` request carries `probes`: `null` for
every registered probe, or a list of probe names, in which case only those probes
are evaluated (`conformance falsify --probes`). A name that is not a registered
probe is a `fail`, never ignored, so a typo cannot pass as a clean run of nothing.
`{"op":"probeNames"}` answers `{"probeNames":[…]}`, every registered probe's name
in registry order, which the harness matches the user's patterns against.
-/

namespace Sqlemma.Runner

open Lean (Json)

/-- The version of the protocol this runner speaks. -/
def protocolVersion : Nat := 24

/-- A raw (untyped, positional) integrity constraint on base tables in the runner state. -/
inductive RawConstraint where
  | notNull (table : String) (col : Nat)
  | primaryKey (table : String) (cols : List Nat)
  | unique (table : String) (cols : List Nat) (nullsNotDistinct : Bool)
  | foreignKey (table : String) (cols : List Nat) (refTable : String) (refCols : List Nat)

/-- Verdict of a `checkEquiv` request. -/
inductive EquivVerdict where
  | equal
  | unknown
  | schemaMismatch

/-- A request to `sqlemma-run`. -/
inductive Request where
  /-- Ask for the protocol version. -/
  | hello
  /-- Drop every table. -/
  | reset
  /-- Create an empty table with the given canonical column type names. -/
  | createTable (name : String) (columns : List String)
  | dropTable (name : String)
  /-- Append the rows of `query` to `table`; column `i` of the query goes to
  position `columns[i]` of the table, and unlisted positions get `NULL`. -/
  | insert (table : String) (columns : List Nat) (query : RawQuery)
  | query (query : RawQuery) (normalize : Bool := false) (args : List Json := [])
  /-- Falsify the registered probes at every node of `query`'s plan
  (`Runner/Falsify/Check.lean`), skipping comparisons whose either side's
  intermediate row bound exceeds `maxRows`: every probe when `probes` is `none`,
  else only the probes of those names. -/
  | falsify (query : RawQuery) (maxRows : Nat) (probes : Option (List String))
  /-- Ask for the name of every registered probe. -/
  | probeNames
  /-- Check whether two queries are equivalent under the given constraints, with bounded search. -/
  | checkEquiv (queryA queryB : RawQuery) (constraints : List RawConstraint) (fuel : Nat)

/-- A response to a request. -/
inductive Response where
  /-- The protocol version, the answer to `hello`. -/
  | hello (protocol : Nat)
  /-- A state request succeeded. -/
  | ok
  /-- A query's result: the canonical type names of its columns, its rows, whether
  the static analysis proved the query's plan error-free (`Plan.errorFree`), and
  (when `normalize` was requested) whether normalization rewrote the plan. -/
  | rows (types : List String) (rows : List (List Json)) (errorFree : Bool)
      (rewritten : Option Bool := none)
  | unsupported (reason : String)
  /-- `exec` returned the SQL runtime error. -/
  | error
  /-- The bound on intermediate row counts exceeded the limit; nothing was evaluated. -/
  | tooLarge (bound : Nat)
  | fail (message : String)
  /-- What falsifying a query found. -/
  | falsified (report : Report)
  /-- The name of every registered probe, in registry order. -/
  | probeNames (names : List String)
  /-- Result of a `checkEquiv` request, with rewrite traces and an optional diagnostic detail. -/
  | equiv (result : EquivVerdict) (traceA traceB : List TraceStep) (detail : String)

namespace Decode

/-- Decode a raw integrity constraint. -/
def constraint (j : Json) : M RawConstraint := do
  let (k, v) ← single j
  match k with
  | "notNull" =>
    onlyFields "`notNull`" v ["table", "col"]
    return .notNull (← strField v "table") (← natField v "col")
  | "primaryKey" =>
    onlyFields "`primaryKey`" v ["table", "cols"]
    return .primaryKey (← strField v "table") (← nats (← field v "cols"))
  | "unique" =>
    onlyFields "`unique`" v ["table", "cols", "nullsNotDistinct"]
    return .unique (← strField v "table") (← nats (← field v "cols"))
      (← boolField v "nullsNotDistinct")
  | "foreignKey" =>
    onlyFields "`foreignKey`" v ["table", "cols", "refTable", "refCols"]
    return .foreignKey (← strField v "table") (← nats (← field v "cols"))
      (← strField v "refTable") (← nats (← field v "refCols"))
  | _ => throw s!"unknown constraint `{k}`"

/-- Decode a request, with the fields of its `op` and no other; `fuel` bounds the
nesting depth of the plan it carries. -/
def request (fuel : Nat) (j : Json) : M Request := do
  let op ← strField j "op"
  let only (keys : List String) : M Unit := onlyFields s!"request `{op}`" j ("op" :: keys)
  match op with
  | "hello" => only []; pure .hello
  | "reset" => only []; pure .reset
  | "createTable" =>
    only ["name", "columns"]
    return .createTable (← strField j "name") (← (← elems (← field j "columns")).mapM (·.getStr?))
  | "dropTable" =>
    only ["name"]
    return .dropTable (← strField j "name")
  | "insert" =>
    only ["table", "columns", "query"]
    return .insert (← strField j "table") (← nats (← field j "columns")) (← query fuel (← field j "query"))
  | "query" =>
    only ["query", "normalize", "args"]
    let norm ← match j.getObjVal? "normalize" with
      | .ok v => v.getBool?
      | .error _ => pure false
    let args ← match j.getObjVal? "args" with
      | .ok v => elems v
      | .error _ => pure []
    return .query (← query fuel (← field j "query")) norm args
  | "falsify" =>
    only ["query", "maxRows", "probes"]
    let probes ← match ← field j "probes" with
      | .null => pure none
      | names => some <$> (← elems names).mapM (·.getStr?)
    return .falsify (← query fuel (← field j "query")) (← natField j "maxRows") probes
  | "probeNames" => only []; pure .probeNames
  | "checkEquiv" =>
    only ["queryA", "queryB", "constraints", "fuel"]
    return .checkEquiv (← query fuel (← field j "queryA")) (← query fuel (← field j "queryB"))
      (← (← elems (← field j "constraints")).mapM constraint) (← natField j "fuel")
  | _ => throw s!"unknown op `{op}`"

end Decode

/-- Parse one request line. The fuel is the line's length, which bounds the
nesting depth of any JSON value written on it. -/
def parseRequest (line : String) : Except String Request := do
  Decode.request line.length (← Json.parse line)

/-! ## Encoding -/

/-- The wire name of a guarantee. -/
def guaranteeToJson : Guarantee → Json
  | .equiv => "equiv"
  | .refines => "refines"
  | .refinesRemoveErr => "refinesRemoveErr"

/-- The wire name of an equivalence verdict. -/
def EquivVerdict.toJson : EquivVerdict → Json
  | .equal => .str "equal"
  | .unknown => .str "unknown"
  | .schemaMismatch => .str "schemaMismatch"

/-- The JSON form of a path step, matching `Api/Codec.lean`. -/
def stepToJson : Step → Json
  | .input => .str "input"
  | .left => .str "left"
  | .right => .str "right"
  | .bound => .str "bound"
  | .step => .str "step"
  | .body => .str "body"
  | .child idx => Json.mkObj [("child", .num idx)]

/-- The JSON form of a rewrite trace step, matching `Api/Protocol.lean`. -/
def traceStepToJson (t : TraceStep) : Json :=
  Json.mkObj [
    ("rule", .str t.rule),
    ("path", .arr (t.path.map stepToJson).toArray),
    ("guarantee", guaranteeToJson t.guarantee)]

/-- One side of a violation: `{"error":null}`, `{"outOfFuel":null}`, or
`{"rows":{"count":…,"sample":[…]}}`. -/
def Shown.toJson : Shown → Json
  | .error => Json.mkObj [("error", .null)]
  | .outOfFuel => Json.mkObj [("outOfFuel", .null)]
  | .rows count sample => Json.mkObj [("rows", Json.mkObj [("count", .num count),
      ("sample", .arr (sample.map fun r => Json.arr r.toArray).toArray)])]

/-- A `(probe, guarantee)` tally. -/
def Tally.toJson (t : Tally) : Json :=
  Json.mkObj [("name", .str t.name), ("relation", guaranteeToJson t.relation),
    ("checked", .num t.checked), ("skipped", .num t.skipped), ("violated", .num t.violated)]

/-- A violation. -/
def Violation.toJson (v : Violation) : Json :=
  Json.mkObj [("probe", .str v.probe), ("relation", guaranteeToJson v.relation),
    ("node", .num v.node), ("original", v.original.toJson), ("rewritten", v.rewritten.toJson)]

/-- A report: `{"probes": [...], "violations": [...]}`. -/
def Report.toJson (r : Report) : Json :=
  Json.mkObj [("probes", .arr (r.tallies.map Tally.toJson)),
    ("violations", .arr (r.violations.map Violation.toJson))]

/-- The JSON form of a response: an object with one key, distinct for each kind of
response, so the client never infers one from the request it sent. -/
def Response.toJson : Response → Json
  | .hello protocol => Json.mkObj [("hello", Json.mkObj [("protocol", .num protocol)])]
  | .ok => Json.mkObj [("ok", .null)]
  | .rows types vals errorFree rewritten =>
    let fields : List (String × Json) :=
      [("errorFree", .bool errorFree),
       ("types", .arr (types.map Json.str).toArray),
       ("rows", .arr (vals.map fun r => Json.arr r.toArray).toArray)]
    let fields := match rewritten with
      | some b => fields ++ [("rewritten", .bool b)]
      | none => fields
    Json.mkObj [("rows", Json.mkObj fields)]
  | .unsupported reason => Json.mkObj [("unsupported", .str reason)]
  | .error => Json.mkObj [("error", .null)]
  | .tooLarge bound => Json.mkObj [("tooLarge", .num bound)]
  | .fail message => Json.mkObj [("fail", .str message)]
  | .falsified report => Json.mkObj [("falsified", report.toJson)]
  | .probeNames names => Json.mkObj [("probeNames", .arr (names.map Json.str).toArray)]
  | .equiv result traceA traceB detail =>
    Json.mkObj [("equiv", Json.mkObj [
      ("result", result.toJson),
      ("traceA", .arr (traceA.map traceStepToJson).toArray),
      ("traceB", .arr (traceB.map traceStepToJson).toArray),
      ("detail", .str detail)])]

end Sqlemma.Runner
