import Runner.Elaborate
import Runner.Falsify
import Sqlemma.Core.Exec

/-!
# The request handler

The pure part of `sqlemma-run`: a table state and a function from a state and a
request line to the next state and the response line. The wire format is defined
twice, here and in `Runner/RawPlan.lean` for Lean and in `conformance/src/raw.rs`
for Rust. `Tests/Runner.lean` pins the Lean half, and `conformance/tests/contract.rs`
sends every request shape Rust can serialize to the built `sqlemma-run`. The IO loop
in `Runner/Main.lean` only reads lines, calls `handleLine` and writes the result.

A request that fails, is unsupported, is too large or hits a runtime error leaves
the state unchanged: only a successful `reset`, `createTable`, `dropTable` or
`insert` returns a new state.
-/

namespace Sqlemma.Runner

open Lean (Json)

variable {D : Dialect}

/-- A stored table: its name, its schema and its rows. -/
structure StoredTable (D : Dialect) where
  name : String
  schema : Schema D
  /-- The rows, most recently inserted first. An insert then costs the size of the
  inserted rows rather than of the table, so loading a table row by row is linear;
  a scan reverses them back into insertion order. -/
  revRows : List (Row D schema)

/-- The runner's state: the tables of the current test file. -/
abbrev State (D : Dialect) := List (StoredTable D)

/-- The table with the given name. -/
def State.find? (st : State D) (name : String) : Option (StoredTable D) :=
  List.find? (·.name = name) st

/-- The number of rows of the named table; 0 for a table that does not exist. -/
def State.size (st : State D) (name : String) : Nat :=
  ((st.find? name).map (·.revRows.length)).getD 0

/-- The state as a database for `exec`. A scan always names a stored table with
its stored schema, because the elaborator takes both from this state; any other
table is empty. -/
def State.db (st : State D) : DB D where
  rows t := match st.find? t.name with
    | some tb => if h : tb.schema = t.schema then h ▸ tb.revRows.reverse else []
    | none => []

/-- A response to a request. -/
inductive Response where
  /-- A state request succeeded. -/
  | ok
  /-- A query's result: the canonical type names of its columns and its rows. -/
  | rows (types : List String) (rows : List (List Json))
  | unsupported (reason : String)
  /-- `exec` returned the SQL runtime error. -/
  | error
  /-- The bound on intermediate row counts exceeded the limit; nothing was evaluated. -/
  | tooLarge (bound : Nat)
  | fail (message : String)
  /-- What falsifying a query found (`Runner/Falsify.lean`). -/
  | falsified (report : Report)

/-- The JSON form of a response: an object with one key, distinct for each kind of
response, so the client never infers one from the request it sent. -/
def Response.toJson : Response → Json
  | .ok => Json.mkObj [("ok", .null)]
  | .rows types vals =>
    Json.mkObj [("rows", Json.mkObj [("types", .arr (types.map Json.str).toArray),
      ("rows", .arr (vals.map fun r => Json.arr r.toArray).toArray)])]
  | .unsupported reason => Json.mkObj [("unsupported", .str reason)]
  | .error => Json.mkObj [("error", .null)]
  | .tooLarge bound => Json.mkObj [("tooLarge", .num bound)]
  | .fail message => Json.mkObj [("fail", .str message)]
  | .falsified report => Json.mkObj [("falsified", report.toJson)]

/-- The default limit on intermediate row counts (`SPEC.md` §9.3, resource guard). -/
def defaultMaxRows : Nat := 2000000

/-- An upper bound on the row count of a plan's output, and the largest such bound
over the plan's nodes. A scan has its table's size, `values` its row count, a join
the product of its inputs, a union the sum; `filter`, `project` and `distinct`
have their input's bound. -/
def RawPlan.bound (size : String → Nat) : RawPlan → Nat × Nat
  | .scan t => (size t, size t)
  | .values _ rows => (rows.length, rows.length)
  | .filter p _ | .project p _ | .distinct p => p.bound size
  | .join _ l r _ =>
    let (a, ma) := l.bound size
    let (b, mb) := r.bound size
    (a * b, max (a * b) (max ma mb))
  | .setOp _ _ l r =>
    let (a, ma) := l.bound size
    let (b, mb) := r.bound size
    (a + b, max (a + b) (max ma mb))

variable (fe : FrontEnd D)

/-- A row as JSON values, `NULL` as `null`. -/
def renderRow : {s : Schema D} → Row D s → List Json
  | [], .nil => []
  | t :: _, .cons x xs => (match x with | some v => fe.render t v | none => .null) :: renderRow xs

/-- For each column of a table of schema `ts`, starting at position `j`, the query
output column stored there, if any: output column `i` goes to `columns[i]`. The
types must match exactly. -/
def insertSources {out : Schema D} (columns : List Nat) :
    (ts : Schema D) → Nat → ElabM (HList (fun t => Option (Col out t)) ts)
  | [], _ => pure .nil
  | t :: ts, j => do
    let src ← match columns.idxOf? j with
      | none => pure none
      | some i => match colAt out i with
        | some ⟨u, c⟩ => if h : u = t then pure (some (h ▸ c)) else throw (castError fe u t)
        | none => throw (.fail s!"no output column {i}")
    return .cons src (← insertSources columns ts (j + 1))

/-- The table row for a query row: each column from its source, or `NULL`. -/
def fillRow {out : Schema D} (r : Row D out) :
    {ts : Schema D} → HList (fun t => Option (Col out t)) ts → Row D ts
  | [], .nil => .nil
  | _ :: _, .cons src srcs => .cons (src.bind r.get) (fillRow r srcs)

/-- An elaboration error as a response. -/
def ElabError.toResponse : ElabError → Response
  | .unsupported reason => .unsupported reason
  | .fail message => .fail message

/-- Lift an elaboration result into a request's outcome. -/
def liftElab {α : Type} : ElabM α → Except Response α :=
  Except.mapError ElabError.toResponse

/-- Elaborate a query against the state's tables. -/
def elaborate (st : State D) (expected : List (Option D.Ty)) (q : RawQuery) :
    Except Response (Σ out, Query D out) :=
  liftElab (elabQuery fe (fun name => (st.find? name).map (·.schema)) expected q)

/-- Evaluate an elaborated query, unless the bound on the intermediate row counts
of its raw plan exceeds `maxRows`: its rows, `tooLarge`, or `error` for the SQL
runtime error. -/
def run (maxRows : Nat) (st : State D) (raw : RawPlan) {out : Schema D} (q : Query D out) :
    Except Response (List (Row D out)) := do
  let (_, bound) := raw.bound st.size
  if bound > maxRows then throw (.tooLarge bound)
  match execQ fe.env st.db q with
  | .ok rows => pure rows
  | .error () => throw .error

/-- One request: the next state and the response, or a response that leaves the
state unchanged. -/
def step (maxRows : Nat) (st : State D) : Request → Except Response (State D × Response)
  | .reset => pure ([], .ok)
  | .createTable name columns => do
    if (st.find? name).isSome then throw (.fail s!"table {name} already exists")
    let schema ← liftElab (columns.mapM fe.ty)
    pure ({ name, schema, revRows := [] } :: st, .ok)
  | .dropTable name => do
    if (st.find? name).isNone then throw (.fail s!"unknown table {name}")
    pure (st.filter (·.name ≠ name), .ok)
  | .insert table columns q => do
    let some tb := st.find? table | throw (.fail s!"unknown table {table}")
    unless columns.all (· < tb.schema.length) && columns.eraseDups.length = columns.length do
      throw (.fail "insert columns must be distinct positions of the table")
    let ⟨out, query⟩ ← elaborate fe st (insertExpected tb.schema columns) q
    unless out.length = columns.length do
      throw (.fail s!"the query has {out.length} columns, the insert lists {columns.length}")
    let srcs ← liftElab (insertSources fe (out := out) columns tb.schema 0)
    let rows ← run fe maxRows st q.plan query
    let tb' := { tb with revRows := rows.foldl (fun acc r => fillRow r srcs :: acc) tb.revRows }
    pure (st.map fun t => if t.name = table then tb' else t, .ok)
  | .query q => do
    let ⟨out, query⟩ ← elaborate fe st [] q
    let rows ← run fe maxRows st q.plan query
    pure (st, .rows (out.map fe.tyName) (rows.map (renderRow fe)))
  | .falsify q falsifyMaxRows => do
    -- Elaborated exactly as `.query` is, so a query that does not elaborate gets the same
    -- answer. The query's own row guard does not apply: each comparison is bounded instead.
    let ⟨_, query⟩ ← elaborate fe st [] q
    let report := falsify (renderRow fe) fe.env st.db st.size falsifyMaxRows probes query.plan
    pure (st, .falsified report)

/-- Handle one request: the next state and the response. A request that does not
succeed leaves the state unchanged. -/
def handle (maxRows : Nat) (st : State D) (req : Request) : State D × Response :=
  match step fe maxRows st req with
  | .ok next => next
  | .error resp => (st, resp)

/-- Handle one request line and render the response line. A line that does not
decode is `fail`. -/
def handleLine (maxRows : Nat) (st : State D) (line : String) : State D × String :=
  let (st', resp) := match parseRequest line with
    | .ok req => handle fe maxRows st req
    | .error msg => (st, .fail s!"malformed request: {msg}")
  (st', resp.toJson.compress)

end Sqlemma.Runner
