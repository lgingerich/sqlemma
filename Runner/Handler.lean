import Runner.Bound
import Runner.Elaborate
import Runner.Falsify.Check
import Runner.Protocol
import Sqlemma.Analyses.Static
import Sqlemma.Core.Exec
import Sqlemma.Normalize

/-!
# The request handler

The pure part of `sqlemma-run`: a table state, and a step function from a state
and a request to the next state and the response. The messages are
`Runner/Protocol.lean`'s; `handleLine` decodes a request line, steps and encodes
the response line, and the IO loop in `Runner/Main.lean` only reads lines, calls
it and writes the result. The probes a `falsify` request runs are a parameter, so
the handler does not depend on the registry: `Runner/Main.lean` passes
`Runner/Falsify/Registry.lean`'s, and a test may pass its own.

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

/-- The default limit on intermediate row counts (`SPEC.md` §9.3, resource guard). -/
def defaultMaxRows : Nat := 2000000

variable (fe : FrontEnd D)

/-- A row as JSON values, `NULL` as `null`. -/
def renderRow : {s : Schema D} → Row D s → List Json
  | [], .nil => []
  | t :: _, .cons x xs => (match x with | some v => fe.render t v | none => .null) :: renderRow xs

/-- How one target table column is populated by an `INSERT`: unlisted (`NULL`),
direct copy of a query output column of the same type, or an assignment cast. -/
inductive InsertCol (D : Dialect) (out : Schema D) (t : D.Ty) where
  | none
  | direct (c : Col out t)
  | cast {u : D.Ty} (c : Col out u) (op : D.Op [u] t)

/-- For each column of a table of schema `ts`, starting at position `j`, the query
output column stored there, if any: output column `i` goes to `columns[i]`, with
an assignment cast (`fe.explicitCast`) when the types differ. -/
def insertSources {out : Schema D} (columns : List Nat) :
    (ts : Schema D) → Nat → ElabM (HList (InsertCol D out) ts)
  | [], _ => pure .nil
  | t :: ts, j => do
    let src ← match columns.idxOf? j with
      | none => pure .none
      | some i => match colAt out i with
        | some ⟨u, c⟩ =>
          if h : u = t then pure (.direct (h ▸ c))
          else match fe.explicitCast u t with
            | some op => pure (.cast c op)
            | none => throw (castError fe u t)
        | none => throw (.fail s!"no output column {i}")
    return .cons src (← insertSources columns ts (j + 1))

/-- The table row for a query row: each column from its source (evaluating any
assignment cast), or `NULL`. -/
def fillRow (env : D.Env) {out : Schema D} (r : Row D out) :
    {ts : Schema D} → HList (InsertCol D out) ts → Except Unit (Row D ts)
  | [], .nil => .ok .nil
  | _ :: _, .cons src srcs => do
    let v ← match src with
      | .none => .ok none
      | .direct c => .ok (r.get c)
      | .cast c op => D.evalOp env op (.cons (r.get c) .nil)
    return .cons v (← fillRow env r srcs)

/-- An elaboration error as a response. -/
def ElabError.toResponse : ElabError → Response
  | .unsupported reason => .unsupported reason
  | .untypedNull => .unsupported "untyped NULL"
  | .fail message => .fail message

/-- Lift an elaboration result into a request's outcome. -/
def liftElab {α : Type} : ElabM α → Except Response α :=
  Except.mapError ElabError.toResponse

/-- Elaborate a query against the state's tables. -/
def elaborate (st : State D) (expected : List (Option D.Ty)) (q : RawQuery) :
    Except Response (Σ params out, Query D params out) :=
  liftElab (elabQuery fe (fun name => (st.find? name).map (·.schema)) expected q)

/-- Evaluate an elaborated query under statement parameter arguments `args`, unless
the bound on the intermediate row counts of its plan (`Plan.rowBound`) exceeds
`maxRows`: its rows, `tooLarge`, or `error` for the SQL runtime error. -/
def run (maxRows : Nat) (st : State D) {params out : Schema D} (q : Query D params out)
    (args : Row D params) : Except Response (List (Row D out)) := do
  let (_, bound) := Plan.rowBound st.size [0] q.plan
  if bound > maxRows then throw (.tooLarge bound)
  match execQ fe.env st.db q args with
  | .ok rows => pure rows
  | .error .sql => throw .error
  | .error .outOfFuel => throw (.tooLarge maxRows)
  | .error .opaqueOp => throw (.unsupported "opaque operator")

/-- The probes a `falsify` request selects: all of `probes` when it names none,
else those whose name it lists, in registry order. A listed name that is no
probe's is a `fail`: a filter that silently selected less than it says would read
as a clean run of probes that never ran. -/
def selectProbes (probes : List (Probe D)) : Option (List String) → Except Response (List (Probe D))
  | none => pure probes
  | some names =>
    match names.find? fun n => !probes.any (·.name == n) with
    | some n => throw (.fail s!"unknown probe {n}")
    | none => pure (probes.filter fun p => names.contains p.name)

/-- One request: the next state and the response, or a response that leaves the
state unchanged. A `falsify` request runs the probes of `probes` it selects. -/
def step (probes : List (Probe D)) (maxRows : Nat) (st : State D) :
    Request → Except Response (State D × Response)
  | .hello => pure (st, .hello protocolVersion)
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
    let ⟨params, out, query⟩ ← elaborate fe st (insertExpected tb.schema columns) q
    match params, query with
    | [], query =>
      unless out.length = columns.length do
        throw (.fail s!"the query has {out.length} columns, the insert lists {columns.length}")
      let srcs ← liftElab (insertSources fe (out := out) columns tb.schema 0)
      let rows ← run fe maxRows st query .nil
      let revRows ← match rows.foldlM (init := tb.revRows) fun acc r => do
          return (← fillRow fe.env r srcs) :: acc with
        | .ok rs => pure rs
        | .error () => throw .error
      let tb' := { tb with revRows }
      pure (st.map fun t => if t.name = table then tb' else t, .ok)
    | _ :: _, _ => throw (.fail "insert query cannot take parameters")
  | .query q norm args => do
    let ⟨params, out, query⟩ ← elaborate fe st [] q
    let argRow ← liftElab (elabParamArgs fe params args)
    if norm then
      let (p', trace) := normalize [] .equiv 20 query.plan
      let query' := { query with plan := p' }
      let rows ← run fe maxRows st query' argRow
      pure (st, .rows (out.map fe.tyName) (rows.map (renderRow fe)) query'.plan.errorFree
        (some (!trace.isEmpty)))
    else
      let rows ← run fe maxRows st query argRow
      pure (st, .rows (out.map fe.tyName) (rows.map (renderRow fe)) query.plan.errorFree none)
  | .falsify q falsifyMaxRows names => do
    let selected ← selectProbes probes names
    -- Elaborated exactly as `.query` is, so a query that does not elaborate gets the same
    -- answer. The query's own row guard does not apply: each comparison is bounded instead.
    let ⟨params, _, query⟩ ← elaborate fe st [] q
    match params, query with
    | [], query =>
      let some closedPlan := query.plan.strengthen
        | throw (.fail "internal: strengthen failed on empty parameter frame")
      let report := falsify (renderRow fe) fe.env st.db st.size falsifyMaxRows selected closedPlan
      pure (st, .falsified report)
    | _ :: _, _ => throw (.unsupported "falsify parameterized query")
  | .probeNames => pure (st, .probeNames (probes.map (·.name)))

/-- Handle one request: the next state and the response. A request that does not
succeed leaves the state unchanged. -/
def handle (probes : List (Probe D)) (maxRows : Nat) (st : State D) (req : Request) :
    State D × Response :=
  match step fe probes maxRows st req with
  | .ok next => next
  | .error resp => (st, resp)

/-- Handle one request line and render the response line. A line that does not
decode is `fail`. -/
def handleLine (probes : List (Probe D)) (maxRows : Nat) (st : State D) (line : String) :
    State D × String :=
  let (st', resp) := match parseRequest line with
    | .ok req => handle fe probes maxRows st req
    | .error msg => (st, .fail s!"malformed request: {msg}")
  (st', resp.toJson.compress)

end Sqlemma.Runner
