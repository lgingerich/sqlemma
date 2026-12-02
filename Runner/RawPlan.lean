import Lean.Data.Json
import Sqlemma.Core.Plan

/-!
# Raw plans and requests

The positional, untyped plans the Rust front end sends to `sqlemma-run`, and the
requests that carry them (`SPEC.md` §9.2). Names are already resolved to
positions and the derived forms of `SPEC.md` §4.2 are already desugared; nothing
here is typed. `Runner/Elaborate.lean` turns a `RawQuery` into the typed IR.

Decoding is strict about shape: a plan or expression node is an object with
exactly one key, and every field the wire format names is required. Any decoding
error becomes a `fail` response, since it means the two sides disagree on the
protocol. Join kinds and set operations decode straight into Core's `JoinKind`
and `SetOp`: the front end sends only those, so any other name is a decoding
error.

Decoding recurses with explicit fuel. The caller passes the length of the input
line, which bounds the nesting depth because every nested node opens a bracket,
so the fuel never runs out on a well-formed line.
-/

namespace Sqlemma.Runner

open Lean (Json)

/-- `AND` and `OR`: both operands are Boolean. -/
inductive Connective where
  | and
  | or

/-- `=` and `IS NOT DISTINCT FROM`: the operands share a type, the result is Boolean. -/
inductive Comparison where
  | eq
  | notDistinct

/-- A scalar expression with positional column references and no types. A
literal keeps its canonical type name and its JSON value, which the dialect's
front end decodes.

Operators and SQL functions are separate nodes, resolved separately, so that no
function name written in SQL can reach an operator. The binary forms of `Expr`
are grouped by how they are typed, so that the elaborator has one case per
typing rule. -/
inductive RawExpr where
  /-- Column `index` of the row frame `depth` frames out (always 0 in Core). -/
  | col (depth index : Nat)
  /-- A literal of the named canonical type. -/
  | lit (ty : String) (value : Json)
  /-- A bare `NULL`, typed by its context. -/
  | null
  /-- An operator of SQL syntax (`+`, `<`, `||`, `IN (list)`, ...) by canonical name. -/
  | op (name : String) (args : List RawExpr)
  /-- A SQL function call, by its lower-case name as written. -/
  | call (fn : String) (args : List RawExpr)
  /-- The remaining forms are those of `Expr` (`Core/Plan.lean`), untyped. -/
  | conn (c : Connective) (a b : RawExpr)
  | cmp (c : Comparison) (a b : RawExpr)
  | not (a : RawExpr)
  | ite (c a b : RawExpr)
  | coalesce (a b : RawExpr)
  | isNull (a : RawExpr)

/-- A plan with positional columns. -/
inductive RawPlan where
  | scan (table : String)
  /-- `VALUES` with `arity` columns; each row must have `arity` expressions. -/
  | values (arity : Nat) (rows : List (List RawExpr))
  | filter (input : RawPlan) (pred : RawExpr)
  | project (input : RawPlan) (exprs : List RawExpr)
  | distinct (input : RawPlan)
  /-- A join; `on` indexes the concatenated row, left columns first. -/
  | join (kind : JoinKind) (left right : RawPlan) (on : RawExpr)
  | setOp (op : SetOp) (all : Bool) (left right : RawPlan)

/-- A sort key: a column of the plan's schema, its direction and where `NULL`s go. -/
structure RawSortKey where
  col : Nat
  desc : Bool
  nullsFirst : Bool

/-- A query: a plan, an ordering on its columns, a window, and the number of
leading columns of the plan's schema that are returned, after sorting. The
columns after them are sort keys only (`ORDER BY` an expression not selected). -/
structure RawQuery where
  plan : RawPlan
  order : List RawSortKey
  fetch : Option Nat
  offset : Nat
  width : Nat

/-- A request to `sqlemma-run`. -/
inductive Request where
  /-- Drop every table. -/
  | reset
  /-- Create an empty table with the given canonical column type names. -/
  | createTable (name : String) (columns : List String)
  | dropTable (name : String)
  /-- Append the rows of `query` to `table`; column `i` of the query goes to
  position `columns[i]` of the table, and unlisted positions get `NULL`. -/
  | insert (table : String) (columns : List Nat) (query : RawQuery)
  | query (query : RawQuery)
  /-- Falsify every registered probe at every node of `query`'s plan
  (`Runner/Falsify.lean`), skipping comparisons whose either side's intermediate
  row bound exceeds `maxRows`. -/
  | falsify (query : RawQuery) (maxRows : Nat)

namespace Decode

/-- Decoding is in `Except String`: the message describes the malformed input. -/
abbrev M := Except String

/-- The only key of an object, and its value. -/
def single (j : Json) : M (String × Json) := do
  match (← j.getObj?).toList with
  | [kv] => pure kv
  | _ => throw "expected an object with exactly one key"

/-- A required field of an object. -/
def field (j : Json) (k : String) : M Json := j.getObjVal? k

/-- A required natural-number field. -/
def natField (j : Json) (k : String) : M Nat := do (← field j k).getNat?

/-- A required string field. -/
def strField (j : Json) (k : String) : M String := do (← field j k).getStr?

/-- A required Boolean field. -/
def boolField (j : Json) (k : String) : M Bool := do (← field j k).getBool?

/-- The elements of a JSON array. -/
def elems (j : Json) : M (List Json) := do pure (← j.getArr?).toList

/-- A JSON array of naturals. -/
def nats (j : Json) : M (List Nat) := do (← elems j).mapM (·.getNat?)

/-- A join kind by its wire name. -/
def joinKind : String → M JoinKind
  | "inner" => pure .inner
  | k => throw s!"unknown join kind `{k}`"

/-- A set operation by its wire name. -/
def setOp : String → M SetOp
  | "union" => pure .union
  | op => throw s!"unknown set operation `{op}`"

/-- Decode an expression; `fuel` bounds the nesting depth. -/
def expr : Nat → Json → M RawExpr
  | 0, _ => throw "expression nested too deeply"
  | fuel + 1, j => do
    let (k, v) ← single j
    let sub := expr fuel
    match k with
    | "col" => return .col (← natField v "depth") (← natField v "index")
    | "lit" => return .lit (← strField v "ty") (← field v "value")
    | "null" => if v.isNull then pure .null else throw "`null` expects the value null"
    | "op" => return .op (← strField v "name") (← (← elems (← field v "args")).mapM sub)
    | "call" => return .call (← strField v "fn") (← (← elems (← field v "args")).mapM sub)
    | "not" => return .not (← sub v)
    | "isNull" => return .isNull (← sub v)
    | _ =>
      -- The remaining forms take an array of operands of a fixed length.
      match k, ← (← elems v).mapM sub with
      | "and", [a, b] => pure (.conn .and a b)
      | "or", [a, b] => pure (.conn .or a b)
      | "eq", [a, b] => pure (.cmp .eq a b)
      | "notDistinct", [a, b] => pure (.cmp .notDistinct a b)
      | "ite", [c, a, b] => pure (.ite c a b)
      | "coalesce", [a, b] => pure (.coalesce a b)
      | _, ops => throw s!"unknown expression `{k}` with {ops.length} operands"

/-- Decode a plan; `fuel` bounds the nesting depth. -/
def plan : Nat → Json → M RawPlan
  | 0, _ => throw "plan nested too deeply"
  | fuel + 1, j => do
    let (k, v) ← single j
    let sub := plan fuel
    let e := expr fuel
    match k with
    | "scan" => return .scan (← v.getStr?)
    | "values" =>
      let rows ← (← elems (← field v "rows")).mapM fun r => do (← elems r).mapM e
      return .values (← natField v "arity") rows
    | "filter" => return .filter (← sub (← field v "input")) (← e (← field v "pred"))
    | "project" =>
      return .project (← sub (← field v "input")) (← (← elems (← field v "exprs")).mapM e)
    | "distinct" => return .distinct (← sub v)
    | "join" =>
      return .join (← joinKind (← strField v "kind")) (← sub (← field v "left"))
        (← sub (← field v "right")) (← e (← field v "on"))
    | "setOp" =>
      return .setOp (← setOp (← strField v "op")) (← boolField v "all") (← sub (← field v "left"))
        (← sub (← field v "right"))
    | _ => throw s!"unknown plan `{k}`"

/-- Decode a sort key. -/
def sortKey (j : Json) : M RawSortKey :=
  return { col := ← natField j "col", desc := ← boolField j "desc",
           nullsFirst := ← boolField j "nullsFirst" }

/-- Decode a query. -/
def query (fuel : Nat) (j : Json) : M RawQuery := do
  let fetch ← match ← field j "fetch" with
    | .null => pure none
    | n => some <$> n.getNat?
  return { plan := ← plan fuel (← field j "plan"), order := ← (← elems (← field j "order")).mapM sortKey,
           fetch, offset := ← natField j "offset", width := ← natField j "width" }

/-- Decode a request. -/
def request (fuel : Nat) (j : Json) : M Request := do
  match ← strField j "op" with
  | "reset" => pure .reset
  | "createTable" =>
    return .createTable (← strField j "name") (← (← elems (← field j "columns")).mapM (·.getStr?))
  | "dropTable" => return .dropTable (← strField j "name")
  | "insert" =>
    return .insert (← strField j "table") (← nats (← field j "columns")) (← query fuel (← field j "query"))
  | "query" => return .query (← query fuel (← field j "query"))
  | "falsify" => return .falsify (← query fuel (← field j "query")) (← natField j "maxRows")
  | op => throw s!"unknown op `{op}`"

end Decode

/-- Parse one request line. The fuel is the line's length, which bounds the
nesting depth of any JSON value written on it. -/
def parseRequest (line : String) : Except String Request := do
  Decode.request line.length (← Json.parse line)

end Sqlemma.Runner
