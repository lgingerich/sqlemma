import Runner.Handler
import Runner.Postgres
import Sqlemma.Core.Eq
import Sqlemma.Rewrite.Join

/-!
# `#guard` tests of the runner

Decoding, elaboration (`NULL` typing in each position, overloads, every
`unsupported` reason, `fail` on ill-typed plans), the request handler and the JSON
rendering of results. Most tests drive `handleLine` with request lines built by
the helpers below and compare the exact response lines, so they also pin the wire
format (`Runner/Protocol.lean`), which `conformance/src/protocol.rs` must match. A
`fail` is always compared with its exact message, so a malformed test request
cannot pass as some other `fail`.

`falsify` requests run two probes of these tests' own (`wireProbes`), enough to
pin the shape of the response; the checker and the registry are tested in
`Tests/Falsify.lean`.
-/

namespace Sqlemma.Tests.Runner

open Lean (Json)
open Sqlemma.Runner

/-! ## Helpers: wire-format builders -/

def lit (ty : String) (v : Json) : Json := json% {"lit": {"ty": $(ty), "value": $(v)}}
def int (n : Int) : Json := lit "int" n
def int2 (n : Int) : Json := lit "int2" n
def int4 (n : Int) : Json := lit "int4" n
def float4 (s : String) : Json := lit "float4" s
def real (s : String) : Json := lit "real" s
def cast (e : Json) (ty : String) : Json := json% {"cast": {"expr": $(e), "ty": $(ty)}}
def castNumeric (e : Json) (p s : Nat) : Json :=
  json% {"castNumeric": {"expr": $(e), "precision": $(p), "scale": $(s)}}
def padBpchar (e : Json) (n : Nat) : Json :=
  json% {"padBpchar": {"expr": $(e), "len": $(n)}}
def nullIf (l r : Json) : Json := json% {"nullIf": {"left": $(l), "right": $(r)}}
def simpleCase (op : Json) (whens : List (Json × Json)) (els : Json) : Json :=
  let ws : List Json := whens.map fun (w, t) => Json.arr #[w, t]
  json% {"simpleCase": {"operand": $(op), "whens": $(ws), "elseResult": $(els)}}
def txt (s : String) : Json := lit "text" s
def bpchar (s : String) : Json := lit "bpchar" s
def numeric (s : String) : Json := lit "numeric" s
def date (s : String) : Json := lit "date" s
def time (s : String) : Json := lit "time" s
def timestamp (s : String) : Json := lit "timestamp" s
def timestamptz (s : String) : Json := lit "timestamptz" s
def interval (m d u : Int) : Json :=
  lit "interval" (json% {"months": $(m), "days": $(d), "usec": $(u)})
def bool (b : Bool) : Json := lit "bool" b
def col (i : Nat) : Json := json% {"col": {"depth": 0, "index": $(i)}}
def nul : Json := json% {"null": null}
def op (name : String) (args : List Json) : Json := json% {"op": {"name": $(name), "args": $(args)}}
def call (fn : String) (args : List Json) : Json := json% {"call": {"fn": $(fn), "args": $(args)}}
def un (k : String) (a : Json) : Json := Json.mkObj [(k, a)]
def bin (k : String) (a b : Json) : Json := Json.mkObj [(k, Json.arr #[a, b])]
def ite (c a b : Json) : Json := json% {"ite": [$(c), $(a), $(b)]}

def scan (t : String) : Json := json% {"scan": $(t)}
def values (arity : Nat) (rows : List (List Json)) : Json :=
  json% {"values": {"arity": $(arity), "rows": $(rows)}}
def filter (p e : Json) : Json := json% {"filter": {"input": $(p), "pred": $(e)}}
def project (p : Json) (es : List Json) : Json := json% {"project": {"input": $(p), "exprs": $(es)}}
def distinct (p : Json) : Json := json% {"distinct": $(p)}
def join (kind : String) (l r on : Json) : Json :=
  json% {"join": {"kind": $(kind), "left": $(l), "right": $(r), "on": $(on)}}
def depJoin (kind : String) (l r on : Json) : Json :=
  json% {"depJoin": {"kind": $(kind), "left": $(l), "right": $(r), "on": $(on)}}
def setOp (op : String) (all : Bool) (l r : Json) : Json :=
  json% {"setOp": {"op": $(op), "all": $(all), "left": $(l), "right": $(r)}}
def limit (p : Json) (order : List Json := []) (fetch : Option Nat := none) (offset : Nat := 0) :
    Json :=
  json% {"limit": {"input": $(p), "order": $(order), "fetch": $(fetch), "offset": $(offset)}}
def aggCall (op : String) (args : List Nat) (distinct : Bool := false)
    (filter : Option Nat := none) (order : List Json := []) : Json :=
  json% {"op": $(op), "args": $(args), "distinct": $(distinct), "filter": $(filter), "order": $(order)}
def aggregate (p : Json) (group : Option (List Nat)) (calls : List Json) : Json :=
  json% {"aggregate": {"input": $(p), "group": $(group), "calls": $(calls)}}
def letRel (bound body : Json) : Json :=
  json% {"letRel": {"bound": $(bound), "body": $(body)}}
def letRec (all : Bool) (base step body : Json) : Json :=
  json% {"letRec": {"all": $(all), "base": $(base), "step": $(step), "body": $(body)}}
def relRef (depth : Nat) : Json :=
  json% {"relRef": {"depth": $(depth)}}
/-- `SELECT es` with no `FROM`. -/
def select (es : List Json) : Json := project (values 0 [[]]) es

def rawQuery (plan : Json) (width : Nat) (order : List Json := []) (fetch : Option Nat := none)
    (offset : Nat := 0) : Json :=
  json% {"plan": $(plan), "order": $(order), "fetch": $(fetch), "offset": $(offset),
         "width": $(width)}
def key (c : Nat) (desc nullsFirst : Bool) : Json :=
  json% {"col": $(c), "desc": $(desc), "nullsFirst": $(nullsFirst)}

def query (plan : Json) (width : Nat) (order : List Json := []) (fetch : Option Nat := none)
    (offset : Nat := 0) : String :=
  (json% {"op": "query", "query": $(rawQuery plan width order fetch offset)}).compress
def create (name : String) (cols : List String) : String :=
  (json% {"op": "createTable", "name": $(name), "columns": $(cols)}).compress
def drop (name : String) : String := (json% {"op": "dropTable", "name": $(name)}).compress
def insert (table : String) (cols : List Nat) (plan : Json) (width : Nat) : String :=
  (json% {"op": "insert", "table": $(table), "columns": $(cols),
          "query": $(rawQuery plan width)}).compress
def reset : String := "{\"op\":\"reset\"}"

/-- Drop any filter: false as an `equiv` rule, so a `falsify` response shows a
violation. -/
def dropFilter : Rule Postgres
  | _, _, .filter p _ => some (p, .equiv)
  | _, _, _ => none

/-- The probes `falsify` requests run in these tests: a proved rule and a false
one. -/
def wireProbes : List (Probe Postgres) :=
  [.ofRule "joinComm" [.equiv] joinComm, .ofRule "dropFilter" [.equiv] dropFilter]

/-- The response lines of a session that starts with no tables. -/
def session (lines : List String) (maxRows : Nat := defaultMaxRows) : List String :=
  (lines.foldl (init := (([] : State Postgres), (#[] : Array String))) fun (st, outs) l =>
    let (st', o) := handleLine postgres wireProbes maxRows st l
    (st', outs.push o)).2.toList

/-- The last response line of a session. -/
def last (lines : List String) (maxRows : Nat := defaultMaxRows) : String :=
  (session lines maxRows).getLastD ""

/-- The response line of one request in a fresh session. -/
def answer (line : String) : String := (session [line]).headD ""

def ok : String := r#"{"ok":null}"#
def unsupported (reason : String) : String := (Json.mkObj [("unsupported", reason)]).compress
def fail (message : String) : String := (Json.mkObj [("fail", message)]).compress
/-- The `fail` response to a line that does not decode. -/
def malformed (message : String) : String := fail s!"malformed request: {message}"

/-- A session with `t(int, text)` holding `(1,'a'), (NULL,'b'), (3,NULL), (1,'a')`. -/
def setup : List String :=
  [create "t" ["int", "text"],
   insert "t" [0, 1] (values 2 [[int 1, txt "a"], [nul, txt "b"], [int 3, nul], [int 1, txt "a"]]) 2]

/-- The response to a request after `setup`. -/
def withT (line : String) : String := (session (setup ++ [line])).getLastD ""

/-! ## Decoding -/

#guard parseRequest reset matches .ok .reset
#guard parseRequest (create "t" ["int"]) matches .ok (.createTable "t" ["int"])
#guard parseRequest (query (filter (scan "t") (bin "eq" (col 0) nul)) 1 [key 0 true false] (some 2) 1)
  matches .ok (.query ⟨[], .filter (.scan "t") (.cmp .eq (.col 0 0) .null), [⟨0, true, false⟩], some 2, 1, 1⟩ false [])
#guard parseRequest (query (select [ite (bool true) (op "add" [int 1, nul]) (un "not" (col 0))]) 1)
  matches .ok (.query ⟨[], .project (.values 0 [[]])
    [.ite (.lit "bool" _) (.op "add" [.lit "int" _, .null]) (.not (.col 0 0))], [], none, 0, 1⟩ false [])
#guard parseRequest (query (select [call "abs" [int 1], bin "and" nul nul, bin "notDistinct" nul nul]) 3)
  matches .ok (.query ⟨[], .project _ [.call "abs" [.lit "int" _], .conn .and .null .null,
    .cmp .notDistinct .null .null], [], none, 0, 3⟩ false [])
#guard parseRequest (query (join "inner" (scan "t") (setOp "union" false (scan "u") (scan "v")) (bool true)) 0)
  matches .ok (.query ⟨[], .join .inner (.scan "t") (.setOp .union false (.scan "u") (.scan "v")) _, [], none, 0, 0⟩ false [])
#guard parseRequest (insert "t" [1, 0] (scan "u") 2)
  matches .ok (.insert "t" [1, 0] ⟨[], .scan "u", [], none, 0, 2⟩)
-- A node with two keys, an unknown key, a wrong operand count, a missing field,
-- a non-null `null` payload, a join kind or set operation outside Core, an
-- unknown op and non-JSON are all decoding errors, answered `fail`.
#guard answer (query (Json.mkObj [("scan", "t"), ("distinct", scan "t")]) 0)
  = malformed "expected an object with exactly one key"
#guard answer (query (un "frob" (scan "t")) 0) = malformed "unknown plan `frob`"
#guard answer (query (select [Json.mkObj [("eq", Json.arr #[int 1])]]) 1)
  = malformed "unknown expression `eq` with 1 operands"
#guard answer r#"{"op":"query","query":{"plan":{"scan":"t"},"order":[],"offset":0,"width":0}}"#
  = malformed "property not found: fetch"
#guard answer r#"{"op":"query","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0}}"#
  = malformed "property not found: width"
#guard answer (query (select [un "null" (1 : Nat)]) 1) = malformed "`null` expects the value null"
-- A field the wire format does not define is rejected, not ignored: in a plan node, an
-- expression node, a sort key, a query and a request.
#guard answer (query (Json.mkObj [("setOp", json% {"op": "union", "all": true, "distinct": true,
    "left": $(scan "t"), "right": $(scan "t")})]) 0)
  = malformed "unknown field `distinct` in `setOp`"
#guard answer (query (json% {"values": {"arity": 0, "rows": [], "types": []}}) 0)
  = malformed "unknown field `types` in `values`"
#guard answer (query (select [json% {"col": {"depth": 0, "index": 0, "table": "t"}}]) 1)
  = malformed "unknown field `table` in `col`"
#guard answer (query (select [json% {"lit": {"ty": "int", "value": 1, "collate": "C"}}]) 1)
  = malformed "unknown field `collate` in `lit`"
#guard answer (query (scan "t") 0 [json% {"col": 0, "desc": false, "nullsFirst": true,
    "collate": "C"}])
  = malformed "unknown field `collate` in a sort key"
#guard answer r#"{"op":"query","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":0,"limitBy":7}}"#
  = malformed "unknown field `limitBy` in a query"
#guard answer r#"{"op":"reset","tables":["t"]}"# = malformed "unknown field `tables` in request `reset`"
#guard answer (Json.mkObj [("op", "query"), ("query", rawQuery (scan "t") 0), ("maxRows", (7 : Nat))]).compress
  = malformed "unknown field `maxRows` in request `query`"
#guard parseRequest (query (join "left" (scan "t") (scan "t") (bool true)) 0)
  matches .ok (.query ⟨[], .join .left (.scan "t") (.scan "t") _, [], none, 0, 0⟩ false [])
#guard parseRequest (query (join "full" (scan "t") (scan "t") (bool true)) 0)
  matches .ok (.query ⟨[], .join .full (.scan "t") (.scan "t") _, [], none, 0, 0⟩ false [])
#guard parseRequest (query (setOp "intersect" true (scan "t") (scan "t")) 0)
  matches .ok (.query ⟨[], .setOp .intersect true (.scan "t") (.scan "t"), [], none, 0, 0⟩ false [])
#guard parseRequest (query (setOp "except" false (scan "t") (scan "t")) 0)
  matches .ok (.query ⟨[], .setOp .except false (.scan "t") (.scan "t"), [], none, 0, 0⟩ false [])
#guard parseRequest (query (limit (scan "t") [key 0 true false] (some 2) 1) 1)
  matches .ok (.query ⟨[], .limit (.scan "t") [⟨0, true, false⟩] (some 2) 1, [], none, 0, 1⟩ false [])
#guard answer (query (Json.mkObj [("limit", json% {"input": $(scan "t"), "order": [], "fetch": null,
    "offset": 0, "ties": true})]) 0)
  = malformed "unknown field `ties` in `limit`"
#guard answer (query (join "semi" (scan "t") (scan "t") (bool true)) 0)
  = malformed "unknown join kind `semi`"
#guard answer (query (setOp "minus" true (scan "t") (scan "t")) 0)
  = malformed "unknown set operation `minus`"
#guard answer r#"{"op":"vacuum"}"# = malformed "unknown op `vacuum`"
#guard answer "{\"op\":\"reset\"" = malformed "offset 13: unexpected end of input"
#guard answer "not json" = malformed "offset 0: expected: null"

/-! ## The protocol version

The harness checks it when it starts a runner (`conformance/src/runner.rs`); it
changes with any message shape, on both sides. -/

#guard parseRequest r#"{"op":"hello"}"# matches .ok .hello
#guard answer r#"{"op":"hello"}"# = r#"{"hello":{"protocol":24}}"#
-- It changes nothing.
#guard last (setup ++ [r#"{"op":"hello"}"#, query (scan "t") 1])
  = r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#

/-! ## Rendering of results -/

#guard answer (query (select [int (-9223372036854775808), txt "q\"\\\n", bool false, bool true]) 4)
  = r#"{"rows":{"errorFree":true,"rows":[[-9223372036854775808,"q\"\\\n",false,true]],"types":["int","text","bool","bool"]}}"#
#guard answer (query (values 1 [[int 1], [nul]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[null]],"types":["int"]}}"#
#guard answer (query (values 0 [[], []]) 0) = r#"{"rows":{"errorFree":true,"rows":[[],[]],"types":[]}}"#
#guard withT (query (scan "t") 2)
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a"],[null,"b"],[3,null],[1,"a"]],"types":["int","text"]}}"#

/-! ## Typing of `NULL` -/

-- Escaping type with no context: a bare `NULL` in a select list, `coalesce` of
-- `NULL`s, a `VALUES` column of `NULL`s, or a `UNION` side stays `untyped NULL`.
#guard answer (query (select [nul]) 1) = unsupported "untyped NULL"
#guard answer (query (select [bin "coalesce" nul nul]) 1) = unsupported "untyped NULL"
#guard answer (query (values 1 [[nul], [nul]]) 1) = unsupported "untyped NULL"
#guard answer (query (setOp "union" true (select [nul]) (select [nul])) 1)
  = unsupported "untyped NULL"
#guard answer (query (setOp "union" true (select [int 1]) (select [nul])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[null]],"types":["int"]}}"#
-- Type-independent positions: `IS NULL`, `=`, `IS NOT DISTINCT FROM` and strict
-- comparisons assign a default type when their operands are untyped `NULL`s.
#guard answer (query (select [un "isNull" nul, bin "eq" nul nul, bin "notDistinct" nul nul,
    op "lt" [nul, nul], op "ne" [nul, nul]]) 5)
  = r#"{"rows":{"errorFree":true,"rows":[[true,null,true,null,null]],"types":["bool","bool","bool","bool","bool"]}}"#
#guard answer (query (select [un "isNull" (bin "coalesce" nul nul),
    bin "eq" (ite (bool true) nul nul) nul, op "le" [bin "coalesce" nul nul, nul]]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[true,null,null]],"types":["bool","bool","bool"]}}"#
-- One `NULL` side (including a `NULL`-only `coalesce`/`ite`) takes the other side's type.
#guard answer (query (select [bin "eq" (int 1) nul, bin "notDistinct" nul (txt "a"),
    bin "eq" (bin "coalesce" nul nul) (int 1)]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[null,false,null]],"types":["bool","bool","bool"]}}"#
#guard answer (query (select [ite (bool false) nul (txt "x"), bin "coalesce" nul (int 2)]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[["x",2]],"types":["text","int"]}}"#
#guard answer (query (select [ite (bool true) (int 1) nul, ite (bool false) (int 1) nul]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[1,null]],"types":["int","int"]}}"#
-- Operator arguments: the signature types a `NULL` or `NULL`-only expression.
#guard answer (query (select [op "add" [nul, int 1], op "lt" [nul, txt "a"],
    op "add" [bin "coalesce" nul nul, int 1], op "neg" [op "add" [int 1, nul]]]) 4)
  = r#"{"rows":{"errorFree":false,"rows":[[null,null,null,null]],"types":["int","bool","int","int"]}}"#
-- Arithmetic whose every argument is an untyped `NULL` has no type: PostgreSQL rejects
-- `SELECT - NULL` and `SELECT NULL + NULL` ("operator is not unique"), so it is
-- `unsupported`, also under an operator, a comparison, `IS NULL`, and an insert into a
-- typed column, none of which PostgreSQL lets type it either.
#guard answer (query (select [op "neg" [nul]]) 1) = unsupported "untyped NULL"
#guard answer (query (select [op "pos" [nul]]) 1) = unsupported "untyped NULL"
#guard (["add", "sub", "mul", "div", "mod"].map fun o => answer (query (select [op o [nul, nul]]) 1))
  = List.replicate 5 (unsupported "untyped NULL")
#guard answer (query (select [op "neg" [op "add" [nul, nul]]]) 1) = unsupported "untyped NULL"
#guard answer (query (select [op "add" [int 1, op "neg" [nul]]]) 1) = unsupported "untyped NULL"
#guard answer (query (select [bin "eq" (op "neg" [nul]) (int 1)]) 1) = unsupported "untyped NULL"
#guard answer (query (select [un "isNull" (op "add" [nul, nul])]) 1) = unsupported "untyped NULL"
#guard session [create "u" ["int"], insert "u" [0] (select [op "neg" [nul]]) 1]
  = [ok, unsupported "untyped NULL"]
-- Concatenation and the comparisons keep their default on untyped `NULL`s.
#guard answer (query (select [op "concat" [nul, nul], op "lt" [nul, nul]]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[null,null]],"types":["text","bool"]}}"#
-- Predicates: `NULL` is checked at `bool`.
#guard answer (query (filter (values 1 [[int 1]]) nul) 1) = r#"{"rows":{"errorFree":true,"rows":[],"types":["int"]}}"#
#guard answer (query (select [bin "and" nul (bool true), un "not" nul, bin "or" (bool false) nul]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[null,null,null]],"types":["bool","bool","bool"]}}"#
-- `VALUES`: a column takes the type of its first typed cell.
#guard answer (query (values 2 [[nul, txt "a"], [int 2, nul]]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[null,"a"],[2,null]],"types":["int","text"]}}"#
-- `INSERT`: the target column types `NULL`s in `VALUES`, `project` and nested branches.
#guard session [create "u" ["int", "text"],
    insert "u" [0, 1] (values 2 [[nul, nul]]) 2,
    insert "u" [1, 0] (select [nul, ite (bool true) nul nul]) 2,
    query (scan "u") 2]
  = [ok, ok, ok, r#"{"rows":{"errorFree":true,"rows":[[null,null],[null,null]],"types":["int","text"]}}"#]

/-! ## Operators, functions and casts -/

#guard answer (query (select [op "lt" [txt "a", txt "b"], op "ge" [bool false, bool true],
    op "ne" [int 1, int 1], op "concat" [txt "a", txt "b"], op "pos" [int 5], op "neg" [int 5],
    op "mod" [int (-7), int 2]]) 7)
  = r#"{"rows":{"errorFree":false,"rows":[[true,false,false,"ab",5,-5,-1]],"types":["bool","bool","bool","text","int","int","int"]}}"#
-- A SQL function call never reaches an operator, even under an operator's name:
-- `SELECT add(1, 2)` is a call of a function `Postgres` lacks.
#guard answer (query (select [call "add" [int 1, int 2]]) 1) = unsupported "function add/2"
#guard answer (query (select [call "ceil" [int 1]]) 1) = unsupported "function ceil/1"
-- An operator name or arity the front end never sends is a protocol error; `IN (list)`
-- is not an operator but the node `inList`.
#guard answer (query (select [op "in" [int 1, int 2, int 3]]) 1) = fail "unknown operator in/3"
#guard answer (query (select [op "abs" [int 1]]) 1) = fail "unknown operator abs/1"
#guard answer (query (select [op "add" [int 1]]) 1) = fail "unknown operator add/1"
#guard answer (query (select [op "pos" [txt "a"]]) 1) = unsupported "implicit cast text to int"
#guard answer (query (select [op "add" [txt "a", int 1]]) 1) = unsupported "implicit cast text to int"
#guard answer (query (select [op "lt" [int 1, bool true]]) 1) = unsupported "implicit cast bool to int"
#guard answer (query (select [bin "eq" (int 1) (txt "1")]) 1) = unsupported "implicit cast text to int"
#guard answer (query (filter (values 1 [[int 1]]) (int 1)) 1) = unsupported "implicit cast int to bool"
#guard answer (query (select [bin "or" (bool true) (txt "x")]) 1) = unsupported "implicit cast text to bool"
#guard answer (query (select [ite (int 1) (int 1) (int 2)]) 1) = unsupported "implicit cast int to bool"
#guard answer (query (values 1 [[int 1], [txt "a"]]) 1) = unsupported "implicit cast text to int"
#guard answer (query (setOp "union" true (select [int 1]) (select [txt "a"])) 1)
  = unsupported "implicit cast text to int"
#guard withT (insert "t" [0] (select [txt "a"]) 1) = unsupported "implicit cast text to int"

/-! ## `int4`, `real`, casts and numeric promotions -/

#guard parseRequest (query (select [cast (int4 1) "real"]) 1)
  matches .ok (.query ⟨[], .project _ [.cast (.lit "int4" _) "real"], [], none, 0, 1⟩ false [])
#guard answer (query (select [json% {"cast": {"expr": $(int 1), "ty": "real", "extra": 1}}]) 1)
  = malformed "unknown field `extra` in `cast`"
#guard answer (query (select [int4 7, real "1.5"]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[7,{"real":4609434218613702656}]],"types":["int4","real"]}}"#
-- Widening: `int4 + int` → `int`, `int4 + real` → `real`, `int + real` → `real`.
#guard answer (query (select [op "add" [int4 1, int 2], op "add" [int4 1, real "0.5"],
    op "add" [int 2, real "0.5"]]) 3)
  = r#"{"rows":{"errorFree":false,"rows":[[3,{"real":4609434218613702656},{"real":4612811918334230528}]],"types":["int","real","real"]}}"#
-- `VALUES` and `UNION ALL` widen to the common numeric type.
#guard answer (query (values 1 [[int4 1], [real "1.5"]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"real":4607182418800017408}],[{"real":4609434218613702656}]],"types":["real"]}}"#
#guard answer (query (setOp "union" true (select [int4 1]) (select [int 2])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[2]],"types":["int"]}}"#
-- Explicit casts: numeric casts work (including round-half-to-even and overflow errors);
-- non-numeric casts are `unsupported`.
#guard answer (query (select [cast (real "2.5") "int4", cast (real "3.5") "int4",
    cast (int 42) "int4", cast nul "real"]) 4)
  = r#"{"rows":{"errorFree":false,"rows":[[2,4,42,null]],"types":["int4","int4","int4","real"]}}"#
#guard answer (query (select [cast (int 3000000000) "int4"]) 1) = r#"{"error":null}"#
#guard answer (query (select [cast (int 1) "text"]) 1) = unsupported "cast int to text"
#guard answer (query (select [op "mod" [real "5.0", real "2.0"]]) 1) = unsupported "operator mod on real"
-- `INSERT` assignment casts: widening and narrowing numeric casts, with runtime error on overflow.
#guard session [create "n" ["int4", "real"],
    insert "n" [0, 1] (values 2 [[real "2.5", int4 1]]) 2,
    insert "n" [0] (values 1 [[int 3000000000]]) 1,
    query (scan "n") 2]
  = [ok, ok, r#"{"error":null}"#, r#"{"rows":{"errorFree":true,"rows":[[2,{"real":4607182418800017408}]],"types":["int4","real"]}}"#]

/-! ## `IN (list)` -/

def inList (x : Json) (items : List Json) : Json := json% {"inList": {"expr": $(x), "list": $(items)}}

-- Kleene `or` of `=`: `TRUE` on a match, else `NULL` if some comparison is `NULL`.
#guard answer (query (select [inList (int4 1) [int4 2, int4 1], inList (int4 1) [int4 2],
    inList (int4 1) [int4 2, nul], inList (int4 1) [nul, int4 1], inList nul [int4 1, int4 2],
    un "not" (inList (int4 1) [int4 2, nul]), inList nul [nul, nul]]) 7)
  = r#"{"rows":{"errorFree":true,"rows":[[true,false,null,true,null,null,null]],"types":["bool","bool","bool","bool","bool","bool","bool"]}}"#
-- Error-strict: every item is evaluated, even after a match.
#guard answer (query (select [inList (int4 1) [int4 1, op "div" [int4 1, int4 0]]]) 1)
  = r#"{"error":null}"#
-- The items that read no column, and `x`, are compared at their common type (here
-- `real`), so `2^53 + 1` matches `2^53` once both are rounded to `float8`; compared
-- alone, as an `int`, it does not.
#guard answer (query (select [inList (int 9007199254740993) [int 9007199254740992, real "0.5"],
    inList (int 9007199254740993) [int 9007199254740992]]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[true,false]],"types":["bool","bool"]}}"#
-- An item that reads the current row is compared with `x` on its own, at the pair's
-- common type (`int`), so the same `2^53` read from a column does not match.
#guard answer (query (project (values 1 [[int 9007199254740992]])
    [inList (int 9007199254740993) [col 0, real "0.5"]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[false]],"types":["bool"]}}"#
#guard withT (query (project (scan "t") [inList (col 0) [int4 2, col 0], inList (col 1) [txt "a"]]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[true,true],[null,false],[true,null],[true,true]],"types":["bool","bool"]}}"#
#guard answer (query (select [inList (int4 1) [txt "a", int4 1]]) 1)
  = unsupported "implicit cast text to int4"
#guard answer (query (select [inList (int4 1) []]) 1) = fail "IN with an empty list"
#guard answer (query (select [json% {"inList": {"expr": $(int 1), "list": [], "neg": true}}]) 1)
  = malformed "unknown field `neg` in `inList`"

/-! ## Subqueries -/

def colAt (depth i : Nat) : Json := json% {"col": {"depth": $(depth), "index": $(i)}}
def scalarQ (p : Json) (mode : String := "errorOnMany") : Json :=
  json% {"scalar": {"mode": $(mode), "plan": $(p)}}
def quantQ (q : String) (p pred : Json) : Json :=
  json% {"quant": {"quant": $(q), "plan": $(p), "pred": $(pred)}}

#guard parseRequest (query (select [quantQ "any" (scan "t") (bool true)]) 1)
  matches .ok (.query ⟨[], .project _ [.quant .any (.scan "t") (.lit "bool" _)], [], none, 0, 1⟩ false [])
-- A scalar subquery: `NULL` on no row, its value on one, an error on two.
#guard answer (query (select [scalarQ (select [int4 7]), scalarQ (filter (select [int 1]) (bool false))]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[7,null]],"types":["int4","int"]}}"#
#guard answer (query (select [scalarQ (values 1 [[int 1], [int 1]])]) 1) = r#"{"error":null}"#
-- The expected type reaches a `NULL` the subquery selects.
#guard withT (insert "t" [0] (select [scalarQ (select [nul])]) 1) = ok
-- `EXISTS`, `1 IN (2, NULL)`, `1 NOT IN (2, NULL)` and `1 < ALL (empty)`.
#guard answer (query (select [quantQ "any" (values 1 [[cast nul "int"]]) (bool true),
    quantQ "any" (values 1 [[int 2], [nul]]) (bin "eq" (int 1) (colAt 0 0)),
    un "not" (quantQ "any" (values 1 [[int 2], [nul]]) (bin "eq" (int 1) (colAt 0 0))),
    quantQ "all" (filter (select [int 1]) (bool false)) (op "lt" [int 1, colAt 0 0])]) 4)
  = r#"{"rows":{"errorFree":true,"rows":[[true,null,null,true]],"types":["bool","bool","bool","bool"]}}"#
-- Correlation: depth 1 inside the subquery's filter is the row of `t`.
#guard withT (query (project (scan "t")
    [scalarQ (filter (values 1 [[int 1], [int 3]]) (bin "eq" (colAt 0 0) (colAt 1 0)))]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#
#guard withT (query (filter (scan "t") (quantQ "any" (values 1 [[int 3]])
    (bin "eq" (colAt 1 0) (colAt 0 0)))) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[3]],"types":["int"]}}"#
-- The comparison of `IN (subquery)` is typed like any `=`: at the common type.
#guard answer (query (select [quantQ "any" (select [real "1.0"]) (bin "eq" (int4 1) (colAt 0 0))]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#
#guard answer (query (select [scalarQ (select [int 1, int 2])]) 1)
  = fail "a scalar subquery returns 2 columns"
#guard answer (query (select [quantQ "some" (scan "t") (bool true)]) 1)
  = malformed "unknown quantifier `some`"
#guard answer (query (select [scalarQ (select [int 1]) "first"]) 1)
  = malformed "unknown scalar subquery mode `first`"
#guard answer (query (select [json% {"scalar": {"mode": "anyRow", "plan": $(scan "t"), "x": 1}}]) 1)
  = malformed "unknown field `x` in `scalar`"
#guard answer (query (select [json% {"quant": {"quant": "any", "plan": $(scan "t")}}]) 1)
  = malformed "property not found: pred"

/-! ## `fail`: ill-formed plans on supported constructs -/

#guard answer (query (scan "nope") 0) = fail "unknown table nope"
#guard withT (query (project (scan "t") [col 2]) 1) = fail "column 0.2 is out of range"
#guard withT (query (project (scan "t") [json% {"col": {"depth": 1, "index": 0}}]) 1)
  = fail "column 1.0 is out of range"
#guard withT (query (scan "t") 3) = fail "output column 2 is out of range"
#guard withT (query (scan "t") 1 [key 5 false true]) = fail "sort column 5 is out of range"
#guard answer (query (values 2 [[int 1]]) 1) = fail "a row of 1 values in VALUES of arity 2"
#guard answer (query (setOp "union" true (select [int 1]) (select [int 1, int 2])) 1)
  = fail "set operation sides have 1 and 2 columns"
#guard answer (query (select [lit "uuid" "00000000-0000-0000-0000-000000000000"]) 1) = fail "unknown type name uuid"
#guard answer (query (select [lit "int" "1"]) 1) = fail "an int literal needs a JSON integer"
#guard answer (query (select [int 9223372036854775808]) 1)
  = fail "integer literal 9223372036854775808 is outside the 64-bit range"
#guard answer (create "x" ["varchar"]) = fail "unknown type name varchar"

/-! ## Evaluation through the handler -/

-- Filter, join (columns of the concatenated row), distinct, union all.
#guard withT (query (project (filter (scan "t") (bin "eq" (col 0) (int 1))) [col 1]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[["a"],["a"]],"types":["text"]}}"#
#guard withT (query (project (join "inner" (scan "t") (values 1 [[int 3]]) (bin "eq" (col 0) (col 2)))
    [col 1, col 2]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[null,3]],"types":["text","int"]}}"#
#guard withT (query (distinct (scan "t")) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a"],[null,"b"],[3,null]],"types":["int","text"]}}"#
#guard withT (query (setOp "union" true (select [int 7, txt "z"]) (scan "t")) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[7],[1],[null],[3],[1]],"types":["int"]}}"#
-- Outer joins (`LEFT`, `FULL`), `INTERSECT` / `EXCEPT` (`ALL` and `DISTINCT`), and inner `LIMIT`.
#guard withT (query (project (join "left" (scan "t") (values 1 [[int 3]]) (bin "eq" (col 0) (col 2)))
    [col 0, col 2]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[3,3],[1,null],[null,null],[1,null]],"types":["int","int"]}}"#
#guard withT (query (project (join "full" (values 1 [[int 1], [int 2]]) (values 1 [[int 2], [int 3]])
    (bin "eq" (col 0) (col 1))) [col 0, col 1]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[2,2],[1,null],[null,3]],"types":["int","int"]}}"#
#guard withT (query (setOp "union" false (select [int 1, txt "a"]) (scan "t")) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a"],[null,"b"],[3,null]],"types":["int","text"]}}"#
#guard withT (query (setOp "intersect" true (values 1 [[int 1], [int 1], [int 1]])
    (project (scan "t") [col 0])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[1]],"types":["int"]}}"#
#guard withT (query (setOp "intersect" false (values 1 [[int 1], [int 1], [int 1]])
    (project (scan "t") [col 0])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1]],"types":["int"]}}"#
#guard withT (query (setOp "except" true (values 1 [[int 1], [int 1], [int 1], [int 9]])
    (project (scan "t") [col 0])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[9]],"types":["int"]}}"#
#guard withT (query (setOp "except" false (values 1 [[int 1], [int 1], [int 1], [int 9], [int 9]])
    (project (scan "t") [col 0])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[9]],"types":["int"]}}"#
#guard withT (query (limit (scan "t") [key 0 false false] (some 2) 1) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[1],[3]],"types":["int"]}}"#
-- Aggregates: scalar (`GROUP BY` none), grouped, `DISTINCT`, `FILTER`, `COUNT(*)`, empty input, errors.
#guard parseRequest (query (aggregate (scan "t") (some [0]) [aggCall "countStar" []]) 2)
  matches .ok (.query ⟨[], .aggregate (.scan "t") (some [0]) [⟨"countStar", [], false, none, []⟩], [], none, 0, 2⟩ false [])
#guard answer (query (json% {"aggregate": {"input": $(scan "t"), "group": null, "calls": [], "extra": 1}}) 0)
  = malformed "unknown field `extra` in `aggregate`"
#guard answer (query (aggregate (scan "t") none [json% {"op": "countStar", "args": [], "distinct": false, "filter": null, "order": [], "extra": 1}]) 1)
  = malformed "unknown field `extra` in an aggregate call"
#guard withT (query (aggregate (scan "t") none [aggCall "countStar" [], aggCall "count" [0], aggCall "count" [0] true, aggCall "min" [0], aggCall "max" [1]]) 5)
  = r#"{"rows":{"errorFree":true,"rows":[[4,3,2,1,"b"]],"types":["int","int","int","int","text"]}}"#
#guard withT (query (aggregate (filter (scan "t") (bool false)) none [aggCall "countStar" [], aggCall "count" [0], aggCall "min" [0]]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[0,0,null]],"types":["int","int","int"]}}"#
#guard withT (query (aggregate (scan "t") (some [0]) [aggCall "countStar" [], aggCall "max" [1]]) 3 [key 0 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,2,"a"],[3,1,null],[null,1,"b"]],"types":["int","int","text"]}}"#
#guard withT (query (aggregate (filter (scan "t") (bool false)) (some [0]) [aggCall "countStar" []]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[],"types":["int","int"]}}"#
-- `COUNT(NULL)` and `FILTER (WHERE NULL)` type via expected types; `SUM(text)` / `MIN(bool)` are `unsupported`.
#guard answer (query (aggregate (select [nul, nul]) none [aggCall "count" [0] false (some 1)]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[0]],"types":["int"]}}"#
#guard withT (query (aggregate (scan "t") none [aggCall "sum" [1]]) 1) = unsupported "aggregate sum on text"
#guard answer (query (aggregate (select [bool true]) none [aggCall "min" [0]]) 1) = unsupported "aggregate min on bool"
-- `SUM(int4)` returns `int`, `AVG(int4)` / `SUM(int)` return `numeric`.
#guard answer (query (aggregate (values 1 [[int4 1], [int4 2], [nul]]) none [aggCall "sum" [0], aggCall "avg" [0]]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[3,{"numeric":"1.5000000000000000"}]],"types":["int","numeric"]}}"#
-- Ordering on a column that is not returned, with `NULLS LAST`, offset and fetch.
#guard withT (query (project (scan "t") [col 1, col 0]) 1 [key 1 true false] (some 2) 1)
  = r#"{"rows":{"errorFree":true,"rows":[["a"],["a"]],"types":["text"]}}"#
#guard withT (query (scan "t") 1 [key 0 false true]) = r#"{"rows":{"errorFree":true,"rows":[[null],[1],[1],[3]],"types":["int"]}}"#
-- Runtime errors (division/remainder by zero, 64-bit overflow) are `error`.
#guard answer (query (select [op "div" [int 1, int 0]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "mod" [int 1, int 0]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "add" [int 9223372036854775807, int 1]]) 1) = r#"{"error":null}"#

/-! ## State requests -/

-- An insert with permuted columns; the unlisted column is `NULL`.
#guard session [create "u" ["int", "text", "bool"], insert "u" [2, 0] (select [bool true, int 5]) 2,
    query (scan "u") 3]
  = [ok, ok, r#"{"rows":{"errorFree":true,"rows":[[5,null,true]],"types":["int","text","bool"]}}"#]
-- An insert from a query over another table.
#guard last (setup ++ [create "u" ["text"], insert "u" [0] (project (scan "t") [col 1]) 1,
    query (scan "u") 1])
  = r#"{"rows":{"errorFree":true,"rows":[["a"],["b"],[null],["a"]],"types":["text"]}}"#
-- Successive inserts keep insertion order, across and within inserts.
#guard last (setup ++ [insert "t" [0] (values 1 [[int 5], [int 6]]) 1,
    insert "t" [0] (select [int 7]) 1, query (scan "t") 1])
  = r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1],[5],[6],[7]],"types":["int"]}}"#
-- Creating an existing table, dropping or inserting into a missing one, and bad
-- insert positions fail.
#guard session [create "u" ["int"], create "u" ["text"]] = [ok, fail "table u already exists"]
#guard answer (drop "u") = fail "unknown table u"
#guard answer (insert "u" [0] (select [int 1]) 1) = fail "unknown table u"
#guard withT (insert "t" [0, 0] (select [int 1, int 2]) 2)
  = fail "insert columns must be distinct positions of the table"
#guard withT (insert "t" [2] (select [int 1]) 1)
  = fail "insert columns must be distinct positions of the table"
#guard withT (insert "t" [0] (select [int 1, int 2]) 2)
  = fail "the query has 2 columns, the insert lists 1"
-- Drop and reset.
#guard session [create "u" ["int"], drop "u", query (scan "u") 1, create "u" ["text"]]
  = [ok, ok, fail "unknown table u", ok]
#guard session [create "u" ["int"], create "v" ["int"], reset, query (scan "u") 1,
    query (scan "v") 1, create "u" ["int"]]
  = [ok, ok, ok, fail "unknown table u", fail "unknown table v", ok]

/-! ## A failed request leaves the state unchanged -/

-- A runtime error in the middle of an insert adds no row.
#guard (session (setup ++ [insert "t" [0] (values 1 [[int 9], [op "div" [int 1, int 0]]]) 1,
    query (scan "t") 1])).drop 2
  = [r#"{"error":null}"#, r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#]
-- So does an unsupported insert, a failed create and a malformed line.
#guard (session (setup ++ [insert "t" [1] (select [int 1]) 1, create "t" ["int"], "{",
    query (project (scan "t") [col 1]) 1])).drop 2
  = [unsupported "implicit cast int to text", fail "table t already exists",
     malformed "offset 1: unexpected end of input",
     r#"{"rows":{"errorFree":true,"rows":[["a"],["b"],[null],["a"]],"types":["text"]}}"#]

/-! ## The resource guard -/

/-- A join of `t` with itself on `TRUE`, filtered to nothing. -/
def selfJoin : String :=
  query (filter (join "inner" (scan "t") (scan "t") (bool true)) (bool false)) 1

-- The bound is the largest intermediate count: here the 4 × 4 join, although the
-- filter keeps no row.
#guard last (setup ++ [selfJoin]) (maxRows := 15) = r#"{"tooLarge":16}"#
#guard last (setup ++ [selfJoin]) (maxRows := 16) = r#"{"rows":{"errorFree":true,"rows":[],"types":["int"]}}"#
-- `values` counts its rows; `project` and `distinct` keep their input's bound.
#guard last [query (distinct (project (values 1 [[int 1], [int 2]]) [col 0])) 1] (maxRows := 1)
  = r#"{"tooLarge":2}"#
-- Unions add; a too-large insert changes nothing.
#guard (session (setup ++ [insert "t" [0, 1] (setOp "union" true (scan "t") (scan "t")) 2,
    query (scan "t") 1]) (maxRows := 7)).drop 2
  = [r#"{"tooLarge":8}"#, r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#]
-- An unsupported query reports its reason, not the bound.
#guard last (setup ++ [query (join "inner" (scan "t") (scan "t") (call "ceil" [int 1])) 1])
    (maxRows := 1) = unsupported "function ceil/1"
-- A subquery is evaluated once per row: a filter over `t` whose predicate scans `t`
-- reads 4 × 4 rows.
#guard last (setup ++ [query (filter (scan "t") (quantQ "any" (scan "t") (bool true))) 1])
    (maxRows := 15) = r#"{"tooLarge":16}"#
#guard last (setup ++ [query (filter (scan "t") (quantQ "any" (scan "t") (bool true))) 1])
    (maxRows := 16) = r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#

/-! ## Falsification requests

The checker and the registry are tested in `Tests/Falsify.lean`; these pin the
request and the response on the wire, which `conformance/src/protocol.rs` must match,
with the two probes of `wireProbes`. The Rust tests (`conformance/src/protocol.rs`)
read this file and decode every `falsified` response pinned below as a raw string,
so the two sides share each line; keep each one raw string. -/

def falsifyReq (plan : Json) (width : Nat) (maxRows : Nat) (probes : Option (List String) := none) :
    String :=
  (json% {"op": "falsify", "query": $(rawQuery plan width), "maxRows": $(maxRows),
          "probes": $(probes)}).compress

/-- A filter on a conjunction over a self-join of `t` (bound 16). -/
def splitJoin : Json :=
  filter (join "inner" (scan "t") (scan "t") (bool true))
    (bin "and" (bin "eq" (col 0) (int 1)) (un "isNull" (col 3)))

#guard parseRequest (falsifyReq (scan "t") 2 7) matches .ok (.falsify ⟨[], .scan "t", [], none, 0, 2⟩ 7 none)
#guard parseRequest (falsifyReq (scan "t") 2 7 (some ["joinComm"]))
  matches .ok (.falsify ⟨[], .scan "t", [], none, 0, 2⟩ 7 (some ["joinComm"]))
-- A tally for every probe, in order, including one that never fired; and a violation, with
-- each side's row count and the rows it has that the other lacks: dropping the filter on
-- `c₀ = 1` adds the rows `(3, NULL)` and `(NULL, 'b')`.
#guard withT (falsifyReq (filter (scan "t") (bin "eq" (col 0) (int 1))) 2 100)
  = r#"{"falsified":{"probes":[{"checked":0,"name":"joinComm","relation":"equiv","skipped":0,"violated":0},{"checked":1,"name":"dropFilter","relation":"equiv","skipped":0,"violated":1}],"violations":[{"node":0,"original":{"rows":{"count":2,"sample":[]}},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":4,"sample":[[3,null],[null,"b"]]}}}]}}"#
-- An error is a side of its own, and the other side shows its first rows: the filter on
-- `1 / c₀ = 1` fails on the row 0, which dropping it keeps.
#guard answer (falsifyReq (filter (values 1 [[int 0]]) (bin "eq" (op "div" [int 1, col 0]) (int 1))) 1 100)
  = r#"{"falsified":{"probes":[{"checked":0,"name":"joinComm","relation":"equiv","skipped":0,"violated":0},{"checked":1,"name":"dropFilter","relation":"equiv","skipped":0,"violated":1}],"violations":[{"node":0,"original":{"error":null},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":1,"sample":[[0]]}}}]}}"#
-- The request's row limit skips a comparison either side of which is over it, counted as
-- skipped and never as a violation: the self-join's bound is 16.
#guard withT (falsifyReq splitJoin 1 15)
  = r#"{"falsified":{"probes":[{"checked":0,"name":"joinComm","relation":"equiv","skipped":1,"violated":0},{"checked":0,"name":"dropFilter","relation":"equiv","skipped":1,"violated":0}],"violations":[]}}"#
-- The runner's query guard does not apply to falsification, and the state is unchanged.
#guard last (setup ++ [query (join "inner" (scan "t") (scan "t") (bool true)) 2]) (maxRows := 4)
  = r#"{"tooLarge":16}"#
#guard last (setup ++ [falsifyReq (join "inner" (scan "t") (scan "t") (bool true)) 2 100])
    (maxRows := 4)
  = r#"{"falsified":{"probes":[{"checked":1,"name":"joinComm","relation":"equiv","skipped":0,"violated":0},{"checked":0,"name":"dropFilter","relation":"equiv","skipped":0,"violated":0}],"violations":[]}}"#
#guard (session (setup ++ [falsifyReq splitJoin 1 100, query (scan "t") 1])).getLastD ""
  = r#"{"rows":{"errorFree":true,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#
-- A query that does not elaborate answers as a `query` request does.
#guard answer (falsifyReq (scan "nope") 0 100) = fail "unknown table nope"
#guard withT (falsifyReq (project (scan "t") [call "ceil" [int 1]]) 1 100)
  = unsupported "function ceil/1"
#guard answer r#"{"op":"falsify","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":0},"probes":null}"#
  = malformed "property not found: maxRows"
#guard answer r#"{"op":"falsify","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":0},"maxRows":1}"#
  = malformed "property not found: probes"
#guard answer r#"{"op":"falsify","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":0},"maxRows":1,"probes":[1]}"#
  = malformed "String expected"

/-! ### The probe filter (protocol 8)

A request that names probes runs only those: the query below violates
`dropFilter`, and with only `joinComm` selected the report has `joinComm`'s
tally alone and no violation, so `dropFilter` was not evaluated. An empty list
runs no probe. A name that is no probe's is a `fail`, and `probeNames` lists the
registered names in order. -/

#guard withT (falsifyReq (filter (scan "t") (bin "eq" (col 0) (int 1))) 2 100 (some ["joinComm"]))
  = r#"{"falsified":{"probes":[{"checked":0,"name":"joinComm","relation":"equiv","skipped":0,"violated":0}],"violations":[]}}"#
#guard withT (falsifyReq (filter (scan "t") (bin "eq" (col 0) (int 1))) 2 100 (some ["dropFilter"]))
  = r#"{"falsified":{"probes":[{"checked":1,"name":"dropFilter","relation":"equiv","skipped":0,"violated":1}],"violations":[{"node":0,"original":{"rows":{"count":2,"sample":[]}},"probe":"dropFilter","relation":"equiv","rewritten":{"rows":{"count":4,"sample":[[3,null],[null,"b"]]}}}]}}"#
#guard withT (falsifyReq (filter (scan "t") (bin "eq" (col 0) (int 1))) 2 100 (some []))
  = r#"{"falsified":{"probes":[],"violations":[]}}"#
-- The order of the names does not matter: the report keeps registry order.
#guard withT (falsifyReq (scan "t") 2 100 (some ["dropFilter", "joinComm"]))
  = r#"{"falsified":{"probes":[{"checked":0,"name":"joinComm","relation":"equiv","skipped":0,"violated":0},{"checked":0,"name":"dropFilter","relation":"equiv","skipped":0,"violated":0}],"violations":[]}}"#
#guard withT (falsifyReq (scan "t") 2 100 (some ["joinComm", "joinComm@lhs"]))
  = fail "unknown probe joinComm@lhs"
#guard answer r#"{"op":"probeNames"}"# = r#"{"probeNames":["joinComm","dropFilter"]}"#
#guard answer r#"{"op":"probeNames","all":true}"# = malformed "unknown field `all` in request `probeNames`"

/-! ### `bpchar` (`CHAR(n)`, M5.1) -/

def setupBpchar : List String :=
  [create "b" ["bpchar", "text"],
   insert "b" [0, 1] (values 2 [[bpchar "ab   ", txt "x"]]) 2,
   insert "b" [0, 1] (values 2 [[txt "ab", txt "y"], [nul, txt "z"]]) 2]

-- `bpchar` table creation, `text → bpchar` assignment cast on `INSERT`, rendering
#guard last (setupBpchar ++ [query (scan "b") 2])
  = r#"{"rows":{"errorFree":true,"rows":[["ab   ","x"],["ab","y"],[null,"z"]],"types":["bpchar","text"]}}"#
-- `bpchar` = `text` promotes `bpchar` to `text` via `bpcharToText` (stripping trailing spaces)
#guard last (setupBpchar ++ [query (project (scan "b") [bin "eq" (col 0) (txt "ab")]) 1])
  = r#"{"rows":{"errorFree":true,"rows":[[true],[true],[null]],"types":["bool"]}}"#
-- `bpchar || text` strips trailing spaces from `bpchar` via `bpcharToText`
#guard last (setupBpchar ++ [query (project (scan "b") [op "concat" [col 0, col 1]]) 1])
  = r#"{"rows":{"errorFree":true,"rows":[["abx"],["aby"],[null]],"types":["text"]}}"#
-- `COALESCE(bpchar, 'none')` resolves the string literal to `bpchar` (PostgreSQL `unknown` resolution)
#guard last (setupBpchar ++ [query (project (scan "b") [bin "coalesce" (col 0) (txt "none")]) 1])
  = r#"{"rows":{"errorFree":true,"rows":[["ab   "],["ab"],["none"]],"types":["bpchar"]}}"#
-- `DISTINCT` and `GROUP BY` on `bpchar` collapse trailing-space variants
#guard last (setupBpchar ++ [query (distinct (project (scan "b") [col 0])) 1])
  = r#"{"rows":{"errorFree":true,"rows":[["ab   "],[null]],"types":["bpchar"]}}"#
-- `COUNT`, `MIN`, `MAX` on `bpchar`; `SUM` rejected
#guard last (setupBpchar ++ [query (aggregate (scan "b") none [aggCall "count" [0], aggCall "min" [0], aggCall "max" [0]]) 3])
  = r#"{"rows":{"errorFree":true,"rows":[[2,"ab   ","ab   "]],"types":["int","bpchar","bpchar"]}}"#
#guard last (setupBpchar ++ [query (aggregate (scan "b") none [aggCall "sum" [0]]) 1])
  = unsupported "aggregate sum on bpchar"

/-! ### `numeric` (`NUMERIC` / `DECIMAL`, M5.2) -/

def setupNumeric : List String :=
  [create "n" ["numeric", "int4"],
   insert "n" [0, 1] (values 2 [[numeric "1.0", int4 2]]) 2,
   insert "n" [0, 1] (values 2 [[numeric "1.00", int4 3], [nul, int4 4]]) 2]

-- `numeric` table creation, scale-preserving rendering as `{"numeric": "..."}`
#guard last (setupNumeric ++ [query (scan "n") 2])
  = r#"{"rows":{"errorFree":true,"rows":[[{"numeric":"1.0"},2],[{"numeric":"1.00"},3],[null,4]],"types":["numeric","int4"]}}"#
-- `numeric + int4` promotes `int4` to `numeric`
#guard last (setupNumeric ++ [query (project (scan "n") [op "add" [col 0, col 1]]) 1])
  = r#"{"rows":{"errorFree":false,"rows":[[{"numeric":"3.0"}],[{"numeric":"4.00"}],[null]],"types":["numeric"]}}"#
-- `numeric + real` promotes `numeric` to `real`
#guard last [query (select [op "add" [numeric "1.5", real "0.5"]]) 1]
  = r#"{"rows":{"errorFree":false,"rows":[[{"real":4611686018427387904}]],"types":["real"]}}"#
-- `DISTINCT` collapses `1.0` and `1.00`
#guard last (setupNumeric ++ [query (distinct (project (scan "n") [col 0])) 1])
  = r#"{"rows":{"errorFree":true,"rows":[[{"numeric":"1.0"}],[null]],"types":["numeric"]}}"#
-- `SUM` and `AVG` on `numeric` (`select_div_scale`: `2.00 / 2 = 1.00000000000000000000`)
#guard last (setupNumeric ++ [query (aggregate (scan "n") none [aggCall "sum" [0], aggCall "avg" [0]]) 2])
  = r#"{"rows":{"errorFree":false,"rows":[[{"numeric":"2.00"},{"numeric":"1.00000000000000000000"}]],"types":["numeric","numeric"]}}"#

/-! ### `date`, `timestamp`, `interval`, and `extract` (M5.3) -/

def setupTemporal : List String :=
  [create "d" ["date", "timestamp", "interval"],
   insert "d" [0, 1, 2]
     (values 3 [[date "1998-09-02", timestamp "2024-01-31 12:30:00", interval 0 90 0],
                [date "1998-09-03", nul, interval 0 0 86400000000]]) 3]

-- Rendering of `date`, `timestamp`, and `interval`
#guard last (setupTemporal ++ [query (scan "d") 3])
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"1998-09-02"},{"timestamp":"2024-01-31 12:30:00"},{"interval":{"days":90,"months":0,"usec":0}}],[{"date":"1998-09-03"},null,{"interval":{"days":0,"months":0,"usec":86400000000}}]],"types":["date","timestamp","interval"]}}"#
-- TPC-H Q1 pattern: `date <= date '1998-12-01' - interval '90' day` (implicit `date → timestamp` promotion)
#guard last (setupTemporal ++ [query (project (scan "d")
    [op "le" [col 0, op "sub" [date "1998-12-01", interval 0 90 0]]]) 1])
  = r#"{"rows":{"errorFree":false,"rows":[[true],[false]],"types":["bool"]}}"#
-- `EXTRACT(YEAR FROM date)` returns `numeric`
#guard last (setupTemporal ++ [query (project (scan "d") [op "extract_year" [col 0]]) 1])
  = r#"{"rows":{"errorFree":true,"rows":[[{"numeric":"1998"}],[{"numeric":"1998"}]],"types":["numeric"]}}"#
-- Explicit `CAST(timestamp AS date)`
#guard last (setupTemporal ++ [query (project (scan "d") [cast (col 1) "date"]) 1])
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"2024-01-31"}],[null]],"types":["date"]}}"#

/-! ### `LIKE` and `SUBSTRING` (M5.4) -/

-- `LIKE` / `LIKE ... ESCAPE` on `bpchar` preserves trailing spaces (`bpcharlike`), while `SUBSTRING` strips them via `bpcharToText`
#guard last (setupBpchar ++ [query (project (scan "b")
    [op "like" [col 0, txt "%b"],
     op "like_escape" [col 0, txt "a!b", txt "!"],
     op "substring_from" [col 0, int4 2],
     op "substring_from_for" [col 0, int4 1, int4 2]]) 4])
  = r#"{"rows":{"errorFree":true,"rows":[[false,false,"b","ab"],[true,true,"b","ab"],[null,null,null,null]],"types":["bool","bool","text","text"]}}"#
-- Errors: reached trailing escape, multi-character escape, negative substring length
#guard answer (query (select [op "like" [txt "ab", txt "a\\"]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "like" [txt "a", txt "a\\"]]) 1) = r#"{"rows":{"errorFree":false,"rows":[[false]],"types":["bool"]}}"#
#guard answer (query (select [op "like_escape" [txt "a", txt "a", txt "ab"]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "substring_from_for" [txt "abc", int4 1, int4 (-1)]]) 1) = r#"{"error":null}"#

/-! ### Non-recursive `WITH` CTEs (`letRel` / `relRef`, M5.5) -/

-- Decoding and strict field checks
#guard parseRequest (query (letRel (scan "t") (relRef 0)) 2)
  matches .ok (.query ⟨[], .letRel (.scan "t") (.relRef 0), [], none, 0, 2⟩ false [])
#guard answer (query (json% {"letRel": {"bound": $(scan "t"), "body": $(relRef 0), "extra": 1}}) 0)
  = malformed "unknown field `extra` in `letRel`"
#guard answer (query (json% {"relRef": {"depth": 0, "extra": 1}}) 0)
  = malformed "unknown field `extra` in `relRef`"
#guard answer (query (relRef 0) 0) = fail "relation 0 is out of range"
-- A CTE referenced twice (self-join on column 0)
#guard withT (query (letRel (filter (scan "t") (un "not" (un "isNull" (col 0))))
    (project (join "inner" (relRef 0) (relRef 0) (bin "eq" (col 0) (col 2))) [col 0, col 3])) 2
    [key 0 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a"],[1,"a"],[1,"a"],[1,"a"],[3,null]],"types":["int","text"]}}"#
-- Chained CTEs: second CTE references first (`relRef 0`), body references both (`relRef 0` and `relRef 1`)
#guard answer (query (letRel (values 1 [[int 1], [int 2]])
    (letRel (project (relRef 0) [op "add" [col 0, int 10]])
      (setOp "union" true (relRef 1) (relRef 0)))) 1 [key 0 false false])
  = r#"{"rows":{"errorFree":false,"rows":[[1],[2],[11],[12]],"types":["int"]}}"#
-- TPC-H Q15 shape: CTE referenced in outer `FROM` and inside a scalar subquery in `WHERE`
-- (skipping the `.row` frame introduced by `filter`)
#guard withT (query (letRel (project (filter (scan "t") (un "not" (un "isNull" (col 0)))) [col 0])
    (filter (relRef 0)
      (bin "eq" (col 0) (scalarQ (aggregate (relRef 0) none [aggCall "max" [0]]))))) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[3]],"types":["int"]}}"#
-- `WITH` inside a correlated subquery: `relRef 0` resolves to inner CTE while `colAt 1 0`
-- skips the `.rel` frame to read the outer row of `t`
#guard withT (query (project (scan "t")
    [scalarQ (letRel (values 1 [[int 1], [int 3]])
      (filter (relRef 0) (bin "eq" (colAt 0 0) (colAt 1 0))))]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[null],[3],[1]],"types":["int"]}}"#
-- Expected types propagate through `letRel` to its body
#guard withT (insert "t" [0] (letRel (values 1 [[int 1]]) (project (relRef 0) [nul])) 1) = ok
-- Strictness: a runtime error in an unreferenced CTE still errors
#guard answer (query (letRel (select [op "div" [int 1, int 0]]) (select [int 42])) 1)
  = r#"{"error":null}"#

/-! ### `text → date`, date-string literal comparisons, `ROUND`, `UPPER`, `LOWER` (M5.6) -/

-- Explicit `CAST(text AS date)` including 1-digit month (TPC-DS Q94/Q95) and invalid date error
#guard answer (query (select [cast (txt "1999-2-01") "date", cast (txt " 2024-02-29 ") "date"]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[{"date":"1999-02-01"},{"date":"2024-02-29"}]],"types":["date","date"]}}"#
#guard answer (query (select [cast (txt "not-a-date") "date"]) 1) = r#"{"error":null}"#
-- Untyped string literal compared with `date` column (`>=`, `<=`, `=`, `IN`)
#guard last (setupTemporal ++ [query (project (scan "d")
    [op "ge" [col 0, txt "1998-9-03"],
     op "le" [txt "1998-09-03", col 0],
     bin "eq" (col 0) (txt "1998-09-02"),
     inList (col 0) [txt "1998-09-02", txt "1998-09-05"]]) 4])
  = r#"{"rows":{"errorFree":true,"rows":[[false,false,true,true],[true,true,false,false]],"types":["bool","bool","bool","bool"]}}"#
-- Non-literal `text` column is NOT implicitly cast to `date`
#guard last [create "td" ["date", "text"],
    query (project (scan "td") [bin "eq" (col 0) (col 1)]) 1]
  = unsupported "implicit cast text to date"
-- `ROUND`: 1-arg (`numeric`, `int4`, `real`) and 2-arg (`numeric`, `int` widened to `numeric`, TPC-DS Q78)
#guard answer (query (select
    [call "round" [numeric "42.5"],
     call "round" [numeric "42.435", int4 2],
     cast (call "round" [int 5, int4 2]) "int4"]) 3)
  = r#"{"rows":{"errorFree":false,"rows":[[{"numeric":"43"},{"numeric":"42.44"},5]],"types":["numeric","numeric","int4"]}}"#
-- `UPPER` and `LOWER` on `text` and `bpchar` (promoted to `text`, TPC-DS Q24a/b)
#guard last (setupBpchar ++ [query (project (scan "b")
    [call "upper" [col 0], call "lower" [txt "AbC"]]) 2])
  = r#"{"rows":{"errorFree":true,"rows":[["AB","abc"],["AB","abc"],[null,"abc"]],"types":["text","text"]}}"#

/-! ### Statistical aggregates (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`, M5.7) -/

-- `var_pop = 4`, `stddev_pop = 2`, `var_samp = 8` (exact `Numeric` for `int4`)
#guard answer (query (aggregate (values 1 [[int4 0], [int4 4]]) none
    [aggCall "var_pop" [0], aggCall "stddev_pop" [0], aggCall "var_samp" [0]]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[{"numeric":"4.0000000000000000"},{"numeric":"2.0000000000000000"},{"numeric":"8.0000000000000000"}]],"types":["numeric","numeric","numeric"]}}"#
-- Single row: `var_pop = 0`, `stddev_samp = null`
#guard answer (query (aggregate (values 1 [[numeric "5.0"]]) none
    [aggCall "var_pop" [0], aggCall "stddev_samp" [0]]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[{"numeric":"0"},null]],"types":["numeric","numeric"]}}"#
-- Non-numeric argument rejected as `unsupported`
#guard last (setupBpchar ++ [query (aggregate (scan "b") none [aggCall "stddev_samp" [0]]) 1])
  = unsupported "aggregate stddev_samp on bpchar"

/-! ### Window functions (`Plan.window`) and `abs` (M5.9) -/

def winFrame (mode : String) (s e : Json) : Json :=
  json% {"mode": $(mode), "startBound": $(s), "endBound": $(e)}

def winCall (fn : Json) (part : List Nat) (ord : List Json) (frame : Json) : Json :=
  json% {"fn": $(fn), "partitionBy": $(part), "orderBy": $(ord), "frame": $(frame)}

def windowPlan (input : Json) (calls : List Json) : Json :=
  json% {"window": {"input": $(input), "calls": $(calls)}}

def defWinFrame : Json := winFrame "range" "unboundedPreceding" "currentRow"

#guard parseRequest (query (windowPlan (scan "t") [winCall "rowNumber" [0] [] defWinFrame]) 3)
  matches .ok (.query ⟨[], .window (.scan "t") [⟨.rowNumber, [0], [], .range .unboundedPreceding .currentRow⟩], [], none, 0, 3⟩ false [])
#guard answer (query (windowPlan (scan "t") [winCall "rowNumber" [] [] (winFrame "range" (json% {"preceding": 1}) "currentRow")]) 3)
  = malformed "range frame does not support offset bounds"
#guard answer (query (json% {"window": {"input": $(scan "t"), "calls": [], "extra": 1}}) 2)
  = malformed "unknown field `extra` in `window`"
#guard answer (query (windowPlan (scan "t") [json% {"fn": "rank", "partitionBy": [], "orderBy": [], "frame": $(defWinFrame), "extra": 1}]) 3)
  = malformed "unknown field `extra` in a window call"
#guard withT (query (windowPlan (scan "t")
    [winCall "rowNumber" [] [key 0 false false] defWinFrame,
     winCall "rank" [] [key 0 false false] defWinFrame,
     winCall "denseRank" [] [key 0 false false] defWinFrame,
     winCall (json% {"agg": {"op": "countStar", "args": [], "filter": null}}) [0] [] defWinFrame])
    6 [key 0 false false, key 2 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a",1,1,1,2],[1,"a",2,1,1,2],[3,null,3,3,2,1],[null,"b",4,4,3,1]],"types":["int","text","int","int","int","int"]}}"#
#guard answer (query (select [call "abs" [int4 (-9)], call "abs" [numeric "-3.50"]]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[9,{"numeric":"3.50"}]],"types":["int4","numeric"]}}"#

-- Nested `UNION ALL` chain with complementary `NULL` columns (as produced by `GROUPING SETS`)
#guard answer (query
    (setOp "union" true
      (setOp "union" true (select [int4 1, nul, nul]) (select [nul, txt "x", nul]))
      (select [nul, nul, bool true]))
    3 [key 0 false false, key 1 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,null,null],[null,"x",null],[null,null,true]],"types":["int4","text","bool"]}}"#

-- `castNumeric` rounds half away from zero and errors on precision overflow;
-- `call "cast_numeric:5:2"` is not reachable from the user SQL function namespace (L4).
#guard answer (query (select [castNumeric (numeric "1.2345") 5 2, castNumeric (numeric "1.235") 5 2]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[{"numeric":"1.23"},{"numeric":"1.24"}]],"types":["numeric","numeric"]}}"#
#guard answer (query (select [castNumeric (numeric "12345") 3 0]) 1)
  = r#"{"error":null}"#
#guard answer (query (select [call "cast_numeric:5:2" [numeric "1.2345"]]) 1)
  = unsupported "function cast_numeric:5:2/1"

/-! ### `errorFree` flag in `rows` responses (protocol 13) -/

-- Error-free query: projection with `opErrorFree = true` (`upper`, `abs(numeric)`).
#guard withT (query (project (scan "t") [col 0, call "upper" [col 1], call "abs" [numeric "-1.5"]]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[1,"A",{"numeric":"1.5"}],[null,"B",{"numeric":"1.5"}],[3,null,{"numeric":"1.5"}],[1,"A",{"numeric":"1.5"}]],"types":["int","text","numeric"]}}"#
-- Not error-free: division (`1 / x`), even when no row triggers division by zero.
#guard withT (query (project (scan "t") [op "div" [int 1, col 0]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[null],[0],[1]],"types":["int"]}}"#
-- Error-free: scalar subquery (`errorOnMany`) over a 1-row `VALUES` (`atMostOneRowSimple`);
-- not error-free when the subquery may return multiple rows (`scan "t"`).
#guard withT (query (select [scalarQ (select [int 42])]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[42]],"types":["int"]}}"#
#guard withT (query (select [scalarQ (filter (project (scan "t") [col 0]) (bin "eq" (col 0) (int 3)))]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[3]],"types":["int"]}}"#

/-! ### Temporal literal bounds, BC parsing, `'epoch'`, `24:00:00`, & `NUMERIC` bounds -/

#guard answer (query (select [date "5874898-01-01"]) 1) = fail "invalid date literal 5874898-01-01"
#guard answer (query (select [date "4714-11-23 BC"]) 1) = fail "invalid date literal 4714-11-23 BC"
#guard answer (query (select [date "4714-11-24 BC"]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"4714-11-24 BC"}]],"types":["date"]}}"#
#guard answer (query (select [date "99-01-08"]) 1) = fail "invalid date literal 99-01-08"
#guard answer (query (select [timestamp "300000-01-01 00:00:00"]) 1) = fail "invalid timestamp literal 300000-01-01 00:00:00"
#guard answer (query (select [timestamp "4714-11-23 23:59:59.999999 BC"]) 1)
  = fail "invalid timestamp literal 4714-11-23 23:59:59.999999 BC"
#guard answer (query (select [timestamp "4714-11-24 00:00:00 BC"]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"timestamp":"4714-11-24 00:00:00 BC"}]],"types":["timestamp"]}}"#
#guard answer (query (select [interval 0 2147483648 0]) 1) = fail "interval literal (0m, 2147483648d, 0us) is out of range"
#guard answer (query (select [date "0001-12-22 BC", timestamp "0001-12-22 12:30:00.5 BC"]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"0001-12-22 BC"},{"timestamp":"0001-12-22 12:30:00.5 BC"}]],"types":["date","timestamp"]}}"#
-- ISO `24:00:00` midnight rollover and rejection of non-zero minutes/seconds/usecs or overflow
#guard Sqlemma.Postgres.parseTimestamp "1999-12-31 24:00:00" = some 0
#guard Sqlemma.Postgres.parseTimestamp "1999-12-31 24:00:00.000000" = some 0
#guard Sqlemma.Postgres.parseTimestamp "1999-12-31 24:00:01" = none
#guard Sqlemma.Postgres.parseTimestamp "1999-12-31 24:00:00.000001" = none
#guard Sqlemma.Postgres.parseTimestamp "294276-12-31 24:00:00" = none
#guard answer (query (select [timestamp "1999-12-31 24:00:00"]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"timestamp":"2000-01-01 00:00:00"}]],"types":["timestamp"]}}"#
-- Deterministic `'epoch'` for `DATE` and `TIMESTAMP`
#guard Sqlemma.Postgres.parseTimestamp "epoch"
  = some (Sqlemma.Postgres.daysFromCivil 1970 1 1 * Sqlemma.Postgres.usecPerDay)
#guard Sqlemma.Postgres.parseTimestamp "  Epoch  "
  = some (Sqlemma.Postgres.daysFromCivil 1970 1 1 * Sqlemma.Postgres.usecPerDay)
#guard answer (query (select [date "epoch", timestamp "epoch"]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"1970-01-01"},{"timestamp":"1970-01-01 00:00:00"}]],"types":["date","timestamp"]}}"#
-- Non-finite and wall-clock temporal keywords are `unsupported`, while invalid dates remain `fail`
#guard answer (query (select [date "infinity"]) 1) = unsupported "temporal keyword infinity"
#guard answer (query (select [date "-Infinity"]) 1) = unsupported "temporal keyword -infinity"
#guard answer (query (select [timestamp "today"]) 1) = unsupported "temporal keyword today"
#guard answer (query (select [bin "eq" (date "2020-01-01") (txt "now")]) 1)
  = unsupported "temporal keyword now"
#guard answer (query (select [bin "eq" (timestamp "2020-01-01 00:00:00") (txt "tomorrow")]) 1)
  = unsupported "temporal keyword tomorrow"
#guard answer (query (select [date "5874898-01-01"]) 1) = fail "invalid date literal 5874898-01-01"
#guard answer (query (select [date "2024-02-30"]) 1) = fail "invalid date literal 2024-02-30"
-- `parseNumeric` with real PostgreSQL `NUMERIC` bounds (checked before `10 ^ exp`)
#guard Sqlemma.Runner.Postgres.parseNumeric "4.4e131071"
  = some (.finite (44 * (10 : Int) ^ 131070) 0)
#guard Sqlemma.Runner.Postgres.parseNumeric "5e-16383" = some (.finite 5 16383)
#guard Sqlemma.Runner.Postgres.parseNumeric "0e-16383" = some (.finite 0 16383)
#guard Sqlemma.Runner.Postgres.parseNumeric "0e200000" = some (.finite 0 0)
#guard Sqlemma.Runner.Postgres.parseNumeric "0e-20000" = none
#guard Sqlemma.Runner.Postgres.parseNumeric "1e131072" = none
#guard Sqlemma.Runner.Postgres.parseNumeric "1e-16384" = none
#guard Sqlemma.Runner.Postgres.parseNumeric "1e999999999" = none
#guard answer (query (select [bin "eq" (call "round" [numeric "4.4e131071", int4 (-131071)]) (numeric "4e131071")]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[true]],"types":["bool"]}}"#
#guard answer (query (select [call "round" [numeric "5.5e131071", int4 (-131072)]]) 1)
  = r#"{"error":null}"#
#guard answer (query (select [bin "eq" (call "round" [numeric "5e-16383", int4 1000000]) (numeric "5e-16383")]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[true]],"types":["bool"]}}"#

/-! ### `normalize` flag in `query` requests and `rewritten` in `rows` (protocol 14) -/

def queryNorm (plan : Json) (width : Nat) (order : List Json := []) (fetch : Option Nat := none)
    (offset : Nat := 0) : String :=
  (json% {"op": "query", "query": $(rawQuery plan width order fetch offset), "normalize": true}).compress

#guard parseRequest (queryNorm (scan "t") 2)
  matches .ok (.query ⟨[], .scan "t", [], none, 0, 2⟩ true [])
#guard answer (Json.mkObj [("op", "query"), ("query", rawQuery (scan "t") 0), ("normalize", (1 : Nat))]).compress
  = malformed "Bool expected"
-- Unchanged plan: `"rewritten": false`.
#guard withT (queryNorm (scan "t") 2)
  = r#"{"rows":{"errorFree":true,"rewritten":false,"rows":[[1,"a"],[null,"b"],[3,null],[1,"a"]],"types":["int","text"]}}"#
-- Simplified plan (`WHERE TRUE`): `"rewritten": true`, `"errorFree": true`, identical rows.
#guard withT (queryNorm (filter (scan "t") (bool true)) 2)
  = r#"{"rows":{"errorFree":true,"rewritten":true,"rows":[[1,"a"],[null,"b"],[3,null],[1,"a"]],"types":["int","text"]}}"#

/-! ### Dependent joins (`RawPlan.depJoin`, `LATERAL`, protocol 15) -/

#guard parseRequest (query (depJoin "inner" (scan "t") (values 1 [[col 0]]) (bool true)) 3)
  matches .ok (.query ⟨[], .depJoin .inner (.scan "t") (.values 1 [[.col 0 0]]) _, [], none, 0, 3⟩ false [])
#guard parseRequest (query (depJoin "left" (scan "t") (values 1 [[col 0]]) (bool true)) 3)
  matches .ok (.query ⟨[], .depJoin .left (.scan "t") (.values 1 [[.col 0 0]]) _, [], none, 0, 3⟩ false [])
#guard answer (query (depJoin "full" (scan "t") (scan "t") (bool true)) 0)
  = malformed "unknown dependent join kind `full`"
#guard answer (query (json% {"depJoin": {"kind": "inner", "left": $(scan "t"), "right": $(scan "t"),
    "on": $(bool true), "extra": 1}}) 0)
  = malformed "unknown field `extra` in `depJoin`"
-- Correlated inner `depJoin` over `t`: for each row of `t`, filter `t` where `r.c0 = l.c0`
-- (dropping the `NULL` row of `t` and matching `(1,'a')` twice each).
#guard withT (query
    (depJoin "inner" (scan "t")
      (filter (scan "t") (bin "eq" (col 0) (colAt 1 0)))
      (bool true))
    4 [key 0 false false, key 2 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[3,null,3,null]],"types":["int","text","int","text"]}}"#
-- Correlated left `depJoin` over `t` where the right side returns no rows for `l.c0 IS NULL`:
-- the unmatched left row `(NULL, 'b')` is preserved with `NULL` padding on the right.
#guard withT (query
    (depJoin "left" (scan "t")
      (filter (scan "t") (bin "eq" (col 0) (colAt 1 0)))
      (bool true))
    4 [key 0 false false, key 2 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[3,null,3,null],[null,"b",null,null]],"types":["int","text","int","text"]}}"#
-- `depJoin` with an empty right side: `.inner` returns `[]`, `.left` pads every left row with `NULL`.
#guard withT (query (depJoin "inner" (scan "t") (filter (scan "t") (bool false)) (bool true)) 4)
  = r#"{"rows":{"errorFree":true,"rows":[],"types":["int","text","int","text"]}}"#
#guard withT (query (depJoin "left" (scan "t") (filter (scan "t") (bool false)) (bool true)) 4
    [key 0 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[1,"a",null,null],[1,"a",null,null],[3,null,null,null],[null,"b",null,null]],"types":["int","text","int","text"]}}"#
-- `normalize` decorrelates the correlated inner `depJoin` and preserves exact rows and `errorFree`.
#guard withT (queryNorm
    (depJoin "inner" (scan "t")
      (filter (scan "t") (bin "eq" (col 0) (colAt 1 0)))
      (bool true))
    4 [key 0 false false, key 2 false false])
  = r#"{"rows":{"errorFree":true,"rewritten":true,"rows":[[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[1,"a",1,"a"],[3,null,3,null]],"types":["int","text","int","text"]}}"#

/-! ### `SMALLINT` (`int2`, protocol 16) -/

private def withInt2 (req : String) : String :=
  last [create "s" ["int2"],
    insert "s" [0] (values 1 [[int4 0], [int4 1234], [int4 (-1234)], [int4 32767], [int4 (-32768)]]) 1,
    req]

#guard withInt2 (query (scan "s") 1 [key 0 false false])
  = r#"{"rows":{"errorFree":true,"rows":[[-32768],[-1234],[0],[1234],[32767]],"types":["int2"]}}"#
-- Out-of-range `INSERT` into `int2` column raises runtime error.
#guard last [create "s" ["int2"], insert "s" [0] (values 1 [[int4 32768]]) 1]
  = r#"{"error":null}"#
-- `int2 + int4` promotes to `int4` (no 16-bit overflow on `32767 + 1`).
#guard withInt2 (query (project (filter (scan "s") (bin "eq" (col 0) (int4 32767))) [op "add" [col 0, int4 1]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[32768]],"types":["int4"]}}"#
-- `int2 + int2` stays `int2` and overflows at `32767 + 1::int2`.
#guard answer (query (select [op "add" [cast (int4 32767) "int2", cast (int4 1) "int2"]]) 1)
  = r#"{"error":null}"#
-- `date + int2` widens `int2` to `int4` via `int2ToInt4`.
#guard answer (query (select [op "add" [date "2024-01-01", cast (int4 5) "int2"]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[{"date":"2024-01-06"}]],"types":["date"]}}"#
-- `sum(int2)` returns `int`, `avg(int2)` and `stddev_pop(int2)` return `numeric`.
#guard withInt2 (query (aggregate (scan "s") none [aggCall "sum" [0], aggCall "avg" [0], aggCall "var_pop" [0]]) 3)
  = r#"{"rows":{"errorFree":false,"rows":[[-1,{"numeric":"-0.20000000000000000000"},{"numeric":"430092724.96000000"}]],"types":["int","numeric","numeric"]}}"#

/-! ### `FLOAT4` (`float4`, protocol 17) -/

-- `CAST(4567890123456789 AS float4)` (`int8.sql #86`): rounds to IEEE-754 binary32 (`1501680582`).
#guard answer (query (select [cast (int 4567890123456789) "float4"]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"float4":1501680582}]],"types":["float4"]}}"#
-- `round(float4)` promotes to `real` (`float8`), matching PostgreSQL.
#guard answer (query (select [call "round" [cast (numeric "1.5") "float4"]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[{"real":4611686018427387904}]],"types":["real"]}}"#
-- Mixed `float4 = int4` compares at `real` (`float8`), so `16777217::float4 = 16777217` is `false`.
#guard answer (query (select [bin "eq" (cast (int4 16777217) "float4") (int4 16777217)]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[false]],"types":["bool"]}}"#
-- `sum(float4) → float4`, `avg(float4) → real`, `var_samp(float4) → real`.
#guard last [create "f" ["float4"],
    insert "f" [0] (values 1 [[numeric "1.5"], [numeric "2.5"], [numeric "3.5"]]) 1,
    query (aggregate (scan "f") none [aggCall "sum" [0], aggCall "avg" [0], aggCall "var_samp" [0]]) 3]
  = r#"{"rows":{"errorFree":false,"rows":[[{"float4":1089470464},{"real":4612811918334230528},{"real":4607182418800017408}]],"types":["float4","real","real"]}}"#

-- Non-zero mantissa underflow to zero is rejected (`SQLSTATE 22003`), while `0.0` / `-0.0` succeed.
#guard answer (query (select [float4 "1e-50"]) 1) = fail "invalid float4 literal 1e-50"
#guard answer (query (select [real "1e-400"]) 1) = fail "invalid real literal 1e-400"
#guard answer (query (select [float4 "0.0", float4 "-0.0", real "0.0", real "-0.0"]) 4)
  = r#"{"rows":{"errorFree":true,"rows":[[{"float4":0},{"float4":2147483648},{"real":0},{"real":9223372036854775808}]],"types":["float4","float4","real","real"]}}"#

/-! ### `TIME` (`time without time zone`, protocol 18) -/

#guard answer (query (select [time "24:00:00", time "12:34:56.789000", time "00:00"]) 3)
  = r#"{"rows":{"errorFree":true,"rows":[[{"time":"24:00:00"},{"time":"12:34:56.789"},{"time":"00:00:00"}]],"types":["time","time","time"]}}"#
#guard answer (query (select [time "24:00:00.000001"]) 1)
  = fail "invalid time literal 24:00:00.000001"
#guard answer (query (select [time "allballs"]) 1)
  = unsupported "temporal keyword allballs"
#guard answer (query (select
    [op "add" [time "23:00:00", interval 0 0 7200000000],
     op "sub" [time "00:00:00", interval 0 0 1000000],
     op "sub" [time "12:00:00", time "14:00:00"],
     op "add" [date "2024-01-01", time "24:00:00"],
     op "add" [time "12:30:00", date "2024-01-01"]]) 5)
  = r#"{"rows":{"errorFree":false,"rows":[[{"time":"01:00:00"},{"time":"23:59:59"},{"interval":{"days":0,"months":0,"usec":-7200000000}},{"timestamp":"2024-01-02 00:00:00"},{"timestamp":"2024-01-01 12:30:00"}]],"types":["time","time","interval","timestamp","timestamp"]}}"#
#guard answer (query (select
    [cast (timestamp "2024-01-01 12:34:56.789") "time",
     cast (time "24:00:00") "interval",
     cast (interval 0 0 (-3600000000)) "time",
     op "extract_hour" [time "24:00:00"],
     op "extract_second" [time "12:34:56.789"]]) 5)
  = r#"{"rows":{"errorFree":true,"rows":[[{"time":"12:34:56.789"},{"interval":{"days":0,"months":0,"usec":86400000000}},{"time":"23:00:00"},{"numeric":"24"},{"numeric":"56.789000"}]],"types":["time","interval","time","numeric","numeric"]}}"#
#guard answer (query (select [op "extract_day" [time "12:34:56"]]) 1)
  = r#"{"error":null}"#
-- Untyped string literal coerces to `time` in comparisons and `COALESCE`
#guard answer (query (select [bin "eq" (time "12:30:00") (txt "12:30"), bin "coalesce" (time "12:30:00") (txt "13:00:00")]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[true,{"time":"12:30:00"}]],"types":["bool","time"]}}"#

/-! ### `TIMESTAMPTZ` (`timestamp with time zone`, protocol 19) -/

#guard answer (query (select
    [timestamptz "2024-01-01 00:00:00+02",
     timestamptz "2024-01-01 00:00:00-05:30",
     timestamptz "1999-12-31 24:00:00+00",
     timestamptz "0001-12-22 12:30:00+00 BC",
     timestamptz "epoch"]) 5)
  = r#"{"rows":{"errorFree":true,"rows":[[{"timestamptz":"2023-12-31 22:00:00+00"},{"timestamptz":"2024-01-01 05:30:00+00"},{"timestamptz":"2000-01-01 00:00:00+00"},{"timestamptz":"0001-12-22 12:30:00+00 BC"},{"timestamptz":"1970-01-01 00:00:00+00"}]],"types":["timestamptz","timestamptz","timestamptz","timestamptz","timestamptz"]}}"#
#guard answer (query (select [timestamptz "2024-01-01 00:00:00+16:00"]) 1)
  = fail "invalid timestamptz literal 2024-01-01 00:00:00+16:00"
#guard answer (query (select [timestamptz "infinity"]) 1)
  = unsupported "temporal keyword infinity"
#guard answer (query (select
    [op "add" [timestamptz "2024-01-01 00:00:00+00", interval 1 2 3600000000],
     op "add" [interval 0 1 0, timestamptz "2024-01-01 00:00:00+00"],
     op "sub" [timestamptz "2024-01-01 00:00:00+00", interval 0 1 0],
     op "sub" [timestamptz "2024-01-10 12:00:00+00", timestamptz "2024-01-01 06:00:00+00"]]) 4)
  = r#"{"rows":{"errorFree":false,"rows":[[{"timestamptz":"2024-02-03 01:00:00+00"},{"timestamptz":"2024-01-02 00:00:00+00"},{"timestamptz":"2023-12-31 00:00:00+00"},{"interval":{"days":9,"months":0,"usec":21600000000}}]],"types":["timestamptz","timestamptz","timestamptz","interval"]}}"#
#guard answer (query (select
    [cast (date "2024-01-01") "timestamptz",
     cast (timestamp "2024-01-01 12:00:00") "timestamptz",
     cast (timestamptz "2024-01-01 12:34:56.789+00") "timestamp",
     cast (timestamptz "2024-01-01 12:34:56.789+00") "date",
     cast (timestamptz "2024-01-01 12:34:56.789+00") "time"]) 5)
  = r#"{"rows":{"errorFree":false,"rows":[[{"timestamptz":"2024-01-01 00:00:00+00"},{"timestamptz":"2024-01-01 12:00:00+00"},{"timestamp":"2024-01-01 12:34:56.789"},{"date":"2024-01-01"},{"time":"12:34:56.789"}]],"types":["timestamptz","timestamptz","timestamp","date","time"]}}"#
#guard answer (query (select
    [op "extract_year" [timestamptz "2024-01-01 12:34:56.789+00"],
     op "extract_hour" [timestamptz "2024-01-01 12:34:56.789+00"],
     op "extract_second" [timestamptz "2024-01-01 12:34:56.789+00"],
     cast (timestamptz "2024-01-01 12:34:56.789+00") "time"]) 4)
  = r#"{"rows":{"errorFree":true,"rows":[[{"numeric":"2024"},{"numeric":"12"},{"numeric":"56.789000"},{"time":"12:34:56.789"}]],"types":["numeric","numeric","numeric","time"]}}"#
-- Mixed comparisons (`date`/`timestamp` vs `timestamptz`) and untyped string literal coercion
#guard answer (query (select
    [bin "eq" (date "2024-01-01") (timestamptz "2024-01-01 00:00:00+00"),
     bin "eq" (timestamp "2024-01-01 00:00:00") (timestamptz "2024-01-01 02:00:00+02"),
     bin "eq" (timestamptz "2024-01-01 00:00:00+00") (txt "2024-01-01 02:00:00+02")]) 3)
  = r#"{"rows":{"errorFree":false,"rows":[[true,true,true]],"types":["bool","bool","bool"]}}"#

/-! ### Statement parameters (`RawQuery.params`, `Request.query.args`, protocol 20) -/

private def paramQuery (params : List String) (p : Json) (w : Nat) (args : List Json)
    (norm : Bool := false) : String :=
  let q := Json.mkObj [("params", Json.arr (params.map Json.str).toArray),
    ("plan", p), ("order", Json.arr #[]), ("fetch", .null), ("offset", .num 0), ("width", .num w)]
  let fields : List (String × Json) := [("op", "query"), ("query", q), ("args", Json.arr args.toArray)]
  let fields := if norm then fields ++ [("normalize", .bool true)] else fields
  (Json.mkObj fields).compress

private def pcol (d i : Nat) : Json := json% {"col": {"depth": $(d), "index": $(i)}}

-- `$1` and `$2` in `SELECT` (depth 1: behind `Project`'s empty row)
#guard answer (paramQuery ["int4", "text"] (select [pcol 1 0, pcol 1 1]) 2 [.num 42, .str "hi"])
  = r#"{"rows":{"errorFree":true,"rows":[[42,"hi"]],"types":["int4","text"]}}"#
-- `NULL` parameter argument
#guard answer (paramQuery ["int4", "text"] (select [pcol 1 0, pcol 1 1]) 2 [.null, .str "ok"])
  = r#"{"rows":{"errorFree":true,"rows":[[null,"ok"]],"types":["int4","text"]}}"#
-- Wrong argument arity fails
#guard answer (paramQuery ["int4", "text"] (select [pcol 1 0]) 1 [.num 1])
  = fail "too few parameter arguments"
#guard answer (paramQuery ["int4"] (select [pcol 1 0]) 1 [.num 1, .num 2])
  = fail "too many parameter arguments"
-- `normalize: true` on a parameterized query (`$1 = 1 AND TRUE` simplifies to `$1 = 1`)
#guard answer (paramQuery ["int4"]
    (filter (values 1 [[int4 1], [int4 2]])
      (bin "and" (bin "eq" (col 0) (pcol 1 0)) (bool true)))
    1 [.num 2] (norm := true))
  = r#"{"rows":{"errorFree":true,"rewritten":true,"rows":[[2]],"types":["int4"]}}"#

/-! ### Recursive CTEs (`letRec`, protocol 21) -/

-- Decoding `letRec` and rejecting unknown fields
#guard parseRequest (query (letRec true (select [int4 1]) (relRef 0) (relRef 0)) 1)
  matches .ok (.query ⟨[], .letRec true _ (.relRef 0) (.relRef 0), [], none, 0, 1⟩ false [])
#guard answer (query (Json.mkObj [("letRec", json% {"all": true, "base": $(select [int4 1]),
    "step": $(relRef 0), "body": $(relRef 0), "cycle": true})]) 1)
  = malformed "unknown field `cycle` in `letRec`"
-- `UNION ALL` counting 1..5
#guard answer (query (letRec true
    (select [int4 1])
    (project (filter (relRef 0) (op "lt" [col 0, int4 5])) [op "add" [col 0, int4 1]])
    (relRef 0)) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[2],[3],[4],[5]],"types":["int4"]}}"#
-- `UNION` (distinct) cycle termination: `1 -> 2 -> 3 -> 1`
#guard answer (query (letRec false
    (select [int4 1])
    (project (relRef 0) [ite (bin "eq" (col 0) (int4 3)) (int4 1) (op "add" [col 0, int4 1])])
    (relRef 0)) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[2],[3]],"types":["int4"]}}"#
-- Non-terminating `UNION ALL` exhausts recursion fuel -> `tooLarge`
#guard answer (query (letRec true
    (select [int4 1])
    (project (relRef 0) [op "add" [col 0, int4 1]])
    (relRef 0)) 1)
  = r#"{"tooLarge":2000000}"#
-- Widening `step` (`int4`) to `base` (`int`) succeeds, while narrowing (`int` to `int4`) fails
#guard answer (query (letRec true
    (select [int 1])
    (project (filter (relRef 0) (op "lt" [col 0, int 2])) [int4 2])
    (relRef 0)) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[1],[2]],"types":["int"]}}"#
#guard answer (query (letRec true
    (select [int4 1])
    (project (filter (relRef 0) (op "lt" [col 0, int4 2])) [int 2])
    (relRef 0)) 1)
  = fail "recursive query column has type int4 in non-recursive term but int in recursive term"
-- `normalize: true` on `letRec` (`n < 3 AND TRUE` simplifies inside `step`)
#guard answer (Json.mkObj [("op", "query"), ("normalize", .bool true),
    ("query", rawQuery (letRec true
      (select [int4 1])
      (project (filter (relRef 0) (bin "and" (op "lt" [col 0, int4 3]) (bool true)))
        [op "add" [col 0, int4 1]])
      (relRef 0)) 1)]).compress
  = r#"{"rows":{"errorFree":false,"rewritten":true,"rows":[[1],[2],[3]],"types":["int4"]}}"#

/-! ### Explicit `::text` cast vs untyped `unknown` string literals -/

-- Explicit `::text` is not an untyped `unknown` literal: `bpchar = 'a '::text` compares as `text` (`"a" = "a "` → `false`),
-- whereas bare `'a '` coerces to `bpchar` (`"a " = "a "` → `true`).
#guard answer (query (select
    [bin "eq" (bpchar "a ") (cast (txt "a ") "text"),
     bin "eq" (bpchar "a ") (txt "a ")]) 2)
  = r#"{"rows":{"errorFree":true,"rows":[[false,true]],"types":["bool","bool"]}}"#
-- Explicit `'2020-01-01'::text` does not coerce to `date`, while bare `'2020-01-01'` does.
#guard answer (query (select [bin "eq" (date "2020-01-01") (cast (txt "2020-01-01") "text")]) 1)
  = unsupported "implicit cast text to date"
#guard answer (query (select [bin "eq" (date "2020-01-01") (txt "2020-01-01")]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#

/-! ### Equivalence checking (`checkEquiv`, protocol 22) -/

private def checkEquivReq (qA qB : Json) (constraints : List Json := []) (fuel : Nat := 20) :
    String :=
  (json% {"op": "checkEquiv", "queryA": $(qA), "queryB": $(qB),
          "constraints": $(constraints), "fuel": $(fuel)}).compress

private def cNotNull (table : String) (col : Nat) : Json :=
  json% {"notNull": {"table": $(table), "col": $(col)}}
private def cPrimaryKey (table : String) (cols : List Nat) : Json :=
  json% {"primaryKey": {"table": $(table), "cols": $(cols)}}
private def cUnique (table : String) (cols : List Nat) (nullsNotDistinct : Bool) : Json :=
  json% {"unique": {"table": $(table), "cols": $(cols), "nullsNotDistinct": $(nullsNotDistinct)}}
private def cForeignKey (table : String) (cols : List Nat) (refTable : String) (refCols : List Nat) :
    Json :=
  json% {"foreignKey": {"table": $(table), "cols": $(cols), "refTable": $(refTable),
                        "refCols": $(refCols)}}

-- Decoding `checkEquiv` with all constraint kinds, and rejecting unknown fields
#guard parseRequest (checkEquivReq (rawQuery (scan "t") 2) (rawQuery (scan "t") 2)
    [cNotNull "t" 0, cPrimaryKey "t" [0], cUnique "t" [1] false, cForeignKey "u" [0] "t" [0]] 15)
  matches .ok (.checkEquiv _ _
    [.notNull "t" 0, .primaryKey "t" [0], .unique "t" [1] false, .foreignKey "u" [0] "t" [0]] 15)
#guard answer (Json.mkObj [("op", "checkEquiv"), ("queryA", rawQuery (scan "t") 1),
    ("queryB", rawQuery (scan "t") 1), ("constraints", .arr #[]), ("fuel", .num 10),
    ("extra", .bool true)]).compress
  = malformed "unknown field `extra` in request `checkEquiv`"
#guard answer (checkEquivReq (rawQuery (scan "t") 1) (rawQuery (scan "t") 1)
    [json% {"notNull": {"table": "t", "col": 0, "extra": true}}])
  = malformed "unknown field `extra` in `notNull`"
#guard answer (checkEquivReq (rawQuery (scan "t") 1) (rawQuery (scan "t") 1)
    [json% {"check": {"table": "t"}}])
  = malformed "unknown constraint `check`"

-- Helper to extract `result` string from an `equiv` JSON response
private def equivVerdictOf (resp : String) : Option String :=
  match Json.parse resp with
  | .ok j => (j.getObjVal? "equiv" >>= (·.getObjVal? "result") >>= (·.getStr?)).toOption
  | .error _ => none

-- Equal via join commutation: `t ⋈ u` projected to `(t.0, u.1)` vs `u ⋈ t` projected to `(t.0, u.1)`
#guard equivVerdictOf (last [create "t" ["int", "text"], create "u" ["int", "text"],
    checkEquivReq
      (rawQuery (project (join "inner" (scan "t") (scan "u") (bin "eq" (col 0) (col 2)))
        [col 0, col 3]) 2)
      (rawQuery (project (join "inner" (scan "u") (scan "t") (bin "eq" (col 0) (col 2)))
        [col 2, col 1]) 2)])
  = some "equal"

-- Equal using `primaryKey` constraint via `distinctUnique` (and `unknown` without the constraint)
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (distinct (scan "t")) 2) (rawQuery (scan "t") 2)])
  = some "unknown"
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (distinct (scan "t")) 2) (rawQuery (scan "t") 2)
      [cPrimaryKey "t" [0]]])
  = some "equal"

-- Equal using `unique` constraint (`nullsNotDistinct: true`, and `nullsNotDistinct: false` + `notNull`)
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (distinct (scan "t")) 2) (rawQuery (scan "t") 2)
      [cUnique "t" [0] true]])
  = some "equal"
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (distinct (scan "t")) 2) (rawQuery (scan "t") 2)
      [cUnique "t" [0] false]])
  = some "unknown"
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (distinct (scan "t")) 2) (rawQuery (scan "t") 2)
      [cUnique "t" [0] false, cNotNull "t" 0]])
  = some "equal"

-- Schema mismatch (output types differ)
#guard last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (project (scan "t") [col 0]) 1)
      (rawQuery (project (scan "t") [col 1]) 1)]
  = r#"{"equiv":{"detail":"output schema mismatch: [int] vs [text]","result":"schemaMismatch","traceA":[],"traceB":[]}}"#

-- Non-equivalent queries return `unknown`
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq
      (rawQuery (filter (scan "t") (bin "eq" (col 0) (int 1))) 2)
      (rawQuery (filter (scan "t") (bin "eq" (col 0) (int 2))) 2)])
  = some "unknown"

-- Top-level ORDER BY / LIMIT: matching outer clauses compare inner plans; mismatching return `unknown`
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq
      (rawQuery (filter (scan "t") (bin "and" (bin "eq" (col 0) (int 1)) (bool true))) 2
        [key 0 false false] (some 5) 0)
      (rawQuery (filter (scan "t") (bin "eq" (col 0) (int 1))) 2
        [key 0 false false] (some 5) 0)])
  = some "equal"
#guard equivVerdictOf (last [create "t" ["int", "text"],
    checkEquivReq
      (rawQuery (scan "t") 2 [key 0 false false] (some 5) 0)
      (rawQuery (scan "t") 2 [key 0 true false] (some 5) 0)])
  = some "unknown"

-- Constraint elaboration errors
#guard last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (scan "t") 2) (rawQuery (scan "t") 2) [cNotNull "nope" 0]]
  = fail "unknown table nope"
#guard last [create "t" ["int", "text"],
    checkEquivReq (rawQuery (scan "t") 2) (rawQuery (scan "t") 2) [cNotNull "t" 5]]
  = fail "constraint column 5 of table t is out of range"
#guard last [create "t" ["int", "text"], create "u" ["int", "text"],
    checkEquivReq (rawQuery (scan "t") 2) (rawQuery (scan "t") 2)
      [cForeignKey "u" [0] "t" [0, 1]]]
  = fail "foreign key on u has 1 columns but references 2 columns of t"
#guard last [create "t" ["int", "text"], create "u" ["int", "text"],
    checkEquivReq (rawQuery (scan "t") 2) (rawQuery (scan "t") 2)
      [cForeignKey "u" [0] "t" [1]]]
  = fail "foreign key column types do not match between u and t"

/-! ### Phase 2B regression tests (H13, H14, H16, H17, L5) -/

-- H13: `'a   '::bpchar IN ('a ', 'b')` preserves `isUnknownLit` and compares as `bpchar` (`true`).
#guard answer (query (select [inList (cast (txt "a   ") "bpchar") [txt "a ", txt "b"]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#

-- H14: `SELECT 'a   '::bpchar UNION SELECT 'a '` preserves `isUnknownLit` and deduplicates as `bpchar` (1 row).
#guard answer (query (setOp "union" false (select [cast (txt "a   ") "bpchar"]) (select [txt "a "])) 1)
  = r#"{"rows":{"errorFree":true,"rows":[["a   "]],"types":["bpchar"]}}"#
-- `VALUES ('a   '::bpchar), ('a ')` infers `bpchar` rather than widening to `text`.
#guard answer (query (values 1 [[cast (txt "a   ") "bpchar"], [txt "a "]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[["a   "],["a "]],"types":["bpchar"]}}"#

-- H16: `NULLIF(a, b)` shares coerced type between `a = b` and the `ELSE` branch.
#guard answer (query (select [bin "eq" (nullIf (txt "a ") (cast (txt "b") "bpchar")) (txt "a")]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#
#guard answer (query (select [nullIf (txt "2020-01-01") (date "2020-01-02")]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"2020-01-01"}]],"types":["date"]}}"#

-- H17: Simple `CASE` unifies `operand` and all `WHEN` values to a single comparison type.
#guard answer (query (select [simpleCase (txt "1") [(int4 1, txt "a"), (txt "x", txt "b")] nul]) 1)
  = unsupported "implicit cast int4 to text"
#guard answer (query (select [simpleCase (txt "2020-01-01") [(date "2020-01-01", txt "a"), (txt "x", txt "b")] nul]) 1)
  = fail "invalid date literal x"
#guard answer (query (select [simpleCase (cast (txt "a   ") "bpchar") [(txt "b", int4 1), (txt "a ", int4 2)] (int4 3)]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[2]],"types":["int4"]}}"#

-- L5: `abs(NULL)` and `round(NULL)` reject untyped `NULL` instead of silently picking an overload.
#guard answer (query (select [call "abs" [nul]]) 1) = unsupported "untyped NULL"
#guard answer (query (select [call "round" [nul]]) 1) = unsupported "untyped NULL"
-- L5: `aggInputExpected` does not leak `bool` onto an untyped `NULL` column used as a GROUP BY key
-- or `MIN`/`MAX` argument alongside `COUNT`.
#guard answer (query (aggregate (values 1 [[nul]]) (some [0]) [aggCall "count" [0]]) 2)
  = unsupported "untyped NULL"
#guard answer (query (aggregate (values 1 [[nul]]) none [aggCall "min" [0], aggCall "count" [0]]) 2)
  = unsupported "untyped NULL"

/-! ### Wave 5B regression tests -/

-- `padBpchar`: pads shorter strings, strips excess trailing spaces, passes NULL, and raises a SQL
-- runtime error when non-space characters exceed `len`.
#guard answer (query (select [padBpchar (cast (txt "ab") "bpchar") 4, padBpchar (cast (txt "ab    ") "bpchar") 4, padBpchar (cast nul "bpchar") 4]) 3)
  = r#"{"rows":{"errorFree":false,"rows":[["ab  ","ab  ",null]],"types":["bpchar","bpchar","bpchar"]}}"#
#guard answer (query (select [padBpchar (cast (txt "abcde") "bpchar") 3]) 1)
  = r#"{"error":null}"#

-- `assignCast`: `INSERT INTO d_tbl(d) SELECT txt_col FROM s` rejects `text → date` (explicit-only
-- in PostgreSQL), whereas `VALUES ('2020-01-01')` and explicit `CAST(txt_col AS date)` succeed.
#guard last [create "s" ["text"], create "d_tbl" ["date"],
    insert "d_tbl" [0] (scan "s") 1]
  = unsupported "implicit cast text to date"
#guard last [create "d_tbl" ["date"],
    insert "d_tbl" [0] (values 1 [[txt "2020-01-01"]]) 1,
    query (scan "d_tbl") 1]
  = r#"{"rows":{"errorFree":true,"rows":[[{"date":"2020-01-01"}]],"types":["date"]}}"#

-- `sharedPair` `isUnknownLit` propagation: `COALESCE('2020-01-01', NULL)` and
-- `CASE WHEN true THEN '2020-01-01' ELSE '2020-01-02' END` resolve to `date` when compared with `DATE`.
#guard answer (query (select [bin "eq" (bin "coalesce" (txt "2020-01-01") nul) (date "2020-01-01")]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#
#guard answer (query (select [bin "eq" (ite (bool true) (txt "2020-01-01") (txt "2020-01-02")) (date "2020-01-01")]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#
#guard answer (query (select [op "lt" [bin "coalesce" (txt "2020-01-01") nul, date "2020-01-02"]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[true]],"types":["bool"]}}"#

-- Unambiguous PostgreSQL `temporal ± NULL` overloads.
#guard answer (query (select [op "add" [timestamp "2020-01-01 00:00:00", nul]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[null]],"types":["timestamp"]}}"#
#guard answer (query (select [op "add" [timestamptz "2020-01-01 00:00:00+00", nul]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[null]],"types":["timestamptz"]}}"#
#guard answer (query (select [op "add" [nul, timestamptz "2020-01-01 00:00:00+00"]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[null]],"types":["timestamptz"]}}"#
#guard answer (query (select [op "sub" [timestamptz "2020-01-01 00:00:00+00", nul]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[null]],"types":["interval"]}}"#
#guard answer (query (select [op "add" [interval 0 1 0, nul]]) 1)
  = r#"{"rows":{"errorFree":false,"rows":[[null]],"types":["interval"]}}"#
#guard answer (query (select [op "sub" [time "12:00:00", nul]]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[null]],"types":["interval"]}}"#

-- `date_trunc` on `date` returns `timestamptz` (matching PostgreSQL's preferred datetime type).
#guard equivVerdictOf (last [create "t" ["date", "timestamptz"],
    checkEquivReq
      (rawQuery (project (scan "t") [call "date_trunc" [txt "month", col 0]]) 1)
      (rawQuery (project (scan "t") [call "date_trunc" [txt "month", cast (col 0) "timestamptz"]]) 1)])
  = some "equal"

-- Non-deterministic opaque UDFs are rejected in duplicating desugarings (`NULLIF`, multi-branch
-- `simpleCase`, multi-item `IN`), while deterministic expressions still elaborate.
#guard last [create "t" ["int"],
    checkEquivReq
      (rawQuery (project (scan "t") [nullIf (call "my_volatile_udf" [col 0]) (txt "a")]) 1)
      (rawQuery (project (scan "t") [nullIf (call "my_volatile_udf" [col 0]) (txt "a")]) 1)]
  = unsupported "non-deterministic NULLIF operand"
#guard last [create "t" ["int"],
    checkEquivReq
      (rawQuery (project (scan "t") [simpleCase (call "my_volatile_udf" [col 0]) [(txt "a", int 1), (txt "b", int 2)] (int 3)]) 1)
      (rawQuery (project (scan "t") [simpleCase (call "my_volatile_udf" [col 0]) [(txt "a", int 1), (txt "b", int 2)] (int 3)]) 1)]
  = unsupported "non-deterministic simple CASE operand"
#guard last [create "t" ["int"],
    checkEquivReq
      (rawQuery (project (scan "t") [inList (call "my_volatile_udf" [col 0]) [txt "a", txt "b"]]) 1)
      (rawQuery (project (scan "t") [inList (call "my_volatile_udf" [col 0]) [txt "a", txt "b"]]) 1)]
  = unsupported "non-deterministic IN operand"
#guard answer (query (select [simpleCase (op "div" [int 1, int 0]) [] (int 42)]) 1)
  = unsupported "fallible or diverging simple CASE operand with no WHEN clauses"

-- `Runner/Bound.lean`: recursive CTE self-join bound accounts for `defaultRecFuel`, triggering `tooLarge`.
#guard (let r := letRec true (values 1 [[int 1]]) (project (relRef 0) [op "add" [col 0, int 1]])
          (join "inner" (relRef 0) (relRef 0) (bool true))
        (handleLine postgres wireProbes 10000 [] (query r 2)).2)
  = r#"{"tooLarge":1002001}"#

-- Ordered `checkEquiv` compacts unreferenced columns in `full` before comparing.
#guard equivVerdictOf (last [create "t" ["int", "text", "int"],
    checkEquivReq
      (rawQuery (project (scan "t") [col 0]) 1 [key 0 false false] (some 5) 0)
      (rawQuery (scan "t") 1 [key 0 false false] (some 5) 0)])
  = some "equal"
#guard equivVerdictOf (last [create "t" ["int", "text", "int"],
    checkEquivReq
      (rawQuery (project (scan "t") [col 0, col 2]) 1 [key 1 false false] none 0)
      (rawQuery (scan "t") 1 [key 2 false false] none 0)])
  = some "equal"

-- `Expr.hoist` does not eagerly hoist subqueries inside untaken `ite`/`coalesce` branches.
#guard
  let tbl : Table Sqlemma.Postgres := ⟨"t", [Sqlemma.Postgres.Ty.int]⟩
  let sub : Plan Sqlemma.Postgres [.row [Sqlemma.Postgres.Ty.int]] [Sqlemma.Postgres.Ty.int] :=
    .scan tbl
  let e : Expr Sqlemma.Postgres [.row [Sqlemma.Postgres.Ty.int]] Sqlemma.Postgres.Ty.int :=
    .ite (.lit (some false)) (.scalar .anyRow sub) (.lit (some (0 : Int64)))
  let db : DB Sqlemma.Postgres := { rows := fun _ => [] }
  Expr.beq (Expr.hoist ({} : Sqlemma.Postgres.Env) db .nil e) e = true

-- Waves 4-5 re-audit fixes:
-- 1. `CAST(COALESCE('2020-01-01', '2020-01-02') AS timestamp)` re-elaborates unknown-literal-typed `COALESCE` at target type.
#guard answer (query (select [cast (bin "coalesce" (txt "2020-01-01") (txt "2020-01-02")) "timestamp"]) 1)
  = r#"{"rows":{"errorFree":true,"rows":[[{"timestamp":"2020-01-01 00:00:00"}]],"types":["timestamp"]}}"#
-- 2. Non-deterministic untyped-NULL-typed `IN` LHS is rejected (cannot bypass via `grouped = none`).
#guard last [create "t" ["int"],
    checkEquivReq
      (rawQuery (project (scan "t") [inList (ite (bin "eq" (call "my_volatile_udf" [col 0]) (txt "a")) nul nul) [int 1, int 2]]) 1)
      (rawQuery (project (scan "t") [inList (ite (bin "eq" (call "my_volatile_udf" [col 0]) (txt "a")) nul nul) [int 1, int 2]]) 1)]
  = unsupported "non-deterministic IN operand"
-- 3. Amplifying recursive CTE (each iteration doubles rows via `UNION ALL`) triggers `tooLarge`.
#guard (let r := letRec true (values 1 [[int 1]])
          (setOp "union" true (relRef 0) (relRef 0))
          (relRef 0)
        (handleLine postgres wireProbes 10000 [] (query r 1)).2)
  = r#"{"tooLarge":33554432}"#
-- 4. `DATE '2020-01-01' - NULL` resolves unambiguously to `dateSubDate` (`int4`).
#guard answer (query (select [op "sub" [date "2020-01-01", nul], op "sub" [nul, date "2020-01-01"]]) 2)
  = r#"{"rows":{"errorFree":false,"rows":[[null,null]],"types":["int4","int4"]}}"#

end Sqlemma.Tests.Runner
