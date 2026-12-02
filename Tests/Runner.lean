import Runner.Handler
import Runner.Postgres

/-!
# `#guard` tests of the runner

Decoding, elaboration (`NULL` typing in each position, overloads, every
`unsupported` reason, `fail` on ill-typed plans), the request handler and the JSON
rendering of results. Most tests drive `handleLine` with request lines built by
the helpers below and compare the exact response lines, so they also pin the wire
format, which `conformance/src/raw.rs` must match. A `fail` is always compared
with its exact message, so a malformed test request cannot pass as some other
`fail`.
-/

namespace Sqlemma.Tests.Runner

open Lean (Json)
open Sqlemma.Runner

/-! ## Helpers: wire-format builders -/

def lit (ty : String) (v : Json) : Json := json% {"lit": {"ty": $(ty), "value": $(v)}}
def int (n : Int) : Json := lit "int" n
def txt (s : String) : Json := lit "text" s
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
def setOp (op : String) (all : Bool) (l r : Json) : Json :=
  json% {"setOp": {"op": $(op), "all": $(all), "left": $(l), "right": $(r)}}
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

/-- The response lines of a session that starts with no tables. -/
def session (lines : List String) (maxRows : Nat := defaultMaxRows) : List String :=
  (lines.foldl (init := (([] : State Postgres), (#[] : Array String))) fun (st, outs) l =>
    let (st', o) := handleLine postgres maxRows st l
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
  matches .ok (.query ⟨.filter (.scan "t") (.cmp .eq (.col 0 0) .null), [⟨0, true, false⟩], some 2, 1, 1⟩)
#guard parseRequest (query (select [ite (bool true) (op "add" [int 1, nul]) (un "not" (col 0))]) 1)
  matches .ok (.query ⟨.project (.values 0 [[]])
    [.ite (.lit "bool" _) (.op "add" [.lit "int" _, .null]) (.not (.col 0 0))], [], none, 0, 1⟩)
#guard parseRequest (query (select [call "abs" [int 1], bin "and" nul nul, bin "notDistinct" nul nul]) 3)
  matches .ok (.query ⟨.project _ [.call "abs" [.lit "int" _], .conn .and .null .null,
    .cmp .notDistinct .null .null], [], none, 0, 3⟩)
#guard parseRequest (query (join "inner" (scan "t") (setOp "union" false (scan "u") (scan "v")) (bool true)) 0)
  matches .ok (.query ⟨.join .inner (.scan "t") (.setOp .union false (.scan "u") (.scan "v")) _, [], none, 0, 0⟩)
#guard parseRequest (insert "t" [1, 0] (scan "u") 2)
  matches .ok (.insert "t" [1, 0] ⟨.scan "u", [], none, 0, 2⟩)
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
#guard answer r#"{"op":"query","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"output":[]}}"#
  = malformed "property not found: width"
#guard answer (query (select [un "null" (1 : Nat)]) 1) = malformed "`null` expects the value null"
#guard answer (query (join "left" (scan "t") (scan "t") (bool true)) 0)
  = malformed "unknown join kind `left`"
#guard answer (query (setOp "intersect" true (scan "t") (scan "t")) 0)
  = malformed "unknown set operation `intersect`"
#guard answer r#"{"op":"vacuum"}"# = malformed "unknown op `vacuum`"
#guard answer "{\"op\":\"reset\"" = malformed "offset 13: unexpected end of input"
#guard answer "not json" = malformed "offset 0: expected: null"

/-! ## Rendering of results -/

#guard answer (query (select [int (-9223372036854775808), txt "q\"\\\n", bool false, bool true]) 4)
  = r#"{"rows":{"rows":[[-9223372036854775808,"q\"\\\n",false,true]],"types":["int","text","bool","bool"]}}"#
#guard answer (query (values 1 [[int 1], [nul]]) 1)
  = r#"{"rows":{"rows":[[1],[null]],"types":["int"]}}"#
#guard answer (query (values 0 [[], []]) 0) = r#"{"rows":{"rows":[[],[]],"types":[]}}"#
#guard withT (query (scan "t") 2)
  = r#"{"rows":{"rows":[[1,"a"],[null,"b"],[3,null],[1,"a"]],"types":["int","text"]}}"#

/-! ## Typing of `NULL` -/

-- Escaping type with no context: a bare `NULL` in a select list, `coalesce` of
-- `NULL`s, a `VALUES` column of `NULL`s, or a `UNION` side stays `untyped NULL`.
#guard answer (query (select [nul]) 1) = unsupported "untyped NULL"
#guard answer (query (select [bin "coalesce" nul nul]) 1) = unsupported "untyped NULL"
#guard answer (query (values 1 [[nul], [nul]]) 1) = unsupported "untyped NULL"
#guard answer (query (setOp "union" true (select [int 1]) (select [nul])) 1)
  = unsupported "untyped NULL"
-- Type-independent positions: `IS NULL`, `=`, `IS NOT DISTINCT FROM` and strict
-- comparisons assign a default type when their operands are untyped `NULL`s.
#guard answer (query (select [un "isNull" nul, bin "eq" nul nul, bin "notDistinct" nul nul,
    op "lt" [nul, nul], op "ne" [nul, nul]]) 5)
  = r#"{"rows":{"rows":[[true,null,true,null,null]],"types":["bool","bool","bool","bool","bool"]}}"#
#guard answer (query (select [un "isNull" (bin "coalesce" nul nul),
    bin "eq" (ite (bool true) nul nul) nul, op "le" [bin "coalesce" nul nul, nul]]) 3)
  = r#"{"rows":{"rows":[[true,null,null]],"types":["bool","bool","bool"]}}"#
-- One `NULL` side (including a `NULL`-only `coalesce`/`ite`) takes the other side's type.
#guard answer (query (select [bin "eq" (int 1) nul, bin "notDistinct" nul (txt "a"),
    bin "eq" (bin "coalesce" nul nul) (int 1)]) 3)
  = r#"{"rows":{"rows":[[null,false,null]],"types":["bool","bool","bool"]}}"#
#guard answer (query (select [ite (bool false) nul (txt "x"), bin "coalesce" nul (int 2)]) 2)
  = r#"{"rows":{"rows":[["x",2]],"types":["text","int"]}}"#
#guard answer (query (select [ite (bool true) (int 1) nul, ite (bool false) (int 1) nul]) 2)
  = r#"{"rows":{"rows":[[1,null]],"types":["int","int"]}}"#
-- Operator arguments: the signature types a `NULL` or `NULL`-only expression.
#guard answer (query (select [op "add" [nul, int 1], op "lt" [nul, txt "a"], op "neg" [nul],
    op "pos" [nul], op "add" [bin "coalesce" nul nul, int 1]]) 5)
  = r#"{"rows":{"rows":[[null,null,null,null,null]],"types":["int","bool","int","int","int"]}}"#
-- Predicates: `NULL` is checked at `bool`.
#guard answer (query (filter (values 1 [[int 1]]) nul) 1) = r#"{"rows":{"rows":[],"types":["int"]}}"#
#guard answer (query (select [bin "and" nul (bool true), un "not" nul, bin "or" (bool false) nul]) 3)
  = r#"{"rows":{"rows":[[null,null,null]],"types":["bool","bool","bool"]}}"#
-- `VALUES`: a column takes the type of its first typed cell.
#guard answer (query (values 2 [[nul, txt "a"], [int 2, nul]]) 2)
  = r#"{"rows":{"rows":[[null,"a"],[2,null]],"types":["int","text"]}}"#
-- `INSERT`: the target column types `NULL`s in `VALUES`, `project` and nested branches.
#guard session [create "u" ["int", "text"],
    insert "u" [0, 1] (values 2 [[nul, nul]]) 2,
    insert "u" [1, 0] (select [nul, ite (bool true) nul nul]) 2,
    query (scan "u") 2]
  = [ok, ok, ok, r#"{"rows":{"rows":[[null,null],[null,null]],"types":["int","text"]}}"#]

/-! ## Operators, functions and casts -/

#guard answer (query (select [op "lt" [txt "a", txt "b"], op "ge" [bool false, bool true],
    op "ne" [int 1, int 1], op "concat" [txt "a", txt "b"], op "pos" [int 5], op "neg" [int 5],
    op "mod" [int (-7), int 2]]) 7)
  = r#"{"rows":{"rows":[[true,false,false,"ab",5,-5,-1]],"types":["bool","bool","bool","text","int","int","int"]}}"#
-- A SQL function call never reaches an operator, even under an operator's name:
-- `SELECT add(1, 2)` is a call of a function `Postgres` lacks.
#guard answer (query (select [call "add" [int 1, int 2]]) 1) = unsupported "function add/2"
#guard answer (query (select [call "abs" [int 1]]) 1) = unsupported "function abs/1"
-- `IN (list)` is an operator `Postgres` lacks in M1; an operator name or arity the
-- front end never sends is a protocol error.
#guard answer (query (select [op "in" [int 1, int 2, int 3]]) 1) = unsupported "operator in/3"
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

/-! ## Other `unsupported` reasons -/

#guard answer (create "r" ["real"]) = unsupported "type real"
#guard answer (query (select [lit "real" "1.5"]) 1) = unsupported "type real"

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
#guard answer (query (select [lit "date" "2020-01-01"]) 1) = fail "unknown type name date"
#guard answer (query (select [lit "int" "1"]) 1) = fail "an int literal needs a JSON integer"
#guard answer (query (select [int 9223372036854775808]) 1)
  = fail "integer literal 9223372036854775808 is outside the 64-bit range"
#guard answer (create "x" ["varchar"]) = fail "unknown type name varchar"

/-! ## Evaluation through the handler -/

-- Filter, join (columns of the concatenated row), distinct, union all.
#guard withT (query (project (filter (scan "t") (bin "eq" (col 0) (int 1))) [col 1]) 1)
  = r#"{"rows":{"rows":[["a"],["a"]],"types":["text"]}}"#
#guard withT (query (project (join "inner" (scan "t") (values 1 [[int 3]]) (bin "eq" (col 0) (col 2)))
    [col 1, col 2]) 2)
  = r#"{"rows":{"rows":[[null,3]],"types":["text","int"]}}"#
#guard withT (query (distinct (scan "t")) 2)
  = r#"{"rows":{"rows":[[1,"a"],[null,"b"],[3,null]],"types":["int","text"]}}"#
#guard withT (query (setOp "union" true (select [int 7, txt "z"]) (scan "t")) 1)
  = r#"{"rows":{"rows":[[7],[1],[null],[3],[1]],"types":["int"]}}"#
-- `all = false` is elaborated as sent: `exec` defines the `DISTINCT` union, which the
-- front end does not send in M1 (`SPEC.md` §2, staging rule).
#guard withT (query (setOp "union" false (select [int 1, txt "a"]) (scan "t")) 2)
  = r#"{"rows":{"rows":[[1,"a"],[null,"b"],[3,null]],"types":["int","text"]}}"#
-- Ordering on a column that is not returned, with `NULLS LAST`, offset and fetch.
#guard withT (query (project (scan "t") [col 1, col 0]) 1 [key 1 true false] (some 2) 1)
  = r#"{"rows":{"rows":[["a"],["a"]],"types":["text"]}}"#
#guard withT (query (scan "t") 1 [key 0 false true]) = r#"{"rows":{"rows":[[null],[1],[1],[3]],"types":["int"]}}"#
-- Runtime errors (division/remainder by zero, 64-bit overflow) are `error`.
#guard answer (query (select [op "div" [int 1, int 0]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "mod" [int 1, int 0]]) 1) = r#"{"error":null}"#
#guard answer (query (select [op "add" [int 9223372036854775807, int 1]]) 1) = r#"{"error":null}"#

/-! ## State requests -/

-- An insert with permuted columns; the unlisted column is `NULL`.
#guard session [create "u" ["int", "text", "bool"], insert "u" [2, 0] (select [bool true, int 5]) 2,
    query (scan "u") 3]
  = [ok, ok, r#"{"rows":{"rows":[[5,null,true]],"types":["int","text","bool"]}}"#]
-- An insert from a query over another table.
#guard last (setup ++ [create "u" ["text"], insert "u" [0] (project (scan "t") [col 1]) 1,
    query (scan "u") 1])
  = r#"{"rows":{"rows":[["a"],["b"],[null],["a"]],"types":["text"]}}"#
-- Successive inserts keep insertion order, across and within inserts.
#guard last (setup ++ [insert "t" [0] (values 1 [[int 5], [int 6]]) 1,
    insert "t" [0] (select [int 7]) 1, query (scan "t") 1])
  = r#"{"rows":{"rows":[[1],[null],[3],[1],[5],[6],[7]],"types":["int"]}}"#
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
  = [r#"{"error":null}"#, r#"{"rows":{"rows":[[1],[null],[3],[1]],"types":["int"]}}"#]
-- So does an unsupported insert, a failed create and a malformed line.
#guard (session (setup ++ [insert "t" [1] (select [int 1]) 1, create "t" ["int"], "{",
    query (project (scan "t") [col 1]) 1])).drop 2
  = [unsupported "implicit cast int to text", fail "table t already exists",
     malformed "offset 1: unexpected end of input",
     r#"{"rows":{"rows":[["a"],["b"],[null],["a"]],"types":["text"]}}"#]

/-! ## The resource guard -/

/-- A join of `t` with itself on `TRUE`, filtered to nothing. -/
def selfJoin : String :=
  query (filter (join "inner" (scan "t") (scan "t") (bool true)) (bool false)) 1

-- The bound is the largest intermediate count: here the 4 × 4 join, although the
-- filter keeps no row.
#guard last (setup ++ [selfJoin]) (maxRows := 15) = r#"{"tooLarge":16}"#
#guard last (setup ++ [selfJoin]) (maxRows := 16) = r#"{"rows":{"rows":[],"types":["int"]}}"#
-- Unions add; a too-large insert changes nothing.
#guard (session (setup ++ [insert "t" [0, 1] (setOp "union" true (scan "t") (scan "t")) 2,
    query (scan "t") 1]) (maxRows := 7)).drop 2
  = [r#"{"tooLarge":8}"#, r#"{"rows":{"rows":[[1],[null],[3],[1]],"types":["int"]}}"#]
-- An unsupported query reports its reason, not the bound.
#guard last (setup ++ [query (join "inner" (scan "t") (scan "t") (call "abs" [int 1])) 1])
    (maxRows := 1) = unsupported "function abs/1"

/-! ## Falsification requests

The checker itself is tested in `Tests/Falsify.lean`; these pin the request and
the response on the wire, which `conformance/src/raw.rs` must match. -/

def falsifyReq (plan : Json) (width : Nat) (maxRows : Nat) : String :=
  (json% {"op": "falsify", "query": $(rawQuery plan width), "maxRows": $(maxRows)}).compress

/-- The `probes` entry of a registered probe with the given counts. -/
def tallyJson (name relation : String) (checked skipped : Nat) : String :=
  s!"\{\"checked\":{checked},\"name\":\"{name}\",\"relation\":\"{relation}\",\"skipped\":{skipped},\"violated\":0}"

/-- Every registered probe with its relation, in registry order: the `probes`
list of every `falsify` response (`Runner/Falsify.lean`). -/
def registry : List (String × String) :=
  [("filterSplit", "refinesRemoveErr"), ("filterSplitEquiv", "equiv"),
    ("filterMerge", "equiv"), ("filterComm", "refinesRemoveErr"), ("filterCommEquiv", "equiv"),
    ("filterTrue", "equiv"), ("filterFalse", "refinesRemoveErr"), ("filterFalseEquiv", "equiv"),
    ("filterPushUnion", "equiv"), ("filterIntoJoin", "equiv"),
    ("filterPushJoinLeft", "refinesRemoveErr"), ("filterPushJoinLeftEquiv", "equiv"),
    ("filterPushJoinRight", "refinesRemoveErr"), ("filterPushJoinRightEquiv", "equiv"),
    ("filterPushDistinct", "refines"), ("filterPushDistinctEquiv", "equiv"),
    ("filterPushProject", "refinesRemoveErr"), ("filterPushProjectEquiv", "equiv"),
    ("joinComm", "equiv"), ("joinAssocRight", "refinesRemoveErr"),
    ("joinAssocRightEquiv", "equiv"), ("joinAssocLeft", "refinesRemoveErr"),
    ("joinAssocLeftEquiv", "equiv"), ("joinFalse", "refinesRemoveErr"),
    ("joinFalseEquiv", "equiv"), ("joinCondSplit", "refinesRemoveErr"),
    ("joinCondSplitEquiv", "equiv"),
    ("unionComm", "equiv"), ("unionAssoc", "equiv"), ("unionEmpty", "equiv"),
    ("distinctIdem", "equiv"), ("distinctValues", "equiv"),
    ("projectId", "equiv"), ("projectFuse", "refinesRemoveErr"), ("projectFuseEquiv", "equiv"),
    ("projectPruneEquiv", "equiv"), ("projectPushUnion", "equiv"),
    ("andComm", "equiv"), ("orComm", "equiv"), ("andAssoc", "equiv"), ("orAssoc", "equiv"),
    ("notAnd", "equiv"), ("notOr", "equiv"), ("notNot", "equiv"), ("andTrue", "equiv"),
    ("orFalse", "equiv"), ("andFalse", "refinesRemoveErr"), ("andFalseEquiv", "equiv"),
    ("orTrue", "refinesRemoveErr"), ("orTrueEquiv", "equiv"), ("iteLit", "equiv"),
    ("coalesceNull", "equiv"), ("coalesceAssoc", "equiv"), ("coalesceNotNull", "equiv"),
    ("isNullNotNull", "refinesRemoveErr"), ("isNullNotNullEquiv", "equiv"),
    ("and_self", "equiv"), ("or_self", "equiv"), ("coalesce_self", "equiv"),
    ("ite_self", "refinesRemoveErr"), ("ite_self_equiv", "equiv"),
    ("and_true", "equiv"), ("or_false", "equiv"), ("and_false", "refinesRemoveErr"),
    ("and_false_equiv", "equiv"), ("or_true", "refinesRemoveErr"), ("or_true_equiv", "equiv"),
    ("not_or", "equiv"), ("ite_lit", "equiv"), ("coalesce_null", "equiv"),
    ("coalesce_assoc", "equiv"),
    ("filter_comm", "refinesRemoveErr"), ("filter_comm_equiv", "equiv"), ("filter_true", "equiv"),
    ("filter_false", "refinesRemoveErr"), ("filter_false_equiv", "equiv"),
    ("filter_union", "equiv"), ("filter_join", "equiv"),
    ("filter_join_left", "refinesRemoveErr"), ("filter_join_left_equiv", "equiv"),
    ("filter_join_right", "refinesRemoveErr"), ("filter_join_right_equiv", "equiv"),
    ("filter_distinct", "refines"), ("filter_distinct_equiv", "equiv"),
    ("filter_project", "refinesRemoveErr"), ("filter_project_equiv", "equiv"),
    ("filter_partition", "refinesRemoveErr"), ("filter_partition_refines", "refines"),
    ("project_id", "equiv"), ("project_fuse", "refinesRemoveErr"), ("project_fuse_equiv", "equiv"),
    ("project_prune_equiv", "equiv"), ("project_union", "equiv"),
    ("join_false", "refinesRemoveErr"), ("join_false_equiv", "equiv"),
    ("join_cond_split", "refinesRemoveErr"), ("join_cond_split_equiv", "equiv"),
    ("union_comm", "equiv"), ("union_assoc", "equiv"), ("union_empty", "equiv"),
    ("distinct_idem", "equiv"), ("distinct_values", "equiv")]

/-- The response to falsifying a query on which every registered probe, in
registry order, finds no violation: the probes named in `counts` make the given
(checked, skipped) comparisons, and every other probe makes none. -/
def falsified (counts : List (String × Nat × Nat)) : String :=
  let tallies := registry.map fun (n, r) =>
    let (c, s) := (counts.lookup n).getD (0, 0)
    tallyJson n r c s
  "{\"falsified\":{\"probes\":[" ++ ",".intercalate tallies ++ "],\"violations\":[]}}"

/-- A filter on a conjunction over a self-join of `t`. -/
def splitJoin : Json :=
  filter (join "inner" (scan "t") (scan "t") (bool true))
    (bin "and" (bin "eq" (col 0) (int 1)) (un "isNull" (col 3)))

/-- The probes that compare something on `splitJoin`, with how many comparisons:
the filter splits, the error-free filter moves into the join, the join commutes,
the conjunction commutes, and each law probe instantiates its law at both
predicates (the filter's and the join's). Of the filter law probes, `σ[TRUE]`
and `σ[FALSE]` (or `σ[NULL]`) apply at each of the four nodes, commutation,
the union, the pushdown below `distinct` (the filter's predicate respects keys)
and the partition at the filter, and the join probes at the join, on the first
column of each input. The identity projection applies at each of the four nodes.
At the join, the condition probes replace `TRUE` by `FALSE` and by `NULL`, and
conjoin it with itself and with `TRUE IS NULL`, in both orders. The `UNION ALL`
probes build three unions at each node (`p ∪ ∅`, `∅ ∪ p`, `p ∪ p`), of which the
empty identity fires on two, and one more at the filter (with its input), and a
left-nested union at each node and one more at the filter. `distinct` idempotence
applies at each node. -/
def splitJoinCounts : List (String × Nat) :=
  [("filterSplit", 1), ("filterSplitEquiv", 1), ("filterIntoJoin", 1), ("joinComm", 1),
    ("andComm", 1),
    ("and_self", 2), ("or_self", 2), ("coalesce_self", 2), ("ite_self", 2), ("ite_self_equiv", 2),
    ("and_true", 4), ("or_false", 4), ("and_false", 4), ("and_false_equiv", 4), ("or_true", 4),
    ("or_true_equiv", 4), ("not_or", 2), ("ite_lit", 6), ("coalesce_null", 4),
    ("coalesce_assoc", 2),
    ("filter_comm", 4), ("filter_comm_equiv", 4), ("filter_true", 4), ("filter_false", 8),
    ("filter_false_equiv", 8), ("filter_union", 2), ("filter_join", 4), ("filter_join_left", 2),
    ("filter_join_left_equiv", 2), ("filter_join_right", 2), ("filter_join_right_equiv", 2),
    ("filter_distinct", 1), ("filter_distinct_equiv", 1),
    ("filter_partition", 1), ("filter_partition_refines", 1), ("project_id", 4),
    ("join_false", 2), ("join_false_equiv", 2), ("join_cond_split", 4),
    ("join_cond_split_equiv", 4), ("union_comm", 13), ("union_assoc", 5), ("union_empty", 8),
    ("distinct_idem", 4)]

/-- The probes that apply at every node, with the comparisons they make at the two
scans of `splitJoin` (bound 4, and 8 for a union of a scan with itself), which stay
within a row limit of 15. -/
def atScans : List (String × Nat) :=
  [("filter_true", 2), ("filter_false", 4), ("filter_false_equiv", 4), ("project_id", 2),
    ("union_comm", 6), ("union_assoc", 2), ("union_empty", 4), ("distinct_idem", 2)]

#guard parseRequest (falsifyReq (scan "t") 2 7) matches .ok (.falsify ⟨.scan "t", [], none, 0, 2⟩ 7)
-- Every registered probe is reported, in order, including those that never fired.
#guard withT (falsifyReq splitJoin 1 100) = falsified (splitJoinCounts.map fun (n, k) => (n, k, 0))
-- The request's row limit skips comparisons over it (the self-join's bound is 16); only
-- the probes at every node compare something, at the scans.
#guard withT (falsifyReq splitJoin 1 15) = falsified (splitJoinCounts.map fun (n, k) =>
  let c := (atScans.lookup n).getD 0
  (n, c, k - c))
-- The runner's query guard does not apply to falsification, and the state is unchanged.
#guard last (setup ++ [query splitJoin 1]) (maxRows := 4) = r#"{"tooLarge":16}"#
#guard last (setup ++ [falsifyReq splitJoin 1 100]) (maxRows := 4)
  = falsified (splitJoinCounts.map fun (n, k) => (n, k, 0))
#guard (session (setup ++ [falsifyReq splitJoin 1 100, query (scan "t") 1])).getLastD ""
  = r#"{"rows":{"rows":[[1],[null],[3],[1]],"types":["int"]}}"#
-- A query that does not elaborate answers as a `query` request does.
#guard answer (falsifyReq (scan "nope") 0 100) = fail "unknown table nope"
#guard withT (falsifyReq (project (scan "t") [call "abs" [int 1]]) 1 100)
  = unsupported "function abs/1"
-- A query that fails is falsified too: `σ[TRUE]` and `σ[FALSE]` (or `σ[NULL]`) apply at
-- the projection and at the `values` under it, the `Equiv` form of `σ[FALSE]` at the
-- error-free `values` only; the pushdown below `project` at the projection, with its
-- four predicates, but not its `Equiv` form, since `1 / 0` can fail. The identity
-- projection applies at both nodes; fusion at the projection with its five outer lists
-- (`outerLists`), but not its `Equiv` form; pruning's `Equiv` form with the three column
-- lists that keep `1 / 0`, not the one that drops it; and the push through `UNION ALL`.
-- The `UNION ALL` probes apply at both nodes, three unions and one left-nested union each;
-- `distinct` idempotence at both nodes, and `distinct` over `values` at the one-row `values`.
#guard answer (falsifyReq (select [op "div" [int 1, int 0]]) 1 100) =
  falsified [("filter_true", 2, 0), ("filter_false", 4, 0), ("filter_false_equiv", 2, 0),
    ("filter_project", 4, 0), ("project_id", 2, 0), ("project_fuse", 5, 0),
    ("project_prune_equiv", 3, 0), ("project_union", 1, 0), ("union_comm", 6, 0),
    ("union_assoc", 2, 0), ("union_empty", 4, 0), ("distinct_idem", 2, 0),
    ("distinct_values", 1, 0)]
#guard answer r#"{"op":"falsify","query":{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":0}}"#
  = malformed "property not found: maxRows"

end Sqlemma.Tests.Runner
