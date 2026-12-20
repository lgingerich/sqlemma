import Lean.Data.Json
import Sqlemma.Core.Plan

/-!
# Raw plans

The positional, untyped plans the Rust front end sends to `sqlemma-run`
(`SPEC.md` §9.2), and their JSON decoders. Names are already resolved to
positions and the derived forms of `SPEC.md` §4.2 are already desugared; nothing
here is typed. `Runner/Elaborate.lean` turns a `RawQuery` into the typed IR. The
requests that carry these plans are `Runner/Protocol.lean`'s; nothing here knows
of tables or of the test suites' statements.

Decoding is strict about shape: a plan or expression node is an object with
exactly one key, every field the wire format names is required, and a field it
does not name is rejected. Any decoding error becomes a `fail` response, since it
means the two sides disagree on the protocol. Join kinds and set operations
decode straight into Core's `JoinKind` and `SetOp`: the front end sends only
those, so any other name is a decoding error.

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

/-- A sort key: a column of the plan's schema, its direction and where `NULL`s go. -/
structure RawSortKey where
  col : Nat
  desc : Bool
  nullsFirst : Bool

/-- An untyped aggregate call over positional columns of the aggregate's input plan. -/
structure RawAggCall where
  op : String
  args : List Nat
  distinct : Bool
  filter : Option Nat
  order : List RawSortKey

/-- An untyped window function. -/
inductive RawWinFn where
  | rowNumber
  | rank
  | denseRank
  | agg (op : String) (args : List Nat) (filter : Option Nat)

/-- An untyped window call: function, partition columns, ordering keys, and frame. -/
structure RawWinCall where
  fn : RawWinFn
  partitionBy : List Nat
  orderBy : List RawSortKey
  frame : WinFrame

mutual

/-- A scalar expression with positional column references and no types. A
literal keeps its canonical type name and its JSON value, which the dialect's
front end decodes.

Operators and SQL functions are separate nodes, resolved separately, so that no
function name written in SQL can reach an operator. The binary forms of `Expr`
are grouped by how they are typed, so that the elaborator has one case per
typing rule.

A column reference counts row frames outward (`Ctx`): inside a plan node's
expressions, frame `0` is the node's input row and frame `d + 1` is frame `d` of
the expression that holds the subquery; the rows of `values` add no frame; a
quantifier's predicate adds one, its subquery's row. -/
inductive RawExpr where
  /-- Column `index` of the row frame `depth` frames out. -/
  | col (depth index : Nat)
  /-- A literal of the named canonical type. -/
  | lit (ty : String) (value : Json)
  /-- A bare `NULL`, typed by its context. -/
  | null
  /-- An operator of SQL syntax (`+`, `<`, `||`, ...) by canonical name. -/
  | op (name : String) (args : List RawExpr)
  /-- A SQL function call, by its lower-case name as written. -/
  | call (fn : String) (args : List RawExpr)
  /-- An explicit cast `CAST(expr AS ty)` (or PostgreSQL `expr::ty`) to a canonical type name. -/
  | cast (expr : RawExpr) (ty : String)
  /-- A `NUMERIC(precision, scale)` typmod cast (rounding and overflow check). -/
  | castNumeric (expr : RawExpr) (precision scale : Nat)
  /-- A `CHAR(len)` assignment typmod cast (strips trailing spaces, errors on length `> len`,
  else right-pads to `len`). -/
  | padBpchar (expr : RawExpr) (len : Nat)
  /-- The remaining forms are those of `Expr` (`Core/Plan.lean`), untyped. -/
  | conn (c : Connective) (a b : RawExpr)
  | cmp (c : Comparison) (a b : RawExpr)
  | not (a : RawExpr)
  | ite (c a b : RawExpr)
  | coalesce (a b : RawExpr)
  | isNull (a : RawExpr)
  /-- `NULLIF(left, right)`: elaborates both operands to a shared type before lowering to `ite`. -/
  | nullIf (left right : RawExpr)
  /-- Simple `CASE operand WHEN w₁ THEN t₁ ... ELSE elseResult END`: unifies `operand` with all
  `WHEN` values to a single comparison type and all `THEN`/`ELSE` branches to a single result type. -/
  | simpleCase (operand : RawExpr) (whens : List (RawExpr × RawExpr)) (elseResult : RawExpr)
  /-- `x IN (a, b, ...)`, a derived form of `SPEC.md` §4.2: the elaborator expands it
  into `=` and `or`, typing the list as PostgreSQL does (`Runner/Elaborate.lean`). -/
  | inList (x : RawExpr) (items : List RawExpr)
  /-- A scalar subquery of one column (`Expr.scalar`). -/
  | scalar (mode : ScalarMode) (plan : RawPlan)
  /-- A quantified subquery (`Expr.quant`): `pred` is read in a new row frame, the
  subquery's row. -/
  | quant (q : Quant) (plan : RawPlan) (pred : RawExpr)

/-- The dependent join kinds the wire format carries (`LATERAL` derived tables). -/
inductive RawDepKind where
  | inner
  | left

/-- A positional, untyped plan. -/
inductive RawPlan where
  | scan (table : String)
  /-- `VALUES` with `arity` columns; each row must have `arity` expressions. -/
  | values (arity : Nat) (rows : List (List RawExpr))
  | filter (input : RawPlan) (pred : RawExpr)
  | project (input : RawPlan) (exprs : List RawExpr)
  | distinct (input : RawPlan)
  /-- A join; `on` indexes the concatenated row, left columns first. -/
  | join (kind : JoinKind) (left right : RawPlan) (on : RawExpr)
  /-- A dependent join (`LATERAL`); `right` sees `left`'s row as its innermost enclosing frame,
  and `on` indexes the concatenated row, left columns first. -/
  | depJoin (kind : RawDepKind) (left right : RawPlan) (on : RawExpr)
  | setOp (op : SetOp) (all : Bool) (left right : RawPlan)
  /-- Inner `ORDER BY` / `LIMIT` / `OFFSET` inside a subquery or derived table. -/
  | limit (input : RawPlan) (order : List RawSortKey) (fetch : Option Nat) (offset : Nat)
  /-- Grouping and aggregation: `group = none` for scalar aggregation, `some cols` for `GROUP BY`. -/
  | aggregate (input : RawPlan) (group : Option (List Nat)) (calls : List RawAggCall)
  /-- Window functions evaluated over the input rows and appended to each row. -/
  | window (input : RawPlan) (calls : List RawWinCall)
  /-- Non-recursive CTE binding: `bound` is bound as the innermost relation frame for `body`. -/
  | letRel (bound body : RawPlan)
  /-- Recursive CTE binding (`WITH RECURSIVE`): `base` seeds the working table (deduplicated
  when `all = false`), `step` iterates over the working table at relation depth 0, and `body`
  reads the accumulated result at relation depth 0. -/
  | letRec (all : Bool) (base step body : RawPlan)
  /-- Reference to the relation variable `depth` relation frames out (skipping row frames). -/
  | relRef (depth : Nat)

end

mutual

/-- Whether `e` reads a column of the row frame `depth` frames out, inside a
subquery too. PostgreSQL's `IN (list)` treats an item that reads the current row
(`depth = 0`) apart from the others (`transformAExprIn`, `contain_vars_of_level`,
which also looks into sublinks). -/
def RawExpr.readsFrame (depth : Nat) : RawExpr → Bool
  | .col d _ => d == depth
  | .lit _ _ | .null => false
  | .op _ args | .call _ args => RawExpr.readsFrameList depth args
  | .cast a _ | .castNumeric a _ _ | .padBpchar a _ | .not a | .isNull a => a.readsFrame depth
  | .conn _ a b | .cmp _ a b | .coalesce a b | .nullIf a b => a.readsFrame depth || b.readsFrame depth
  | .ite c a b => c.readsFrame depth || a.readsFrame depth || b.readsFrame depth
  | .simpleCase op whens els =>
    op.readsFrame depth || RawExpr.readsFramePairs depth whens || els.readsFrame depth
  | .inList x items => x.readsFrame depth || RawExpr.readsFrameList depth items
  | .scalar _ p => p.readsFrame depth
  | .quant _ p e => p.readsFrame depth || e.readsFrame (depth + 1)

/-- Whether some expression in a list of `(when, then)` pairs reads the row frame `depth` frames out. -/
def RawExpr.readsFramePairs (depth : Nat) : List (RawExpr × RawExpr) → Bool
  | [] => false
  | (w, t) :: rest => w.readsFrame depth || t.readsFrame depth || RawExpr.readsFramePairs depth rest

/-- Whether some expression of a list reads the row frame `depth` frames out. -/
def RawExpr.readsFrameList (depth : Nat) : List RawExpr → Bool
  | [] => false
  | e :: es => e.readsFrame depth || RawExpr.readsFrameList depth es

/-- Whether some row of `values` reads the row frame `depth` frames out. -/
def RawExpr.readsFrameRows (depth : Nat) : List (List RawExpr) → Bool
  | [] => false
  | r :: rs => RawExpr.readsFrameList depth r || RawExpr.readsFrameRows depth rs

/-- Whether a plan, seen from the expression that holds it, reads that
expression's row frame `depth` frames out: a node's own expressions see it one
frame further out, behind the node's input row, and `values` rows add no frame. -/
def RawPlan.readsFrame (depth : Nat) : RawPlan → Bool
  | .scan _ => false
  | .values _ rows => RawExpr.readsFrameRows depth rows
  | .filter p e => p.readsFrame depth || e.readsFrame (depth + 1)
  | .project p es => p.readsFrame depth || RawExpr.readsFrameList (depth + 1) es
  | .distinct p | .limit p _ _ _ | .aggregate p _ _ | .window p _ => p.readsFrame depth
  | .join _ l r c => l.readsFrame depth || r.readsFrame depth || c.readsFrame (depth + 1)
  | .depJoin _ l r c => l.readsFrame depth || r.readsFrame (depth + 1) || c.readsFrame (depth + 1)
  | .setOp _ _ l r => l.readsFrame depth || r.readsFrame depth
  | .letRel b body => b.readsFrame depth || body.readsFrame depth
  | .letRec _ base step body =>
    base.readsFrame depth || step.readsFrame depth || body.readsFrame depth
  | .relRef _ => false

end

/-- A query: optional statement parameter types, a plan, an ordering on its
columns, a window, and the number of leading columns of the plan's schema that
are returned, after sorting. The columns after them are sort keys only (`ORDER BY`
an expression not selected). -/
structure RawQuery where
  params : List String := []
  plan : RawPlan
  order : List RawSortKey
  fetch : Option Nat
  offset : Nat
  width : Nat

namespace Decode

/-- Decoding is in `Except String`: the message describes the malformed input. -/
abbrev M := Except String

/-- The only key of an object, and its value. -/
def single (j : Json) : M (String × Json) := do
  match (← j.getObj?).toList with
  | [kv] => pure kv
  | _ => throw "expected an object with exactly one key"

/-- Check that the object `j`, described by `what` in the error, has no field
outside `keys`, the fields the wire format defines for it. A field this side would
otherwise ignore means the two sides disagree on the protocol. -/
def onlyFields (what : String) (j : Json) (keys : List String) : M Unit := do
  match (← j.getObj?).toList.find? fun (k, _) => !keys.contains k with
  | some (k, _) => throw s!"unknown field `{k}` in {what}"
  | none => pure ()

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
  | "left" => pure .left
  | "full" => pure .full
  | k => throw s!"unknown join kind `{k}`"

/-- A dependent join kind by its wire name. -/
def depKind : String → M RawDepKind
  | "inner" => pure .inner
  | "left" => pure .left
  | k => throw s!"unknown dependent join kind `{k}`"

/-- A set operation by its wire name. -/
def setOp : String → M SetOp
  | "union" => pure .union
  | "intersect" => pure .intersect
  | "except" => pure .except
  | op => throw s!"unknown set operation `{op}`"

/-- Decode a sort key. -/
def sortKey (j : Json) : M RawSortKey := do
  onlyFields "a sort key" j ["col", "desc", "nullsFirst"]
  return { col := ← natField j "col", desc := ← boolField j "desc",
           nullsFirst := ← boolField j "nullsFirst" }

/-- Decode an aggregate call. -/
def aggCall (j : Json) : M RawAggCall := do
  onlyFields "an aggregate call" j ["op", "args", "distinct", "filter", "order"]
  let filt ← match ← field j "filter" with
    | .null => pure none
    | n => some <$> n.getNat?
  return { op := ← strField j "op", args := ← nats (← field j "args"),
           distinct := ← boolField j "distinct", filter := filt,
           order := ← (← elems (← field j "order")).mapM sortKey }

/-- Decode a `ROWS` window frame bound. -/
def frameBound (j : Json) : M FrameBound :=
  match j with
  | .str "unboundedPreceding" => pure .unboundedPreceding
  | .str "currentRow" => pure .currentRow
  | .str "unboundedFollowing" => pure .unboundedFollowing
  | .str s => throw s!"unknown frame bound `{s}`"
  | _ => do
    let (k, v) ← single j
    match k with
    | "preceding" => return .preceding (← v.getNat?)
    | "following" => return .following (← v.getNat?)
    | _ => throw s!"unknown frame bound `{k}`"

/-- Decode a `RANGE` window frame bound (value-offset bounds are not representable). -/
def rangeBound (j : Json) : M RangeBound :=
  match j with
  | .str "unboundedPreceding" => pure .unboundedPreceding
  | .str "currentRow" => pure .currentRow
  | .str "unboundedFollowing" => pure .unboundedFollowing
  | .str s => throw s!"unknown range frame bound `{s}`"
  | _ => throw "range frame does not support offset bounds"

/-- Decode a window frame. -/
def winFrame (j : Json) : M WinFrame := do
  onlyFields "a window frame" j ["mode", "startBound", "endBound"]
  match ← strField j "mode" with
  | "rows" =>
    return .rows (← frameBound (← field j "startBound")) (← frameBound (← field j "endBound"))
  | "range" =>
    return .range (← rangeBound (← field j "startBound")) (← rangeBound (← field j "endBound"))
  | m => throw s!"unknown frame mode `{m}`"

/-- Decode a window function. -/
def winFn (j : Json) : M RawWinFn :=
  match j with
  | .str "rowNumber" => pure .rowNumber
  | .str "rank" => pure .rank
  | .str "denseRank" => pure .denseRank
  | .str s => throw s!"unknown window function `{s}`"
  | _ => do
    let (k, v) ← single j
    match k with
    | "agg" =>
      onlyFields "a window aggregate" v ["op", "args", "filter"]
      let filt ← match ← field v "filter" with
        | .null => pure none
        | n => some <$> n.getNat?
      return .agg (← strField v "op") (← nats (← field v "args")) filt
    | _ => throw s!"unknown window function `{k}`"

/-- Decode a window call. -/
def winCall (j : Json) : M RawWinCall := do
  onlyFields "a window call" j ["fn", "partitionBy", "orderBy", "frame"]
  return { fn := ← winFn (← field j "fn"),
           partitionBy := ← nats (← field j "partitionBy"),
           orderBy := ← (← elems (← field j "orderBy")).mapM sortKey,
           frame := ← winFrame (← field j "frame") }

/-- A scalar subquery's mode by its wire name. -/
def scalarMode : String → M ScalarMode
  | "errorOnMany" => pure .errorOnMany
  | "anyRow" => pure .anyRow
  | m => throw s!"unknown scalar subquery mode `{m}`"

/-- A quantifier by its wire name. -/
def quant : String → M Quant
  | "any" => pure .any
  | "all" => pure .all
  | q => throw s!"unknown quantifier `{q}`"

mutual

/-- Decode an expression; `fuel` bounds the nesting depth. -/
def expr : Nat → Json → M RawExpr
  | 0, _ => throw "expression nested too deeply"
  | fuel + 1, j => do
    let (k, v) ← single j
    let sub := expr fuel
    match k with
    | "col" =>
      onlyFields "`col`" v ["depth", "index"]
      return .col (← natField v "depth") (← natField v "index")
    | "lit" =>
      onlyFields "`lit`" v ["ty", "value"]
      return .lit (← strField v "ty") (← field v "value")
    | "null" => if v.isNull then pure .null else throw "`null` expects the value null"
    | "op" =>
      onlyFields "`op`" v ["name", "args"]
      return .op (← strField v "name") (← (← elems (← field v "args")).mapM sub)
    | "call" =>
      onlyFields "`call`" v ["fn", "args"]
      return .call (← strField v "fn") (← (← elems (← field v "args")).mapM sub)
    | "cast" =>
      onlyFields "`cast`" v ["expr", "ty"]
      return .cast (← sub (← field v "expr")) (← strField v "ty")
    | "castNumeric" =>
      onlyFields "`castNumeric`" v ["expr", "precision", "scale"]
      return .castNumeric (← sub (← field v "expr")) (← natField v "precision") (← natField v "scale")
    | "padBpchar" =>
      onlyFields "`padBpchar`" v ["expr", "len"]
      return .padBpchar (← sub (← field v "expr")) (← natField v "len")
    | "nullIf" =>
      onlyFields "`nullIf`" v ["left", "right"]
      return .nullIf (← sub (← field v "left")) (← sub (← field v "right"))
    | "simpleCase" =>
      onlyFields "`simpleCase`" v ["operand", "whens", "elseResult"]
      let rawWhens ← elems (← field v "whens")
      let whens ← rawWhens.mapM fun w => do
        match ← elems w with
        | [c, t] => pure (← sub c, ← sub t)
        | _ => throw "`simpleCase` when entry expects a 2-element array"
      return .simpleCase (← sub (← field v "operand")) whens (← sub (← field v "elseResult"))
    | "inList" =>
      onlyFields "`inList`" v ["expr", "list"]
      return .inList (← sub (← field v "expr")) (← (← elems (← field v "list")).mapM sub)
    | "not" => return .not (← sub v)
    | "isNull" => return .isNull (← sub v)
    | "scalar" =>
      onlyFields "`scalar`" v ["mode", "plan"]
      return .scalar (← scalarMode (← strField v "mode")) (← plan fuel (← field v "plan"))
    | "quant" =>
      onlyFields "`quant`" v ["quant", "plan", "pred"]
      return .quant (← quant (← strField v "quant")) (← plan fuel (← field v "plan"))
        (← sub (← field v "pred"))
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
      onlyFields "`values`" v ["arity", "rows"]
      let rows ← (← elems (← field v "rows")).mapM fun r => do (← elems r).mapM e
      return .values (← natField v "arity") rows
    | "filter" =>
      onlyFields "`filter`" v ["input", "pred"]
      return .filter (← sub (← field v "input")) (← e (← field v "pred"))
    | "project" =>
      onlyFields "`project`" v ["input", "exprs"]
      return .project (← sub (← field v "input")) (← (← elems (← field v "exprs")).mapM e)
    | "distinct" => return .distinct (← sub v)
    | "join" =>
      onlyFields "`join`" v ["kind", "left", "right", "on"]
      return .join (← joinKind (← strField v "kind")) (← sub (← field v "left"))
        (← sub (← field v "right")) (← e (← field v "on"))
    | "depJoin" =>
      onlyFields "`depJoin`" v ["kind", "left", "right", "on"]
      return .depJoin (← depKind (← strField v "kind")) (← sub (← field v "left"))
        (← sub (← field v "right")) (← e (← field v "on"))
    | "setOp" =>
      onlyFields "`setOp`" v ["op", "all", "left", "right"]
      return .setOp (← setOp (← strField v "op")) (← boolField v "all") (← sub (← field v "left"))
        (← sub (← field v "right"))
    | "limit" =>
      onlyFields "`limit`" v ["input", "order", "fetch", "offset"]
      let fetch ← match ← field v "fetch" with
        | .null => pure none
        | n => some <$> n.getNat?
      return .limit (← sub (← field v "input"))
        (← (← elems (← field v "order")).mapM sortKey)
        fetch (← natField v "offset")
    | "aggregate" =>
      onlyFields "`aggregate`" v ["input", "group", "calls"]
      let group ← match ← field v "group" with
        | .null => pure none
        | g => some <$> nats g
      let calls ← (← elems (← field v "calls")).mapM aggCall
      return .aggregate (← sub (← field v "input")) group calls
    | "window" =>
      onlyFields "`window`" v ["input", "calls"]
      let calls ← (← elems (← field v "calls")).mapM winCall
      return .window (← sub (← field v "input")) calls
    | "letRel" =>
      onlyFields "`letRel`" v ["bound", "body"]
      return .letRel (← sub (← field v "bound")) (← sub (← field v "body"))
    | "letRec" =>
      onlyFields "`letRec`" v ["all", "base", "step", "body"]
      return .letRec (← boolField v "all") (← sub (← field v "base"))
        (← sub (← field v "step")) (← sub (← field v "body"))
    | "relRef" =>
      onlyFields "`relRef`" v ["depth"]
      return .relRef (← natField v "depth")
    | _ => throw s!"unknown plan `{k}`"

end

/-- Decode a query; `fuel` bounds the nesting depth of its plan. -/
def query (fuel : Nat) (j : Json) : M RawQuery := do
  onlyFields "a query" j ["params", "plan", "order", "fetch", "offset", "width"]
  let params ← match j.getObjVal? "params" with
    | .ok v => (← elems v).mapM (·.getStr?)
    | .error _ => pure []
  let fetch ← match ← field j "fetch" with
    | .null => pure none
    | n => some <$> n.getNat?
  return { params, plan := ← plan fuel (← field j "plan"),
           order := ← (← elems (← field j "order")).mapM sortKey,
           fetch, offset := ← natField j "offset", width := ← natField j "width" }

end Decode

end Sqlemma.Runner
