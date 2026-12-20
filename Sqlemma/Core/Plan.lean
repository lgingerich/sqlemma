module

public import Sqlemma.Core.Ctx

/-!
# The IR

Plans and expressions are indexed by their context and their output schema or
type, so ill-scoped and ill-typed plans cannot be written (`SPEC.md` §4).

This module holds the target IR of `SPEC.md` §4.2 as far as the current stage
has built it (M3.2: every constructor). Stages add constructors and enumeration
members; they never change the shape of the ones here. `Expr`, `Exprs`, `Plan`
and `Rows` are one mutual block, because subquery expressions contain plans.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- A base table: a name and a schema. -/
structure Table (D : Dialect) where
  name : String
  schema : Schema D

instance : DecidableEq (Table D) := fun a b =>
  if h₁ : a.name = b.name then
    if h₂ : a.schema = b.schema then
      isTrue (by cases a; cases b; simp only at h₁ h₂; subst h₁; subst h₂; rfl)
    else isFalse fun h => h₂ (by cases h; rfl)
  else isFalse fun h => h₁ (by cases h; rfl)

/-- A database for evaluation: a list of rows for each table, read as a bag. -/
structure DB (D : Dialect) where
  rows : (t : Table D) → List (Row D t.schema)

/-- The kind of a join. Core (M1) has `inner`; M2 adds `left` and `full`
(`RIGHT OUTER JOIN` is desugared as `left` with swapped inputs under `project`);
M3.2 adds the kinds decorrelation produces (`SPEC.md` §4.2, §6.4): `semi` and
`anti` keep the left rows with some / no matching right row, `antiNA` (`NOT IN`)
those whose condition is `FALSE` on every right row, `mark` and `mark2` every left
row with a flag, and `single` is `left` that fails on a second match. -/
inductive JoinKind where
  | inner
  | left
  | full
  | semi
  | anti
  | antiNA
  | mark
  | mark2
  | single
  deriving DecidableEq, Repr

/-- The output schema of a join of kind `k` with inputs of schemas `a` and `b`:
both inputs' columns, only the left's, or the left's and a Boolean flag.
Defined as `abbrev` so nested joins reduce `JoinKind.out` at `implicit`
transparency during rewriting and proof automation. -/
abbrev JoinKind.out (k : JoinKind) (D : Dialect) (a b : Schema D) : Schema D :=
  match k with
  | .inner | .left | .full | .single => a ++ b
  | .semi | .anti | .antiNA => a
  | .mark | .mark2 => a ++ [D.boolTy]

/-- The kind of a dependent join (`SPEC.md` §4.2): every `JoinKind` but `full`,
whose unmatched right rows would have no left row to be computed for. -/
inductive DepKind where
  | inner
  | left
  | semi
  | anti
  | antiNA
  | mark
  | mark2
  | single
  deriving DecidableEq, Repr

/-- The join kind a dependent join kind stands for. An `abbrev`, as `JoinKind.out`
is, so that `k.toJoin.out` reduces on a known `k`. -/
abbrev DepKind.toJoin : DepKind → JoinKind
  | .inner => .inner
  | .left => .left
  | .semi => .semi
  | .anti => .anti
  | .antiNA => .antiNA
  | .mark => .mark
  | .mark2 => .mark2
  | .single => .single

/-- A set operation (`SPEC.md` §4.2). -/
inductive SetOp where
  | union
  | intersect
  | except
  deriving DecidableEq, Repr

/-- A sort key: a column, its direction, and where its `NULL`s go. `nullsFirst` is
explicit, so no default `NULL` ordering is assumed (`SPEC.md` §5.2). -/
structure SortKey {D : Dialect} (s : Schema D) where
  ty : D.Ty
  col : Col s ty
  desc : Bool
  nullsFirst : Bool

/-- Compare two possibly-`NULL` values for one sort key. -/
def SortKey.cmpVal {s : Schema D} (k : SortKey s) :
    Option (D.Val k.ty) → Option (D.Val k.ty) → Ordering
  | none, none => .eq
  | none, some _ => if k.nullsFirst then .lt else .gt
  | some _, none => if k.nullsFirst then .gt else .lt
  | some x, some y => if k.desc then D.cmp k.ty y x else D.cmp k.ty x y

/-- Compare two rows by a list of sort keys, the first key first. -/
def cmpRows {s : Schema D} : List (SortKey s) → Row D s → Row D s → Ordering
  | [], _, _ => .eq
  | k :: ks, x, y => (k.cmpVal (x.get k.col) (y.get k.col)).then (cmpRows ks x y)

/-- Drop `offset` elements and keep at most `fetch` elements of a list. -/
def sliceRows {α : Type} (offset : Nat) (fetch : Option Nat) (xs : List α) : List α :=
  let window := xs.drop offset
  match fetch with
  | none => window
  | some n => window.take n

/-- Assemble the output rows of a `LEFT` (`includeRight = false`) or `FULL`
(`includeRight = true`) outer join from row lists `ls`, `rs` and the Boolean
match matrix `grid` (one row per element of `ls`, one entry per element of
`rs`). Shared between `exec` and `eval`. -/
def outerJoinRows {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (rs : List (Row D b)) (grid : List (List Bool)) :
    List (Row D (a ++ b)) :=
  let matched := (ls.zip grid).flatMap fun (x, row) =>
    (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none
  let unmatchedL := (ls.zip grid).filterMap fun (x, row) =>
    if row.any id then none else some (Row.append x (Row.nulls b))
  let unmatchedR :=
    if includeRight then
      let matchedR := grid.foldl (List.zipWith (· || ·)) (rs.map fun _ => false)
      (rs.zip matchedR).filterMap fun (y, m) =>
        if m then none else some (Row.append (Row.nulls a) y)
    else []
  matched ++ unmatchedL ++ unmatchedR

/-- What a scalar subquery returns when it has more than one row (`SPEC.md` §4.2,
§5.2): an error (`errorOnMany`, ISO SQL and PostgreSQL), or any one of the rows
(`anyRow`). -/
inductive ScalarMode where
  | errorOnMany
  | anyRow
  deriving DecidableEq, Repr

/-- The quantifier of a quantified subquery predicate (`SPEC.md` §4.2): `any` is
Kleene `OR` over the subquery's rows, `all` Kleene `AND`. -/
inductive Quant where
  | any
  | all
  deriving DecidableEq, Repr

/-- The truth value of `quant k q e` given the truth values `ts` of `e` on the rows
of `q` (`SPEC.md` §6.4): for `any`, the Kleene `OR` of `ts`, which is `FALSE` when
`ts` is empty; for `all`, the Kleene `AND`, which is `TRUE` when `ts` is empty.
Shared by `exec` and `eval`. -/
def Quant.truth : Quant → List (Option Bool) → Option Bool
  | .any, ts => ts.foldr kleeneOr (some false)
  | .all, ts => ts.foldr kleeneAnd (some true)

/-- The rows a join of kind `k` outputs for one left row `x`, given each right row
`y` paired with the truth value of the join condition on `x ++ y` (`SPEC.md` §6.4,
§12 "Per-left-row join semantics"):

* `inner`: `x ++ y` for every pair whose condition is `TRUE`;
* `left`: the same, or `x` padded with `NULL`s when no pair is `TRUE`;
* `semi`: `x` once if some pair is `TRUE`, else nothing;
* `anti`: `x` once if no pair is `TRUE`, else nothing;
* `antiNA`: `x` once if every pair is `FALSE` (so also when there is no right
  row), else nothing;
* `mark`: `x` with a flag that is `TRUE` if some pair is `TRUE`, else `NULL` if
  some pair is `NULL`, else `FALSE`: the Kleene `OR` of the truth values, as
  `quant any` combines them;
* `mark2`: `x` with a flag that is `TRUE` if some pair is `TRUE`, else `FALSE`;
* `single`: `x` padded with `NULL`s when no pair is `TRUE`, `x ++ y` when one is,
  and an error when more than one is.

The output depends on the pairs only as a bag. Shared by `exec` and `eval`. -/
def DepKind.joinRows {a b : Schema D} : (k : DepKind) → Row D a → List (Row D b × Option Bool) →
    Except Unit (List (Row D (k.toJoin.out D a b)))
  | .inner, x, ms => pure ((ms.filter (·.2 == some true)).map fun m => Row.append x m.1)
  | .left, x, ms =>
    match ms.filter (·.2 == some true) with
    | [] => pure [Row.append x (Row.nulls b)]
    | hits => pure (hits.map fun m => Row.append x m.1)
  | .semi, x, ms => pure (if ms.any (·.2 == some true) then [x] else [])
  | .anti, x, ms => pure (if ms.any (·.2 == some true) then [] else [x])
  | .antiNA, x, ms => pure (if ms.all (·.2 == some false) then [x] else [])
  | .mark, x, ms => pure [Row.append x (.cons (ofTruth (Quant.truth .any (ms.map (·.2)))) .nil)]
  | .mark2, x, ms => pure [Row.append x (.cons (ofTruth (some (ms.any (·.2 == some true)))) .nil)]
  | .single, x, ms =>
    match ms.filter (·.2 == some true) with
    | [] => pure [Row.append x (Row.nulls b)]
    | [m] => pure [Row.append x m.1]
    | _ :: _ :: _ => throw ()

/-- The value of a scalar subquery whose rows are `rows` (`SPEC.md` §6.4): `NULL`
for no row, the row's value for one, and for more an error (`errorOnMany`) or the
first row's value (`anyRow`). `eval` applies it to every list presentation of the
subquery's bag, so under `anyRow` every row's value is an outcome. Shared by `exec`
and `eval`. -/
def ScalarMode.ofRows {t : D.Ty} : ScalarMode → List (Row D [t]) → Except Unit (Option (D.Val t))
  | _, [] => pure none
  | _, [.cons v .nil] => pure v
  | .errorOnMany, _ :: _ :: _ => throw ()
  | .anyRow, .cons v .nil :: _ :: _ => pure v

/-- Grouping specification of an aggregate plan (`SPEC.md` §4.2).
* `scalar`: no grouping keys; always emits one output row (even on empty input).
* `keys cols`: group by `cols`; emits one output row per non-empty key class. -/
inductive Group {D : Dialect} (s : Schema D) : Schema D → Type where
  | scalar : Group s []
  | keys {ks : Schema D} : Cols s ks → Group s ks

/-- One aggregate call over input rows of schema `s`, returning type `r` (`SPEC.md` §4.2). -/
structure AggCall (D : Dialect) (s : Schema D) (r : D.Ty) where
  args : Schema D
  op : D.AggOp args r
  argCols : Cols s args
  distinct : Bool
  filter : Option (Col s D.boolTy)
  order : List (SortKey s)

/-- An explicit list of aggregate calls over schema `s`, indexed by their result schema. -/
inductive AggCalls (D : Dialect) (s : Schema D) : Schema D → Type where
  | nil : AggCalls D s []
  | cons {r : D.Ty} {rs : Schema D} : AggCall D s r → AggCalls D s rs → AggCalls D s (r :: rs)

/-- One endpoint of a `ROWS` window frame (`SPEC.md` §4.2). -/
inductive FrameBound where
  | unboundedPreceding
  | preceding (n : Nat)
  | currentRow
  | following (n : Nat)
  | unboundedFollowing
  deriving DecidableEq, Repr

/-- One endpoint of a `RANGE` window frame (`SPEC.md` §4.2). Value-offset `RANGE`
bounds (`<expr> PRECEDING`/`FOLLOWING`) are not yet modeled, so they are
unrepresentable here rather than silently treated as peer-group boundaries. -/
inductive RangeBound where
  | unboundedPreceding
  | currentRow
  | unboundedFollowing
  deriving DecidableEq, Repr

/-- A window frame specification (`SPEC.md` §4.2): either row-offset (`rows`)
or peer-group (`range`) framing with mode-appropriate bounds. -/
inductive WinFrame where
  | rows (startBound endBound : FrameBound)
  | range (startBound endBound : RangeBound)
  deriving DecidableEq, Repr

/-- A window function applied to columns of schema `s`, returning type `ret`
(`SPEC.md` §4.2): ranking functions (`rowNumber`, `rank`, `denseRank`) or an
aggregate evaluated over each row's window frame. -/
inductive WinFn (D : Dialect) (s : Schema D) : D.Ty → Type where
  | rowNumber : WinFn D s D.rankTy
  | rank : WinFn D s D.rankTy
  | denseRank : WinFn D s D.rankTy
  | agg {args : List D.Ty} {ret : D.Ty} (op : D.AggOp args ret)
      (argCols : Cols s args) (filter : Option (Col s D.boolTy)) : WinFn D s ret

/-- One window call over input rows of schema `s`, returning type `ret`
(`SPEC.md` §4.2). -/
structure WinCall (D : Dialect) (s : Schema D) (ret : D.Ty) where
  fn : WinFn D s ret
  partSchema : Schema D
  partitionBy : Cols s partSchema
  orderBy : List (SortKey s)
  frame : WinFrame

/-- An explicit list of window calls over schema `s`, indexed by their result schema. -/
inductive WinCalls (D : Dialect) (s : Schema D) : Schema D → Type where
  | nil : WinCalls D s []
  | cons {t : D.Ty} {ts : Schema D} : WinCall D s t → WinCalls D s ts → WinCalls D s (t :: ts)

/-- Tag each element of a list with its 0-based position. -/
def enumRowsAux {α : Type} (i : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (i, x) :: enumRowsAux (i + 1) xs

/-- Tag each row of a list with its 0-based position, so multiple window calls
with different partitions and orderings re-attach to the same input row. -/
def enumRows {α : Type} (xs : List α) : List (Nat × α) := enumRowsAux 0 xs

/-- Helper for `groupPeerRuns`: accumulate a contiguous peer run whose first
row is `cur`. -/
def groupPeerRunsAux {s : Schema D} (keys : List (SortKey s))
    (cur : Row D s) (acc : List (Nat × Row D s)) :
    List (Nat × Row D s) → List (List (Nat × Row D s))
  | [] => [acc.reverse]
  | x :: xs =>
    if cmpRows keys cur x.2 == .eq then
      groupPeerRunsAux keys cur (x :: acc) xs
    else
      acc.reverse :: groupPeerRunsAux keys x.2 [x] xs

/-- Split a sorted list of indexed rows into contiguous peer runs (adjacent rows
with `cmpRows keys a.2 b.2 == .eq`). -/
def groupPeerRuns {s : Schema D} (keys : List (SortKey s)) :
    List (Nat × Row D s) → List (List (Nat × Row D s))
  | [] => []
  | x :: xs => groupPeerRunsAux keys x.2 [x] xs

/-- Compute the half-open frame slice `[lo, hiEnd)` for row `i` within a
partition of length `n` whose current peer group occupies `[peerStart, peerEnd)`. -/
def winFrameRange (frame : WinFrame) (n i peerStart peerEnd : Nat) : Nat × Nat :=
  match frame with
  | .rows startBound endBound =>
    let lo := match startBound with
      | .unboundedPreceding => 0
      | .preceding k => i - k
      | .currentRow => i
      | .following k => i + k
      | .unboundedFollowing => n
    let hiEnd := match endBound with
      | .unboundedPreceding => 0
      | .preceding k => if k ≤ i then i + 1 - k else 0
      | .currentRow => i + 1
      | .following k => min n (i + 1 + k)
      | .unboundedFollowing => n
    (lo, hiEnd)
  | .range startBound endBound =>
    let lo := match startBound with
      | .unboundedPreceding => 0
      | .currentRow => peerStart
      | .unboundedFollowing => n
    let hiEnd := match endBound with
      | .unboundedPreceding => 0
      | .currentRow => peerEnd
      | .unboundedFollowing => n
    (lo, hiEnd)

/-- Evaluate a single window function for one row at `offset` within a sorted
partition `part` whose current peer group occupies `[peerStart, peerEnd)` and
has 0-based peer-group index `groupIdx`. -/
def evalWinFn (env : D.Env) {s : Schema D} (frame : WinFrame)
    (part : List (Nat × Row D s)) (peerStart peerEnd groupIdx offset : Nat) :
    {ret : D.Ty} → WinFn D s ret → Except Unit (Option (D.Val ret))
  | _, .rowNumber => pure (some (D.ofRank (offset + 1)))
  | _, .rank => pure (some (D.ofRank (peerStart + 1)))
  | _, .denseRank => pure (some (D.ofRank (groupIdx + 1)))
  | _, .agg op argCols flt =>
    let (lo, hiEnd) := winFrameRange frame part.length offset peerStart peerEnd
    let frameRows := ((part.drop lo).take (hiEnd - lo)).map Prod.snd
    let filt := match flt with
      | none => frameRows
      | some c => frameRows.filter fun r => truthOf (r.get c) == some true
    D.evalAgg env op (filt.map fun r => r.select argCols)

/-- Evaluate one window call on a single sorted partition, returning `(rowIdx, val)`
for each row in `part`. Shared by `exec` and `eval`. -/
def evalWinPartition (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    Except Unit (List (Nat × Option (D.Val ret))) :=
  let runs := groupPeerRuns call.orderBy part
  let rec evalRun (peerStart peerEnd groupIdx offset : Nat) :
      List (Nat × Row D s) → Except Unit (List (Nat × Option (D.Val ret)))
    | [] => pure []
    | (idx, _) :: rest => do
      let v ← evalWinFn env call.frame part peerStart peerEnd groupIdx offset call.fn
      let tail ← evalRun peerStart peerEnd groupIdx (offset + 1) rest
      pure ((idx, v) :: tail)
  let rec evalRuns (startIdx groupIdx : Nat) :
      List (List (Nat × Row D s)) → Except Unit (List (Nat × Option (D.Val ret)))
    | [] => pure []
    | run :: rest => do
      let peerEnd := startIdx + run.length
      let head ← evalRun startIdx peerEnd groupIdx startIdx run
      let tail ← evalRuns peerEnd (groupIdx + 1) rest
      pure (head ++ tail)
  evalRuns 0 0 runs

/-- Align computed `(rowIdx, val)` pairs back to the order of `indexed`. -/
def attachWinCol {s : Schema D} {ret : D.Ty}
    (indexed : List (Nat × Row D s)) (vals : List (Nat × Option (D.Val ret))) :
    List (Option (D.Val ret)) :=
  indexed.map fun (idx, _) => (vals.find? (·.1 == idx)).elim none Prod.snd

/-- An uninterpreted pure (side-effect-free), terminating scalar operator / UDF
(`SPEC.md` §4.2, §6.1). `args` and `ret` fix its type signature; `name` and
`payload` identify it (opaque to the core); the Boolean flags declare semantic
properties that every `Model` must respect (`Model.interpOp_errorFree`,
`Model.interpOp_strict`, `Model.interpOp_deterministic`, and unconditionally
`Model.interpOp_terminates`). Stateful or side-effectful functions (e.g.
`nextval`, `setval`, volatile UDFs with external effects) violate the pure
model even at `Guarantee.equiv` (which commutes and reorders operands) and must
be excluded from `sqlemma`. -/
structure OpaqueOp (D : Dialect) (args : Schema D) (ret : D.Ty) where
  name          : String
  payload       : String := ""
  errorFree     : Bool   := false
  strict        : Bool   := false
  deterministic : Bool   := false
  deriving DecidableEq, Repr

/-- An uninterpreted pure (side-effect-free), terminating relational operator
(`SPEC.md` §4.2, §6.1). `ins` and `out` fix its input and output schemas; `name`
and `payload` identify it (opaque to the core); the Boolean flags declare
semantic properties that every `Model` must respect (`Model.interpPlan_errorFree`,
`Model.interpPlan_deterministic`, and unconditionally `Model.interpPlan_terminates`).
Stateful or side-effectful operators (such as DML) violate the pure model even
at `Guarantee.equiv` (which commutes and reorders plans) and must be excluded
from `sqlemma`. -/
structure OpaquePlan (D : Dialect) (ins : List (Schema D)) (out : Schema D) where
  name          : String
  payload       : String := ""
  errorFree     : Bool   := false
  deterministic : Bool   := false
  deriving DecidableEq, Repr

mutual

/-- Scalar expressions of type `t` in context `Γ`. -/
inductive Expr (D : Dialect) : Ctx D → D.Ty → Type where
  /-- A column of an enclosing row frame. -/
  | var {Γ : Ctx D} {t : D.Ty} : Var Γ t → Expr D Γ t
  /-- A constant; `none` is `NULL`. -/
  | lit {Γ : Ctx D} {t : D.Ty} : Option (D.Val t) → Expr D Γ t
  /-- A dialect function applied to arguments. -/
  | call {Γ : Ctx D} {ts : Schema D} {t : D.Ty} : D.Op ts t → Exprs D Γ ts → Expr D Γ t
  /-- Kleene `AND`; both operands are evaluated. -/
  | and {Γ : Ctx D} : Expr D Γ D.boolTy → Expr D Γ D.boolTy → Expr D Γ D.boolTy
  /-- Kleene `OR`; both operands are evaluated. -/
  | or {Γ : Ctx D} : Expr D Γ D.boolTy → Expr D Γ D.boolTy → Expr D Γ D.boolTy
  /-- Kleene `NOT`. -/
  | not {Γ : Ctx D} : Expr D Γ D.boolTy → Expr D Γ D.boolTy
  /-- `CASE WHEN c THEN a ELSE b END`: only the chosen branch is evaluated. -/
  | ite {Γ : Ctx D} {t : D.Ty} : Expr D Γ D.boolTy → Expr D Γ t → Expr D Γ t → Expr D Γ t
  /-- `COALESCE(a, b)`: `b` is evaluated only when `a` is `NULL`. -/
  | coalesce {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Expr D Γ t → Expr D Γ t
  /-- `e IS NULL`. -/
  | isNull {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Expr D Γ D.boolTy
  /-- SQL `=`. -/
  | eq {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Expr D Γ t → Expr D Γ D.boolTy
  /-- `a IS NOT DISTINCT FROM b`: grouping equality. -/
  | notDistinct {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Expr D Γ t → Expr D Γ D.boolTy
  /-- A scalar subquery: the value of the one column of the plan's one row. -/
  | scalar {Γ : Ctx D} {t : D.Ty} : ScalarMode → Plan D Γ [t] → Expr D Γ t
  /-- A quantified subquery predicate: the predicate, over the subquery's row
  and the enclosing context, combined over every row by the quantifier. -/
  | quant {Γ : Ctx D} {s : Schema D} :
      Quant → Plan D Γ s → Expr D (.row s :: Γ) D.boolTy → Expr D Γ D.boolTy
  /-- An uninterpreted scalar operator / UDF applied to arguments (`SPEC.md` §4.2). -/
  | opaqueOp {Γ : Ctx D} {ts : Schema D} {t : D.Ty} :
      OpaqueOp D ts t → Exprs D Γ ts → Expr D Γ t

/-- A list of expressions with types `ts`. -/
inductive Exprs (D : Dialect) : Ctx D → Schema D → Type where
  | nil {Γ : Ctx D} : Exprs D Γ []
  | cons {Γ : Ctx D} {t : D.Ty} {ts : Schema D} : Expr D Γ t → Exprs D Γ ts → Exprs D Γ (t :: ts)

/-- Relational plans with output schema `s` in context `Γ`. -/
inductive Plan (D : Dialect) : Ctx D → Schema D → Type where
  /-- The rows of a base table. -/
  | scan {Γ : Ctx D} (t : Table D) : Plan D Γ t.schema
  /-- A literal list of rows (`VALUES`). -/
  | values {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Plan D Γ s
  /-- The rows of the input on which the predicate is `TRUE`. -/
  | filter {Γ : Ctx D} {s : Schema D} : Plan D Γ s → Expr D (.row s :: Γ) D.boolTy → Plan D Γ s
  /-- One output row per input row, computed by the expressions. -/
  | project {Γ : Ctx D} {s s' : Schema D} : Plan D Γ s → Exprs D (.row s :: Γ) s' → Plan D Γ s'
  /-- One member of each key class of the input. -/
  | distinct {Γ : Ctx D} {s : Schema D} : Plan D Γ s → Plan D Γ s
  /-- A join of kind `k` on a condition over the concatenated row. -/
  | join {Γ : Ctx D} {a b : Schema D} (k : JoinKind) : Plan D Γ a → Plan D Γ b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.out D a b)
  /-- A set operation; `all` keeps duplicates. -/
  | setOp {Γ : Ctx D} {s : Schema D} : SetOp → (all : Bool) → Plan D Γ s → Plan D Γ s → Plan D Γ s
  /-- An inner ordering and row window (`ORDER BY` / `LIMIT` / `OFFSET`). -/
  | limit {Γ : Ctx D} {s : Schema D} :
      Plan D Γ s → List (SortKey s) → Option Nat → Nat → Plan D Γ s
  /-- Grouping and aggregation (`SPEC.md` §4.2). -/
  | aggregate {Γ : Ctx D} {s ks as : Schema D} :
      Plan D Γ s → Group s ks → AggCalls D s as → Plan D Γ (ks ++ as)
  /-- Window functions: evaluate each window call over the input bag and append
  the resulting columns to each input row (`SPEC.md` §4.2). -/
  | window {Γ : Ctx D} {s ws : Schema D} :
      Plan D Γ s → WinCalls D s ws → Plan D Γ (s ++ ws)
  /-- A dependent join of kind `k`: the right side is evaluated once per left row,
  in a context whose innermost frame is that row. -/
  | depJoin {Γ : Ctx D} {a b : Schema D} (k : DepKind) : Plan D Γ a → Plan D (.row a :: Γ) b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.toJoin.out D a b)
  /-- Evaluate the first plan once and bind its rows to a relation variable for
  the second. -/
  | letRel {Γ : Ctx D} {a s : Schema D} : Plan D Γ a → Plan D (.rel a :: Γ) s → Plan D Γ s
  /-- A recursive CTE (`WITH RECURSIVE`): evaluate `base` (deduplicating when
  `all = false`), iterate `step` over the working table (bound to the innermost
  relation variable) until the working table is empty, and evaluate `body` with
  the accumulated result bound to that relation variable. -/
  | letRec {Γ : Ctx D} {a s : Schema D} (all : Bool) :
      Plan D Γ a → Plan D (.rel a :: Γ) a → Plan D (.rel a :: Γ) s → Plan D Γ s
  /-- The rows bound to a relation variable. -/
  | relRef {Γ : Ctx D} {s : Schema D} : RelVar Γ s → Plan D Γ s
  /-- An uninterpreted relational operator over a list of input plans (`SPEC.md` §4.2). -/
  | opaquePlan {Γ : Ctx D} {ins : List (Schema D)} {out : Schema D} :
      OpaquePlan D ins out → Plans D Γ ins → Plan D Γ out

/-- A list of relational plans with output schemas `ss` (`SPEC.md` §4.2, §4.3). -/
inductive Plans (D : Dialect) : Ctx D → List (Schema D) → Type where
  | nil {Γ : Ctx D} : Plans D Γ []
  | cons {Γ : Ctx D} {s : Schema D} {ss : List (Schema D)} :
      Plan D Γ s → Plans D Γ ss → Plans D Γ (s :: ss)

/-- The rows of a `values` plan. -/
inductive Rows (D : Dialect) : Ctx D → Schema D → Type where
  | nil {Γ : Ctx D} {s : Schema D} : Rows D Γ s
  | cons {Γ : Ctx D} {s : Schema D} : Exprs D Γ s → Rows D Γ s → Rows D Γ s

end

/-- The expression at a column of an expression list. -/
def Exprs.get {Γ : Ctx D} : {ts : Schema D} → {t : D.Ty} → Exprs D Γ ts → Col ts t → Expr D Γ t
  | _, _, .cons e _, .here => e
  | _, _, .cons _ es, .there c => es.get c

/-- The expressions of a list at a selection of its columns, in the selection's
order: a column selected twice gives its expression twice, and an unselected
column's expression is dropped. -/
def Exprs.select {Γ : Ctx D} {ts : Schema D} (es : Exprs D Γ ts) :
    {us : Schema D} → Cols ts us → Exprs D Γ us
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (es.get c) (es.select cs)

/-- A query: a plan parameterized by statement parameters `params` (bound in the
outermost row frame `[.row params]`, `SPEC.md` §4.1), an ordering, a window, and
the columns returned. `full` is the schema the ordering sees; `output` selects the
result columns after sorting, so a query can order by a column it does not return. -/
structure Query (D : Dialect) (params out : Schema D) where
  full : Schema D
  plan : Plan D [.row params] full
  order : List (SortKey full)
  fetch : Option Nat
  offset : Nat
  output : Cols full out

end Sqlemma
