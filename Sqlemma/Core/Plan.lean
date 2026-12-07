module

public import Sqlemma.Core.Ctx

/-!
# The IR

Plans and expressions are indexed by their context and their output schema or
type, so ill-scoped and ill-typed plans cannot be written (`SPEC.md` §4).

This module holds the Core (M1) subset of the target IR of `SPEC.md` §4.2. Later
stages add constructors and enumeration members; they never change the shape of
the ones here. `Expr`, `Exprs`, `Plan` and `Rows` are one mutual block already,
because subquery expressions (M3) contain plans.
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
the semi/anti/mark/single kinds of `SPEC.md` §4.2 arrive with M3. -/
inductive JoinKind where
  | inner
  | left
  | full
  deriving DecidableEq, Repr

/-- The output schema of a join of kind `k` with inputs of schemas `a` and `b`.
Defined as `abbrev` so nested joins reduce `JoinKind.out` at `implicit`
transparency during rewriting and proof automation. -/
abbrev JoinKind.out (k : JoinKind) (D : Dialect) (a b : Schema D) : Schema D :=
  match k with
  | .inner | .left | .full => a ++ b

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

/-- A query: a closed plan, an ordering, a window, and the columns returned.
`full` is the schema the ordering sees; `output` selects the result columns after
sorting, so a query can order by a column it does not return. -/
structure Query (D : Dialect) (out : Schema D) where
  full : Schema D
  plan : Plan D [] full
  order : List (SortKey full)
  fetch : Option Nat
  offset : Nat
  output : Cols full out

end Sqlemma
