module

public import Sqlemma.Core.Dialect

/-!
# The `Postgres` dialect

PostgreSQL as parsed by the `sqlparser` crate's `PostgreSqlDialect` (`SPEC.md` §5).
Core (M1) has 64-bit integers (`bigint`/`int8`), text (`C` collation) and Booleans.

Behaviour comes from PostgreSQL's own specification and ISO/IEC 9075-2
(SQL/Foundation), validated against the PostgreSQL-applicable records of the
conformance corpus (`testdata/sqllogictest`):

* **Integer arithmetic (`bigint`/`int8`):** exact results outside the 64-bit
  signed range raise an error (`numeric_value_out_of_range`, SQLSTATE 22003).
  Unary `+` is the identity on integers and never fails.
* **Integer division and remainder (`/`, `%`):** `/` truncates toward zero and
  `%` has the sign of the dividend (`int8div`, `int8mod`). A zero divisor raises
  an error (`division_by_zero`, SQLSTATE 22012) for both `/` and `%`.
  `INT64_MIN / -1` overflows and raises an error; `INT64_MIN % -1` is `0`.
* **Strictness:** all Core operators (arithmetic, comparisons, `||`) are strict:
  a `NULL` operand yields `NULL`.
* **Text (`C` collation):** strings compare lexicographically by Unicode scalar
  value (matching UTF-8 byte order in the `C`/`POSIX` collation). Grouping
  equality is value identity, so `keyIsId` and `eqIsKeyEq` hold in Core.
* **Booleans:** `FALSE` sorts before `TRUE`.
* **Default `NULL` ordering:** `NULL` sorts as larger than any non-null value
  (`NULLS LAST` for `ASC`, `NULLS FIRST` for `DESC`), set explicitly on every
  `SortKey` by the conformance front end.

Two known gaps from PostgreSQL (`SPEC.md` §5, §6.3):

* **`INTEGER` is evaluated as `int8` (deliberate simplification).** Core has one
  integer type, and the conformance front end gives it to `INTEGER`/`INT` columns
  and int4-range literals, which PostgreSQL types `int4` and checks against ±2³¹
  (`integer out of range`, SQLSTATE 22003; PostgreSQL manual §8.1.1, §4.1.2.6).
  Where PostgreSQL's int4 arithmetic overflows, `exec` returns the 64-bit result.
  The upgrade is an `int4` type in M2, which PostgreSQL's aggregates need as well
  (`sum(int4)` is `bigint`, `avg(int4)` is `numeric`).
* **Plan-time constant folding is not modelled.** PostgreSQL evaluates constant
  subexpressions when it plans a query (manual §4.2.14, §9.18.1), so it fails on
  `SELECT COALESCE(x, 1/0) FROM u` with no `NULL` in `x`, or on `SELECT 1/0 FROM e`
  with `e` empty, where `exec` returns rows; `exec` evaluates an expression only
  where `SPEC.md` §6.3 does.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

/-- The column types of `Postgres` in Core. -/
inductive Ty where
  | int
  | text
  | bool
  deriving DecidableEq, Repr

/-- Non-null values: 64-bit integers, strings and Booleans. -/
def Val : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool

instance valDecEq : (t : Ty) → DecidableEq (Val t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)

/-- Lexicographic comparison of strings by Unicode scalar value (`C` collation). -/
def cmpText : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: cs, d :: ds => (compare c.val d.val).then (cmpText cs ds)

/-- Ordering of non-null values: integers numerically, text by code point (`C`
collation), `FALSE` before `TRUE`. -/
def cmp : (t : Ty) → Val t → Val t → Ordering
  | .int, x, y => compare (Int64.toInt x) (Int64.toInt y)
  | .text, x, y => cmpText (String.toList x) (String.toList y)
  | .bool, x, y => compare (α := Bool) x y

/-- The scalar functions of `Postgres` in Core. -/
inductive Op : List Ty → Ty → Type where
  /-- Unary plus on integers. -/
  | pos : Op [.int] .int
  /-- Unary minus. -/
  | neg : Op [.int] .int
  /-- `+` on integers. -/
  | add : Op [.int, .int] .int
  /-- `-` on integers. -/
  | sub : Op [.int, .int] .int
  /-- `*` on integers. -/
  | mul : Op [.int, .int] .int
  /-- `/` on integers. -/
  | div : Op [.int, .int] .int
  /-- `%` on integers. -/
  | mod : Op [.int, .int] .int
  /-- `<` at any type. -/
  | lt (t : Ty) : Op [t, t] .bool
  /-- `<=` at any type. -/
  | le (t : Ty) : Op [t, t] .bool
  /-- `>` at any type. -/
  | gt (t : Ty) : Op [t, t] .bool
  /-- `>=` at any type. -/
  | ge (t : Ty) : Op [t, t] .bool
  /-- `<>` at any type. -/
  | ne (t : Ty) : Op [t, t] .bool
  /-- `||` on text. -/
  | concat : Op [.text, .text] .text

/-- An integer result, or an error if it is outside the 64-bit range. -/
def checked (r : Int) : Except Unit (Option Int64) :=
  if Int64.minValue.toInt ≤ r ∧ r ≤ Int64.maxValue.toInt then .ok (some (Int64.ofInt r))
  else .error ()

/-- Integer division: an error on a zero divisor, else the truncated quotient
(`int8div`). -/
def divInt (x y : Int64) : Except Unit (Option Int64) :=
  if y.toInt = 0 then .error () else checked (x.toInt.tdiv y.toInt)

/-- Integer remainder: an error on a zero divisor, else the remainder of
truncated division, which has the sign of the dividend (`int8mod`). -/
def modInt (x y : Int64) : Except Unit (Option Int64) :=
  if y.toInt = 0 then .error () else checked (x.toInt.tmod y.toInt)

/-- The row type of `evalOp`'s arguments. -/
abbrev Args (ts : List Ty) := HList (fun t => Option (Val t)) ts

/-- Apply a strict binary function: `NULL` if either argument is `NULL`. -/
def strict2 {a b r : Ty} (f : Val a → Val b → Except Unit (Option (Val r))) :
    Args [a, b] → Except Unit (Option (Val r))
  | .cons (some x) (.cons (some y) .nil) => f x y
  | _ => .ok none

/-- A strict binary integer function. -/
def int2 (f : Int64 → Int64 → Except Unit (Option Int64)) :
    Args [.int, .int] → Except Unit (Option (Val .int)) :=
  strict2 (a := .int) (b := .int) (r := .int) f

/-- A comparison: `TRUE` when `cmp` returns one of the accepted orderings. -/
def compareBy (t : Ty) (accept : Ordering → Bool) : Args [t, t] → Except Unit (Option Bool) :=
  strict2 (r := .bool) fun x y => .ok (some (accept (cmp t x y)))

/-- The meaning of each function. -/
def evalOp {args : List Ty} {ret : Ty} (_ : Unit) : Op args ret → Args args →
    Except Unit (Option (Val ret))
  | .pos, .cons x .nil => .ok x
  | .neg, .cons (some x) .nil => checked (-x.toInt)
  | .neg, .cons none .nil => .ok none
  | .add, xs => int2 (fun x y => checked (x.toInt + y.toInt)) xs
  | .sub, xs => int2 (fun x y => checked (x.toInt - y.toInt)) xs
  | .mul, xs => int2 (fun x y => checked (x.toInt * y.toInt)) xs
  | .div, xs => int2 divInt xs
  | .mod, xs => int2 modInt xs
  | .lt t, xs => compareBy t (· == .lt) xs
  | .le t, xs => compareBy t (· != .gt) xs
  | .gt t, xs => compareBy t (· == .gt) xs
  | .ge t, xs => compareBy t (· != .lt) xs
  | .ne t, xs => compareBy t (· != .eq) xs
  | .concat, xs =>
    strict2 (a := .text) (b := .text) (r := .text) (fun (x y : String) => .ok (some (x ++ y))) xs

/-- Every Core `Postgres` function is strict. -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Unary plus, comparisons and concatenation never fail; other arithmetic can
overflow or divide by zero. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .neg | .add | .sub | .mul | .div | .mod => false
  | .pos | .lt _ | .le _ | .gt _ | .ge _ | .ne _ | .concat => true

end Postgres

/-- The `Postgres` dialect. Grouping keys are the values themselves in Core
(`C` collation), and `=` is identity, which `<>` agrees with because `cmp` is
`.eq` exactly on equal values. -/
def Postgres : Dialect where
  Ty := Postgres.Ty
  tyDecEq := inferInstance
  boolTy := .bool
  Val := Postgres.Val
  valDecEq := Postgres.valDecEq
  ofBool b := b
  toBool b := b
  GKey := Postgres.Val
  keyDecEq := Postgres.valDecEq
  gkey _ v := v
  cmp := Postgres.cmp
  evalEq _ x y := .ok (some (decide (x = y)))
  eqIsKeyEq _ := true
  keyIsId _ := true
  Env := Unit
  Op := Postgres.Op
  evalOp := Postgres.evalOp
  opStrict := Postgres.opStrict
  opErrorFree := Postgres.opErrorFree

end Sqlemma
