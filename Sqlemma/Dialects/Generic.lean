import Sqlemma.Core.Dialect

/-!
# The `Generic` dialect

Portable SQL as parsed by the `sqlparser` crate's `GenericDialect` (`SPEC.md` §5).
Core (M1) has 64-bit integers, text and Booleans.

Behaviour comes first from the engine-independent records of the conformance
corpus and, where no record pins it, from the SQL standard. The conformance
harness does not exist yet (M1 step 2), so every behaviour below is currently
**unpinned**: it follows the cited standard rule (ISO/IEC 9075-2) and is
revisited once the corpus runs.

## Unpinned behaviours

Each cites the rule of ISO/IEC 9075-2 (SQL/Foundation) it follows, by subclause
name. Subclause numbers differ between editions, so none are given.

* Integer arithmetic whose exact result is outside the 64-bit range is an error:
  "data exception — numeric value out of range" (SQLSTATE 22003),
  <numeric value expression>, General Rules.
* Division by zero is an error: "data exception — division by zero"
  (SQLSTATE 22012), <numeric value expression>; likewise `MOD` with a zero
  divisor, <numeric value function>.
* Integer division truncates toward zero. The standard leaves the precision and
  scale of an exact quotient implementation-defined; `SPEC.md` §5 fixes
  truncation.
* The remainder has the sign of the dividend, as `MOD` in <numeric value
  function> specifies.
* Text compares by code point, both for `=` and for ordering; there is no
  collation. `SPEC.md` §5 fixes this.
* `FALSE` sorts before `TRUE` (<comparison predicate>, General Rules).
* Every function is strict: a `NULL` operand gives `NULL` (<numeric value
  expression>, <comparison predicate> and <string value expression>, General
  Rules).
* Grouping equality is identity at every type, so `keyIsId` and `eqIsKeyEq`
  hold.
-/

namespace Sqlemma.Generic

/-- The column types of `Generic` in Core. -/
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

/-- Lexicographic comparison of strings by code point. -/
def cmpText : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: cs, d :: ds => (compare c.val d.val).then (cmpText cs ds)

/-- Ordering of non-null values: integers numerically, text by code point,
`FALSE` before `TRUE`. -/
def cmp : (t : Ty) → Val t → Val t → Ordering
  | .int, x, y => compare (Int64.toInt x) (Int64.toInt y)
  | .text, x, y => cmpText (String.toList x) (String.toList y)
  | .bool, x, y => compare (α := Bool) x y

/-- The scalar functions of `Generic` in Core. -/
inductive Op : List Ty → Ty → Type where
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

/-- Integer division: an error on a zero divisor, else the truncated quotient. -/
def divInt (x y : Int64) : Except Unit (Option Int64) :=
  if y.toInt = 0 then .error () else checked (x.toInt.tdiv y.toInt)

/-- Integer remainder: an error on a zero divisor, else the remainder of
truncated division, which has the sign of the dividend. -/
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

/-- Every `Generic` function is strict. -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Comparisons and concatenation never fail; arithmetic can. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .neg | .add | .sub | .mul | .div | .mod => false
  | .lt _ | .le _ | .gt _ | .ge _ | .ne _ | .concat => true

end Generic

/-- The `Generic` dialect. Grouping keys are the values themselves, and `=` is
identity, which `<>` agrees with because `cmp` is `.eq` exactly on equal values. -/
def Generic : Dialect where
  Ty := Generic.Ty
  tyDecEq := inferInstance
  boolTy := .bool
  Val := Generic.Val
  valDecEq := Generic.valDecEq
  ofBool b := b
  toBool b := b
  GKey := Generic.Val
  keyDecEq := Generic.valDecEq
  gkey _ v := v
  cmp := Generic.cmp
  evalEq _ x y := .ok (some (decide (x = y)))
  eqIsKeyEq _ := true
  keyIsId _ := true
  Env := Unit
  Op := Generic.Op
  evalOp := Generic.evalOp
  opStrict := Generic.opStrict
  opErrorFree := Generic.opErrorFree

end Sqlemma
