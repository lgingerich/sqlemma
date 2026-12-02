import Runner.Elaborate
import Sqlemma.Dialects.Postgres

/-!
# The runner's front end for `Postgres`

Type names, literals, overload resolution and value rendering for the `Postgres`
dialect. `Postgres` has no casts in M1, so overload resolution never converts an
argument: it picks a signature, and an argument of another type is an implicit
cast, which the elaborator reports as `unsupported`. Its operations are all
operators; it has no SQL functions in M1.
-/

namespace Sqlemma.Runner.Postgres

open Lean (Json)
open Sqlemma.Postgres

/-- The canonical type names of the wire protocol. `real` is a canonical name that
`Postgres` lacks until M2. -/
def ty : String → ElabM Ty
  | "int" => pure .int
  | "text" => pure .text
  | "bool" => pure .bool
  | "real" => throw (.unsupported "type real")
  | n => throw (.fail s!"unknown type name {n}")

/-- The canonical name of a type. -/
def tyName : Ty → String
  | .int => "int"
  | .text => "text"
  | .bool => "bool"

/-- A literal's value: a JSON integer in the 64-bit range, a string, or a Boolean. -/
def lit : (t : Ty) → Json → ElabM (Val t)
  | .int, j => match j.getInt? with
    | .ok n =>
      if Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
      else throw (.fail s!"integer literal {n} is outside the 64-bit range")
    | .error _ => throw (.fail "an int literal needs a JSON integer")
  | .text, j => match j.getStr? with
    | .ok s => pure s
    | .error _ => throw (.fail "a text literal needs a JSON string")
  | .bool, j => match j.getBool? with
    | .ok b => pure b
    | .error _ => throw (.fail "a bool literal needs a JSON Boolean")

/-- The type shared by the two operands of a strict comparison: the first known
one, or `.bool` when both are untyped `NULL`s, since strictness guarantees the
result is `NULL` regardless of type. -/
def shared (a b : Option Ty) : Ty :=
  (a.or b).getD .bool

/-- An arithmetic operator, resolved only when some argument has a type. With
every argument an untyped `NULL`, PostgreSQL's operator type resolution (Type
Conversion, Operators) cannot choose among the numeric operators and rejects the
query (`SELECT NULL + NULL` and `SELECT - NULL` fail with "operator is not
unique", `SQLSTATE 42725`); and a type picked here would escape into the result,
which `SPEC.md` §9.2 allows only where it cannot. So the expression stays untyped:
`unsupported "untyped NULL"`, since no context PostgreSQL accepts types it. -/
def arith (args : List (Option Ty)) (op : (args : List Ty) × (ret : Ty) × Op args ret) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  if args.all Option.isNone then throw .untypedNull else pure op

/-- Operator resolution by canonical name and number of arguments. Arithmetic is
on integers, with at least one typed argument (`arith`), `concat` on text, and
comparisons at the type of their first typed operand (or `.bool` when both are
untyped `NULL`s). `in` (`IN (list)`) is a canonical operator `Postgres` lacks in
M1. Any other name or arity is not one the front end sends, so it is a protocol
error. -/
def resolveOp (name : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  match name, args with
  | "pos", [_] => arith args ⟨_, _, .pos⟩
  | "neg", [_] => arith args ⟨_, _, .neg⟩
  | "add", [_, _] => arith args ⟨_, _, .add⟩
  | "sub", [_, _] => arith args ⟨_, _, .sub⟩
  | "mul", [_, _] => arith args ⟨_, _, .mul⟩
  | "div", [_, _] => arith args ⟨_, _, .div⟩
  | "mod", [_, _] => arith args ⟨_, _, .mod⟩
  | "concat", [_, _] => pure ⟨_, _, .concat⟩
  | "lt", [a, b] => pure ⟨_, _, .lt (shared a b)⟩
  | "le", [a, b] => pure ⟨_, _, .le (shared a b)⟩
  | "gt", [a, b] => pure ⟨_, _, .gt (shared a b)⟩
  | "ge", [a, b] => pure ⟨_, _, .ge (shared a b)⟩
  | "ne", [a, b] => pure ⟨_, _, .ne (shared a b)⟩
  | "in", _ => throw (.unsupported s!"operator in/{args.length}")
  | _, _ => throw (.fail s!"unknown operator {name}/{args.length}")

/-- Function resolution. `Postgres` has no SQL functions in M1, so every call is
`unsupported`, named by the function and its arity. -/
def resolveFn (fn : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  throw (.unsupported s!"function {fn}/{args.length}")

/-- A value as JSON: an integer, a string or a Boolean. -/
def render : (t : Ty) → Val t → Json
  | .int, v => .num (Int64.toInt v)
  | .text, v => .str v
  | .bool, v => .bool v

end Postgres

/-- The runner's front end for `Postgres`. -/
def postgres : FrontEnd Sqlemma.Postgres where
  ty := Postgres.ty
  tyName := Postgres.tyName
  lit := Postgres.lit
  resolveOp := Postgres.resolveOp
  resolveFn := Postgres.resolveFn
  render := Postgres.render
  env := ()

end Sqlemma.Runner
