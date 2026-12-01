import Runner.Elaborate
import Sqlemma.Dialects.Generic

/-!
# The runner's front end for `Generic`

Type names, literals, overload resolution and value rendering for the `Generic`
dialect. `Generic` has no casts in M1, so overload resolution never converts an
argument: it picks a signature, and an argument of another type is an implicit
cast, which the elaborator reports as `unsupported`. Its operations are all
operators; it has no SQL functions in M1.
-/

namespace Sqlemma.Runner.Generic

open Lean (Json)
open Sqlemma.Generic

/-- The canonical type names of the wire protocol. `real` is a canonical name that
`Generic` lacks until M2. -/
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

/-- The type shared by the two operands of a comparison: the first known one. Two
bare `NULL`s have none. -/
def shared (a b : Option Ty) : ElabM Ty :=
  match a.or b with
  | some t => pure t
  | none => throw untypedNull

/-- Operator resolution by canonical name and number of arguments. Arithmetic is
on integers, `concat` on text, and comparisons at the type of their first typed
operand. `in` (`IN (list)`) is a canonical operator `Generic` lacks in M1. Any
other name or arity is not one the front end sends, so it is a protocol error. -/
def resolveOp (name : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  match name, args with
  | "neg", [_] => pure ⟨_, _, .neg⟩
  | "add", [_, _] => pure ⟨_, _, .add⟩
  | "sub", [_, _] => pure ⟨_, _, .sub⟩
  | "mul", [_, _] => pure ⟨_, _, .mul⟩
  | "div", [_, _] => pure ⟨_, _, .div⟩
  | "mod", [_, _] => pure ⟨_, _, .mod⟩
  | "concat", [_, _] => pure ⟨_, _, .concat⟩
  | "lt", [a, b] => return ⟨_, _, .lt (← shared a b)⟩
  | "le", [a, b] => return ⟨_, _, .le (← shared a b)⟩
  | "gt", [a, b] => return ⟨_, _, .gt (← shared a b)⟩
  | "ge", [a, b] => return ⟨_, _, .ge (← shared a b)⟩
  | "ne", [a, b] => return ⟨_, _, .ne (← shared a b)⟩
  | "in", _ => throw (.unsupported s!"operator in/{args.length}")
  | _, _ => throw (.fail s!"unknown operator {name}/{args.length}")

/-- Function resolution. `Generic` has no SQL functions in M1, so every call is
`unsupported`, named by the function and its arity. -/
def resolveFn (fn : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  throw (.unsupported s!"function {fn}/{args.length}")

/-- A value as JSON: an integer, a string or a Boolean. -/
def render : (t : Ty) → Val t → Json
  | .int, v => .num (Int64.toInt v)
  | .text, v => .str v
  | .bool, v => .bool v

end Generic

/-- The runner's front end for `Generic`. -/
def generic : FrontEnd Sqlemma.Generic where
  ty := Generic.ty
  tyName := Generic.tyName
  lit := Generic.lit
  resolveOp := Generic.resolveOp
  resolveFn := Generic.resolveFn
  render := Generic.render
  env := ()

end Sqlemma.Runner
