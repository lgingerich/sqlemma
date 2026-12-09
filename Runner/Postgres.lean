import Runner.Elaborate
import Sqlemma.Dialects.Postgres

/-!
# The runner's front end for `Postgres`

Type names, literals, implicit widening casts, explicit numeric casts, overload
resolution and value rendering for the `Postgres` dialect.

Numeric widening follows PostgreSQL's hierarchy `int4 < int (int8) < numeric < real (float8)`,
and `bpchar` implicitly widens to `text` via `bpcharToText` (stripping trailing ASCII spaces).
Explicit casts (`CAST(e AS T)`, `e::T`) and `INSERT` assignment casts additionally
allow narrowing numeric casts (`int → int4`, `numeric → int4`, `numeric → int`,
`real → int4`, `real → int`, `real → numeric`) and `text → bpchar`.
Other casts remain `unsupported`.

Floating-point values are rendered on the wire as `{"real": <u64 IEEE-754 bits>}`
and exact decimals as `{"numeric": "<decimal string>"}` so every value (including
`-0.0` vs `+0.0`, `1.0` vs `1.00`, `±Infinity`, `NaN`) round-trips losslessly and
injectively (which `Runner/Falsify/Check.lean` requires for bag comparison).
-/

namespace Sqlemma.Runner.Postgres

open Lean (Json)
open Sqlemma.Postgres

/-- The canonical type names of the wire protocol. -/
def ty : String → ElabM Ty
  | "int" => pure .int
  | "int4" => pure .int4
  | "text" => pure .text
  | "bool" => pure .bool
  | "real" => pure .real
  | "bpchar" => pure .bpchar
  | "numeric" => pure .numeric
  | n => throw (.fail s!"unknown type name {n}")

/-- The canonical name of a type. -/
def tyName : Ty → String
  | .int => "int"
  | .int4 => "int4"
  | .text => "text"
  | .bool => "bool"
  | .real => "real"
  | .bpchar => "bpchar"
  | .numeric => "numeric"

/-- Parse ASCII decimal digits into `(value, digitCount)`. -/
def parseDigits (cs : List Char) : Nat × Nat × List Char :=
  go 0 0 cs
where
  go (acc count : Nat) : List Char → Nat × Nat × List Char
    | c :: rest =>
      if '0' ≤ c ∧ c ≤ '9' then
        go (acc * 10 + (c.toNat - '0'.toNat)) (count + 1) rest
      else (acc, count, c :: rest)
    | [] => (acc, count, [])

/-- Parse a decimal or scientific floating-point literal (`[+-]? (d+ ('.' d*)? | '.' d+) ([eE] [+-]? d+)?`).
Returns `none` on malformed syntax; returns `some f` (possibly `±Infinity` on overflow,
which the caller checks) otherwise. -/
def parseReal (s : String) : Option Float :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (intPart, intDigits, cs) := parseDigits cs
  let (fracPart, fracDigits, cs) := match cs with
    | '.' :: r => parseDigits r
    | r => (0, 0, r)
  if intDigits == 0 && fracDigits == 0 then none
  else
    let expRes : Option (Int × List Char) := match cs with
      | 'e' :: r | 'E' :: r =>
        let (eNeg, r) := match r with
          | '-' :: r' => (true, r')
          | '+' :: r' => (false, r')
          | r' => (false, r')
        let (eVal, eDigits, r) := parseDigits r
        if eDigits == 0 then none
        else some (if eNeg then -(Int.ofNat eVal) else Int.ofNat eVal, r)
      | r => some (0, r)
    match expRes with
    | none => none
    | some (_, _ :: _) => none
    | some (exp, []) =>
      let mantissa : Nat := intPart * (10 ^ fracDigits) + fracPart
      if mantissa == 0 then
        some (if neg then -0.0 else 0.0)
      else
        let netExp : Int := exp - Int.ofNat fracDigits
        -- Guard against absurdly large exponents before calling `Float.ofScientific`.
        let mag : Float :=
          if netExp > 350 then 1.0 / 0.0
          else if netExp < -350 - Int.ofNat (intDigits + fracDigits) then 0.0
          else if netExp ≥ 0 then Float.ofScientific mantissa false netExp.toNat
          else Float.ofScientific mantissa true (-netExp).toNat
        some (if neg then -mag else mag)

/-- Parse an exact decimal or scientific literal (`[+-]? (d+ ('.' d*)? | '.' d+) ([eE] [+-]? d+)?`)
into a `Numeric`, preserving scale. Returns `none` on malformed syntax or absurdly large
exponents (`|netExp| > 1000`). -/
def parseNumeric (s : String) : Option Numeric :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (intPart, intDigits, cs) := parseDigits cs
  let (fracPart, fracDigits, cs) := match cs with
    | '.' :: r => parseDigits r
    | r => (0, 0, r)
  if intDigits == 0 && fracDigits == 0 then none
  else
    let expRes : Option (Int × List Char) := match cs with
      | 'e' :: r | 'E' :: r =>
        let (eNeg, r) := match r with
          | '-' :: r' => (true, r')
          | '+' :: r' => (false, r')
          | r' => (false, r')
        let (eVal, eDigits, r) := parseDigits r
        if eDigits == 0 then none
        else some (if eNeg then -(Int.ofNat eVal) else Int.ofNat eVal, r)
      | r => some (0, r)
    match expRes with
    | none => none
    | some (_, _ :: _) => none
    | some (exp, []) =>
      let netExp : Int := exp - Int.ofNat fracDigits
      if netExp > 1000 || netExp < -1000 then none
      else
        let mantissa : Nat := intPart * (10 ^ fracDigits) + fracPart
        if netExp ≥ 0 then
          let mag : Nat := mantissa * (10 ^ netExp.toNat)
          let coeff : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
          some ⟨coeff, 0⟩
        else
          let coeff : Int := if neg then -(Int.ofNat mantissa) else Int.ofNat mantissa
          some ⟨coeff, (-netExp).toNat⟩

/-- A literal's value: a 64-bit or 32-bit JSON integer, a string, a Boolean, a
decimal/scientific float string, or an exact decimal string. -/
def lit : (t : Ty) → Json → ElabM (Val t)
  | .int, j => match j.getInt? with
    | .ok n =>
      if Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
      else throw (.fail s!"integer literal {n} is outside the 64-bit range")
    | .error _ => throw (.fail "an int literal needs a JSON integer")
  | .int4, j => match j.getInt? with
    | .ok n =>
      if Int32.minValue.toInt ≤ n ∧ n ≤ Int32.maxValue.toInt then pure (Int32.ofInt n)
      else throw (.fail s!"int4 literal {n} is outside the 32-bit range")
    | .error _ => throw (.fail "an int4 literal needs a JSON integer")
  | .text, j => match j.getStr? with
    | .ok s => pure s
    | .error _ => throw (.fail "a text literal needs a JSON string")
  | .bool, j => match j.getBool? with
    | .ok b => pure b
    | .error _ => throw (.fail "a bool literal needs a JSON Boolean")
  | .real, j => match j.getStr? with
    | .ok s => match parseReal s with
      | some f =>
        if f.isInf then throw (.fail s!"real literal {s} is outside the float8 range")
        else pure f
      | none => throw (.fail s!"invalid real literal {s}")
    | .error _ => throw (.fail "a real literal needs a JSON string")
  | .bpchar, j => match j.getStr? with
    | .ok s => pure s
    | .error _ => throw (.fail "a bpchar literal needs a JSON string")
  | .numeric, j => match j.getStr? with
    | .ok s => match parseNumeric s with
      | some n => pure n
      | none => throw (.fail s!"invalid numeric literal {s}")
    | .error _ => throw (.fail "a numeric literal needs a JSON string")

/-- Implicit widening casts of `Postgres`: numeric hierarchy `int4 → int → numeric → real`,
plus `bpchar → text` (strips trailing ASCII spaces, PostgreSQL `bpchar_text`). -/
def promote : (t u : Ty) → Option (Op [t] u)
  | .int4, .int => some .int4ToInt
  | .int4, .numeric => some .int4ToNumeric
  | .int, .numeric => some .intToNumeric
  | .int4, .real => some .int4ToReal
  | .int, .real => some .intToReal
  | .numeric, .real => some .numericToReal
  | .bpchar, .text => some .bpcharToText
  | _, _ => none

/-- Explicit (`CAST`) and assignment (`INSERT`) casts of `Postgres`:
all widening casts plus checked numeric narrowing (`int → int4`, `numeric → int4`,
`numeric → int`, `real → int4`, `real → int`, `real → numeric`) and `text → bpchar`. -/
def explicitCast : (t u : Ty) → Option (Op [t] u)
  | .int4, .int => some .int4ToInt
  | .int4, .numeric => some .int4ToNumeric
  | .int, .numeric => some .intToNumeric
  | .int4, .real => some .int4ToReal
  | .int, .real => some .intToReal
  | .numeric, .real => some .numericToReal
  | .int, .int4 => some .intToInt4
  | .numeric, .int4 => some .numericToInt4
  | .numeric, .int => some .numericToInt
  | .real, .int4 => some .realToInt4
  | .real, .int => some .realToInt
  | .real, .numeric => some .realToNumeric
  | .bpchar, .text => some .bpcharToText
  | .text, .bpchar => some .textToBpchar
  | _, _ => none

/-- Numeric promotion rank (`int4 < int < numeric < real`), or `none` for non-numeric types. -/
def numRank : Ty → Option Nat
  | .int4 => some 0
  | .int => some 1
  | .numeric => some 2
  | .real => some 3
  | .text | .bool | .bpchar => none

/-- The common type of two operands of a comparison: widens numeric pairs via
`promote`, else picks the first known type (so a non-numeric mismatch reports
`implicit cast <b_ty> to <a_ty>`), or `.bool` when both are untyped `NULL`s. -/
def cmpTy (a b : Option Ty) : Ty :=
  match a, b with
  | none, none => .bool
  | some t, none | none, some t => t
  | some t, some u =>
    if t = u then t
    else if (promote t u).isSome then u
    else if (promote u t).isSome then t
    else t

/-- Pick the numeric overload type for an arithmetic operator from its argument types.
All-`none` raises `untypedNull` (PostgreSQL rejects `SELECT NULL + NULL` and
`SELECT - NULL` with `SQLSTATE 42725`). Non-numeric operands fall back to the
numeric operand's type (or `.int` if none is numeric), so `fitArgs` reports
`implicit cast <non-numeric> to <numeric>`. -/
def arithTy (args : List (Option Ty)) : ElabM Ty := do
  if args.all Option.isNone then throw .untypedNull
  let nums := args.filterMap fun o => o.bind fun t => (numRank t).map (t, ·)
  match nums with
  | [] => pure .int
  | (t, r) :: rest =>
    pure (rest.foldl (fun (bestT, bestR) (u, ur) => if ur > bestR then (u, ur) else (bestT, bestR)) (t, r)).1

/-- Operator resolution by canonical name and number of arguments. Numeric
operators resolve across `int4`, `int` (`int8`), `numeric`, and `real` (`float8`)
using PostgreSQL's numeric promotion hierarchy (`int4 < int < numeric < real`);
`%` (`mod`) is defined on integer types (`int4`, `int`) and `numeric`. `concat` is
on `text`, and comparisons use `cmpTy`. Any other name or arity is a protocol error;
`IN (list)` is not an operator but a derived form the elaborator expands (`inList`). -/
def resolveOp (name : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  match name, args with
  | "pos", [_] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .pos4⟩
    | .int => pure ⟨_, _, .pos⟩
    | .numeric => pure ⟨_, _, .posN⟩
    | .real => pure ⟨_, _, .posR⟩
    | _ => pure ⟨_, _, .pos⟩
  | "neg", [_] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .neg4⟩
    | .int => pure ⟨_, _, .neg⟩
    | .numeric => pure ⟨_, _, .negN⟩
    | .real => pure ⟨_, _, .negR⟩
    | _ => pure ⟨_, _, .neg⟩
  | "add", [_, _] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .add4⟩
    | .int => pure ⟨_, _, .add⟩
    | .numeric => pure ⟨_, _, .addN⟩
    | .real => pure ⟨_, _, .addR⟩
    | _ => pure ⟨_, _, .add⟩
  | "sub", [_, _] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .sub4⟩
    | .int => pure ⟨_, _, .sub⟩
    | .numeric => pure ⟨_, _, .subN⟩
    | .real => pure ⟨_, _, .subR⟩
    | _ => pure ⟨_, _, .sub⟩
  | "mul", [_, _] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .mul4⟩
    | .int => pure ⟨_, _, .mul⟩
    | .numeric => pure ⟨_, _, .mulN⟩
    | .real => pure ⟨_, _, .mulR⟩
    | _ => pure ⟨_, _, .mul⟩
  | "div", [_, _] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .div4⟩
    | .int => pure ⟨_, _, .div⟩
    | .numeric => pure ⟨_, _, .divN⟩
    | .real => pure ⟨_, _, .divR⟩
    | _ => pure ⟨_, _, .div⟩
  | "mod", [_, _] => do
    match ← arithTy args with
    | .int4 => pure ⟨_, _, .mod4⟩
    | .int => pure ⟨_, _, .mod⟩
    | .numeric => pure ⟨_, _, .modN⟩
    | .real => throw (.unsupported "operator mod on real")
    | _ => pure ⟨_, _, .mod⟩
  | "concat", [_, _] => pure ⟨_, _, .concat⟩
  | "lt", [a, b] => pure ⟨_, _, .lt (cmpTy a b)⟩
  | "le", [a, b] => pure ⟨_, _, .le (cmpTy a b)⟩
  | "gt", [a, b] => pure ⟨_, _, .gt (cmpTy a b)⟩
  | "ge", [a, b] => pure ⟨_, _, .ge (cmpTy a b)⟩
  | "ne", [a, b] => pure ⟨_, _, .ne (cmpTy a b)⟩
  | _, _ => throw (.fail s!"unknown operator {name}/{args.length}")

/-- Function resolution. `Postgres` has no scalar SQL functions yet, so every call
is `unsupported`, named by the function and its arity. -/
def resolveFn (fn : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  throw (.unsupported s!"function {fn}/{args.length}")

/-- Aggregate resolution by canonical wire name and argument types. -/
def resolveAgg (name : String) (args : List Ty) :
    ElabM ((ret : Ty) × AggOp args ret) :=
  match name, args with
  | "countStar", [] => pure ⟨.int, .countStar⟩
  | "count", [t] => pure ⟨.int, .count t⟩
  | "sum", [.int4] => pure ⟨.int, .sum4⟩
  | "sum", [.int] => pure ⟨.real, .sum8⟩
  | "sum", [.real] => pure ⟨.real, .sumR⟩
  | "sum", [.numeric] => pure ⟨.numeric, .sumN⟩
  | "sum", [t] => throw (.unsupported s!"aggregate sum on {tyName t}")
  | "avg", [.int4] => pure ⟨.real, .avg4⟩
  | "avg", [.int] => pure ⟨.real, .avg8⟩
  | "avg", [.real] => pure ⟨.real, .avgR⟩
  | "avg", [.numeric] => pure ⟨.numeric, .avgN⟩
  | "avg", [t] => throw (.unsupported s!"aggregate avg on {tyName t}")
  | "min", [.bool] => throw (.unsupported "aggregate min on bool")
  | "min", [t] => pure ⟨t, .min t⟩
  | "max", [.bool] => throw (.unsupported "aggregate max on bool")
  | "max", [t] => pure ⟨t, .max t⟩
  | _, _ => throw (.fail s!"unknown aggregate {name}/{args.length}")

/-- A value as JSON: an integer, a string, a Boolean, `{"real": <IEEE-754 bits>}`,
or `{"numeric": "<decimal string>"}`. -/
def render : (t : Ty) → Val t → Json
  | .int, v => .num (Int64.toInt v)
  | .int4, v => .num (Int32.toInt v)
  | .text, v => .str v
  | .bool, v => .bool v
  | .real, v => Json.mkObj [("real", .num v.toBits.toNat)]
  | .bpchar, v => .str v
  | .numeric, v => Json.mkObj [("numeric", .str v.toString)]

end Postgres

/-- The runner's front end for `Postgres`. -/
def postgres : FrontEnd Sqlemma.Postgres where
  ty := Postgres.ty
  tyName := Postgres.tyName
  lit := Postgres.lit
  promote := Postgres.promote
  explicitCast := Postgres.explicitCast
  resolveOp := Postgres.resolveOp
  resolveFn := Postgres.resolveFn
  resolveAgg := Postgres.resolveAgg
  render := Postgres.render
  env := ()

end Sqlemma.Runner
