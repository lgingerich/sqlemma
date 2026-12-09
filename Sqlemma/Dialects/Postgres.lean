module

public import Sqlemma.Core.Dialect

/-!
# The `Postgres` dialect

PostgreSQL as parsed by the `sqlparser` crate's `PostgreSqlDialect` (`SPEC.md` §5).
M1 introduced 64-bit integers (`bigint`/`int8`), text (`C` collation) and Booleans.
M2 adds 32-bit integers (`integer`/`int4`) and 64-bit IEEE-754 floating-point
numbers (`float8`/`double precision`/`real`), together with explicit numeric casts.
M5.1 adds blank-padded character strings (`CHAR(n)` / `bpchar`, PostgreSQL manual §8.3).

Behaviour comes from PostgreSQL's own specification and ISO/IEC 9075-2
(SQL/Foundation), validated against the PostgreSQL-applicable records of the
conformance corpus (`testdata/sqllogictest`):

* **Integer arithmetic (`int4` and `bigint`/`int8`):** exact results outside the
  32-bit (`int4`) or 64-bit (`int`) signed range raise an error
  (`numeric_value_out_of_range`, SQLSTATE 22003; PostgreSQL manual §8.1.1).
  Unary `+` is the identity on integers and never fails.
* **Integer division and remainder (`/`, `%`):** `/` truncates toward zero and
  `%` has the sign of the dividend (`int4div`, `int4mod`, `int8div`, `int8mod`).
  A zero divisor raises an error (`division_by_zero`, SQLSTATE 22012) for both
  `/` and `%`. `MIN / -1` overflows and raises an error; `MIN % -1` is `0`.
* **Floating-point (`real`, modelled as IEEE-754 binary64 / PostgreSQL `float8`):**
  follows PostgreSQL manual §8.1.3 and `float.c`:
  - `NaN = NaN` is `TRUE`, `-0.0 = +0.0` is `TRUE`, and `NaN` sorts strictly
    greater than every non-`NaN` value including `+Infinity`
    (`-Infinity < finite < +Infinity < NaN`).
  - Grouping equality (`gkey`) identifies `-0.0` with `+0.0` and all `NaN`
    values with each other, while `Val .real` keeps raw IEEE-754 `Float` values
    so `-0.0` and `+0.0` remain distinct values (`keyIsId .real = false`,
    `eqIsKeyEq .real = true`).
  - Division by `0.0` or `-0.0` (with non-`NaN` dividend) raises
    `division_by_zero` (SQLSTATE 22012).
  - Arithmetic (`+`, `-`, `*`, `/`) overflowing finite inputs to `±Infinity`, or
    multiplication/division underflowing non-zero finite inputs to `±0.0`,
    raises `numeric_value_out_of_range` (SQLSTATE 22003).
  - Unary `+` and `-` never fail on `float8`. PostgreSQL has no `%` on `float8`.
* **Numeric casts:**
  - Widening (`int4 → int`, `int4 → real`, `int → real`) never fails.
  - Narrowing (`int → int4`, `real → int4`, `real → int`) raises
    `numeric_value_out_of_range` (SQLSTATE 22003) on `NaN`, `±Infinity`, or
    results outside the target signed integer range. Float-to-integer casts
    round to nearest integer, ties to even (`rint`, PostgreSQL `dtoi4`/`dtoi8`).
* **Strictness:** all scalar operators (arithmetic, comparisons, casts, `||`)
  are strict: a `NULL` operand yields `NULL`.
* **Text (`C` collation):** strings compare lexicographically by Unicode scalar
  value (matching UTF-8 byte order in the `C`/`POSIX` collation). Grouping
  equality is value identity, so `keyIsId` and `eqIsKeyEq` hold.
* **Blank-padded text (`bpchar`, `CHAR(n)`):** follows PostgreSQL manual §8.3
  and `varchar.c` (`bcTruelen` / `bpchar_text`):
  - Comparison (`cmp`), SQL `=`, and grouping (`gkey`) strip trailing ASCII
    spaces (`' '`, `0x20`) before comparing by Unicode scalar value (`C`
    collation), while `Val .bpchar` keeps the full padded `String`, so `'a'`
    and `'a  '` share a grouping key yet remain distinct values
    (`eqIsKeyEq .bpchar = true`, `keyIsId .bpchar = false`).
  - `bpcharToText` strips trailing ASCII spaces (`bpchar_text` / `rtrim1`,
    implicit cast); `textToBpchar` preserves the string as unbounded `bpchar`
    (assignment/explicit cast); `padBpchar n` models assignment to `CHAR(n)`:
    strips trailing ASCII spaces, raises `string_data_right_truncation`
    (SQLSTATE 22001) if remaining length exceeds `n`, and otherwise right-pads
    with ASCII spaces to `n` characters.
* **Booleans:** `FALSE` sorts before `TRUE`.
* **Default `NULL` ordering:** `NULL` sorts as larger than any non-null value
  (`NULLS LAST` for `ASC`, `NULLS FIRST` for `DESC`), set explicitly on every
  `SortKey` by the conformance front end.

Known gaps from PostgreSQL (`SPEC.md` §5, §6.3):

* **`REAL` / `FLOAT4` is evaluated as `float8` (deliberate M2 simplification).**
  PostgreSQL types `REAL` and `FLOAT4` as 32-bit IEEE-754 binary32 (`float4`),
  while `FLOAT`, `DOUBLE PRECISION` and `FLOAT8` are 64-bit (`float8`). `Postgres`
  uses one 64-bit floating-point type `.real` for both. *Ceiling:* 32-bit
  rounding differences and overflows between `±3.4e38` and `±1.8e308` are not
  reproduced. *Upgrade path:* add a separate `float4` type and `float4 ↔ float8`
  casts.
* **Plan-time constant folding is not modelled.** PostgreSQL evaluates constant
  subexpressions when it plans a query (manual §4.2.14, §9.18.1), so it fails on
  `SELECT COALESCE(x, 1/0) FROM u` with no `NULL` in `x`, or on `SELECT 1/0 FROM e`
  with `e` empty, where `exec` returns rows; `exec` evaluates an expression only
  where `SPEC.md` §6.3 does.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

/-- The column types of `Postgres`: 64-bit `int` (`bigint`/`int8`), `text`,
`bool`, 32-bit `int4` (`integer`/`int`), 64-bit IEEE-754 `real` (`float8`),
and blank-padded character strings `bpchar` (`CHAR(n)`). -/
inductive Ty where
  | int
  | text
  | bool
  | int4
  | real
  | bpchar
  deriving DecidableEq, Repr

/-- Non-null values: 64-bit integers, strings, Booleans, 32-bit integers,
64-bit IEEE-754 floats, and blank-padded strings. -/
def Val : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int4 => Int32
  | .real => Float
  | .bpchar => String

/-- Decidable identity on IEEE-754 `Float` via `Float.toBits` (exact bit-pattern
equality, distinguishing `-0.0` from `+0.0`). -/
def floatDecEq (x y : Float) : Decidable (x = y) :=
  if h : x.toBits = y.toBits then
    isTrue (by
      cases x with | ofModel mx =>
      cases y with | ofModel my =>
      cases mx; cases my
      simp only [Float.toBits] at h
      subst h; rfl)
  else
    isFalse (fun heq => h (congrArg Float.toBits heq))

instance valDecEq : (t : Ty) → DecidableEq (Val t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int4 => inferInstanceAs (DecidableEq Int32)
  | .real => floatDecEq
  | .bpchar => inferInstanceAs (DecidableEq String)

/-- Drop trailing ASCII space (`' '`) characters from a character list,
matching PostgreSQL `bpchar` trailing-space semantics (`bcTruelen` in
`varchar.c`, PostgreSQL manual §8.3). -/
def dropTrailingSpaces (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == ' ')).reverse

/-- Strip trailing ASCII spaces (`' '`) from a string (`bpchar` comparison,
grouping and `bpchar → text` cast). -/
def stripTrailingSpaces (s : String) : String :=
  String.ofList (dropTrailingSpaces s.toList)

/-- Exact order- and equality-preserving key for IEEE-754 binary64 matching
PostgreSQL `float8` (`SPEC.md` §5, PostgreSQL manual §8.1.3):
* `-Infinity` maps to `-0x7ff0000000000000`;
* negative finite values map to `-(magnitude bits)`, strictly increasing toward `0`;
* both `-0.0` and `+0.0` map to `0`;
* positive finite values map to `+(magnitude bits)`, strictly increasing;
* `+Infinity` maps to `+0x7ff0000000000000`;
* every `NaN` maps to `2^64`, strictly greater than `+Infinity` and equal to every `NaN`. -/
def realOrderKey (x : Float) : Int :=
  let bits := x.toBits
  let mag := bits &&& 0x7fffffffffffffff
  let exp := (bits >>> 52) &&& 0x7ff
  let frac := bits &&& 0xfffffffffffff
  if exp == 0x7ff && frac != 0 then (2 : Int) ^ 64
  else if mag == 0 then 0
  else if (bits >>> 63) == 0 then Int.ofNat mag.toNat
  else -(Int.ofNat mag.toNat)

/-- Grouping-key type: value identity for `int`, `text`, `bool`, `int4`,
`realOrderKey` (`Int`) for `real` (identifying `-0.0` with `+0.0` and all `NaN`s),
and `stripTrailingSpaces` (`String`) for `bpchar`. -/
def GKey : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int4 => Int32
  | .real => Int
  | .bpchar => String

instance keyDecEq : (t : Ty) → DecidableEq (GKey t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int4 => inferInstanceAs (DecidableEq Int32)
  | .real => inferInstanceAs (DecidableEq Int)
  | .bpchar => inferInstanceAs (DecidableEq String)

/-- The grouping key of a non-null value. -/
def gkey : (t : Ty) → Val t → GKey t
  | .int, v => v
  | .text, v => v
  | .bool, v => v
  | .int4, v => v
  | .real, v => realOrderKey v
  | .bpchar, v => stripTrailingSpaces v

/-- Lexicographic comparison of strings by Unicode scalar value (`C` collation). -/
def cmpText : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: cs, d :: ds => (compare c.val d.val).then (cmpText cs ds)

/-- Ordering of non-null values: integers numerically, text by code point (`C`
collation), `FALSE` before `TRUE`, `real` by `realOrderKey` (`-Inf < finite < +Inf < NaN`,
`-0.0 = +0.0`), and `bpchar` by code point after stripping trailing ASCII spaces. -/
def cmp : (t : Ty) → Val t → Val t → Ordering
  | .int, x, y => compare (Int64.toInt x) (Int64.toInt y)
  | .text, x, y => cmpText (String.toList x) (String.toList y)
  | .bool, x, y => compare (α := Bool) x y
  | .int4, x, y => compare (Int32.toInt x) (Int32.toInt y)
  | .real, x, y => compare (realOrderKey x) (realOrderKey y)
  | .bpchar, x, y => cmpText (String.toList (stripTrailingSpaces x)) (String.toList (stripTrailingSpaces y))

/-- The scalar functions of `Postgres`. -/
inductive Op : List Ty → Ty → Type where
  /-- Unary plus on 64-bit integers. -/
  | pos : Op [.int] .int
  /-- Unary minus on 64-bit integers. -/
  | neg : Op [.int] .int
  /-- `+` on 64-bit integers. -/
  | add : Op [.int, .int] .int
  /-- `-` on 64-bit integers. -/
  | sub : Op [.int, .int] .int
  /-- `*` on 64-bit integers. -/
  | mul : Op [.int, .int] .int
  /-- `/` on 64-bit integers. -/
  | div : Op [.int, .int] .int
  /-- `%` on 64-bit integers. -/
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
  /-- Unary plus on 32-bit integers (`int4`). -/
  | pos4 : Op [.int4] .int4
  /-- Unary minus on 32-bit integers (`int4`). -/
  | neg4 : Op [.int4] .int4
  /-- `+` on 32-bit integers (`int4`). -/
  | add4 : Op [.int4, .int4] .int4
  /-- `-` on 32-bit integers (`int4`). -/
  | sub4 : Op [.int4, .int4] .int4
  /-- `*` on 32-bit integers (`int4`). -/
  | mul4 : Op [.int4, .int4] .int4
  /-- `/` on 32-bit integers (`int4`). -/
  | div4 : Op [.int4, .int4] .int4
  /-- `%` on 32-bit integers (`int4`). -/
  | mod4 : Op [.int4, .int4] .int4
  /-- Unary plus on `real` (`float8`). -/
  | posR : Op [.real] .real
  /-- Unary minus on `real` (`float8`). -/
  | negR : Op [.real] .real
  /-- `+` on `real` (`float8`). -/
  | addR : Op [.real, .real] .real
  /-- `-` on `real` (`float8`). -/
  | subR : Op [.real, .real] .real
  /-- `*` on `real` (`float8`). -/
  | mulR : Op [.real, .real] .real
  /-- `/` on `real` (`float8`). -/
  | divR : Op [.real, .real] .real
  /-- Widening cast `int4 → int` (`int8`). -/
  | int4ToInt : Op [.int4] .int
  /-- Widening cast `int4 → real` (`float8`). -/
  | int4ToReal : Op [.int4] .real
  /-- Widening cast `int → real` (`float8`). -/
  | intToReal : Op [.int] .real
  /-- Narrowing cast `int → int4` (checked for 32-bit range). -/
  | intToInt4 : Op [.int] .int4
  /-- Narrowing cast `real → int4` (round-half-to-even, checked for 32-bit range). -/
  | realToInt4 : Op [.real] .int4
  /-- Narrowing cast `real → int` (round-half-to-even, checked for 64-bit range). -/
  | realToInt : Op [.real] .int
  /-- Implicit cast `bpchar → text` (strips trailing ASCII spaces, PostgreSQL `bpchar_text`). -/
  | bpcharToText : Op [.bpchar] .text
  /-- Assignment/explicit cast `text → bpchar` (preserves string as unbounded `bpchar`). -/
  | textToBpchar : Op [.text] .bpchar
  /-- Assignment cast to `CHAR(n)` (strips trailing spaces, errors on length `> n`, else pads). -/
  | padBpchar (n : Nat) : Op [.bpchar] .bpchar
  deriving DecidableEq

/-- An integer result, or an error if it is outside the 64-bit range. -/
def checked (r : Int) : Except Unit (Option Int64) :=
  if Int64.minValue.toInt ≤ r ∧ r ≤ Int64.maxValue.toInt then .ok (some (Int64.ofInt r))
  else .error ()

/-- An integer result, or an error if it is outside the 32-bit range (`int4`). -/
def checked4 (r : Int) : Except Unit (Option Int32) :=
  if Int32.minValue.toInt ≤ r ∧ r ≤ Int32.maxValue.toInt then .ok (some (Int32.ofInt r))
  else .error ()

/-- 64-bit integer division: an error on a zero divisor, else the truncated quotient
(`int8div`). -/
def divInt (x y : Int64) : Except Unit (Option Int64) :=
  if y.toInt = 0 then .error () else checked (x.toInt.tdiv y.toInt)

/-- 64-bit integer remainder: an error on a zero divisor, else the remainder of
truncated division, which has the sign of the dividend (`int8mod`). -/
def modInt (x y : Int64) : Except Unit (Option Int64) :=
  if y.toInt = 0 then .error () else checked (x.toInt.tmod y.toInt)

/-- 32-bit integer division (`int4div`). -/
def divInt4 (x y : Int32) : Except Unit (Option Int32) :=
  if y.toInt = 0 then .error () else checked4 (x.toInt.tdiv y.toInt)

/-- 32-bit integer remainder (`int4mod`). -/
def modInt4 (x y : Int32) : Except Unit (Option Int32) :=
  if y.toInt = 0 then .error () else checked4 (x.toInt.tmod y.toInt)

/-- Whether a `Float` is `+0.0` or `-0.0`. -/
def floatIsZero (x : Float) : Bool :=
  (x.toBits &&& 0x7fffffffffffffff) == 0

/-- Checked `float8` addition (`float8_pl` in PostgreSQL `float.c`): finite
inputs that overflow to `±Infinity` raise `numeric_value_out_of_range`. -/
def addReal (x y : Float) : Except Unit (Option Float) :=
  let r := x + y
  if r.isInf && !x.isInf && !y.isInf then .error () else .ok (some r)

/-- Checked `float8` subtraction (`float8_mi` in PostgreSQL `float.c`). -/
def subReal (x y : Float) : Except Unit (Option Float) :=
  let r := x - y
  if r.isInf && !x.isInf && !y.isInf then .error () else .ok (some r)

/-- Checked `float8` multiplication (`float8_mul` in PostgreSQL `float.c`):
overflow from finite inputs or underflow from non-zero inputs raises an error. -/
def mulReal (x y : Float) : Except Unit (Option Float) :=
  let r := x * y
  if r.isInf && !x.isInf && !y.isInf then .error ()
  else if floatIsZero r && !floatIsZero x && !floatIsZero y then .error ()
  else .ok (some r)

/-- Checked `float8` division (`float8_div` in PostgreSQL `float.c`): division
by zero (with non-`NaN` dividend), overflow from finite inputs, or underflow
from non-zero finite dividend with finite divisor raises an error. -/
def divReal (x y : Float) : Except Unit (Option Float) :=
  if floatIsZero y && !x.isNaN then .error ()
  else
    let r := x / y
    if r.isInf && !x.isInf then .error ()
    else if floatIsZero r && !floatIsZero x && !y.isInf then .error ()
    else .ok (some r)

/-- Exact IEEE-754 round-to-nearest-even (`rint`) of a `Float` into `Int`, or
`none` if the value is `NaN`, `±Infinity`, or has magnitude `≥ 2^65` (outside
both 32-bit and 64-bit signed integer ranges). Matches PostgreSQL `dtoi4` /
`dtoi8` (`float.c`). -/
def floatToIntEven (x : Float) : Option Int :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then none
  else if expBits == 0 then some 0
  else
    let e : Int := (expBits : Int) - 1023
    if e < -1 then some 0
    else if e == -1 then
      if frac == 0 then some 0
      else some (if sign then -1 else 1)
    else if e < 52 then
      let m : Nat := (1 <<< 52) + frac
      let shift : Nat := (52 - e).toNat
      let q : Nat := m >>> shift
      let rem : Nat := m &&& ((1 <<< shift) - 1)
      let half : Nat := 1 <<< (shift - 1)
      let mag : Nat := if rem > half || (rem == half && q % 2 == 1) then q + 1 else q
      some (if sign then -(Int.ofNat mag) else Int.ofNat mag)
    else if e ≤ 64 then
      let m : Nat := (1 <<< 52) + frac
      let mag : Nat := m <<< (e - 52).toNat
      some (if sign then -(Int.ofNat mag) else Int.ofNat mag)
    else none

/-- Assignment cast to `CHAR(n)` (PostgreSQL manual §8.3, `bpchar` with `isExplicit = false`):
strips trailing ASCII spaces; if the remaining length exceeds `n`, raises an error
(`string_data_right_truncation`, SQLSTATE 22001); otherwise right-pads with ASCII spaces to
length `n`. -/
def evalPadBpchar (n : Nat) (s : String) : Except Unit (Option String) :=
  let trimmed := dropTrailingSpaces s.toList
  if trimmed.length > n then .error ()
  else .ok (some (String.ofList (trimmed ++ List.replicate (n - trimmed.length) ' ')))

/-- The row type of `evalOp`'s arguments. -/
abbrev Args (ts : List Ty) := HList (fun t => Option (Val t)) ts

/-- Apply a strict unary function: `NULL` if the argument is `NULL`. -/
def strict1 {a r : Ty} (f : Val a → Except Unit (Option (Val r))) :
    Args [a] → Except Unit (Option (Val r))
  | .cons (some x) .nil => f x
  | .cons none .nil => .ok none

/-- Apply a strict binary function: `NULL` if either argument is `NULL`. -/
def strict2 {a b r : Ty} (f : Val a → Val b → Except Unit (Option (Val r))) :
    Args [a, b] → Except Unit (Option (Val r))
  | .cons (some x) (.cons (some y) .nil) => f x y
  | _ => .ok none

/-- A strict binary 64-bit integer function. -/
def int2 (f : Int64 → Int64 → Except Unit (Option Int64)) :
    Args [.int, .int] → Except Unit (Option (Val .int)) :=
  strict2 (a := .int) (b := .int) (r := .int) f

/-- A strict binary 32-bit integer function. -/
def int4_2 (f : Int32 → Int32 → Except Unit (Option Int32)) :
    Args [.int4, .int4] → Except Unit (Option (Val .int4)) :=
  strict2 (a := .int4) (b := .int4) (r := .int4) f

/-- A strict binary floating-point function. -/
def real2 (f : Float → Float → Except Unit (Option Float)) :
    Args [.real, .real] → Except Unit (Option (Val .real)) :=
  strict2 (a := .real) (b := .real) (r := .real) f

/-- A comparison: `TRUE` when `cmp` returns one of the accepted orderings. -/
def compareBy (t : Ty) (accept : Ordering → Bool) : Args [t, t] → Except Unit (Option Bool) :=
  strict2 (r := .bool) fun x y => .ok (some (accept (cmp t x y)))

/-- The meaning of each scalar function. -/
def evalOp {args : List Ty} {ret : Ty} (_ : Unit) : Op args ret → Args args →
    Except Unit (Option (Val ret))
  | .pos, .cons x .nil => .ok x
  | .neg, xs => strict1 (a := .int) (r := .int) (fun x => checked (-x.toInt)) xs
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
  | .pos4, .cons x .nil => .ok x
  | .neg4, xs => strict1 (a := .int4) (r := .int4) (fun x => checked4 (-x.toInt)) xs
  | .add4, xs => int4_2 (fun x y => checked4 (x.toInt + y.toInt)) xs
  | .sub4, xs => int4_2 (fun x y => checked4 (x.toInt - y.toInt)) xs
  | .mul4, xs => int4_2 (fun x y => checked4 (x.toInt * y.toInt)) xs
  | .div4, xs => int4_2 divInt4 xs
  | .mod4, xs => int4_2 modInt4 xs
  | .posR, .cons x .nil => .ok x
  | .negR, xs => strict1 (a := .real) (r := .real) (fun (x : Float) => .ok (some (-x))) xs
  | .addR, xs => real2 addReal xs
  | .subR, xs => real2 subReal xs
  | .mulR, xs => real2 mulReal xs
  | .divR, xs => real2 divReal xs
  | .int4ToInt, xs =>
    strict1 (a := .int4) (r := .int) (fun x => .ok (some (Int64.ofInt x.toInt))) xs
  | .int4ToReal, xs =>
    strict1 (a := .int4) (r := .real) (fun x => .ok (some (Float.ofInt x.toInt))) xs
  | .intToReal, xs =>
    strict1 (a := .int) (r := .real) (fun x => .ok (some (Float.ofInt x.toInt))) xs
  | .intToInt4, xs =>
    strict1 (a := .int) (r := .int4) (fun x => checked4 x.toInt) xs
  | .realToInt4, xs =>
    strict1 (a := .real) (r := .int4) (fun x =>
      match floatToIntEven x with | some n => checked4 n | none => .error ()) xs
  | .realToInt, xs =>
    strict1 (a := .real) (r := .int) (fun x =>
      match floatToIntEven x with | some n => checked n | none => .error ()) xs
  | .bpcharToText, xs =>
    strict1 (a := .bpchar) (r := .text) (fun x => .ok (some (stripTrailingSpaces x))) xs
  | .textToBpchar, xs =>
    strict1 (a := .text) (r := .bpchar) (fun x => .ok (some x)) xs
  | .padBpchar n, xs =>
    strict1 (a := .bpchar) (r := .bpchar) (evalPadBpchar n) xs

/-- Every `Postgres` scalar function is strict. -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Unary plus, `negR`, widening casts, `bpchar ↔ text` casts, comparisons and
concatenation never fail; other arithmetic, narrowing casts and `padBpchar` can
overflow, underflow, divide by zero or fail length checking. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .neg | .add | .sub | .mul | .div | .mod
  | .neg4 | .add4 | .sub4 | .mul4 | .div4 | .mod4
  | .addR | .subR | .mulR | .divR
  | .intToInt4 | .realToInt4 | .realToInt | .padBpchar _ => false
  | .pos | .pos4 | .posR | .negR
  | .int4ToInt | .int4ToReal | .intToReal | .bpcharToText | .textToBpchar
  | .lt _ | .le _ | .gt _ | .ge _ | .ne _ | .concat => true

/-- SQL `=` on non-null values coincides with grouping-key equality at every
`Postgres` type (`NaN = NaN` and `-0.0 = +0.0` at `real`; trailing ASCII spaces
ignored at `bpchar`). -/
def evalEq (t : Ty) (x y : Val t) : Except Unit (Option Bool) :=
  .ok (some (decide (gkey t x = gkey t y)))

/-- `gkey` is injective on `int`, `int4`, `text` and `bool`, but not on `real`
(`-0.0` and `+0.0` share grouping key `0`) or `bpchar` (`'a'` and `'a '` share
grouping key `'a'`). -/
def keyIsId : Ty → Bool
  | .real | .bpchar => false
  | .int | .text | .bool | .int4 => true

/-- Aggregate functions of `Postgres` (`SPEC.md` §5):
* `countStar` (`COUNT(*)`) and `count t` (`COUNT(x)`) return 64-bit `int` (`bigint`).
  As a deliberate M2 simplification, `count` wraps via `Int64.ofInt` rather than
  raising overflow at `2^63` rows, so `aggErrorFree` holds for `count`, `min` and `max`.
* `sum4` (`SUM(int4)`) returns 64-bit `int` (`bigint`), checked for 64-bit overflow.
* `sum8` (`SUM(int8)`), `avg4` (`AVG(int4)`), and `avg8` (`AVG(int8)`) compute exact
  integer sums and counts and return `real` (`float8`) — a deliberate M2 simplification
  for PostgreSQL's `numeric` (exact `Int` accumulation preserves `aggPermInvariant`).
* `sumR` (`SUM(real)`) and `avgR` (`AVG(real)`) accumulate left-to-right with checked
  `float8` arithmetic (`aggPermInvariant = false`, `aggErrorFree = false`).
* `min t` and `max t` return `t` using `cmp t`; `aggPermInvariant` and
  `aggDupInsensitive` hold when `keyIsId t` holds (`int`, `int4`, `text`, `bool`),
  and are `false` on `real` where `-0.0` and `+0.0` compare equal (`cmp = .eq`) yet
  are distinct values. -/
inductive AggOp : List Ty → Ty → Type where
  | countStar : AggOp [] .int
  | count (t : Ty) : AggOp [t] .int
  | sum4 : AggOp [.int4] .int
  | sum8 : AggOp [.int] .real
  | sumR : AggOp [.real] .real
  | avg4 : AggOp [.int4] .real
  | avg8 : AggOp [.int] .real
  | avgR : AggOp [.real] .real
  | min (t : Ty) : AggOp [t] t
  | max (t : Ty) : AggOp [t] t
  deriving DecidableEq

/-- Count non-`NULL` values in a single-column argument list. -/
def countNonNull {t : Ty} : List (Args [t]) → Nat
  | [] => 0
  | .cons none .nil :: xs => countNonNull xs
  | .cons (some _) .nil :: xs => countNonNull xs + 1

/-- Exact integer sum and non-`NULL` count of `int4` arguments. -/
def sumCount4 : List (Args [.int4]) → Int × Nat
  | [] => (0, 0)
  | .cons none .nil :: xs => sumCount4 xs
  | .cons (some x) .nil :: xs =>
    let (s, n) := sumCount4 xs
    (x.toInt + s, n + 1)

/-- Exact integer sum and non-`NULL` count of `int` (`int8`) arguments. -/
def sumCount8 : List (Args [.int]) → Int × Nat
  | [] => (0, 0)
  | .cons none .nil :: xs => sumCount8 xs
  | .cons (some x) .nil :: xs =>
    let (s, n) := sumCount8 xs
    (x.toInt + s, n + 1)

/-- Left-to-right checked `float8` sum and non-`NULL` count. -/
def sumCountReal (xs : List (Args [.real])) : Except Unit (Option (Float × Nat)) :=
  xs.foldlM (init := none) fun acc row =>
    match row with
    | .cons none .nil => .ok acc
    | .cons (some x) .nil =>
      match acc with
      | none => .ok (some (x, 1))
      | some (s, n) => do
        match ← addReal s x with
        | some r => .ok (some (r, n + 1))
        | none => .error ()

/-- Fold non-`NULL` values of a single-column argument list with `pick`. -/
def foldNonNull {t : Ty} (pick : Val t → Val t → Val t) : List (Args [t]) → Option (Val t)
  | [] => none
  | .cons none .nil :: xs => foldNonNull pick xs
  | .cons (some x) .nil :: xs =>
    match foldNonNull pick xs with
    | none => some x
    | some y => some (pick x y)

/-- Convert an exact integer sum to `float8`, erroring if it overflows to `±Infinity`. -/
def intSumToReal (s : Int) : Except Unit (Option Float) :=
  let f := Float.ofInt s
  if f.isInf then .error () else .ok (some f)

/-- Average of an exact integer sum and positive count as `float8`. -/
def intAvgToReal (s : Int) (n : Nat) : Except Unit (Option Float) :=
  let f := Float.ofInt s
  if f.isInf then .error () else divReal f (Float.ofNat n)

/-- The meaning of each `Postgres` aggregate function. -/
def evalAgg {args : List Ty} {ret : Ty} (_ : Unit) :
    AggOp args ret → List (Args args) → Except Unit (Option (Val ret))
  | .countStar, xs => .ok (some (Int64.ofInt (Int.ofNat xs.length)))
  | .count _, xs => .ok (some (Int64.ofInt (Int.ofNat (countNonNull xs))))
  | .sum4, xs =>
    let (s, n) := sumCount4 xs
    if n == 0 then .ok none else checked s
  | .sum8, xs =>
    let (s, n) := sumCount8 xs
    if n == 0 then .ok none else intSumToReal s
  | .sumR, xs => do
    match ← sumCountReal xs with
    | none => .ok none
    | some (s, _) => .ok (some s)
  | .avg4, xs =>
    let (s, n) := sumCount4 xs
    if n == 0 then .ok none else intAvgToReal s n
  | .avg8, xs =>
    let (s, n) := sumCount8 xs
    if n == 0 then .ok none else intAvgToReal s n
  | .avgR, xs => do
    match ← sumCountReal xs with
    | none => .ok none
    | some (s, n) => divReal s (Float.ofNat n)
  | .min t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs)
  | .max t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs)

/-- Value of each `Postgres` aggregate on an empty group (`0` for `count`, `NULL` for others). -/
def aggOnEmpty {args : List Ty} {ret : Ty} : AggOp args ret → Option (Val ret)
  | .countStar | .count _ => some (Int64.ofInt 0)
  | .sum4 | .sum8 | .sumR | .avg4 | .avg8 | .avgR | .min _ | .max _ => none

/-- Whether `evalAgg` is invariant under row permutations. -/
def aggPermInvariant {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sum4 | .sum8 | .avg4 | .avg8 => true
  | .sumR | .avgR => false
  | .min t | .max t => keyIsId t

/-- Whether `evalAgg` depends only on the set of input rows (insensitive to duplicates and order). -/
def aggDupInsensitive {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .min t | .max t => keyIsId t
  | .countStar | .count _ | .sum4 | .sum8 | .sumR | .avg4 | .avg8 | .avgR => false

/-- Whether `evalAgg` never fails. -/
def aggErrorFree {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .min _ | .max _ => true
  | .sum4 | .sum8 | .sumR | .avg4 | .avg8 | .avgR => false

end Postgres

/-- The `Postgres` dialect. Grouping keys are value identity for `int`, `int4`,
`text` (`C` collation) and `bool`, and `realOrderKey` for `real`; SQL `=`
coincides with grouping-key equality at every type (`eqIsKeyEq = true`). -/
def Postgres : Dialect where
  Ty := Postgres.Ty
  tyDecEq := inferInstance
  boolTy := .bool
  Val := Postgres.Val
  valDecEq := Postgres.valDecEq
  ofBool b := b
  toBool b := b
  GKey := Postgres.GKey
  keyDecEq := Postgres.keyDecEq
  gkey := Postgres.gkey
  cmp := Postgres.cmp
  evalEq := Postgres.evalEq
  eqIsKeyEq _ := true
  keyIsId := Postgres.keyIsId
  Env := Unit
  Op := Postgres.Op
  opDecEq := inferInstance
  evalOp := Postgres.evalOp
  opStrict := Postgres.opStrict
  opErrorFree := Postgres.opErrorFree
  AggOp := Postgres.AggOp
  aggOpDecEq := inferInstance
  evalAgg := Postgres.evalAgg
  aggOnEmpty := Postgres.aggOnEmpty
  aggPermInvariant := Postgres.aggPermInvariant
  aggDupInsensitive := Postgres.aggDupInsensitive
  aggErrorFree := Postgres.aggErrorFree

end Sqlemma
