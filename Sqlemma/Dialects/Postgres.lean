module

public import Sqlemma.Core.Dialect
public import Sqlemma.Dialects.Common
public import Sqlemma.Dialects.Postgres.Numeric
public import Sqlemma.Dialects.Postgres.Temporal
public import Sqlemma.Dialects.Postgres.Like

/-!
# The `Postgres` dialect

PostgreSQL as parsed by the `sqlparser` crate's `PostgreSqlDialect` (`SPEC.md` §5).
M1 introduced 64-bit integers (`bigint`/`int8`), text (`C` collation) and Booleans.
M2 adds 32-bit integers (`integer`/`int4`) and 64-bit IEEE-754 floating-point
numbers (`float8`/`double precision`/`real`), together with explicit numeric casts.
M5.1 adds blank-padded character strings (`CHAR(n)` / `bpchar`, PostgreSQL manual §8.3).
M5.2 adds arbitrary-precision exact decimal numbers (`NUMERIC`/`DECIMAL`, PostgreSQL
manual §8.1.2).
M5.3 adds temporal types (`DATE`, `TIMESTAMP` without time zone, `INTERVAL`, PostgreSQL
manual §8.5) and `EXTRACT` (PostgreSQL manual §9.9.1).
M5.4 adds `LIKE` / `LIKE ... ESCAPE` (PostgreSQL manual §9.7.1, `C` collation) and
`SUBSTRING` (PostgreSQL manual §9.4, 1-based character indexing).
M5.6 adds `text → date` casts (`parseDate`), `ROUND` (PostgreSQL manual §9.3), and
`UPPER` / `LOWER` (PostgreSQL manual §9.4, `C` collation).
M5.7 adds statistical aggregates (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`,
PostgreSQL manual §9.21, Table 9.60).
M5.11 adds 16-bit signed integers (`SMALLINT` / `int2`, PostgreSQL manual §8.1.1).
M5.12 adds 32-bit IEEE-754 floating-point numbers (`FLOAT4` / `float4`, PostgreSQL manual §8.1.3).
M5.13 adds time of day without time zone (`TIME` / `time without time zone`, PostgreSQL manual §8.5).
M5.14 adds timestamp with time zone (`TIMESTAMPTZ` / `timestamp with time zone`, PostgreSQL manual §8.5.3)
and `Postgres.Env` carrying the session time zone offset (`tzOffsetSec : Int := 0`, default UTC).

Behaviour comes from PostgreSQL's own specification and ISO/IEC 9075-2
(SQL/Foundation), validated against the PostgreSQL-applicable records of the
conformance corpus (`testdata/sqllogictest`):

* **Integer arithmetic (`int2`, `int4`, and `bigint`/`int8`):** exact results outside the
  16-bit (`int2`), 32-bit (`int4`), or 64-bit (`int`) signed range raise an error
  (`numeric_value_out_of_range`, SQLSTATE 22003; PostgreSQL manual §8.1.1).
  Unary `+` is the identity on integers and never fails.
* **Integer division and remainder (`/`, `%`):** `/` truncates toward zero and
  `%` has the sign of the dividend (`int2div`, `int2mod`, `int4div`, `int4mod`, `int8div`, `int8mod`).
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
  - Widening (`int2 → int4`, `int2 → int`, `int2 → numeric`, `int2 → real`,
    `int4 → int`, `int4 → numeric`, `int → numeric`, `int4 → real`,
    `int → real`) and `real → numeric` (`float8_numeric`, preserving `NaN`/`±Infinity`)
    never fail (`opErrorFree = true`).
  - `numeric → real` preserves `NaN`/`±Infinity` and raises `numeric_value_out_of_range`
    (SQLSTATE 22003) when a non-zero finite `numeric` overflows to `±Infinity` or
    underflows to `±0.0` (`opErrorFree = false`).
  - Narrowing (`int4 → int2`, `int → int2`, `real → int2`, `numeric → int2`,
    `int → int4`, `real → int4`, `real → int`, `numeric → int4`,
    `numeric → int`) raises `numeric_value_out_of_range` (SQLSTATE 22003) on `NaN`,
    `±Infinity`, or results outside the target signed integer range. Float-to-integer
    casts round to nearest integer, ties to even (`rint`, PostgreSQL `dtoi2`/`dtoi4`/`dtoi8`);
    numeric-to-integer casts round half away from zero (PostgreSQL `numeric_int2`/`numeric_int4`/`numeric_int8`).
* **Exact decimals (`numeric` / `decimal`, PostgreSQL manual §8.1.2, `numeric.c`):**
  represented as `Numeric := .finite coeff scale | .posInf | .negInf | .nan`
  (`coeff × 10^(-scale)` for finite values).
  - `Val .numeric` preserves scale so `1.0` (`.finite 10 1`) and `1.00` (`.finite 100 2`)
    are distinct values, while grouping (`gkey` via `Numeric.normalize`) strips
    trailing fractional zeros and maps any zero to `.finite 0 0`, so `eqIsKeyEq .numeric = true`
    and `keyIsId .numeric = false`.
  - Comparison (`cmp`) orders `-Infinity < finite < +Infinity < NaN` with `NaN = NaN`
    and compares finite values by `a.coeff * 10^b.scale` vs `b.coeff * 10^a.scale`
    (matching `gkey` equality).
  - Unary `+`/`-`/`abs` are exact and error-free (`opErrorFree = true`).
  - `+`, `-` (result scale `max a.scale b.scale`), `*` (result scale `a.scale + b.scale`),
    and 1-argument `round(numeric)` enforce PostgreSQL's `NUMERIC` bounds (`scale ≤ 16383`,
    at most `131072` integer digits; `opErrorFree = false`).
  - `/` (`divN`) raises `division_by_zero` (SQLSTATE 22012) on zero divisor (unless
    an operand is `NaN`), else divides using PostgreSQL's `select_div_scale` rounding
    half away from zero.
  - `%` (`modN`) raises `division_by_zero` (SQLSTATE 22012) on zero divisor (unless
    an operand is `NaN`), else computes the exact truncated-division remainder with
    scale `max a.scale b.scale`.
  - `castNumeric p s` rounds half away from zero to scale `s` and errors on `±Infinity`
    or if `|coeff| ≥ 10^p` (SQLSTATE 22003).
* **Strictness:** all scalar operators (arithmetic, comparisons, casts, `||`)
  are strict: a `NULL` operand yields `NULL`.
* **Text (`C` collation):** strings compare lexicographically by Unicode scalar
  value (matching UTF-8 byte order in the `C`/`POSIX` collation). Grouping
  equality is value identity, so `keyIsId` and `eqIsKeyEq` hold.
  - `LIKE` / `LIKE ... ESCAPE` (PostgreSQL manual §9.7.1, `C` collation):
    `%` matches any sequence of zero or more characters, `_` matches any single
    character, default escape is `'\\'`. A trailing escape raises
    `invalid_escape_sequence` (`SQLSTATE 22025`), an empty escape string disables
    escaping, and a multi-character escape string raises `invalid_escape_character`
    (`SQLSTATE 22019`).
  - `SUBSTRING` (PostgreSQL manual §9.4, 1-based character indexing):
    `substringFrom s start` clamps `lo := max 1 start` and drops `lo - 1`
    characters (error-free); `substringFromFor s start len` raises
    `substring error: negative substring length not allowed` (`SQLSTATE 22011`)
    when `len < 0`, else returns the characters in `[max 1 start, start + len - 1]`.
  - `UPPER` / `LOWER` (PostgreSQL manual §9.4, `C` collation): map ASCII
    `'a'..'z' ↔ 'A'..'Z'` (error-free).
  - `ROUND` (PostgreSQL manual §9.3): `round(numeric)` rounds half away from
    zero to scale `0` (checked against PostgreSQL `NUMERIC` bounds, `opErrorFree = false`);
    `round(numeric, int4)` rounds half away from zero to `s` decimal places
    (clamping positive `s` to `16383`, returning `0` for `s < -131072`, and checking
    PostgreSQL `NUMERIC` bounds on the result); `round(real)` rounds half to even
    (`dround`, error-free).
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
* **Temporal types (`date`, `timestamp`, `interval`, PostgreSQL manual §8.5, §9.9):**
  - `date` is proleptic Gregorian days since `2000-01-01` (PostgreSQL `DateADT` epoch).
    `gkey` is identity (`keyIsId .date = true`, `eqIsKeyEq .date = true`).
  - `timestamp` (without time zone) is microseconds since `2000-01-01 00:00:00`
    (PostgreSQL `Timestamp`). `gkey` is identity (`keyIsId .timestamp = true`,
    `eqIsKeyEq .timestamp = true`).
  - `interval` is a 3-component structure `⟨months, days, usec⟩` (PostgreSQL `Interval`).
    Grouping and comparison use `intervalKey i = months * 30 * 86400000000 + days * 86400000000 + usec`
    (PostgreSQL `interval_cmp_internal`: 1 month = 30 days, 1 day = 24 hours), so
    `1 day` (`⟨0, 1, 0⟩`) and `24 hours` (`⟨0, 0, 86400000000⟩`) share a grouping key
    yet remain distinct values (`keyIsId .interval = false`, `eqIsKeyEq .interval = true`).
  - `date → timestamp`, `date ± interval`, `timestamp ± interval`, `date ± int4`,
    and `interval` unary `-`/`+`/`-` enforce PostgreSQL's temporal bounds (`DATE`:
    `4714-11-24 BC` .. `5874897-12-31 AD`; `TIMESTAMP`: `4714-11-24 00:00:00 BC` ..
    `294276-12-31 23:59:59.999999 AD`; `INTERVAL`: `int32` months/days, `int64` usec)
    and have `opErrorFree = false`. `timestamp → date` cannot overflow (`TIMESTAMP`
    range ⊂ `DATE` range) and keeps `opErrorFree = true`. `date - date` returns `int4`
    (checked for 32-bit signed range).
  - `EXTRACT(field FROM date/timestamp)` returns exact `numeric` (PostgreSQL 14+ §9.9.1),
    skipping year 0 for BC dates (`1 BC` → `-1`).
  - `text → date` (`textToDate`) parses ISO `YYYY-M-D` / `YYYY-MM-DD` strings (4+-digit
    positive year, optional trailing `BC`/`AD`, optional leading/trailing ASCII whitespace)
    and `'epoch'` (`1970-01-01`), validating calendar days and PostgreSQL `DATE` bounds,
    and raises `invalid_datetime_format` (`SQLSTATE 22007`) on invalid input.
* **Default `NULL` ordering:** `NULL` sorts as larger than any non-null value
  (`NULLS LAST` for `ASC`, `NULLS FIRST` for `DESC`), set explicitly on every
  `SortKey` by the conformance front end.

Known gaps from PostgreSQL (`SPEC.md` §5, §6.3):

* **`REAL` is evaluated as `float8` (deliberate M2 simplification).**
  PostgreSQL types both `REAL` and `FLOAT4` as 32-bit IEEE-754 binary32 (`float4`),
  while `FLOAT`, `DOUBLE PRECISION` and `FLOAT8` are 64-bit (`float8`). Explicit
  `FLOAT4` uses `.float4` (`Float32`, added in M5.12), while the SQL keyword `REAL`
  stays mapped to `.real` (`float8`) in the front end to preserve `sqllogictest`
  compatibility (`conformance/baseline.toml`). *Ceiling:* queries spelling `REAL`
  instead of `FLOAT4` do not reproduce 32-bit rounding or overflows between
  `±3.4e38` and `±1.8e308`. *Upgrade path:* map `REAL` to `.float4` once
  `sqllogictest` baseline expectations are updated.
* **Plan-time constant folding is not modelled.** PostgreSQL evaluates constant
  subexpressions when it plans a query (manual §4.2.14, §9.18.1), so it fails on
  `SELECT COALESCE(x, 1/0) FROM u` with no `NULL` in `x`, or on `SELECT 1/0 FROM e`
  with `e` empty, where `exec` returns rows; `exec` evaluates an expression only
  where `SPEC.md` §6.3 does.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

open Dialects

/-- Session environment for `Postgres` (`SPEC.md` §5, PostgreSQL manual §8.5.3). -/
structure Env where
  /-- Session time zone offset east of UTC in seconds (default `0` = UTC). PG manual §8.5.3. -/
  tzOffsetSec : Int := 0
  deriving DecidableEq, Repr

/-- The column types of `Postgres`: 64-bit `int` (`bigint`/`int8`), `text`,
`bool`, 16-bit `int2` (`smallint`), 32-bit `int4` (`integer`/`int`), 32-bit IEEE-754 `float4`,
64-bit IEEE-754 `real` (`float8`), blank-padded character strings `bpchar` (`CHAR(n)`),
exact decimals `numeric` (`NUMERIC`/`DECIMAL`), and temporal types `date`, `time`
(without time zone), `timestamp` (without time zone), `timestamptz` (with time zone),
and `interval`. -/
inductive Ty where
  | int
  | text
  | bool
  | int2
  | int4
  | float4
  | real
  | bpchar
  | numeric
  | date
  | time
  | timestamp
  | timestamptz
  | interval
  deriving DecidableEq, Repr

/-- Canonical wire-protocol name for a `Postgres.Ty`. -/
def Ty.name : Ty → String
  | .int => "int"
  | .int2 => "int2"
  | .int4 => "int4"
  | .text => "text"
  | .bool => "bool"
  | .float4 => "float4"
  | .real => "real"
  | .bpchar => "bpchar"
  | .numeric => "numeric"
  | .date => "date"
  | .time => "time"
  | .timestamp => "timestamp"
  | .timestamptz => "timestamptz"
  | .interval => "interval"

/-- Parse a canonical wire-protocol `Postgres.Ty` name. -/
def Ty.ofName? : String → Option Ty
  | "int" => some .int
  | "int2" => some .int2
  | "int4" => some .int4
  | "text" => some .text
  | "bool" => some .bool
  | "float4" => some .float4
  | "real" => some .real
  | "bpchar" => some .bpchar
  | "numeric" => some .numeric
  | "date" => some .date
  | "time" => some .time
  | "timestamp" => some .timestamp
  | "timestamptz" => some .timestamptz
  | "interval" => some .interval
  | _ => none

/-- Non-null values: 64-bit integers, strings, Booleans, 16-bit integers, 32-bit integers,
32-bit IEEE-754 floats, 64-bit IEEE-754 floats, blank-padded strings, exact decimals,
proleptic Gregorian days since `2000-01-01`, microseconds since `00:00:00` (`time`),
microseconds since `2000-01-01 00:00:00` (`timestamp`), UTC microseconds since
`2000-01-01 00:00:00+00` (`timestamptz`), and intervals. -/
def Val : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int2 => Int16
  | .int4 => Int32
  | .float4 => Float32
  | .real => Float
  | .bpchar => String
  | .numeric => Numeric
  | .date => Int
  | .time => Int
  | .timestamp => Int
  | .timestamptz => Int
  | .interval => Interval

instance valDecEq : (t : Ty) → DecidableEq (Val t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int2 => inferInstanceAs (DecidableEq Int16)
  | .int4 => inferInstanceAs (DecidableEq Int32)
  | .float4 => float32DecEq
  | .real => floatDecEq
  | .bpchar => inferInstanceAs (DecidableEq String)
  | .numeric => inferInstanceAs (DecidableEq Numeric)
  | .date => inferInstanceAs (DecidableEq Int)
  | .time => inferInstanceAs (DecidableEq Int)
  | .timestamp => inferInstanceAs (DecidableEq Int)
  | .timestamptz => inferInstanceAs (DecidableEq Int)
  | .interval => inferInstanceAs (DecidableEq Interval)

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

/-- Exact order- and equality-preserving key for IEEE-754 binary32 matching
PostgreSQL `float4` (`SPEC.md` §5, PostgreSQL manual §8.1.3):
* `-Infinity` maps to `-0x7f800000`;
* negative finite values map to `-(magnitude bits)`, strictly increasing toward `0`;
* both `-0.0` and `+0.0` map to `0`;
* positive finite values map to `+(magnitude bits)`, strictly increasing;
* `+Infinity` maps to `+0x7f800000`;
* every `NaN` maps to `2^32`, strictly greater than `+Infinity` and equal to every `NaN`. -/
def float4OrderKey (x : Float32) : Int :=
  let bits := x.toBits
  let mag := bits &&& 0x7fffffff
  let exp := (bits >>> 23) &&& 0xff
  let frac := bits &&& 0x7fffff
  if exp == 0xff && frac != 0 then (2 : Int) ^ 32
  else if mag == 0 then 0
  else if (bits >>> 31) == 0 then Int.ofNat mag.toNat
  else -(Int.ofNat mag.toNat)

/-- Grouping-key type: value identity for `int`, `text`, `bool`, `int2`, `int4`, `date`, `time`,
`timestamp`; `float4OrderKey` / `realOrderKey` (`Int`) for `float4` / `real` (identifying `-0.0`
with `+0.0` and all `NaN`s); `stripTrailingSpaces` (`String`) for `bpchar`; `Numeric.normalize`
(`Numeric`) for `numeric` (identifying `1.0` with `1.00`); and `intervalKey` (`Int`) for `interval`
(identifying `1 day` with `24 hours`). -/
def GKey : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int2 => Int16
  | .int4 => Int32
  | .float4 => Int
  | .real => Int
  | .bpchar => String
  | .numeric => Numeric
  | .date => Int
  | .time => Int
  | .timestamp => Int
  | .timestamptz => Int
  | .interval => Int

instance keyDecEq : (t : Ty) → DecidableEq (GKey t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int2 => inferInstanceAs (DecidableEq Int16)
  | .int4 => inferInstanceAs (DecidableEq Int32)
  | .float4 => inferInstanceAs (DecidableEq Int)
  | .real => inferInstanceAs (DecidableEq Int)
  | .bpchar => inferInstanceAs (DecidableEq String)
  | .numeric => inferInstanceAs (DecidableEq Numeric)
  | .date => inferInstanceAs (DecidableEq Int)
  | .time => inferInstanceAs (DecidableEq Int)
  | .timestamp => inferInstanceAs (DecidableEq Int)
  | .timestamptz => inferInstanceAs (DecidableEq Int)
  | .interval => inferInstanceAs (DecidableEq Int)

/-- The grouping key of a non-null value. -/
def gkey : (t : Ty) → Val t → GKey t
  | .int, v => v
  | .text, v => v
  | .bool, v => v
  | .int2, v => v
  | .int4, v => v
  | .float4, v => float4OrderKey v
  | .real, v => realOrderKey v
  | .bpchar, v => stripTrailingSpaces v
  | .numeric, v => Numeric.normalize v
  | .date, v => v
  | .time, v => v
  | .timestamp, v => v
  | .timestamptz, v => v
  | .interval, v => intervalKey v

/-- Ordering of non-null values: integers numerically, text by code point (`C`
collation), `FALSE` before `TRUE`, `float4`/`real` by `float4OrderKey`/`realOrderKey`
(`-Inf < finite < +Inf < NaN`, `-0.0 = +0.0`), and `bpchar` by code point after stripping
trailing ASCII spaces. -/
def cmp : (t : Ty) → Val t → Val t → Ordering
  | .int, x, y => compare (Int64.toInt x) (Int64.toInt y)
  | .text, x, y => cmpText (String.toList x) (String.toList y)
  | .bool, x, y => compare (α := Bool) x y
  | .int2, x, y => compare (Int16.toInt x) (Int16.toInt y)
  | .int4, x, y => compare (Int32.toInt x) (Int32.toInt y)
  | .float4, x, y => compare (float4OrderKey x) (float4OrderKey y)
  | .real, x, y => compare (realOrderKey x) (realOrderKey y)
  | .bpchar, x, y => cmpText (String.toList (stripTrailingSpaces x)) (String.toList (stripTrailingSpaces y))
  | .numeric, x, y => cmpNumeric x y
  | .date, (x : Int), (y : Int) => compare x y
  | .time, (x : Int), (y : Int) => compare x y
  | .timestamp, (x : Int), (y : Int) => compare x y
  | .timestamptz, (x : Int), (y : Int) => compare x y
  | .interval, x, y => compare (intervalKey x) (intervalKey y)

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
  | abs : Op [.int] .int
  | abs4 : Op [.int4] .int4
  | absR : Op [.real] .real
  | absN : Op [.numeric] .numeric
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
  /-- Unary plus on `numeric`. -/
  | posN : Op [.numeric] .numeric
  /-- Unary minus on `numeric`. -/
  | negN : Op [.numeric] .numeric
  /-- `+` on `numeric`. -/
  | addN : Op [.numeric, .numeric] .numeric
  /-- `-` on `numeric`. -/
  | subN : Op [.numeric, .numeric] .numeric
  /-- `*` on `numeric`. -/
  | mulN : Op [.numeric, .numeric] .numeric
  /-- `/` on `numeric`. -/
  | divN : Op [.numeric, .numeric] .numeric
  /-- `%` on `numeric`. -/
  | modN : Op [.numeric, .numeric] .numeric
  /-- Widening cast `int4 → numeric`. -/
  | int4ToNumeric : Op [.int4] .numeric
  /-- Widening cast `int → numeric`. -/
  | intToNumeric : Op [.int] .numeric
  /-- Widening cast `numeric → real` (`float8`). -/
  | numericToReal : Op [.numeric] .real
  /-- Narrowing cast `numeric → int4` (round half away from zero, checked for 32-bit range). -/
  | numericToInt4 : Op [.numeric] .int4
  /-- Narrowing cast `numeric → int` (round half away from zero, checked for 64-bit range). -/
  | numericToInt : Op [.numeric] .int
  /-- Cast `real → numeric` (`DBL_DIG = 15` significant digits, preserving `NaN`/`±Infinity`; `opErrorFree = true`). -/
  | realToNumeric : Op [.real] .numeric
  /-- Precision/scale cast `NUMERIC(p, s)` (round half away from zero to scale `s`, checked). -/
  | castNumeric (p s : Nat) : Op [.numeric] .numeric
  /-- Widening cast `date → timestamp` (midnight `00:00:00`). -/
  | dateToTimestamp : Op [.date] .timestamp
  /-- Narrowing cast `timestamp → date` (floor division by microseconds per day). -/
  | timestampToDate : Op [.timestamp] .date
  /-- `date + interval → timestamp`. -/
  | dateAddInterval : Op [.date, .interval] .timestamp
  /-- `date - interval → timestamp`. -/
  | dateSubInterval : Op [.date, .interval] .timestamp
  /-- `timestamp + interval → timestamp`. -/
  | timestampAddInterval : Op [.timestamp, .interval] .timestamp
  /-- `timestamp - interval → timestamp`. -/
  | timestampSubInterval : Op [.timestamp, .interval] .timestamp
  /-- `date + int4 → date` (add days). -/
  | dateAddInt4 : Op [.date, .int4] .date
  /-- `date - int4 → date` (subtract days). -/
  | dateSubInt4 : Op [.date, .int4] .date
  /-- `date - date → int4` (difference in days, checked for 32-bit range). -/
  | dateSubDate : Op [.date, .date] .int4
  /-- Unary `-` on `interval`. -/
  | negIntervalOp : Op [.interval] .interval
  /-- `+` on `interval`. -/
  | addInterval : Op [.interval, .interval] .interval
  /-- `-` on `interval`. -/
  | subInterval : Op [.interval, .interval] .interval
  /-- `EXTRACT(p FROM date) → numeric`. -/
  | extractDate (p : DatePart) : Op [.date] .numeric
  /-- `EXTRACT(p FROM timestamp) → numeric`. -/
  | extractTimestamp (p : DatePart) : Op [.timestamp] .numeric
  /-- `LIKE` on text with default escape `'\\'` (PostgreSQL manual §9.7.1, `C` collation). -/
  | like : Op [.text, .text] .bool
  /-- `bpchar LIKE text` with default escape `'\\'`: preserves trailing ASCII spaces on the
  `CHAR(n)` target (PostgreSQL `bpcharlike`, `src/backend/utils/adt/like.c`). -/
  | likeBpchar : Op [.bpchar, .text] .bool
  /-- `LIKE ... ESCAPE` on text (PostgreSQL manual §9.7.1, `C` collation). -/
  | likeEscape : Op [.text, .text, .text] .bool
  /-- `bpchar LIKE text ESCAPE text`: preserves trailing ASCII spaces on the `CHAR(n)` target. -/
  | likeBpcharEscape : Op [.bpchar, .text, .text] .bool
  /-- `SUBSTRING(s FROM start)` on text (PostgreSQL manual §9.4, 1-based indexing). -/
  | substringFrom : Op [.text, .int4] .text
  /-- `SUBSTRING(s FROM start FOR len)` on text (PostgreSQL manual §9.4, 1-based indexing). -/
  | substringFromFor : Op [.text, .int4, .int4] .text
  /-- Explicit cast `text → date` (PostgreSQL `date_in`, ISO `YYYY-M-D` / `YYYY-MM-DD`). -/
  | textToDate : Op [.text] .date
  /-- `ROUND(numeric) → numeric` (round half away from zero to scale 0, PostgreSQL §9.3). -/
  | roundN1 : Op [.numeric] .numeric
  /-- `ROUND(numeric, int4) → numeric` (round half away from zero to `s` decimal places, PostgreSQL §9.3). -/
  | roundN2 : Op [.numeric, .int4] .numeric
  /-- `ROUND(real) → real` (round half to even, PostgreSQL `dround`, §9.3). -/
  | roundR1 : Op [.real] .real
  /-- `UPPER(text) → text` (ASCII `C` collation, PostgreSQL §9.4). -/
  | upper : Op [.text] .text
  /-- `LOWER(text) → text` (ASCII `C` collation, PostgreSQL §9.4). -/
  | lower : Op [.text] .text
  /-- Unary plus on 16-bit integers (`int2`). -/
  | pos2 : Op [.int2] .int2
  /-- Unary minus on 16-bit integers (`int2`). -/
  | neg2 : Op [.int2] .int2
  /-- `ABS` on 16-bit integers (`int2`). -/
  | abs2 : Op [.int2] .int2
  /-- `+` on 16-bit integers (`int2`). -/
  | add2 : Op [.int2, .int2] .int2
  /-- `-` on 16-bit integers (`int2`). -/
  | sub2 : Op [.int2, .int2] .int2
  /-- `*` on 16-bit integers (`int2`). -/
  | mul2 : Op [.int2, .int2] .int2
  /-- `/` on 16-bit integers (`int2`). -/
  | div2 : Op [.int2, .int2] .int2
  /-- `%` on 16-bit integers (`int2`). -/
  | mod2 : Op [.int2, .int2] .int2
  /-- Widening cast `int2 → int4`. -/
  | int2ToInt4 : Op [.int2] .int4
  /-- Widening cast `int2 → int` (`int8`). -/
  | int2ToInt : Op [.int2] .int
  /-- Widening cast `int2 → numeric`. -/
  | int2ToNumeric : Op [.int2] .numeric
  /-- Widening cast `int2 → real` (`float8`). -/
  | int2ToReal : Op [.int2] .real
  /-- Narrowing cast `int4 → int2` (checked for 16-bit range). -/
  | int4ToInt2 : Op [.int4] .int2
  /-- Narrowing cast `int → int2` (checked for 16-bit range). -/
  | intToInt2 : Op [.int] .int2
  /-- Narrowing cast `numeric → int2` (round half away from zero, checked for 16-bit range). -/
  | numericToInt2 : Op [.numeric] .int2
  /-- Narrowing cast `real → int2` (round-half-to-even, checked for 16-bit range). -/
  | realToInt2 : Op [.real] .int2
  /-- Unary plus on 32-bit floats (`float4`). -/
  | posF4 : Op [.float4] .float4
  /-- Unary minus on 32-bit floats (`float4`). -/
  | negF4 : Op [.float4] .float4
  /-- `ABS` on 32-bit floats (`float4`). -/
  | absF4 : Op [.float4] .float4
  /-- `+` on 32-bit floats (`float4`). -/
  | addF4 : Op [.float4, .float4] .float4
  /-- `-` on 32-bit floats (`float4`). -/
  | subF4 : Op [.float4, .float4] .float4
  /-- `*` on 32-bit floats (`float4`). -/
  | mulF4 : Op [.float4, .float4] .float4
  /-- `/` on 32-bit floats (`float4`). -/
  | divF4 : Op [.float4, .float4] .float4
  /-- Widening cast `int2 → float4`. -/
  | int2ToFloat4 : Op [.int2] .float4
  /-- Widening cast `int4 → float4`. -/
  | int4ToFloat4 : Op [.int4] .float4
  /-- Widening cast `int → float4`. -/
  | intToFloat4 : Op [.int] .float4
  /-- Widening cast `float4 → real` (`float8`). -/
  | float4ToReal : Op [.float4] .real
  /-- Cast `float4 → numeric` (`FLT_DIG = 6` significant digits, preserving `NaN`/`±Infinity`). -/
  | float4ToNumeric : Op [.float4] .numeric
  /-- Narrowing cast `real → float4` (checked for overflow and underflow, PostgreSQL `dtof`). -/
  | realToFloat4 : Op [.real] .float4
  /-- Checked cast `numeric → float4` (checked for overflow and underflow, PostgreSQL `numeric_float4`). -/
  | numericToFloat4 : Op [.numeric] .float4
  /-- Narrowing cast `float4 → int2` (round-half-to-even, checked for 16-bit range). -/
  | float4ToInt2 : Op [.float4] .int2
  /-- Narrowing cast `float4 → int4` (round-half-to-even, checked for 32-bit range). -/
  | float4ToInt4 : Op [.float4] .int4
  /-- Narrowing cast `float4 → int` (round-half-to-even, checked for 64-bit range). -/
  | float4ToInt : Op [.float4] .int
  /-- Explicit cast `timestamp → time` (time-of-day modulo 24h, PostgreSQL `timestamp_time`). -/
  | timestampToTime : Op [.timestamp] .time
  /-- Explicit cast `time → interval` (`⟨0, 0, t⟩`, PostgreSQL `time_interval`). -/
  | timeToInterval : Op [.time] .interval
  /-- Explicit cast `interval → time` (`iv.usec mod 24h`, PostgreSQL `interval_time`). -/
  | intervalToTime : Op [.interval] .time
  /-- `date + time → timestamp` (range-checked, PostgreSQL `datetime_timestamp`). -/
  | dateAddTime : Op [.date, .time] .timestamp
  /-- `time + date → timestamp` (commutative, range-checked, PostgreSQL `timedate_pl`). -/
  | timeAddDate : Op [.time, .date] .timestamp
  /-- `time - time → interval` (`⟨0, 0, x - y⟩`, PostgreSQL `time_mi_time`). -/
  | timeSubTime : Op [.time, .time] .interval
  /-- `time + interval → time` (mod 24h, wrapping int64 microsecond add, PostgreSQL `time_pl_interval`). -/
  | timeAddInterval : Op [.time, .interval] .time
  /-- `interval + time → time` (commutative, PostgreSQL `interval_pl_time`). -/
  | intervalAddTime : Op [.interval, .time] .time
  /-- `time - interval → time` (mod 24h, wrapping int64 microsecond sub, PostgreSQL `time_mi_interval`). -/
  | timeSubInterval : Op [.time, .interval] .time
  /-- `EXTRACT(p FROM time) → numeric` (`hour`/`minute`/`second` succeed; date parts error). -/
  | extractTime (p : DatePart) : Op [.time] .numeric
  /-- Widening cast `timestamp → timestamptz` (interprets wall-clock in session time zone). -/
  | timestampToTimestamptz : Op [.timestamp] .timestamptz
  /-- Narrowing cast `timestamptz → timestamp` (converts UTC instant to session wall-clock). -/
  | timestamptzToTimestamp : Op [.timestamptz] .timestamp
  /-- Widening cast `date → timestamptz` (local midnight in session time zone). -/
  | dateToTimestamptz : Op [.date] .timestamptz
  /-- Narrowing cast `timestamptz → date` (calendar date in session time zone). -/
  | timestamptzToDate : Op [.timestamptz] .date
  /-- Narrowing cast `timestamptz → time` (time-of-day modulo 24h in session time zone). -/
  | timestamptzToTime : Op [.timestamptz] .time
  /-- `timestamptz + interval → timestamptz` (calendar arithmetic in session time zone). -/
  | timestamptzAddInterval : Op [.timestamptz, .interval] .timestamptz
  /-- `interval + timestamptz → timestamptz` (commutative, calendar arithmetic in session time zone). -/
  | intervalAddTimestamptz : Op [.interval, .timestamptz] .timestamptz
  /-- `timestamptz - interval → timestamptz` (calendar arithmetic in session time zone). -/
  | timestamptzSubInterval : Op [.timestamptz, .interval] .timestamptz
  /-- `timestamptz - timestamptz → interval` (UTC difference justified to days + µs). -/
  | timestamptzSub : Op [.timestamptz, .timestamptz] .interval
  /-- `EXTRACT(p FROM timestamptz) → numeric` (in session time zone; all 9 `DatePart`s valid). -/
  | extractTimestamptz (p : DatePart) : Op [.timestamptz] .numeric
  deriving DecidableEq

/-- An integer result, or an error if it is outside the 64-bit range. -/
def checked (r : Int) : Except Unit (Option Int64) :=
  if Int64.minValue.toInt ≤ r ∧ r ≤ Int64.maxValue.toInt then .ok (some (Int64.ofInt r))
  else .error ()

/-- An integer result, or an error if it is outside the 32-bit range (`int4`). -/
def checked4 (r : Int) : Except Unit (Option Int32) :=
  if Int32.minValue.toInt ≤ r ∧ r ≤ Int32.maxValue.toInt then .ok (some (Int32.ofInt r))
  else .error ()

/-- An integer result, or an error if it is outside the 16-bit range (`int2`). -/
def checked2 (r : Int) : Except Unit (Option Int16) :=
  if Int16.minValue.toInt ≤ r ∧ r ≤ Int16.maxValue.toInt then .ok (some (Int16.ofInt r))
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

/-- 16-bit integer division (`int2div`). -/
def divInt2 (x y : Int16) : Except Unit (Option Int16) :=
  if y.toInt = 0 then .error () else checked2 (x.toInt.tdiv y.toInt)

/-- 16-bit integer remainder (`int2mod`). -/
def modInt2 (x y : Int16) : Except Unit (Option Int16) :=
  if y.toInt = 0 then .error () else checked2 (x.toInt.tmod y.toInt)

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

/-- Whether a `Float32` is `+0.0` or `-0.0`. -/
def float4IsZero (x : Float32) : Bool :=
  (x.toBits &&& 0x7fffffff) == 0

/-- Checked `float4` addition (`float4_pl` in PostgreSQL `float.c`): finite
inputs that overflow to `±Infinity` raise `numeric_value_out_of_range`. -/
def addFloat4 (x y : Float32) : Except Unit (Option Float32) :=
  let r := x + y
  if r.isInf && !x.isInf && !y.isInf then .error () else .ok (some r)

/-- Checked `float4` subtraction (`float4_mi` in PostgreSQL `float.c`). -/
def subFloat4 (x y : Float32) : Except Unit (Option Float32) :=
  let r := x - y
  if r.isInf && !x.isInf && !y.isInf then .error () else .ok (some r)

/-- Checked `float4` multiplication (`float4_mul` in PostgreSQL `float.c`):
overflow from finite inputs or underflow from non-zero inputs raises an error. -/
def mulFloat4 (x y : Float32) : Except Unit (Option Float32) :=
  let r := x * y
  if r.isInf && !x.isInf && !y.isInf then .error ()
  else if float4IsZero r && !float4IsZero x && !float4IsZero y then .error ()
  else .ok (some r)

/-- Checked `float4` division (`float4_div` in PostgreSQL `float.c`): division
by zero (with non-`NaN` dividend), overflow from finite inputs, or underflow
from non-zero finite dividend with finite divisor raises an error. -/
def divFloat4 (x y : Float32) : Except Unit (Option Float32) :=
  if float4IsZero y && !x.isNaN then .error ()
  else
    let r := x / y
    if r.isInf && !x.isInf then .error ()
    else if float4IsZero r && !float4IsZero x && !y.isInf then .error ()
    else .ok (some r)

/-- Checked `float8 → float4` narrowing cast (`dtof` in PostgreSQL `float.c`):
preserves `NaN`, `±Infinity`, and `±0.0`; raises `numeric_value_out_of_range`
(`SQLSTATE 22003`) on overflow to `±Infinity` or underflow from non-zero finite to `±0.0`. -/
def evalRealToFloat4 (x : Float) : Except Unit (Option Float32) :=
  if x.isNaN || x.isInf || floatIsZero x then .ok (some x.toFloat32)
  else
    let r := x.toFloat32
    if r.isInf || float4IsZero r then .error ()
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

/-- Evaluate `SUBSTRING(s FROM start)` (PostgreSQL manual §9.4, 1-based character indexing).
Non-positive `start` clamps to `1`. -/
def evalSubstringFrom (s : String) (start : Int32) : Except Unit (Option String) :=
  let lo : Int := max 1 start.toInt
  .ok (some (String.ofList (s.toList.drop (lo - 1).toNat)))

/-- Evaluate `SUBSTRING(s FROM start FOR len)` (PostgreSQL manual §9.4, 1-based character
indexing). Negative `len` raises `substring error: negative substring length not allowed`
(`SQLSTATE 22011`). -/
def evalSubstringFromFor (s : String) (start len : Int32) : Except Unit (Option String) :=
  if len.toInt < 0 then .error ()
  else
    let lo : Int := max 1 start.toInt
    let hi : Int := start.toInt + len.toInt - 1
    if hi < lo then .ok (some "")
    else
      let startIdx : Nat := (lo - 1).toNat
      let count : Nat := (hi - lo + 1).toNat
      .ok (some (String.ofList ((s.toList.drop startIdx).take count)))

/-- Evaluate `ROUND(x)` on IEEE-754 `float8`: rounds to nearest integer, ties to even
(PostgreSQL `dround`, manual §9.3). `NaN`, `±Infinity`, and finite values with `|x| ≥ 2^52`
are returned unchanged; values in `(-0.5, 0.0]` preserve `-0.0`. -/
def evalRoundR1 (x : Float) : Float :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  if expBits == 0x7ff then x
  else if expBits == 0 then if sign then -0.0 else 0.0
  else
    let e : Int := (expBits : Int) - 1023
    if e ≥ 52 then x
    else
      match floatToIntEven x with
      | some 0 => if sign then -0.0 else 0.0
      | some n => Float.ofInt n
      | none => x

/-- The row type of `evalOp`'s arguments. -/
abbrev Args (ts : List Ty) := HList (fun t => Option (Val t)) ts

abbrev strict1 {a r : Ty} := @Dialects.strict1 Ty Val a r
abbrev strict2 {a b r : Ty} := @Dialects.strict2 Ty Val a b r
abbrev strict3 {a b c r : Ty} := @Dialects.strict3 Ty Val a b c r
abbrev sumCountInt {t : Ty} := @Dialects.sumCountInt Ty Val t

/-- A strict binary 64-bit integer function. -/
def int2 (f : Int64 → Int64 → Except Unit (Option Int64)) :
    Args [.int, .int] → Except Unit (Option (Val .int)) :=
  strict2 (a := .int) (b := .int) (r := .int) f

/-- A strict binary 32-bit integer function. -/
def int4_2 (f : Int32 → Int32 → Except Unit (Option Int32)) :
    Args [.int4, .int4] → Except Unit (Option (Val .int4)) :=
  strict2 (a := .int4) (b := .int4) (r := .int4) f

/-- A strict binary 16-bit integer function. -/
def int2_2 (f : Int16 → Int16 → Except Unit (Option Int16)) :
    Args [.int2, .int2] → Except Unit (Option (Val .int2)) :=
  strict2 (a := .int2) (b := .int2) (r := .int2) f

/-- A strict binary floating-point function (`float8`). -/
def real2 (f : Float → Float → Except Unit (Option Float)) :
    Args [.real, .real] → Except Unit (Option (Val .real)) :=
  strict2 (a := .real) (b := .real) (r := .real) f

/-- A strict binary 32-bit floating-point function (`float4`). -/
def float4_2 (f : Float32 → Float32 → Except Unit (Option Float32)) :
    Args [.float4, .float4] → Except Unit (Option (Val .float4)) :=
  strict2 (a := .float4) (b := .float4) (r := .float4) f

/-- A strict binary `numeric` function. -/
def num2 (f : Numeric → Numeric → Except Unit (Option Numeric)) :
    Args [.numeric, .numeric] → Except Unit (Option (Val .numeric)) :=
  strict2 (a := .numeric) (b := .numeric) (r := .numeric) f

/-- A comparison: `TRUE` when `cmp` returns one of the accepted orderings. -/
def compareBy (t : Ty) (accept : Ordering → Bool) : Args [t, t] → Except Unit (Option Bool) :=
  strict2 (r := .bool) fun x y => .ok (some (accept (cmp t x y)))

/-- The meaning of each scalar function. -/
def evalOp {args : List Ty} {ret : Ty} (env : Env) : Op args ret → Args args →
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
  | .abs, xs => strict1 (a := .int) (r := .int) (fun x => checked (Int.ofNat x.toInt.natAbs)) xs
  | .abs4, xs => strict1 (a := .int4) (r := .int4) (fun x => checked4 (Int.ofNat x.toInt.natAbs)) xs
  | .absR, xs => strict1 (a := .real) (r := .real) (fun (x : Float) => .ok (some x.abs)) xs
  | .absN, xs =>
    strict1 (a := .numeric) (r := .numeric) (fun x => .ok (some (absNumeric x))) xs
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
  | .posN, .cons x .nil => .ok x
  | .negN, xs =>
    strict1 (a := .numeric) (r := .numeric) (fun x => .ok (some (negNumeric x))) xs
  | .addN, xs => num2 (fun x y => checkedNumeric (addNumeric x y)) xs
  | .subN, xs => num2 (fun x y => checkedNumeric (subNumeric x y)) xs
  | .mulN, xs => num2 (fun x y => checkedNumeric (mulNumeric x y)) xs
  | .divN, xs => num2 divNumeric xs
  | .modN, xs => num2 modNumeric xs
  | .int4ToNumeric, xs =>
    strict1 (a := .int4) (r := .numeric) (fun x => .ok (some (.finite x.toInt 0))) xs
  | .intToNumeric, xs =>
    strict1 (a := .int) (r := .numeric) (fun x => .ok (some (.finite x.toInt 0))) xs
  | .numericToReal, xs =>
    strict1 (a := .numeric) (r := .real) evalNumericToReal xs
  | .numericToInt4, xs =>
    strict1 (a := .numeric) (r := .int4)
      (fun x => match x with
        | .finite c s => checked4 (roundHalfAwayFromZero c (10 ^ s))
        | .posInf | .negInf | .nan => .error ()) xs
  | .numericToInt, xs =>
    strict1 (a := .numeric) (r := .int)
      (fun x => match x with
        | .finite c s => checked (roundHalfAwayFromZero c (10 ^ s))
        | .posInf | .negInf | .nan => .error ()) xs
  | .realToNumeric, xs =>
    strict1 (a := .real) (r := .numeric) (fun x => .ok (some (floatToNumeric x))) xs
  | .castNumeric p s, xs =>
    strict1 (a := .numeric) (r := .numeric) (evalCastNumeric p s) xs
  | .dateToTimestamp, xs =>
    strict1 (a := .date) (r := .timestamp) (fun (d : Int) => checkedTimestamp (d * usecPerDay)) xs
  | .timestampToDate, xs =>
    strict1 (a := .timestamp) (r := .date) (fun (ts : Int) => .ok (some (Int.ediv ts usecPerDay))) xs
  | .dateAddInterval, xs =>
    strict2 (a := .date) (b := .interval) (r := .timestamp)
      (fun (d : Int) (iv : Interval) =>
        let ts0 := d * usecPerDay
        if isValidTimestamp ts0 then
          match addIntervalToTimestamp ts0 iv with
          | some ts' => .ok (some ts')
          | none => .error ()
        else .error ()) xs
  | .dateSubInterval, xs =>
    strict2 (a := .date) (b := .interval) (r := .timestamp)
      (fun (d : Int) (iv : Interval) =>
        let ts0 := d * usecPerDay
        let niv := negInterval iv
        if isValidTimestamp ts0 && isValidInterval niv then
          match addIntervalToTimestamp ts0 niv with
          | some ts' => .ok (some ts')
          | none => .error ()
        else .error ()) xs
  | .timestampAddInterval, xs =>
    strict2 (a := .timestamp) (b := .interval) (r := .timestamp)
      (fun (ts : Int) (iv : Interval) =>
        match addIntervalToTimestamp ts iv with
        | some ts' => .ok (some ts')
        | none => .error ()) xs
  | .timestampSubInterval, xs =>
    strict2 (a := .timestamp) (b := .interval) (r := .timestamp)
      (fun (ts : Int) (iv : Interval) =>
        let niv := negInterval iv
        if isValidInterval niv then
          match addIntervalToTimestamp ts niv with
          | some ts' => .ok (some ts')
          | none => .error ()
        else .error ()) xs
  | .dateAddInt4, xs =>
    strict2 (a := .date) (b := .int4) (r := .date)
      (fun (d : Int) (n : Int32) => checkedDate (d + n.toInt)) xs
  | .dateSubInt4, xs =>
    strict2 (a := .date) (b := .int4) (r := .date)
      (fun (d : Int) (n : Int32) => checkedDate (d - n.toInt)) xs
  | .dateSubDate, xs =>
    strict2 (a := .date) (b := .date) (r := .int4)
      (fun (x y : Int) => checked4 (x - y)) xs
  | .negIntervalOp, xs =>
    strict1 (a := .interval) (r := .interval) (fun (iv : Interval) => checkedInterval (negInterval iv)) xs
  | .addInterval, xs =>
    strict2 (a := .interval) (b := .interval) (r := .interval)
      (fun (x y : Interval) => checkedInterval ⟨x.months + y.months, x.days + y.days, x.usec + y.usec⟩) xs
  | .subInterval, xs =>
    strict2 (a := .interval) (b := .interval) (r := .interval)
      (fun (x y : Interval) => checkedInterval ⟨x.months - y.months, x.days - y.days, x.usec - y.usec⟩) xs
  | .extractDate p, xs =>
    strict1 (a := .date) (r := .numeric) (evalExtractDate p) xs
  | .extractTimestamp p, xs =>
    strict1 (a := .timestamp) (r := .numeric) (fun (ts : Int) => .ok (some (evalExtractTimestamp p ts))) xs
  | .like, xs =>
    strict2 (a := .text) (b := .text) (r := .bool) evalLike xs
  | .likeBpchar, xs =>
    strict2 (a := .bpchar) (b := .text) (r := .bool) evalLike xs
  | .likeEscape, xs =>
    strict3 (a := .text) (b := .text) (c := .text) (r := .bool) evalLikeEscape xs
  | .likeBpcharEscape, xs =>
    strict3 (a := .bpchar) (b := .text) (c := .text) (r := .bool) evalLikeEscape xs
  | .substringFrom, xs =>
    strict2 (a := .text) (b := .int4) (r := .text) evalSubstringFrom xs
  | .substringFromFor, xs =>
    strict3 (a := .text) (b := .int4) (c := .int4) (r := .text) evalSubstringFromFor xs
  | .textToDate, xs =>
    strict1 (a := .text) (r := .date) evalTextToDate xs
  | .roundN1, xs =>
    strict1 (a := .numeric) (r := .numeric) (fun x => checkedNumeric (evalRoundN1 x)) xs
  | .roundN2, xs =>
    strict2 (a := .numeric) (b := .int4) (r := .numeric) evalRoundN2 xs
  | .roundR1, xs =>
    strict1 (a := .real) (r := .real) (fun x => .ok (some (evalRoundR1 x))) xs
  | .upper, xs =>
    strict1 (a := .text) (r := .text) (fun s => .ok (some (asciiUpper s))) xs
  | .lower, xs =>
    strict1 (a := .text) (r := .text) (fun s => .ok (some (asciiLower s))) xs
  | .pos2, .cons x .nil => .ok x
  | .neg2, xs => strict1 (a := .int2) (r := .int2) (fun x => checked2 (-x.toInt)) xs
  | .abs2, xs => strict1 (a := .int2) (r := .int2) (fun x => checked2 (Int.ofNat x.toInt.natAbs)) xs
  | .add2, xs => int2_2 (fun x y => checked2 (x.toInt + y.toInt)) xs
  | .sub2, xs => int2_2 (fun x y => checked2 (x.toInt - y.toInt)) xs
  | .mul2, xs => int2_2 (fun x y => checked2 (x.toInt * y.toInt)) xs
  | .div2, xs => int2_2 divInt2 xs
  | .mod2, xs => int2_2 modInt2 xs
  | .int2ToInt4, xs =>
    strict1 (a := .int2) (r := .int4) (fun x => .ok (some (Int32.ofInt x.toInt))) xs
  | .int2ToInt, xs =>
    strict1 (a := .int2) (r := .int) (fun x => .ok (some (Int64.ofInt x.toInt))) xs
  | .int2ToNumeric, xs =>
    strict1 (a := .int2) (r := .numeric) (fun x => .ok (some (.finite x.toInt 0))) xs
  | .int2ToReal, xs =>
    strict1 (a := .int2) (r := .real) (fun x => .ok (some (Float.ofInt x.toInt))) xs
  | .int4ToInt2, xs =>
    strict1 (a := .int4) (r := .int2) (fun x => checked2 x.toInt) xs
  | .intToInt2, xs =>
    strict1 (a := .int) (r := .int2) (fun x => checked2 x.toInt) xs
  | .numericToInt2, xs =>
    strict1 (a := .numeric) (r := .int2)
      (fun x => match x with
        | .finite c s => checked2 (roundHalfAwayFromZero c (10 ^ s))
        | .posInf | .negInf | .nan => .error ()) xs
  | .realToInt2, xs =>
    strict1 (a := .real) (r := .int2) (fun x =>
      match floatToIntEven x with | some n => checked2 n | none => .error ()) xs
  | .posF4, .cons x .nil => .ok x
  | .negF4, xs => strict1 (a := .float4) (r := .float4) (fun (x : Float32) => .ok (some (-x))) xs
  | .absF4, xs => strict1 (a := .float4) (r := .float4) (fun (x : Float32) => .ok (some x.abs)) xs
  | .addF4, xs => float4_2 addFloat4 xs
  | .subF4, xs => float4_2 subFloat4 xs
  | .mulF4, xs => float4_2 mulFloat4 xs
  | .divF4, xs => float4_2 divFloat4 xs
  | .int2ToFloat4, xs =>
    strict1 (a := .int2) (r := .float4) (fun x => .ok (some (Float32.ofInt x.toInt))) xs
  | .int4ToFloat4, xs =>
    strict1 (a := .int4) (r := .float4) (fun x => .ok (some (Float32.ofInt x.toInt))) xs
  | .intToFloat4, xs =>
    strict1 (a := .int) (r := .float4) (fun x => .ok (some (Float32.ofInt x.toInt))) xs
  | .float4ToReal, xs =>
    strict1 (a := .float4) (r := .real) (fun (x : Float32) => .ok (some x.toFloat)) xs
  | .float4ToNumeric, xs =>
    strict1 (a := .float4) (r := .numeric) (fun (x : Float32) => .ok (some (float4ToNumeric x))) xs
  | .realToFloat4, xs =>
    strict1 (a := .real) (r := .float4) evalRealToFloat4 xs
  | .numericToFloat4, xs =>
    strict1 (a := .numeric) (r := .float4) evalNumericToFloat4 xs
  | .float4ToInt2, xs =>
    strict1 (a := .float4) (r := .int2) (fun (x : Float32) =>
      match floatToIntEven x.toFloat with | some n => checked2 n | none => .error ()) xs
  | .float4ToInt4, xs =>
    strict1 (a := .float4) (r := .int4) (fun (x : Float32) =>
      match floatToIntEven x.toFloat with | some n => checked4 n | none => .error ()) xs
  | .float4ToInt, xs =>
    strict1 (a := .float4) (r := .int) (fun (x : Float32) =>
      match floatToIntEven x.toFloat with | some n => checked n | none => .error ()) xs
  | .timestampToTime, xs =>
    strict1 (a := .timestamp) (r := .time) (fun (ts : Int) => .ok (some (Int.emod ts usecPerDay))) xs
  | .timeToInterval, xs =>
    strict1 (a := .time) (r := .interval) (fun (t : Int) => .ok (some ⟨0, 0, t⟩)) xs
  | .intervalToTime, xs =>
    strict1 (a := .interval) (r := .time) (fun (iv : Interval) => .ok (some (Int.emod iv.usec usecPerDay))) xs
  | .dateAddTime, xs =>
    strict2 (a := .date) (b := .time) (r := .timestamp)
      (fun (d : Int) (t : Int) => checkedTimestamp (d * usecPerDay + t)) xs
  | .timeAddDate, xs =>
    strict2 (a := .time) (b := .date) (r := .timestamp)
      (fun (t : Int) (d : Int) => checkedTimestamp (d * usecPerDay + t)) xs
  | .timeSubTime, xs =>
    strict2 (a := .time) (b := .time) (r := .interval)
      (fun (x y : Int) => .ok (some ⟨0, 0, x - y⟩)) xs
  | .timeAddInterval, xs =>
    strict2 (a := .time) (b := .interval) (r := .time)
      (fun (t : Int) (iv : Interval) => .ok (some (evalTimeAddInterval t iv))) xs
  | .intervalAddTime, xs =>
    strict2 (a := .interval) (b := .time) (r := .time)
      (fun (iv : Interval) (t : Int) => .ok (some (evalTimeAddInterval t iv))) xs
  | .timeSubInterval, xs =>
    strict2 (a := .time) (b := .interval) (r := .time)
      (fun (t : Int) (iv : Interval) => .ok (some (evalTimeSubInterval t iv))) xs
  | .extractTime p, xs =>
    strict1 (a := .time) (r := .numeric) (evalExtractTime p) xs
  | .timestampToTimestamptz, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .timestamp) (r := .timestamptz) (fun (ts : Int) => checkedTimestamp (ts - off)) xs
  | .timestamptzToTimestamp, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .timestamptz) (r := .timestamp) (fun (tz : Int) => checkedTimestamp (tz + off)) xs
  | .dateToTimestamptz, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .date) (r := .timestamptz)
      (fun (days : Int) => checkedTimestamp (days * usecPerDay - off)) xs
  | .timestamptzToDate, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .timestamptz) (r := .date)
      (fun (tz : Int) => checkedDate (Int.ediv (tz + off) usecPerDay)) xs
  | .timestamptzToTime, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .timestamptz) (r := .time)
      (fun (tz : Int) => .ok (some (Int.emod (tz + off) usecPerDay))) xs
  | .timestamptzAddInterval, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict2 (a := .timestamptz) (b := .interval) (r := .timestamptz)
      (fun (tz : Int) (iv : Interval) =>
        match addIntervalToTimestamptz off tz iv with
        | some tz' => .ok (some tz')
        | none => .error ()) xs
  | .intervalAddTimestamptz, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict2 (a := .interval) (b := .timestamptz) (r := .timestamptz)
      (fun (iv : Interval) (tz : Int) =>
        match addIntervalToTimestamptz off tz iv with
        | some tz' => .ok (some tz')
        | none => .error ()) xs
  | .timestamptzSubInterval, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict2 (a := .timestamptz) (b := .interval) (r := .timestamptz)
      (fun (tz : Int) (iv : Interval) =>
        let niv := negInterval iv
        if isValidInterval niv then
          match addIntervalToTimestamptz off tz niv with
          | some tz' => .ok (some tz')
          | none => .error ()
        else .error ()) xs
  | .timestamptzSub, xs =>
    strict2 (a := .timestamptz) (b := .timestamptz) (r := .interval)
      (fun (a b : Int) =>
        let diff := a - b
        if Int64.minValue.toInt ≤ diff ∧ diff ≤ Int64.maxValue.toInt then
          checkedInterval ⟨0, diff.tdiv usecPerDay, diff.tmod usecPerDay⟩
        else .error ()) xs
  | .extractTimestamptz p, xs =>
    let off := env.tzOffsetSec * usecPerSec
    strict1 (a := .timestamptz) (r := .numeric)
      (fun (tz : Int) => .ok (some (evalExtractTimestamp p (tz + off)))) xs

/-- Every `Postgres` scalar function is strict. -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Unary plus, `negR`/`absR`/`roundR1`, unary `numeric` ops (`posN`, `negN`, `absN`),
widening casts other than `numericToReal` and `dateToTimestamp`, `timestampToDate`,
`bpchar ↔ text` casts, comparisons, concatenation, date-valid `EXTRACT`, 2-argument
`SUBSTRING`, and `UPPER`/`LOWER` never fail. Binary/rounding `numeric` ops (`addN`, `subN`,
`mulN`, `divN`, `modN`, `roundN1`, `roundN2`, `castNumeric`), temporal range-checked ops
(`dateToTimestamp`, `date ± interval`, `timestamp ± interval`, `date ± int4`, `date - date`,
`interval` unary `-`/`+`/`-`), integer/float arithmetic, narrowing casts, `numericToReal`,
`padBpchar`, `textToDate`, `extractDate` on time-of-day parts, `LIKE`, and 3-argument
`SUBSTRING` can fail. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .neg | .add | .sub | .mul | .div | .mod
  | .neg2 | .add2 | .sub2 | .mul2 | .div2 | .mod2 | .abs2
  | .neg4 | .add4 | .sub4 | .mul4 | .div4 | .mod4 | .abs | .abs4
  | .addF4 | .subF4 | .mulF4 | .divF4
  | .addR | .subR | .mulR | .divR
  | .addN | .subN | .mulN | .divN | .modN
  | .int4ToInt2 | .intToInt2 | .numericToInt2 | .realToInt2
  | .realToFloat4 | .numericToFloat4 | .float4ToInt2 | .float4ToInt4 | .float4ToInt
  | .intToInt4 | .realToInt4 | .realToInt | .padBpchar _
  | .numericToReal | .numericToInt4 | .numericToInt | .castNumeric _ _
  | .dateToTimestamp | .dateAddTime | .timeAddDate
  | .dateAddInterval | .dateSubInterval | .timestampAddInterval | .timestampSubInterval
  | .dateAddInt4 | .dateSubInt4 | .dateSubDate
  | .timestampToTimestamptz | .timestamptzToTimestamp | .dateToTimestamptz | .timestamptzToDate
  | .timestamptzAddInterval | .intervalAddTimestamptz | .timestamptzSubInterval | .timestamptzSub
  | .negIntervalOp | .addInterval | .subInterval
  | .like | .likeBpchar | .likeEscape | .likeBpcharEscape | .substringFromFor
  | .textToDate | .roundN1 | .roundN2 => false
  | .extractDate p => match p with
    | .hour | .minute | .second => false
    | .year | .month | .day | .quarter | .dow | .doy => true
  | .extractTime p => match p with
    | .hour | .minute | .second => true
    | .year | .month | .day | .quarter | .dow | .doy => false
  | .pos | .pos2 | .pos4 | .posF4 | .negF4 | .absF4 | .posR | .negR | .absR
  | .posN | .negN | .absN
  | .int2ToInt4 | .int2ToInt | .int2ToNumeric | .int2ToFloat4 | .int2ToReal
  | .int4ToInt | .int4ToFloat4 | .int4ToReal | .intToFloat4 | .intToReal
  | .int4ToNumeric | .intToNumeric | .float4ToReal | .float4ToNumeric | .realToNumeric
  | .bpcharToText | .textToBpchar
  | .timestampToDate | .timestampToTime | .timestamptzToTime | .timeToInterval | .intervalToTime
  | .timeSubTime | .timeAddInterval | .intervalAddTime | .timeSubInterval
  | .extractTimestamp _ | .extractTimestamptz _
  | .substringFrom
  | .roundR1 | .upper | .lower
  | .lt _ | .le _ | .gt _ | .ge _ | .ne _ | .concat => true

/-- SQL `=` on non-null values coincides with grouping-key equality at every
`Postgres` type (`NaN = NaN` and `-0.0 = +0.0` at `float4`/`real`; trailing ASCII spaces
ignored at `bpchar`; trailing fractional zeros ignored at `numeric`). -/
def evalEq (t : Ty) (x y : Val t) : Except Unit (Option Bool) :=
  .ok (some (decide (gkey t x = gkey t y)))

/-- `gkey` is injective on `int`, `int2`, `int4`, `text`, `bool`, `date`, `time`, and `timestamp`,
but not on `float4`/`real` (`-0.0` and `+0.0` share grouping key `0`), `bpchar` (`'a'` and
`'a '` share grouping key `'a'`), `numeric` (`1.0` and `1.00` share grouping key `1`),
or `interval` (`1 day` and `24 hours` share grouping key `86400000000`). -/
def keyIsId : Ty → Bool
  | .float4 | .real | .bpchar | .numeric | .interval => false
  | .int | .text | .bool | .int2 | .int4 | .date | .time | .timestamp | .timestamptz => true

/-- Statistical aggregate variants (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`,
PostgreSQL manual §9.21, Table 9.60). -/
inductive StatKind where
  | stddevSamp
  | stddevPop
  | varSamp
  | varPop
  deriving DecidableEq, Repr

/-- Aggregate functions of `Postgres` (`SPEC.md` §5):
* `countStar` (`COUNT(*)`) and `count t` (`COUNT(x)`) return 64-bit `int` (`bigint`).
  As a deliberate M2 simplification, `count` wraps via `Int64.ofInt` rather than
  raising overflow at `2^63` rows, so `aggErrorFree` holds for `count`, `min` and `max`.
* `sum4` (`SUM(int4)`) returns 64-bit `int` (`bigint`), checked for 64-bit overflow.
* `sum8` (`SUM(int8)`), `avg4` (`AVG(int4)`), and `avg8` (`AVG(int8)`) compute exact
  unbounded `Int` sums and counts and return exact `Numeric` (matching PostgreSQL manual
  §9.21, Table 9.59), preserving both `aggPermInvariant = true` and `aggErrorFree = true`.
* `sumR` (`SUM(real)`) and `avgR` (`AVG(real)`) accumulate left-to-right with checked
  `float8` arithmetic (`aggPermInvariant = false`, `aggErrorFree = false`).
* `min t` and `max t` return `t` using `cmp t`; `aggPermInvariant` and
  `aggDupInsensitive` hold when `keyIsId t` holds (`int`, `int4`, `text`, `bool`),
  and are `false` on `real` where `-0.0` and `+0.0` compare equal (`cmp = .eq`) yet
  are distinct values.
* `stat4 k`, `stat8 k`, `statN k` (`stddev_samp`, `stddev_pop`, `var_samp`, `var_pop`,
  PostgreSQL manual §9.21, Table 9.60) return exact `Numeric` (matching PostgreSQL):
  `stat4`/`stat8` accumulate exact unbounded `Int` `(sum, sumSq, count)` (`aggPermInvariant = true`,
  `aggErrorFree = true`), while `sumN`/`avgN`/`statN` enforce PostgreSQL's `NUMERIC` bounds
  (`aggPermInvariant = true`, `aggErrorFree = false`). `statR k` on `float8` accumulates
  left-to-right via the Youngs-Cramer online algorithm matching PostgreSQL's `float8_accum`
  (`aggPermInvariant = false`, `aggErrorFree = false`) and returns `real`. All four have
  `aggOnEmpty = none` and `aggDupInsensitive = false`. -/
inductive AggOp : List Ty → Ty → Type where
  | countStar : AggOp [] .int
  | count (t : Ty) : AggOp [t] .int
  | sum2 : AggOp [.int2] .int
  | sum4 : AggOp [.int4] .int
  | sum8 : AggOp [.int] .numeric
  | sumF4 : AggOp [.float4] .float4
  | sumR : AggOp [.real] .real
  | sumN : AggOp [.numeric] .numeric
  | avg2 : AggOp [.int2] .numeric
  | avg4 : AggOp [.int4] .numeric
  | avg8 : AggOp [.int] .numeric
  | avgF4 : AggOp [.float4] .real
  | avgR : AggOp [.real] .real
  | avgN : AggOp [.numeric] .numeric
  | min (t : Ty) : AggOp [t] t
  | max (t : Ty) : AggOp [t] t
  | stat2 (k : StatKind) : AggOp [.int2] .numeric
  | stat4 (k : StatKind) : AggOp [.int4] .numeric
  | stat8 (k : StatKind) : AggOp [.int] .numeric
  | statN (k : StatKind) : AggOp [.numeric] .numeric
  | statF4 (k : StatKind) : AggOp [.float4] .real
  | statR (k : StatKind) : AggOp [.real] .real
  deriving DecidableEq

/-- Left-to-right checked floating-point sum and non-`NULL` count. -/
def sumCountChecked {t : Ty} (add : Val t → Val t → Except Unit (Option (Val t)))
    (xs : List (Args [t])) : Except Unit (Option (Val t × Nat)) :=
  xs.foldlM (init := none) fun acc row =>
    match row with
    | .cons none .nil => .ok acc
    | .cons (some x) .nil =>
      match acc with
      | none => .ok (some (x, 1))
      | some (s, n) => do
        match ← add s x with
        | some r => .ok (some (r, n + 1))
        | none => .error ()

/-- Widen `float4` aggregate argument rows to `float8` (`real`) rows, matching PostgreSQL's
`float4_accum` for `avg(float4)` and statistical aggregates on `float4`. -/
def widenFloat4Args (xs : List (Args [.float4])) : List (Args [.real]) :=
  xs.map fun
    | .cons none .nil => .cons none .nil
    | .cons (some (x : Float32)) .nil => .cons (some x.toFloat) .nil

/-- Exact decimal sum and non-`NULL` count of `numeric` arguments (tail-recursive via `foldl`). -/
def sumCountN (xs : List (Args [.numeric])) : Numeric × Nat :=
  xs.foldl (init := (.finite 0 0, 0)) fun (s, n) row =>
    match row with
    | .cons none .nil => (s, n)
    | .cons (some x) .nil => (addNumeric s x, n + 1)

/-- Exact integer `(sum, sumSq, count)` of non-`NULL` integer-valued arguments
(tail-recursive via `foldl`). -/
def statCountInt {t : Ty} (toInt : Val t → Int) (xs : List (Args [t])) : Int × Int × Nat :=
  xs.foldl (init := (0, 0, 0)) fun (s1, s2, n) row =>
    match row with
    | .cons none .nil => (s1, s2, n)
    | .cons (some x) .nil =>
      let xi := toInt x
      (s1 + xi, s2 + xi * xi, n + 1)

/-- Exact decimal `(sum, sumSq, count)` of non-`NULL` `numeric` arguments
(tail-recursive via `foldl`). -/
def statCountN (xs : List (Args [.numeric])) : Numeric × Numeric × Nat :=
  xs.foldl (init := (.finite 0 0, .finite 0 0, 0)) fun (s1, s2, n) row =>
    match row with
    | .cons none .nil => (s1, s2, n)
    | .cons (some x) .nil => (addNumeric s1 x, addNumeric s2 (mulNumeric x x), n + 1)

/-- Left-to-right Youngs-Cramer online `(sx, sxx, count)` accumulator for non-`NULL` `float8`
arguments, matching PostgreSQL's `float8_accum` (`src/backend/utils/adt/float.c`).
Computes `Sx += x; tmp = x * N - Sx; Sxx += tmp * tmp / (N * (N - 1))`, which avoids
both catastrophic cancellation of `E[X^2] - E[X]^2` and Welford's `mean + delta / n`
rounding drift on large-offset inputs like `[100000003, 100000004, 100000006, 100000007]`,
as well as eager `x * x` underflow/overflow on values such as `1e-200` or repeated `1e160`. -/
def statCountReal (xs : List (Args [.real])) : Except Unit (Option (Float × Float × Nat)) :=
  xs.foldlM (init := none) fun acc row =>
    match row with
    | .cons none .nil => .ok acc
    | .cons (some (x : Float)) .nil =>
      match acc with
      | none =>
        let sxx := if x.isNaN || x.isInf then 0.0 / 0.0 else 0.0
        .ok (some (x, sxx, 1))
      | some (sx, sxx, n) =>
        let n' := n + 1
        if sxx.isNaN || x.isNaN || x.isInf || sx.isInf then
          .ok (some (0.0 / 0.0, 0.0 / 0.0, n'))
        else
          let sx' := sx + x
          if sx'.isInf then .error ()
          else
            let nf := Float.ofNat n'
            let tmp := x * nf - sx'
            if tmp.isInf then .error ()
            else
              let term := tmp * tmp / (nf * Float.ofNat n)
              if term.isInf then .error ()
              else
                let sxx' := sxx + term
                if sxx'.isInf then .error ()
                else .ok (some (sx', sxx', n'))

/-- Finalize a statistical aggregate from non-negative variance `v` (clamping `-0.0`/tiny negative
rounding artifacts to `0.0`). -/
def finalizeStat (k : StatKind) (v : Float) : Float :=
  let v' := if v < 0.0 then 0.0 else v
  match k with
  | .varSamp | .varPop => v'
  | .stddevSamp | .stddevPop => Float.sqrt v'

/-- Finalize an exact `Numeric` statistical aggregate (`var_samp`, `var_pop`, `stddev_samp`,
`stddev_pop`) from numerator `n * sumSq - sum^2` and non-`NULL` count `n`, matching
PostgreSQL's `numeric_stddev_internal` (`src/backend/utils/adt/numeric.c`). -/
def exactStatToNumeric (k : StatKind) (n : Nat) (num : Unit → Numeric) : Option Numeric :=
  if n == 0 then none
  else if n == 1 then
    match k with
    | .varSamp | .stddevSamp => none
    | .varPop | .stddevPop =>
      match num () with
      | .finite _ _ => some (.finite 0 0)
      | .posInf | .negInf | .nan => some .nan
  else
    let numVal := num ()
    match numVal with
    | .finite c _ =>
      if c ≤ 0 then some (.finite 0 0)
      else
        let den : Numeric := match k with
          | .varSamp | .stddevSamp => .finite (Int.ofNat (n * (n - 1))) 0
          | .varPop | .stddevPop => .finite (Int.ofNat (n * n)) 0
        let v := divNumericNonZero numVal den
        match k with
        | .varSamp | .varPop => some v
        | .stddevSamp | .stddevPop => some (sqrtNumeric v)
    | .posInf | .negInf | .nan => some .nan

/-- Statistical aggregate from exact integer `(sum, sumSq, count)` as `Numeric`. -/
def intStatToNumeric (k : StatKind) (s1 s2 : Int) (n : Nat) : Option Numeric :=
  exactStatToNumeric k n fun () => .finite (Int.ofNat n * s2 - s1 * s1) 0

/-- Statistical aggregate from exact `Numeric` `(sum, sumSq, count)` as `Numeric`. -/
def numStatToNumeric (k : StatKind) (s1 s2 : Numeric) (n : Nat) : Option Numeric :=
  exactStatToNumeric k n fun () =>
    let nNum : Numeric := .finite (Int.ofNat n) 0
    subNumeric (mulNumeric nNum s2) (mulNumeric s1 s1)

/-- Statistical aggregate from Youngs-Cramer `float8` `(sx, sxx, count)`. -/
def realStatToReal (k : StatKind) (sx sxx : Float) (n : Nat) : Except Unit (Option Float) :=
  if n == 0 then .ok none
  else if n == 1 then
    match k with
    | .varSamp | .stddevSamp => .ok none
    | .varPop | .stddevPop =>
      if sx.isNaN || sx.isInf || sxx.isNaN then .ok (some (0.0 / 0.0))
      else .ok (some 0.0)
  else if sxx.isNaN then
    .ok (some (0.0 / 0.0))
  else
    let den := match k with
      | .varSamp | .stddevSamp => Float.ofNat (n - 1)
      | .varPop | .stddevPop => Float.ofNat n
    .ok (some (finalizeStat k (sxx / den)))

/-- The meaning of each `Postgres` aggregate function. -/
def evalAgg {args : List Ty} {ret : Ty} (_ : Env) :
    AggOp args ret → List (Args args) → Except Unit (Option (Val ret))
  | .countStar, xs => .ok (some (Int64.ofInt (Int.ofNat xs.length)))
  | .count _, xs => .ok (some (Int64.ofInt (Int.ofNat (countNonNull xs))))
  | .sum2, xs =>
    let (s, n) := sumCountInt (t := .int2) Int16.toInt xs
    if n == 0 then .ok none else checked s
  | .sum4, xs =>
    let (s, n) := sumCountInt (t := .int4) Int32.toInt xs
    if n == 0 then .ok none else checked s
  | .sum8, xs =>
    let (s, n) := sumCountInt (t := .int) Int64.toInt xs
    if n == 0 then .ok none else .ok (some (.finite s 0))
  | .sumF4, xs => do
    match ← sumCountChecked (t := .float4) addFloat4 xs with
    | none => .ok none
    | some (s, _) => .ok (some s)
  | .sumR, xs => do
    match ← sumCountChecked (t := .real) addReal xs with
    | none => .ok none
    | some (s, _) => .ok (some s)
  | .sumN, xs =>
    let (s, n) := sumCountN xs
    if n == 0 then .ok none else checkedNumeric s
  | .avg2, xs =>
    let (s, n) := sumCountInt (t := .int2) Int16.toInt xs
    if n == 0 then .ok none else .ok (some (divNumericNonZero (.finite s 0) (.finite (Int.ofNat n) 0)))
  | .avg4, xs =>
    let (s, n) := sumCountInt (t := .int4) Int32.toInt xs
    if n == 0 then .ok none else .ok (some (divNumericNonZero (.finite s 0) (.finite (Int.ofNat n) 0)))
  | .avg8, xs =>
    let (s, n) := sumCountInt (t := .int) Int64.toInt xs
    if n == 0 then .ok none else .ok (some (divNumericNonZero (.finite s 0) (.finite (Int.ofNat n) 0)))
  | .avgF4, xs => do
    match ← sumCountChecked (t := .real) addReal (widenFloat4Args xs) with
    | none => .ok none
    | some (s, n) => divReal s (Float.ofNat n)
  | .avgR, xs => do
    match ← sumCountChecked (t := .real) addReal xs with
    | none => .ok none
    | some (s, n) => divReal s (Float.ofNat n)
  | .avgN, xs =>
    let (s, n) := sumCountN xs
    if n == 0 then .ok none else checkedNumeric (divNumericNonZero s (.finite (Int.ofNat n) 0))
  | .min t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs)
  | .max t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs)
  | .stat2 k, xs =>
    let (s1, s2, n) := statCountInt (t := .int2) Int16.toInt xs
    .ok (intStatToNumeric k s1 s2 n)
  | .stat4 k, xs =>
    let (s1, s2, n) := statCountInt (t := .int4) Int32.toInt xs
    .ok (intStatToNumeric k s1 s2 n)
  | .stat8 k, xs =>
    let (s1, s2, n) := statCountInt (t := .int) Int64.toInt xs
    .ok (intStatToNumeric k s1 s2 n)
  | .statN k, xs =>
    let (s1, s2, n) := statCountN xs
    match numStatToNumeric k s1 s2 n with
    | none => .ok none
    | some v => checkedNumeric v
  | .statF4 k, xs => do
    match ← statCountReal (widenFloat4Args xs) with
    | none => .ok none
    | some (s1, s2, n) => realStatToReal k s1 s2 n
  | .statR k, xs => do
    match ← statCountReal xs with
    | none => .ok none
    | some (s1, s2, n) => realStatToReal k s1 s2 n

/-- Value of each `Postgres` aggregate on an empty group (`0` for `count`, `NULL` for others). -/
def aggOnEmpty {args : List Ty} {ret : Ty} : AggOp args ret → Option (Val ret)
  | .countStar | .count _ => some (Int64.ofInt 0)
  | .sum2 | .sum4 | .sum8 | .sumF4 | .sumR | .sumN | .avg2 | .avg4 | .avg8 | .avgF4 | .avgR | .avgN
  | .min _ | .max _ | .stat2 _ | .stat4 _ | .stat8 _ | .statN _ | .statF4 _ | .statR _ => none

/-- Whether `evalAgg` is invariant under row permutations. -/
def aggPermInvariant {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sum2 | .sum4 | .sum8 | .sumN | .avg2 | .avg4 | .avg8 | .avgN
  | .stat2 _ | .stat4 _ | .stat8 _ | .statN _ => true
  | .sumF4 | .sumR | .avgF4 | .avgR | .statF4 _ | .statR _ => false
  | .min t | .max t => keyIsId t

/-- Whether `evalAgg` depends only on the set of input rows (insensitive to duplicates and order). -/
def aggDupInsensitive {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .min t | .max t => keyIsId t
  | .countStar | .count _ | .sum2 | .sum4 | .sum8 | .sumF4 | .sumR | .sumN
  | .avg2 | .avg4 | .avg8 | .avgF4 | .avgR | .avgN
  | .stat2 _ | .stat4 _ | .stat8 _ | .statN _ | .statF4 _ | .statR _ => false

/-- Whether `evalAgg` never fails. -/
def aggErrorFree {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sum8 | .avg2 | .avg4 | .avg8 | .min _ | .max _
  | .stat2 _ | .stat4 _ | .stat8 _ => true
  | .sum2 | .sum4 | .sumF4 | .sumR | .sumN | .avgF4 | .avgR | .avgN
  | .statN _ | .statF4 _ | .statR _ => false

/-- Whether a `Postgres` scalar operator is independent of `Env` (timezone) and
safe to constant-fold on literal arguments when `evalOp` succeeds. Every operator
except the 9 timezone-dependent `timestamptz` operations is `Env`-independent. -/
def opEnvIndependent {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .timestampToTimestamptz | .timestamptzToTimestamp | .dateToTimestamptz
  | .timestamptzToDate | .timestamptzToTime | .timestamptzAddInterval
  | .intervalAddTimestamptz | .timestamptzSubInterval | .extractTimestamptz _ => false
  | _ => true

/-- Constant-fold an environment-independent `Postgres` operator on literal
arguments when it succeeds. -/
def constFoldOp {args : List Ty} {ret : Ty} (f : Op args ret) (xs : Args args) :
    Option (Option (Val ret)) :=
  if opEnvIndependent f then
    match evalOp { tzOffsetSec := 0 } f xs with
    | .ok v => some v
    | .error _ => none
  else none

/-- Whether `LIKE ... ESCAPE` is statically error-free given optional literal
pattern and escape-string arguments. -/
def likeEscapeErrorFree (patOpt escOpt : Option (Option String)) : Bool :=
  match patOpt, escOpt with
  | some none, _ | _, some none => true
  | patOpt, some (some escStr) =>
    match escStr.toList with
    | [] => true
    | [c] =>
      match patOpt with
      | some (some pat) => !(compileLikePattern (some c) pat.toList).2
      | _ => false
    | _ :: _ :: _ => false
  | _, none => false

/-- Argument-aware error-freedom for `Postgres` operators whose error condition
depends only on statically known literal arguments:
* `LIKE` / `bpchar LIKE` without a trailing unescaped `\`,
* `LIKE ... ESCAPE` / `bpchar LIKE ... ESCAPE` with empty escape string or
  1-char escape string and non-trailing pattern,
* `SUBSTRING(s FROM start FOR len)` with non-negative `len`,
* integer `div`/`div4`/`div2` with literal divisor `NULL` or `≠ 0 ∧ ≠ -1`,
* integer `mod`/`mod4`/`mod2` with literal divisor `NULL` or `≠ 0`. -/
def opErrorFreeArgs {args : List Ty} {ret : Ty} :
    Op args ret → HList (fun t => Option (Option (Val t))) args → Bool
  | .like, lits | .likeBpchar, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some pat)) .nil) => !(compileLikePattern (some '\\') pat.toList).2
    | .cons _ (.cons none .nil) => false
  | .likeEscape, lits | .likeBpcharEscape, lits =>
    match lits with
    | .cons _ (.cons l₂ (.cons l₃ .nil)) => likeEscapeErrorFree l₂ l₃
  | .substringFromFor, lits =>
    match lits with
    | .cons _ (.cons _ (.cons (some none) .nil)) => true
    | .cons _ (.cons _ (.cons (some (some len)) .nil)) => decide (0 ≤ len.toInt)
    | .cons _ (.cons _ (.cons none .nil)) => false
  | .div, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0 ∧ y.toInt ≠ -1)
    | .cons _ (.cons none .nil) => false
  | .div4, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0 ∧ y.toInt ≠ -1)
    | .cons _ (.cons none .nil) => false
  | .div2, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0 ∧ y.toInt ≠ -1)
    | .cons _ (.cons none .nil) => false
  | .mod, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0)
    | .cons _ (.cons none .nil) => false
  | .mod4, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0)
    | .cons _ (.cons none .nil) => false
  | .mod2, lits =>
    match lits with
    | .cons _ (.cons (some none) .nil) => true
    | .cons _ (.cons (some (some y)) .nil) => decide (y.toInt ≠ 0)
    | .cons _ (.cons none .nil) => false
  | _, _ => false

/-- Whether an operator is `<>` (the Kleene negation of `=`). -/
def isNotEqOp : {t : Ty} → Op [t, t] .bool → Bool
  | _, .ne _ => true
  | _, _ => false

/-- Structural sort key for a non-null `Postgres` value (used by `Expr.sortKey` in
canonicalization and equivalence search; never affects `eval`). -/
def valSortKey : (t : Ty) → Val t → List Nat
  | .int, (v : Int64) => 0 :: intSortKey v.toInt
  | .text, (v : String) => 1 :: strSortKey v
  | .bool, (v : Bool) => [2, if v then 1 else 0]
  | .int2, (v : Int16) => 3 :: intSortKey v.toInt
  | .int4, (v : Int32) => 4 :: intSortKey v.toInt
  | .float4, (v : Float32) => [5, v.toBits.toNat]
  | .real, (v : Float) => [6, v.toBits.toNat]
  | .bpchar, (v : String) => 7 :: strSortKey v
  | .numeric, (v : Numeric) =>
    match v with
    | .finite c s => 8 :: 0 :: s :: intSortKey c
    | .nan => [8, 1]
    | .posInf => [8, 2]
    | .negInf => [8, 3]
  | .date, (v : Int) => 9 :: intSortKey v
  | .time, (v : Int) => 10 :: intSortKey v
  | .timestamp, (v : Int) => 11 :: intSortKey v
  | .timestamptz, (v : Int) => 12 :: intSortKey v
  | .interval, (v : Interval) =>
    13 :: intSortKey v.months ++ intSortKey v.days ++ intSortKey v.usec

/-- Structural sort key for a `Postgres.Op` (used by `Expr.sortKey` in canonicalization
and equivalence search; never affects `eval`). -/
def opSortKey {args : List Ty} {ret : Ty} (f : Op args ret) : List Nat :=
  match f with
  | .lt t | .le t | .gt t | .ge t | .ne t => [f.ctorIdx, t.ctorIdx]
  | .padBpchar n => [f.ctorIdx, n]
  | .castNumeric p s => [f.ctorIdx, p, s]
  | .extractDate p | .extractTimestamp p | .extractTime p | .extractTimestamptz p =>
    [f.ctorIdx, p.ctorIdx]
  | _ => [f.ctorIdx]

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
  Env := Postgres.Env
  Op := Postgres.Op
  opDecEq := inferInstance
  evalOp := Postgres.evalOp
  opStrict := Postgres.opStrict
  opErrorFree := Postgres.opErrorFree
  opErrorFreeArgs := Postgres.opErrorFreeArgs
  constFoldOp := Postgres.constFoldOp
  isNotEqOp := Postgres.isNotEqOp
  AggOp := Postgres.AggOp
  aggOpDecEq := inferInstance
  evalAgg := Postgres.evalAgg
  aggOnEmpty := Postgres.aggOnEmpty
  aggPermInvariant := Postgres.aggPermInvariant
  aggDupInsensitive := Postgres.aggDupInsensitive
  aggErrorFree := Postgres.aggErrorFree
  rankTy := .int
  ofRank n := Int64.ofInt (Int.ofNat n)
  valSortKey := Postgres.valSortKey
  opSortKey := Postgres.opSortKey

end Sqlemma
