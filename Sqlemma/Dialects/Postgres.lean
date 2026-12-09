module

public import Sqlemma.Core.Dialect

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
  - Widening (`int4 → int`, `int4 → numeric`, `int → numeric`, `int4 → real`,
    `int → real`, `numeric → real`) never fails.
  - Narrowing (`int → int4`, `real → int4`, `real → int`, `numeric → int4`,
    `numeric → int`, `real → numeric`) raises `numeric_value_out_of_range`
    (SQLSTATE 22003) on `NaN`, `±Infinity`, or results outside the target signed
    integer range. Float-to-integer casts round to nearest integer, ties to even
    (`rint`, PostgreSQL `dtoi4`/`dtoi8`); numeric-to-integer casts round half
    away from zero (PostgreSQL `numeric_int4`/`numeric_int8`).
* **Exact decimals (`numeric` / `decimal`, PostgreSQL manual §8.1.2, `numeric.c`):**
  represented as `Numeric := ⟨coeff, scale⟩` (`coeff × 10^(-scale)`).
  - `Val .numeric` preserves scale so `1.0` (`⟨10, 1⟩`) and `1.00` (`⟨100, 2⟩`)
    are distinct values, while grouping (`gkey` via `Numeric.normalize`) strips
    trailing fractional zeros and maps any zero to `⟨0, 0⟩`, so `eqIsKeyEq .numeric = true`
    and `keyIsId .numeric = false`.
  - Comparison (`cmp`) compares `a.coeff * 10^b.scale` with `b.coeff * 10^a.scale`
    (matching `gkey` equality).
  - Unary `+`/`-`, `+`, `-` (result scale `max a.scale b.scale`), and `*`
    (result scale `a.scale + b.scale`) are exact and error-free.
  - `/` (`divN`) raises `division_by_zero` (SQLSTATE 22012) on zero divisor,
    else divides to scale `max 16 (a.scale + 4)` (PostgreSQL `select_div_scale`)
    rounding half away from zero.
  - `%` (`modN`) raises `division_by_zero` (SQLSTATE 22012) on zero divisor,
    else computes the exact truncated-division remainder with scale `max a.scale b.scale`.
  - `castNumeric p s` rounds half away from zero to scale `s` and errors if
    `|coeff| ≥ 10^p` (SQLSTATE 22003).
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
    zero to scale `0` (error-free); `round(numeric, int4)` rounds half away from
    zero to `s` decimal places (`scale = max 0 s`, erroring if `|s| > 1000` to
    prevent unbounded decimal expansion); `round(real)` rounds half to even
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
  - `date ± interval` and `timestamp ± interval` add months first with end-of-month
    clamping (e.g., `2024-01-31 + 1 month = 2024-02-29`), then days, then microseconds,
    returning `timestamp`. `date ± int4` adds/subtracts days returning `date`.
    `date - date` returns `int4` (checked for 32-bit signed range).
  - `EXTRACT(field FROM date/timestamp)` returns exact `numeric` (PostgreSQL 14+ §9.9.1).
  - `text → date` (`textToDate`) parses ISO `YYYY-M-D` / `YYYY-MM-DD` strings
    with optional leading/trailing ASCII whitespace, validating month and day,
    and raises `invalid_datetime_format` (`SQLSTATE 22007`) on invalid input.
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
* **Special `numeric` values (`NaN`, `±Infinity`) are deferred (deliberate M5.2 ceiling).**
  `Numeric` models finite decimal values only, so `realToNumeric` raises an error on
  `NaN` and `±Infinity` (and converts finite `float8` values via their exact binary64
  expansion rather than PostgreSQL's shortest-round-trip Ryu decimal). *Upgrade path:*
  extend `Numeric` with `nan`/`posInf`/`negInf` constructors and add Ryu formatting.
* **Plan-time constant folding is not modelled.** PostgreSQL evaluates constant
  subexpressions when it plans a query (manual §4.2.14, §9.18.1), so it fails on
  `SELECT COALESCE(x, 1/0) FROM u` with no `NULL` in `x`, or on `SELECT 1/0 FROM e`
  with `e` empty, where `exec` returns rows; `exec` evaluates an expression only
  where `SPEC.md` §6.3 does.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

/-- An exact decimal number `coeff * 10^(-scale)` (`Postgres` `numeric`/`decimal`,
PostgreSQL manual §8.1.2). `scale` is preserved so `1.0` (`⟨10, 1⟩`) and `1.00`
(`⟨100, 2⟩`) are distinct values with the same grouping key (`keyIsId .numeric = false`).
Special values `NaN` and `±Infinity` are deferred (deliberate M5.2 ceiling). -/
structure Numeric where
  coeff : Int
  scale : Nat
  deriving DecidableEq, Repr

/-- Strip trailing fractional zeros from `(coeff, scale)` by structural recursion on `scale`. -/
def Numeric.normalizeAux (coeff : Int) : Nat → Numeric
  | 0 => ⟨coeff, 0⟩
  | s + 1 =>
    if coeff % 10 == 0 then Numeric.normalizeAux (coeff / 10) s
    else ⟨coeff, s + 1⟩

/-- Canonical grouping key of a `Numeric`: `⟨0, 0⟩` for zero, otherwise the unique
representation with no trailing fractional zeros. -/
def Numeric.normalize (x : Numeric) : Numeric :=
  if x.coeff == 0 then ⟨0, 0⟩
  else Numeric.normalizeAux x.coeff x.scale

/-- Format a `Numeric` as an exact decimal string preserving its `scale` (e.g.
`⟨10, 1⟩ ↦ "1.0"`, `⟨100, 2⟩ ↦ "1.00"`, `⟨-5, 2⟩ ↦ "-0.05"`). Injective on `Numeric`. -/
def Numeric.toString (x : Numeric) : String :=
  if x.scale == 0 then
    Int.repr x.coeff
  else
    let sign := if x.coeff < 0 then "-" else ""
    let mag := x.coeff.natAbs
    let d := 10 ^ x.scale
    let intPart := mag / d
    let fracStr := Nat.repr (mag % d)
    let pad := String.ofList (List.replicate (x.scale - fracStr.length) '0')
    s!"{sign}{intPart}.{pad}{fracStr}"

/-- Exact comparison of two `Numeric` values: compares `a.coeff * 10^b.scale` with
`b.coeff * 10^a.scale`. -/
def cmpNumeric (a b : Numeric) : Ordering :=
  compare (a.coeff * Int.ofNat (10 ^ b.scale)) (b.coeff * Int.ofNat (10 ^ a.scale))

/-- Microseconds per second, minute, hour, and day. -/
def usecPerSec : Int := 1000000
def usecPerMin : Int := 60 * usecPerSec
def usecPerHour : Int := 3600 * usecPerSec
def usecPerDay : Int := 86400 * usecPerSec

/-- A PostgreSQL `INTERVAL` value with three components: months, days, and microseconds
(PostgreSQL manual §8.5.4, `Interval` in `datatype/timestamp.h`). Grouping and comparison
convert 1 month to 30 days and 1 day to 24 hours (`interval_cmp_internal`), so `1 day`
(`⟨0, 1, 0⟩`) and `24 hours` (`⟨0, 0, 86400000000⟩`) share a grouping key yet remain
distinct values (`keyIsId .interval = false`, `eqIsKeyEq .interval = true`). -/
structure Interval where
  months : Int
  days : Int
  usec : Int
  deriving DecidableEq, Repr

/-- Total microsecond key of an `Interval` for grouping and comparison
(`interval_cmp_internal`: 1 month = 30 days, 1 day = 24 hours). -/
def intervalKey (i : Interval) : Int :=
  i.months * (30 * usecPerDay) + i.days * usecPerDay + i.usec

/-- Negate all three components of an `Interval`. -/
def negInterval (i : Interval) : Interval :=
  ⟨-i.months, -i.days, -i.usec⟩

/-- Proleptic Gregorian leap-year predicate. -/
def isLeapYear (y : Int) : Bool :=
  Int.emod y 4 == 0 && (Int.emod y 100 != 0 || Int.emod y 400 == 0)

/-- Number of days in month `m` (1..12) of proleptic Gregorian year `y`. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Proleptic Gregorian days since `2000-01-01` (PostgreSQL `DateADT` epoch) for
civil date `(y, m, d)`, using Howard Hinnant's civil-date algorithm. -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := Int.ediv y' 400
  let yoe : Nat := (y' - era * 400).toNat
  let m' : Nat := if m > 2 then m - 3 else m + 9
  let doy : Nat := (153 * m' + 2) / 5 + d - 1
  let doe : Nat := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + Int.ofNat doe - 730425

/-- Civil date `(year, month, day)` in the proleptic Gregorian calendar for `z` days
since `2000-01-01`, inverse of `daysFromCivil`. -/
def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z' : Int := z + 730425
  let era : Int := Int.ediv z' 146097
  let doe : Nat := (z' - era * 146097).toNat
  let yoe : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y : Int := Int.ofNat yoe + era * 400
  let doy : Nat := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Nat := (5 * doy + 2) / 153
  let d : Nat := doy - (153 * mp + 2) / 5 + 1
  let m : Nat := if mp < 10 then mp + 3 else mp - 9
  let year : Int := if m ≤ 2 then y + 1 else y
  (year, m, d)

/-- Add `deltaMonths` to a `date` (days since `2000-01-01`), clamping the day of month
to the target month's length (e.g. `2024-01-31 + 1 month = 2024-02-29`). -/
def addMonthsClamped (days : Int) (deltaMonths : Int) : Int :=
  let (y, m, d) := civilFromDays days
  let totalMonths : Int := y * 12 + Int.ofNat (m - 1) + deltaMonths
  let newY : Int := Int.ediv totalMonths 12
  let newM : Nat := (Int.emod totalMonths 12).toNat + 1
  let newD : Nat := min d (daysInMonth newY newM)
  daysFromCivil newY newM newD

/-- Add an `Interval` to a `timestamp` (microseconds since `2000-01-01 00:00:00`):
adds `months` with end-of-month clamping, then `days`, then `usec`. -/
def addIntervalToTimestamp (ts : Int) (iv : Interval) : Int :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Int := Int.emod ts usecPerDay
  let day' : Int := addMonthsClamped day iv.months + iv.days
  day' * usecPerDay + tod + iv.usec

/-- Pad a natural number with leading `'0'`s to at least `width` characters. -/
def padNat (width n : Nat) : String :=
  let s := Nat.repr n
  if s.length < width then String.ofList (List.replicate (width - s.length) '0') ++ s
  else s

/-- Format a `date` (days since `2000-01-01`) as `YYYY-MM-DD`. Injective on `Int`. -/
def formatDate (days : Int) : String :=
  let (y, m, d) := civilFromDays days
  let yStr := if y < 0 then "-" ++ padNat 4 y.natAbs else padNat 4 y.toNat
  s!"{yStr}-{padNat 2 m}-{padNat 2 d}"

/-- Whether `c` is ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Parse ASCII decimal digits into `(value, digitCount, rest)`. -/
def parseDigits (cs : List Char) : Nat × Nat × List Char :=
  go 0 0 cs
where
  go (acc count : Nat) : List Char → Nat × Nat × List Char
    | c :: rest =>
      if '0' ≤ c ∧ c ≤ '9' then
        go (acc * 10 + (c.toNat - '0'.toNat)) (count + 1) rest
      else (acc, count, c :: rest)
    | [] => (acc, count, [])

/-- Parse an ISO date prefix `YYYY-M-D` / `YYYY-MM-DD` (1-or-2-digit month and day)
into `(daysSince2000, rest)`, validating month `1..12` and day `1..daysInMonth y m`. -/
def parseDateChars (cs : List Char) : Option (Int × List Char) :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (yVal, yDigits, cs) := parseDigits cs
  if yDigits == 0 then none
  else match cs with
    | '-' :: r =>
      let (mVal, mDigits, r) := parseDigits r
      if mDigits == 0 || mDigits > 2 then none
      else match r with
        | '-' :: r' =>
          let (dVal, dDigits, rest) := parseDigits r'
          if dDigits == 0 || dDigits > 2 then none
          else
            let y : Int := if neg then -(Int.ofNat yVal) else Int.ofNat yVal
            if 1 ≤ mVal && mVal ≤ 12 && 1 ≤ dVal && dVal ≤ daysInMonth y mVal then
              some (daysFromCivil y mVal dVal, rest)
            else none
        | _ => none
    | _ => none

/-- Parse an ISO `DATE` string `YYYY-M-D` / `YYYY-MM-DD` (with optional leading/trailing
ASCII whitespace) into proleptic Gregorian days since `2000-01-01` (PostgreSQL `date_in`). -/
def parseDate (s : String) : Option Int :=
  match parseDateChars (s.toList.dropWhile isAsciiSpace) with
  | some (days, rest) =>
    if (rest.dropWhile isAsciiSpace).isEmpty then some days else none
  | none => none

/-- Strip trailing `'0'` characters from a character list. -/
def dropTrailingZeros (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

/-- Format a `timestamp` (microseconds since `2000-01-01 00:00:00`) as
`YYYY-MM-DD HH:MM:SS` (or `YYYY-MM-DD HH:MM:SS.ffffff` with trailing fractional zeros
stripped when sub-second microseconds are non-zero). Injective on `Int`. -/
def formatTimestamp (ts : Int) : String :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  let hh : Nat := tod / 3600000000
  let mm : Nat := (tod / 60000000) % 60
  let ss : Nat := (tod / 1000000) % 60
  let us : Nat := tod % 1000000
  let base := s!"{formatDate day} {padNat 2 hh}:{padNat 2 mm}:{padNat 2 ss}"
  if us == 0 then base
  else
    let frac := String.ofList (dropTrailingZeros (padNat 6 us).toList)
    s!"{base}.{frac}"

/-- Fields supported by `EXTRACT(field FROM date/timestamp)` (PostgreSQL manual §9.9.1). -/
inductive DatePart where
  | year
  | month
  | day
  | quarter
  | dow
  | doy
  | hour
  | minute
  | second
  deriving DecidableEq, Repr

/-- Extract a `DatePart` from a `date` (days since `2000-01-01`), returning exact
`Numeric` (PostgreSQL 14+ manual §9.9.1). `2000-01-01` is Saturday (`dow = 6`). -/
def evalExtractDate (p : DatePart) (days : Int) : Numeric :=
  let (y, m, d) := civilFromDays days
  match p with
  | .year => ⟨y, 0⟩
  | .month => ⟨Int.ofNat m, 0⟩
  | .day => ⟨Int.ofNat d, 0⟩
  | .quarter => ⟨Int.ofNat ((m - 1) / 3 + 1), 0⟩
  | .dow => ⟨Int.emod (days + 6) 7, 0⟩
  | .doy => ⟨days - daysFromCivil y 1 1 + 1, 0⟩
  | .hour | .minute | .second => ⟨0, 0⟩

/-- Extract a `DatePart` from a `timestamp` (microseconds since `2000-01-01 00:00:00`),
returning exact `Numeric` (PostgreSQL 14+ manual §9.9.1). -/
def evalExtractTimestamp (p : DatePart) (ts : Int) : Numeric :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  match p with
  | .year | .month | .day | .quarter | .dow | .doy => evalExtractDate p day
  | .hour => ⟨Int.ofNat (tod / 3600000000), 0⟩
  | .minute => ⟨Int.ofNat ((tod / 60000000) % 60), 0⟩
  | .second => Numeric.normalize ⟨Int.ofNat (tod % 60000000), 6⟩

/-- The column types of `Postgres`: 64-bit `int` (`bigint`/`int8`), `text`,
`bool`, 32-bit `int4` (`integer`/`int`), 64-bit IEEE-754 `real` (`float8`),
blank-padded character strings `bpchar` (`CHAR(n)`), exact decimals `numeric`
(`NUMERIC`/`DECIMAL`), and temporal types `date`, `timestamp` (without time zone),
and `interval`. -/
inductive Ty where
  | int
  | text
  | bool
  | int4
  | real
  | bpchar
  | numeric
  | date
  | timestamp
  | interval
  deriving DecidableEq, Repr

/-- Non-null values: 64-bit integers, strings, Booleans, 32-bit integers,
64-bit IEEE-754 floats, blank-padded strings, exact decimals, proleptic Gregorian
days since `2000-01-01`, microseconds since `2000-01-01 00:00:00`, and intervals. -/
def Val : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int4 => Int32
  | .real => Float
  | .bpchar => String
  | .numeric => Numeric
  | .date => Int
  | .timestamp => Int
  | .interval => Interval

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
  | .numeric => inferInstanceAs (DecidableEq Numeric)
  | .date => inferInstanceAs (DecidableEq Int)
  | .timestamp => inferInstanceAs (DecidableEq Int)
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

/-- Grouping-key type: value identity for `int`, `text`, `bool`, `int4`, `date`, `timestamp`;
`realOrderKey` (`Int`) for `real` (identifying `-0.0` with `+0.0` and all `NaN`s);
`stripTrailingSpaces` (`String`) for `bpchar`; `Numeric.normalize` (`Numeric`) for `numeric`
(identifying `1.0` with `1.00`); and `intervalKey` (`Int`) for `interval` (identifying
`1 day` with `24 hours`). -/
def GKey : Ty → Type
  | .int => Int64
  | .text => String
  | .bool => Bool
  | .int4 => Int32
  | .real => Int
  | .bpchar => String
  | .numeric => Numeric
  | .date => Int
  | .timestamp => Int
  | .interval => Int

instance keyDecEq : (t : Ty) → DecidableEq (GKey t)
  | .int => inferInstanceAs (DecidableEq Int64)
  | .text => inferInstanceAs (DecidableEq String)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .int4 => inferInstanceAs (DecidableEq Int32)
  | .real => inferInstanceAs (DecidableEq Int)
  | .bpchar => inferInstanceAs (DecidableEq String)
  | .numeric => inferInstanceAs (DecidableEq Numeric)
  | .date => inferInstanceAs (DecidableEq Int)
  | .timestamp => inferInstanceAs (DecidableEq Int)
  | .interval => inferInstanceAs (DecidableEq Int)

/-- The grouping key of a non-null value. -/
def gkey : (t : Ty) → Val t → GKey t
  | .int, v => v
  | .text, v => v
  | .bool, v => v
  | .int4, v => v
  | .real, v => realOrderKey v
  | .bpchar, v => stripTrailingSpaces v
  | .numeric, v => Numeric.normalize v
  | .date, v => v
  | .timestamp, v => v
  | .interval, v => intervalKey v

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
  | .numeric, x, y => cmpNumeric x y
  | .date, (x : Int), (y : Int) => compare x y
  | .timestamp, (x : Int), (y : Int) => compare x y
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
  /-- Narrowing cast `real → numeric` (errors on `NaN`/`±Infinity`). -/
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
  /-- `LIKE ... ESCAPE` on text (PostgreSQL manual §9.7.1, `C` collation). -/
  | likeEscape : Op [.text, .text, .text] .bool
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

/-- Exact `numeric` addition aligning both operands to `max a.scale b.scale`
(PostgreSQL `add_var`). Associative and commutative with identity `⟨0, 0⟩`. -/
def addNumeric (a b : Numeric) : Numeric :=
  let s := max a.scale b.scale
  ⟨a.coeff * Int.ofNat (10 ^ (s - a.scale)) + b.coeff * Int.ofNat (10 ^ (s - b.scale)), s⟩

/-- Exact `numeric` subtraction aligning both operands to `max a.scale b.scale`. -/
def subNumeric (a b : Numeric) : Numeric :=
  let s := max a.scale b.scale
  ⟨a.coeff * Int.ofNat (10 ^ (s - a.scale)) - b.coeff * Int.ofNat (10 ^ (s - b.scale)), s⟩

/-- Exact `numeric` multiplication (`a.scale + b.scale`, PostgreSQL `mul_var`). -/
def mulNumeric (a b : Numeric) : Numeric :=
  ⟨a.coeff * b.coeff, a.scale + b.scale⟩

/-- Divide `num` by positive `den`, rounding half away from zero (PostgreSQL
`numeric` rounding rule). -/
def roundHalfAwayFromZero (num : Int) (den : Nat) : Int :=
  let mag := num.natAbs
  let q := mag / den
  let r := mag % den
  let rounded := if 2 * r ≥ den then q + 1 else q
  if num < 0 then -(Int.ofNat rounded) else Int.ofNat rounded

/-- Exact `numeric` division for a non-zero divisor `b`, using result scale
`max 16 (a.scale + 4)` (PostgreSQL `select_div_scale`) and rounding half away
from zero. -/
def divNumericNonZero (a b : Numeric) : Numeric :=
  let rscale := max 16 (a.scale + 4)
  let signedNum := if b.coeff < 0 then -a.coeff else a.coeff
  let num := signedNum * Int.ofNat (10 ^ (b.scale + rscale))
  let den := b.coeff.natAbs * (10 ^ a.scale)
  ⟨roundHalfAwayFromZero num den, rscale⟩

/-- `numeric` division (`numeric_div`): raises `division_by_zero` (SQLSTATE 22012)
on a zero divisor, else delegates to `divNumericNonZero`. -/
def divNumeric (a b : Numeric) : Except Unit (Option Numeric) :=
  if b.coeff == 0 then .error () else .ok (some (divNumericNonZero a b))

/-- `numeric` remainder (`numeric_mod`): raises `division_by_zero` (SQLSTATE 22012)
on a zero divisor, else returns the truncated-division remainder at scale
`max a.scale b.scale`. -/
def modNumeric (a b : Numeric) : Except Unit (Option Numeric) :=
  if b.coeff == 0 then .error ()
  else
    let s := max a.scale b.scale
    let ac := a.coeff * Int.ofNat (10 ^ (s - a.scale))
    let bc := b.coeff * Int.ofNat (10 ^ (s - b.scale))
    .ok (some ⟨ac.tmod bc, s⟩)

/-- Convert a `Numeric` to IEEE-754 `Float` (PostgreSQL `numeric_float8`). -/
def numericToFloat (x : Numeric) : Float :=
  if x.coeff == 0 then 0.0
  else
    let mag := Float.ofScientific x.coeff.natAbs true x.scale
    if x.coeff < 0 then -mag else mag

/-- Convert a finite IEEE-754 `Float` to its exact `Numeric` value (`±m * 2^e`),
erroring on `NaN` or `±Infinity`. Trailing decimal zeros are stripped via
`Numeric.normalize`. -/
def floatToNumeric (x : Float) : Except Unit (Option Numeric) :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then .error ()
  else if expBits == 0 && frac == 0 then .ok (some ⟨0, 0⟩)
  else
    let (mantissa, exp2) : Nat × Int :=
      if expBits == 0 then (frac, -1074)
      else ((1 <<< 52) + frac, (expBits : Int) - 1075)
    let raw : Numeric :=
      if exp2 ≥ 0 then
        let mag := mantissa * (2 ^ exp2.toNat)
        ⟨if sign then -(Int.ofNat mag) else Int.ofNat mag, 0⟩
      else
        let k := (-exp2).toNat
        let mag := mantissa * (5 ^ k)
        ⟨if sign then -(Int.ofNat mag) else Int.ofNat mag, k⟩
    .ok (some (Numeric.normalize raw))

/-- Cast a `Numeric` to `NUMERIC(p, s)`: rounds half away from zero to scale `s`,
and raises `numeric_value_out_of_range` (SQLSTATE 22003) if `|coeff| ≥ 10^p`. -/
def evalCastNumeric (p s : Nat) (x : Numeric) : Except Unit (Option Numeric) :=
  let c : Int :=
    if s ≥ x.scale then x.coeff * Int.ofNat (10 ^ (s - x.scale))
    else roundHalfAwayFromZero x.coeff (10 ^ (x.scale - s))
  if c.natAbs < 10 ^ p then .ok (some ⟨c, s⟩)
  else .error ()

/-- A compiled token of a SQL `LIKE` pattern (PostgreSQL manual §9.7.1). -/
inductive LikeToken where
  /-- `%`: matches any sequence of zero or more characters. -/
  | anySeq
  /-- `_`: matches any single character. -/
  | anyChar
  /-- A literal character (escaped or ordinary). -/
  | lit (c : Char)
  deriving DecidableEq, Repr

/-- Compile a `LIKE` pattern into tokens under escape character `esc`
(PostgreSQL manual §9.7.1). A trailing escape character raises
`invalid_escape_sequence` (`SQLSTATE 22025`). -/
def compileLikePattern (esc : Option Char) : List Char → Except Unit (List LikeToken)
  | [] => .ok []
  | c :: rest =>
    match esc with
    | some e =>
      if c == e then
        match rest with
        | [] => .error ()
        | d :: rest' => do
          let tail ← compileLikePattern esc rest'
          .ok (.lit d :: tail)
      else if c == '%' then do
        let tail ← compileLikePattern esc rest
        .ok (.anySeq :: tail)
      else if c == '_' then do
        let tail ← compileLikePattern esc rest
        .ok (.anyChar :: tail)
      else do
        let tail ← compileLikePattern esc rest
        .ok (.lit c :: tail)
    | none =>
      if c == '%' then do
        let tail ← compileLikePattern esc rest
        .ok (.anySeq :: tail)
      else if c == '_' then do
        let tail ← compileLikePattern esc rest
        .ok (.anyChar :: tail)
      else do
        let tail ← compileLikePattern esc rest
        .ok (.lit c :: tail)

/-- Propagate reachability across `.anySeq` (`%`) tokens without consuming a character. -/
def likeEpsilon : List LikeToken → List Bool → List Bool
  | [], bs => bs
  | t :: ts, b :: b' :: bs =>
    let bNext := match t with
      | .anySeq => b || b'
      | .anyChar | .lit _ => b'
    b :: likeEpsilon ts (bNext :: bs)
  | _ :: _, bs => bs

/-- Advance the `LIKE` NFA state vector across one input character `c` (before ε-closure). -/
def likeStepAux (c : Char) : List LikeToken → List Bool → List Bool
  | [], _ => []
  | t :: ts, b :: b' :: bs =>
    let hit := match t with
      | .anySeq => b || b'
      | .anyChar => b
      | .lit d => b && (c == d)
    hit :: likeStepAux c ts (b' :: bs)
  | _ :: _, _ => []

/-- Advance the `LIKE` NFA state vector across one input character `c`, including ε-closure. -/
def likeStep (tokens : List LikeToken) (dp : List Bool) (c : Char) : List Bool :=
  likeEpsilon tokens (false :: likeStepAux c tokens dp)

/-- Match a character list against compiled `LIKE` tokens in `O(|str| * |tokens|)` time. -/
def matchLikeTokens (tokens : List LikeToken) (str : List Char) : Bool :=
  let init := likeEpsilon tokens (true :: List.replicate tokens.length false)
  let final := str.foldl (likeStep tokens) init
  final.getLast?.getD false

/-- Evaluate `s LIKE pat` with PostgreSQL's default escape character `'\\'`
(PostgreSQL manual §9.7.1, `C` collation). -/
def evalLike (s pat : String) : Except Unit (Option Bool) := do
  let tokens ← compileLikePattern (some '\\') pat.toList
  .ok (some (matchLikeTokens tokens s.toList))

/-- Evaluate `s LIKE pat ESCAPE escStr` (PostgreSQL manual §9.7.1, `C` collation).
An empty `escStr` disables escaping; a multi-character `escStr` raises
`invalid_escape_character` (`SQLSTATE 22019`). -/
def evalLikeEscape (s pat escStr : String) : Except Unit (Option Bool) := do
  let esc : Option Char ← match escStr.toList with
    | [] => .ok none
    | [c] => .ok (some c)
    | _ :: _ :: _ => .error ()
  let tokens ← compileLikePattern esc pat.toList
  .ok (some (matchLikeTokens tokens s.toList))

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

/-- Evaluate `CAST(s AS DATE)` (`date_in`, ISO `YYYY-M-D` / `YYYY-MM-DD` with optional
leading/trailing ASCII whitespace). Invalid strings raise `invalid_datetime_format`
(`SQLSTATE 22007`). -/
def evalTextToDate (s : String) : Except Unit (Option Int) :=
  match parseDate s with
  | some d => .ok (some d)
  | none => .error ()

/-- Evaluate `ROUND(x)` on `numeric`: rounds half away from zero to scale `0`
(PostgreSQL manual §9.3). -/
def evalRoundN1 (x : Numeric) : Numeric :=
  ⟨roundHalfAwayFromZero x.coeff (10 ^ x.scale), 0⟩

/-- Evaluate `ROUND(x, s)` on `(numeric, int4)`: rounds half away from zero to `s`
decimal places (PostgreSQL manual §9.3). If `s ≥ 0`, result has scale `s`; if `s < 0`,
rounds to `|s|` digits left of the decimal point with scale `0`. Raises an error if
`|s| > 1000` to prevent unbounded decimal expansion. -/
def evalRoundN2 (x : Numeric) (s : Int32) : Except Unit (Option Numeric) :=
  let si := s.toInt
  if si > 1000 || si < -1000 then .error ()
  else if si ≥ 0 then
    let sn := si.toNat
    if sn ≥ x.scale then
      .ok (some ⟨x.coeff * Int.ofNat (10 ^ (sn - x.scale)), sn⟩)
    else
      .ok (some ⟨roundHalfAwayFromZero x.coeff (10 ^ (x.scale - sn)), sn⟩)
  else
    let k := (-si).toNat
    let q := roundHalfAwayFromZero x.coeff (10 ^ (x.scale + k))
    .ok (some ⟨q * Int.ofNat (10 ^ k), 0⟩)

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

/-- Map ASCII lowercase `'a'..'z'` to `'A'..'Z'` (`C` collation). -/
def asciiUpperChar (c : Char) : Char :=
  if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- Map ASCII uppercase `'A'..'Z'` to `'a'..'z'` (`C` collation). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Convert ASCII lowercase letters to uppercase (PostgreSQL `upper(text)`, `C` collation). -/
def evalUpper (s : String) : String :=
  String.ofList (s.toList.map asciiUpperChar)

/-- Convert ASCII uppercase letters to lowercase (PostgreSQL `lower(text)`, `C` collation). -/
def evalLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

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

/-- Apply a strict ternary function: `NULL` if any argument is `NULL`. -/
def strict3 {a b c r : Ty} (f : Val a → Val b → Val c → Except Unit (Option (Val r))) :
    Args [a, b, c] → Except Unit (Option (Val r))
  | .cons (some x) (.cons (some y) (.cons (some z) .nil)) => f x y z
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

/-- A strict binary `numeric` function. -/
def num2 (f : Numeric → Numeric → Except Unit (Option Numeric)) :
    Args [.numeric, .numeric] → Except Unit (Option (Val .numeric)) :=
  strict2 (a := .numeric) (b := .numeric) (r := .numeric) f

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
  | .abs, xs => strict1 (a := .int) (r := .int) (fun x => checked (Int.ofNat x.toInt.natAbs)) xs
  | .abs4, xs => strict1 (a := .int4) (r := .int4) (fun x => checked4 (Int.ofNat x.toInt.natAbs)) xs
  | .absR, xs => strict1 (a := .real) (r := .real) (fun (x : Float) => .ok (some x.abs)) xs
  | .absN, xs =>
    strict1 (a := .numeric) (r := .numeric)
      (fun x => .ok (some { x with coeff := Int.ofNat x.coeff.natAbs })) xs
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
    strict1 (a := .numeric) (r := .numeric) (fun x => .ok (some ⟨-x.coeff, x.scale⟩)) xs
  | .addN, xs => num2 (fun x y => .ok (some (addNumeric x y))) xs
  | .subN, xs => num2 (fun x y => .ok (some (subNumeric x y))) xs
  | .mulN, xs => num2 (fun x y => .ok (some (mulNumeric x y))) xs
  | .divN, xs => num2 divNumeric xs
  | .modN, xs => num2 modNumeric xs
  | .int4ToNumeric, xs =>
    strict1 (a := .int4) (r := .numeric) (fun x => .ok (some ⟨x.toInt, 0⟩)) xs
  | .intToNumeric, xs =>
    strict1 (a := .int) (r := .numeric) (fun x => .ok (some ⟨x.toInt, 0⟩)) xs
  | .numericToReal, xs =>
    strict1 (a := .numeric) (r := .real) (fun x => .ok (some (numericToFloat x))) xs
  | .numericToInt4, xs =>
    strict1 (a := .numeric) (r := .int4)
      (fun x => checked4 (roundHalfAwayFromZero x.coeff (10 ^ x.scale))) xs
  | .numericToInt, xs =>
    strict1 (a := .numeric) (r := .int)
      (fun x => checked (roundHalfAwayFromZero x.coeff (10 ^ x.scale))) xs
  | .realToNumeric, xs =>
    strict1 (a := .real) (r := .numeric) floatToNumeric xs
  | .castNumeric p s, xs =>
    strict1 (a := .numeric) (r := .numeric) (evalCastNumeric p s) xs
  | .dateToTimestamp, xs =>
    strict1 (a := .date) (r := .timestamp) (fun (d : Int) => .ok (some (d * usecPerDay))) xs
  | .timestampToDate, xs =>
    strict1 (a := .timestamp) (r := .date) (fun (ts : Int) => .ok (some (Int.ediv ts usecPerDay))) xs
  | .dateAddInterval, xs =>
    strict2 (a := .date) (b := .interval) (r := .timestamp)
      (fun (d : Int) (iv : Interval) => .ok (some (addIntervalToTimestamp (d * usecPerDay) iv))) xs
  | .dateSubInterval, xs =>
    strict2 (a := .date) (b := .interval) (r := .timestamp)
      (fun (d : Int) (iv : Interval) => .ok (some (addIntervalToTimestamp (d * usecPerDay) (negInterval iv)))) xs
  | .timestampAddInterval, xs =>
    strict2 (a := .timestamp) (b := .interval) (r := .timestamp)
      (fun (ts : Int) (iv : Interval) => .ok (some (addIntervalToTimestamp ts iv))) xs
  | .timestampSubInterval, xs =>
    strict2 (a := .timestamp) (b := .interval) (r := .timestamp)
      (fun (ts : Int) (iv : Interval) => .ok (some (addIntervalToTimestamp ts (negInterval iv)))) xs
  | .dateAddInt4, xs =>
    strict2 (a := .date) (b := .int4) (r := .date)
      (fun (d : Int) (n : Int32) => .ok (some (d + n.toInt))) xs
  | .dateSubInt4, xs =>
    strict2 (a := .date) (b := .int4) (r := .date)
      (fun (d : Int) (n : Int32) => .ok (some (d - n.toInt))) xs
  | .dateSubDate, xs =>
    strict2 (a := .date) (b := .date) (r := .int4)
      (fun (x y : Int) => checked4 (x - y)) xs
  | .negIntervalOp, xs =>
    strict1 (a := .interval) (r := .interval) (fun (iv : Interval) => .ok (some (negInterval iv))) xs
  | .addInterval, xs =>
    strict2 (a := .interval) (b := .interval) (r := .interval)
      (fun (x y : Interval) => .ok (some ⟨x.months + y.months, x.days + y.days, x.usec + y.usec⟩)) xs
  | .subInterval, xs =>
    strict2 (a := .interval) (b := .interval) (r := .interval)
      (fun (x y : Interval) => .ok (some ⟨x.months - y.months, x.days - y.days, x.usec - y.usec⟩)) xs
  | .extractDate p, xs =>
    strict1 (a := .date) (r := .numeric) (fun (d : Int) => .ok (some (evalExtractDate p d))) xs
  | .extractTimestamp p, xs =>
    strict1 (a := .timestamp) (r := .numeric) (fun (ts : Int) => .ok (some (evalExtractTimestamp p ts))) xs
  | .like, xs =>
    strict2 (a := .text) (b := .text) (r := .bool) evalLike xs
  | .likeEscape, xs =>
    strict3 (a := .text) (b := .text) (c := .text) (r := .bool) evalLikeEscape xs
  | .substringFrom, xs =>
    strict2 (a := .text) (b := .int4) (r := .text) evalSubstringFrom xs
  | .substringFromFor, xs =>
    strict3 (a := .text) (b := .int4) (c := .int4) (r := .text) evalSubstringFromFor xs
  | .textToDate, xs =>
    strict1 (a := .text) (r := .date) evalTextToDate xs
  | .roundN1, xs =>
    strict1 (a := .numeric) (r := .numeric) (fun x => .ok (some (evalRoundN1 x))) xs
  | .roundN2, xs =>
    strict2 (a := .numeric) (b := .int4) (r := .numeric) evalRoundN2 xs
  | .roundR1, xs =>
    strict1 (a := .real) (r := .real) (fun x => .ok (some (evalRoundR1 x))) xs
  | .upper, xs =>
    strict1 (a := .text) (r := .text) (fun s => .ok (some (evalUpper s))) xs
  | .lower, xs =>
    strict1 (a := .text) (r := .text) (fun s => .ok (some (evalLower s))) xs

/-- Every `Postgres` scalar function is strict. -/
def opStrict {args : List Ty} {ret : Ty} (_ : Op args ret) : Bool := true

/-- Unary plus, `negR`, exact `numeric` arithmetic (`posN`, `negN`, `addN`, `subN`, `mulN`),
widening casts, `bpchar ↔ text` casts, comparisons, concatenation, 2-argument `SUBSTRING`,
1-argument `ROUND`, and `UPPER`/`LOWER` never fail; other arithmetic, narrowing casts,
`padBpchar`, `castNumeric`, `textToDate`, `roundN2` (scale outside `±1000`), `LIKE`
(invalid escape sequence or character), and 3-argument `SUBSTRING` (negative length) can fail. -/
def opErrorFree {args : List Ty} {ret : Ty} : Op args ret → Bool
  | .neg | .add | .sub | .mul | .div | .mod
  | .neg4 | .add4 | .sub4 | .mul4 | .div4 | .mod4 | .abs | .abs4
  | .addR | .subR | .mulR | .divR
  | .divN | .modN
  | .intToInt4 | .realToInt4 | .realToInt | .padBpchar _
  | .numericToInt4 | .numericToInt | .realToNumeric | .castNumeric _ _
  | .dateSubDate
  | .like | .likeEscape | .substringFromFor
  | .textToDate | .roundN2 => false
  | .pos | .pos4 | .posR | .negR | .absR
  | .posN | .negN | .absN | .addN | .subN | .mulN
  | .int4ToInt | .int4ToReal | .intToReal | .int4ToNumeric | .intToNumeric | .numericToReal
  | .bpcharToText | .textToBpchar
  | .dateToTimestamp | .timestampToDate
  | .dateAddInterval | .dateSubInterval | .timestampAddInterval | .timestampSubInterval
  | .dateAddInt4 | .dateSubInt4
  | .negIntervalOp | .addInterval | .subInterval
  | .extractDate _ | .extractTimestamp _
  | .substringFrom
  | .roundN1 | .roundR1 | .upper | .lower
  | .lt _ | .le _ | .gt _ | .ge _ | .ne _ | .concat => true

/-- SQL `=` on non-null values coincides with grouping-key equality at every
`Postgres` type (`NaN = NaN` and `-0.0 = +0.0` at `real`; trailing ASCII spaces
ignored at `bpchar`; trailing fractional zeros ignored at `numeric`). -/
def evalEq (t : Ty) (x y : Val t) : Except Unit (Option Bool) :=
  .ok (some (decide (gkey t x = gkey t y)))

/-- `gkey` is injective on `int`, `int4`, `text`, `bool`, `date`, and `timestamp`,
but not on `real` (`-0.0` and `+0.0` share grouping key `0`), `bpchar` (`'a'` and
`'a '` share grouping key `'a'`), `numeric` (`1.0` and `1.00` share grouping key `1`),
or `interval` (`1 day` and `24 hours` share grouping key `86400000000`). -/
def keyIsId : Ty → Bool
  | .real | .bpchar | .numeric | .interval => false
  | .int | .text | .bool | .int4 | .date | .timestamp => true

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
  integer sums and counts and return `real` (`float8`) — a deliberate M2 simplification
  for PostgreSQL's `numeric` (exact `Int` accumulation preserves `aggPermInvariant`).
* `sumR` (`SUM(real)`) and `avgR` (`AVG(real)`) accumulate left-to-right with checked
  `float8` arithmetic (`aggPermInvariant = false`, `aggErrorFree = false`).
* `min t` and `max t` return `t` using `cmp t`; `aggPermInvariant` and
  `aggDupInsensitive` hold when `keyIsId t` holds (`int`, `int4`, `text`, `bool`),
  and are `false` on `real` where `-0.0` and `+0.0` compare equal (`cmp = .eq`) yet
  are distinct values.
* `stat4 k`, `stat8 k`, `statN k`, `statR k` (`stddev_samp`, `stddev_pop`,
  `var_samp`, `var_pop`, PostgreSQL manual §9.21, Table 9.60) return `real` (`float8`)
  — a deliberate M5.7 ceiling matching M2's `avg4`/`avg8` (PostgreSQL returns
  `numeric` for integer and `numeric` inputs). `stat4`/`stat8` accumulate exact
  unbounded `Int` `(sum, sumSq, count)` and `statN` accumulates exact `Numeric`
  `(sum, sumSq, count)`, preserving `aggPermInvariant = true`; `statR` accumulates
  left-to-right in `float8` (`aggPermInvariant = false`). All four have
  `aggOnEmpty = none`, `aggDupInsensitive = false`, and `aggErrorFree = false`. -/
inductive AggOp : List Ty → Ty → Type where
  | countStar : AggOp [] .int
  | count (t : Ty) : AggOp [t] .int
  | sum4 : AggOp [.int4] .int
  | sum8 : AggOp [.int] .real
  | sumR : AggOp [.real] .real
  | sumN : AggOp [.numeric] .numeric
  | avg4 : AggOp [.int4] .real
  | avg8 : AggOp [.int] .real
  | avgR : AggOp [.real] .real
  | avgN : AggOp [.numeric] .numeric
  | min (t : Ty) : AggOp [t] t
  | max (t : Ty) : AggOp [t] t
  | stat4 (k : StatKind) : AggOp [.int4] .real
  | stat8 (k : StatKind) : AggOp [.int] .real
  | statN (k : StatKind) : AggOp [.numeric] .real
  | statR (k : StatKind) : AggOp [.real] .real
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

/-- Exact decimal sum and non-`NULL` count of `numeric` arguments. -/
def sumCountN : List (Args [.numeric]) → Numeric × Nat
  | [] => (⟨0, 0⟩, 0)
  | .cons none .nil :: xs => sumCountN xs
  | .cons (some x) .nil :: xs =>
    let (s, n) := sumCountN xs
    (addNumeric x s, n + 1)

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

/-- Exact integer `(sum, sumSq, count)` of non-`NULL` `int4` arguments. -/
def statCount4 : List (Args [.int4]) → Int × Int × Nat
  | [] => (0, 0, 0)
  | .cons none .nil :: xs => statCount4 xs
  | .cons (some x) .nil :: xs =>
    let (s1, s2, n) := statCount4 xs
    let xi := x.toInt
    (xi + s1, xi * xi + s2, n + 1)

/-- Exact integer `(sum, sumSq, count)` of non-`NULL` `int` (`int8`) arguments. -/
def statCount8 : List (Args [.int]) → Int × Int × Nat
  | [] => (0, 0, 0)
  | .cons none .nil :: xs => statCount8 xs
  | .cons (some x) .nil :: xs =>
    let (s1, s2, n) := statCount8 xs
    let xi := x.toInt
    (xi + s1, xi * xi + s2, n + 1)

/-- Exact decimal `(sum, sumSq, count)` of non-`NULL` `numeric` arguments. -/
def statCountN : List (Args [.numeric]) → Numeric × Numeric × Nat
  | [] => (⟨0, 0⟩, ⟨0, 0⟩, 0)
  | .cons none .nil :: xs => statCountN xs
  | .cons (some x) .nil :: xs =>
    let (s1, s2, n) := statCountN xs
    (addNumeric x s1, addNumeric (mulNumeric x x) s2, n + 1)

/-- Left-to-right checked `float8` `(sum, sumSq, count)` of non-`NULL` `real` arguments. -/
def statCountReal (xs : List (Args [.real])) : Except Unit (Option (Float × Float × Nat)) :=
  xs.foldlM (init := none) fun acc row =>
    match row with
    | .cons none .nil => .ok acc
    | .cons (some x) .nil => do
      let x2 ← match ← mulReal x x with
        | some r => .ok r
        | none => .error ()
      match acc with
      | none => .ok (some (x, x2, 1))
      | some (s1, s2, n) => do
        let s1' ← match ← addReal s1 x with
          | some r => .ok r
          | none => .error ()
        let s2' ← match ← addReal s2 x2 with
          | some r => .ok r
          | none => .error ()
        .ok (some (s1', s2', n + 1))

/-- Finalize a statistical aggregate from non-negative variance `v` (clamping `-0.0`/tiny negative
rounding artifacts to `0.0`). -/
def finalizeStat (k : StatKind) (v : Float) : Float :=
  let v' := if v < 0.0 then 0.0 else v
  match k with
  | .varSamp | .varPop => v'
  | .stddevSamp | .stddevPop => Float.sqrt v'

/-- Statistical aggregate from exact integer `(sum, sumSq, count)` as `float8`. -/
def intStatToReal (k : StatKind) (s1 s2 : Int) (n : Nat) : Except Unit (Option Float) :=
  if n == 0 then .ok none
  else if n == 1 then
    match k with
    | .varSamp | .stddevSamp => .ok none
    | .varPop | .stddevPop => .ok (some 0.0)
  else
    let num : Int := Int.ofNat n * s2 - s1 * s1
    let den : Nat := match k with
      | .varSamp | .stddevSamp => n * (n - 1)
      | .varPop | .stddevPop => n * n
    let fNum := Float.ofInt num
    let fDen := Float.ofNat den
    if fNum.isInf || fDen.isInf then .error ()
    else
      match divReal fNum fDen with
      | .error () => .error ()
      | .ok none => .ok none
      | .ok (some v) => .ok (some (finalizeStat k v))

/-- Statistical aggregate from exact `Numeric` `(sum, sumSq, count)` as `float8`. -/
def numStatToReal (k : StatKind) (s1 s2 : Numeric) (n : Nat) : Except Unit (Option Float) :=
  if n == 0 then .ok none
  else if n == 1 then
    match k with
    | .varSamp | .stddevSamp => .ok none
    | .varPop | .stddevPop => .ok (some 0.0)
  else
    let nNum : Numeric := ⟨Int.ofNat n, 0⟩
    let num : Numeric := subNumeric (mulNumeric nNum s2) (mulNumeric s1 s1)
    let den : Nat := match k with
      | .varSamp | .stddevSamp => n * (n - 1)
      | .varPop | .stddevPop => n * n
    let fNum := numericToFloat num
    let fDen := Float.ofNat den
    if fNum.isInf || fDen.isInf then .error ()
    else
      match divReal fNum fDen with
      | .error () => .error ()
      | .ok none => .ok none
      | .ok (some v) => .ok (some (finalizeStat k v))

/-- Statistical aggregate from `float8` `(sum, sumSq, count)`. -/
def realStatToReal (k : StatKind) (s1 s2 : Float) (n : Nat) : Except Unit (Option Float) :=
  if n == 0 then .ok none
  else if n == 1 then
    match k with
    | .varSamp | .stddevSamp => .ok none
    | .varPop | .stddevPop =>
      if s1.isNaN || s1.isInf then .ok (some (0.0 / 0.0))
      else .ok (some 0.0)
  else
    let nf := Float.ofNat n
    let ns2 := nf * s2
    let s1sq := s1 * s1
    if (ns2.isInf && !s2.isInf) || (s1sq.isInf && !s1.isInf) then .error ()
    else
      let num := ns2 - s1sq
      if num.isInf && !ns2.isInf && !s1sq.isInf then .error ()
      else
        let den := match k with
          | .varSamp | .stddevSamp => nf * Float.ofNat (n - 1)
          | .varPop | .stddevPop => nf * nf
        match divReal num den with
        | .error () => .error ()
        | .ok none => .ok none
        | .ok (some v) => .ok (some (finalizeStat k v))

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
  | .sumN, xs =>
    let (s, n) := sumCountN xs
    if n == 0 then .ok none else .ok (some s)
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
  | .avgN, xs =>
    let (s, n) := sumCountN xs
    if n == 0 then .ok none else .ok (some (divNumericNonZero s ⟨Int.ofNat n, 0⟩))
  | .min t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs)
  | .max t, xs => .ok (foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs)
  | .stat4 k, xs =>
    let (s1, s2, n) := statCount4 xs
    intStatToReal k s1 s2 n
  | .stat8 k, xs =>
    let (s1, s2, n) := statCount8 xs
    intStatToReal k s1 s2 n
  | .statN k, xs =>
    let (s1, s2, n) := statCountN xs
    numStatToReal k s1 s2 n
  | .statR k, xs => do
    match ← statCountReal xs with
    | none => .ok none
    | some (s1, s2, n) => realStatToReal k s1 s2 n

/-- Value of each `Postgres` aggregate on an empty group (`0` for `count`, `NULL` for others). -/
def aggOnEmpty {args : List Ty} {ret : Ty} : AggOp args ret → Option (Val ret)
  | .countStar | .count _ => some (Int64.ofInt 0)
  | .sum4 | .sum8 | .sumR | .sumN | .avg4 | .avg8 | .avgR | .avgN
  | .min _ | .max _ | .stat4 _ | .stat8 _ | .statN _ | .statR _ => none

/-- Whether `evalAgg` is invariant under row permutations. -/
def aggPermInvariant {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sum4 | .sum8 | .sumN | .avg4 | .avg8 | .avgN
  | .stat4 _ | .stat8 _ | .statN _ => true
  | .sumR | .avgR | .statR _ => false
  | .min t | .max t => keyIsId t

/-- Whether `evalAgg` depends only on the set of input rows (insensitive to duplicates and order). -/
def aggDupInsensitive {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .min t | .max t => keyIsId t
  | .countStar | .count _ | .sum4 | .sum8 | .sumR | .sumN | .avg4 | .avg8 | .avgR | .avgN
  | .stat4 _ | .stat8 _ | .statN _ | .statR _ => false

/-- Whether `evalAgg` never fails. -/
def aggErrorFree {args : List Ty} {ret : Ty} : AggOp args ret → Bool
  | .countStar | .count _ | .sumN | .avgN | .min _ | .max _ => true
  | .sum4 | .sum8 | .sumR | .avg4 | .avg8 | .avgR
  | .stat4 _ | .stat8 _ | .statN _ | .statR _ => false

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
  rankTy := .int
  ofRank n := Int64.ofInt (Int.ofNat n)

end Sqlemma
