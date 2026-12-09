module

public import Sqlemma.Dialects.Postgres.Numeric

/-!
# PostgreSQL temporal types (`DATE`, `TIMESTAMP`, `INTERVAL`) and `EXTRACT`

Pure compute definitions for proleptic Gregorian calendar arithmetic, `Interval`,
ISO date parsing/formatting, and `EXTRACT` (PostgreSQL manual §8.5, §9.9.1).
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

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
`Numeric` (PostgreSQL 14+ manual §9.9.1). `2000-01-01` is Saturday (`dow = 6`).
Time-of-day parts (`hour`, `minute`, `second`) raise `feature_not_supported`
(`SQLSTATE 0A000`: `units "..." not supported for type date`). -/
def evalExtractDate (p : DatePart) (days : Int) : Except Unit (Option Numeric) :=
  let (y, m, d) := civilFromDays days
  match p with
  | .year => .ok (some (.finite y 0))
  | .month => .ok (some (.finite (Int.ofNat m) 0))
  | .day => .ok (some (.finite (Int.ofNat d) 0))
  | .quarter => .ok (some (.finite (Int.ofNat ((m - 1) / 3 + 1)) 0))
  | .dow => .ok (some (.finite (Int.emod (days + 6) 7) 0))
  | .doy => .ok (some (.finite (days - daysFromCivil y 1 1 + 1) 0))
  | .hour | .minute | .second => .error ()

/-- Extract a `DatePart` from a `timestamp` (microseconds since `2000-01-01 00:00:00`),
returning exact `Numeric` (PostgreSQL 14+ manual §9.9.1). -/
def evalExtractTimestamp (p : DatePart) (ts : Int) : Numeric :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  let (y, m, d) := civilFromDays day
  match p with
  | .year => .finite y 0
  | .month => .finite (Int.ofNat m) 0
  | .day => .finite (Int.ofNat d) 0
  | .quarter => .finite (Int.ofNat ((m - 1) / 3 + 1)) 0
  | .dow => .finite (Int.emod (day + 6) 7) 0
  | .doy => .finite (day - daysFromCivil y 1 1 + 1) 0
  | .hour => .finite (Int.ofNat (tod / 3600000000)) 0
  | .minute => .finite (Int.ofNat ((tod / 60000000) % 60)) 0
  | .second => Numeric.normalize (.finite (Int.ofNat (tod % 60000000)) 6)

/-- Evaluate `CAST(s AS DATE)` (`date_in`, ISO `YYYY-M-D` / `YYYY-MM-DD` with optional
leading/trailing ASCII whitespace). Invalid strings raise `invalid_datetime_format`
(`SQLSTATE 22007`). -/
def evalTextToDate (s : String) : Except Unit (Option Int) :=
  match parseDate s with
  | some d => .ok (some d)
  | none => .error ()

end Postgres

end Sqlemma
