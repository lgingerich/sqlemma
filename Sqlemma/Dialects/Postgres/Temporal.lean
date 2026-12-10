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

/-- Minimum PostgreSQL `DATE` (`4714-11-24 BC`, astronomical year `-4713`; Julian day 0 =
`4713-01-01 BC` in the Julian calendar = `4714-11-24 BC` in the proleptic Gregorian calendar;
PostgreSQL `DATE_MIN_JULIAN = 0`, manual §8.5). -/
def dateMinDays : Int := daysFromCivil (-4713) 11 24

/-- Maximum PostgreSQL `DATE` (`5874897-12-31 AD`; PostgreSQL manual §8.5). -/
def dateMaxDays : Int := daysFromCivil 5874897 12 31

/-- Minimum PostgreSQL `TIMESTAMP` (`4714-11-24 00:00:00 BC`, astronomical year `-4713`;
PostgreSQL `DATE_MIN_JULIAN = 0`, manual §8.5). -/
def tsMinUsec : Int := daysFromCivil (-4713) 11 24 * usecPerDay

/-- Maximum PostgreSQL `TIMESTAMP` (`294276-12-31 23:59:59.999999 AD`; PostgreSQL manual §8.5). -/
def tsMaxUsec : Int := (daysFromCivil 294276 12 31 + 1) * usecPerDay - 1

/-- Whether `days` lies within PostgreSQL's `DATE` range (`4714-11-24 BC` .. `5874897-12-31 AD`). -/
def isValidDate (days : Int) : Bool :=
  decide (dateMinDays ≤ days ∧ days ≤ dateMaxDays)

/-- Whether `ts` lies within PostgreSQL's `TIMESTAMP` range
(`4714-11-24 00:00:00 BC` .. `294276-12-31 23:59:59.999999 AD`). -/
def isValidTimestamp (ts : Int) : Bool :=
  decide (tsMinUsec ≤ ts ∧ ts ≤ tsMaxUsec)

/-- Whether `iv` lies within PostgreSQL's `Interval` component bounds (`int32` months and days,
`int64` microseconds; `datatype/timestamp.h`). -/
def isValidInterval (iv : Interval) : Bool :=
  decide (Int32.minValue.toInt ≤ iv.months ∧ iv.months ≤ Int32.maxValue.toInt ∧
          Int32.minValue.toInt ≤ iv.days ∧ iv.days ≤ Int32.maxValue.toInt ∧
          Int64.minValue.toInt ≤ iv.usec ∧ iv.usec ≤ Int64.maxValue.toInt)

/-- Return `.ok (some days)` if `days` is a valid PostgreSQL `DATE`, else `.error ()`. -/
def checkedDate (days : Int) : Except Unit (Option Int) :=
  if isValidDate days then .ok (some days) else .error ()

/-- Return `.ok (some ts)` if `ts` is a valid PostgreSQL `TIMESTAMP`, else `.error ()`. -/
def checkedTimestamp (ts : Int) : Except Unit (Option Int) :=
  if isValidTimestamp ts then .ok (some ts) else .error ()

/-- Return `.ok (some iv)` if `iv` is a valid PostgreSQL `INTERVAL`, else `.error ()`. -/
def checkedInterval (iv : Interval) : Except Unit (Option Interval) :=
  if isValidInterval iv then .ok (some iv) else .error ()

/-- Pad a natural number with leading `'0'`s to at least `width` characters. -/
def padNat (width n : Nat) : String :=
  let s := Nat.repr n
  if s.length < width then String.ofList (List.replicate (width - s.length) '0') ++ s
  else s

/-- Format a `date` (days since `2000-01-01`) as `(YYYY-MM-DD, isBC)`.
Years `y ≤ 0` are displayed as `1 - y` (PostgreSQL skips year 0: astronomical year `0` is `1 BC`). -/
def formatDateCore (days : Int) : String × Bool :=
  let (y, m, d) := civilFromDays days
  let isBC := y ≤ 0
  let dispY : Nat := if isBC then (1 - y).toNat else y.toNat
  (s!"{padNat 4 dispY}-{padNat 2 m}-{padNat 2 d}", isBC)

/-- Format a `date` (days since `2000-01-01`) as `YYYY-MM-DD` (or `YYYY-MM-DD BC` for years `≤ 0`,
matching PostgreSQL ISO output). Injective on `Int`. -/
def formatDate (days : Int) : String :=
  let (core, isBC) := formatDateCore days
  if isBC then core ++ " BC" else core

/-- Whether `c` is ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Trim leading and trailing ASCII whitespace from a string. -/
def trimAscii (s : String) : String :=
  String.ofList ((s.toList.dropWhile isAsciiSpace).reverse.dropWhile isAsciiSpace).reverse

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

/-- Parse an optional trailing `"BC"` or `"AD"` era suffix (case-insensitive, with surrounding
ASCII whitespace). Returns `some true` for BC, `some false` for AD or empty, and `none` for
any other trailing text. -/
def parseEraSuffix (cs : List Char) : Option Bool :=
  let trimmed := ((cs.dropWhile isAsciiSpace).reverse.dropWhile isAsciiSpace).reverse
  match trimmed with
  | [] => some false
  | [c1, c2] =>
    let l1 := Char.toLower c1
    let l2 := Char.toLower c2
    if l1 == 'b' && l2 == 'c' then some true
    else if l1 == 'a' && l2 == 'd' then some false
    else none
  | _ => none

/-- Parse an ISO date prefix `YYYY-M-D` / `YYYY-MM-DD` (4+-digit positive year, 1-or-2-digit
month and day) into `(year, month, day, rest)`. Rejects year `0` and `< 4`-digit years (such as
2-digit years like `'99-01-08'`). Calendar day validity and PostgreSQL range bounds are checked
by `resolveCivilDate` once any trailing `"BC"`/`"AD"` era suffix is known. -/
def parseDateChars (cs : List Char) : Option (Nat × Nat × Nat × List Char) :=
  let (yVal, yDigits, cs) := parseDigits cs
  if yDigits < 4 || yVal == 0 then none
  else match cs with
    | '-' :: r =>
      let (mVal, mDigits, r) := parseDigits r
      if mDigits == 0 || mDigits > 2 then none
      else match r with
        | '-' :: r' =>
          let (dVal, dDigits, rest) := parseDigits r'
          if dDigits == 0 || dDigits > 2 then none
          else some (yVal, mVal, dVal, rest)
        | _ => none
    | _ => none

/-- Convert parsed positive `(yVal, mVal, dVal)` and `isBC` into proleptic Gregorian days since
`2000-01-01`, validating month `1..12`, day `1..daysInMonth y mVal`, and PostgreSQL `DATE` range
(`4714-11-24 BC` .. `5874897-12-31 AD`). -/
def resolveCivilDate (yVal mVal dVal : Nat) (isBC : Bool) : Option Int :=
  let y : Int := if isBC then 1 - Int.ofNat yVal else Int.ofNat yVal
  if 1 ≤ mVal && mVal ≤ 12 && 1 ≤ dVal && dVal ≤ daysInMonth y mVal then
    let days := daysFromCivil y mVal dVal
    if isValidDate days then some days else none
  else none

/-- Parse an ISO `DATE` string `YYYY-M-D` / `YYYY-MM-DD` with optional trailing `BC`/`AD`
(case-insensitive), or the special value `'epoch'` (`1970-01-01`), with optional leading/trailing
ASCII whitespace into proleptic Gregorian days since `2000-01-01` (PostgreSQL `date_in`). -/
def parseDate (s : String) : Option Int :=
  if (trimAscii s).toLower == "epoch" then
    some (daysFromCivil 1970 1 1)
  else do
    let (yVal, mVal, dVal, rest) ← parseDateChars (s.toList.dropWhile isAsciiSpace)
    let isBC ← parseEraSuffix rest
    resolveCivilDate yVal mVal dVal isBC

/-- Strip trailing `'0'` characters from a character list. -/
def dropTrailingZeros (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

/-- Format a `timestamp` (microseconds since `2000-01-01 00:00:00`) as
`YYYY-MM-DD HH:MM:SS[.ffffff][ BC]` with trailing fractional zeros stripped and any `" BC"`
suffix placed at the end (matching PostgreSQL ISO output). Injective on `Int`. -/
def formatTimestamp (ts : Int) : String :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  let hh : Nat := tod / 3600000000
  let mm : Nat := (tod / 60000000) % 60
  let ss : Nat := (tod / 1000000) % 60
  let us : Nat := tod % 1000000
  let (dateCore, isBC) := formatDateCore day
  let base := s!"{dateCore} {padNat 2 hh}:{padNat 2 mm}:{padNat 2 ss}"
  let withFrac :=
    if us == 0 then base
    else
      let frac := String.ofList (dropTrailingZeros (padNat 6 us).toList)
      s!"{base}.{frac}"
  if isBC then withFrac ++ " BC" else withFrac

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
  | .year => .ok (some (.finite (if y ≤ 0 then y - 1 else y) 0))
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
  | .year => .finite (if y ≤ 0 then y - 1 else y) 0
  | .month => .finite (Int.ofNat m) 0
  | .day => .finite (Int.ofNat d) 0
  | .quarter => .finite (Int.ofNat ((m - 1) / 3 + 1)) 0
  | .dow => .finite (Int.emod (day + 6) 7) 0
  | .doy => .finite (day - daysFromCivil y 1 1 + 1) 0
  | .hour => .finite (Int.ofNat (tod / 3600000000)) 0
  | .minute => .finite (Int.ofNat ((tod / 60000000) % 60)) 0
  | .second => .finite (Int.ofNat (tod % 60000000)) 6

/-- Evaluate `CAST(s AS DATE)` (`date_in`, ISO `YYYY-M-D` / `YYYY-MM-DD` with optional
leading/trailing ASCII whitespace). Invalid strings raise `invalid_datetime_format`
(`SQLSTATE 22007`). -/
def evalTextToDate (s : String) : Except Unit (Option Int) :=
  match parseDate s with
  | some d => .ok (some d)
  | none => .error ()

end Postgres

end Sqlemma
