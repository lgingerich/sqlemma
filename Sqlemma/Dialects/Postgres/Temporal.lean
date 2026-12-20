module

public import Sqlemma.Dialects.Postgres.Numeric

/-!
# PostgreSQL temporal types (`DATE`, `TIME`, `TIMESTAMP`, `INTERVAL`) and `EXTRACT`

Pure compute definitions for proleptic Gregorian calendar arithmetic, `Interval`,
ISO date/time parsing and formatting, and `EXTRACT` (PostgreSQL manual §8.5, §9.9.1).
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

/-- Add an `Interval` to a `timestamp` (microseconds since `2000-01-01 00:00:00`), matching
PostgreSQL `timestamp_pl_interval` (`src/backend/utils/adt/timestamp.c`): adds `months` with
end-of-month clamping (checking `isValidTimestamp` after month addition), then `days * usecPerDay`
(checking signed 64-bit overflow on both `days * usecPerDay` and the intermediate sum), then `usec`,
and validates the final timestamp against PostgreSQL's `TIMESTAMP` range. -/
def addIntervalToTimestamp (ts : Int) (iv : Interval) : Option Int :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Int := Int.emod ts usecPerDay
  let day1 : Int := addMonthsClamped day iv.months
  let ts1 : Int := day1 * usecPerDay + tod
  if iv.months != 0 && !isValidTimestamp ts1 then none
  else
    let daysUsec : Int := iv.days * usecPerDay
    let ts2 : Int := ts1 + daysUsec
    if daysUsec < Int64.minValue.toInt || daysUsec > Int64.maxValue.toInt ||
       ts2 < Int64.minValue.toInt || ts2 > Int64.maxValue.toInt then none
    else
      let ts' : Int := ts2 + iv.usec
      if isValidTimestamp ts' then some ts' else none

/-- Add an `Interval` to a `timestamptz` (UTC microseconds since `2000-01-01 00:00:00+00`) under a
fixed session offset `off` (in microseconds), matching PostgreSQL `timestamptz_pl_interval`
(`src/backend/utils/adt/timestamp.c`): when `iv.months == 0`, operates directly on UTC without
checking local wall-clock bounds (so boundary UTC timestamps like `tsMaxUsec + 0s` at `UTC+01:00`
do not spuriously overflow); when `iv.months ≠ 0`, adds months with end-of-month clamping in local
time and validates the resulting UTC instant against `isValidTimestamp`. -/
def addIntervalToTimestamptz (off : Int) (tz : Int) (iv : Interval) : Option Int :=
  let tz1Opt : Option Int :=
    if iv.months == 0 then some tz
    else
      let localTs := tz + off
      let day : Int := Int.ediv localTs usecPerDay
      let tod : Int := Int.emod localTs usecPerDay
      let day1 : Int := addMonthsClamped day iv.months
      let tz1 : Int := day1 * usecPerDay + tod - off
      if isValidTimestamp tz1 then some tz1 else none
  match tz1Opt with
  | none => none
  | some tz1 =>
    let daysUsec : Int := iv.days * usecPerDay
    let tz2 : Int := tz1 + daysUsec
    if daysUsec < Int64.minValue.toInt || daysUsec > Int64.maxValue.toInt ||
       tz2 < Int64.minValue.toInt || tz2 > Int64.maxValue.toInt then none
    else
      let tz' : Int := tz2 + iv.usec
      if isValidTimestamp tz' then some tz' else none

/-- Whether `iv` lies within PostgreSQL's `Interval` component bounds (`int32` months and days,
`int64` microseconds; `datatype/timestamp.h`). -/
def isValidInterval (iv : Interval) : Bool :=
  decide (Int32.minValue.toInt ≤ iv.months ∧ iv.months ≤ Int32.maxValue.toInt ∧
          Int32.minValue.toInt ≤ iv.days ∧ iv.days ≤ Int32.maxValue.toInt ∧
          Int64.minValue.toInt ≤ iv.usec ∧ iv.usec ≤ Int64.maxValue.toInt)

/-- Minimum PostgreSQL `TIME` (`00:00:00`; PostgreSQL manual §8.5). -/
def timeMinUsec : Int := 0

/-- Maximum PostgreSQL `TIME` (`24:00:00`, `86400000000` µs; PostgreSQL manual §8.5). -/
def timeMaxUsec : Int := usecPerDay

/-- Whether `t` lies within PostgreSQL's `TIME` range (`00:00:00` .. `24:00:00`). -/
def isValidTime (t : Int) : Bool :=
  decide (timeMinUsec ≤ t ∧ t ≤ timeMaxUsec)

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
`2000-01-01`, validating only calendar month `1..12` and day `1..daysInMonth y mVal` (without
checking PostgreSQL's `DATE` range; used by `parseTimestamptz`, which validates the UTC instant
after applying the timezone offset). -/
def resolveCivilDateUnchecked (yVal mVal dVal : Nat) (isBC : Bool) : Option Int :=
  let y : Int := if isBC then 1 - Int.ofNat yVal else Int.ofNat yVal
  if 1 ≤ mVal && mVal ≤ 12 && 1 ≤ dVal && dVal ≤ daysInMonth y mVal then
    some (daysFromCivil y mVal dVal)
  else none

/-- Convert parsed positive `(yVal, mVal, dVal)` and `isBC` into proleptic Gregorian days since
`2000-01-01`, validating month `1..12`, day `1..daysInMonth y mVal`, and PostgreSQL `DATE` range
(`4714-11-24 BC` .. `5874897-12-31 AD`). -/
def resolveCivilDate (yVal mVal dVal : Nat) (isBC : Bool) : Option Int := do
  let days ← resolveCivilDateUnchecked yVal mVal dVal isBC
  if isValidDate days then some days else none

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

/-- Format a time-of-day in microseconds (`tod`, in `[0, 86400000000]`) as
`HH:MM:SS[.ffffff]` with trailing fractional zeros stripped (matching PostgreSQL ISO output,
including `24:00:00`). -/
def formatTimeOfDay (tod : Nat) : String :=
  let hh : Nat := tod / 3600000000
  let mm : Nat := (tod / 60000000) % 60
  let ss : Nat := (tod / 1000000) % 60
  let us : Nat := tod % 1000000
  let base := s!"{padNat 2 hh}:{padNat 2 mm}:{padNat 2 ss}"
  if us == 0 then base
  else
    let frac := String.ofList (dropTrailingZeros (padNat 6 us).toList)
    s!"{base}.{frac}"

/-- Format a `timestamp` (microseconds since `2000-01-01 00:00:00`) as
`YYYY-MM-DD HH:MM:SS[.ffffff][ BC]` with trailing fractional zeros stripped and any `" BC"`
suffix placed at the end (matching PostgreSQL ISO output). Injective on `Int`. -/
def formatTimestamp (ts : Int) : String :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  let (dateCore, isBC) := formatDateCore day
  let base := s!"{dateCore} {formatTimeOfDay tod}"
  if isBC then base ++ " BC" else base

/-- Format a `timestamptz` (UTC microseconds since `2000-01-01 00:00:00+00`) in UTC as
`YYYY-MM-DD HH:MM:SS[.ffffff]+00[ BC]` with trailing fractional zeros stripped and any `" BC"`
suffix placed at the very end (matching PostgreSQL ISO output under `SET TimeZone = 'UTC'`).
Injective on `Int`. -/
def formatTimestamptz (tz : Int) : String :=
  let day : Int := Int.ediv tz usecPerDay
  let tod : Nat := (Int.emod tz usecPerDay).toNat
  let (dateCore, isBC) := formatDateCore day
  let base := s!"{dateCore} {formatTimeOfDay tod}+00"
  if isBC then base ++ " BC" else base

/-- Fields supported by `EXTRACT(field FROM date/time/timestamp)` (PostgreSQL manual §9.9.1). -/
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

/-- Extract a date field (`year`, `month`, `day`, `quarter`, `dow`, `doy`) from `days`
since `2000-01-01` as exact `Numeric` (PostgreSQL 14+ manual §9.9.1; `2000-01-01` is Saturday,
`dow = 6`). Returns `none` for time-of-day fields. -/
def extractDatePart (p : DatePart) (days : Int) : Option Numeric :=
  let (y, m, d) := civilFromDays days
  match p with
  | .year => some (.finite (if y ≤ 0 then y - 1 else y) 0)
  | .month => some (.finite (Int.ofNat m) 0)
  | .day => some (.finite (Int.ofNat d) 0)
  | .quarter => some (.finite (Int.ofNat ((m - 1) / 3 + 1)) 0)
  | .dow => some (.finite (Int.emod (days + 6) 7) 0)
  | .doy => some (.finite (days - daysFromCivil y 1 1 + 1) 0)
  | .hour | .minute | .second => none

/-- Extract a time-of-day field (`hour`, `minute`, `second`) from microseconds `tod`
since `00:00:00` as exact `Numeric` (PostgreSQL 14+ manual §9.9.1). Returns `none` for date fields. -/
def extractTimePart (p : DatePart) (tod : Nat) : Option Numeric :=
  match p with
  | .hour => some (.finite (Int.ofNat (tod / 3600000000)) 0)
  | .minute => some (.finite (Int.ofNat ((tod / 60000000) % 60)) 0)
  | .second => some (.finite (Int.ofNat (tod % 60000000)) 6)
  | .year | .month | .day | .quarter | .dow | .doy => none

/-- Extract a `DatePart` from a `date` (days since `2000-01-01`), returning exact
`Numeric` (PostgreSQL 14+ manual §9.9.1). `2000-01-01` is Saturday (`dow = 6`).
Time-of-day parts (`hour`, `minute`, `second`) raise `feature_not_supported`
(`SQLSTATE 0A000`: `units "..." not supported for type date`). -/
def evalExtractDate (p : DatePart) (days : Int) : Except Unit (Option Numeric) :=
  match extractDatePart p days with
  | some n => .ok (some n)
  | none => .error ()

/-- Extract a `DatePart` from a `timestamp` (microseconds since `2000-01-01 00:00:00`),
returning exact `Numeric` (PostgreSQL 14+ manual §9.9.1). -/
def evalExtractTimestamp (p : DatePart) (ts : Int) : Numeric :=
  let day : Int := Int.ediv ts usecPerDay
  let tod : Nat := (Int.emod ts usecPerDay).toNat
  match extractDatePart p day with
  | some n => n
  | none => (extractTimePart p tod).getD (.finite 0 0)

/-- Parse an ISO time-of-day prefix `HH:MM:SS[.ffffff]` (or also `HH:MM` when `allowShort = true`)
into `(microsecondsSinceMidnight, rest)` in `[0, 86400000000]`. Allows `24:00` (when `allowShort`),
`24:00:00`, and `24:00:00.000000`, and rejects `24:00:00.000001`, `24:01:00`, `25:00:00`, `mm ≥ 60`,
and `ss ≥ 60`. Shared by `parseTimestamp` and `parseTimeChars`. -/
def parseTimePrefix (allowShort : Bool) (cs : List Char) : Option (Int × List Char) :=
  let (hh, hDigits, r) := parseDigits cs
  if hDigits == 0 || hDigits > 2 || hh > 24 then none
  else match r with
    | ':' :: r =>
      let (mm, mDigits, r) := parseDigits r
      if mDigits == 0 || mDigits > 2 || mm ≥ 60 then none
      else match r with
        | ':' :: r =>
          let (ss, sDigits, r) := parseDigits r
          if sDigits == 0 || sDigits > 2 || ss ≥ 60 then none
          else
            let fracAndTail : Option (Nat × List Char) := match r with
              | '.' :: r'' =>
                let (fVal, fDigits, tail) := parseDigits r''
                if fDigits == 0 then none
                else if fDigits ≤ 6 then
                  some (fVal * (10 ^ (6 - fDigits)), tail)
                else
                  -- PostgreSQL `ParseFractionalSecond` (`datetime.c`) uses `rint(frac * 1e6)`
                  -- (round half to even).
                  let scale := 10 ^ (fDigits - 6)
                  let q := fVal / scale
                  let rem := fVal % scale
                  let us :=
                    if 2 * rem > scale then q + 1
                    else if 2 * rem == scale then (if q % 2 == 1 then q + 1 else q)
                    else q
                  some (us, tail)
              | r' => some (0, r')
            match fracAndTail with
            | none => none
            | some (us, tail) =>
              -- PostgreSQL `time_overflows` (`date.c`) checks `tm_hour == 24` against the
              -- rounded `fsec` (`us != 0`), so `'24:00:00.0000004'` rounds to `24:00:00`.
              if hh == 24 && (mm != 0 || ss != 0 || us != 0) then none
              else some (Int.ofNat hh * usecPerHour + Int.ofNat mm * usecPerMin +
                Int.ofNat ss * usecPerSec + Int.ofNat us, tail)
        | r =>
          if allowShort then
            if hh == 24 && mm != 0 then none
            else some (Int.ofNat hh * usecPerHour + Int.ofNat mm * usecPerMin, r)
          else none
    | _ => none

/-- Parse a `TIMESTAMP` literal `"YYYY-MM-DD[ HH:MM[:SS[.ffffff...]]][ BC|AD]"` (or ISO `'T'`/`'t'`
separator, including ISO `24:00:00` midnight rollover), or the special value `'epoch'`
(`1970-01-01 00:00:00`), into microseconds since `2000-01-01 00:00:00`, enforcing PostgreSQL's
`TIMESTAMP` range (`4714-11-24 00:00:00 BC` .. `294276-12-31 23:59:59.999999 AD`). -/
def parseTimestamp (s : String) : Option Int :=
  if (trimAscii s).toLower == "epoch" then
    some (daysFromCivil 1970 1 1 * usecPerDay)
  else do
    let (yVal, mVal, dVal, rest) ← parseDateChars (s.toList.dropWhile isAsciiSpace)
    if let some isBC := parseEraSuffix rest then
      let days ← resolveCivilDate yVal mVal dVal isBC
      let ts := days * usecPerDay
      if isValidTimestamp ts then some ts else none
    else match rest with
      | sep :: r =>
        if sep != ' ' && sep != 'T' && sep != 't' then none
        else do
          let r' := if sep == ' ' then r.dropWhile (· == ' ') else r
          let (tod, tail) ← parseTimePrefix true r'
          let isBC ← parseEraSuffix tail
          let days ← resolveCivilDate yVal mVal dVal isBC
          let ts := days * usecPerDay + tod
          if isValidTimestamp ts then some ts else none
      | [] => none

/-- Parse an explicit numeric time zone displacement (`±HH`, `±HH:MM`, `±HH:MM:SS`, `±HHMM`,
or `±HHMMSS`) after the sign character, enforcing PostgreSQL's `MAX_TZDISP_HOUR = 15`
(`±15:59:59` maximum displacement). Returns `(offsetSec, rest)`. -/
def parseTzOffset (sign : Int) (cs : List Char) : Option (Int × List Char) :=
  let (n1, d1, r) := parseDigits cs
  let parsed : Option (Nat × Nat × Nat × List Char) :=
    if d1 == 1 || d1 == 2 then
      match r with
      | ':' :: r' =>
        let (mm, d2, r'') := parseDigits r'
        if d2 == 0 || d2 > 2 then none
        else match r'' with
          | ':' :: r''' =>
            let (ss, d3, tail) := parseDigits r'''
            if d3 == 0 || d3 > 2 then none
            else some (n1, mm, ss, tail)
          | tail => some (n1, mm, 0, tail)
      | tail => some (n1, 0, 0, tail)
    else if d1 == 4 then
      some (n1 / 100, n1 % 100, 0, r)
    else if d1 == 6 then
      some (n1 / 10000, (n1 / 100) % 100, n1 % 100, r)
    else none
  match parsed with
  | some (hh, mm, ss, tail) =>
    if hh ≤ 15 && mm < 60 && ss < 60 then
      some (sign * (Int.ofNat hh * 3600 + Int.ofNat mm * 60 + Int.ofNat ss), tail)
    else none
  | none => none

/-- Parse a `TIMESTAMPTZ` (`timestamp with time zone`) literal into UTC microseconds since
`2000-01-01 00:00:00+00` (PostgreSQL `timestamptz_in`, manual §8.5.3). Accepts ISO
`"YYYY-MM-DD[ HH:MM[:SS[.ffffff]]][ Z|z|±HH[:MM[:SS]]][ BC|AD]"` (with `' '`, `'T'`, or `'t'`
separator, optional space before offset, ISO `24:00:00` rollover, and `'epoch'`). Explicit
offsets convert `localTs - offsetUsec` to UTC; offset-less inputs use the session
`tzOffsetSec` (`localTs - tzOffsetSec * usecPerSec`), validated against PostgreSQL's
`TIMESTAMP` range (`4714-11-24 00:00:00+00 BC` .. `294276-12-31 23:59:59.999999+00`). -/
def parseTimestamptz (tzOffsetSec : Int) (s : String) : Option Int :=
  if (trimAscii s).toLower == "epoch" then
    some (daysFromCivil 1970 1 1 * usecPerDay)
  else do
    let (yVal, mVal, dVal, rest) ← parseDateChars (s.toList.dropWhile isAsciiSpace)
    if let some isBC := parseEraSuffix rest then
      let days ← resolveCivilDateUnchecked yVal mVal dVal isBC
      let utcTs := days * usecPerDay - tzOffsetSec * usecPerSec
      if isValidTimestamp utcTs then some utcTs else none
    else match rest with
      | sep :: r =>
        if sep != ' ' && sep != 'T' && sep != 't' then none
        else do
          let r' := if sep == ' ' then r.dropWhile (· == ' ') else r
          let (tod, tail) ← parseTimePrefix true r'
          let tail' := tail.dropWhile isAsciiSpace
          let (offsetSec, afterTz) ← match tail' with
            | 'Z' :: rem | 'z' :: rem => some (0, rem)
            | c1 :: c2 :: c3 :: rem =>
              let l1 := Char.toLower c1
              let l2 := Char.toLower c2
              let l3 := Char.toLower c3
              if (l1 == 'u' && l2 == 't' && l3 == 'c') || (l1 == 'g' && l2 == 'm' && l3 == 't') then
                some (0, rem)
              else match tail' with
                | '+' :: r' => parseTzOffset 1 r'
                | '-' :: r' => parseTzOffset (-1) r'
                | rem' => some (tzOffsetSec, rem')
            | '+' :: rem => parseTzOffset 1 rem
            | '-' :: rem => parseTzOffset (-1) rem
            | rem => some (tzOffsetSec, rem)
          let isBC ← parseEraSuffix afterTz
          let days ← resolveCivilDateUnchecked yVal mVal dVal isBC
          let utcTs := days * usecPerDay + tod - offsetSec * usecPerSec
          if isValidTimestamp utcTs then some utcTs else none
      | [] => none

/-- Parse a `TIME` body `HH:MM`, `HH:MM:SS`, or `HH:MM:SS.ffffff` (with no leading/trailing
whitespace) into microseconds since `00:00:00` in `[0, 86400000000]`. Allows `24:00`, `24:00:00`,
and `24:00:00.000000`, and rejects `24:00:00.000001`, `24:01:00`, `25:00:00`, `mm ≥ 60`,
and `ss ≥ 60`. -/
def parseTimeChars (cs : List Char) : Option Int := do
  let (tod, tail) ← parseTimePrefix true cs
  if tail.isEmpty then some tod else none

/-- Parse a `TIME` (without time zone) literal into microseconds since `00:00:00` in
`[0, 86400000000]` (PostgreSQL `time_in`, manual §8.5). Supports `HH:MM`, `HH:MM:SS`,
`HH:MM:SS.ffffff`, `24:00:00` / `24:00:00.000000`, and an optional valid ISO date prefix
separated by ASCII space(s) (e.g. `2020-05-26 13:30:25.575401`, matching PostgreSQL
`time_in`), with optional leading/trailing ASCII whitespace. -/
def parseTime (s : String) : Option Int :=
  let cs := (trimAscii s).toList
  match parseTimeChars cs with
  | some t => some t
  | none => do
    let (yVal, mVal, dVal, rest) ← parseDateChars cs
    let _ ← resolveCivilDate yVal mVal dVal false
    match rest with
    | ' ' :: r => parseTimeChars (r.dropWhile (· == ' '))
    | 'T' :: r | 't' :: r => parseTimeChars r
    | _ => none

/-- Format a `time` (microseconds since `00:00:00`, in `[0, 86400000000]`) as
`HH:MM:SS[.ffffff]` with trailing fractional zeros stripped (matching PostgreSQL ISO output,
including `24:00:00`). Injective on `[0, 86400000000]`. -/
def formatTime (t : Int) : String :=
  formatTimeOfDay t.toNat

/-- Add an `Interval` to a `time` (`time_pl_interval` in PostgreSQL `date.c`):
ignores `months` and `days`, wraps 64-bit signed microsecond addition, and reduces
modulo `usecPerDay` into `[0, 86400000000)` (`24:00:00 + 0s = 00:00:00`). Never errors. -/
def evalTimeAddInterval (t : Int) (iv : Interval) : Int :=
  Int.emod (Int64.ofInt t + Int64.ofInt iv.usec).toInt usecPerDay

/-- Subtract an `Interval` from a `time` (`time_mi_interval` in PostgreSQL `date.c`):
ignores `months` and `days`, wraps 64-bit signed microsecond subtraction, and reduces
modulo `usecPerDay` into `[0, 86400000000)` (`24:00:00 - 0s = 00:00:00`). Never errors. -/
def evalTimeSubInterval (t : Int) (iv : Interval) : Int :=
  Int.emod (Int64.ofInt t - Int64.ofInt iv.usec).toInt usecPerDay

/-- Extract a `DatePart` from a `time` (microseconds since `00:00:00`, in `[0, 86400000000]`),
returning exact `Numeric` (PostgreSQL 14+ manual §9.9.1). `hour` returns `24` for `24:00:00`.
Date parts (`year`, `month`, `day`, `quarter`, `dow`, `doy`) raise `feature_not_supported`
(`SQLSTATE 0A000`: `unit "..." not supported for type time without time zone`). -/
def evalExtractTime (p : DatePart) (t : Int) : Except Unit (Option Numeric) :=
  match extractTimePart p t.toNat with
  | some n => .ok (some n)
  | none => .error ()

/-- Evaluate `CAST(s AS DATE)` (`date_in`, ISO `YYYY-M-D` / `YYYY-MM-DD` with optional
leading/trailing ASCII whitespace). Invalid strings raise `invalid_datetime_format`
(`SQLSTATE 22007`). -/
def evalTextToDate (s : String) : Except Unit (Option Int) :=
  match parseDate s with
  | some d => .ok (some d)
  | none => .error ()

end Postgres

end Sqlemma
