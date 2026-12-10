import Runner.Elaborate
import Sqlemma.Dialects.Postgres

/-!
# The runner's front end for `Postgres`

Type names, literals, implicit widening casts, explicit numeric casts, overload
resolution and value rendering for the `Postgres` dialect.

Numeric widening follows PostgreSQL's hierarchy `int2 < int4 < int (int8) < numeric < real (float8)`,
`bpchar` implicitly widens to `text` via `bpcharToText` (stripping trailing ASCII spaces),
and `date` implicitly widens to `timestamp` via `dateToTimestamp`.
Explicit casts (`CAST(e AS T)`, `e::T`) and `INSERT` assignment casts additionally
allow narrowing numeric casts (`int4 → int2`, `int → int2`, `numeric → int2`, `real → int2`,
`int → int4`, `numeric → int4`, `numeric → int`,
`real → int4`, `real → int`, `real → numeric`), `text → bpchar`, `timestamp → date`,
and `text → date`. Untyped string literals coerce to `date` or `timestamp` when
compared with or paired against a `date` or `timestamp` expression (`coerceLit`).
Other casts remain `unsupported`.

Floating-point values are rendered on the wire as `{"real": <u64 IEEE-754 bits>}`,
exact decimals as `{"numeric": "<decimal string>"}`, dates as `{"date": "YYYY-MM-DD"}`,
timestamps as `{"timestamp": "YYYY-MM-DD HH:MM:SS[.ffffff]"}`, and intervals as
`{"interval": {"months": <int>, "days": <int>, "usec": <int>}}` so every value
(including `-0.0` vs `+0.0`, `1.0` vs `1.00`, `1 day` vs `24 hours`, `±Infinity`, `NaN`)
round-trips losslessly and injectively (which `Runner/Falsify/Check.lean` requires for
bag comparison).
-/

namespace Sqlemma.Runner.Postgres

open Lean (Json)
open Sqlemma.Postgres

/-- The canonical type names of the wire protocol. -/
def ty : String → ElabM Ty
  | "int" => pure .int
  | "int2" => pure .int2
  | "int4" => pure .int4
  | "text" => pure .text
  | "bool" => pure .bool
  | "real" => pure .real
  | "bpchar" => pure .bpchar
  | "numeric" => pure .numeric
  | "date" => pure .date
  | "timestamp" => pure .timestamp
  | "interval" => pure .interval
  | n => throw (.fail s!"unknown type name {n}")

/-- The canonical name of a type. -/
def tyName : Ty → String
  | .int => "int"
  | .int2 => "int2"
  | .int4 => "int4"
  | .text => "text"
  | .bool => "bool"
  | .real => "real"
  | .bpchar => "bpchar"
  | .numeric => "numeric"
  | .date => "date"
  | .timestamp => "timestamp"
  | .interval => "interval"

/-- Parsed components of a decimal or scientific literal
`[+-]? (d+ ('.' d*)? | '.' d+) ([eE] [+-]? d+)?`. -/
structure DecimalParts where
  neg : Bool
  intPart : Nat
  intDigits : Nat
  fracPart : Nat
  fracDigits : Nat
  exp : Int

/-- Parse a decimal or scientific literal into its exact components, returning `none`
on malformed syntax. Shared by `parseReal` and `parseNumeric`. -/
def parseDecimalParts (s : String) : Option DecimalParts :=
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
    | some (exp, []) => some { neg, intPart, intDigits, fracPart, fracDigits, exp }
    | _ => none

/-- Parse a decimal or scientific floating-point literal (`[+-]? (d+ ('.' d*)? | '.' d+) ([eE] [+-]? d+)?`).
Returns `none` on malformed syntax; returns `some f` (possibly `±Infinity` on overflow,
which the caller checks) otherwise. -/
def parseReal (s : String) : Option Float := do
  let p ← parseDecimalParts s
  let mantissa : Nat := p.intPart * (10 ^ p.fracDigits) + p.fracPart
  if mantissa == 0 then
    some (if p.neg then -0.0 else 0.0)
  else
    let netExp : Int := p.exp - Int.ofNat p.fracDigits
    -- Guard against absurdly large exponents before calling `Float.ofScientific`.
    let mag : Float :=
      if netExp > 350 then 1.0 / 0.0
      else if netExp < -350 - Int.ofNat (p.intDigits + p.fracDigits) then 0.0
      else if netExp ≥ 0 then Float.ofScientific mantissa false netExp.toNat
      else Float.ofScientific mantissa true (-netExp).toNat
    some (if p.neg then -mag else mag)

/-- Parse an exact decimal, scientific, or special (`NaN`, `±Infinity`, `±Inf`) literal
into a `Numeric`, preserving scale and enforcing PostgreSQL's `NUMERIC` bounds
(`numericMaxIntDigits = 131072`, `numericMaxScale = 16383`; checked before computing
`10 ^ exp` to avoid OOM on huge exponents). Returns `none` on malformed syntax or
out-of-range values. -/
def parseNumeric (s : String) : Option Numeric :=
  let trimmed := trimAscii s
  let low := trimmed.toLower
  if low == "nan" then some .nan
  else if low == "infinity" || low == "+infinity" || low == "inf" || low == "+inf" then some .posInf
  else if low == "-infinity" || low == "-inf" then some .negInf
  else do
    let p ← parseDecimalParts trimmed
    let netExp : Int := p.exp - Int.ofNat p.fracDigits
    let mantissa : Nat :=
      if p.intPart == 0 then p.fracPart
      else p.intPart * (10 ^ p.fracDigits) + p.fracPart
    if mantissa == 0 then
      if netExp ≥ 0 then
        some (.finite 0 0)
      else
        let scale := (-netExp).toNat
        if scale > numericMaxScale then none
        else some (.finite 0 scale)
    else
      let sigDigits : Nat := (Nat.repr mantissa).length
      if netExp ≥ 0 then
        let shift := netExp.toNat
        if sigDigits + shift > numericMaxIntDigits then none
        else
          let mag : Nat := mantissa * (10 ^ shift)
          let coeff : Int := if p.neg then -(Int.ofNat mag) else Int.ofNat mag
          let n : Numeric := .finite coeff 0
          if isValidNumeric n then some n else none
      else
        let scale := (-netExp).toNat
        if scale > numericMaxScale then none
        else if sigDigits > numericMaxIntDigits + scale then none
        else
          let coeff : Int := if p.neg then -(Int.ofNat mantissa) else Int.ofNat mantissa
          let n : Numeric := .finite coeff scale
          if isValidNumeric n then some n else none

/-- Parse a `TIMESTAMP` literal `"YYYY-MM-DD[ HH:MM:SS[.ffffff]][ BC|AD]"` (or ISO `'T'`/`'t'`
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
        else
          let (hh, hDigits, r) := parseDigits r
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
                        if fDigits == 0 || fDigits > 6 then none
                        else some (fVal * (10 ^ (6 - fDigits)), tail)
                      | r' => some (0, r')
                    let (us, tail) ← fracAndTail
                    if hh == 24 && (mm != 0 || ss != 0 || us != 0) then none
                    else do
                      let isBC ← parseEraSuffix tail
                      let days ← resolveCivilDate yVal mVal dVal isBC
                      let ts := days * usecPerDay + Int.ofNat hh * usecPerHour +
                        Int.ofNat mm * usecPerMin + Int.ofNat ss * usecPerSec + Int.ofNat us
                      if isValidTimestamp ts then some ts else none
                | _ => none
            | _ => none
      | [] => none

/-- Parse an `INTERVAL` literal JSON object `{"months": ..., "days": ..., "usec": ...}`,
enforcing PostgreSQL's `Interval` component bounds (`int32` months/days, `int64` usec). -/
def parseInterval (j : Json) : ElabM Interval := do
  match j.getObj? with
  | .error _ => throw (.fail "an interval literal needs a JSON object")
  | .ok obj =>
    if obj.size != 3 then
      throw (.fail "an interval literal needs exactly months, days, and usec")
    match j.getObjValAs? Int "months", j.getObjValAs? Int "days", j.getObjValAs? Int "usec" with
    | .ok m, .ok d, .ok u =>
      let iv : Interval := ⟨m, d, u⟩
      if isValidInterval iv then pure iv
      else throw (.fail s!"interval literal ({m}m, {d}d, {u}us) is out of range")
    | _, _, _ => throw (.fail "an interval literal needs integer months, days, and usec")

/-- Non-finite or wall-clock PostgreSQL temporal keywords outside the current stage. -/
def isUnsupportedTemporalKeyword (s : String) : Bool :=
  let low := (trimAscii s).toLower
  low == "infinity" || low == "+infinity" || low == "-infinity" ||
    low == "today" || low == "yesterday" || low == "tomorrow" ||
    low == "now" || low == "allballs"

/-- A literal's value: a 64-bit or 32-bit JSON integer, a string, a Boolean, a
decimal/scientific float string, an exact decimal string, a date/timestamp string,
or an interval object. -/
def lit : (t : Ty) → Json → ElabM (Val t)
  | .int, j => match j.getInt? with
    | .ok n =>
      if Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then pure (Int64.ofInt n)
      else throw (.fail s!"integer literal {n} is outside the 64-bit range")
    | .error _ => throw (.fail "an int literal needs a JSON integer")
  | .int2, j => match j.getInt? with
    | .ok n =>
      if Int16.minValue.toInt ≤ n ∧ n ≤ Int16.maxValue.toInt then pure (Int16.ofInt n)
      else throw (.fail s!"int2 literal {n} is outside the 16-bit range")
    | .error _ => throw (.fail "an int2 literal needs a JSON integer")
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
  | .date, j => match j.getStr? with
    | .ok s => match parseDate s with
      | some d => pure d
      | none =>
        if isUnsupportedTemporalKeyword s then
          throw (.unsupported s!"temporal keyword {(trimAscii s).toLower}")
        else
          throw (.fail s!"invalid date literal {s}")
    | .error _ => throw (.fail "a date literal needs a JSON string")
  | .timestamp, j => match j.getStr? with
    | .ok s => match parseTimestamp s with
      | some ts => pure ts
      | none =>
        if isUnsupportedTemporalKeyword s then
          throw (.unsupported s!"temporal keyword {(trimAscii s).toLower}")
        else
          throw (.fail s!"invalid timestamp literal {s}")
    | .error _ => throw (.fail "a timestamp literal needs a JSON string")
  | .interval, j => parseInterval j

/-- Implicit widening casts of `Postgres`: numeric hierarchy `int2 → int4 → int → numeric → real`,
`bpchar → text` (strips trailing ASCII spaces, PostgreSQL `bpchar_text`), and
`date → timestamp`. -/
def promote : (t u : Ty) → Option (Op [t] u)
  | .int2, .int4 => some .int2ToInt4
  | .int2, .int => some .int2ToInt
  | .int2, .numeric => some .int2ToNumeric
  | .int2, .real => some .int2ToReal
  | .int4, .int => some .int4ToInt
  | .int4, .numeric => some .int4ToNumeric
  | .int, .numeric => some .intToNumeric
  | .int4, .real => some .int4ToReal
  | .int, .real => some .intToReal
  | .numeric, .real => some .numericToReal
  | .bpchar, .text => some .bpcharToText
  | .date, .timestamp => some .dateToTimestamp
  | _, _ => none

/-- Explicit (`CAST`) and assignment (`INSERT`) casts of `Postgres`:
all widening casts (`promote`) plus checked numeric narrowing (`int4 → int2`, `int → int2`,
`numeric → int2`, `real → int2`, `int → int4`, `numeric → int4`,
`numeric → int`, `real → int4`, `real → int`, `real → numeric`), `text → bpchar`,
`timestamp → date`, and `text → date`. -/
def explicitCast (t u : Ty) : Option (Op [t] u) :=
  promote t u <|> match t, u with
    | .int4, .int2 => some .int4ToInt2
    | .int, .int2 => some .intToInt2
    | .numeric, .int2 => some .numericToInt2
    | .real, .int2 => some .realToInt2
    | .int, .int4 => some .intToInt4
    | .numeric, .int4 => some .numericToInt4
    | .numeric, .int => some .numericToInt
    | .real, .int4 => some .realToInt4
    | .real, .int => some .realToInt
    | .real, .numeric => some .realToNumeric
    | .text, .bpchar => some .textToBpchar
    | .timestamp, .date => some .timestampToDate
    | .text, .date => some .textToDate
    | _, _ => none

/-- Resolve untyped string literals (`text`) to `bpchar`, `date`, or `timestamp` when required
by context (matching PostgreSQL's `unknown` literal resolution, manual §10.1–§10.5). -/
def coerceLit : (t u : Ty) → Val t → Option (ElabM (Val u))
  | .text, .bpchar, (s : String) => some (pure s)
  | .text, .date, (s : String) => some (match parseDate s with
    | some d => pure d
    | none =>
      if isUnsupportedTemporalKeyword s then
        throw (.unsupported s!"temporal keyword {(trimAscii s).toLower}")
      else
        throw (.fail s!"invalid date literal {s}"))
  | .text, .timestamp, (s : String) => some (match parseTimestamp s with
    | some ts => pure ts
    | none =>
      if isUnsupportedTemporalKeyword s then
        throw (.unsupported s!"temporal keyword {(trimAscii s).toLower}")
      else
        throw (.fail s!"invalid timestamp literal {s}"))
  | _, _, _ => none

/-- Numeric promotion rank (`int2 < int4 < int < numeric < real`), or `none` for non-numeric types. -/
def numRank : Ty → Option Nat
  | .int2 => some 0
  | .int4 => some 1
  | .int => some 2
  | .numeric => some 3
  | .real => some 4
  | .text | .bool | .bpchar | .date | .timestamp | .interval => none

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
    else if t == .text && (u == .date || u == .timestamp) then u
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

/-- Map an `extract_<part>` operator wire name to its `DatePart`. -/
def parseDatePart : String → Option DatePart
  | "extract_year" => some .year
  | "extract_month" => some .month
  | "extract_day" => some .day
  | "extract_quarter" => some .quarter
  | "extract_dow" => some .dow
  | "extract_doy" => some .doy
  | "extract_hour" => some .hour
  | "extract_minute" => some .minute
  | "extract_second" => some .second
  | _ => none

/-- Operator resolution by canonical name and number of arguments. Numeric
operators resolve across `int4`, `int` (`int8`), `numeric`, and `real` (`float8`)
using PostgreSQL's numeric promotion hierarchy (`int4 < int < numeric < real`);
`%` (`mod`) is defined on integer types (`int4`, `int`) and `numeric`. Temporal
operators resolve `date`/`timestamp`/`interval` arithmetic and `extract_*`. `concat` is
on `text`, and comparisons use `cmpTy`. Any other name or arity is a protocol error;
`IN (list)` is not an operator but a derived form the elaborator expands (`inList`). -/
def resolveOp (name : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  match name, args with
  | "pos", [_] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .pos2⟩
    | .int4 => pure ⟨_, _, .pos4⟩
    | .int => pure ⟨_, _, .pos⟩
    | .numeric => pure ⟨_, _, .posN⟩
    | .real => pure ⟨_, _, .posR⟩
    | _ => pure ⟨_, _, .pos⟩
  | "neg", [some .interval] => pure ⟨_, _, .negIntervalOp⟩
  | "neg", [_] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .neg2⟩
    | .int4 => pure ⟨_, _, .neg4⟩
    | .int => pure ⟨_, _, .neg⟩
    | .numeric => pure ⟨_, _, .negN⟩
    | .real => pure ⟨_, _, .negR⟩
    | _ => pure ⟨_, _, .neg⟩
  | "add", [some .date, some .interval] => pure ⟨_, _, .dateAddInterval⟩
  | "add", [some .timestamp, some .interval] => pure ⟨_, _, .timestampAddInterval⟩
  | "add", [some .date, some .int4] | "add", [some .date, some .int2] =>
    pure ⟨_, _, .dateAddInt4⟩
  | "add", [some .interval, some .interval] => pure ⟨_, _, .addInterval⟩
  | "add", [_, _] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .add2⟩
    | .int4 => pure ⟨_, _, .add4⟩
    | .int => pure ⟨_, _, .add⟩
    | .numeric => pure ⟨_, _, .addN⟩
    | .real => pure ⟨_, _, .addR⟩
    | _ => pure ⟨_, _, .add⟩
  | "sub", [some .date, some .interval] => pure ⟨_, _, .dateSubInterval⟩
  | "sub", [some .timestamp, some .interval] => pure ⟨_, _, .timestampSubInterval⟩
  | "sub", [some .date, some .int4] | "sub", [some .date, some .int2] =>
    pure ⟨_, _, .dateSubInt4⟩
  | "sub", [some .date, some .date] => pure ⟨_, _, .dateSubDate⟩
  | "sub", [some .interval, some .interval] => pure ⟨_, _, .subInterval⟩
  | "sub", [_, _] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .sub2⟩
    | .int4 => pure ⟨_, _, .sub4⟩
    | .int => pure ⟨_, _, .sub⟩
    | .numeric => pure ⟨_, _, .subN⟩
    | .real => pure ⟨_, _, .subR⟩
    | _ => pure ⟨_, _, .sub⟩
  | "mul", [_, _] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .mul2⟩
    | .int4 => pure ⟨_, _, .mul4⟩
    | .int => pure ⟨_, _, .mul⟩
    | .numeric => pure ⟨_, _, .mulN⟩
    | .real => pure ⟨_, _, .mulR⟩
    | _ => pure ⟨_, _, .mul⟩
  | "div", [_, _] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .div2⟩
    | .int4 => pure ⟨_, _, .div4⟩
    | .int => pure ⟨_, _, .div⟩
    | .numeric => pure ⟨_, _, .divN⟩
    | .real => pure ⟨_, _, .divR⟩
    | _ => pure ⟨_, _, .div⟩
  | "mod", [_, _] => do
    match ← arithTy args with
    | .int2 => pure ⟨_, _, .mod2⟩
    | .int4 => pure ⟨_, _, .mod4⟩
    | .int => pure ⟨_, _, .mod⟩
    | .numeric => pure ⟨_, _, .modN⟩
    | .real => throw (.unsupported "operator mod on real")
    | _ => pure ⟨_, _, .mod⟩
  | "concat", [_, _] => pure ⟨_, _, .concat⟩
  | "like", [some .bpchar, _] => pure ⟨_, _, .likeBpchar⟩
  | "like", [_, _] => pure ⟨_, _, .like⟩
  | "like_escape", [some .bpchar, _, _] => pure ⟨_, _, .likeBpcharEscape⟩
  | "like_escape", [_, _, _] => pure ⟨_, _, .likeEscape⟩
  | "substring_from", [_, _] => pure ⟨_, _, .substringFrom⟩
  | "substring_from_for", [_, _, _] => pure ⟨_, _, .substringFromFor⟩
  | "lt", [a, b] => pure ⟨_, _, .lt (cmpTy a b)⟩
  | "le", [a, b] => pure ⟨_, _, .le (cmpTy a b)⟩
  | "gt", [a, b] => pure ⟨_, _, .gt (cmpTy a b)⟩
  | "ge", [a, b] => pure ⟨_, _, .ge (cmpTy a b)⟩
  | "ne", [a, b] => pure ⟨_, _, .ne (cmpTy a b)⟩
  | opName, [arg] =>
    match parseDatePart opName with
    | some p =>
      match arg with
      | some .date => pure ⟨_, _, .extractDate p⟩
      | some .timestamp | none => pure ⟨_, _, .extractTimestamp p⟩
      | some t => throw (.unsupported s!"extract on {tyName t}")
    | none => throw (.fail s!"unknown operator {opName}/1")
  | _, _ => throw (.fail s!"unknown operator {name}/{args.length}")

/-- Function resolution by SQL function name and argument types. -/
def resolveFn (fn : String) (args : List (Option Ty)) :
    ElabM ((args : List Ty) × (ret : Ty) × Op args ret) :=
  match fn, args with
  | "round", [some .real] => pure ⟨_, _, .roundR1⟩
  | "round", [_] => pure ⟨_, _, .roundN1⟩
  | "round", [_, _] => pure ⟨_, _, .roundN2⟩
  | "abs", [some .int2] => pure ⟨_, _, .abs2⟩
  | "abs", [some .int4] => pure ⟨_, _, .abs4⟩
  | "abs", [some .int] => pure ⟨_, _, .abs⟩
  | "abs", [some .real] => pure ⟨_, _, .absR⟩
  | "abs", [some .numeric] => pure ⟨_, _, .absN⟩
  | "abs", [none] => pure ⟨_, _, .abs⟩
  | "upper", [_] => pure ⟨_, _, .upper⟩
  | "lower", [_] => pure ⟨_, _, .lower⟩
  | fnName, [_] =>
    if let some rest := fnName.dropPrefix? "cast_numeric:" then
      match rest.toString.splitOn ":" with
      | [pStr, sStr] =>
        match pStr.toNat?, sStr.toNat? with
        | some p, some s => pure ⟨[.numeric], .numeric, .castNumeric p s⟩
        | _, _ => throw (.fail s!"invalid cast_numeric parameters `{fnName}`")
      | _ => throw (.fail s!"invalid cast_numeric parameters `{fnName}`")
    else throw (.unsupported s!"function {fnName}/1")
  | _, _ => throw (.unsupported s!"function {fn}/{args.length}")

/-- Map a statistical aggregate wire name to its `StatKind`. -/
def parseStatKind : String → Option StatKind
  | "stddev_samp" => some .stddevSamp
  | "stddev_pop" => some .stddevPop
  | "var_samp" => some .varSamp
  | "var_pop" => some .varPop
  | _ => none

/-- Aggregate resolution by canonical wire name and argument types. -/
def resolveAgg (name : String) (args : List Ty) :
    ElabM ((ret : Ty) × AggOp args ret) :=
  match name, args with
  | "countStar", [] => pure ⟨.int, .countStar⟩
  | "count", [t] => pure ⟨.int, .count t⟩
  | "sum", [.int2] => pure ⟨.int, .sum2⟩
  | "sum", [.int4] => pure ⟨.int, .sum4⟩
  | "sum", [.int] => pure ⟨.numeric, .sum8⟩
  | "sum", [.real] => pure ⟨.real, .sumR⟩
  | "sum", [.numeric] => pure ⟨.numeric, .sumN⟩
  | "sum", [t] => throw (.unsupported s!"aggregate sum on {tyName t}")
  | "avg", [.int2] => pure ⟨.numeric, .avg2⟩
  | "avg", [.int4] => pure ⟨.numeric, .avg4⟩
  | "avg", [.int] => pure ⟨.numeric, .avg8⟩
  | "avg", [.real] => pure ⟨.real, .avgR⟩
  | "avg", [.numeric] => pure ⟨.numeric, .avgN⟩
  | "avg", [t] => throw (.unsupported s!"aggregate avg on {tyName t}")
  | "min", [.bool] => throw (.unsupported "aggregate min on bool")
  | "min", [t] => pure ⟨t, .min t⟩
  | "max", [.bool] => throw (.unsupported "aggregate max on bool")
  | "max", [t] => pure ⟨t, .max t⟩
  | name, [t] =>
    match parseStatKind name with
    | some k =>
      match t with
      | .int2 => pure ⟨.numeric, .stat2 k⟩
      | .int4 => pure ⟨.numeric, .stat4 k⟩
      | .int => pure ⟨.numeric, .stat8 k⟩
      | .numeric => pure ⟨.numeric, .statN k⟩
      | .real => pure ⟨.real, .statR k⟩
      | _ => throw (.unsupported s!"aggregate {name} on {tyName t}")
    | none => throw (.fail s!"unknown aggregate {name}/1")
  | _, _ => throw (.fail s!"unknown aggregate {name}/{args.length}")

/-- A value as JSON: an integer, a string, a Boolean, `{"real": <IEEE-754 bits>}`,
`{"numeric": "<decimal string>"}`, `{"date": "YYYY-MM-DD"}`,
`{"timestamp": "YYYY-MM-DD HH:MM:SS[.ffffff]"}`, or
`{"interval": {"months": ..., "days": ..., "usec": ...}}`. -/
def render : (t : Ty) → Val t → Json
  | .int, v => .num (Int64.toInt v)
  | .int2, v => .num (Int16.toInt v)
  | .int4, v => .num (Int32.toInt v)
  | .text, v => .str v
  | .bool, v => .bool v
  | .real, v => Json.mkObj [("real", .num v.toBits.toNat)]
  | .bpchar, v => .str v
  | .numeric, v => Json.mkObj [("numeric", .str v.toString)]
  | .date, v => Json.mkObj [("date", .str (formatDate v))]
  | .timestamp, v => Json.mkObj [("timestamp", .str (formatTimestamp v))]
  | .interval, v => Json.mkObj [("interval", Json.mkObj [
      ("months", .num v.months),
      ("days", .num v.days),
      ("usec", .num v.usec)])]

end Postgres

/-- The runner's front end for `Postgres`. -/
def postgres : FrontEnd Sqlemma.Postgres where
  ty := Postgres.ty
  tyName := Postgres.tyName
  lit := Postgres.lit
  promote := Postgres.promote
  explicitCast := Postgres.explicitCast
  coerceLit := Postgres.coerceLit
  resolveOp := Postgres.resolveOp
  resolveFn := Postgres.resolveFn
  resolveAgg := Postgres.resolveAgg
  render := Postgres.render
  env := ()

end Sqlemma.Runner
