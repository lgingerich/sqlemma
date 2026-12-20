module

/-!
# PostgreSQL `NUMERIC` / `DECIMAL` exact decimal arithmetic

Pure compute definitions for `Postgres.Numeric` (`SPEC.md` §5, PostgreSQL manual §8.1.2, §9.3).
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

/-- An exact decimal number `coeff * 10^(-scale)` or one of PostgreSQL's special `numeric`
values (`+Infinity`, `-Infinity`, `NaN`; PostgreSQL manual §8.1.2). Finite `scale` is
preserved so `1.0` (`.finite 10 1`) and `1.00` (`.finite 100 2`) are distinct values with
the same grouping key (`keyIsId .numeric = false`). -/
inductive Numeric where
  | finite (coeff : Int) (scale : Nat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- Strip trailing fractional zeros from `(coeff, scale)` by structural recursion on `scale`. -/
def Numeric.normalizeAux (coeff : Int) : Nat → Numeric
  | 0 => .finite coeff 0
  | s + 1 =>
    if coeff % 10 == 0 then Numeric.normalizeAux (coeff / 10) s
    else .finite coeff (s + 1)

/-- Canonical grouping key of a `Numeric`: `.finite 0 0` for zero, unique representation with
no trailing fractional zeros for non-zero finite values, and identity on `±Infinity`/`NaN`. -/
def Numeric.normalize : Numeric → Numeric
  | .finite coeff scale =>
    if coeff == 0 then .finite 0 0
    else Numeric.normalizeAux coeff scale
  | .posInf => .posInf
  | .negInf => .negInf
  | .nan => .nan

/-- Format a `Numeric` as an exact decimal string preserving its `scale` (e.g.
`.finite 10 1 ↦ "1.0"`, `.finite (-5) 2 ↦ "-0.05"`, `.posInf ↦ "Infinity"`,
`.negInf ↦ "-Infinity"`, `.nan ↦ "NaN"`). Injective on `Numeric`. -/
def Numeric.toString : Numeric → String
  | .posInf => "Infinity"
  | .negInf => "-Infinity"
  | .nan => "NaN"
  | .finite coeff scale =>
    if scale == 0 then
      Int.repr coeff
    else
      let sign := if coeff < 0 then "-" else ""
      let mag := coeff.natAbs
      let d := 10 ^ scale
      let intPart := mag / d
      let fracStr := Nat.repr (mag % d)
      let pad := String.ofList (List.replicate (scale - fracStr.length) '0')
      s!"{sign}{intPart}.{pad}{fracStr}"

/-- Exact comparison of two `Numeric` values (PostgreSQL `numeric_cmp`):
`-Infinity < finite < +Infinity < NaN`, with `NaN = NaN` and finite values compared by
`a * 10^sb` vs `b * 10^sa`. -/
def cmpNumeric : Numeric → Numeric → Ordering
  | .finite a sa, .finite b sb => compare (a * Int.ofNat (10 ^ sb)) (b * Int.ofNat (10 ^ sa))
  | .nan, .nan => .eq
  | .nan, _ => .gt
  | _, .nan => .lt
  | .posInf, .posInf => .eq
  | .posInf, _ => .gt
  | _, .posInf => .lt
  | .negInf, .negInf => .eq
  | .negInf, _ => .lt
  | _, .negInf => .gt

/-- Unary negation on `Numeric`. -/
def negNumeric : Numeric → Numeric
  | .finite c s => .finite (-c) s
  | .posInf => .negInf
  | .negInf => .posInf
  | .nan => .nan

/-- Absolute value on `Numeric`. -/
def absNumeric : Numeric → Numeric
  | .finite c s => .finite (Int.ofNat c.natAbs) s
  | .posInf => .posInf
  | .negInf => .posInf
  | .nan => .nan

/-- Exact `numeric` addition aligning finite operands to `max sa sb` (PostgreSQL `add_var`).
Associative and commutative with identity `.finite 0 0` across all values including
`±Infinity` and `NaN` (`+Infinity + -Infinity = NaN`). -/
def addNumeric : Numeric → Numeric → Numeric
  | .nan, _ | _, .nan => .nan
  | .posInf, .negInf | .negInf, .posInf => .nan
  | .posInf, _ | _, .posInf => .posInf
  | .negInf, _ | _, .negInf => .negInf
  | .finite a sa, .finite b sb =>
    let s := max sa sb
    .finite (a * Int.ofNat (10 ^ (s - sa)) + b * Int.ofNat (10 ^ (s - sb))) s

/-- Exact `numeric` subtraction (`addNumeric a (negNumeric b)`). -/
def subNumeric (a b : Numeric) : Numeric :=
  addNumeric a (negNumeric b)

/-- Exact `numeric` multiplication (`sa + sb` for finite operands; `±Infinity * 0 = NaN`;
PostgreSQL `mul_var`). -/
def mulNumeric : Numeric → Numeric → Numeric
  | .nan, _ | _, .nan => .nan
  | .posInf, .posInf | .negInf, .negInf => .posInf
  | .posInf, .negInf | .negInf, .posInf => .negInf
  | .posInf, .finite b _ | .finite b _, .posInf =>
    if b == 0 then .nan else if b > 0 then .posInf else .negInf
  | .negInf, .finite b _ | .finite b _, .negInf =>
    if b == 0 then .nan else if b > 0 then .negInf else .posInf
  | .finite a sa, .finite b sb => .finite (a * b) (sa + sb)

/-- Divide `num` by positive `den`, rounding half away from zero (PostgreSQL
`numeric` rounding rule). -/
def roundHalfAwayFromZero (num : Int) (den : Nat) : Int :=
  let mag := num.natAbs
  let q := mag / den
  let r := mag % den
  let rounded := if 2 * r ≥ den then q + 1 else q
  if num < 0 then -(Int.ofNat rounded) else Int.ofNat rounded

/-- Base-10000 (`NBASE`, `DEC_DIGITS = 4`) weight and leading base-10000 digit of a finite
`Numeric`, matching PostgreSQL's `NumericVar` representation (`src/backend/utils/adt/numeric.c`).
Returns `(0, 0)` for zero. -/
def numericWeightAndFirstDigit (coeff : Int) (scale : Nat) : Int × Nat :=
  if coeff == 0 then (0, 0)
  else
    let mag := coeff.natAbs
    let d := (Nat.repr mag).length
    let msd10 : Int := Int.ofNat d - 1 - Int.ofNat scale
    let w : Int := Int.ediv msd10 4
    let shift : Int := 4 * w + Int.ofNat scale
    let firstDigit : Nat :=
      if shift ≥ 0 then mag / (10 ^ shift.toNat)
      else mag * (10 ^ (-shift).toNat)
    (w, firstDigit)

/-- Result display scale for finite `a / b` (`b ≠ 0`), matching PostgreSQL's `select_div_scale`
(`src/backend/utils/adt/numeric.c`): guarantees at least `NUMERIC_MIN_SIG_DIGITS` (16)
significant digits capped at `NUMERIC_MAX_RESULT_SCALE` (1000), and never below `max(sa, sb)`
even when `max(sa, sb) > 1000`. -/
def selectDivScale (a : Int) (sa : Nat) (b : Int) (sb : Nat) : Nat :=
  let (w1, f1) := numericWeightAndFirstDigit a sa
  let (w2, f2) := numericWeightAndFirstDigit b sb
  let qweight : Int := w1 - w2 - (if f1 ≤ f2 then 1 else 0)
  let sigScale : Int := 16 - 4 * qweight
  let baseScale : Nat := max sa sb
  max baseScale (if sigScale > 0 then min 1000 sigScale.toNat else 0)

/-- Maximum display scale of PostgreSQL `NUMERIC` (`NUMERIC_MAX_DISPLAY_SCALE = 16383`,
PostgreSQL manual §8.1.2). -/
def numericMaxScale : Nat := 16383

/-- Maximum integer digits before the decimal point of PostgreSQL `NUMERIC` (`131072`,
PostgreSQL manual §8.1.2). -/
def numericMaxIntDigits : Nat := 131072

/-- Whether a `Numeric` value is within PostgreSQL's `NUMERIC` limits (`scale ≤ 16383` and
at most `131072` digits before the decimal point; `NaN` and `±Infinity` are always valid). -/
def isValidNumeric : Numeric → Bool
  | .posInf | .negInf | .nan => true
  | .finite coeff scale =>
    if scale > numericMaxScale then false
    else if coeff == 0 then true
    else
      let mag := coeff.natAbs
      -- Fast path: `2^435000 < 10^131072 ≤ 10^(131072 + scale)`.
      if Nat.log2 mag < 435000 then true
      else mag < 10 ^ (numericMaxIntDigits + scale)

/-- Return `.ok (some n)` if `n` is within PostgreSQL's `NUMERIC` bounds, else `.error ()`
(`numeric_value_out_of_range`, SQLSTATE 22003). -/
def checkedNumeric (n : Numeric) : Except Unit (Option Numeric) :=
  if isValidNumeric n then .ok (some n) else .error ()

/-- Exact `numeric` square root of a non-negative `Numeric` `v` at display scale `s`
with half-away-from-zero rounding (matching PostgreSQL's `numeric_stddev_internal` in
`src/backend/utils/adt/numeric.c`, which passes the same `rscale = select_div_scale(...)`
to both `div_var` and `sqrt_var`). -/
def sqrtNumeric : Numeric → Numeric
  | .nan => .nan
  | .posInf => .posInf
  | .negInf => .nan
  | .finite c s =>
    if c ≤ 0 then .finite 0 s
    else
      let m : Nat := c.natAbs * (10 ^ s)
      let r : Nat := Nat.sqrt m
      let q : Nat := if 4 * m ≥ (2 * r + 1) * (2 * r + 1) then r + 1 else r
      .finite (Int.ofNat q) s

/-- Exact `numeric` division for a non-zero divisor `b`, using PostgreSQL's
`select_div_scale` and rounding half away from zero. Handles `NaN` and `±Infinity`
per PostgreSQL `numeric_div`. -/
def divNumericNonZero : Numeric → Numeric → Numeric
  | .nan, _ | _, .nan => .nan
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => .nan
  | .finite _ _, .posInf | .finite _ _, .negInf => .finite 0 0
  | .posInf, .finite b _ => if b > 0 then .posInf else .negInf
  | .negInf, .finite b _ => if b > 0 then .negInf else .posInf
  | .finite a sa, .finite b sb =>
    let rscale := selectDivScale a sa b sb
    let signedNum := if b < 0 then -a else a
    let num := signedNum * Int.ofNat (10 ^ (sb + rscale))
    let den := b.natAbs * (10 ^ sa)
    .finite (roundHalfAwayFromZero num den) rscale

/-- `numeric` division (`numeric_div`): `NaN / x = x / NaN = NaN` (even for `x = 0`),
else raises `division_by_zero` (SQLSTATE 22012) on a zero divisor, else delegates to
`divNumericNonZero` and checks PostgreSQL's `NUMERIC` bounds (`numeric_value_out_of_range`,
SQLSTATE 22003). -/
def divNumeric : Numeric → Numeric → Except Unit (Option Numeric)
  | .nan, _ | _, .nan => .ok (some .nan)
  | _, .finite 0 _ => .error ()
  | a, b => checkedNumeric (divNumericNonZero a b)

/-- `numeric` remainder (`numeric_mod`): `NaN % x = x % NaN = NaN` (even for `x = 0`),
else raises `division_by_zero` (SQLSTATE 22012) on a zero divisor, `±Infinity % nonzero = NaN`,
`finite % ±Infinity = finite` (preserving scale), else truncated-division remainder at scale
`max sa sb`. -/
def modNumeric : Numeric → Numeric → Except Unit (Option Numeric)
  | .nan, _ | _, .nan => .ok (some .nan)
  | _, .finite 0 _ => .error ()
  | .posInf, _ | .negInf, _ => .ok (some .nan)
  | .finite a sa, .posInf | .finite a sa, .negInf => .ok (some (.finite a sa))
  | .finite a sa, .finite b sb =>
    let s := max sa sb
    let ac := a * Int.ofNat (10 ^ (s - sa))
    let bc := b * Int.ofNat (10 ^ (s - sb))
    .ok (some (.finite (ac.tmod bc) s))

/-- Checked conversion of a `Numeric` to IEEE-754 `float8` (PostgreSQL `numeric_float8`):
preserves `NaN` and `±Infinity`, and raises `numeric_value_out_of_range` (`SQLSTATE 22003`)
when a non-zero finite `Numeric` overflows to `±Infinity` or underflows to `±0.0`. -/
def evalNumericToReal : Numeric → Except Unit (Option Float)
  | .nan => .ok (some (0.0 / 0.0))
  | .posInf => .ok (some (1.0 / 0.0))
  | .negInf => .ok (some (-1.0 / 0.0))
  | .finite c s =>
    if c == 0 then .ok (some 0.0)
    else
      let mag := Float.ofScientific c.natAbs true s
      if mag.isInf || (mag.toBits &&& 0x7fffffffffffffff == 0) then .error ()
      else .ok (some (if c < 0 then -mag else mag))

/-- Checked conversion of a `Numeric` to IEEE-754 `float4` (PostgreSQL `numeric_float4`):
preserves `NaN` and `±Infinity`, and raises `numeric_value_out_of_range` (`SQLSTATE 22003`)
when a non-zero finite `Numeric` overflows to `±Infinity` or underflows to `±0.0`. -/
def evalNumericToFloat4 : Numeric → Except Unit (Option Float32)
  | .nan => .ok (some ((0.0 : Float32) / (0.0 : Float32)))
  | .posInf => .ok (some ((1.0 : Float32) / (0.0 : Float32)))
  | .negInf => .ok (some ((-1.0 : Float32) / (0.0 : Float32)))
  | .finite c s =>
    if c == 0 then .ok (some (0.0 : Float32))
    else
      let mag := Float32.ofScientific c.natAbs true s
      if mag.isInf || (mag.toBits &&& 0x7fffffff == 0) then .error ()
      else .ok (some (if c < 0 then -mag else mag))

/-- Divide positive `r` by positive `s` with IEEE-754 round-half-to-even. -/
def divRoundHalfToEven (r s : Nat) : Nat :=
  let q := r / s
  let rem := r % s
  if 2 * rem > s then q + 1
  else if 2 * rem < s then q
  else if q % 2 == 0 then q
  else q + 1

/-- Adjust `(r, s, e10)` down while `r ≥ 10 * s` (bounded fuel). -/
def scaleSigUp : Nat → Nat → Nat → Int → Nat × Nat × Int
  | 0, r, s, e10 => (r, s, e10)
  | fuel + 1, r, s, e10 =>
    if r ≥ 10 * s then scaleSigUp fuel r (s * 10) (e10 + 1)
    else (r, s, e10)

/-- Adjust `(r, s, e10)` up while `r < s` (bounded fuel). -/
def scaleSigDown : Nat → Nat → Nat → Int → Nat × Nat × Int
  | 0, r, s, e10 => (r, s, e10)
  | fuel + 1, r, s, e10 =>
    if r < s then scaleSigDown fuel (r * 10) s (e10 - 1)
    else (r, s, e10)

/-- Convert an IEEE-754 `Float` to `Numeric` with `dig` significant digits (`dig ≥ 2`,
round-half-to-even, trailing fractional zeros stripped), matching PostgreSQL's
`snprintf("%.*g", dig, val)` (`DBL_DIG = 15` for `float8_numeric`, `FLT_DIG = 6` for
`float4_numeric`). Maps `NaN` to `.nan` and `±Infinity` to `.posInf`/`.negInf`. Error-free. -/
def floatToNumericWithDig (x : Float) (dig : Nat) : Numeric :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then
    if frac != 0 then .nan else if sign then .negInf else .posInf
  else if expBits == 0 && frac == 0 then .finite 0 0
  else
    let (mantissa, exp2) : Nat × Int :=
      if expBits == 0 then (frac, -1074)
      else ((1 <<< 52) + frac, (expBits : Int) - 1075)
    -- Exact positive rational `r0 / s0 = mantissa * 2^exp2`.
    let (r0, s0) : Nat × Nat :=
      if exp2 ≥ 0 then (mantissa * (2 ^ exp2.toNat), 1)
      else (mantissa, 2 ^ (-exp2).toNat)
    -- Estimate `e10 = floor(log10(r0 / s0))` and normalize so `1 ≤ r / s < 10`.
    let bitLen : Int := Int.ofNat (Nat.log2 mantissa)
    let est : Int := Int.ediv ((exp2 + bitLen) * 30103) 100000
    let (r1, s1) : Nat × Nat :=
      if est ≥ 0 then (r0, s0 * (10 ^ est.toNat))
      else (r0 * (10 ^ (-est).toNat), s0)
    let (r2, s2, e2) := scaleSigUp 8 r1 s1 est
    let (r3, s3, e3) := scaleSigDown 8 r2 s2 e2
    -- Round `(r3 / s3) * 10^(dig - 1)` to `dig` significant digits, half-to-even.
    let p1 := dig - 1
    let q0 := divRoundHalfToEven (r3 * (10 ^ p1)) s3
    let (digits, exp10) : Nat × Int :=
      if q0 ≥ 10 ^ dig then (q0 / 10, e3 - Int.ofNat (p1 - 1))
      else (q0, e3 - Int.ofNat p1)
    let raw : Numeric :=
      if exp10 ≥ 0 then
        let mag := digits * (10 ^ exp10.toNat)
        .finite (if sign then -(Int.ofNat mag) else Int.ofNat mag) 0
      else
        let sc := (-exp10).toNat
        .finite (if sign then -(Int.ofNat digits) else Int.ofNat digits) sc
    Numeric.normalize raw

/-- Convert an IEEE-754 `Float` to `Numeric` matching PostgreSQL's `float8_numeric`
(`DBL_DIG = 15` significant digits). Error-free. -/
def floatToNumeric (x : Float) : Numeric :=
  floatToNumericWithDig x 15

/-- Convert an IEEE-754 `Float32` to `Numeric` matching PostgreSQL's `float4_numeric`
(`FLT_DIG = 6` significant digits). Error-free. -/
def float4ToNumeric (x : Float32) : Numeric :=
  floatToNumericWithDig x.toFloat 6

/-- Cast a `Numeric` to `NUMERIC(p, s)`: preserves `NaN`, raises `numeric_value_out_of_range`
(SQLSTATE 22003) on `±Infinity` or if finite `|coeff| ≥ 10^p`, else rounds half away from
zero to scale `s`. -/
def evalCastNumeric (p s : Nat) : Numeric → Except Unit (Option Numeric)
  | .nan => .ok (some .nan)
  | .posInf | .negInf => .error ()
  | .finite coeff scale =>
    let c : Int :=
      if s ≥ scale then coeff * Int.ofNat (10 ^ (s - scale))
      else roundHalfAwayFromZero coeff (10 ^ (scale - s))
    if c.natAbs < 10 ^ p then .ok (some (.finite c s))
    else .error ()

/-- Evaluate `ROUND(x)` on `numeric`: preserves `NaN`/`±Infinity`, rounds finite values
half away from zero to scale `0` (PostgreSQL manual §9.3). -/
def evalRoundN1 : Numeric → Numeric
  | .nan => .nan
  | .posInf => .posInf
  | .negInf => .negInf
  | .finite coeff scale => .finite (roundHalfAwayFromZero coeff (10 ^ scale)) 0

/-- Evaluate `ROUND(x, s)` on `(numeric, int4)`: preserves `NaN`/`±Infinity`, rounds finite
values half away from zero to `s` decimal places (PostgreSQL manual §9.3, `numeric_round`).
Positive `s` is clamped to `numericMaxScale` (`16383`); negative `s` with `-s > numericMaxIntDigits`
(`131072`) returns `0`; otherwise the rounded result is checked against PostgreSQL's `NUMERIC`
bounds (`numeric_value_out_of_range`, SQLSTATE 22003). -/
def evalRoundN2 (x : Numeric) (s : Int32) : Except Unit (Option Numeric) :=
  match x with
  | .nan => .ok (some .nan)
  | .posInf => .ok (some .posInf)
  | .negInf => .ok (some .negInf)
  | .finite coeff scale =>
    let si := s.toInt
    if si ≥ 0 then
      let sn := min si.toNat numericMaxScale
      if sn ≥ scale then
        checkedNumeric (.finite (coeff * Int.ofNat (10 ^ (sn - scale))) sn)
      else
        checkedNumeric (.finite (roundHalfAwayFromZero coeff (10 ^ (scale - sn))) sn)
    else
      let k := (-si).toNat
      if k > numericMaxIntDigits then
        .ok (some (.finite 0 0))
      else
        let q := roundHalfAwayFromZero coeff (10 ^ (scale + k))
        if q == 0 then .ok (some (.finite 0 0))
        else checkedNumeric (.finite (q * Int.ofNat (10 ^ k)) 0)

end Postgres

end Sqlemma
