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
significant digits, at least `max(sa, sb)`, capped at `1000`. -/
def selectDivScale (a : Int) (sa : Nat) (b : Int) (sb : Nat) : Nat :=
  let (w1, f1) := numericWeightAndFirstDigit a sa
  let (w2, f2) := numericWeightAndFirstDigit b sb
  let qweight : Int := w1 - w2 - (if f1 < f2 then 1 else 0)
  let sigScale : Int := 16 - 4 * qweight
  let baseScale : Nat := max sa sb
  if sigScale > Int.ofNat baseScale then min 1000 sigScale.toNat else baseScale

/-- Exact `numeric` square root of a non-negative `Numeric` `v` at display scale `s`
with half-away-from-zero rounding (matching PostgreSQL's `sqrt_var` as called by
`numeric_stddev_internal` in `src/backend/utils/adt/numeric.c`). -/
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
`divNumericNonZero`. -/
def divNumeric : Numeric → Numeric → Except Unit (Option Numeric)
  | .nan, _ | _, .nan => .ok (some .nan)
  | _, .finite 0 _ => .error ()
  | a, b => .ok (some (divNumericNonZero a b))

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

/-- Dragon4 digit-extraction loop: emits the shortest decimal significand in `(r - mMinus)/s .. (r + mPlus)/s`
(inclusive when `even`, strict otherwise) and its base-10 exponent `e10`. Guaranteed to finish
within 17 digits for every IEEE-754 binary64 value (`fuel := 24`). -/
def dragon4Digits (even : Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Int → Nat × Int
  | 0, acc, _, _, _, _, e10 => (acc, e10)
  | fuel + 1, acc, r, s, mMinus, mPlus, e10 =>
    let q := r / s
    let r' := r % s
    let low := if even then r' ≤ mMinus else r' < mMinus
    let high := if even then r' + mPlus ≥ s else r' + mPlus > s
    if low && !high then
      (acc * 10 + q, e10)
    else if !low && high then
      (acc * 10 + (q + 1), e10)
    else if low && high then
      let d :=
        if 2 * r' < s then q
        else if 2 * r' > s then q + 1
        else if q % 2 == 0 then q
        else q + 1
      (acc * 10 + d, e10)
    else
      dragon4Digits even fuel (acc * 10 + q) (r' * 10) s (mMinus * 10) (mPlus * 10) (e10 - 1)

/-- Scale `(r, s, mMinus, mPlus, e10)` down while `r + mPlus` exceeds `s` (at most a few steps
after the initial `log10` estimate). -/
def dragon4ScaleUp (even : Bool) : Nat → Nat → Nat → Nat → Nat → Int → Nat × Nat × Nat × Nat × Int
  | 0, r, s, mMinus, mPlus, e10 => (r, s, mMinus, mPlus, e10)
  | fuel + 1, r, s, mMinus, mPlus, e10 =>
    let tooHigh := if even then r + mPlus ≥ 10 * s else r + mPlus > 10 * s
    if tooHigh then
      dragon4ScaleUp even fuel r (s * 10) mMinus mPlus (e10 + 1)
    else
      (r, s, mMinus, mPlus, e10)

/-- Scale `(r, s, mMinus, mPlus, e10)` up while `r + mPlus` is below `s`. -/
def dragon4ScaleDown (even : Bool) : Nat → Nat → Nat → Nat → Nat → Int → Nat × Nat × Nat × Nat × Int
  | 0, r, s, mMinus, mPlus, e10 => (r, s, mMinus, mPlus, e10)
  | fuel + 1, r, s, mMinus, mPlus, e10 =>
    let tooLow := if even then r + mPlus < s else r + mPlus ≤ s
    if tooLow then
      dragon4ScaleDown even fuel (r * 10) s (mMinus * 10) (mPlus * 10) (e10 - 1)
    else
      (r, s, mMinus, mPlus, e10)

/-- Convert an IEEE-754 `Float` to `Numeric` (matching PostgreSQL's `float8_numeric` / Ryu
output): maps `NaN` to `.nan`, `±Infinity` to `.posInf`/`.negInf`, and finite floats to
their shortest-round-trip decimal with trailing fractional zeros stripped. Error-free. -/
def floatToNumeric (x : Float) : Numeric :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then
    if frac != 0 then .nan else if sign then .negInf else .posInf
  else if expBits == 0 && frac == 0 then .finite 0 0
  else
    let (mantissa, exp2, isLowerBoundary) : Nat × Int × Bool :=
      if expBits == 0 then (frac, -1074, false)
      else ((1 <<< 52) + frac, (expBits : Int) - 1075, frac == 0 && expBits > 1)
    let even := mantissa % 2 == 0
    -- Initial exact rational interval `(r - mMinus)/s .. (r + mPlus)/s`
    let (r0, s0, mm0, mp0) : Nat × Nat × Nat × Nat :=
      if exp2 ≥ 0 then
        let e := exp2.toNat
        if isLowerBoundary then
          (mantissa * (2 ^ (e + 2)), 4, 2 ^ e, 2 ^ (e + 1))
        else
          (mantissa * (2 ^ (e + 1)), 2, 2 ^ e, 2 ^ e)
      else
        let k := (-exp2).toNat
        if isLowerBoundary then
          (mantissa * 4, 2 ^ (k + 2), 1, 2)
        else
          (mantissa * 2, 2 ^ (k + 1), 1, 1)
    -- Estimate `e10 = floor(log10(x))` using `log10(2) ≈ 30103/100000`, then scale once.
    let bitLen : Int := Int.ofNat (Nat.log2 mantissa)
    let est : Int := Int.ediv ((exp2 + bitLen) * 30103) 100000
    let (r1, s1, mm1, mp1) : Nat × Nat × Nat × Nat :=
      if est ≥ 0 then
        let p := 10 ^ est.toNat
        (r0, s0 * p, mm0, mp0)
      else
        let p := 10 ^ (-est).toNat
        (r0 * p, s0, mm0 * p, mp0 * p)
    let (r2, s2, mm2, mp2, e2) := dragon4ScaleUp even 8 r1 s1 mm1 mp1 est
    let (r3, s3, mm3, mp3, e3) := dragon4ScaleDown even 8 r2 s2 mm2 mp2 e2
    let (digits, exp10) := dragon4Digits even 24 0 r3 s3 mm3 mp3 e3
    let raw : Numeric :=
      if exp10 ≥ 0 then
        let mag := digits * (10 ^ exp10.toNat)
        .finite (if sign then -(Int.ofNat mag) else Int.ofNat mag) 0
      else
        let sc := (-exp10).toNat
        .finite (if sign then -(Int.ofNat digits) else Int.ofNat digits) sc
    Numeric.normalize raw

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
values half away from zero to `s` decimal places (PostgreSQL manual §9.3). Raises an error
on finite values if `|s| > 1000` to prevent unbounded decimal expansion. -/
def evalRoundN2 (x : Numeric) (s : Int32) : Except Unit (Option Numeric) :=
  match x with
  | .nan => .ok (some .nan)
  | .posInf => .ok (some .posInf)
  | .negInf => .ok (some .negInf)
  | .finite coeff scale =>
    let si := s.toInt
    if si > 1000 || si < -1000 then .error ()
    else if si ≥ 0 then
      let sn := si.toNat
      if sn ≥ scale then
        .ok (some (.finite (coeff * Int.ofNat (10 ^ (sn - scale))) sn))
      else
        .ok (some (.finite (roundHalfAwayFromZero coeff (10 ^ (scale - sn))) sn))
    else
      let k := (-si).toNat
      let q := roundHalfAwayFromZero coeff (10 ^ (scale + k))
      .ok (some (.finite (q * Int.ofNat (10 ^ k)) 0))

end Postgres

end Sqlemma
