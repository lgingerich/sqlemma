module

/-!
# PostgreSQL `NUMERIC` / `DECIMAL` exact decimal arithmetic

Pure compute definitions for `Postgres.Numeric` (`SPEC.md` §5, PostgreSQL manual §8.1.2, §9.3).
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

/-- Base-10000 (`NBASE`, `DEC_DIGITS = 4`) weight and leading base-10000 digit of a `Numeric`,
matching PostgreSQL's `NumericVar` representation (`src/backend/utils/adt/numeric.c`).
Returns `(0, 0)` for zero. -/
def numericWeightAndFirstDigit (x : Numeric) : Int × Nat :=
  if x.coeff == 0 then (0, 0)
  else
    let mag := x.coeff.natAbs
    let d := (Nat.repr mag).length
    let msd10 : Int := Int.ofNat d - 1 - Int.ofNat x.scale
    let w : Int := Int.ediv msd10 4
    let shift : Int := 4 * w + Int.ofNat x.scale
    let firstDigit : Nat :=
      if shift ≥ 0 then mag / (10 ^ shift.toNat)
      else mag * (10 ^ (-shift).toNat)
    (w, firstDigit)

/-- Result display scale for `a / b` (`b ≠ 0`), matching PostgreSQL's `select_div_scale`
(`src/backend/utils/adt/numeric.c`): guarantees at least `NUMERIC_MIN_SIG_DIGITS` (16)
significant digits, at least `max(a.scale, b.scale)`, capped at `1000`. -/
def selectDivScale (a b : Numeric) : Nat :=
  let (w1, f1) := numericWeightAndFirstDigit a
  let (w2, f2) := numericWeightAndFirstDigit b
  let qweight : Int := w1 - w2 - (if f1 < f2 then 1 else 0)
  let sigScale : Int := 16 - 4 * qweight
  let baseScale : Nat := max a.scale b.scale
  if sigScale > Int.ofNat baseScale then min 1000 sigScale.toNat else baseScale

/-- Exact `numeric` square root of a non-negative `Numeric` `v` at display scale `v.scale`
with half-away-from-zero rounding (matching PostgreSQL's `sqrt_var` as called by
`numeric_stddev_internal` in `src/backend/utils/adt/numeric.c`). -/
def sqrtNumeric (v : Numeric) : Numeric :=
  if v.coeff ≤ 0 then ⟨0, v.scale⟩
  else
    let m : Nat := v.coeff.natAbs * (10 ^ v.scale)
    let r : Nat := Nat.sqrt m
    let q : Nat := if 4 * m ≥ (2 * r + 1) * (2 * r + 1) then r + 1 else r
    ⟨Int.ofNat q, v.scale⟩

/-- Exact `numeric` division for a non-zero divisor `b`, using PostgreSQL's
`select_div_scale` and rounding half away from zero. -/
def divNumericNonZero (a b : Numeric) : Numeric :=
  let rscale := selectDivScale a b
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

/-- Convert a `Numeric` to IEEE-754 `Float` without overflow/underflow checks
(used internally when formatting or checking statistical-aggregate numerators). -/
def numericToFloat (x : Numeric) : Float :=
  if x.coeff == 0 then 0.0
  else
    let mag := Float.ofScientific x.coeff.natAbs true x.scale
    if x.coeff < 0 then -mag else mag

/-- Checked conversion of a `Numeric` to IEEE-754 `float8` (PostgreSQL `numeric_float8`):
raises `numeric_value_out_of_range` (`SQLSTATE 22003`) when a non-zero `Numeric`
overflows to `±Infinity` or underflows to `±0.0`. -/
def evalNumericToReal (x : Numeric) : Except Unit (Option Float) :=
  if x.coeff == 0 then .ok (some 0.0)
  else
    let mag := Float.ofScientific x.coeff.natAbs true x.scale
    if mag.isInf || (mag.toBits &&& 0x7fffffffffffffff == 0) then .error ()
    else .ok (some (if x.coeff < 0 then -mag else mag))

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

/-- Convert a finite IEEE-754 `Float` to its shortest-round-trip `Numeric` decimal
(matching PostgreSQL's `float8_numeric` / Ryu output), erroring on `NaN` or `±Infinity`.
Trailing fractional zeros are stripped via `Numeric.normalize`. -/
def floatToNumeric (x : Float) : Except Unit (Option Numeric) :=
  let bits := x.toBits
  let sign := (bits >>> 63) != 0
  let expBits := ((bits >>> 52) &&& 0x7ff).toNat
  let frac := (bits &&& 0xfffffffffffff).toNat
  if expBits == 0x7ff then .error ()
  else if expBits == 0 && frac == 0 then .ok (some ⟨0, 0⟩)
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
        ⟨if sign then -(Int.ofNat mag) else Int.ofNat mag, 0⟩
      else
        let sc := (-exp10).toNat
        ⟨if sign then -(Int.ofNat digits) else Int.ofNat digits, sc⟩
    .ok (some (Numeric.normalize raw))

/-- Cast a `Numeric` to `NUMERIC(p, s)`: rounds half away from zero to scale `s`,
and raises `numeric_value_out_of_range` (SQLSTATE 22003) if `|coeff| ≥ 10^p`. -/
def evalCastNumeric (p s : Nat) (x : Numeric) : Except Unit (Option Numeric) :=
  let c : Int :=
    if s ≥ x.scale then x.coeff * Int.ofNat (10 ^ (s - x.scale))
    else roundHalfAwayFromZero x.coeff (10 ^ (x.scale - s))
  if c.natAbs < 10 ^ p then .ok (some ⟨c, s⟩)
  else .error ()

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

end Postgres

end Sqlemma
