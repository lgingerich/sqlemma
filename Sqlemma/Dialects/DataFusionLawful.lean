module

public import Sqlemma.Core.Lawful
public import Sqlemma.Dialects.CommonLawful
public import Sqlemma.Dialects.DataFusion
import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Analyses.KeysSound
import Sqlemma.Laws.Filter
import Sqlemma.Laws.FilterPush
import Sqlemma.NormalizeSound

/-!
# Lawfulness of the `DataFusion` dialect

Proves `LawfulDialect DataFusion` (`SPEC.md` §5, §12 M8), and instantiates
polymorphic laws and `normalize_sound` at `DataFusion`, highlighting the semantic
differences from `Postgres`:

* IEEE-754 non-trapping float division (`divFloat`) has `opErrorFree = true`, so
  `filter_split_equiv` certifies `Equiv` on a `float64` division predicate in
  `DataFusion` (where `Postgres` can only certify `RefinesRemoveErr`).
* DataFusion 56 / Arrow 60 float semantics (normalized `total_cmp` with `-0.0 = +0.0` and `NaN = NaN`
  for equality/scalar comparisons/grouping; unnormalized `total_cmp` with `-0.0 < +0.0` for `ORDER BY`),
  with `eqIsKeyEq` and `keyIsId` kept conservatively `false` on `float32`/`float64`
  (and `opErrorFree` kept conservatively `false` on wrapping integer `+`/`-`/`*`/unary `-`,
  while checked `/`/`%` trap on div-by-zero and `MIN / -1` / `MIN % -1`).
-/

@[expose] public section

namespace Sqlemma

namespace DataFusion

open Dialects

private theorem cmpDec_swap (x y : Decimal128) :
    (Decimal128.cmp x y).swap = Decimal128.cmp y x :=
  (Std.OrientedOrd.eq_swap
    (a := y.coeff * Int.ofNat (10 ^ x.scale))
    (b := x.coeff * Int.ofNat (10 ^ y.scale))).symm

private theorem cmpDec_le_trans (a b c : Decimal128)
    (hab : Decimal128.cmp a b ≠ .gt) (hbc : Decimal128.cmp b c ≠ .gt) :
    Decimal128.cmp a c ≠ .gt := by
  rw [Decimal128.cmp, compareInt_ne_gt_iff] at hab hbc ⊢
  exact decCmp_le_trans a.coeff b.coeff c.coeff a.scale b.scale c.scale hab hbc

private theorem cmp_swap (t : Ty) (x y : Val t) : (cmp t x y).swap = cmp t y x := by
  cases t with
  | bool => cases x <;> cases y <;> rfl
  | int8 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | int16 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | int32 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | int64 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | uint8 => exact (Std.OrientedOrd.eq_swap (a := Int.ofNat y.toNat) (b := Int.ofNat x.toNat)).symm
  | uint16 => exact (Std.OrientedOrd.eq_swap (a := Int.ofNat y.toNat) (b := Int.ofNat x.toNat)).symm
  | uint32 => exact (Std.OrientedOrd.eq_swap (a := Int.ofNat y.toNat) (b := Int.ofNat x.toNat)).symm
  | uint64 => exact (Std.OrientedOrd.eq_swap (a := Int.ofNat y.toNat) (b := Int.ofNat x.toNat)).symm
  | float32 => exact (Std.OrientedOrd.eq_swap (a := float32OrderKey y) (b := float32OrderKey x)).symm
  | float64 => exact (Std.OrientedOrd.eq_swap (a := float64OrderKey y) (b := float64OrderKey x)).symm
  | utf8 => exact cmpText_swap x.toList y.toList
  | decimal128 => exact cmpDec_swap x y
  | date32 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | timestamp => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm

private theorem cmp_le_trans (t : Ty) (x y z : Val t) :
    cmp t x y ≠ .gt → cmp t y z ≠ .gt → cmp t x z ≠ .gt := by
  cases t with
  | bool => cases x <;> cases y <;> cases z <;> decide
  | int8 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | int16 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | int32 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | int64 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | uint8 => exact compareInt_le_trans (Int.ofNat x.toNat) (Int.ofNat y.toNat) (Int.ofNat z.toNat)
  | uint16 => exact compareInt_le_trans (Int.ofNat x.toNat) (Int.ofNat y.toNat) (Int.ofNat z.toNat)
  | uint32 => exact compareInt_le_trans (Int.ofNat x.toNat) (Int.ofNat y.toNat) (Int.ofNat z.toNat)
  | uint64 => exact compareInt_le_trans (Int.ofNat x.toNat) (Int.ofNat y.toNat) (Int.ofNat z.toNat)
  | float32 => exact compareInt_le_trans (float32OrderKey x) (float32OrderKey y) (float32OrderKey z)
  | float64 => exact compareInt_le_trans (float64OrderKey x) (float64OrderKey y) (float64OrderKey z)
  | utf8 => exact cmpText_le_trans x.toList y.toList z.toList
  | decimal128 => exact cmpDec_le_trans x y z
  | date32 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | timestamp => exact compareInt_le_trans x.toInt y.toInt z.toInt

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Env) (xs : Args args)
    (h : Row.hasNull (D := DataFusion) xs = true) :
    evalOp env f xs = .ok none := by
  cases f with
  | negInt _ | absInt _ | negDec | absDec | upper | lower | cast _ _ =>
    dsimp only [evalOp]
    exact strict1_of_hasNull (D := DataFusion) _ xs h
  | negFloat w | absFloat w =>
    cases w <;> (dsimp only [evalOp]; exact strict1_of_hasNull (D := DataFusion) _ xs h)
  | lt _ | le _ | gt _ | ge _ | ne _
  | addInt _ | subInt _ | mulInt _ | divInt _ | modInt _
  | addDec | subDec | mulDec | divDec | modDec | concat =>
    dsimp only [evalOp]
    exact strict2_of_hasNull (D := DataFusion) _ xs h
  | addFloat w | subFloat w | mulFloat w | divFloat w | modFloat w =>
    cases w <;> (dsimp only [evalOp]; exact strict2_of_hasNull (D := DataFusion) _ xs h)

private theorem evalCast_ne_error (src dst : Ty) (ht : isTotalCast src dst = true)
    (x : Val src) : evalCast src dst x ≠ .error () := by
  cases src <;> cases dst <;> first | (cases ht; done) | (intro h; cases h)

private theorem opErrorFree_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (hf : opErrorFree f = true) (env : Env) (xs : Args args) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | addInt _ | subInt _ | mulInt _ | divInt _ | modInt _ | negInt _ | absInt _
  | negDec | absDec | addDec | subDec | mulDec | divDec | modDec => cases hf
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_ne_error _ (fun _ _ h => by cases h) xs
  | upper | lower =>
    exact strict1_ne_error _ (fun _ h => by cases h) xs
  | negFloat w | absFloat w =>
    cases w <;> exact strict1_ne_error _ (fun _ h => by cases h) xs
  | addFloat w | subFloat w | mulFloat w | divFloat w | modFloat w =>
    cases w <;> exact strict2_ne_error _ (fun _ _ h => by cases h) xs
  | cast src =>
    exact strict1_ne_error _ (evalCast_ne_error src ret hf) xs

private theorem eqIsKeyEq_spec (t : Ty) (ht : eqIsKeyEq t = true) (x y : Val t) :
    evalEq t x y = .ok (some (decide (gkey t x = gkey t y))) := by
  cases t with
  | float32 | float64 => cases ht
  | bool | int8 | int16 | int32 | int64
  | uint8 | uint16 | uint32 | uint64
  | utf8 | decimal128 | date32 | timestamp => rfl

private theorem keyIsId_spec (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : gkey t x = gkey t y) : x = y := by
  cases t with
  | float32 | float64 | decimal128 => cases ht
  | bool | int8 | int16 | int32 | int64
  | uint8 | uint16 | uint32 | uint64
  | utf8 | date32 | timestamp => exact h

private theorem cmp_eq_of_keyIsId (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : cmp t x y = .eq) : x = y := by
  cases t with
  | float32 | float64 | decimal128 => cases ht
  | bool => cases x <;> cases y <;> first | rfl | cases h
  | int8 =>
    simp only [cmp] at h
    exact Int8.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)
  | int16 =>
    simp only [cmp] at h
    exact Int16.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)
  | int32 =>
    simp only [cmp] at h
    exact Int32.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)
  | int64 =>
    simp only [cmp] at h
    exact Int64.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)
  | uint8 =>
    simp only [cmp] at h
    have hi := (Std.LawfulEqCmp.compare_eq_iff_eq (a := Int.ofNat x.toNat) (b := Int.ofNat y.toNat)).mp h
    exact UInt8.toNat_inj.mp (Int.ofNat.inj hi)
  | uint16 =>
    simp only [cmp] at h
    have hi := (Std.LawfulEqCmp.compare_eq_iff_eq (a := Int.ofNat x.toNat) (b := Int.ofNat y.toNat)).mp h
    exact UInt16.toNat_inj.mp (Int.ofNat.inj hi)
  | uint32 =>
    simp only [cmp] at h
    have hi := (Std.LawfulEqCmp.compare_eq_iff_eq (a := Int.ofNat x.toNat) (b := Int.ofNat y.toNat)).mp h
    exact UInt32.toNat_inj.mp (Int.ofNat.inj hi)
  | uint64 =>
    simp only [cmp] at h
    have hi := (Std.LawfulEqCmp.compare_eq_iff_eq (a := Int.ofNat x.toNat) (b := Int.ofNat y.toNat)).mp h
    exact UInt64.toNat_inj.mp (Int.ofNat.inj hi)
  | utf8 =>
    exact String.toList_injective (cmpText_eq x.toList y.toList h)
  | date32 =>
    simp only [cmp] at h
    exact Int32.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)
  | timestamp =>
    simp only [cmp] at h
    exact Int64.toInt_inj.mp ((Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h)

private theorem addRaw_comm (a b : Decimal128) :
    Decimal128.addRaw a b = Decimal128.addRaw b a := by
  simp only [Decimal128.addRaw, Nat.max_comm, Int.add_comm]

private theorem ofNat_mul (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl

private theorem addRaw_assoc (a b c : Decimal128) :
    Decimal128.addRaw (Decimal128.addRaw a b) c =
      Decimal128.addRaw a (Decimal128.addRaw b c) := by
  rcases a with ⟨ac, as⟩
  rcases b with ⟨bc, bs⟩
  rcases c with ⟨cc, cs⟩
  simp only [Decimal128.addRaw, Int.add_mul, Int.mul_assoc, ofNat_mul, ← Nat.pow_add]
  have hs : max (max as bs) cs = max as (max bs cs) := Nat.max_assoc as bs cs
  have ha : (max as bs - as) + (max (max as bs) cs - max as bs) =
      max as (max bs cs) - as := by omega
  have hb1 : (max as bs - bs) + (max (max as bs) cs - max as bs) =
      max as (max bs cs) - bs := by omega
  have hb2 : (max bs cs - bs) + (max as (max bs cs) - max bs cs) =
      max as (max bs cs) - bs := by omega
  have hc : (max bs cs - cs) + (max as (max bs cs) - max bs cs) =
      max as (max bs cs) - cs := by omega
  rw [ha, hb1, hb2, hc, hs, Int.add_assoc]

private theorem sumCountDec_perm {xs ys : List (Args [.decimal128])}
    (h : xs.Perm ys) : sumCountDec xs = sumCountDec ys := by
  unfold sumCountDec
  refine foldl_perm _ (fun acc a b => ?_) h (Decimal128.mk 0 0, 0)
  rcases acc with ⟨s, n⟩
  cases a with
  | cons a ta =>
    cases ta
    cases b with
    | cons b tb =>
      cases tb
      cases a <;> cases b <;> simp only [Prod.mk.injEq]
      rename_i x y
      let x' : Decimal128 := x
      let y' : Decimal128 := y
      exact ⟨(addRaw_assoc s x' y').trans
        ((congrArg (Decimal128.addRaw s) (addRaw_comm x' y')).trans (addRaw_assoc s y' x').symm),
        trivial⟩

private theorem aggDupInsensitive_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggDupInsensitive f = true) (env : Env) (xs ys : List (Args args))
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar | count _ | sumInt _ | sumFloat _ | sumDec | avgInt _ | avgFloat _ => cases hf
  | min =>
    simp only [evalAgg]
    exact congrArg Except.ok (foldNonNull_min_dupInsensitive (cmp ret)
      (cmp_swap ret) (cmp_le_trans ret) (cmp_eq_of_keyIsId ret hf) hmem)
  | max =>
    simp only [evalAgg]
    exact congrArg Except.ok (foldNonNull_max_dupInsensitive (cmp ret)
      (cmp_swap ret) (cmp_le_trans ret) (cmp_eq_of_keyIsId ret hf) hmem)

private theorem aggPermInvariant_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggPermInvariant f = true) (env : Env) (xs ys : List (Args args))
    (hperm : xs.Perm ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar => simp only [evalAgg, hperm.length_eq]
  | count _ => simp only [evalAgg, countNonNull_perm hperm]
  | sumInt w => simp only [evalAgg, sumCountInt_perm (intValToInt w) hperm]
  | sumDec => simp only [evalAgg, sumCountDec_perm hperm]
  | sumFloat _ | avgInt _ | avgFloat _ => cases hf
  | min => exact aggDupInsensitive_spec (.min ret) hf env xs ys (fun _ => hperm.mem_iff)
  | max => exact aggDupInsensitive_spec (.max ret) hf env xs ys (fun _ => hperm.mem_iff)

private theorem aggErrorFree_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (_ : aggErrorFree f = true) (env : Env) (xs : List (Args args)) :
    evalAgg env f xs ≠ .error () := by
  cases f with
  | countStar | count _ | min | max => intro h; cases h
  | sumInt _ | sumDec =>
    simp only [evalAgg]
    split <;> (intro h; cases h)
  | avgInt _ =>
    simp only [evalAgg]
    split <;> (intro h; cases h)
  | sumFloat w =>
    cases w <;> (simp only [evalAgg]; split <;> (intro h; cases h))
  | avgFloat w =>
    cases w <;> (simp only [evalAgg]; split <;> (intro h; cases h))

private theorem constFoldOp_spec {args : List Ty} {ret : Ty} (f : Op args ret) (xs : Args args)
    (v : Option (Val ret)) (h : constFoldOp f xs = some v) (env : Env) :
    evalOp env f xs = .ok v := by
  cases env
  unfold constFoldOp at h
  cases f <;> simp only at h
  all_goals try cases h
  all_goals split at h
  all_goals cases h
  all_goals assumption

private theorem checkedInt_tdiv_ne_error (w : IntTy) (x y : Val w.toTy)
    (hsafe : isSafeIntDivisor w y = true) :
    checkedInt w ((intValToInt w x).tdiv (intValToInt w y)) ≠ .error () := by
  cases w with
  | i8 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int8.minValue.toInt) (hi := Int8.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide) (by decide) hsafe.1 hsafe.2
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i16 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int16.minValue.toInt) (hi := Int16.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide) (by decide) hsafe.1 hsafe.2
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i32 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int32.minValue.toInt) (hi := Int32.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide) (by decide) hsafe.1 hsafe.2
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i64 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int64.minValue.toInt) (hi := Int64.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide) (by decide) hsafe.1 hsafe.2
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u8 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt8.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt)) hsafe
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u16 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt16.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt)) hsafe
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u32 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt32.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt)) hsafe
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u64 =>
    simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe
    have ⟨h1, h2⟩ := tdiv_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt64.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt)) hsafe
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun

private theorem checkedInt_tmod_ne_error (w : IntTy) (x y : Val w.toTy) :
    checkedInt w ((intValToInt w x).tmod (intValToInt w y)) ≠ .error () := by
  cases w with
  | i8 =>
    have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int8.minValue.toInt) (hi := Int8.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide)
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i16 =>
    have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int16.minValue.toInt) (hi := Int16.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide)
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i32 =>
    have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int32.minValue.toInt) (hi := Int32.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide)
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | i64 =>
    have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
      (lo := Int64.minValue.toInt) (hi := Int64.maxValue.toInt)
      x.le_toInt x.toInt_le (by decide) (by decide)
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u8 =>
    have ⟨h1, h2⟩ := tmod_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt8.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt))
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u16 =>
    have ⟨h1, h2⟩ := tmod_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt16.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt))
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u32 =>
    have ⟨h1, h2⟩ := tmod_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt32.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt))
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun
  | u64 =>
    have ⟨h1, h2⟩ := tmod_in_unsigned_range (x := Int.ofNat x.toNat) (y := Int.ofNat y.toNat)
      (hi := Int.ofNat (UInt64.size - 1)) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt x.toNat_lt))
    simp only [checkedInt, intValToInt, h1, h2, and_self, ↓reduceIte]; exact nofun

private theorem isSafeIntDivisor_ne_zero (w : IntTy) (y : Val w.toTy)
    (hsafe : isSafeIntDivisor w y = true) : intValToInt w y ≠ 0 := by
  cases w <;> simp only [isSafeIntDivisor, decide_eq_true_eq] at hsafe <;> omega

private theorem opErrorFreeArgs_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (lits : HList (fun t => Option (Option (Val t))) args)
    (h : opErrorFreeArgs f lits = true) (env : Env) (xs : Args args)
    (hmatch : Row.matchesLitOpts (D := DataFusion) lits xs) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | divInt w =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> (intro herr; cases herr)
      | some y =>
        cases x₁ with
        | none => intro herr; cases herr
        | some x =>
          change (let yi := intValToInt w y
            if yi == 0 then .error () else checkedInt w ((intValToInt w x).tdiv yi)) ≠ .error ()
          have hnz : (intValToInt w y == 0) = false :=
            beq_false_of_ne (isSafeIntDivisor_ne_zero w y h)
          simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          exact checkedInt_tdiv_ne_error w x y h
  | modInt w =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> (intro herr; cases herr)
      | some y =>
        cases x₁ with
        | none => intro herr; cases herr
        | some x =>
          change (let yi := intValToInt w y
            if yi == 0 then Except.error ()
            else match checkedInt w ((intValToInt w x).tdiv yi) with
              | Except.error () => Except.error ()
              | Except.ok _ => checkedInt w ((intValToInt w x).tmod yi)) ≠ Except.error ()
          have hnz : (intValToInt w y == 0) = false :=
            beq_false_of_ne (isSafeIntDivisor_ne_zero w y h)
          simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          have hdiv := checkedInt_tdiv_ne_error w x y h
          cases hres : checkedInt w ((intValToInt w x).tdiv (intValToInt w y)) with
          | error e => exact absurd hres hdiv
          | ok _ => exact checkedInt_tmod_ne_error w x y
  | _ => cases h

private theorem isNotEqOp_spec {t : Ty} (f : Op [t, t] .bool)
    (hf : isNotEqOp f = true) (env : Env) (x y : Option (Val t)) :
    evalOp env f (.cons x (.cons y .nil)) =
      match x, y with
      | some a, some b => (evalEq t a b).map fun r => r.map (! ·)
      | _, _ => .ok none := by
  have hne : f = .ne t := of_decide_eq_true hf
  subst hne
  cases x with
  | none => rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      change Except.ok (some (decide (gkey t a ≠ gkey t b))) =
        Except.ok (some (!decide (gkey t a = gkey t b)))
      simp only [ne_eq, decide_not]

end DataFusion

/-- `DataFusion` satisfies every `LawfulDialect` obligation. -/
instance : LawfulDialect DataFusion where
  toBool_ofBool _ := rfl
  ofBool_toBool _ := rfl
  cmp_swap := DataFusion.cmp_swap
  cmp_le_trans := DataFusion.cmp_le_trans
  opStrict_spec := DataFusion.opStrict_spec
  opErrorFree_spec := DataFusion.opErrorFree_spec
  opErrorFreeArgs_spec := DataFusion.opErrorFreeArgs_spec
  constFoldOp_spec := DataFusion.constFoldOp_spec
  isNotEqOp_spec := fun {t} f hf env x y => by
    have h := DataFusion.isNotEqOp_spec f hf env x y
    cases x with
    | none => exact h
    | some a =>
      cases y with
      | none => exact h
      | some b =>
        change DataFusion.evalOp env f (.cons (some a) (.cons (some b) .nil)) =
          (DataFusion.evalEq t a b).map fun r => r.map (! ·)
        exact h
  eqIsKeyEq_spec := DataFusion.eqIsKeyEq_spec
  keyIsId_spec := DataFusion.keyIsId_spec
  evalAgg_nil _ f := by
    cases f with
    | sumFloat w | avgFloat w => cases w <;> rfl
    | _ => rfl
  aggPermInvariant_spec := DataFusion.aggPermInvariant_spec
  aggDupInsensitive_spec := DataFusion.aggDupInsensitive_spec
  aggErrorFree_spec := DataFusion.aggErrorFree_spec

/-! ## Non-vacuity examples at `DataFusion` -/

/-- A base table `f` with one `float64` column `x`. -/
private abbrev floatTable : Table DataFusion := ⟨"f", [.float64]⟩

/-- The predicate `x > 0.0` on a row of `floatTable`. -/
private abbrev xPos : Expr DataFusion [.row [.float64]] DataFusion.boolTy :=
  .call (.gt .float64) (.cons (.var (.here .here)) (.cons (.lit (some (0.0 : Float))) .nil))

/-- The predicate `1.0 / x > 2.0` on a row of `floatTable`. -/
private abbrev invGtTwo : Expr DataFusion [.row [.float64]] DataFusion.boolTy :=
  .call (.gt .float64)
    (.cons (.call (.divFloat .f64) (.cons (.lit (some (1.0 : Float))) (.cons (.var (.here .here)) .nil)))
      (.cons (.lit (some (2.0 : Float))) .nil))

/-- Concrete example of `filter_split_equiv` on a `float64` division predicate:
in `DataFusion`, `divFloat .f64` is IEEE-754 non-trapping (`opErrorFree = true`),
so splitting `σ[x > 0.0 ∧ 1.0 / x > 2.0](f)` into `σ[1.0 / x > 2.0](σ[x > 0.0](f))`
is a full `Equiv` (whereas in `Postgres` it is only `RefinesRemoveErr`). -/
example : Equiv (Γ := []) []
    (.filter (.scan floatTable) (.and xPos invGtTwo))
    (.filter (.filter (.scan floatTable) xPos) invGtTwo) :=
  filter_split_equiv (.scan floatTable) xPos invGtTwo
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example of `normalize_sound` on `DataFusion` at `.equiv` guarantee level. -/
example : Rel .equiv (Γ := []) []
    (.filter (.scan floatTable) (.and xPos invGtTwo))
    (normalize (D := DataFusion) [] .equiv 10 (.filter (.scan floatTable) (.and xPos invGtTwo))).1 :=
  normalize_sound (.filter (.scan floatTable) (.and xPos invGtTwo))

/-- Witness that `gkey .decimal128` is not injective (`keyIsId .decimal128 = false`):
`1.0` (`⟨10, 1⟩`) and `1.00` (`⟨100, 2⟩`) share the same normalized grouping key. -/
example : DataFusion.gkey .decimal128 ⟨10, 1⟩ = DataFusion.gkey .decimal128 ⟨100, 2⟩ ∧
    (⟨10, 1⟩ : DataFusion.Val .decimal128) ≠ ⟨100, 2⟩ :=
  ⟨rfl, by decide⟩

end Sqlemma
