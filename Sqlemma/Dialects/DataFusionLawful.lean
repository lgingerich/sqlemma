module

public import Sqlemma.Core.Lawful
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

private theorem cmpText_swap : ∀ (xs ys : List Char), (cmpText xs ys).swap = cmpText ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, d :: ds => by
    simp only [cmpText, Ordering.swap_then, cmpText_swap cs ds]
    congr 1
    exact (Std.OrientedOrd.eq_swap (a := d.val) (b := c.val)).symm

private theorem cmpText_le_trans : ∀ (xs ys zs : List Char),
    cmpText xs ys ≠ .gt → cmpText ys zs ≠ .gt → cmpText xs zs ≠ .gt
  | [], [], [], _, _ => by intro h; cases h
  | [], [], _ :: _, _, _ => by intro h; cases h
  | [], _ :: _, [], _, hyz => absurd rfl hyz
  | [], _ :: _, _ :: _, _, _ => by intro h; cases h
  | _ :: _, [], _, hxy, _ => absurd rfl hxy
  | _ :: _, _ :: _, [], _, hyz => absurd rfl hyz
  | c :: cs, d :: ds, e :: es, hxy, hyz => by
    simp only [cmpText] at hxy hyz ⊢
    cases hcd : compare c.val d.val <;> cases hde : compare d.val e.val
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_trans (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_of_lt_of_eq (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · rw [hde] at hyz; exact absurd rfl hyz
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_of_eq_of_lt (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · have hce : compare c.val e.val = .eq :=
        Std.TransCmp.eq_trans (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hcd] at hxy; rw [hde] at hyz; rw [hce]
      exact cmpText_le_trans cs ds es hxy hyz
    · rw [hde] at hyz; exact absurd rfl hyz
    · rw [hcd] at hxy; exact absurd rfl hxy
    · rw [hcd] at hxy; exact absurd rfl hxy
    · rw [hcd] at hxy; exact absurd rfl hxy

private theorem compareInt_le_trans (a b c : Int)
    (hab : compare a b ≠ .gt) (hbc : compare b c ≠ .gt) : compare a c ≠ .gt := by
  have hab' : (compare a b).isLE := by
    cases h : compare a b
    · rfl
    · rfl
    · exact absurd h hab
  have hbc' : (compare b c).isLE := by
    cases h : compare b c
    · rfl
    · rfl
    · exact absurd h hbc
  have hac' := Std.TransCmp.isLE_trans (cmp := fun x y : Int => compare x y) hab' hbc'
  intro hgt
  rw [hgt] at hac'
  cases hac'

private theorem compareInt_ne_gt_iff (a b : Int) : compare a b ≠ .gt ↔ a ≤ b := by
  simp only [compare, compareOfLessAndEq]
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun _ => Int.le_of_lt hlt, fun _ h => by cases h⟩
  · by_cases heq : a = b
    · subst heq
      simp only [Int.lt_irrefl, ↓reduceIte]
      exact ⟨fun _ => Int.le_refl _, fun _ h => by cases h⟩
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd rfl h, fun h => by omega⟩

private theorem cmpDec_swap (x y : Decimal128) :
    (Decimal128.cmp x y).swap = Decimal128.cmp y x :=
  (Std.OrientedOrd.eq_swap
    (a := y.coeff * Int.ofNat (10 ^ x.scale))
    (b := x.coeff * Int.ofNat (10 ^ y.scale))).symm

private theorem cmpDec_le_trans (a b c : Decimal128)
    (hab : Decimal128.cmp a b ≠ .gt) (hbc : Decimal128.cmp b c ≠ .gt) :
    Decimal128.cmp a c ≠ .gt := by
  rw [Decimal128.cmp, compareInt_ne_gt_iff] at hab hbc ⊢
  have hpa : (0 : Int) < Int.ofNat (10 ^ a.scale) := by
    change (0 : Int) < ((10 ^ a.scale : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hpb : (0 : Int) < Int.ofNat (10 ^ b.scale) := by
    change (0 : Int) < ((10 ^ b.scale : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hpc : (0 : Int) < Int.ofNat (10 ^ c.scale) := by
    change (0 : Int) < ((10 ^ c.scale : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have h1 : a.coeff * Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ c.scale) ≤
      b.coeff * Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ c.scale) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hpc)
  have h2 : b.coeff * Int.ofNat (10 ^ c.scale) * Int.ofNat (10 ^ a.scale) ≤
      c.coeff * Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ a.scale) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hpa)
  have hmid : b.coeff * Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ c.scale) =
      b.coeff * Int.ofNat (10 ^ c.scale) * Int.ofNat (10 ^ a.scale) := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ a.scale)), ← Int.mul_assoc]
  have h3 : a.coeff * Int.ofNat (10 ^ c.scale) * Int.ofNat (10 ^ b.scale) ≤
      c.coeff * Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ b.scale) := by
    have h12 := Int.le_trans h1 (hmid ▸ h2)
    have hl : a.coeff * Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ c.scale) =
        a.coeff * Int.ofNat (10 ^ c.scale) * Int.ofNat (10 ^ b.scale) := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ b.scale)), ← Int.mul_assoc]
    have hr : c.coeff * Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ a.scale) =
        c.coeff * Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ b.scale) := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ b.scale)), ← Int.mul_assoc]
    rw [← hl, ← hr]
    exact h12
  exact Int.le_of_mul_le_mul_right h3 hpb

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

private theorem strict1_of_hasNull {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (xs : Args [a]) (h : Row.hasNull (D := DataFusion) xs = true) :
    strict1 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => rfl
      | some _ => cases h

private theorem strict1_ne_error {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (hf : ∀ x, f x ≠ .error ()) (xs : Args [a]) :
    strict1 f xs ≠ .error () := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => intro h; cases h
      | some x => exact hf x

private theorem strict2_of_hasNull {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r)))
    (xs : Args [a, b]) (h : Row.hasNull (D := DataFusion) xs = true) :
    strict2 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons y xs =>
      cases xs with
      | nil =>
        cases x with
        | none => rfl
        | some x =>
          cases y with
          | none => rfl
          | some y => cases h

private theorem strict2_ne_error {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r)))
    (hf : ∀ x y, f x y ≠ .error ()) (xs : Args [a, b]) :
    strict2 f xs ≠ .error () := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons y xs =>
      cases xs with
      | nil =>
        cases x with
        | none => intro h; cases h
        | some x =>
          cases y with
          | none => intro h; cases h
          | some y => exact hf x y

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Env) (xs : Args args)
    (h : Row.hasNull (D := DataFusion) xs = true) :
    evalOp env f xs = .ok none := by
  cases f with
  | negInt _ | absInt _ | negDec | absDec | upper | lower | cast _ _ =>
    exact strict1_of_hasNull _ xs h
  | negFloat w | absFloat w =>
    cases w <;> exact strict1_of_hasNull _ xs h
  | lt _ | le _ | gt _ | ge _ | ne _
  | addInt _ | subInt _ | mulInt _ | divInt _ | modInt _
  | addDec | subDec | mulDec | divDec | modDec | concat =>
    exact strict2_of_hasNull _ xs h
  | addFloat w | subFloat w | mulFloat w | divFloat w | modFloat w =>
    cases w <;> exact strict2_of_hasNull _ xs h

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

private theorem cmpText_eq : ∀ (xs ys : List Char), cmpText xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | c :: cs, d :: ds, h => by
    simp only [cmpText] at h
    cases hcd : compare c.val d.val with
    | lt => rw [hcd] at h; cases h
    | gt => rw [hcd] at h; cases h
    | eq =>
      rw [hcd] at h
      have hval : c.val = d.val :=
        (Std.LawfulEqCmp.compare_eq_iff_eq (a := c.val) (b := d.val)).mp hcd
      have hc : c = d := Char.ext hval
      rw [hc, cmpText_eq cs ds h]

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

private theorem countNonNull_perm {t : Ty} {xs ys : List (Args [t])}
    (h : xs.Perm ys) : countNonNull xs = countNonNull ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [countNonNull, ih]
  | swap a b _ =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        cases a <;> cases b <;> simp only [countNonNull]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumCountInt_perm (w : IntTy) {xs ys : List (Args [w.toTy])}
    (h : xs.Perm ys) : sumCountInt w xs = sumCountInt w ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a with
      | none => exact ih
      | some x =>
        change (let (s, n) := sumCountInt w _; (intValToInt w x + s, n + 1)) =
               (let (s, n) := sumCountInt w _; (intValToInt w x + s, n + 1))
        rw [ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCountInt w l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            change (let (s', n') := (let (s'', n'') := sumCountInt w l; (intValToInt w x + s'', n'' + 1));
                    (intValToInt w y + s', n' + 1)) =
                   (let (s', n') := (let (s'', n'') := sumCountInt w l; (intValToInt w y + s'', n'' + 1));
                    (intValToInt w x + s', n' + 1))
            rw [h]
            dsimp only
            exact congrArg (·, n + 1 + 1) (by omega)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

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
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCountDec, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCountDec l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCountDec, h, Prod.mk.injEq]
            refine ⟨?_, trivial⟩
            let x' : Decimal128 := x
            let y' : Decimal128 := y
            exact (addRaw_assoc y' x' s).symm.trans
              ((congrArg (Decimal128.addRaw · s) (addRaw_comm y' x')).trans (addRaw_assoc x' y' s))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldNonNull_none_iff {t : Ty} (pick : Val t → Val t → Val t) :
    ∀ xs : List (Args [t]),
      foldNonNull pick xs = none ↔ ∀ x : Val t, (.cons (some x) .nil : Args [t]) ∉ xs
  | [] => by simp [foldNonNull]
  | .cons none .nil :: xs => by
    simp only [foldNonNull, List.mem_cons, HList.cons.injEq, reduceCtorEq, false_and, false_or]
    exact foldNonNull_none_iff pick xs
  | .cons (some x) .nil :: xs => by
    simp only [foldNonNull, List.mem_cons]
    cases foldNonNull pick xs with
    | none =>
      constructor
      · intro h; cases h
      · intro h; exact absurd (Or.inl rfl) (h x)
    | some _ =>
      constructor
      · intro h; cases h
      · intro h; exact absurd (Or.inl rfl) (h x)

private theorem cmp_self_ne_gt (t : Ty) (x : Val t) : cmp t x x ≠ .gt := by
  intro hgt
  have hsw := cmp_swap t x x
  rw [hgt] at hsw
  cases hsw

private theorem foldNonNull_min_spec (t : Ty) :
    ∀ (xs : List (Args [t])) (m : Val t),
      foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs = some m →
      (.cons (some m) .nil : Args [t]) ∈ xs ∧
      ∀ y : Val t, (.cons (some y) .nil : Args [t]) ∈ xs → cmp t m y ≠ .gt
  | [], _, h => by cases h
  | .cons none .nil :: xs, m, h => by
    obtain ⟨hm, hle⟩ := foldNonNull_min_spec t xs m h
    refine ⟨List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with heq | hy'
    · cases heq
    · exact hle y hy'
  | .cons (some x) .nil :: xs, m, h => by
    simp only [foldNonNull] at h
    cases hxs : foldNonNull (fun x y => if cmp t x y == .gt then y else x) xs with
    | none =>
      rw [hxs] at h
      obtain rfl := Option.some.inj h
      have hnone := (foldNonNull_none_iff _ xs).mp hxs
      refine ⟨List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with heq | hy'
      · cases heq
        exact cmp_self_ne_gt t x
      · exact absurd hy' (hnone y)
    | some k =>
      rw [hxs] at h
      dsimp only at h
      obtain ⟨hkmem, hkle⟩ := foldNonNull_min_spec t xs k hxs
      cases hcmp : cmp t x k with
      | gt =>
        rw [hcmp] at h
        change some k = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem _ hkmem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          have hsw := cmp_swap t x k
          rw [hcmp] at hsw
          rw [← hsw]
          exact nofun
        · exact hkle y hy'
      | lt =>
        rw [hcmp] at h
        change some x = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          exact cmp_self_ne_gt t x
        · exact cmp_le_trans t x k y (by rw [hcmp]; exact nofun) (hkle y hy')
      | eq =>
        rw [hcmp] at h
        change some x = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          exact cmp_self_ne_gt t x
        · exact cmp_le_trans t x k y (by rw [hcmp]; exact nofun) (hkle y hy')

private theorem foldNonNull_max_spec (t : Ty) :
    ∀ (xs : List (Args [t])) (m : Val t),
      foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs = some m →
      (.cons (some m) .nil : Args [t]) ∈ xs ∧
      ∀ y : Val t, (.cons (some y) .nil : Args [t]) ∈ xs → cmp t y m ≠ .gt
  | [], _, h => by cases h
  | .cons none .nil :: xs, m, h => by
    obtain ⟨hm, hle⟩ := foldNonNull_max_spec t xs m h
    refine ⟨List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with heq | hy'
    · cases heq
    · exact hle y hy'
  | .cons (some x) .nil :: xs, m, h => by
    simp only [foldNonNull] at h
    cases hxs : foldNonNull (fun x y => if cmp t x y == .lt then y else x) xs with
    | none =>
      rw [hxs] at h
      obtain rfl := Option.some.inj h
      have hnone := (foldNonNull_none_iff _ xs).mp hxs
      refine ⟨List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with heq | hy'
      · cases heq
        exact cmp_self_ne_gt t x
      · exact absurd hy' (hnone y)
    | some k =>
      rw [hxs] at h
      dsimp only at h
      obtain ⟨hkmem, hkle⟩ := foldNonNull_max_spec t xs k hxs
      cases hcmp : cmp t x k with
      | lt =>
        rw [hcmp] at h
        change some k = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem _ hkmem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          rw [hcmp]
          exact nofun
        · exact hkle y hy'
      | gt =>
        rw [hcmp] at h
        change some x = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          exact cmp_self_ne_gt t x
        · have hkx : cmp t k x ≠ .gt := by
            have hsw := cmp_swap t x k
            rw [hcmp] at hsw
            rw [← hsw]
            exact nofun
          exact cmp_le_trans t y k x (hkle y hy') hkx
      | eq =>
        rw [hcmp] at h
        change some x = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          exact cmp_self_ne_gt t x
        · have hkx : cmp t k x ≠ .gt := by
            have hsw := cmp_swap t x k
            rw [hcmp] at hsw
            rw [← hsw]
            exact nofun
          exact cmp_le_trans t y k x (hkle y hy') hkx

private theorem aggDupInsensitive_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggDupInsensitive f = true) (env : Env) (xs ys : List (Args args))
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar | count _ | sumInt _ | sumFloat _ | sumDec | avgInt _ | avgFloat _ => cases hf
  | min =>
    have ht : keyIsId ret = true := hf
    simp only [evalAgg]
    congr 1
    cases h1 : foldNonNull (fun x y => if cmp ret x y == .gt then y else x) xs with
    | none =>
      have hnone := (foldNonNull_none_iff _ xs).mp h1
      symm
      exact (foldNonNull_none_iff _ ys).mpr fun x hx => hnone x ((hmem _).mpr hx)
    | some m₁ =>
      obtain ⟨hm₁, hle₁⟩ := foldNonNull_min_spec ret xs m₁ h1
      cases h2 : foldNonNull (fun x y => if cmp ret x y == .gt then y else x) ys with
      | none =>
        exact absurd ((hmem _).mp hm₁) ((foldNonNull_none_iff _ ys).mp h2 m₁)
      | some m₂ =>
        obtain ⟨hm₂, hle₂⟩ := foldNonNull_min_spec ret ys m₂ h2
        have h12 : cmp ret m₁ m₂ ≠ .gt := hle₁ m₂ ((hmem _).mpr hm₂)
        have h21 : cmp ret m₂ m₁ ≠ .gt := hle₂ m₁ ((hmem _).mp hm₁)
        have heq : cmp ret m₁ m₂ = .eq := by
          cases hc : cmp ret m₁ m₂ with
          | eq => rfl
          | gt => exact absurd hc h12
          | lt =>
            have hsw := cmp_swap ret m₁ m₂
            rw [hc] at hsw
            exact absurd hsw.symm h21
        exact congrArg some (cmp_eq_of_keyIsId ret ht m₁ m₂ heq)
  | max =>
    have ht : keyIsId ret = true := hf
    simp only [evalAgg]
    congr 1
    cases h1 : foldNonNull (fun x y => if cmp ret x y == .lt then y else x) xs with
    | none =>
      have hnone := (foldNonNull_none_iff _ xs).mp h1
      symm
      exact (foldNonNull_none_iff _ ys).mpr fun x hx => hnone x ((hmem _).mpr hx)
    | some m₁ =>
      obtain ⟨hm₁, hle₁⟩ := foldNonNull_max_spec ret xs m₁ h1
      cases h2 : foldNonNull (fun x y => if cmp ret x y == .lt then y else x) ys with
      | none =>
        exact absurd ((hmem _).mp hm₁) ((foldNonNull_none_iff _ ys).mp h2 m₁)
      | some m₂ =>
        obtain ⟨hm₂, hle₂⟩ := foldNonNull_max_spec ret ys m₂ h2
        have h21 : cmp ret m₂ m₁ ≠ .gt := hle₁ m₂ ((hmem _).mpr hm₂)
        have h12 : cmp ret m₁ m₂ ≠ .gt := hle₂ m₁ ((hmem _).mp hm₁)
        have heq : cmp ret m₁ m₂ = .eq := by
          cases hc : cmp ret m₁ m₂ with
          | eq => rfl
          | gt => exact absurd hc h12
          | lt =>
            have hsw := cmp_swap ret m₁ m₂
            rw [hc] at hsw
            exact absurd hsw.symm h21
        exact congrArg some (cmp_eq_of_keyIsId ret ht m₁ m₂ heq)

private theorem aggPermInvariant_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggPermInvariant f = true) (env : Env) (xs ys : List (Args args))
    (hperm : xs.Perm ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar => simp only [evalAgg, hperm.length_eq]
  | count _ => simp only [evalAgg, countNonNull_perm hperm]
  | sumInt w => simp only [evalAgg, sumCountInt_perm w hperm]
  | sumDec => simp only [evalAgg, sumCountDec_perm hperm]
  | avgInt w => simp only [evalAgg, sumCountInt_perm w hperm]
  | sumFloat _ | avgFloat _ => cases hf
  | min => exact aggDupInsensitive_spec (.min ret) hf env xs ys (fun _ => hperm.mem_iff)
  | max => exact aggDupInsensitive_spec (.max ret) hf env xs ys (fun _ => hperm.mem_iff)

private theorem aggErrorFree_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggErrorFree f = true) (env : Env) (xs : List (Args args)) :
    evalAgg env f xs ≠ .error () := by
  cases f with
  | sumInt _ | sumDec => cases hf
  | countStar | count _ | min | max => intro h; cases h
  | avgInt _ =>
    simp only [evalAgg]
    split <;> (intro h; cases h)
  | sumFloat w =>
    cases w <;> (simp only [evalAgg]; split <;> (intro h; cases h))
  | avgFloat w =>
    cases w <;> (simp only [evalAgg]; split <;> (intro h; cases h))

end DataFusion

/-- `DataFusion` satisfies every `LawfulDialect` obligation. -/
instance : LawfulDialect DataFusion where
  toBool_ofBool _ := rfl
  ofBool_toBool _ := rfl
  cmp_swap := DataFusion.cmp_swap
  cmp_le_trans := DataFusion.cmp_le_trans
  opStrict_spec := DataFusion.opStrict_spec
  opErrorFree_spec := DataFusion.opErrorFree_spec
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
  filter_split_equiv (.scan floatTable) xPos invGtTwo (Expr.errorFree_sound rfl)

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
