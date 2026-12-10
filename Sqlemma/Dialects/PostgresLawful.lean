module

public import Sqlemma.Core.Lawful
public import Sqlemma.Dialects.Postgres
import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Analyses.KeysSound
import Sqlemma.Laws.FilterPush

/-!
# Lawfulness of the `Postgres` dialect

Proves `LawfulDialect Postgres` (`SPEC.md` §5, §12), and instantiates at `Postgres`
the laws and analyses whose non-vacuity examples need a dialect flag to hold: the
polymorphic modules that state them import no dialect. The imports of
`Analyses/ErrorFreeSound.lean`, `Analyses/KeysSound.lean` and
`Laws/FilterPush.lean` serve only those examples and are not re-exported.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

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

private theorem cmpNumeric_le_trans (a b c : Numeric)
    (hab : cmpNumeric a b ≠ .gt) (hbc : cmpNumeric b c ≠ .gt) : cmpNumeric a c ≠ .gt := by
  cases a with
  | negInf =>
    cases c <;> simp [cmpNumeric]
  | nan =>
    cases b with
    | nan => cases c <;> simp [cmpNumeric] at hbc ⊢
    | posInf | negInf | finite _ _ => exact absurd rfl hab
  | posInf =>
    cases b with
    | negInf | finite _ _ => exact absurd rfl hab
    | posInf => cases c <;> simp [cmpNumeric] at hbc ⊢
    | nan => cases c <;> simp [cmpNumeric] at hbc ⊢
  | finite ac as =>
    cases b with
    | negInf => exact absurd rfl hab
    | nan =>
      cases c with
      | nan => simp [cmpNumeric]
      | posInf | negInf | finite _ _ => exact absurd rfl hbc
    | posInf =>
      cases c with
      | nan | posInf => simp [cmpNumeric]
      | negInf | finite _ _ => exact absurd rfl hbc
    | finite bc bs =>
      cases c with
      | nan | posInf => simp [cmpNumeric]
      | negInf => exact absurd rfl hbc
      | finite cc cs =>
        rw [cmpNumeric, compareInt_ne_gt_iff] at hab hbc ⊢
        have hpa : (0 : Int) < Int.ofNat (10 ^ as) := by
          change (0 : Int) < ((10 ^ as : Nat) : Int); exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
        have hpb : (0 : Int) < Int.ofNat (10 ^ bs) := by
          change (0 : Int) < ((10 ^ bs : Nat) : Int); exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
        have hpc : (0 : Int) < Int.ofNat (10 ^ cs) := by
          change (0 : Int) < ((10 ^ cs : Nat) : Int); exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
        have h1 : ac * Int.ofNat (10 ^ bs) * Int.ofNat (10 ^ cs) ≤
            bc * Int.ofNat (10 ^ as) * Int.ofNat (10 ^ cs) :=
          Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hpc)
        have h2 : bc * Int.ofNat (10 ^ cs) * Int.ofNat (10 ^ as) ≤
            cc * Int.ofNat (10 ^ bs) * Int.ofNat (10 ^ as) :=
          Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hpa)
        have hmid : bc * Int.ofNat (10 ^ as) * Int.ofNat (10 ^ cs) =
            bc * Int.ofNat (10 ^ cs) * Int.ofNat (10 ^ as) := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ as)), ← Int.mul_assoc]
        have h3 : ac * Int.ofNat (10 ^ cs) * Int.ofNat (10 ^ bs) ≤
            cc * Int.ofNat (10 ^ as) * Int.ofNat (10 ^ bs) := by
          have h12 := Int.le_trans h1 (hmid ▸ h2)
          have hl : ac * Int.ofNat (10 ^ bs) * Int.ofNat (10 ^ cs) =
              ac * Int.ofNat (10 ^ cs) * Int.ofNat (10 ^ bs) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ bs)), ← Int.mul_assoc]
          have hr : cc * Int.ofNat (10 ^ bs) * Int.ofNat (10 ^ as) =
              cc * Int.ofNat (10 ^ as) * Int.ofNat (10 ^ bs) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (10 ^ bs)), ← Int.mul_assoc]
          rw [← hl, ← hr]
          exact h12
        exact Int.le_of_mul_le_mul_right h3 hpb

private theorem cmpNumeric_swap (x y : Numeric) : (cmpNumeric x y).swap = cmpNumeric y x := by
  cases x <;> cases y <;> try rfl
  exact (Std.OrientedOrd.eq_swap (a := _ * Int.ofNat (10 ^ _)) (b := _ * Int.ofNat (10 ^ _))).symm

private theorem cmp_swap (t : Ty) (x y : Val t) : (cmp t x y).swap = cmp t y x := by
  cases t with
  | int => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | text => exact cmpText_swap x.toList y.toList
  | bool => cases x <;> cases y <;> rfl
  | int2 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | int4 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | float4 => exact (Std.OrientedOrd.eq_swap (a := float4OrderKey y) (b := float4OrderKey x)).symm
  | real => exact (Std.OrientedOrd.eq_swap (a := realOrderKey y) (b := realOrderKey x)).symm
  | bpchar => exact cmpText_swap (stripTrailingSpaces x).toList (stripTrailingSpaces y).toList
  | numeric => exact cmpNumeric_swap x y
  | date => exact (Std.OrientedOrd.eq_swap (α := Int) (a := y) (b := x)).symm
  | time => exact (Std.OrientedOrd.eq_swap (α := Int) (a := y) (b := x)).symm
  | timestamp => exact (Std.OrientedOrd.eq_swap (α := Int) (a := y) (b := x)).symm
  | interval => exact (Std.OrientedOrd.eq_swap (a := intervalKey y) (b := intervalKey x)).symm

private theorem cmp_le_trans (t : Ty) (x y z : Val t) :
    cmp t x y ≠ .gt → cmp t y z ≠ .gt → cmp t x z ≠ .gt := by
  cases t with
  | int => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | text => exact cmpText_le_trans x.toList y.toList z.toList
  | bool => cases x <;> cases y <;> cases z <;> decide
  | int2 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | int4 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | float4 => exact compareInt_le_trans (float4OrderKey x) (float4OrderKey y) (float4OrderKey z)
  | real => exact compareInt_le_trans (realOrderKey x) (realOrderKey y) (realOrderKey z)
  | bpchar =>
    exact cmpText_le_trans (stripTrailingSpaces x).toList
      (stripTrailingSpaces y).toList (stripTrailingSpaces z).toList
  | numeric => exact cmpNumeric_le_trans x y z
  | date => exact compareInt_le_trans x y z
  | time => exact compareInt_le_trans x y z
  | timestamp => exact compareInt_le_trans x y z
  | interval => exact compareInt_le_trans (intervalKey x) (intervalKey y) (intervalKey z)

private theorem strict1_of_hasNull {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (xs : Args [a]) (h : Row.hasNull (D := Postgres) xs = true) :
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
    (xs : Args [a, b]) (h : Row.hasNull (D := Postgres) xs = true) :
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

private theorem strict3_of_hasNull {a b c r : Ty}
    (f : Val a → Val b → Val c → Except Unit (Option (Val r)))
    (xs : Args [a, b, c]) (h : Row.hasNull (D := Postgres) xs = true) :
    strict3 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons y xs =>
      cases xs with
      | cons z xs =>
        cases xs with
        | nil =>
          cases x with
          | none => rfl
          | some x =>
            cases y with
            | none => rfl
            | some y =>
              cases z with
              | none => rfl
              | some z => cases h

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Unit) (xs : Args args)
    (h : Row.hasNull (D := Postgres) xs = true) :
    evalOp env f xs = .ok none := by
  cases f with
  | pos | pos2 | pos4 | posF4 | posR | posN =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | none => rfl
        | some _ => cases h
  | neg | neg2 | neg4 | negF4 | negR | negN | abs | abs2 | abs4 | absF4 | absR | absN
  | int2ToInt4 | int2ToInt | int2ToNumeric | int2ToFloat4 | int2ToReal
  | int4ToInt2 | intToInt2 | numericToInt2 | realToInt2
  | int4ToInt | int4ToFloat4 | int4ToReal | intToFloat4 | intToReal
  | float4ToReal | float4ToNumeric | realToFloat4 | numericToFloat4
  | float4ToInt2 | float4ToInt4 | float4ToInt
  | intToInt4 | realToInt4 | realToInt
  | bpcharToText | textToBpchar | padBpchar _
  | int4ToNumeric | intToNumeric | numericToReal | numericToInt4 | numericToInt | realToNumeric
  | castNumeric _ _
  | dateToTimestamp | timestampToDate | timestampToTime | timeToInterval | intervalToTime
  | negIntervalOp | extractDate _ | extractTimestamp _ | extractTime _
  | textToDate | roundN1 | roundR1 | upper | lower =>
    exact strict1_of_hasNull _ xs h
  | add | sub | mul | div | mod
  | add2 | sub2 | mul2 | div2 | mod2
  | add4 | sub4 | mul4 | div4 | mod4
  | addF4 | subF4 | mulF4 | divF4
  | addR | subR | mulR | divR
  | addN | subN | mulN | divN | modN
  | dateAddInterval | dateSubInterval | timestampAddInterval | timestampSubInterval
  | dateAddInt4 | dateSubInt4 | dateSubDate | addInterval | subInterval
  | dateAddTime | timeAddDate | timeSubTime | timeAddInterval | intervalAddTime | timeSubInterval
  | like | likeBpchar | substringFrom | roundN2
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_of_hasNull _ xs h
  | likeEscape | likeBpcharEscape | substringFromFor =>
    exact strict3_of_hasNull _ xs h

private theorem opErrorFree_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (hf : opErrorFree f = true) (env : Unit) (xs : Args args) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | neg | add | sub | mul | div | mod
  | neg2 | add2 | sub2 | mul2 | div2 | mod2 | abs2
  | neg4 | add4 | sub4 | mul4 | div4 | mod4 | abs | abs4
  | addF4 | subF4 | mulF4 | divF4
  | addR | subR | mulR | divR
  | addN | subN | mulN | divN | modN
  | int4ToInt2 | intToInt2 | numericToInt2 | realToInt2
  | realToFloat4 | numericToFloat4 | float4ToInt2 | float4ToInt4 | float4ToInt
  | intToInt4 | realToInt4 | realToInt | padBpchar _
  | numericToReal | numericToInt4 | numericToInt | castNumeric _ _
  | dateToTimestamp | dateAddTime | timeAddDate
  | dateAddInterval | dateSubInterval | timestampAddInterval | timestampSubInterval
  | dateAddInt4 | dateSubInt4 | dateSubDate
  | negIntervalOp | addInterval | subInterval
  | like | likeBpchar | likeEscape | likeBpcharEscape | substringFromFor
  | textToDate | roundN1 | roundN2 => cases hf
  | extractDate p =>
    cases p with
    | hour | minute | second => cases hf
    | year | month | day | quarter | dow | doy =>
      exact strict1_ne_error _ (fun _ h => by cases h) xs
  | extractTime p =>
    cases p with
    | year | month | day | quarter | dow | doy => cases hf
    | hour | minute | second =>
      exact strict1_ne_error _ (fun _ h => by cases h) xs
  | pos | pos2 | pos4 | posF4 | posR | posN =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil => intro h; cases h
  | negF4 | absF4 | negR | negN | absR | absN
  | int2ToInt4 | int2ToInt | int2ToNumeric | int2ToFloat4 | int2ToReal
  | int4ToInt | int4ToFloat4 | int4ToReal | intToFloat4 | intToReal
  | int4ToNumeric | intToNumeric | float4ToReal | float4ToNumeric | realToNumeric
  | bpcharToText | textToBpchar
  | timestampToDate | timestampToTime | timeToInterval | intervalToTime | extractTimestamp _
  | roundR1 | upper | lower =>
    exact strict1_ne_error _ (fun _ h => by cases h) xs
  | timeSubTime | timeAddInterval | intervalAddTime | timeSubInterval
  | substringFrom
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_ne_error _ (fun _ _ h => by cases h) xs

private theorem keyIsId_spec (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : gkey t x = gkey t y) : x = y := by
  cases t with
  | int | text | bool | int2 | int4 | date | time | timestamp => exact h
  | float4 | real | bpchar | numeric | interval => cases ht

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
  | float4 | real | bpchar | numeric | interval => cases ht
  | bool => cases x <;> cases y <;> first | rfl | cases h
  | int =>
    simp only [cmp] at h
    have hi : x.toInt = y.toInt :=
      (Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h
    exact Int64.toInt_inj.mp hi
  | int2 =>
    simp only [cmp] at h
    have hi : x.toInt = y.toInt :=
      (Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h
    exact Int16.toInt_inj.mp hi
  | int4 =>
    simp only [cmp] at h
    have hi : x.toInt = y.toInt :=
      (Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h
    exact Int32.toInt_inj.mp hi
  | text =>
    exact String.toList_injective (cmpText_eq x.toList y.toList h)
  | date =>
    simp only [cmp] at h
    exact (Std.LawfulEqCmp.compare_eq_iff_eq (α := Int) (a := x) (b := y)).mp h
  | time =>
    simp only [cmp] at h
    exact (Std.LawfulEqCmp.compare_eq_iff_eq (α := Int) (a := x) (b := y)).mp h
  | timestamp =>
    simp only [cmp] at h
    exact (Std.LawfulEqCmp.compare_eq_iff_eq (α := Int) (a := x) (b := y)).mp h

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

private theorem sumCount2_perm {xs ys : List (Args [.int2])}
    (h : xs.Perm ys) : sumCount2 xs = sumCount2 ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCount2, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCount2 l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCount2, h, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumCount4_perm {xs ys : List (Args [.int4])}
    (h : xs.Perm ys) : sumCount4 xs = sumCount4 ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCount4, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCount4 l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCount4, h, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumCount8_perm {xs ys : List (Args [.int])}
    (h : xs.Perm ys) : sumCount8 xs = sumCount8 ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCount8, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCount8 l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCount8, h, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem addNumeric_comm (a b : Numeric) : addNumeric a b = addNumeric b a := by
  cases a <;> cases b <;> try rfl
  simp only [addNumeric, Nat.max_comm, Int.add_comm]

private theorem ofNat_mul (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl

private theorem addNumeric_assoc (a b c : Numeric) :
    addNumeric (addNumeric a b) c = addNumeric a (addNumeric b c) := by
  cases a with
  | nan => cases b <;> cases c <;> rfl
  | posInf => cases b <;> cases c <;> rfl
  | negInf => cases b <;> cases c <;> rfl
  | finite ac as =>
    cases b with
    | nan => cases c <;> rfl
    | posInf => cases c <;> rfl
    | negInf => cases c <;> rfl
    | finite bc bs =>
      cases c with
      | nan | posInf | negInf => rfl
      | finite cc cs =>
        simp only [addNumeric, Int.add_mul, Int.mul_assoc, ofNat_mul, ← Nat.pow_add]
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

private theorem sumCountN_perm {xs ys : List (Args [.numeric])}
    (h : xs.Perm ys) : sumCountN xs = sumCountN ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCountN, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCountN l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCountN, h, Prod.mk.injEq]
            refine ⟨?_, trivial⟩
            let x' : Numeric := x
            let y' : Numeric := y
            exact (addNumeric_assoc y' x' s).symm.trans
              ((congrArg (addNumeric · s) (addNumeric_comm y' x')).trans (addNumeric_assoc x' y' s))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem statCountInt_perm {t : Ty} (toInt : Val t → Int) {xs ys : List (Args [t])}
    (h : xs.Perm ys) : statCountInt toInt xs = statCountInt toInt ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [statCountInt, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : statCountInt toInt l with ⟨s1, s2, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [statCountInt, h, Prod.mk.injEq]
            exact ⟨by omega, by omega, trivial⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem statCountN_perm {xs ys : List (Args [.numeric])}
    (h : xs.Perm ys) : statCountN xs = statCountN ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [statCountN, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : statCountN l with ⟨s1, s2, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [statCountN, h, Prod.mk.injEq]
            let x' : Numeric := x
            let y' : Numeric := y
            let x2 : Numeric := mulNumeric x' x'
            let y2 : Numeric := mulNumeric y' y'
            exact ⟨(addNumeric_assoc y' x' s1).symm.trans
                ((congrArg (addNumeric · s1) (addNumeric_comm y' x')).trans (addNumeric_assoc x' y' s1)),
              (addNumeric_assoc y2 x2 s2).symm.trans
                ((congrArg (addNumeric · s2) (addNumeric_comm y2 x2)).trans (addNumeric_assoc x2 y2 s2)),
              trivial⟩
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
    (hf : aggDupInsensitive f = true) (env : Unit) (xs ys : List (Args args))
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar | count _ | sum2 | sum4 | sum8 | sumF4 | sumR | sumN
  | avg2 | avg4 | avg8 | avgF4 | avgR | avgN
  | stat2 _ | stat4 _ | stat8 _ | statN _ | statF4 _ | statR _ => cases hf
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
    (hf : aggPermInvariant f = true) (env : Unit) (xs ys : List (Args args))
    (hperm : xs.Perm ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar => simp only [evalAgg, hperm.length_eq]
  | count _ => simp only [evalAgg, countNonNull_perm hperm]
  | sum2 => simp only [evalAgg, sumCount2_perm hperm]
  | sum4 => simp only [evalAgg, sumCount4_perm hperm]
  | sum8 => simp only [evalAgg, sumCount8_perm hperm]
  | sumN => simp only [evalAgg, sumCountN_perm hperm]
  | avg2 => simp only [evalAgg, sumCount2_perm hperm]
  | avg4 => simp only [evalAgg, sumCount4_perm hperm]
  | avg8 => simp only [evalAgg, sumCount8_perm hperm]
  | avgN => simp only [evalAgg, sumCountN_perm hperm]
  | stat2 _ => simp only [evalAgg, statCountInt_perm (t := .int2) Int16.toInt hperm]
  | stat4 _ => simp only [evalAgg, statCountInt_perm (t := .int4) Int32.toInt hperm]
  | stat8 _ => simp only [evalAgg, statCountInt_perm (t := .int) Int64.toInt hperm]
  | statN _ => simp only [evalAgg, statCountN_perm hperm]
  | sumF4 | sumR | avgF4 | avgR | statF4 _ | statR _ => cases hf
  | min => exact aggDupInsensitive_spec (.min ret) hf env xs ys (fun _ => hperm.mem_iff)
  | max => exact aggDupInsensitive_spec (.max ret) hf env xs ys (fun _ => hperm.mem_iff)

private theorem aggErrorFree_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggErrorFree f = true) (env : Unit) (xs : List (Args args)) :
    evalAgg env f xs ≠ .error () := by
  cases f with
  | sum2 | sum4 | sumF4 | sumR | sumN | avgF4 | avgR | avgN
  | statN _ | statF4 _ | statR _ => cases hf
  | sum8 | avg2 | avg4 | avg8 =>
    simp only [evalAgg]
    split <;> (intro h; cases h)
  | countStar | count _ | min | max | stat2 _ | stat4 _ | stat8 _ => intro h; cases h

end Postgres

/-- `Postgres` satisfies every `LawfulDialect` obligation. -/
instance : LawfulDialect Postgres where
  toBool_ofBool _ := rfl
  ofBool_toBool _ := rfl
  cmp_swap := Postgres.cmp_swap
  cmp_le_trans := Postgres.cmp_le_trans
  opStrict_spec := Postgres.opStrict_spec
  opErrorFree_spec := Postgres.opErrorFree_spec
  eqIsKeyEq_spec _ _ _ _ := rfl
  keyIsId_spec := Postgres.keyIsId_spec
  evalAgg_nil _ f := by cases f <;> rfl
  aggPermInvariant_spec := Postgres.aggPermInvariant_spec
  aggDupInsensitive_spec := Postgres.aggDupInsensitive_spec
  aggErrorFree_spec := Postgres.aggErrorFree_spec

/-! ## Non-vacuity examples at `Postgres`

Each needs a flag that a polymorphic dialect need not have; at `Postgres` the flag
is computed, so the examples discharge it by `rfl`. -/

/-- A base table `t` with one integer column `a`, for the examples. -/
private abbrev intTable : Table Postgres := ⟨"t", [.int]⟩

/-- The predicate `a = 1` on a row of `intTable`. -/
private abbrev aIsOne : Expr Postgres [.row [.int]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (1 : Int64)))

/-- Concrete example of `Expr.errorFree_sound`: `a = 1` cannot fail, since `=` at
`int` is key equality (`eqIsKeyEq`). -/
example : Expr.ErrorFree [] aIsOne := Expr.errorFree_sound rfl

/-- Concrete example of `filter_push_distinct_equiv`: `σ[a = 1](δ(t))` and `δ(σ[a = 1](t))`
are equivalent, since `a = 1` respects keys (`respectsKeys`, from `eqIsKeyEq`) and
Boolean keys are injective (`keyIsId boolTy`). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan intTable)) aIsOne)
    (.distinct (.filter (.scan intTable) aIsOne)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- A base table `r` with one `real` column `x`, for the example. -/
private abbrev realTable : Table Postgres := ⟨"r", [.real]⟩

/-- The predicate `x = 0.0` on a row of `realTable`. -/
private abbrev xIsZero : Expr Postgres [.row [.real]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (0.0 : Float)))

/-- Concrete example at `real`: `x = 0.0` still respects keys (`eqIsKeyEq .real = true`),
even though `keyIsId .real = false` (`-0.0` and `+0.0` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan realTable)) xIsZero)
    (.distinct (.filter (.scan realTable) xIsZero)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- A base table `f4` with one `float4` column `x`, for the example. -/
private abbrev float4Table : Table Postgres := ⟨"f4", [.float4]⟩

/-- The predicate `x = 0.0` on a row of `float4Table`. -/
private abbrev x4IsZero : Expr Postgres [.row [.float4]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (0.0 : Float32)))

/-- Concrete example at `float4`: `x = 0.0` still respects keys (`eqIsKeyEq .float4 = true`),
even though `keyIsId .float4 = false` (`-0.0` and `+0.0` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan float4Table)) x4IsZero)
    (.distinct (.filter (.scan float4Table) x4IsZero)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- A base table `b` with one `bpchar` column `s`, for the example. -/
private abbrev bpcharTable : Table Postgres := ⟨"b", [.bpchar]⟩

/-- The predicate `s = 'a'` on a row of `bpcharTable`. -/
private abbrev sIsA : Expr Postgres [.row [.bpchar]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some ("a" : String)))

/-- Concrete example at `bpchar`: `s = 'a'` still respects keys (`eqIsKeyEq .bpchar = true`),
even though `keyIsId .bpchar = false` (`'a'` and `'a  '` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan bpcharTable)) sIsA)
    (.distinct (.filter (.scan bpcharTable) sIsA)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- Witness that `gkey .bpchar` is not injective (`keyIsId .bpchar = false`). -/
example : Postgres.gkey .bpchar "a" = Postgres.gkey .bpchar "a  " ∧
    ("a" : Postgres.Val .bpchar) ≠ "a  " :=
  ⟨rfl, by decide⟩

/-- A base table `n` with one `numeric` column `v`, for the example. -/
private abbrev numericTable : Table Postgres := ⟨"n", [.numeric]⟩

/-- The predicate `v = 1.0` on a row of `numericTable`. -/
private abbrev vIsOne : Expr Postgres [.row [.numeric]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (.finite 10 1 : Postgres.Numeric)))

/-- Concrete example at `numeric`: `v = 1.0` still respects keys (`eqIsKeyEq .numeric = true`),
even though `keyIsId .numeric = false` (`1.0` and `1.00` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan numericTable)) vIsOne)
    (.distinct (.filter (.scan numericTable) vIsOne)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- Witness that `gkey .numeric` is not injective (`keyIsId .numeric = false`). -/
example : Postgres.gkey .numeric (.finite 10 1) = Postgres.gkey .numeric (.finite 100 2) ∧
    (.finite 10 1 : Postgres.Val .numeric) ≠ .finite 100 2 :=
  ⟨rfl, by decide⟩

/-- A base table `d` with one `date` column, for the example. -/
private abbrev dateTable : Table Postgres := ⟨"d", [.date]⟩

/-- The predicate `d = 2000-01-01` on a row of `dateTable`. -/
private abbrev dIsEpoch : Expr Postgres [.row [.date]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (0 : Int)))

/-- Concrete example at `date`: `d = 2000-01-01` respects keys and `keyIsId .date = true`. -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan dateTable)) dIsEpoch)
    (.distinct (.filter (.scan dateTable) dIsEpoch)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- A base table `iv` with one `interval` column, for the example. -/
private abbrev intervalTable : Table Postgres := ⟨"iv", [.interval]⟩

/-- The predicate `iv = 1 day` on a row of `intervalTable`. -/
private abbrev ivIsOneDay : Expr Postgres [.row [.interval]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (⟨0, 1, 0⟩ : Postgres.Interval)))

/-- Concrete example at `interval`: `iv = 1 day` still respects keys (`eqIsKeyEq .interval = true`),
even though `keyIsId .interval = false` (`1 day` and `24 hours` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan intervalTable)) ivIsOneDay)
    (.distinct (.filter (.scan intervalTable) ivIsOneDay)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- Witness that `gkey .interval` is not injective (`keyIsId .interval = false`):
`1 day` (`⟨0, 1, 0⟩`) and `24 hours` (`⟨0, 0, 86400000000⟩`) share a grouping key. -/
example : Postgres.gkey .interval ⟨0, 1, 0⟩ = Postgres.gkey .interval ⟨0, 0, 86400000000⟩ ∧
    (⟨0, 1, 0⟩ : Postgres.Val .interval) ≠ ⟨0, 0, 86400000000⟩ :=
  ⟨rfl, by decide⟩

/-! ## Expressions that hold a plan need not be deterministic

Before subqueries, every expression had at most one outcome (the former
`Expr.deterministic_core`). A subquery that returns any of its rows breaks this,
so determinism is the analysis `Expr.deterministic` (`Analyses/KeysSound.lean`),
and every rule that needs it checks it. -/

/-- The rows `(TRUE), (FALSE)`. -/
private abbrev trueFalse : Plan Postgres [] [Postgres.boolTy] :=
  .values (.cons (.cons (.lit (some true)) .nil) (.cons (.cons (.lit (some false)) .nil) .nil))

/-- `(SELECT b FROM (VALUES (TRUE), (FALSE)))`, read with `anyRow`. -/
private abbrev anyOfTrueFalse : Expr Postgres [] Postgres.boolTy := .scalar .anyRow trueFalse

/-- Counterexample to determinism of every expression: `anyOfTrueFalse` returns
`TRUE` or `FALSE`, as the bag of the two rows can be listed either way first. The
analysis answers `false` on it. -/
example : ¬ Expr.Deterministic [] anyOfTrueFalse := by
  intro h
  let M : Model Postgres := ⟨⟨fun _ => []⟩, ()⟩
  have hb := exec_mem_eval M .nil trueFalse
  let r₁ : Row Postgres [Postgres.boolTy] := .cons (some true) .nil
  let r₂ : Row Postgres [Postgres.boolTy] := .cons (some false) .nil
  have hrows : (exec M.env M.db .nil trueFalse).map Multiset.ofList =
      Except.ok (Multiset.ofList [r₁, r₂]) := rfl
  rw [hrows] at hb
  have ht : Except.ok (some true) ∈ evalE M .nil anyOfTrueFalse :=
    Or.inr ⟨_, hb, [r₁, r₂], rfl, rfl⟩
  have hf : Except.ok (some false) ∈ evalE M .nil anyOfTrueFalse :=
    Or.inr ⟨_, hb, [r₂, r₁], Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []), rfl⟩
  cases h M (fun _ hc => nomatch hc) .nil ht hf

example : anyOfTrueFalse.deterministic = false := rfl

end Sqlemma
