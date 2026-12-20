module

public import Sqlemma.Core.Lawful
public import Sqlemma.Dialects.CommonLawful
public import Sqlemma.Dialects.Postgres
import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Analyses.KeysSound
import Sqlemma.Laws.FilterPush
import Sqlemma.Laws.JoinElim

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

open Dialects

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
        exact decCmp_le_trans ac bc cc as bs cs hab hbc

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
  | timestamptz => exact (Std.OrientedOrd.eq_swap (α := Int) (a := y) (b := x)).symm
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
  | timestamptz => exact compareInt_le_trans x y z
  | interval => exact compareInt_le_trans (intervalKey x) (intervalKey y) (intervalKey z)

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Env) (xs : Args args)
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
  | timestampToTimestamptz | timestamptzToTimestamp | dateToTimestamptz
  | timestamptzToDate | timestamptzToTime
  | negIntervalOp | extractDate _ | extractTimestamp _ | extractTime _ | extractTimestamptz _
  | textToDate | roundN1 | roundR1 | upper | lower =>
    dsimp only [evalOp]
    exact strict1_of_hasNull (D := Postgres) _ xs h
  | add | sub | mul | div | mod
  | add2 | sub2 | mul2 | div2 | mod2
  | add4 | sub4 | mul4 | div4 | mod4
  | addF4 | subF4 | mulF4 | divF4
  | addR | subR | mulR | divR
  | addN | subN | mulN | divN | modN
  | dateAddInterval | dateSubInterval | timestampAddInterval | timestampSubInterval
  | dateAddInt4 | dateSubInt4 | dateSubDate | addInterval | subInterval
  | dateAddTime | timeAddDate | timeSubTime | timeAddInterval | intervalAddTime | timeSubInterval
  | timestamptzAddInterval | intervalAddTimestamptz | timestamptzSubInterval | timestamptzSub
  | like | likeBpchar | substringFrom | roundN2
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    dsimp only [evalOp, int2, int2_2, int4_2, float4_2, real2, num2, compareBy]
    exact strict2_of_hasNull (D := Postgres) _ xs h
  | likeEscape | likeBpcharEscape | substringFromFor =>
    dsimp only [evalOp]
    exact strict3_of_hasNull (D := Postgres) _ xs h

private theorem opErrorFree_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (hf : opErrorFree f = true) (env : Env) (xs : Args args) :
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
  | timestampToTimestamptz | timestamptzToTimestamp | dateToTimestamptz | timestamptzToDate
  | timestamptzAddInterval | intervalAddTimestamptz | timestamptzSubInterval | timestamptzSub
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
  | timestampToDate | timestampToTime | timestamptzToTime | timeToInterval | intervalToTime
  | extractTimestamp _ | extractTimestamptz _
  | roundR1 | upper | lower =>
    exact strict1_ne_error _ (fun _ h => by cases h) xs
  | timeSubTime | timeAddInterval | intervalAddTime | timeSubInterval
  | substringFrom
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_ne_error _ (fun _ _ h => by cases h) xs

private theorem keyIsId_spec (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : gkey t x = gkey t y) : x = y := by
  cases t with
  | int | text | bool | int2 | int4 | date | time | timestamp | timestamptz => exact h
  | float4 | real | bpchar | numeric | interval => cases ht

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
  | timestamptz =>
    simp only [cmp] at h
    exact (Std.LawfulEqCmp.compare_eq_iff_eq (α := Int) (a := x) (b := y)).mp h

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
  unfold sumCountN
  refine foldl_perm _ (fun acc a b => ?_) h (Numeric.finite 0 0, 0)
  rcases acc with ⟨s, n⟩
  cases a with
  | cons a ta =>
    cases ta
    cases b with
    | cons b tb =>
      cases tb
      cases a with
      | none => cases b <;> rfl
      | some x =>
        cases b with
        | none => rfl
        | some y =>
          simp only [Prod.mk.injEq]
          let x' : Numeric := x
          let y' : Numeric := y
          exact ⟨(addNumeric_assoc s x' y').trans
            ((congrArg (addNumeric s) (addNumeric_comm x' y')).trans (addNumeric_assoc s y' x').symm),
            trivial⟩

private theorem statCountInt_perm {t : Ty} (toInt : Val t → Int) {xs ys : List (Args [t])}
    (h : xs.Perm ys) : statCountInt toInt xs = statCountInt toInt ys := by
  unfold statCountInt
  refine foldl_perm _ (fun acc a b => ?_) h (0, 0, 0)
  rcases acc with ⟨s1, s2, n⟩
  cases a with
  | cons a ta =>
    cases ta
    cases b with
    | cons b tb =>
      cases tb
      cases a with
      | none => cases b <;> rfl
      | some x =>
        cases b with
        | none => rfl
        | some y =>
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, trivial⟩

private theorem statCountN_perm {xs ys : List (Args [.numeric])}
    (h : xs.Perm ys) : statCountN xs = statCountN ys := by
  unfold statCountN
  refine foldl_perm _ (fun acc a b => ?_) h (Numeric.finite 0 0, Numeric.finite 0 0, 0)
  rcases acc with ⟨s1, s2, n⟩
  cases a with
  | cons a ta =>
    cases ta
    cases b with
    | cons b tb =>
      cases tb
      cases a with
      | none => cases b <;> rfl
      | some x =>
        cases b with
        | none => rfl
        | some y =>
          simp only [Prod.mk.injEq]
          let x' : Numeric := x
          let y' : Numeric := y
          let x2 : Numeric := mulNumeric x' x'
          let y2 : Numeric := mulNumeric y' y'
          exact ⟨(addNumeric_assoc s1 x' y').trans
              ((congrArg (addNumeric s1) (addNumeric_comm x' y')).trans (addNumeric_assoc s1 y' x').symm),
            (addNumeric_assoc s2 x2 y2).trans
              ((congrArg (addNumeric s2) (addNumeric_comm x2 y2)).trans (addNumeric_assoc s2 y2 x2).symm),
            trivial⟩

private theorem aggDupInsensitive_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggDupInsensitive f = true) (env : Env) (xs ys : List (Args args))
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) : evalAgg env f xs = evalAgg env f ys := by
  cases f with
  | countStar | count _ | sum2 | sum4 | sum8 | sumF4 | sumR | sumN
  | avg2 | avg4 | avg8 | avgF4 | avgR | avgN
  | stat2 _ | stat4 _ | stat8 _ | statN _ | statF4 _ | statR _ => cases hf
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
  | sum2 => simp only [evalAgg, sumCountInt_perm Int16.toInt hperm]
  | sum4 => simp only [evalAgg, sumCountInt_perm Int32.toInt hperm]
  | sum8 => simp only [evalAgg, sumCountInt_perm Int64.toInt hperm]
  | sumN => simp only [evalAgg, sumCountN_perm hperm]
  | avg2 => simp only [evalAgg, sumCountInt_perm Int16.toInt hperm]
  | avg4 => simp only [evalAgg, sumCountInt_perm Int32.toInt hperm]
  | avg8 => simp only [evalAgg, sumCountInt_perm Int64.toInt hperm]
  | avgN => simp only [evalAgg, sumCountN_perm hperm]
  | stat2 _ => simp only [evalAgg, statCountInt_perm (t := .int2) Int16.toInt hperm]
  | stat4 _ => simp only [evalAgg, statCountInt_perm (t := .int4) Int32.toInt hperm]
  | stat8 _ => simp only [evalAgg, statCountInt_perm (t := .int) Int64.toInt hperm]
  | statN _ => simp only [evalAgg, statCountN_perm hperm]
  | sumF4 | sumR | avgF4 | avgR | statF4 _ | statR _ => cases hf
  | min => exact aggDupInsensitive_spec (.min ret) hf env xs ys (fun _ => hperm.mem_iff)
  | max => exact aggDupInsensitive_spec (.max ret) hf env xs ys (fun _ => hperm.mem_iff)

private theorem aggErrorFree_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggErrorFree f = true) (env : Env) (xs : List (Args args)) :
    evalAgg env f xs ≠ .error () := by
  cases f with
  | sum2 | sum4 | sumF4 | sumR | sumN | avgF4 | avgR | avgN
  | statN _ | statF4 _ | statR _ => cases hf
  | sum8 | avg2 | avg4 | avg8 =>
    simp only [evalAgg]
    split <;> (intro h; cases h)
  | countStar | count _ | min | max | stat2 _ | stat4 _ | stat8 _ => intro h; cases h

/-- `constFoldOp` only returns `some v` when `evalOp env f xs = .ok v` for every `env`. -/
theorem constFoldOp_spec {args : List Ty} {ret : Ty} (f : Op args ret) (xs : Args args)
    (v : Option (Val ret)) (h : constFoldOp f xs = some v) (env : Env) :
    evalOp env f xs = .ok v := by
  cases f <;> simp only [constFoldOp, opEnvIndependent, ↓reduceIte, Bool.false_eq_true] at h
  all_goals try cases h
  all_goals split at h
  all_goals cases h
  all_goals first | assumption | (let .cons _ .nil := xs; assumption)

private theorem normalizeAux_spec (c : Int) (s : Nat) :
    ∃ c' s', Numeric.normalizeAux c s = .finite c' s' ∧
      s' ≤ s ∧ c = c' * Int.ofNat (10 ^ (s - s')) ∧ (s' = 0 ∨ c' % 10 ≠ 0) := by
  induction s generalizing c with
  | zero => exact ⟨c, 0, rfl, Nat.le_refl 0, by simp, Or.inl rfl⟩
  | succ s ih =>
    simp only [Numeric.normalizeAux]
    split
    · rename_i hdiv
      have hmod : c % 10 = 0 := of_decide_eq_true hdiv
      obtain ⟨c', s', heq, hle, hmul, hnz⟩ := ih (c / 10)
      refine ⟨c', s', heq, Nat.le_succ_of_le hle, ?_, hnz⟩
      have h1 : c = (c / 10) * 10 := by omega
      have h2 : s + 1 - s' = (s - s') + 1 := by omega
      rw [h2, Nat.pow_succ, Int.ofNat_eq_natCast, Int.natCast_mul, ← Int.mul_assoc]
      have hmul' : c / 10 = c' * ((10 ^ (s - s') : Nat) : Int) := hmul
      rw [← hmul']
      exact h1
    · rename_i hndiv
      have hmod : c % 10 ≠ 0 := fun h => hndiv (decide_eq_true h)
      exact ⟨c, s + 1, rfl, Nat.le_refl _, by simp, Or.inr hmod⟩

private theorem numeric_normalize_finite_eq_iff (a : Int) (sa : Nat) (b : Int) (sb : Nat) :
    (Numeric.finite a sa).normalize = (Numeric.finite b sb).normalize ↔
      a * Int.ofNat (10 ^ sb) = b * Int.ofNat (10 ^ sa) := by
  have h10 : ∀ n : Nat, (Int.ofNat (10 ^ n)) ≠ 0 := fun n =>
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  have hmul_pow : ∀ m n : Nat,
      Int.ofNat (10 ^ m) * Int.ofNat (10 ^ n) = Int.ofNat (10 ^ (m + n)) := by
    intro m n
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Nat.pow_add]
  by_cases ha : a = 0
  · subst ha
    simp only [Numeric.normalize, beq_self_eq_true, ↓reduceIte, Int.zero_mul]
    by_cases hb : b = 0
    · subst hb; simp
    · simp only [beq_iff_eq, hb, ↓reduceIte]
      obtain ⟨b', sb', heq, _, hmul, _⟩ := normalizeAux_spec b sb
      rw [heq]
      constructor
      · intro h; cases h; simp at hmul; exact absurd hmul hb
      · intro h
        have : b = 0 := (Int.mul_eq_zero.mp h.symm).resolve_right (h10 sa)
        exact absurd this hb
  · by_cases hb : b = 0
    · subst hb
      simp only [Numeric.normalize, beq_iff_eq, ha, ↓reduceIte, beq_self_eq_true, Int.zero_mul]
      obtain ⟨a', sa', heq, _, hmul, _⟩ := normalizeAux_spec a sa
      rw [heq]
      constructor
      · intro h; cases h; simp at hmul; exact absurd hmul ha
      · intro h
        have : a = 0 := (Int.mul_eq_zero.mp h).resolve_right (h10 sb)
        exact absurd this ha
    · simp only [Numeric.normalize, beq_iff_eq, ha, hb, ↓reduceIte]
      obtain ⟨a', sa', heqa, hlea, hmula, hnza⟩ := normalizeAux_spec a sa
      obtain ⟨b', sb', heqb, hleb, hmulb, hnzb⟩ := normalizeAux_spec b sb
      rw [heqa, heqb]
      constructor
      · intro h
        cases h
        rw [hmula, hmulb, Int.mul_assoc, Int.mul_assoc, hmul_pow, hmul_pow]
        congr 3; omega
      · intro h
        rw [hmula, hmulb, Int.mul_assoc, Int.mul_assoc, hmul_pow, hmul_pow] at h
        have hlt : ∀ (x y : Int) (sx sy p q : Nat), sx < sy → (sy = 0 ∨ y % 10 ≠ 0) →
            p = q + (sy - sx) →
            x * Int.ofNat (10 ^ p) = y * Int.ofNat (10 ^ q) → False := by
          intro x y sx sy p q hxy hny hp heq'
          have hmod : y % 10 ≠ 0 := hny.resolve_left (by omega)
          rw [hp, ← hmul_pow, ← Int.mul_assoc] at heq'
          have hcancel : x * Int.ofNat (10 ^ (sy - sx)) = y := by
            have heq'' : (x * Int.ofNat (10 ^ (sy - sx))) * Int.ofNat (10 ^ q) =
                y * Int.ofNat (10 ^ q) := by
              calc (x * Int.ofNat (10 ^ (sy - sx))) * Int.ofNat (10 ^ q)
                  = x * (Int.ofNat (10 ^ (sy - sx)) * Int.ofNat (10 ^ q)) := Int.mul_assoc _ _ _
                _ = x * (Int.ofNat (10 ^ q) * Int.ofNat (10 ^ (sy - sx))) := by
                    rw [Int.mul_comm (Int.ofNat (10 ^ (sy - sx)))]
                _ = (x * Int.ofNat (10 ^ q)) * Int.ofNat (10 ^ (sy - sx)) := (Int.mul_assoc _ _ _).symm
                _ = y * Int.ofNat (10 ^ q) := heq'
            exact Int.eq_of_mul_eq_mul_right (h10 q) heq''
          have hstep : sy - sx = (sy - sx - 1) + 1 := by omega
          rw [hstep, Nat.pow_succ, Int.ofNat_eq_natCast, Int.natCast_mul, ← Int.mul_assoc] at hcancel
          have : y % 10 = 0 := by rw [← hcancel]; omega
          exact hmod this
        have hseq : sa' = sb' := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h1 | h2
          · exact hlt a' b' sa' sb' (sa - sa' + sb) (sb - sb' + sa) h1 hnzb (by omega) h
          · exact hlt b' a' sb' sa' (sb - sb' + sa) (sa - sa' + sb) h2 hnza (by omega) h.symm
        subst hseq
        have hpow_eq : sa - sa' + sb = sb - sa' + sa := by omega
        rw [hpow_eq] at h
        have ha'b' : a' = b' := Int.eq_of_mul_eq_mul_right (h10 (sb - sa' + sa)) h
        subst ha'b'; rfl

/-- `cmp t x y = .eq` iff `gkey t x = gkey t y` at every PostgreSQL type. -/
private theorem cmp_eq_iff_gkey_eq (t : Ty) (x y : Val t) :
    cmp t x y = .eq ↔ gkey t x = gkey t y := by
  have hcmp_swap_refl : ∀ (u : Ty) (v : Val u), cmp u v v = .eq := by
    intro u v
    have hs := cmp_swap u v v
    cases h : cmp u v v <;> rw [h] at hs <;> cases hs
  cases t with
  | int =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h
      have hi : x.toInt = y.toInt := by
        simp only [compare, compareOfLessAndEq] at h
        split at h
        · cases h
        · split at h
          · assumption
          · cases h
      exact Int64.toInt_inj.mp hi
    · intro h; subst h; exact hcmp_swap_refl .int x
  | int2 =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h
      have hi : x.toInt = y.toInt := by
        simp only [compare, compareOfLessAndEq] at h
        split at h
        · cases h
        · split at h
          · assumption
          · cases h
      exact Int16.toInt_inj.mp hi
    · intro h; subst h; exact hcmp_swap_refl .int2 x
  | int4 =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h
      have hi : x.toInt = y.toInt := by
        simp only [compare, compareOfLessAndEq] at h
        split at h
        · cases h
        · split at h
          · assumption
          · cases h
      exact Int32.toInt_inj.mp hi
    · intro h; subst h; exact hcmp_swap_refl .int4 x
  | bool =>
    cases x <;> cases y <;> simp [cmp, gkey, GKey]
  | float4 | real | date | time | timestamp | timestamptz | interval =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h
      simp only [compare, compareOfLessAndEq] at h
      split at h
      · cases h
      · split at h
        · assumption
        · cases h
    · intro h; rw [h]; exact compare_eq_iff_eq.mpr rfl
  | text =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h; exact String.toList_injective (cmpText_eq x.toList y.toList h)
    · intro h; subst h; exact hcmp_swap_refl .text x
  | bpchar =>
    simp only [cmp, gkey, GKey]
    constructor
    · intro h; exact String.toList_injective (cmpText_eq _ _ h)
    · intro h; rw [h]; exact hcmp_swap_refl .bpchar y
  | numeric =>
    simp only [cmp, gkey, GKey]
    cases x with
    | finite a sa =>
      cases y with
      | finite b sb =>
        simp only [cmpNumeric]
        rw [numeric_normalize_finite_eq_iff]
        simp only [compare, compareOfLessAndEq]
        constructor
        · intro h
          split at h
          · cases h
          · split at h
            · assumption
            · cases h
        · intro h; rw [h]; simp
      | posInf | negInf | nan =>
        simp only [cmpNumeric, Numeric.normalize]
        constructor
        · intro h; cases h
        · intro h
          by_cases ha : a = 0
          · simp only [beq_iff_eq, ha, ↓reduceIte] at h; cases h
          · simp only [beq_iff_eq, ha, ↓reduceIte] at h
            obtain ⟨c', s', heq, _, _, _⟩ := normalizeAux_spec a sa
            rw [heq] at h; cases h
    | posInf | negInf | nan =>
      cases y with
      | finite b sb =>
        simp only [cmpNumeric, Numeric.normalize]
        constructor
        · intro h; cases h
        · intro h
          by_cases hb : b = 0
          · simp only [beq_iff_eq, hb, ↓reduceIte] at h; cases h
          · simp only [beq_iff_eq, hb, ↓reduceIte] at h
            obtain ⟨c', s', heq, _, _, _⟩ := normalizeAux_spec b sb
            rw [heq] at h; cases h
      | posInf | negInf | nan =>
        simp [cmpNumeric, Numeric.normalize]

private theorem compileLikePattern_none_not_trailing :
    ∀ cs : List Char, (compileLikePattern none cs).2 = false
  | [] => rfl
  | '%' :: rest => compileLikePattern_none_not_trailing rest
  | '_' :: rest => compileLikePattern_none_not_trailing rest
  | c :: rest => by
    simp only [compileLikePattern]
    split
    · exact compileLikePattern_none_not_trailing rest
    · split
      · exact compileLikePattern_none_not_trailing rest
      · exact compileLikePattern_none_not_trailing rest

private theorem opErrorFreeArgs_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (lits : HList (fun t => Option (Option (Val t))) args)
    (h : opErrorFreeArgs f lits = true) (env : Env) (xs : Args args)
    (hmatch : Row.matchesLitOpts (D := Postgres) lits xs) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | like | likeBpchar =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> (intro herr; cases herr)
      | some pat =>
        simp only [opErrorFreeArgs, Bool.not_eq_true'] at h
        cases x₁ with
        | none => intro herr; cases herr
        | some s =>
          change evalLike s pat ≠ .error ()
          unfold evalLike
          have ht : (compileLikePattern (some '\\') pat.toList).2 = false := h
          simp only [ht, Bool.false_eq_true, ↓reduceIte]
          exact nofun
  | likeEscape | likeBpcharEscape =>
    let .cons l₁ (.cons l₂ (.cons l₃ .nil)) := lits
    let .cons x₁ (.cons x₂ (.cons x₃ .nil)) := xs
    change likeEscapeErrorFree l₂ l₃ = true at h
    cases x₁ with
    | none => exact nofun
    | some s =>
      cases x₂ with
      | none => exact nofun
      | some pat =>
        cases x₃ with
        | none => exact nofun
        | some escStr =>
          change evalLikeEscape s pat escStr ≠ .error ()
          unfold evalLikeEscape
          cases l₂ with
          | none =>
            cases l₃ with
            | none => cases h
            | some v₃ =>
              have hx₃ : some escStr = v₃ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
              subst hx₃
              cases hesc : escStr.toList with
              | nil =>
                simp only [bind, Except.bind, compileLikePattern_none_not_trailing,
                  Bool.false_eq_true, ↓reduceIte]
                exact nofun
              | cons c cs =>
                cases cs <;> (simp only [likeEscapeErrorFree, hesc] at h; cases h)
          | some v₂ =>
            have hx₂ : some pat = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
            subst hx₂
            cases l₃ with
            | none => cases h
            | some v₃ =>
              have hx₃ : some escStr = v₃ := by cases l₁ <;> [exact hmatch.2.1; exact hmatch.2.2.1]
              subst hx₃
              cases hesc : escStr.toList with
              | nil =>
                simp only [bind, Except.bind, compileLikePattern_none_not_trailing,
                  Bool.false_eq_true, ↓reduceIte]
                exact nofun
              | cons c cs =>
                cases cs with
                | cons _ _ => simp only [likeEscapeErrorFree, hesc] at h; cases h
                | nil =>
                  simp only [likeEscapeErrorFree, hesc, Bool.not_eq_true'] at h
                  simp only [bind, Except.bind, h, Bool.false_eq_true, ↓reduceIte]
                  exact nofun
  | substringFromFor =>
    let .cons l₁ (.cons l₂ (.cons l₃ .nil)) := lits
    let .cons x₁ (.cons x₂ (.cons x₃ .nil)) := xs
    cases l₃ with
    | none => cases h
    | some v₃ =>
      have hx₃ : x₃ = v₃ := by
        cases l₁ <;> cases l₂
        · exact hmatch.1
        · exact hmatch.2.1
        · exact hmatch.2.1
        · exact hmatch.2.2.1
      subst hx₃
      cases x₃ with
      | none => cases x₁ <;> cases x₂ <;> exact nofun
      | some len =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some s =>
          cases x₂ with
          | none => exact nofun
          | some st =>
            change evalSubstringFromFor s st len ≠ .error ()
            unfold evalSubstringFromFor
            have hnl : ¬(len.toInt < 0) := by omega
            simp only [hnl, ↓reduceIte]
            split <;> exact nofun
  | div =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change divInt x y ≠ .error ()
          have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int64.minValue.toInt) (hi := Int64.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide) (by decide) h.1 h.2
          simp only [divInt, checked, h.1, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | div4 =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change divInt4 x y ≠ .error ()
          have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int32.minValue.toInt) (hi := Int32.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide) (by decide) h.1 h.2
          simp only [divInt4, checked4, h.1, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | div2 =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change divInt2 x y ≠ .error ()
          have ⟨h1, h2⟩ := tdiv_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int16.minValue.toInt) (hi := Int16.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide) (by decide) h.1 h.2
          simp only [divInt2, checked2, h.1, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | mod =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change modInt x y ≠ .error ()
          have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int64.minValue.toInt) (hi := Int64.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide)
          simp only [modInt, checked, h, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | mod4 =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change modInt4 x y ≠ .error ()
          have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int32.minValue.toInt) (hi := Int32.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide)
          simp only [modInt4, checked4, h, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | mod2 =>
    let .cons l₁ (.cons l₂ .nil) := lits
    let .cons x₁ (.cons x₂ .nil) := xs
    cases l₂ with
    | none => cases h
    | some v₂ =>
      have hx₂ : x₂ = v₂ := by cases l₁ <;> [exact hmatch.1; exact hmatch.2.1]
      subst hx₂
      cases x₂ with
      | none => cases x₁ <;> exact nofun
      | some y =>
        simp only [opErrorFreeArgs, decide_eq_true_eq] at h
        cases x₁ with
        | none => exact nofun
        | some x =>
          change modInt2 x y ≠ .error ()
          have ⟨h1, h2⟩ := tmod_in_signed_range (x := x.toInt) (y := y.toInt)
            (lo := Int16.minValue.toInt) (hi := Int16.maxValue.toInt)
            x.le_toInt x.toInt_le (by decide) (by decide)
          simp only [modInt2, checked2, h, ↓reduceIte, h1, h2, and_self]
          exact nofun
  | _ => cases h

private theorem isNotEqOp_spec {t : Ty} (f : Op [t, t] .bool)
    (hf : isNotEqOp f = true) (env : Env) (x y : Option (Val t)) :
    evalOp env f (.cons x (.cons y .nil)) =
      match x, y with
      | some a, some b => (evalEq t a b).map fun r => r.map (! ·)
      | _, _ => .ok none := by
  cases f with
  | ne _ =>
    cases x with
    | none => rfl
    | some a =>
      cases y with
      | none => rfl
      | some b =>
        change Except.ok (some (cmp t a b != .eq)) =
          Except.ok (some (!decide (gkey t a = gkey t b)))
        congr 2
        by_cases h : gkey t a = gkey t b
        · have hc := (cmp_eq_iff_gkey_eq t a b).mpr h
          simp [h, hc]
        · have hc : cmp t a b ≠ .eq := fun heq => h ((cmp_eq_iff_gkey_eq t a b).mp heq)
          simp [h, hc]
  | _ => cases hf

end Postgres

/-- `Postgres` satisfies every `LawfulDialect` obligation. -/
instance : LawfulDialect Postgres where
  toBool_ofBool _ := rfl
  ofBool_toBool _ := rfl
  cmp_swap := Postgres.cmp_swap
  cmp_le_trans := Postgres.cmp_le_trans
  opStrict_spec := Postgres.opStrict_spec
  opErrorFree_spec := Postgres.opErrorFree_spec
  opErrorFreeArgs_spec := Postgres.opErrorFreeArgs_spec
  constFoldOp_spec := Postgres.constFoldOp_spec
  isNotEqOp_spec := fun {t} f hf env x y => by
    have h := Postgres.isNotEqOp_spec f hf env x y
    cases x with
    | none => exact h
    | some a =>
      cases y with
      | none => exact h
      | some b =>
        change Postgres.evalOp env f (.cons (some a) (.cons (some b) .nil)) =
          (Postgres.evalEq t a b).map fun r => r.map (! ·)
        exact h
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
  let M : Model Postgres := { db := ⟨fun _ => []⟩, env := {} }
  have hb := exec_mem_eval M .nil defaultRecFuel trueFalse
  let r₁ : Row Postgres [Postgres.boolTy] := .cons (some true) .nil
  let r₂ : Row Postgres [Postgres.boolTy] := .cons (some false) .nil
  have hrows : exec M.env M.db .nil trueFalse defaultRecFuel = Except.ok [r₁, r₂] := rfl
  rw [hrows] at hb
  change Outcome.ok (Multiset.ofList [r₁, r₂]) ∈ eval M .nil trueFalse at hb
  have ht : Outcome.ok (some true) ∈ evalE M .nil anyOfTrueFalse :=
    Or.inr (Or.inr ⟨_, hb, [r₁, r₂], rfl, rfl⟩)
  have hf : Outcome.ok (some false) ∈ evalE M .nil anyOfTrueFalse :=
    Or.inr (Or.inr ⟨_, hb, [r₂, r₁], Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []), rfl⟩)
  cases h M (fun _ hc => nomatch hc) .nil ht hf

example : anyOfTrueFalse.deterministic = false := rfl

/-- Concrete example: `a <> 1 ≡ NOT (a = 1)` at `Postgres`. -/
example :
    Expr.Equiv (D := Postgres) (Γ := [.row [.int]]) []
      (.call (Postgres.Op.ne .int) (.cons (.var (.here .here)) (.cons (.lit (some (1 : Int64))) .nil)))
      (.not (.eq (.var (.here .here)) (.lit (some (1 : Int64))))) :=
  ne_to_not_eq (D := Postgres) (Postgres.Op.ne .int) rfl _ _

/-- Concrete example: `σ[a = c](σ[b = c](σ[a = b](t))) ≡ σ[b = c](σ[a = b](t))` at `Postgres`. -/
example :
    let tbl : Table Postgres := ⟨"t", [.int, .int, .int]⟩
    let a : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here .here)
    let b : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here (.there .here))
    let c : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here (.there (.there .here)))
    let base : Plan Postgres [] [.int, .int, .int] := .filter (.filter (.scan tbl) (.eq a b)) (.eq b c)
    Equiv [] (.filter base (.eq a c)) base :=
  filterRedundantEq_sound rfl

/-- Concrete example: `σ[b = c](σ[a = b](t)) ≡ σ[a = c](σ[a = b](t))` at `Postgres`. -/
example :
    let tbl : Table Postgres := ⟨"t", [.int, .int, .int]⟩
    let a : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here .here)
    let b : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here (.there .here))
    let c : Expr Postgres [.row [.int, .int, .int]] .int := .var (.here (.there (.there .here)))
    let base : Plan Postgres [] [.int, .int, .int] := .filter (.scan tbl) (.eq a b)
    Equiv [] (.filter base (.eq b c)) (.filter base (.eq a c)) :=
  filterEqRewrite_sound rfl

/-- Concrete example: a `NOT NULL` foreign key turns `child ⟕[c] parent` into
`child ⋈[c] parent` at `Postgres` (`left_join_to_inner_fk`). -/
example :
    let child : Table Postgres := ⟨"child", [.int]⟩
    let parent : Table Postgres := ⟨"parent", [.int]⟩
    let C : List (Constraint Postgres) :=
      [.notNull child .here, .foreignKey child parent (.cons .here .nil) (.cons .here .nil)]
    let c : Expr Postgres [.row [.int, .int]] Postgres.boolTy :=
      .eq (.var (.here .here)) (.var (.here (.there .here)))
    Equiv C (.join .left (.scan child) (.scan parent) c)
      (.join .inner (.scan child) (.scan parent) c) :=
  leftJoinToInnerFK_sound rfl

end Sqlemma
