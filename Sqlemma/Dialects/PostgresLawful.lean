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

private theorem cmp_swap (t : Ty) (x y : Val t) : (cmp t x y).swap = cmp t y x := by
  cases t with
  | int => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | text => exact cmpText_swap x.toList y.toList
  | bool => cases x <;> cases y <;> rfl
  | int4 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | real => exact (Std.OrientedOrd.eq_swap (a := realOrderKey y) (b := realOrderKey x)).symm
  | bpchar => exact cmpText_swap (stripTrailingSpaces x).toList (stripTrailingSpaces y).toList

private theorem cmp_le_trans (t : Ty) (x y z : Val t) :
    cmp t x y ≠ .gt → cmp t y z ≠ .gt → cmp t x z ≠ .gt := by
  cases t with
  | int => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | text => exact cmpText_le_trans x.toList y.toList z.toList
  | bool => cases x <;> cases y <;> cases z <;> decide
  | int4 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | real => exact compareInt_le_trans (realOrderKey x) (realOrderKey y) (realOrderKey z)
  | bpchar =>
    exact cmpText_le_trans (stripTrailingSpaces x).toList
      (stripTrailingSpaces y).toList (stripTrailingSpaces z).toList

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

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Unit) (xs : Args args)
    (h : Row.hasNull (D := Postgres) xs = true) :
    evalOp env f xs = .ok none := by
  cases f with
  | pos | pos4 | posR =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | none => rfl
        | some _ => cases h
  | neg | neg4 | negR | int4ToInt | int4ToReal | intToReal | intToInt4 | realToInt4 | realToInt
  | bpcharToText | textToBpchar | padBpchar _ =>
    exact strict1_of_hasNull _ xs h
  | add | sub | mul | div | mod
  | add4 | sub4 | mul4 | div4 | mod4
  | addR | subR | mulR | divR
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_of_hasNull _ xs h

private theorem opErrorFree_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (hf : opErrorFree f = true) (env : Unit) (xs : Args args) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | neg | add | sub | mul | div | mod
  | neg4 | add4 | sub4 | mul4 | div4 | mod4
  | addR | subR | mulR | divR
  | intToInt4 | realToInt4 | realToInt | padBpchar _ => cases hf
  | pos | pos4 | posR =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil => intro h; cases h
  | negR | int4ToInt | int4ToReal | intToReal | bpcharToText | textToBpchar =>
    exact strict1_ne_error _ (fun _ h => by cases h) xs
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_ne_error _ (fun _ _ h => by cases h) xs

private theorem keyIsId_spec (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : gkey t x = gkey t y) : x = y := by
  cases t with
  | int | text | bool | int4 => exact h
  | real | bpchar => cases ht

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
  | real | bpchar => cases ht
  | bool => cases x <;> cases y <;> first | rfl | cases h
  | int =>
    simp only [cmp] at h
    have hi : x.toInt = y.toInt :=
      (Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h
    exact Int64.toInt_inj.mp hi
  | int4 =>
    simp only [cmp] at h
    have hi : x.toInt = y.toInt :=
      (Std.LawfulEqCmp.compare_eq_iff_eq (a := x.toInt) (b := y.toInt)).mp h
    exact Int32.toInt_inj.mp hi
  | text =>
    exact String.toList_injective (cmpText_eq x.toList y.toList h)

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
  | countStar | count _ | sum4 | sum8 | sumR | avg4 | avg8 | avgR => cases hf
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
  | sum4 => simp only [evalAgg, sumCount4_perm hperm]
  | sum8 => simp only [evalAgg, sumCount8_perm hperm]
  | avg4 => simp only [evalAgg, sumCount4_perm hperm]
  | avg8 => simp only [evalAgg, sumCount8_perm hperm]
  | sumR | avgR => cases hf
  | min => exact aggDupInsensitive_spec (.min ret) hf env xs ys (fun _ => hperm.mem_iff)
  | max => exact aggDupInsensitive_spec (.max ret) hf env xs ys (fun _ => hperm.mem_iff)

private theorem aggErrorFree_spec {args : List Ty} {ret : Ty} (f : AggOp args ret)
    (hf : aggErrorFree f = true) (env : Unit) (xs : List (Args args)) :
    evalAgg env f xs ≠ .error () := by
  cases f with
  | sum4 | sum8 | sumR | avg4 | avg8 | avgR => cases hf
  | countStar | count _ | min | max => intro h; cases h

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
