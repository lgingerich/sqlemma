module

public import Sqlemma.Core.Lawful
public import Sqlemma.Dialects.Common

/-!
# Shared dialect lawfulness proofs

Proof lemmas shared across concrete `LawfulDialect` instances (`PostgresLawful`,
`DataFusionLawful`): orientation and transitivity of `cmpText` and `Int` comparison,
cross-multiplied decimal order transitivity, strictness and error-freedom of
`strict1`/`strict2`/`strict3`, permutation invariance of `countNonNull`/`sumCountInt`,
and generic `MIN`/`MAX` duplicate-insensitivity and permutation-invariance proofs
(`SPEC.md` §5, §11).
-/

@[expose] public section

namespace Sqlemma

namespace Dialects

/-- `cmpText` is oriented: swapping arguments swaps the resulting `Ordering`. -/
theorem cmpText_swap : ∀ (xs ys : List Char), (cmpText xs ys).swap = cmpText ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, d :: ds => by
    simp only [cmpText, Ordering.swap_then, cmpText_swap cs ds]
    congr 1
    exact (Std.OrientedOrd.eq_swap (a := d.val) (b := c.val)).symm

/-- `cmpText` is transitive on `≤ := (· ≠ .gt)`. -/
theorem cmpText_le_trans : ∀ (xs ys zs : List Char),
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

/-- `cmpText` returns `.eq` only on equal character lists. -/
theorem cmpText_eq : ∀ (xs ys : List Char), cmpText xs ys = .eq → xs = ys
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

/-- Integer `compare` is transitive on `≤ := (· ≠ .gt)`. -/
theorem compareInt_le_trans (a b c : Int)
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

/-- Integer `compare a b ≠ .gt` coincides with `a ≤ b`. -/
theorem compareInt_ne_gt_iff (a b : Int) : compare a b ≠ .gt ↔ a ≤ b := by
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

/-- Transitivity of cross-multiplied decimal order `c₁ * 10^s₂ ≤ c₂ * 10^s₁`. -/
theorem decCmp_le_trans (ac bc cc : Int) (as bs cs : Nat)
    (hab : ac * Int.ofNat (10 ^ bs) ≤ bc * Int.ofNat (10 ^ as))
    (hbc : bc * Int.ofNat (10 ^ cs) ≤ cc * Int.ofNat (10 ^ bs)) :
    ac * Int.ofNat (10 ^ cs) ≤ cc * Int.ofNat (10 ^ as) := by
  have hpa : (0 : Int) < Int.ofNat (10 ^ as) := by
    change (0 : Int) < ((10 ^ as : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hpb : (0 : Int) < Int.ofNat (10 ^ bs) := by
    change (0 : Int) < ((10 ^ bs : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have hpc : (0 : Int) < Int.ofNat (10 ^ cs) := by
    change (0 : Int) < ((10 ^ cs : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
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

/-- `strict1` returns `.ok none` when its argument row contains `NULL`. -/
theorem strict1_of_hasNull {D : Dialect} {a r : D.Ty}
    (f : D.Val a → Except Unit (Option (D.Val r)))
    (xs : Row D [a]) (h : Row.hasNull xs = true) :
    strict1 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => rfl
      | some _ => cases h

/-- `strict1` never fails when its underlying function never fails. -/
theorem strict1_ne_error {Ty : Type} {Val : Ty → Type} {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (hf : ∀ x, f x ≠ .error ()) (xs : HList (fun t => Option (Val t)) [a]) :
    strict1 f xs ≠ .error () := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => intro h; cases h
      | some x => exact hf x

/-- `strict2` returns `.ok none` when its argument row contains `NULL`. -/
theorem strict2_of_hasNull {D : Dialect} {a b r : D.Ty}
    (f : D.Val a → D.Val b → Except Unit (Option (D.Val r)))
    (xs : Row D [a, b]) (h : Row.hasNull xs = true) :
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

/-- `strict2` never fails when its underlying function never fails. -/
theorem strict2_ne_error {Ty : Type} {Val : Ty → Type} {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r)))
    (hf : ∀ x y, f x y ≠ .error ()) (xs : HList (fun t => Option (Val t)) [a, b]) :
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

/-- `strict3` returns `.ok none` when its argument row contains `NULL`. -/
theorem strict3_of_hasNull {D : Dialect} {a b c r : D.Ty}
    (f : D.Val a → D.Val b → D.Val c → Except Unit (Option (D.Val r)))
    (xs : Row D [a, b, c]) (h : Row.hasNull xs = true) :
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

/-- `countNonNull` is invariant under row permutations. -/
theorem countNonNull_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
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

/-- `sumCountInt` is invariant under row permutations. -/
theorem sumCountInt_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    (toInt : Val t → Int) {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (h : xs.Perm ys) : sumCountInt toInt xs = sumCountInt toInt ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | cons a tail =>
      cases tail
      cases a <;> simp only [sumCountInt, ih]
  | swap a b l =>
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        rcases h : sumCountInt toInt l with ⟨s, n⟩
        cases a with
        | none => cases b <;> rfl
        | some x =>
          cases b with
          | none => rfl
          | some y =>
            simp only [sumCountInt, h, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `foldNonNull` returns `none` iff the input list contains no non-`NULL` value. -/
theorem foldNonNull_none_iff {Ty : Type} {Val : Ty → Type} {t : Ty}
    (pick : Val t → Val t → Val t) :
    ∀ xs : List (HList (fun t => Option (Val t)) [t]),
      foldNonNull pick xs = none ↔
        ∀ x : Val t, (.cons (some x) .nil : HList (fun t => Option (Val t)) [t]) ∉ xs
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

/-- Any oriented comparator satisfies `cmp x x ≠ .gt`. -/
theorem cmp_self_ne_gt {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x) (x : α) : cmp x x ≠ .gt := by
  intro hgt
  have hsw := hswap x x
  rw [hgt] at hsw
  cases hsw

/-- A `foldNonNull` minimum belongs to the input list and is `≤` every non-`NULL` element. -/
theorem foldNonNull_min_spec {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt) :
    ∀ (xs : List (HList (fun t => Option (Val t)) [t])) (m : Val t),
      foldNonNull (fun x y => if cmp x y == .gt then y else x) xs = some m →
      (.cons (some m) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs ∧
      ∀ y : Val t, (.cons (some y) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs → cmp m y ≠ .gt
  | [], _, h => by cases h
  | .cons none .nil :: xs, m, h => by
    obtain ⟨hm, hle⟩ := foldNonNull_min_spec cmp hswap htrans xs m h
    refine ⟨List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with heq | hy'
    · cases heq
    · exact hle y hy'
  | .cons (some x) .nil :: xs, m, h => by
    simp only [foldNonNull] at h
    cases hxs : foldNonNull (fun x y => if cmp x y == .gt then y else x) xs with
    | none =>
      rw [hxs] at h
      obtain rfl := Option.some.inj h
      have hnone := (foldNonNull_none_iff _ xs).mp hxs
      refine ⟨List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with heq | hy'
      · cases heq
        exact cmp_self_ne_gt cmp hswap x
      · exact absurd hy' (hnone y)
    | some k =>
      rw [hxs] at h
      dsimp only at h
      obtain ⟨hkmem, hkle⟩ := foldNonNull_min_spec cmp hswap htrans xs k hxs
      cases hcmp : cmp x k with
      | gt =>
        rw [hcmp] at h
        change some k = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_of_mem _ hkmem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          have hsw := hswap x k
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
          exact cmp_self_ne_gt cmp hswap x
        · exact htrans x k y (by rw [hcmp]; exact nofun) (hkle y hy')
      | eq =>
        rw [hcmp] at h
        change some x = some m at h
        obtain rfl := Option.some.inj h
        refine ⟨List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq
          exact cmp_self_ne_gt cmp hswap x
        · exact htrans x k y (by rw [hcmp]; exact nofun) (hkle y hy')

/-- `foldNonNull` minimum depends only on the set of input rows when `cmp` is antisymmetric. -/
theorem foldNonNull_min_dupInsensitive {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt)
    (heq : ∀ x y, cmp x y = .eq → x = y)
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) :
    foldNonNull (fun x y => if cmp x y == .gt then y else x) xs =
      foldNonNull (fun x y => if cmp x y == .gt then y else x) ys := by
  cases h1 : foldNonNull (fun x y => if cmp x y == .gt then y else x) xs with
  | none =>
    have hnone := (foldNonNull_none_iff _ xs).mp h1
    symm
    exact (foldNonNull_none_iff _ ys).mpr fun x hx => hnone x ((hmem _).mpr hx)
  | some m₁ =>
    obtain ⟨hm₁, hle₁⟩ := foldNonNull_min_spec cmp hswap htrans xs m₁ h1
    cases h2 : foldNonNull (fun x y => if cmp x y == .gt then y else x) ys with
    | none =>
      exact absurd ((hmem _).mp hm₁) ((foldNonNull_none_iff _ ys).mp h2 m₁)
    | some m₂ =>
      obtain ⟨hm₂, hle₂⟩ := foldNonNull_min_spec cmp hswap htrans ys m₂ h2
      have h12 : cmp m₁ m₂ ≠ .gt := hle₁ m₂ ((hmem _).mpr hm₂)
      have h21 : cmp m₂ m₁ ≠ .gt := hle₂ m₁ ((hmem _).mp hm₁)
      have hcmpeq : cmp m₁ m₂ = .eq := by
        cases hc : cmp m₁ m₂ with
        | eq => rfl
        | gt => exact absurd hc h12
        | lt =>
          have hsw := hswap m₁ m₂
          rw [hc] at hsw
          exact absurd hsw.symm h21
      exact congrArg some (heq m₁ m₂ hcmpeq)

/-- `foldNonNull` maximum depends only on the set of input rows when `cmp` is antisymmetric,
derived from `foldNonNull_min_dupInsensitive` via the dual comparator `fun x y => cmp y x`. -/
theorem foldNonNull_max_dupInsensitive {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt)
    (heq : ∀ x y, cmp x y = .eq → x = y)
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (hmem : ∀ r, r ∈ xs ↔ r ∈ ys) :
    foldNonNull (fun x y => if cmp x y == .lt then y else x) xs =
      foldNonNull (fun x y => if cmp x y == .lt then y else x) ys := by
  have hpick : (fun x y => if cmp x y == .lt then y else x) =
      (fun x y => if cmp y x == .gt then y else x) := by
    funext x y
    rw [← hswap x y]
    cases cmp x y <;> rfl
  rw [hpick]
  exact foldNonNull_min_dupInsensitive (fun x y => cmp y x)
    (fun x y => hswap y x)
    (fun x y z hxy hyz => htrans z y x hyz hxy)
    (fun x y h => (heq y x h).symm)
    hmem

/-- `foldNonNull` minimum is invariant under row permutations when `cmp` is antisymmetric. -/
theorem foldNonNull_min_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt)
    (heq : ∀ x y, cmp x y = .eq → x = y)
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (hperm : xs.Perm ys) :
    foldNonNull (fun x y => if cmp x y == .gt then y else x) xs =
      foldNonNull (fun x y => if cmp x y == .gt then y else x) ys :=
  foldNonNull_min_dupInsensitive cmp hswap htrans heq (fun _ => hperm.mem_iff)

/-- `foldNonNull` maximum is invariant under row permutations when `cmp` is antisymmetric. -/
theorem foldNonNull_max_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt)
    (heq : ∀ x y, cmp x y = .eq → x = y)
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (hperm : xs.Perm ys) :
    foldNonNull (fun x y => if cmp x y == .lt then y else x) xs =
      foldNonNull (fun x y => if cmp x y == .lt then y else x) ys :=
  foldNonNull_max_dupInsensitive cmp hswap htrans heq (fun _ => hperm.mem_iff)

end Dialects

end Sqlemma
