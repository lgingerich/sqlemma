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

/-- Any `List.foldl` whose step function right-commutes is invariant under list permutations. -/
theorem foldl_perm {α β : Type} (step : β → α → β)
    (hcomm : ∀ acc a b, step (step acc a) b = step (step acc b) a)
    {xs ys : List α} (h : xs.Perm ys) :
    ∀ init, xs.foldl step init = ys.foldl step init := by
  induction h with
  | nil => intro _; rfl
  | cons a _ ih => intro init; exact ih (step init a)
  | swap a b l => intro init; simp only [List.foldl_cons, hcomm]
  | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)

/-- Signed truncated division `x.tdiv y` stays within `[lo, hi]` whenever `lo ≤ x ≤ hi`,
`lo = -hi - 1` (or `lo ≤ -hi ∧ -hi - 1 ≤ lo`), `0 ≤ hi`, and `y ≠ 0 ∧ y ≠ -1`. -/
theorem tdiv_in_signed_range {x y lo hi : Int} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hlo_lb : -hi - 1 ≤ lo) (hlo_ub : lo ≤ -hi) (hhi0 : 0 ≤ hi)
    (hne0 : y ≠ 0) (hne1 : y ≠ -1) : lo ≤ x.tdiv y ∧ x.tdiv y ≤ hi := by
  by_cases hy1 : y = 1
  · subst hy1; simp only [Int.tdiv_one]; exact ⟨hlo, hhi⟩
  · have hge2 : 2 ≤ y.natAbs := by omega
    have habs : (x.tdiv y).natAbs ≤ x.natAbs / 2 := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_div_left hge2 (by decide)
    have hxabs : x.natAbs ≤ hi.toNat + 1 := by omega
    have hdiv : x.natAbs / 2 ≤ hi.toNat := by omega
    have hbound : (x.tdiv y).natAbs ≤ hi.toNat := Nat.le_trans habs hdiv
    constructor <;> omega

/-- Signed truncated remainder `x.tmod y` stays within `[lo, hi]` whenever `lo ≤ x ≤ hi`
and `lo ≤ 0 ≤ hi`. -/
theorem tmod_in_signed_range {x y lo hi : Int} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) : lo ≤ x.tmod y ∧ x.tmod y ≤ hi := by
  have habs : (x.tmod y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  by_cases hx : 0 ≤ x
  · have hnonneg : 0 ≤ x.tmod y := Int.tmod_nonneg y hx
    omega
  · have hneg : 0 ≤ (-x).tmod y := Int.tmod_nonneg y (by omega)
    rw [Int.neg_tmod] at hneg
    omega

/-- Unsigned truncated division `x.tdiv y` stays in `[0, hi]` whenever `0 ≤ x ≤ hi` and `y > 0`. -/
theorem tdiv_in_unsigned_range {x y hi : Int} (hx0 : 0 ≤ x) (hxhi : x ≤ hi) (hy0 : 0 < y) :
    0 ≤ x.tdiv y ∧ x.tdiv y ≤ hi := by
  have hnn : 0 ≤ x.tdiv y := Int.tdiv_nonneg hx0 (Int.le_of_lt hy0)
  have habs : (x.tdiv y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  omega

/-- Unsigned truncated remainder `x.tmod y` stays in `[0, hi]` whenever `0 ≤ x ≤ hi`. -/
theorem tmod_in_unsigned_range {x y hi : Int} (hx0 : 0 ≤ x) (hxhi : x ≤ hi) :
    0 ≤ x.tmod y ∧ x.tmod y ≤ hi := by
  have hnn : 0 ≤ x.tmod y := Int.tmod_nonneg y hx0
  have habs : (x.tmod y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  omega

/-- `countNonNull` is invariant under row permutations. -/
theorem countNonNull_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (h : xs.Perm ys) : countNonNull xs = countNonNull ys :=
  foldl_perm _ (fun acc a b => by
    cases a with
    | cons a ta =>
      cases ta
      cases b with
      | cons b tb =>
        cases tb
        cases a <;> cases b <;> rfl) h 0

/-- `sumCountInt` is invariant under row permutations. -/
theorem sumCountInt_perm {Ty : Type} {Val : Ty → Type} {t : Ty}
    (toInt : Val t → Int) {xs ys : List (HList (fun t => Option (Val t)) [t])}
    (h : xs.Perm ys) : sumCountInt toInt xs = sumCountInt toInt ys :=
  foldl_perm _ (fun ⟨s, n⟩ a b => by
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
            exact ⟨by omega, trivial⟩) h (0, 0)

private theorem foldl_foldNonNull_none_iff {Ty : Type} {Val : Ty → Type} {t : Ty}
    (pick : Val t → Val t → Val t) :
    ∀ (xs : List (HList (fun t => Option (Val t)) [t])) (acc : Option (Val t)),
      xs.foldl (fun acc row => match row with
        | .cons none .nil => acc
        | .cons (some x) .nil => match acc with | none => some x | some y => some (pick y x)) acc = none ↔
      acc = none ∧ ∀ x : Val t, (.cons (some x) .nil : HList (fun t => Option (Val t)) [t]) ∉ xs
  | [], acc => by simp
  | .cons none .nil :: xs, acc => by
    simp only [List.foldl_cons, List.mem_cons, HList.cons.injEq, reduceCtorEq, false_and, false_or]
    exact foldl_foldNonNull_none_iff pick xs acc
  | .cons (some x) .nil :: xs, acc => by
    simp only [List.foldl_cons, List.mem_cons]
    cases acc with
    | none =>
      rw [foldl_foldNonNull_none_iff pick xs (some x)]
      constructor
      · intro h; cases h.1
      · intro h; exact absurd (Or.inl rfl) (h.2 x)
    | some y =>
      rw [foldl_foldNonNull_none_iff pick xs (some (pick y x))]
      constructor
      · intro h; cases h.1
      · intro h; cases h.1

/-- `foldNonNull` returns `none` iff the input list contains no non-`NULL` value. -/
theorem foldNonNull_none_iff {Ty : Type} {Val : Ty → Type} {t : Ty}
    (pick : Val t → Val t → Val t) (xs : List (HList (fun t => Option (Val t)) [t])) :
    foldNonNull pick xs = none ↔
      ∀ x : Val t, (.cons (some x) .nil : HList (fun t => Option (Val t)) [t]) ∉ xs :=
  ⟨fun h => ((foldl_foldNonNull_none_iff pick xs none).mp h).2,
   fun h => (foldl_foldNonNull_none_iff pick xs none).mpr ⟨rfl, h⟩⟩

/-- Any oriented comparator satisfies `cmp x x ≠ .gt`. -/
theorem cmp_self_ne_gt {α : Type} (cmp : α → α → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x) (x : α) : cmp x x ≠ .gt := by
  intro hgt
  have hsw := hswap x x
  rw [hgt] at hsw
  cases hsw

private theorem foldl_foldNonNull_min_spec {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt) :
    ∀ (xs : List (HList (fun t => Option (Val t)) [t])) (acc : Option (Val t)) (m : Val t),
      xs.foldl (fun acc row => match row with
        | .cons none .nil => acc
        | .cons (some x) .nil => match acc with
          | none => some x
          | some y => some (if cmp y x == .gt then x else y)) acc = some m →
      ((acc = some m ∨ (.cons (some m) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs) ∧
        (∀ a, acc = some a → cmp m a ≠ .gt) ∧
        (∀ y : Val t, (.cons (some y) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs → cmp m y ≠ .gt))
  | [], acc, m, h => by
    simp only [List.foldl_nil] at h
    refine ⟨Or.inl h, fun a ha => ?_, fun _ hy => nomatch hy⟩
    rw [h] at ha; cases ha; exact cmp_self_ne_gt cmp hswap m
  | .cons none .nil :: xs, acc, m, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨hmem, ha, hle⟩ := foldl_foldNonNull_min_spec cmp hswap htrans xs acc m h
    refine ⟨hmem.imp_right (List.mem_cons_of_mem _), ha, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with heq | hy'
    · cases heq
    · exact hle y hy'
  | .cons (some x) .nil :: xs, acc, m, h => by
    simp only [List.foldl_cons] at h
    cases acc with
    | none =>
      obtain ⟨hmem, ha, hle⟩ := foldl_foldNonNull_min_spec cmp hswap htrans xs (some x) m h
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with heq | hm
        · cases heq; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · intro _ h0; cases h0
      · intro y hy
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq; exact ha x rfl
        · exact hle y hy'
    | some k =>
      let chosen := if cmp k x == .gt then x else k
      obtain ⟨hmem, ha, hle⟩ := foldl_foldNonNull_min_spec cmp hswap htrans xs (some chosen) m h
      have hchosen_le_k : cmp chosen k ≠ .gt := by
        dsimp only [chosen]
        cases hcmp : cmp k x with
        | gt =>
          have hsw := hswap k x; rw [hcmp] at hsw
          change cmp (if (Ordering.gt == Ordering.gt) = true then x else k) k ≠ .gt
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← hsw]; exact nofun
        | lt =>
          change cmp (if (Ordering.lt == Ordering.gt) = true then x else k) k ≠ .gt
          exact cmp_self_ne_gt cmp hswap k
        | eq =>
          change cmp (if (Ordering.eq == Ordering.gt) = true then x else k) k ≠ .gt
          exact cmp_self_ne_gt cmp hswap k
      have hchosen_le_x : cmp chosen x ≠ .gt := by
        dsimp only [chosen]
        cases hcmp : cmp k x with
        | gt =>
          change cmp (if (Ordering.gt == Ordering.gt) = true then x else k) x ≠ .gt
          simp only [beq_self_eq_true, ↓reduceIte]
          exact cmp_self_ne_gt cmp hswap x
        | lt =>
          change cmp k x ≠ .gt
          rw [hcmp]; exact nofun
        | eq =>
          change cmp k x ≠ .gt
          rw [hcmp]; exact nofun
      have hm_le_chosen : cmp m chosen ≠ .gt := ha chosen rfl
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with heq | hm
        · have hm_eq : chosen = m := Option.some.inj heq
          subst hm_eq
          dsimp only [chosen]
          split
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · intro a ha'
        cases ha'
        exact htrans m chosen k hm_le_chosen hchosen_le_k
      · intro y hy
        rcases List.mem_cons.mp hy with heq | hy'
        · cases heq; exact htrans m chosen x hm_le_chosen hchosen_le_x
        · exact hle y hy'

/-- A `foldNonNull` minimum belongs to the input list and is `≤` every non-`NULL` element. -/
theorem foldNonNull_min_spec {Ty : Type} {Val : Ty → Type} {t : Ty}
    (cmp : Val t → Val t → Ordering)
    (hswap : ∀ x y, (cmp x y).swap = cmp y x)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt)
    (xs : List (HList (fun t => Option (Val t)) [t])) (m : Val t)
    (h : foldNonNull (fun x y => if cmp x y == .gt then y else x) xs = some m) :
    (.cons (some m) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs ∧
    ∀ y : Val t, (.cons (some y) .nil : HList (fun t => Option (Val t)) [t]) ∈ xs → cmp m y ≠ .gt := by
  obtain ⟨hmem, _, hle⟩ := foldl_foldNonNull_min_spec cmp hswap htrans xs none m h
  exact ⟨hmem.resolve_left (fun h0 => nomatch h0), hle⟩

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
