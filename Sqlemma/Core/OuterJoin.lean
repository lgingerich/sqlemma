module

public import Sqlemma.Core.JoinRows

/-!
# Outer-join outcome algebra

Facts about `evalPairMatrix` and `evalOuterJoin` (`Core/Semantics.lean`,
`SPEC.md` §6.3, §6.4):

* independence of the list presentations `ls` and `rs` (`evalOuterJoin_ofList`);
* `Outcomes.Rel g` lifted through `evalOuterJoin` (`Outcomes.Rel.evalOuterJoin`);
* error-freedom (`error_not_mem_evalOuterJoin`), determinism
  (`evalOuterJoin_subsingleton`), and membership (`mem_outerJoinRows_left`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Pure helpers on `List.zipWith (· || ·)` and `transpose` -/

private theorem zipWith_or_comm : ∀ xs ys : List Bool,
    List.zipWith (· || ·) xs ys = List.zipWith (· || ·) ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, Bool.or_comm, zipWith_or_comm xs ys]

private theorem zipWith_or_assoc : ∀ xs ys zs : List Bool,
    List.zipWith (· || ·) (List.zipWith (· || ·) xs ys) zs =
      List.zipWith (· || ·) xs (List.zipWith (· || ·) ys zs)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [List.zipWith_cons_cons, Bool.or_assoc, zipWith_or_assoc xs ys zs]

private theorem zipWith_or_left_comm (xs ys zs : List Bool) :
    List.zipWith (· || ·) xs (List.zipWith (· || ·) ys zs) =
      List.zipWith (· || ·) ys (List.zipWith (· || ·) xs zs) := by
  rw [← zipWith_or_assoc, zipWith_or_comm xs ys, zipWith_or_assoc]

private theorem foldl_zipWith_or_cons (row init : List Bool) (grid : List (List Bool)) :
    (row :: grid).foldl (List.zipWith (· || ·)) init =
      List.zipWith (· || ·) row (grid.foldl (List.zipWith (· || ·)) init) := by
  induction grid generalizing init with
  | nil => simp only [List.foldl_cons, List.foldl_nil, zipWith_or_comm]
  | cons r rest ih =>
    simp only [List.foldl_cons] at ih ⊢
    rw [zipWith_or_assoc, zipWith_or_comm row r, ← zipWith_or_assoc]
    exact ih (List.zipWith (· || ·) init r)

/-! ## Row-order permutation invariance (`ls₁.Perm ls₂`) -/

/-- Contribution of one left row `x` and its match vector `row` against `rs`. -/
private def rowContrib {a b : Schema D} (x : Row D a) (rs : List (Row D b))
    (row : List Bool) : Bag D (a ++ b) :=
  ((rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)) +
  (if row.any id then 0 else {Row.append x (Row.nulls b)})

/-- Left-row bag and accumulated right-row match bits. -/
private def leftState {a b : Schema D} (rs : List (Row D b)) :
    List (Row D a) → List (List Bool) → Bag D (a ++ b) × List Bool
  | [], _ => (0, rs.map fun _ => false)
  | _, [] => (0, rs.map fun _ => false)
  | x :: xs, row :: grid =>
    let st := leftState rs xs grid
    (rowContrib x rs row + st.1, List.zipWith (· || ·) row st.2)

/-- Assemble the full outer-join bag from `leftState`. -/
private def finishLeftState {a b : Schema D} (includeRight : Bool) (rs : List (Row D b))
    (st : Bag D (a ++ b) × List Bool) : Bag D (a ++ b) :=
  st.1 +
  if includeRight then
    ((rs.zip st.2).filterMap fun (y, m) =>
      if m then none else some (Row.append (Row.nulls a) y) : Bag D (a ++ b))
  else 0

private theorem outerJoinRows_eq_finishLeftState {a b : Schema D} (includeRight : Bool)
    (rs : List (Row D b)) : ∀ (ls : List (Row D a)) (grid : List (List Bool)),
    grid.length = ls.length →
    (outerJoinRows includeRight ls rs grid : Bag D (a ++ b)) =
      finishLeftState includeRight rs (leftState rs ls grid)
  | [], [], _ => by
    simp only [outerJoinRows, leftState, finishLeftState, List.zip_nil_left, List.flatMap_nil,
      List.filterMap_nil, List.foldl_nil, List.nil_append, zero_add]
    cases includeRight <;> rfl
  | x :: xs, row :: grid, hlen => by
    have hlen' : grid.length = xs.length := Nat.succ.inj hlen
    have ih := outerJoinRows_eq_finishLeftState includeRight rs xs grid hlen'
    have hmatchedR : (row :: grid).foldl (List.zipWith (· || ·)) (rs.map fun _ => false) =
        List.zipWith (· || ·) row (grid.foldl (List.zipWith (· || ·)) (rs.map fun _ => false)) :=
      foldl_zipWith_or_cons row (rs.map fun _ => false) grid
    have hfold : (leftState rs xs grid).2 =
        grid.foldl (List.zipWith (· || ·)) (rs.map fun _ => false) := by
      clear ih hmatchedR hlen
      induction xs generalizing grid with
      | nil => cases grid with
        | nil => rfl
        | cons _ _ => cases hlen'
      | cons x' xs' ihx =>
        cases grid with
        | nil => cases hlen'
        | cons r' g' =>
          simp only [leftState, foldl_zipWith_or_cons, ihx g' (Nat.succ.inj hlen')]
    simp only [outerJoinRows, finishLeftState, leftState, rowContrib, List.zip_cons_cons,
      List.flatMap_cons, List.filterMap_cons] at ih ⊢
    rw [hmatchedR, ← hfold]
    simp only [← Multiset.coe_add] at ih ⊢
    have ih' : (((xs.zip grid).flatMap fun (x, row) =>
            (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)) +
          ((xs.zip grid).filterMap fun (x, row) =>
            if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b))) =
        (leftState rs xs grid).1 := by
      cases includeRight with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, add_zero] at ih
        exact ih
      | true =>
        simp only [↓reduceIte] at ih
        rw [← hfold] at ih
        exact add_right_cancel ih
    cases hany : row.any id with
    | true =>
      simp only [↓reduceIte, add_zero]
      rw [← ih']
      cases includeRight with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, add_zero]
        exact add_assoc _ _ _
      | true =>
        simp only [↓reduceIte]
        congr 1
        exact add_assoc _ _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcons : ((Row.append x (Row.nulls b) ::
            (xs.zip grid).filterMap fun (x, row) =>
              if row.any id then none else some (Row.append x (Row.nulls b))) : Bag D (a ++ b)) =
          {Row.append x (Row.nulls b)} +
            ((xs.zip grid).filterMap fun (x, row) =>
              if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)) := rfl
      rw [hcons, ← ih']
      cases includeRight with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, add_zero]
        simp only [add_assoc]
        congr 1
        exact add_left_comm _ _ _
      | true =>
        simp only [↓reduceIte]
        simp only [add_assoc]
        congr 1
        rw [add_left_comm]

private theorem evalPairMatrix_map_leftState_cons {a b : Schema D}
    (x : Row D a) (ls : List (Row D a)) (rs : List (Row D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) :
    (evalPairMatrix (x :: ls) rs p).map (leftState rs (x :: ls)) =
      Outcomes.both (evalListMap rs fun y => (p x y).map (· == some true))
        ((evalPairMatrix ls rs p).map (leftState rs ls))
        fun row st => Outcomes.pure (rowContrib x rs row + st.1, List.zipWith (· || ·) row st.2) := by
  simp only [evalPairMatrix, evalListMap]
  rw [Outcomes.map_both, Outcomes.both_map_right]
  congr 1; funext row grid
  rw [Outcomes.map_pure]
  rfl

private theorem evalPairMatrix_perm_left {a b : Schema D} (rs : List (Row D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) {ls₁ ls₂ : List (Row D a)}
    (h : ls₁.Perm ls₂) :
    (evalPairMatrix ls₁ rs p).map (leftState rs ls₁) =
      (evalPairMatrix ls₂ rs p).map (leftState rs ls₂) := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    rw [evalPairMatrix_map_leftState_cons, evalPairMatrix_map_leftState_cons, ih]
  | swap x y l =>
    rw [evalPairMatrix_map_leftState_cons, evalPairMatrix_map_leftState_cons,
      evalPairMatrix_map_leftState_cons, evalPairMatrix_map_leftState_cons]
    refine Outcomes.both_nested_swap _ _ _ _ _ fun r₁ r₂ st => ?_
    ext1
    · exact add_left_comm _ _ _
    · exact zipWith_or_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem evalPairMatrix_outerJoinRows_perm_left {a b : Schema D} (includeRight : Bool)
    (rs : List (Row D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    {ls₁ ls₂ : List (Row D a)} (h : ls₁.Perm ls₂) :
    (evalPairMatrix ls₁ rs p).map (fun grid => (outerJoinRows includeRight ls₁ rs grid : Bag D (a ++ b))) =
      (evalPairMatrix ls₂ rs p).map (fun grid => (outerJoinRows includeRight ls₂ rs grid : Bag D (a ++ b))) := by
  have hconv : ∀ ls : List (Row D a),
      (evalPairMatrix ls rs p).map (fun grid => (outerJoinRows includeRight ls rs grid : Bag D (a ++ b))) =
      ((evalPairMatrix ls rs p).map (leftState rs ls)).map (finishLeftState includeRight rs) := by
    intro ls
    ext r
    simp only [Outcomes.map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.map (leftState rs ls), ⟨x, hx, rfl⟩, ?_⟩
      cases x with
      | err => rfl
      | diverge => rfl
      | ok grid =>
        simp only [Outcome.map]
        exact congrArg Outcome.ok (outerJoinRows_eq_finishLeftState includeRight rs ls grid
          (length_of_ok_mem_evalListMap hx))
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      cases x with
      | err => rfl
      | diverge => rfl
      | ok grid =>
        simp only [Outcome.map]
        exact congrArg Outcome.ok (outerJoinRows_eq_finishLeftState includeRight rs ls grid
          (length_of_ok_mem_evalListMap hx)).symm
  rw [hconv ls₁, hconv ls₂, evalPairMatrix_perm_left rs p h]

/-! ## Column-order permutation invariance (`rs₁.Perm rs₂`) via transpose -/

/-- Transpose a `grid` of rows each of length `n` into `n` columns. -/
private def transpose : Nat → List (List Bool) → List (List Bool)
  | 0, _ => []
  | n + 1, grid => (grid.map fun row => row.headD false) :: transpose n (grid.map List.tail)

private theorem transpose_zipWith_cons (n : Nat) :
    ∀ (col : List Bool) (grid : List (List Bool)),
      col.length = grid.length →
      transpose (n + 1) (List.zipWith List.cons col grid) = col :: transpose n grid
  | [], [], _ => by simp only [transpose, List.zipWith_nil_left, List.map_nil]
  | c :: cs, r :: rs, h => by
    have ih := transpose_zipWith_cons n cs rs (Nat.succ.inj h)
    have hmapHead : ∀ (a : List Bool) (b : List (List Bool)), a.length = b.length →
        (List.zipWith List.cons a b).map (fun row => row.headD false) = a := by
      intro a b hab
      induction a generalizing b with
      | nil => cases b with
        | nil => rfl
        | cons _ _ => cases hab
      | cons a' as' iha =>
        cases b with
        | nil => cases hab
        | cons b' bs' =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.headD_cons,
            iha bs' (Nat.succ.inj hab)]
    have hmapTail : ∀ (a : List Bool) (b : List (List Bool)), a.length = b.length →
        (List.zipWith List.cons a b).map List.tail = b := by
      intro a b hab
      induction a generalizing b with
      | nil => cases b with
        | nil => rfl
        | cons _ _ => cases hab
      | cons a' as' iha =>
        cases b with
        | nil => cases hab
        | cons b' bs' =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.tail_cons,
            iha bs' (Nat.succ.inj hab)]
    simp only [transpose, List.zipWith_cons_cons, List.map_cons, List.headD_cons, List.tail_cons,
      hmapHead cs rs (Nat.succ.inj h), hmapTail cs rs (Nat.succ.inj h)]

/-- `evalListMap` of a `both` of two per-element outcome functions equals the `both`
of their `evalListMap`s zipped together. -/
private theorem evalListMap_both {α β γ δ : Type} (f : α → Outcomes β) (g : α → Outcomes γ)
    (h : β → γ → δ) : ∀ xs : List α,
    evalListMap xs (fun x => Outcomes.both (f x) (g x) fun b c => Outcomes.pure (h b c)) =
      Outcomes.both (evalListMap xs f) (evalListMap xs g) fun bs cs =>
        Outcomes.pure (List.zipWith h bs cs)
  | [] => by
    simp only [evalListMap, Outcomes.both_pure_left, Outcomes.bind_pure, List.zipWith_nil_left]
  | x :: xs => by
    simp only [evalListMap, evalListMap_both f g h xs]
    ext r
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r₁, ⟨rf, hrf, rg, hrg, hm₁⟩, r₂, ⟨rfs, hrfs, rgs, hrgs, hm₂⟩, hm⟩
      cases rf <;> cases rg <;> cases rfs <;> cases rgs
      all_goals
        (dsimp only at hm₁ hm₂
         rcases hm₁ with rfl | rfl <;>
         rcases hm₂ with rfl | rfl <;>
         dsimp only at hm)
      all_goals
        first
        | exact ⟨_, ⟨_, hrf, _, hrfs, by first | rfl | exact Or.inl rfl⟩,
                 _, ⟨_, hrg, _, hrgs, by first | rfl | exact Or.inl rfl⟩,
                 by first | exact hm | exact Or.inl hm⟩
        | exact ⟨_, ⟨_, hrf, _, hrfs, by first | rfl | exact Or.inr rfl⟩,
                 _, ⟨_, hrg, _, hrgs, by first | rfl | exact Or.inr rfl⟩,
                 by first | exact hm | exact Or.inr hm⟩
        | (rcases hm with rfl | rfl
           · exact ⟨_, ⟨_, hrf, _, hrfs, by first | rfl | exact Or.inl rfl⟩,
                    _, ⟨_, hrg, _, hrgs, by first | rfl | exact Or.inl rfl⟩,
                    rfl⟩
           · exact ⟨_, ⟨_, hrf, _, hrfs, by first | rfl | exact Or.inr rfl⟩,
                    _, ⟨_, hrg, _, hrgs, by first | rfl | exact Or.inr rfl⟩,
                    rfl⟩)
    · rintro ⟨r₁, ⟨rf, hrf, rfs, hrfs, hm₁⟩, r₂, ⟨rg, hrg, rgs, hrgs, hm₂⟩, hm⟩
      cases rf <;> cases rfs <;> cases rg <;> cases rgs
      all_goals
        (dsimp only at hm₁ hm₂
         rcases hm₁ with rfl | rfl <;>
         rcases hm₂ with rfl | rfl <;>
         dsimp only at hm)
      all_goals
        first
        | exact ⟨_, ⟨_, hrf, _, hrg, by first | rfl | exact Or.inl rfl⟩,
                 _, ⟨_, hrfs, _, hrgs, by first | rfl | exact Or.inl rfl⟩,
                 by first | exact hm | exact Or.inl hm⟩
        | exact ⟨_, ⟨_, hrf, _, hrg, by first | rfl | exact Or.inr rfl⟩,
                 _, ⟨_, hrfs, _, hrgs, by first | rfl | exact Or.inr rfl⟩,
                 by first | exact hm | exact Or.inr hm⟩
        | (rcases hm with rfl | rfl
           · exact ⟨_, ⟨_, hrf, _, hrg, by first | rfl | exact Or.inl rfl⟩,
                    _, ⟨_, hrfs, _, hrgs, by first | rfl | exact Or.inl rfl⟩,
                    rfl⟩
           · exact ⟨_, ⟨_, hrf, _, hrg, by first | rfl | exact Or.inr rfl⟩,
                    _, ⟨_, hrfs, _, hrgs, by first | rfl | exact Or.inr rfl⟩,
                    rfl⟩)

private theorem evalPairMatrix_transpose {α β : Type} (ls : List α)
    (p : α → β → Outcomes (Option Bool)) : ∀ rs : List β,
    (evalPairMatrix ls rs p).map (transpose rs.length) =
      evalPairMatrix rs ls (fun y x => p x y)
  | [] => by
    simp only [evalPairMatrix, evalListMap, List.length_nil, evalListMap_pure, Outcomes.map_pure,
      transpose]
  | y :: rs => by
    have ih := evalPairMatrix_transpose ls p rs
    simp only [evalPairMatrix, evalListMap, List.length_cons] at ih ⊢
    rw [evalListMap_both, Outcomes.map_both]
    rw [← ih, Outcomes.both_map_right]
    ext r
    simp only [Outcomes.both, Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rx, hrx, rgrid, hrgrid, hm⟩
      refine ⟨rx, hrx, rgrid, hrgrid, ?_⟩
      cases rx with
      | err => cases rgrid <;> exact hm
      | diverge => cases rgrid <;> exact hm
      | ok col =>
        cases rgrid with
        | err => exact hm
        | diverge => exact hm
        | ok grid =>
          obtain ⟨_, rfl, rfl⟩ := hm
          have hlen : col.length = grid.length := by
            rw [length_of_ok_mem_evalListMap hrx, length_of_ok_mem_evalListMap hrgrid]
          simp only [Outcome.map, transpose_zipWith_cons rs.length col grid hlen]
    · rintro ⟨rx, hrx, rgrid, hrgrid, hm⟩
      refine ⟨rx, hrx, rgrid, hrgrid, ?_⟩
      cases rx with
      | err => cases rgrid <;> exact hm
      | diverge => cases rgrid <;> exact hm
      | ok col =>
        cases rgrid with
        | err => exact hm
        | diverge => exact hm
        | ok grid =>
          subst hm
          have hlen : col.length = grid.length := by
            rw [length_of_ok_mem_evalListMap hrx, length_of_ok_mem_evalListMap hrgrid]
          exact ⟨.ok (List.zipWith List.cons col grid), rfl, by
            simp only [Outcome.map, transpose_zipWith_cons rs.length col grid hlen]⟩

/-- Contribution of one right row `y` and its column vector `col` against `ls`. -/
private def colContrib {a b : Schema D} (includeRight : Bool) (ls : List (Row D a))
    (y : Row D b) (col : List Bool) : Bag D (a ++ b) :=
  ((ls.zip col).filterMap fun (x, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)) +
  (if includeRight then (if col.any id then 0 else {Row.append (Row.nulls a) y}) else 0)

/-- Right-column bag and accumulated left-row match bits. -/
private def rightState {a b : Schema D} (includeRight : Bool) (ls : List (Row D a)) :
    List (Row D b) → List (List Bool) → Bag D (a ++ b) × List Bool
  | [], _ => (0, ls.map fun _ => false)
  | _, [] => (0, ls.map fun _ => false)
  | y :: ys, col :: tgrid =>
    let st := rightState includeRight ls ys tgrid
    (colContrib includeRight ls y col + st.1, List.zipWith (· || ·) col st.2)

/-- Assemble the full outer-join bag from `rightState`. -/
private def finishRightState {a b : Schema D} (ls : List (Row D a))
    (st : Bag D (a ++ b) × List Bool) : Bag D (a ++ b) :=
  st.1 +
  ((ls.zip st.2).filterMap fun (x, m) =>
    if m then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b))

private theorem zip_any_eq_zipWith_or : ∀ (col : List Bool) (grid : List (List Bool)),
    col.length = grid.length →
    (List.zipWith List.cons col grid).map (fun row => row.any id) =
      List.zipWith (· || ·) col (grid.map fun row => row.any id)
  | [], [], _ => rfl
  | c :: cs, r :: rs, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.any_cons, id_eq,
      zip_any_eq_zipWith_or cs rs (Nat.succ.inj h)]

private theorem foldl_zipWith_or_cons_head {n : Nat} :
    ∀ (col : List Bool) (grid : List (List Bool)),
      col.length = grid.length →
      (List.zipWith List.cons col grid).foldl (List.zipWith (· || ·)) (false :: List.replicate n false) =
        col.any id :: grid.foldl (List.zipWith (· || ·)) (List.replicate n false)
  | [], [], _ => rfl
  | c :: cs, r :: rs, h => by
    rw [List.zipWith_cons_cons, foldl_zipWith_or_cons, foldl_zipWith_or_cons,
      foldl_zipWith_or_cons_head cs rs (Nat.succ.inj h)]
    simp only [List.zipWith_cons_cons, List.any_cons, id_eq]

private theorem rightState_snd_eq {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) : ∀ (rs : List (Row D b)) (grid : List (List Bool)),
    grid.length = ls.length → (∀ row ∈ grid, row.length = rs.length) →
    (rightState includeRight ls rs (transpose rs.length grid)).2 =
      grid.map fun row => row.any id
  | [], grid, hlen, hrows => by
    simp only [rightState]
    induction ls generalizing grid with
    | nil => cases grid with | nil => rfl | cons _ _ => cases hlen
    | cons x xs ihx =>
      cases grid with
      | nil => cases hlen
      | cons r g =>
        have hr : r = [] := List.eq_nil_of_length_eq_zero (hrows r List.mem_cons_self)
        subst hr
        simp only [List.map_cons, List.any_nil, ihx g (Nat.succ.inj hlen)
          (fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'))]
  | _ :: rs', grid, hlen, hrows => by
    let col : List Bool := grid.map fun row => row.headD false
    let grid' : List (List Bool) := grid.map List.tail
    have hlen' : grid'.length = ls.length := by simp only [grid', List.length_map, hlen]
    have hrows' : ∀ row ∈ grid', row.length = rs'.length := by
      intro row hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      have := hrows r hr
      cases r with | nil => cases this | cons _ bs => exact Nat.succ.inj this
    have hgEq : grid = List.zipWith List.cons col grid' := by
      clear hlen hlen' hrows'
      induction grid with
      | nil => rfl
      | cons r g ihg =>
        have hrlen : r.length = rs'.length + 1 := hrows r List.mem_cons_self
        cases r with
        | nil => cases hrlen
        | cons b' bs' =>
          simp only [col, grid', List.map_cons, List.headD_cons, List.tail_cons,
            List.zipWith_cons_cons]
          exact congrArg (List.cons (b' :: bs')) (ihg fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'))
    have hrec := rightState_snd_eq includeRight ls rs' grid' hlen' hrows'
    simp only [List.length_cons, transpose, rightState]
    rw [show (rightState includeRight ls rs' (transpose rs'.length (grid.map List.tail))).2 =
      grid'.map fun row => row.any id from hrec]
    conv_rhs => rw [hgEq]
    exact (zip_any_eq_zipWith_or col grid' (by simp only [col, grid', List.length_map])).symm

private theorem outerJoinRows_eq_finishRightState {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) : ∀ (rs : List (Row D b)) (grid : List (List Bool)),
    grid.length = ls.length → (∀ row ∈ grid, row.length = rs.length) →
    (outerJoinRows includeRight ls rs grid : Bag D (a ++ b)) =
      finishRightState ls (rightState includeRight ls rs (transpose rs.length grid))
  | [], grid, hlen, hrows => by
    have hgrid : grid = ls.map fun _ => [] := by
      induction ls generalizing grid with
      | nil => cases grid with
        | nil => rfl
        | cons _ _ => cases hlen
      | cons x xs ih =>
        cases grid with
        | nil => cases hlen
        | cons r g =>
          have hr : r = [] := List.eq_nil_of_length_eq_zero (hrows r List.mem_cons_self)
          subst hr
          simp only [List.map_cons, ih g (Nat.succ.inj hlen)
            (fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'))]
    subst hgrid
    simp only [outerJoinRows, rightState, finishRightState,
      List.zip_nil_left, List.filterMap_nil, List.map_nil, zero_add]
    have hflat : ((ls.zip (ls.map fun _ => ([] : List Bool))).flatMap fun (_, _) =>
        ([] : List (Row D (a ++ b)))) = [] := by
      induction ls <;> simp_all
    have hunm : ((ls.zip (ls.map fun _ => ([] : List Bool))).filterMap fun (x, row) =>
        if row.any id then none else some (Row.append x (Row.nulls b))) =
        ((ls.zip (ls.map fun _ => false)).filterMap fun (x, m) =>
          if m then none else some (Row.append x (Row.nulls b))) := by
      induction ls <;> simp_all
    simp only [hflat, hunm, List.nil_append]
    cases includeRight <;> simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]
  | y :: rs, grid, hlen, hrows => by
    let col : List Bool := grid.map fun row => row.headD false
    let grid' : List (List Bool) := grid.map List.tail
    have hcolLen : col.length = grid'.length := by simp only [col, grid', List.length_map]
    have hgridEq : grid = List.zipWith List.cons col grid' := by
      clear hlen hcolLen
      induction grid with
      | nil => rfl
      | cons r g ih =>
        have hrlen : r.length = rs.length + 1 := hrows r List.mem_cons_self
        cases r with
        | nil => cases hrlen
        | cons b' bs' =>
          simp only [col, grid', List.map_cons, List.headD_cons, List.tail_cons,
            List.zipWith_cons_cons]
          exact congrArg (List.cons (b' :: bs')) (ih fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'))
    have hlen' : grid'.length = ls.length := by simp only [grid', List.length_map, hlen]
    have hrows' : ∀ row ∈ grid', row.length = rs.length := by
      intro row hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      have := hrows r hr
      cases r with
      | nil => cases this
      | cons _ bs => exact Nat.succ.inj this
    have ih := outerJoinRows_eq_finishRightState includeRight ls rs grid' hlen' hrows'
    -- Match the components on `y :: rs` and `List.zipWith List.cons col grid'`.
    have htranspose : transpose (rs.length + 1) grid = col :: transpose rs.length grid' := rfl
    have hmatched_split : ∀ (xs : List (Row D a)) (c : List Bool) (g : List (List Bool)),
        c.length = xs.length → g.length = xs.length →
        (((xs.zip (List.zipWith List.cons c g)).flatMap fun (x, row) =>
            ((y :: rs).zip row).filterMap fun (y', m) => if m then some (Row.append x y') else none) : Bag D (a ++ b)) =
        (((xs.zip c).filterMap fun (x, m) => if m then some (Row.append x y) else none) : Bag D (a ++ b)) +
        (((xs.zip g).flatMap fun (x, row) =>
            (rs.zip row).filterMap fun (y', m) => if m then some (Row.append x y') else none) : Bag D (a ++ b)) := by
      intro xs c g hc hg
      induction xs generalizing c g with
      | nil => cases c <;> cases g <;> simp_all
      | cons x xs ihx =>
        cases c with
        | nil => cases hc
        | cons b' bs' =>
          cases g with
          | nil => cases hg
          | cons r' g' =>
            simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.flatMap_cons,
              List.filterMap_cons]
            have hrec := ihx bs' g' (Nat.succ.inj hc) (Nat.succ.inj hg)
            rw [← Multiset.coe_add, hrec]
            cases b' with
            | true =>
              simp only [↓reduceIte, ← Multiset.coe_add]
              have : (Row.append x y :: (rs.zip r').filterMap (fun (y', m) =>
                  if m then some (Row.append x y') else none) : Bag D (a ++ b)) =
                {Row.append x y} + ((rs.zip r').filterMap (fun (y', m) =>
                  if m then some (Row.append x y') else none) : Bag D (a ++ b)) := rfl
              have h2 : (Row.append x y :: (xs.zip bs').filterMap (fun (x, m) =>
                  if m then some (Row.append x y) else none) : Bag D (a ++ b)) =
                {Row.append x y} + ((xs.zip bs').filterMap (fun (x, m) =>
                  if m then some (Row.append x y) else none) : Bag D (a ++ b)) := rfl
              rw [this, h2]
              ac_rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ← Multiset.coe_add]
              rw [add_left_comm]
    have hleftBits : (rightState includeRight ls rs (transpose rs.length grid')).2 =
        grid'.map fun row => row.any id :=
      rightState_snd_eq includeRight ls rs grid' hlen' hrows'
    have hmapRep : ∀ (l : List (Row D b)), l.map (fun _ => false) = List.replicate l.length false := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
    have hunmL : ∀ (xs : List (Row D a)) (g : List (List Bool)),
        g.length = xs.length →
        ((xs.zip g).filterMap fun (x, row) =>
            if row.any id then none else some (Row.append x (Row.nulls b))) =
        ((xs.zip (g.map fun row => row.any id)).filterMap fun (x, m) =>
            if m then none else some (Row.append x (Row.nulls b))) := by
      intro xs g hg
      induction xs generalizing g with
      | nil => cases g <;> simp_all
      | cons x xs ihx =>
        cases g with
        | nil => cases hg
        | cons r g' =>
          simp only [List.zip_cons_cons, List.map_cons, List.filterMap_cons,
            ihx g' (Nat.succ.inj hg)]
    -- Now combine everything!
    rw [List.length_cons, htranspose]
    simp only [rightState, finishRightState, colContrib, hleftBits]
    have hbits_full : List.zipWith (· || ·) col (grid'.map fun row => row.any id) =
        grid.map fun row => row.any id := by
      conv_rhs => rw [hgridEq]
      exact (zip_any_eq_zipWith_or col grid' hcolLen).symm
    rw [hbits_full]
    -- Extract the identity for `rs` from `ih`
    simp only [outerJoinRows, finishRightState, hleftBits] at ih
    rw [← Multiset.coe_add, ← Multiset.coe_add] at ih
    rw [hunmL ls grid' hlen'] at ih
    have hst1 : (rightState includeRight ls rs (transpose rs.length grid')).1 =
        (((ls.zip grid').flatMap fun (x, row) =>
            (rs.zip row).filterMap fun (y', m) => if m then some (Row.append x y') else none) : Bag D (a ++ b)) +
        if includeRight then
          ((rs.zip (grid'.foldl (List.zipWith (· || ·)) (rs.map fun _ => false))).filterMap fun (y', m) =>
            if m then none else some (Row.append (Row.nulls a) y') : Bag D (a ++ b))
        else 0 := by
      apply add_right_cancel (b := ((ls.zip (grid'.map fun row => row.any id)).filterMap fun (x, m) =>
          if m then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)))
      rw [← ih]
      cases includeRight with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, add_zero]
      | true =>
        simp only [↓reduceIte]
        rw [add_assoc, add_assoc]
        congr 1
        exact add_comm _ _
    -- Now unfold LHS `outerJoinRows includeRight ls (y :: rs) grid`
    simp only [outerJoinRows]
    rw [← Multiset.coe_add, ← Multiset.coe_add, hunmL ls grid hlen, hst1]
    have hm1 := hmatched_split ls col grid' (by rw [hcolLen, hlen']) hlen'
    rw [← hgridEq] at hm1
    rw [hm1]
    cases includeRight with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, add_zero]
    | true =>
      simp only [↓reduceIte, List.map_cons]
      have hfoldHead : grid.foldl (List.zipWith (· || ·)) (false :: rs.map fun _ => false) =
          col.any id :: grid'.foldl (List.zipWith (· || ·)) (rs.map fun _ => false) := by
        rw [hgridEq, hmapRep rs]
        exact foldl_zipWith_or_cons_head col grid' hcolLen
      rw [hfoldHead, List.zip_cons_cons, List.filterMap_cons]
      cases hc : col.any id with
      | true =>
        simp only [↓reduceIte, add_zero]
        simp only [add_assoc]
        congr 1; congr 1
        exact add_comm _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcons : ((Row.append (Row.nulls a) y ::
              (rs.zip (grid'.foldl (List.zipWith (· || ·)) (rs.map fun _ => false))).filterMap fun (y', m) =>
                if m then none else some (Row.append (Row.nulls a) y')) : Bag D (a ++ b)) =
            {Row.append (Row.nulls a) y} +
              ((rs.zip (grid'.foldl (List.zipWith (· || ·)) (rs.map fun _ => false))).filterMap fun (y', m) =>
                if m then none else some (Row.append (Row.nulls a) y') : Bag D (a ++ b)) := rfl
        rw [hcons]
        simp only [add_assoc]
        rw [add_left_comm ({Row.append (Row.nulls a) y} : Bag D (a ++ b))]
        congr 1
        rw [add_left_comm ({Row.append (Row.nulls a) y} : Bag D (a ++ b))]
        congr 1
        rw [add_left_comm _ ({Row.append (Row.nulls a) y} : Bag D (a ++ b)),
            add_left_comm _ ({Row.append (Row.nulls a) y} : Bag D (a ++ b))]
        congr 1
        exact add_comm _ _

private theorem evalPairMatrix_map_rightState_cons {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (y : Row D b) (rs : List (Row D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) :
    (evalPairMatrix (y :: rs) ls (fun y' x => p x y')).map (rightState includeRight ls (y :: rs)) =
      Outcomes.both (evalListMap ls fun x => (p x y).map (· == some true))
        ((evalPairMatrix rs ls (fun y' x => p x y')).map (rightState includeRight ls rs))
        fun col st => Outcomes.pure (colContrib includeRight ls y col + st.1, List.zipWith (· || ·) col st.2) := by
  simp only [evalPairMatrix, evalListMap]
  rw [Outcomes.map_both, Outcomes.both_map_right]
  congr 1; funext col tgrid
  rw [Outcomes.map_pure]
  rfl

private theorem evalPairMatrix_perm_rightState {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (p : Row D a → Row D b → Outcomes (Option Bool))
    {rs₁ rs₂ : List (Row D b)} (h : rs₁.Perm rs₂) :
    (evalPairMatrix rs₁ ls (fun y x => p x y)).map (rightState includeRight ls rs₁) =
      (evalPairMatrix rs₂ ls (fun y x => p x y)).map (rightState includeRight ls rs₂) := by
  induction h with
  | nil => rfl
  | @cons y r₁ r₂ _ ih =>
    rw [evalPairMatrix_map_rightState_cons, evalPairMatrix_map_rightState_cons, ih]
  | swap y₁ y₂ r =>
    rw [evalPairMatrix_map_rightState_cons, evalPairMatrix_map_rightState_cons,
      evalPairMatrix_map_rightState_cons, evalPairMatrix_map_rightState_cons]
    refine Outcomes.both_nested_swap _ _ _ _ _ fun c₁ c₂ st => ?_
    ext1
    · exact add_left_comm _ _ _
    · exact zipWith_or_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem evalPairMatrix_row_lengths {α β : Type} {p : α → β → Outcomes (Option Bool)} :
    ∀ {ls : List α} {rs : List β} {grid : List (List Bool)},
      .ok grid ∈ evalPairMatrix ls rs p → ∀ row ∈ grid, row.length = rs.length
  | [], _, grid, h, row, hrow => by
    cases Outcomes.ok_mem_pure.mp h
    cases hrow
  | _ :: ls, rs, grid, h, row, hrow => by
    obtain ⟨r₀, g', hr₀, hg', hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    rcases List.mem_cons.mp hrow with rfl | hrow'
    · exact length_of_ok_mem_evalListMap hr₀
    · exact evalPairMatrix_row_lengths hg' row hrow'

private theorem evalPairMatrix_outerJoinRows_perm_right {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (p : Row D a → Row D b → Outcomes (Option Bool))
    {rs₁ rs₂ : List (Row D b)} (h : rs₁.Perm rs₂) :
    (evalPairMatrix ls rs₁ p).map (fun grid => (outerJoinRows includeRight ls rs₁ grid : Bag D (a ++ b))) =
      (evalPairMatrix ls rs₂ p).map (fun grid => (outerJoinRows includeRight ls rs₂ grid : Bag D (a ++ b))) := by
  have hconv : ∀ rs : List (Row D b),
      (evalPairMatrix ls rs p).map (fun grid => (outerJoinRows includeRight ls rs grid : Bag D (a ++ b))) =
      ((evalPairMatrix rs ls (fun y x => p x y)).map (rightState includeRight ls rs)).map (finishRightState ls) := by
    intro rs
    rw [← evalPairMatrix_transpose ls p rs]
    ext r
    simp only [Outcomes.map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x.map (transpose rs.length)).map (rightState includeRight ls rs),
        ⟨x.map (transpose rs.length), ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      cases x with
      | err => rfl
      | diverge => rfl
      | ok grid =>
        simp only [Outcome.map]
        exact congrArg Outcome.ok (outerJoinRows_eq_finishRightState includeRight ls rs grid
          (length_of_ok_mem_evalListMap hx) (evalPairMatrix_row_lengths hx))
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      cases x with
      | err => rfl
      | diverge => rfl
      | ok grid =>
        simp only [Outcome.map]
        exact congrArg Outcome.ok (outerJoinRows_eq_finishRightState includeRight ls rs grid
          (length_of_ok_mem_evalListMap hx) (evalPairMatrix_row_lengths hx)).symm
  rw [hconv rs₁, hconv rs₂, evalPairMatrix_perm_rightState includeRight ls p h]

/-! ## Public theorems -/

/-- On bags presented as lists, `evalOuterJoin` coincides with `evalPairMatrix`
assembled by `outerJoinRows`. -/
theorem evalOuterJoin_ofList {a b : Schema D} (includeRight : Bool)
    (ls : List (Row D a)) (rs : List (Row D b))
    (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalOuterJoin includeRight (ls : Bag D a) (rs : Bag D b) p =
      (evalPairMatrix ls rs p).map fun grid =>
        (outerJoinRows includeRight ls rs grid : Bag D (a ++ b)) := by
  ext r
  constructor
  · rintro ⟨ls', rs', hls, hrs, hr⟩
    rw [evalPairMatrix_outerJoinRows_perm_left includeRight rs' p (Multiset.coe_eq_coe.mp hls)] at hr
    rw [evalPairMatrix_outerJoinRows_perm_right includeRight ls p (Multiset.coe_eq_coe.mp hrs)] at hr
    exact hr
  · intro hr
    exact ⟨ls, rs, rfl, rfl, hr⟩

/-- `evalOuterJoin` preserves `Outcomes.Rel g`. -/
theorem Outcomes.Rel.evalOuterJoin {g : Guarantee} {a b : Schema D} (includeRight : Bool)
    (bl : Bag D a) (br : Bag D b) {p₁ p₂ : Row D a → Row D b → Outcomes (Option Bool)}
    (hp : ∀ x y, Outcomes.Rel g (p₁ x y) (p₂ x y)) :
    Outcomes.Rel g (Sqlemma.evalOuterJoin includeRight bl br p₁)
      (Sqlemma.evalOuterJoin includeRight bl br p₂) := by
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  change Outcomes.Rel g (Sqlemma.evalOuterJoin includeRight (ls : Bag D a) (rs : Bag D b) p₁)
    (Sqlemma.evalOuterJoin includeRight (ls : Bag D a) (rs : Bag D b) p₂)
  rw [evalOuterJoin_ofList, evalOuterJoin_ofList]
  exact Outcomes.Rel.map _ (Outcomes.Rel.evalListMap
    (fun x => Outcomes.Rel.evalListMap (fun y => Outcomes.Rel.map _ (hp x y)) rs) ls)

/-- An outer join with an error-free condition cannot fail. -/
theorem error_not_mem_evalOuterJoin {a b : Schema D} (includeRight : Bool)
    (bl : Bag D a) (br : Bag D b) {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hp : ∀ x y, .err ∉ p x y) :
    .err ∉ evalOuterJoin includeRight bl br p := by
  rintro ⟨ls, rs, _, _, h⟩
  exact Outcomes.error_not_mem_map
    (error_not_mem_evalListMap (fun x => error_not_mem_evalListMap
      (fun y => Outcomes.error_not_mem_map (hp x y)) rs) ls) h

/-- An outer join with a terminating condition cannot diverge. -/
theorem diverge_not_mem_evalOuterJoin {a b : Schema D} (includeRight : Bool)
    (bl : Bag D a) (br : Bag D b) {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hp : ∀ x y, .diverge ∉ p x y) :
    .diverge ∉ evalOuterJoin includeRight bl br p := by
  rintro ⟨ls, rs, _, _, h⟩
  exact Outcomes.diverge_not_mem_map
    (diverge_not_mem_evalListMap (fun x => diverge_not_mem_evalListMap
      (fun y => Outcomes.diverge_not_mem_map (hp x y)) rs) ls) h

/-- An outer join with a deterministic, terminating condition has at most one outcome. -/
theorem evalOuterJoin_subsingleton {a b : Schema D} (includeRight : Bool)
    (bl : Bag D a) (br : Bag D b) {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hsub : ∀ x y, (p x y).Subsingleton) (hnd : ∀ x y, .diverge ∉ p x y) :
    (evalOuterJoin includeRight bl br p).Subsingleton := by
  rw [← Multiset.coe_toList bl, ← Multiset.coe_toList br, evalOuterJoin_ofList]
  have hmap : ∀ {α β : Type} {f : α → β} {o : Outcomes α}, o.Subsingleton → (o.map f).Subsingleton := by
    rintro _ _ _ _ ho _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [ho hx hy]
  have hlist : ∀ {α β : Type} {f : α → Outcomes β},
      (∀ x, (f x).Subsingleton) → (∀ x, .diverge ∉ f x) →
      ∀ xs : List α, (evalListMap xs f).Subsingleton := by
    intro α β f hf hndf xs
    induction xs with
    | nil => exact Set.subsingleton_singleton
    | cons x xs ih =>
      exact Outcomes.subsingleton_both (hf x) ih
        (fun _ => diverge_not_mem_evalListMap hndf xs)
        (fun hd => absurd hd (hndf x))
        fun _ _ => Set.subsingleton_singleton
  exact hmap (hlist
    (fun x => hlist (fun y => hmap (hsub x y)) (fun y => Outcomes.diverge_not_mem_map (hnd x y)) br.toList)
    (fun x => diverge_not_mem_evalListMap (fun y => Outcomes.diverge_not_mem_map (hnd x y)) br.toList)
    bl.toList)

/-- Every row emitted by a `LEFT` outer join has its left half in `ls`. -/
theorem mem_outerJoinRows_left {a b : Schema D} {ls : List (Row D a)} {rs : List (Row D b)}
    {grid : List (List Bool)} {r : Row D (a ++ b)}
    (hr : r ∈ outerJoinRows false ls rs grid) :
    ∃ x ∈ ls, (∃ y ∈ rs, r = Row.append x y) ∨ r = Row.append x (Row.nulls b) := by
  simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.mem_append, List.mem_flatMap, List.mem_filterMap] at hr
  rcases hr with ⟨⟨x, row⟩, hxr, ⟨y, m⟩, hym, hmatch⟩ | ⟨⟨x, row⟩, hxr, hunm⟩
  · have hx : x ∈ ls := (List.of_mem_zip hxr).1
    have hy : y ∈ rs := (List.of_mem_zip hym).1
    cases m with
    | false => cases hmatch
    | true =>
      cases hmatch
      exact ⟨x, hx, Or.inl ⟨y, hy, rfl⟩⟩
  · have hx : x ∈ ls := (List.of_mem_zip hxr).1
    cases h : row.any id with
    | true => rw [h] at hunm; cases hunm
    | false =>
      rw [h] at hunm
      cases hunm
      exact ⟨x, hx, Or.inr rfl⟩

/-! ## A `LEFT` join one left row at a time -/

private theorem filterMap_zip_map {a b : Schema D} (x : Row D a) :
    ∀ (rs : List (Row D b)) (ts : List (Option Bool)),
      (rs.zip (ts.map (· == some true))).filterMap
          (fun (y, m) => if m then some (Row.append x y) else none) =
        ((rs.zip ts).filter (·.2 == some true)).map fun m => Row.append x m.1
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: rs, t :: ts => by
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons,
      filterMap_zip_map x rs ts]
    cases t == some true <;> rfl

private theorem any_zip_map {b : Schema D} :
    ∀ (rs : List (Row D b)) (ts : List (Option Bool)), ts.length = rs.length →
      (ts.map (· == some true)).any id = (rs.zip ts).any (·.2 == some true)
  | [], [], _ => rfl
  | _ :: rs, t :: ts, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.any_cons, id,
      any_zip_map rs ts (Nat.succ.inj h)]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

/-- The output of a `LEFT` join for one left row `x` and its pairs `ms` of right
rows with truth values, as a bag (`DepKind.joinRows`). -/
private def leftRowBag {a b : Schema D} (x : Row D a) (ms : List (Row D b × Option Bool)) :
    Bag D (a ++ b) :=
  match ms.filter (·.2 == some true) with
  | [] => {Row.append x (Row.nulls b)}
  | hits => (hits.map fun m => Row.append x m.1 : List _)

private theorem rowContrib_eq {a b : Schema D} (x : Row D a) (rs : List (Row D b))
    (ts : List (Option Bool)) (h : ts.length = rs.length) :
    rowContrib x rs (ts.map (· == some true)) = leftRowBag x (rs.zip ts) := by
  simp only [rowContrib, leftRowBag, filterMap_zip_map, any_zip_map rs ts h]
  generalize rs.zip ts = ms
  cases hf : ms.filter (·.2 == some true) with
  | nil =>
    have hany : ms.any (·.2 == some true) = false := by
      rw [List.any_eq_false]
      intro m hm hmt
      have : m ∈ ms.filter (·.2 == some true) := List.mem_filter.mpr ⟨hm, hmt⟩
      rw [hf] at this
      cases this
    simp only [List.map_nil, hany, Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, zero_add]
  | cons m hits =>
    have hany : ms.any (·.2 == some true) = true := by
      rw [List.any_eq_true]
      have : m ∈ ms.filter (·.2 == some true) := by rw [hf]; exact List.mem_cons_self
      exact ⟨m, (List.mem_filter.mp this).1, (List.mem_filter.mp this).2⟩
    simp only [hany, ↓reduceIte, add_zero]

private theorem map_leftState_eq_join {a b : Schema D} (rs : List (Row D b))
    (F : Row D a → Outcomes (List Bool)) :
    ∀ ls : List (Row D a), (evalListMap ls F).map (fun grid => (leftState rs ls grid).1) =
      (evalListMap ls fun x => (F x).map (rowContrib x rs)).map
        fun (l : List (Bag D (a ++ b))) => Multiset.join (l : Multiset (Bag D (a ++ b)))
  | [] => by simp only [evalListMap, Outcomes.map_pure]; rfl
  | x :: ls => by
    have ih := map_leftState_eq_join rs F ls
    have hcons : (evalListMap (x :: ls) F).map (fun grid => (leftState rs (x :: ls) grid).1) =
        Outcomes.both (F x) ((evalListMap ls F).map fun grid => (leftState rs ls grid).1)
          fun row m => Outcomes.pure (rowContrib x rs row + m) := by
      simp only [evalListMap, Outcomes.map_both, Outcomes.map_pure, Outcomes.both_map_right]
      rfl
    rw [hcons, ih]
    simp only [evalListMap, Outcomes.map_both, Outcomes.map_pure, Outcomes.both_map_left,
      Outcomes.both_map_right, ← Multiset.cons_coe, Multiset.join_cons]

/-- A `LEFT` join over a right bag evaluated once (`evalOuterJoin false`) is the
per-left-row reading of a `left` join (`evalPerLeftRow`). -/
theorem evalOuterJoin_false_eq {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalOuterJoin false bl br p = evalPerLeftRow .left bl (fun _ => Outcomes.pure br) p := by
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  change evalOuterJoin false (ls : Bag D a) (rs : Bag D b) p =
    evalPerLeftRow .left (ls : Bag D a) (fun _ => Outcomes.pure (rs : Bag D b)) p
  rw [evalOuterJoin_ofList, evalPerLeftRow_eq, evalBagMap_ofList]
  have hgrid : (evalPairMatrix ls rs p).map
        (fun grid => (outerJoinRows false ls rs grid : Bag D (a ++ b))) =
      (evalPairMatrix ls rs p).map fun grid => (leftState rs ls grid).1 := by
    refine Outcomes.map_congr_mem fun grid hg => ?_
    rw [outerJoinRows_eq_finishLeftState false rs ls grid (length_of_ok_mem_evalListMap hg)]
    simp only [finishLeftState, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [hgrid, evalPairMatrix, map_leftState_eq_join, Outcomes.map_map]
  congr 2; funext x
  have hk : ∀ ms : List (Row D b × Option Bool),
      (DepKind.joinRows .left x ms).map Multiset.ofList = .ok (leftRowBag x ms) := fun ms => by
    simp only [DepKind.joinRows, leftRowBag]
    generalize ms.filter (·.2 == some true) = hits
    cases hits <;> rfl
  rw [perLeftRow_pure_eq .left rs p x (leftRowBag x) hk, ← map_evalListMap,
    Outcomes.map_map]
  exact Outcomes.map_congr_mem fun ts hts =>
    rowContrib_eq x rs ts (length_of_ok_mem_evalListMap hts)

end Sqlemma
