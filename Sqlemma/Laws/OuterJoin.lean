module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.OuterJoin

/-!
# Outer join simplification laws and rule soundness

Proves the outer-join narrowing laws under a null-rejecting filter (`SPEC.md`
§6.5, §8.1, §12) and the soundness of `Rewrite/OuterJoin.lean`:

* `left_join_to_inner` / `left_join_to_inner_equiv`:
  `σ[e](l ⟕[c] r) → σ[e](l ⋈[c] r)` when `e` rejects `NULL` on some right
  column (`Col.inr cb`). `Equiv` when `e` is `ErrorFree`, `RefinesRemoveErr`
  otherwise.
* `full_join_to_left` / `full_join_to_left_equiv`:
  `σ[e](l ⟗[c] r) → σ[e](l ⟕[c] r)` when `e` rejects `NULL` on some left
  column (`Col.inl ca`). `Equiv` when `e` is `ErrorFree`, `RefinesRemoveErr`
  otherwise.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Helpers -/

/-- `Cols.anyP f cs = true` yields a column in `cs` satisfying `f`. -/
private theorem exists_of_cols_anyP {s : Schema D} {f : {t : D.Ty} → Col s t → Bool} :
    {ks : Schema D} → {cs : Cols s ks} → cs.anyP f = true →
    ∃ (t : D.Ty) (c : Col s t), f c = true
  | _, .nil, h => by cases h
  | _, .cons c cs, h => by
    simp only [Cols.anyP, Bool.or_eq_true] at h
    rcases h with hc | hrest
    · exact ⟨_, c, hc⟩
    · exact exists_of_cols_anyP hrest

/-- Column `Col.inr cb` of `Row.append x (Row.nulls b)` is `none`. -/
private theorem row_get_append_nulls_inr {a b : Schema D} (x : Row D a) {t : D.Ty}
    (cb : Col b t) :
    (Row.append x (Row.nulls b)).get (Col.inr cb) = none := by
  rw [Row.get_append_inr, Row.get_nulls]

/-- Column `Col.inl ca` of `Row.append (Row.nulls a) y` is `none`. -/
private theorem row_get_append_nulls_inl {a b : Schema D} (y : Row D b) {t : D.Ty}
    (ca : Col a t) :
    (Row.append (Row.nulls a) y).get (Col.inl ca) = none := by
  rw [Row.get_append_inl, Row.get_nulls]

/-- If predicate `p` never returns `.ok (some true)` on any element of `b`, then
any successful outcome of `evalBagFilter b p` is the empty bag `0`. -/
private theorem ok_eq_zero_of_evalBagFilter_rejects {α : Type} {b out : Multiset α}
    {p : α → Outcomes (Option Bool)}
    (hrej : ∀ x ∈ b, .ok (some true) ∉ p x)
    (hout : .ok out ∈ evalBagFilter b p) : out = 0 := by
  obtain ⟨_, _, hpos, _⟩ := ok_mem_evalBagFilter_iff.mp hout
  exact Multiset.eq_zero_iff_forall_notMem.mpr fun x hx =>
    hrej x (mem_of_ok_mem_evalBagFilter hout x hx).1 (hpos x hx)

/-- If predicate `p` is total, cannot fail or diverge on `b`, and never returns
`.ok (some true)` on `b`, then `evalBagFilter b p = Outcomes.pure 0`. -/
private theorem evalBagFilter_eq_pure_zero {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p x).Nonempty)
    (hef : ∀ x ∈ b, .err ∉ p x)
    (hnd : ∀ x, .diverge ∉ p x)
    (hrej : ∀ x ∈ b, .ok (some true) ∉ p x) :
    evalBagFilter b p = Outcomes.pure 0 := by
  have hnoerr : .err ∉ evalBagFilter b p := by
    intro herr
    obtain ⟨x, hx, hxe⟩ := (error_mem_evalBagFilter_iff hne).mp herr
    exact hef x hx hxe
  have hnodiv : .diverge ∉ evalBagFilter b p := diverge_not_mem_evalBagFilter hnd
  obtain ⟨r, hr⟩ := evalBagFilter_nonempty b hne
  ext o
  simp only [Outcomes.pure, Set.mem_singleton_iff]
  constructor
  · intro ho
    cases o with
    | err => exact absurd ho hnoerr
    | diverge => exact absurd ho hnodiv
    | ok out => exact congrArg Outcome.ok (ok_eq_zero_of_evalBagFilter_rejects hrej ho)
  · rintro rfl
    cases r with
    | err => exact absurd hr hnoerr
    | diverge => exact absurd hr hnodiv
    | ok out =>
      rw [ok_eq_zero_of_evalBagFilter_rejects hrej hr] at hr
      exact hr

/-- Adding a bag `pad` on which `pe` terminates and never returns `some true` to
`evalBagFilter` is unchanged when `pe` is error-free on `pad`, and satisfies
`RefinesRemoveErr` unconditionally. -/
private theorem evalBagFilter_add_reject {α : Type} (main pad : Multiset α)
    {pe : α → Outcomes (Option Bool)}
    (hne : ∀ x, (pe x).Nonempty)
    (hnd : ∀ x, .diverge ∉ pe x)
    (hrej : ∀ x ∈ pad, .ok (some true) ∉ pe x) :
    Outcomes.Rel .refinesRemoveErr (evalBagFilter (main + pad) pe) (evalBagFilter main pe) ∧
    ((∀ x ∈ pad, .err ∉ pe x) → evalBagFilter (main + pad) pe = evalBagFilter main pe) := by
  have hadd := evalBagFilter_add main pad hne
  constructor
  · intro hnoerr r hr
    rw [hadd] at hnoerr ⊢
    have hpad_noerr : .err ∉ evalBagFilter pad pe := fun herr =>
      hnoerr (Outcomes.error_mem_both_right (evalBagFilter_nonempty main hne) herr)
    have hpad_pure : evalBagFilter pad pe = Outcomes.pure 0 := by
      have hef : ∀ x ∈ pad, .err ∉ pe x := fun x hx hxe =>
        hpad_noerr ((error_mem_evalBagFilter_iff hne).mpr ⟨x, hx, hxe⟩)
      exact evalBagFilter_eq_pure_zero hne hef hnd hrej
    rw [hpad_pure, Outcomes.both_pure_right]
    simp only [add_zero, Outcomes.bind_pure_self]
    exact hr
  · intro hef
    rw [hadd, evalBagFilter_eq_pure_zero hne hef hnd hrej, Outcomes.both_pure_right]
    simp only [add_zero, Outcomes.bind_pure_self]

/-- Matched rows of one left row `x` against `rs` and its Boolean match row. -/
private def rowMatches {a b : Schema D} (x : Row D a) (rs : List (Row D b))
    (row : List Bool) : List (Row D (a ++ b)) :=
  (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none

/-- Matched pairs of `outerJoinRows`, without `NULL`-padded rows. -/
private def allMatched {a b : Schema D} (ls : List (Row D a)) (rs : List (Row D b))
    (grid : List (List Bool)) : List (Row D (a ++ b)) :=
  (ls.zip grid).flatMap fun (x, row) => rowMatches x rs row

/-- Unmatched left rows padded with `Row.nulls b`. -/
private def leftPadded {a : Schema D} (b : Schema D) (ls : List (Row D a))
    (grid : List (List Bool)) : List (Row D (a ++ b)) :=
  (ls.zip grid).filterMap fun (x, row) =>
    if row.any id then none else some (Row.append x (Row.nulls b))

/-- Unmatched right rows padded with `Row.nulls a`. -/
private def rightPadded (a : Schema D) {b : Schema D} (rs : List (Row D b))
    (grid : List (List Bool)) : List (Row D (a ++ b)) :=
  let matchedR := grid.foldl (List.zipWith (· || ·)) (rs.map fun _ => false)
  (rs.zip matchedR).filterMap fun (y, m) =>
    if m then none else some (Row.append (Row.nulls a) y)

/-- `outerJoinRows false` splits into matched pairs plus left-padded rows. -/
private theorem outerJoinRows_left_split {a b : Schema D} (ls : List (Row D a))
    (rs : List (Row D b)) (grid : List (List Bool)) :
    (outerJoinRows false ls rs grid : Bag D (a ++ b)) =
      (allMatched ls rs grid : Bag D (a ++ b)) + (leftPadded b ls grid : Bag D (a ++ b)) := by
  simp only [outerJoinRows, allMatched, rowMatches, leftPadded, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, Multiset.coe_add]

/-- `outerJoinRows true` splits into `outerJoinRows false` plus right-padded rows. -/
private theorem outerJoinRows_full_split {a b : Schema D} (ls : List (Row D a))
    (rs : List (Row D b)) (grid : List (List Bool)) :
    (outerJoinRows true ls rs grid : Bag D (a ++ b)) =
      (outerJoinRows false ls rs grid : Bag D (a ++ b)) + (rightPadded a rs grid : Bag D (a ++ b)) := by
  simp only [outerJoinRows, rightPadded, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    Multiset.coe_add]

/-- Every row of `leftPadded` has `Row.nulls b` on the right. -/
private theorem mem_leftPadded {a b : Schema D} {ls : List (Row D a)} {grid : List (List Bool)}
    {r : Row D (a ++ b)} (hr : r ∈ (leftPadded b ls grid : Bag D (a ++ b))) :
    ∃ x : Row D a, r = Row.append x (Row.nulls b) := by
  have hm := Multiset.mem_coe.mp hr
  simp only [leftPadded, List.mem_filterMap] at hm
  obtain ⟨⟨x, row⟩, _, hsome⟩ := hm
  cases h : row.any id with
  | true => rw [h] at hsome; cases hsome
  | false => rw [h] at hsome; cases hsome; exact ⟨x, rfl⟩

/-- Every row of `rightPadded` has `Row.nulls a` on the left. -/
private theorem mem_rightPadded {a b : Schema D} {rs : List (Row D b)} {grid : List (List Bool)}
    {r : Row D (a ++ b)} (hr : r ∈ (rightPadded a rs grid : Bag D (a ++ b))) :
    ∃ y : Row D b, r = Row.append (Row.nulls a) y := by
  have hm := Multiset.mem_coe.mp hr
  simp only [rightPadded, List.mem_filterMap] at hm
  obtain ⟨⟨y, m⟩, _, hsome⟩ := hm
  cases m with
  | true => cases hsome
  | false => cases hsome; exact ⟨y, rfl⟩

/-- For a single left row `x`, evaluating the match vector over `rs` and keeping
matching pairs equals `evalBagFilter` over `rs.map (Row.append x)`. -/
private theorem evalListMap_rowMatches {a b : Schema D} (x : Row D a)
    (pc : Row D (a ++ b) → Outcomes (Option Bool)) :
    ∀ rs : List (Row D b),
      (evalListMap rs fun y => (pc (Row.append x y)).map (· == some true)).map
        (fun row => (rowMatches x rs row : Bag D (a ++ b))) =
      evalBagFilter ((rs : Bag D b).map (Row.append x)) pc
  | [] => by
    simp only [evalListMap, Outcomes.map_pure, rowMatches, List.zip_nil_left, List.filterMap_nil,
      Multiset.coe_nil, Multiset.map_zero]
    rw [show (0 : Bag D (a ++ b)) = ([] : List (Row D (a ++ b))) from rfl, evalBagFilter_ofList]
    simp only [evalListFilter, Outcomes.map_pure, Multiset.coe_nil]
  | y :: rs => by
    have ih := evalListMap_rowMatches x pc rs
    have hcons : ((y :: rs : List (Row D b)) : Bag D b).map (Row.append x) =
        ((Row.append x y :: rs.map (Row.append x) : List (Row D (a ++ b))) : Bag D (a ++ b)) := by
      simp only [Multiset.map_coe, List.map_cons]
    rw [hcons, evalBagFilter_ofList, evalListFilter, Outcomes.map_both]
    have hstepR :
        Outcomes.both (pc (Row.append x y)) (evalListFilter (rs.map (Row.append x)) pc)
          (fun v ys => (Outcomes.pure (if v = some true then Row.append x y :: ys else ys)).map Multiset.ofList) =
        Outcomes.both (pc (Row.append x y))
          ((evalListFilter (rs.map (Row.append x)) pc).map Multiset.ofList)
          (fun v b' => Outcomes.pure (if v = some true then Row.append x y ::ₘ b' else b')) := by
      rw [Outcomes.both_map_right]
      congr 1; funext v ys
      rw [Outcomes.map_pure]
      by_cases hv : v = some true <;> simp only [hv, ↓reduceIte, Multiset.cons_coe]
    rw [hstepR, ← evalBagFilter_ofList, ← Multiset.map_coe, ← ih]
    simp only [evalListMap, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
    congr 1; funext v row
    rw [Outcomes.map_pure]
    cases v with
    | none =>
      simp only [rowMatches, List.zip_cons_cons, List.filterMap_cons, beq_iff_eq,
        reduceCtorEq, ↓reduceIte]
    | some b' =>
      cases b' <;>
        simp only [rowMatches, List.zip_cons_cons, List.filterMap_cons, beq_self_eq_true,
          beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Multiset.cons_coe]

/-- Evaluating the match matrix over `ls × rs` and taking matched pairs equals
`evalBagFilter` over the Cartesian product `(ls × rs).map Row.append`. -/
private theorem evalPairMatrix_allMatched {a b : Schema D}
    (pc : Row D (a ++ b) → Outcomes (Option Bool))
    (hpc : ∀ r, (pc r).Nonempty) (rs : List (Row D b)) :
    ∀ ls : List (Row D a),
      (evalPairMatrix ls rs fun x y => pc (Row.append x y)).map
        (fun grid => (allMatched ls rs grid : Bag D (a ++ b))) =
      evalBagFilter (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) pc
  | [] => by
    simp only [evalPairMatrix, evalListMap, Outcomes.map_pure, allMatched, List.zip_nil_left,
      List.flatMap_nil, Multiset.coe_nil]
    have h0 : ((0 : Bag D a).product (rs : Bag D b)).map (fun xy => Row.append xy.1 xy.2) = 0 := by
      simp [Multiset.product]
    rw [h0, show (0 : Bag D (a ++ b)) = ([] : List (Row D (a ++ b))) from rfl, evalBagFilter_ofList]
    simp only [evalListFilter, Outcomes.map_pure, Multiset.coe_nil]
  | x :: ls => by
    have ih := evalPairMatrix_allMatched pc hpc rs ls
    have hprod : ((((x :: ls : List (Row D a)) : Bag D a).product (rs : Bag D b)).map
        fun xy => Row.append xy.1 xy.2) =
      ((rs : Bag D b).map (Row.append x)) +
        (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) := by
      change (((x ::ₘ (ls : Bag D a)).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) = _
      have h1 : (x ::ₘ (ls : Bag D a)).product (rs : Bag D b) =
          (rs : Bag D b).map (Prod.mk x) + (ls : Bag D a).product (rs : Bag D b) := by
        simp [Multiset.product]
      rw [h1, Multiset.map_add, Multiset.map_map]
      rfl
    rw [hprod, evalBagFilter_add _ _ hpc, ← evalListMap_rowMatches x pc rs, ← ih]
    simp only [evalPairMatrix, evalListMap, Outcomes.map_both, Outcomes.both_map_left,
      Outcomes.both_map_right]
    congr 1; funext row grid
    rw [Outcomes.map_pure]
    simp only [allMatched, List.zip_cons_cons, List.flatMap_cons, Multiset.coe_add]

/-! ## Laws -/

/-- Narrowing `σ[e](l ⟕[c] r)` to `σ[e](l ⋈[c] r)` when `e` terminates and
rejects `NULL` on some right column (`Col.inr cb`) is an error-removing
refinement (`RefinesRemoveErr`): unmatched left rows padded with right `NULL`s
cannot satisfy `e`, though an erroring `e` may fail on a padded row in the
`LEFT JOIN` (`SPEC.md` §6.5). -/
theorem left_join_to_inner [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy) {t : D.Ty} (cb : Col b t)
    (hrej : e.NullRejects C (Col.inr cb)) (hterm : e.Terminates C) :
    RefinesRemoveErr C (.filter (.join .left l r c) e) (.filter (.join .inner l r c) e) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun bl br => ?_
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  let pc : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) c).map truthOf
  let pe : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) e).map truthOf
  have hpc_ne : ∀ xy, (pc xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) c
    exact ⟨v.map truthOf, v, hv, rfl⟩
  have hpe_ne : ∀ xy, (pe xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) e
    exact ⟨v.map truthOf, v, hv, rfl⟩
  change Outcomes.Rel .refinesRemoveErr
    ((evalOuterJoin false (ls : Bag D a) (rs : Bag D b) fun x y => pc (Row.append x y)).bind
      fun out => evalBagFilter out pe)
    ((evalBagFilter (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) pc).bind
      fun out => evalBagFilter out pe)
  rw [evalOuterJoin_ofList, ← evalPairMatrix_allMatched pc hpc_ne rs ls,
    Outcomes.bind_map, Outcomes.bind_map]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun grid => ?_
  rw [outerJoinRows_left_split]
  refine (evalBagFilter_add_reject (allMatched ls rs grid : Bag D (a ++ b))
    (leftPadded b ls grid : Bag D (a ++ b)) hpe_ne
    (fun row => Outcomes.diverge_not_mem_map (hterm M hM (.row row ρ)))
    fun row hrow htrue => ?_).1
  obtain ⟨x, rfl⟩ := mem_leftPadded hrow
  obtain ⟨v, hv, htv⟩ := Outcomes.ok_mem_map.mp htrue
  exact hrej M hM ρ (Row.append x (Row.nulls b)) (row_get_append_nulls_inr x cb) v hv htv.symm

/-- When `e` is also error-free and terminates, narrowing `σ[e](l ⟕[c] r)` to
`σ[e](l ⋈[c] r)` is an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem left_join_to_inner_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy) {t : D.Ty} (cb : Col b t)
    (hrej : e.NullRejects C (Col.inr cb)) (hef : e.ErrorFree C) (hterm : e.Terminates C) :
    Equiv C (.filter (.join .left l r c) e) (.filter (.join .inner l r c) e) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun bl br => ?_
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  let pc : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) c).map truthOf
  let pe : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) e).map truthOf
  have hpc_ne : ∀ xy, (pc xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) c
    exact ⟨v.map truthOf, v, hv, rfl⟩
  have hpe_ne : ∀ xy, (pe xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) e
    exact ⟨v.map truthOf, v, hv, rfl⟩
  change Outcomes.Rel .equiv
    ((evalOuterJoin false (ls : Bag D a) (rs : Bag D b) fun x y => pc (Row.append x y)).bind
      fun out => evalBagFilter out pe)
    ((evalBagFilter (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) pc).bind
      fun out => evalBagFilter out pe)
  rw [evalOuterJoin_ofList, ← evalPairMatrix_allMatched pc hpc_ne rs ls,
    Outcomes.bind_map, Outcomes.bind_map]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun grid => ?_
  rw [outerJoinRows_left_split]
  exact ((evalBagFilter_add_reject (allMatched ls rs grid : Bag D (a ++ b))
    (leftPadded b ls grid : Bag D (a ++ b)) hpe_ne
    (fun row => Outcomes.diverge_not_mem_map (hterm M hM (.row row ρ)))
    fun row hrow htrue => by
      obtain ⟨x, rfl⟩ := mem_leftPadded hrow
      obtain ⟨v, hv, htv⟩ := Outcomes.ok_mem_map.mp htrue
      exact hrej M hM ρ (Row.append x (Row.nulls b)) (row_get_append_nulls_inr x cb) v hv htv.symm
    ).2 fun row _ => Outcomes.error_not_mem_map (hef M hM (.row row ρ))).symm

/-- Narrowing `σ[e](l ⟗[c] r)` to `σ[e](l ⟕[c] r)` when `e` terminates and
rejects `NULL` on some left column (`Col.inl ca`) is an error-removing
refinement (`RefinesRemoveErr`) (`SPEC.md` §6.5). -/
theorem full_join_to_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy) {t : D.Ty} (ca : Col a t)
    (hrej : e.NullRejects C (Col.inl ca)) (hterm : e.Terminates C) :
    RefinesRemoveErr C (.filter (.join .full l r c) e) (.filter (.join .left l r c) e) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun bl br => ?_
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  let pc : Row D a → Row D b → Outcomes (Option Bool) := fun x y =>
    (evalE M (.row (Row.append x y) ρ) c).map truthOf
  let pe : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) e).map truthOf
  have hpe_ne : ∀ xy, (pe xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) e
    exact ⟨v.map truthOf, v, hv, rfl⟩
  change Outcomes.Rel .refinesRemoveErr
    ((evalOuterJoin true (ls : Bag D a) (rs : Bag D b) pc).bind fun out => evalBagFilter out pe)
    ((evalOuterJoin false (ls : Bag D a) (rs : Bag D b) pc).bind fun out => evalBagFilter out pe)
  rw [evalOuterJoin_ofList, evalOuterJoin_ofList, Outcomes.bind_map, Outcomes.bind_map]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun grid => ?_
  rw [outerJoinRows_full_split]
  refine (evalBagFilter_add_reject (outerJoinRows false ls rs grid : Bag D (a ++ b))
    (rightPadded a rs grid : Bag D (a ++ b)) hpe_ne
    (fun row => Outcomes.diverge_not_mem_map (hterm M hM (.row row ρ)))
    fun row hrow htrue => ?_).1
  obtain ⟨y, rfl⟩ := mem_rightPadded hrow
  obtain ⟨v, hv, htv⟩ := Outcomes.ok_mem_map.mp htrue
  exact hrej M hM ρ (Row.append (Row.nulls a) y) (row_get_append_nulls_inl y ca) v hv htv.symm

/-- When `e` is also error-free and terminates, narrowing `σ[e](l ⟗[c] r)` to
`σ[e](l ⟕[c] r)` is an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem full_join_to_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy) {t : D.Ty} (ca : Col a t)
    (hrej : e.NullRejects C (Col.inl ca)) (hef : e.ErrorFree C) (hterm : e.Terminates C) :
    Equiv C (.filter (.join .full l r c) e) (.filter (.join .left l r c) e) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun bl br => ?_
  refine Quotient.inductionOn₂ bl br fun ls rs => ?_
  let pc : Row D a → Row D b → Outcomes (Option Bool) := fun x y =>
    (evalE M (.row (Row.append x y) ρ) c).map truthOf
  let pe : Row D (a ++ b) → Outcomes (Option Bool) := fun xy => (evalE M (.row xy ρ) e).map truthOf
  have hpe_ne : ∀ xy, (pe xy).Nonempty := fun xy => by
    obtain ⟨v, hv⟩ := evalE_nonempty M (.row xy ρ) e
    exact ⟨v.map truthOf, v, hv, rfl⟩
  change Outcomes.Rel .equiv
    ((evalOuterJoin true (ls : Bag D a) (rs : Bag D b) pc).bind fun out => evalBagFilter out pe)
    ((evalOuterJoin false (ls : Bag D a) (rs : Bag D b) pc).bind fun out => evalBagFilter out pe)
  rw [evalOuterJoin_ofList, evalOuterJoin_ofList, Outcomes.bind_map, Outcomes.bind_map]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun grid => ?_
  rw [outerJoinRows_full_split]
  exact ((evalBagFilter_add_reject (outerJoinRows false ls rs grid : Bag D (a ++ b))
    (rightPadded a rs grid : Bag D (a ++ b)) hpe_ne
    (fun row => Outcomes.diverge_not_mem_map (hterm M hM (.row row ρ)))
    fun row hrow htrue => by
      obtain ⟨y, rfl⟩ := mem_rightPadded hrow
      obtain ⟨v, hv, htv⟩ := Outcomes.ok_mem_map.mp htrue
      exact hrej M hM ρ (Row.append (Row.nulls a) y) (row_get_append_nulls_inl y ca) v hv htv.symm
    ).2 fun row _ => Outcomes.error_not_mem_map (hef M hM (.row row ρ))).symm

/-! ## Rule soundness -/

/-- Soundness of `leftJoinToInner`. -/
theorem leftJoinToInner_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : leftJoinToInner p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | left =>
        simp only [leftJoinToInner] at h
        split at h
        · rename_i hrej
          obtain ⟨_, cb, hcb⟩ := exists_of_cols_anyP hrej
          split at h
          · rename_i hef; cases h
            exact left_join_to_inner_equiv l r c e cb (Expr.nullRejects_sound hcb)
              (Expr.errorFree_sound hef) (Expr.terminates_sound (e.errorFree_terminates hef))
          · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            exact left_join_to_inner l r c e cb (Expr.nullRejects_sound hcb)
              (Expr.terminates_sound ht)
        · cases h
      | inner | full | semi | anti | antiNA | mark | mark2 | single => cases h
    | scan _ | values _ | filter _ _ | project _ _ | distinct _ | setOp _ _ _ _
      | limit _ _ _ _ | aggregate _ _ _ | window _ _ | depJoin _ _ _ _ | letRel _ _
      | letRec _ _ _ _ | relRef _ | opaquePlan _ _ => cases h
  | scan _ | values _ | project _ _ | distinct _ | join _ _ _ _ | setOp _ _ _ _
    | limit _ _ _ _ | aggregate _ _ _ | window _ _ | depJoin _ _ _ _ | letRel _ _
    | letRec _ _ _ _ | relRef _ | opaquePlan _ _ => cases h

/-- Soundness of `fullJoinToLeft`. -/
theorem fullJoinToLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : fullJoinToLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | join k l r c =>
      cases k with
      | full =>
        simp only [fullJoinToLeft] at h
        split at h
        · rename_i hrej
          obtain ⟨_, ca, hca⟩ := exists_of_cols_anyP hrej
          split at h
          · rename_i hef; cases h
            exact full_join_to_left_equiv l r c e ca (Expr.nullRejects_sound hca)
              (Expr.errorFree_sound hef) (Expr.terminates_sound (e.errorFree_terminates hef))
          · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            exact full_join_to_left l r c e ca (Expr.nullRejects_sound hca)
              (Expr.terminates_sound ht)
        · cases h
      | inner | left | semi | anti | antiNA | mark | mark2 | single => cases h
    | scan _ | values _ | filter _ _ | project _ _ | distinct _ | setOp _ _ _ _
      | limit _ _ _ _ | aggregate _ _ _ | window _ _ | depJoin _ _ _ _ | letRel _ _
      | letRec _ _ _ _ | relRef _ | opaquePlan _ _ => cases h
  | scan _ | values _ | project _ _ | distinct _ | join _ _ _ _ | setOp _ _ _ _
    | limit _ _ _ _ | aggregate _ _ _ | window _ _ | depJoin _ _ _ _ | letRel _ _
    | letRec _ _ _ _ | relRef _ | opaquePlan _ _ => cases h

/-- Concrete example (M7.1): `LEFT JOIN` reduces to `INNER JOIN` at `Equiv` under
a filter applying a strict, error-free opaque UDF to a right-side column. -/
example [LawfulDialect D] (t : D.Ty) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let op : OpaqueOp D [t] D.boolTy :=
      { name := "strict_udf", errorFree := true, strict := true, deterministic := true }
    let e : Expr D [.row (l.schema ++ r.schema)] D.boolTy :=
      .opaqueOp op (.cons (.var (.here (Col.inr Col.here))) .nil)
    Equiv (Γ := []) []
      (.filter (.join .left (.scan l) (.scan r) (.lit (some (D.ofBool true)))) e)
      (.filter (.join .inner (.scan l) (.scan r) (.lit (some (D.ofBool true)))) e) :=
  left_join_to_inner_equiv _ _ _ _ .here (Expr.nullRejects_sound rfl) (Expr.errorFree_sound rfl)
    (Expr.terminates_sound rfl)

end Sqlemma
