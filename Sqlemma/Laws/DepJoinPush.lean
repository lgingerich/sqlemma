module

public import Sqlemma.Laws.DepJoin
public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.DepJoinPush

/-!
# Pushing dependent joins down: laws

Soundness of the rules of `Rewrite/DepJoinPush.lean` (`SPEC.md` §6.5, §8.2 item 2,
§12 M3.4). Every law here is read one left row at a time (`perLeftRow_eq_bag`):
the right side's bag, each right row paired with the truth value of the
condition, handed to `DepKind.joinBag`.

* A right row whose condition is `FALSE` changes no kind's output
  (`DepKind.joinBag_filter_ne_false`). So a right row a filter drops and a right
  row kept with a `FALSE` condition are the same to every kind, which is
  `depJoin_filter`.
* Every kind's output over right rows mapped through a column selection is its
  output over the original right rows, mapped through `DepKind.keepCols`
  (`DepKind.joinBag_map_select`), which is `depJoin_project_cols`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

private theorem Outcomes.map_nonempty {α β : Type} {o : Outcomes α} (f : α → β)
    (h : o.Nonempty) : (o.map f).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.map f, r, hr, rfl⟩

/-! ## A `FALSE` pair is no pair -/

private theorem foldr_kleeneOr_filter (ms : List (Option Bool)) :
    (ms.filter fun t => decide (t ≠ some false)).foldr kleeneOr (some false) =
      ms.foldr kleeneOr (some false) := by
  induction ms with
  | nil => rfl
  | cons t ms ih =>
    rw [List.filter_cons]
    rcases t with _ | _ | _
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
        List.foldr_cons, ih]
    · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.foldr_cons, ih]
      generalize List.foldr kleeneOr (some false) ms = u
      rcases u with _ | _ | _ <;> rfl
    · simp only [ne_eq, Option.some.injEq, Bool.true_eq_false, not_false_eq_true, decide_true,
        ↓reduceIte, List.foldr_cons, ih]

/-- A right row whose condition is `FALSE` changes no kind's output for a left
row: `joinRows` reads which pairs are `TRUE` and, for `antiNA` and `mark`,
whether the others are all `FALSE`, and a `FALSE` pair is neither. -/
theorem DepKind.joinBag_filter_ne_false {a b : Schema D} (k : DepKind) (x : Row D a)
    (mb : Multiset (Row D b × Option Bool)) :
    k.joinBag x (mb.filter fun m => m.2 ≠ some false) = k.joinBag x mb := by
  refine Quotient.inductionOn mb fun ms => ?_
  change k.joinBag x (Multiset.filter _ (↑ms : Multiset (Row D b × Option Bool))) =
    k.joinBag x (↑ms : Multiset (Row D b × Option Bool))
  rw [Multiset.filter_coe]
  change Outcomes.ofExcept _ = Outcomes.ofExcept _
  have htrue : (fun m : Row D b × Option Bool => (m.2 == some true) && decide (m.2 ≠ some false)) =
      fun m => m.2 == some true := by
    funext m; rcases m with ⟨_, _ | _ | _⟩ <;> rfl
  have hany : (fun m : Row D b × Option Bool => decide (m.2 ≠ some false) && (m.2 == some true)) =
      fun m => m.2 == some true := by
    funext m; rcases m with ⟨_, _ | _ | _⟩ <;> rfl
  have hall : (fun m : Row D b × Option Bool => !decide (m.2 ≠ some false) || (m.2 == some false)) =
      fun m => m.2 == some false := by
    funext m; rcases m with ⟨_, _ | _ | _⟩ <;> rfl
  cases k with
  | inner | left | single => simp only [DepKind.joinRows, List.filter_filter, htrue]
  | semi | anti | mark2 => simp only [DepKind.joinRows, List.any_filter, hany]
  | antiNA => simp only [DepKind.joinRows, List.all_filter, hall]
  | mark =>
    have hmap : (ms.filter fun m => decide (m.2 ≠ some false)).map (·.2) =
        (ms.map (·.2)).filter fun t => decide (t ≠ some false) := by
      rw [List.filter_map]; rfl
    simp only [DepKind.joinRows, Quant.truth, hmap, foldr_kleeneOr_filter]

/-- Reading a bag of per-row bags of pairs through `joinBag` is reading it with
the `FALSE` pairs of every per-row bag dropped. -/
private theorem join_bind_joinBag_filter {a b : Schema D} (k : DepKind) (x : Row D a)
    (o : Outcomes (Multiset (Multiset (Row D b × Option Bool)))) :
    (o.map Multiset.join).bind (k.joinBag x) =
      ((o.map (Multiset.map fun m => m.filter fun p => p.2 ≠ some false)).map
        Multiset.join).bind (k.joinBag x) := by
  rw [Outcomes.bind_map, Outcomes.map_map, Outcomes.bind_map]
  congr 1; funext ms
  simp only [Function.comp_apply, ← Multiset.filter_join, DepKind.joinBag_filter_ne_false]

/-- One left row's output over a filtered right bag is its output over the whole
bag, with the condition of each right row read as `CASE WHEN e THEN c ELSE FALSE
END`: `E` is the filter's predicate and `P` the condition. Requires that `E`
and `P` never mix divergence with error. -/
theorem evalBagFilter_bind_joinBag {a b : Schema D} (k : DepKind) (x : Row D a) (br : Bag D b)
    (E P : Row D b → Outcomes (Option Bool)) (hE : ∀ y, (E y).Nonempty)
    (hP : ∀ y, (P y).Nonempty) (hcond : (∃ y, .diverge ∈ E y) → ∀ y, .err ∉ P y)
    (hcond₂ : (∃ y, .err ∈ E y) → ∀ y, .diverge ∉ P y) :
    (evalBagFilter br E).bind (fun br' =>
        (evalBagMap br' fun y => (P y).map (y, ·)).bind (k.joinBag x)) =
      (evalBagMap br fun y =>
        ((E y).bind fun t => if t = some true then P y else Outcomes.pure (some false)).map
          (y, ·)).bind (k.joinBag x) := by
  have hg : ∀ y, ((P y).map (y, ·)).Nonempty := fun y => Outcomes.map_nonempty _ (hP y)
  have hF : ∀ y, ((E y).map fun t => if t = some true then ({y} : Multiset (Row D b)) else 0).Nonempty :=
    fun y => Outcomes.map_nonempty _ (hE y)
  have hL : (evalBagFilter br E).bind (fun br' =>
        (evalBagMap br' fun y => (P y).map (y, ·)).bind (k.joinBag x)) =
      ((evalBagMap br fun y =>
        ((E y).map fun t => if t = some true then ({y} : Multiset (Row D b)) else 0).bind
          fun m => evalBagMap m fun y => (P y).map (y, ·)).map Multiset.join).bind
        (k.joinBag x) := by
    rw [evalBagFilter_eq_join, Outcomes.bind_map, Outcomes.bind_map,
      ← evalBagMap_bind _ hF (fun m => evalBagMap_nonempty m hg)
        (fun ⟨y, hy⟩ m => error_not_mem_evalBagMap fun y' =>
          Outcomes.error_not_mem_map (hcond ⟨y, by
            obtain ⟨r, hr, hrm⟩ := hy; cases r <;> cases hrm; exact hr⟩ y'))
        (fun ⟨y, hy⟩ m => diverge_not_mem_evalBagMap fun y' =>
          Outcomes.diverge_not_mem_map (hcond₂ ⟨y, by
            obtain ⟨r, hr, hrm⟩ := hy; cases r <;> cases hrm; exact hr⟩ y')),
      Outcomes.bind_assoc]
    congr 1; funext ms
    rw [evalBagMap_join _ hg, Outcomes.bind_map]
  have hR : (evalBagMap br fun y =>
        ((E y).bind fun t => if t = some true then P y else Outcomes.pure (some false)).map
          (y, ·)) =
      (evalBagMap br fun y =>
        (((E y).bind fun t => if t = some true then P y else Outcomes.pure (some false)).map
          (y, ·)).map fun m => ({m} : Multiset (Row D b × Option Bool))).map Multiset.join := by
    rw [← map_evalBagMap, Outcomes.map_map]
    refine (Outcomes.map_id _).symm.trans ?_
    congr 1; funext m
    simp only [Function.comp_apply, Multiset.join, Multiset.sum_map_singleton, id]
  have hpt : ∀ y,
      (((E y).map fun t => if t = some true then ({y} : Multiset (Row D b)) else 0).bind
          fun m => evalBagMap m fun y => (P y).map (y, ·)).map
        (fun m => m.filter fun p => p.2 ≠ some false) =
      ((((E y).bind fun t => if t = some true then P y else Outcomes.pure (some false)).map
          (y, ·)).map fun m => ({m} : Multiset (Row D b × Option Bool))).map
        (fun m => m.filter fun p => p.2 ≠ some false) := by
    intro y
    rw [Outcomes.bind_map, Outcomes.map_bind, Outcomes.map_map, Outcomes.map_map,
      Outcomes.map_bind]
    congr 1; funext t
    by_cases ht : t = some true
    · simp only [ht, ↓reduceIte, evalBagMap_single, Outcomes.map_map]
      rfl
    · simp only [ht, ↓reduceIte, evalBagMap_zero, Outcomes.map_pure, Multiset.filter_zero,
        Function.comp_apply, Multiset.filter_singleton, ne_eq, not_true_eq_false,
        Multiset.empty_eq_zero]
  rw [hL, hR]
  conv_lhs => rw [join_bind_joinBag_filter]
  conv_rhs => rw [join_bind_joinBag_filter]
  simp only [map_evalBagMap, hpt]

/-! ## A filter on the right side -/

/-- The truth value of `CASE WHEN e THEN c ELSE FALSE END` over a joined row is
`e`'s over the two row frames, then `c`'s where `e` is `TRUE` and `FALSE`
elsewhere. -/
private theorem evalE_ite_falseLit [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (x : Row D a) (y : Row D b)
    (e : Expr D (.row b :: .row a :: Γ) D.boolTy) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    (evalE M (.row (Row.append x y) ρ) (.ite (e.rename Ren.merge) c .falseLit)).map truthOf =
      ((evalE M (.row y (.row x ρ)) e).map truthOf).bind fun t =>
        if t = some true then (evalE M (.row (Row.append x y) ρ) c).map truthOf
        else Outcomes.pure (some false) := by
  rw [evalE, evalE_merge, Outcomes.map_bind, Outcomes.bind_map]
  congr 1; funext v
  by_cases hv : truthOf v = some true
  · simp only [hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte, Expr.falseLit, evalE, Outcomes.map_pure, truthOf_ofBool]

/-- A filter at the top of a dependent join's right side is a `CASE` in its
condition: `l ⋈dep[c] σ[e](r)` equals `l ⋈dep[CASE WHEN e THEN c ELSE FALSE END] r`,
for every kind, when `e` and `c` cannot mix divergence with error. -/
theorem depJoin_filter [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (e : Expr D (.row b :: .row a :: Γ) D.boolTy) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcond : Expr.Terminates C e ∨ Expr.ErrorFree C c)
    (hcond₂ : Expr.ErrorFree C e ∨ Expr.Terminates C c) :
    Equiv C (.depJoin k l (.filter r e) c)
      (.depJoin k l r (.ite (e.rename Ren.merge) c .falseLit)) := by
  intro M hM ρ
  change eval M ρ (.depJoin k l r _) = eval M ρ (.depJoin k l (.filter r e) c)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq]
  congr 2; funext x
  rw [perLeftRow_eq_bag, perLeftRow_eq_bag, Outcomes.bind_assoc]
  congr 1; funext br
  rw [evalBagFilter_bind_joinBag k x br _ _ (fun y => evalE_map_truthOf_nonempty M _ e)
    (fun y => evalE_map_truthOf_nonempty M _ c)
    (fun ⟨y, hy⟩ y' => by
      rcases hcond with ht | hef
      · exact absurd hy (Outcomes.diverge_not_mem_map (ht M hM (.row y (.row x ρ))))
      · exact Outcomes.error_not_mem_map (hef M hM (.row (Row.append x y') ρ)))
    (fun ⟨y, hy⟩ y' => by
      rcases hcond₂ with hef | ht
      · exact absurd hy (Outcomes.error_not_mem_map (hef M hM (.row y (.row x ρ))))
      · exact Outcomes.diverge_not_mem_map (ht M hM (.row (Row.append x y') ρ)))]
  simp only [evalE_ite_falseLit]

/-- `depJoinFilter` is sound: `Equiv` (`depJoin_filter`). -/
theorem depJoinFilter_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinFilter p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases r with
    | filter r e =>
      simp only [depJoinFilter] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        exact depJoin_filter C k l r e c
          (hc.1.imp Expr.terminates_sound Expr.errorFree_sound)
          (hc.2.imp Expr.errorFree_sound Expr.terminates_sound)
      · cases h
    | _ => cases h
  | _ => cases h

/-! ## A column projection on the right side -/

/-- A row of `a ++ b` read through `Col.selectRight cols` is the left row with the
selected right row. -/
theorem Row.get_selectRight {a b b' : Schema D} (cols : Cols b b') (x : Row D a) (y : Row D b)
    {t : D.Ty} (c : Col (a ++ b') t) :
    (Row.append x y).get (Col.selectRight cols c) = (Row.append x (y.select cols)).get c := by
  cases hs : Col.split c with
  | inl ca =>
    simp only [Col.selectRight, hs]
    rw [← Col.eq_inl_of_split c hs, Row.get_append_inl, Row.get_append_inl]
  | inr cb =>
    simp only [Col.selectRight, hs]
    rw [← Col.eq_inr_of_split c hs, Row.get_append_inr, Row.get_append_inr, Row.get_select]

/-- A condition read through `Expr.selectRight cols` over `x ++ y` is the
condition over `x` and the selected right row. -/
theorem evalE_selectRight (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {a b b' : Schema D}
    (cols : Cols b b') (x : Row D a) (y : Row D b) (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    evalE M (.row (Row.append x y) ρ) (c.selectRight cols) =
      evalE M (.row (Row.append x (y.select cols)) ρ) c :=
  evalE_rename M (RenAgrees.mapHead (Col.selectRight cols) ρ (Row.get_selectRight cols x y)) c

/-- Selecting columns of a row of `NULL`s gives `NULL`s. -/
theorem Row.select_nulls {s : Schema D} : {ts : Schema D} → (cs : Cols s ts) →
    (Row.nulls s).select cs = Row.nulls ts
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Row.select, Row.get_nulls, Row.select_nulls cs, Row.nulls]

/-- Selecting the left row and some right columns of `x ++ y`. -/
theorem Row.select_keepRight {a b b' : Schema D} (cols : Cols b b') (x : Row D a) (y : Row D b) :
    (Row.append x y).select (((Cols.id a).map Col.inl).append (cols.map Col.inr)) =
      Row.append x (y.select cols) := by
  rw [Row.select_append, Row.select_id_inl,
    Row.select_map_eq y (Row.append x y) Col.inr fun c => Row.get_append_inr x y c]

/-- Every kind's output over right rows mapped through a column selection is
its output over the original right rows, mapped through `DepKind.keepCols`: the
selected columns of the right row for `inner`, `left` and `single` (`NULL`s
select to `NULL`s), and the output unchanged for the other kinds, which read only
the truth values. -/
theorem DepKind.joinBag_map_select {a b b' : Schema D} (k : DepKind) (x : Row D a)
    (cols : Cols b b') (mb : Multiset (Row D b × Option Bool)) :
    k.joinBag x (mb.map fun m => (m.1.select cols, m.2)) =
      (k.joinBag x mb).map (Multiset.map fun z => z.select (k.keepCols cols)) := by
  refine Quotient.inductionOn mb fun ms => ?_
  change k.joinBag x (Multiset.map _ (↑ms : Multiset (Row D b × Option Bool))) =
    (k.joinBag x (↑ms : Multiset (Row D b × Option Bool))).map _
  rw [Multiset.map_coe]
  change ({_} : Outcomes _) = ({_} : Outcomes _).map _
  rw [Outcomes.map_singleton]
  congr 1
  have hf : (ms.map fun m => (m.1.select cols, m.2)).filter (fun m => m.2 == some true) =
      (ms.filter fun m => m.2 == some true).map fun m => (m.1.select cols, m.2) := by
    rw [List.filter_map]; rfl
  have hany : ((ms.map fun m => (m.1.select cols, m.2)).any fun m => m.2 == some true) =
      ms.any fun m => m.2 == some true := by
    rw [List.any_map]; rfl
  have hall : ((ms.map fun m => (m.1.select cols, m.2)).all fun m => m.2 == some false) =
      ms.all fun m => m.2 == some false := by
    rw [List.all_map]; rfl
  cases k with
  | inner =>
    simp only [DepKind.joinRows, hf, DepKind.keepCols]
    generalize ms.filter (fun m => m.2 == some true) = L
    simp [pure, Except.pure, Except.map, Outcome.ofExcept, Outcome.map, List.map_map,
      Function.comp_def, Row.select_keepRight]
  | left | single =>
    simp only [DepKind.joinRows, hf, DepKind.keepCols]
    generalize ms.filter (fun m => m.2 == some true) = L
    rcases L with _ | ⟨m, _ | ⟨m', L⟩⟩ <;>
      simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.map, Outcome.ofExcept,
        Outcome.map, List.map_map, Function.comp_def, Row.select_keepRight, Row.select_nulls]
  | semi | anti =>
    simp only [DepKind.joinRows, DepKind.keepCols, hany]
    simp [pure, Except.pure, Except.map, Outcome.ofExcept, Outcome.map, Row.select_id]
  | antiNA =>
    simp only [DepKind.joinRows, DepKind.keepCols, hall]
    simp [pure, Except.pure, Except.map, Outcome.ofExcept, Outcome.map, Row.select_id]
  | mark | mark2 =>
    simp [DepKind.joinRows, DepKind.keepCols, pure, Except.pure, Except.map, Outcome.ofExcept,
      Outcome.map, Row.select_id, List.map_map, Function.comp_def]

/-- A dependent join over `r` with its condition read through `cols`, its output
mapped through `DepKind.keepCols cols`, is the dependent join over `π[cols](r)`. -/
theorem eval_depJoin_selectRight [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : DepKind) {a b b' : Schema D} (l : Plan D Γ a)
    (r : Plan D (.row a :: Γ) b) (cols : Cols b b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    (eval M ρ (.depJoin k l r (c.selectRight cols))).map
        (Multiset.map fun z => z.select (k.keepCols cols)) =
      eval M ρ (.depJoin k l (.project r (Exprs.ofCols cols)) c) := by
  simp only [eval, evalEs_ofCols, evalBagMap_pure, Outcomes.bind_pure_comp]
  rw [Outcomes.map_bind]
  congr 1; funext bl
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq, Outcomes.map_map]
  have hjoin : ((Multiset.map fun z : Row D (k.toJoin.out D a b) => z.select (k.keepCols cols)) ∘
        Multiset.join) =
      Multiset.join ∘ Multiset.map (Multiset.map fun z : Row D (k.toJoin.out D a b) =>
        z.select (k.keepCols cols)) :=
    funext fun _ => Multiset.map_join _ _
  rw [hjoin, ← Outcomes.map_map, map_evalBagMap]
  congr 2; funext x
  rw [perLeftRow_eq_bag, perLeftRow_eq_bag, Outcomes.map_bind, Outcomes.bind_map]
  congr 1; funext br
  rw [Outcomes.map_bind, evalBagMap_map]
  simp only [← DepKind.joinBag_map_select]
  rw [← Outcomes.bind_map, map_evalBagMap]
  congr 2; funext y
  rw [Outcomes.map_map, evalE_selectRight]
  rfl

/-- A column projection at the top of a dependent join's right side moves above
the join: `l ⋈dep[c] π[cols](r)` equals `depJoinSelectRight l r cols c k`, the
dependent join of `l` with `r` on `c` read through `cols`, under a `project`
selecting the left row and the selected columns for the kinds that output the
right row. Every kind. -/
theorem depJoin_project_cols [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    (k : DepKind) {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (cols : Cols b b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    Equiv C (.depJoin k l (.project r (Exprs.ofCols cols)) c) (depJoinSelectRight l r cols c k) := by
  intro M _ ρ
  change eval M ρ (depJoinSelectRight l r cols c k) = _
  rw [← eval_depJoin_selectRight]
  have hid : ∀ s : Schema D, (Multiset.map fun z : Row D s => z.select (Cols.id s)) = id :=
    fun s => funext fun m => by simp only [Row.select_id, Multiset.map_id', id]
  cases k with
  | inner | left | single => exact eval_project_ofCols M ρ _ _
  | semi | anti | antiNA | mark | mark2 =>
    simp only [DepKind.keepCols, hid, Outcomes.map_id]
    rfl

/-- `depJoinProject` is sound: `Equiv` (`depJoin_project_cols`). -/
theorem depJoinProject_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinProject p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases r with
    | project r es =>
      simp only [depJoinProject] at h
      cases hes : es.asCols with
      | none => rw [hes] at h; cases h
      | some cols =>
        rw [hes] at h
        cases h
        rw [← Exprs.ofCols_of_asCols es hes]
        exact depJoin_project_cols C k l r cols c
    | _ => cases h
  | _ => cases h

/-! ## The domain of a dependent join -/

/-- `colsNotDistinct xs ys` over a row `w` is the grouping equality of the rows
`xs` and `ys` select from `w`. -/
theorem evalE_colsNotDistinct [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} (w : Row D s) : {ts : Schema D} → (xs ys : Cols s ts) →
    evalE M (.row w ρ) (Expr.colsNotDistinct xs ys) =
      Outcomes.pure (some (D.ofBool (Row.keyEq (w.select xs) (w.select ys))))
  | [], .nil, .nil => rfl
  | _ :: _, .cons x xs, .cons y ys => by
    simp only [Expr.colsNotDistinct, evalE, Valuation.lookup, evalE_colsNotDistinct M ρ w xs ys,
      Outcomes.both_pure_left, Outcomes.bind_pure, truthOf_ofBool, Row.select, Row.keyEq]
    generalize Row.keyEqVal _ (w.get x) (w.get y) = b₁
    generalize Row.keyEq (w.select xs) (w.select ys) = b₂
    cases b₁ <;> cases b₂ <;> rfl

private theorem joinBag_nonempty {a b : Schema D} (k : DepKind) (x : Row D a)
    (mb : Multiset (Row D b × Option Bool)) : (k.joinBag x mb).Nonempty :=
  Quotient.inductionOn mb fun _ => ⟨_, rfl⟩

private theorem perLeftRow_nonempty {a b : Schema D} (k : DepKind)
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, (right x).Nonempty) (hp : ∀ x y, (p x y).Nonempty) (x : Row D a) :
    (perLeftRow k right p x).Nonempty := by
  rw [perLeftRow_eq_bag]
  exact Outcomes.bind_nonempty (hr x) fun br =>
    Outcomes.bind_nonempty (evalBagMap_nonempty br fun y => Outcomes.map_nonempty _ (hp x y))
      (joinBag_nonempty k x)

/-- A per-left-row join fails, and only fails, when its right side fails for a
row of the left bag and neither the right side nor the join condition can
diverge. -/
private theorem evalPerLeftRow_eq_err {a b : Schema D} (k : DepKind) {bl : Bag D a}
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, (right x).Nonempty) (hp : ∀ x y, (p x y).Nonempty)
    (hr_nd : ∀ x, .diverge ∉ right x) (hp_nd : ∀ x y, .diverge ∉ p x y)
    {x : Row D a} (hx : x ∈ bl)
    (herr : right x = Outcomes.err) : evalPerLeftRow k bl right p = Outcomes.err := by
  have hnd : ∀ y, .diverge ∉ perLeftRow k right p y := fun y => by
    rw [perLeftRow_eq_bag]
    refine Outcomes.diverge_not_mem_bind (hr_nd y) fun br _ =>
      Outcomes.diverge_not_mem_bind (diverge_not_mem_evalBagMap fun z =>
        Outcomes.diverge_not_mem_map (hp_nd y z)) fun mb _ => ?_
    refine Quotient.inductionOn mb fun ms hd => ?_
    change .diverge ∈ ({Outcome.ofExcept _} : Outcomes _) at hd
    rw [Set.mem_singleton_iff] at hd
    cases h : k.joinRows y ms <;> simp only [h, Except.map, Outcome.ofExcept] at hd <;> cases hd
  rw [evalPerLeftRow_eq, evalBagMap_eq_err_of_mem (perLeftRow_nonempty k hr hp) hnd hx
    (by rw [perLeftRow_eq_bag, herr, Outcomes.bind_err]), Outcomes.map_err]

/-- An `inner` per-left-row join on `TRUE` whose right side has one successful
outcome per left row pairs each left row with each of its right rows. -/
private theorem evalPerLeftRow_inner_true {a b : Schema D} (dom : Bag D a)
    (bb : Row D a → Bag D b) {right : Row D a → Outcomes (Bag D b)}
    (hr : ∀ d ∈ dom, right d = Outcomes.pure (bb d)) :
    evalPerLeftRow .inner dom right (fun _ _ => Outcomes.pure (some true)) =
      Outcomes.pure (dom.map fun d => (bb d).map (Row.append d)).join := by
  rw [evalPerLeftRow_eq, evalBagMap_congr (f₂ := fun d => Outcomes.pure ((bb d).map (Row.append d)))
    fun d hd => ?_, evalBagMap_pure, Outcomes.map_pure]
  rw [perLeftRow_eq_bag, hr d hd, Outcomes.bind_pure]
  simp only [Outcomes.map_pure, evalBagMap_pure, Outcomes.bind_pure]
  refine Quotient.inductionOn (bb d) fun ys => ?_
  change DepKind.inner.joinBag d (Multiset.map _ (↑ys : Multiset (Row D b))) =
    Outcomes.pure (Multiset.map _ (↑ys : Multiset (Row D b)))
  rw [Multiset.map_coe, Multiset.map_coe]
  change Outcomes.ofExcept _ = _
  simp [DepKind.joinRows, Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Except.map, pure,
    Except.pure, List.filter_map, Function.comp_def, List.map_map]

/-- Under `keyIsId`, a `DISTINCT` representative of `bl` holds each row of `bl` once:
it is that row added to a bag without it. -/
private theorem domain_eq_cons [LawfulDialect D] {a : Schema D} (hkey : a.all D.keyIsId = true)
    {bl dom : Bag D a} (hdom : IsDistinctRep bl dom) {x : Row D a} (hx : x ∈ bl) :
    dom = x ::ₘ dom.erase x ∧ ∀ d ∈ dom.erase x, d ≠ x := by
  obtain ⟨d, hd, hdx⟩ := Multiset.mem_map.mp (hdom.2.2 x hx)
  cases Row.eq_of_key_eq hkey hdx
  refine ⟨(Multiset.cons_erase hd).symm, fun d' hd' hd'x => ?_⟩
  subst hd'x
  exact (Multiset.Nodup.notMem_erase (Multiset.Nodup.of_map _ hdom.2.1)) hd'

/-- The condition joining a left row `x` back to a row `d ++ y` of the domain's
dependent join: `c` over `x ++ y` when `x` is the domain row `d`, `FALSE`
otherwise. -/
private theorem evalE_domainCond [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (hkey : a.all D.keyIsId = true) (xs : List (Row D a))
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (x d : Row D a) (y : Row D b) :
    (evalE M (.row (Row.append x (Row.append d y)) (.rel xs ρ))
        (depJoinOverDomain.domainCond c)).map truthOf =
      if x = d then (evalE M (.row (Row.append x y) ρ) c).map truthOf
      else Outcomes.pure (some false) := by
  have hx : (Row.append x (Row.append d y)).select ((Cols.id a).map Col.inl) = x :=
    Row.select_id_inl _ _
  have hd : (Row.append x (Row.append d y)).select
      ((Cols.id a).map fun z => Col.inr (Col.inl z)) = d := by
    rw [Row.select_map_eq d _ (fun z => Col.inr (Col.inl z))
      (fun z => by rw [Row.get_append_inr, Row.get_append_inl]), Row.select_id]
  have hy : (Row.append d y).select (Cols.dropDomain a b) = y := by
    rw [Cols.dropDomain, Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr d y z),
      Row.select_id]
  rw [depJoinOverDomain.domainCond, evalE, evalE_colsNotDistinct, hx, hd, Outcomes.bind_pure,
    truthOf_ofBool]
  by_cases hxd : x = d
  · subst hxd
    have hkx : Row.keyEq x x = true := (Row.keyEq_iff_key_eq x x).mpr rfl
    simp only [hkx, ↓reduceIte]
    rw [evalE_selectRight, hy, evalE_rename M (RenAgrees.lift_row ⟨fun _ => rfl, fun _ => rfl⟩ _) c]
  · have hkx : Row.keyEq x d = false := by
      cases h : Row.keyEq x d
      · rfl
      · exact absurd (Row.eq_of_key_eq hkey ((Row.keyEq_iff_key_eq x d).mp h)) hxd
    simp only [hkx, hxd, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.falseLit, evalE, Outcomes.map_pure, truthOf_ofBool]

/-- Reading pairs through `joinBag` is reading them with the `FALSE` pairs dropped. -/
private theorem bind_joinBag_filter {a b : Schema D} (k : DepKind) (x : Row D a)
    (o : Outcomes (Multiset (Row D b × Option Bool))) :
    o.bind (k.joinBag x) = (o.map fun m => m.filter fun p => p.2 ≠ some false).bind (k.joinBag x) := by
  rw [Outcomes.bind_map]
  simp only [DepKind.joinBag_filter_ne_false]

/-- The pairs the domain row `d` contributes to a left row `x` it is not: each of its
right rows with the condition `FALSE`, all of them dropped. -/
private theorem domain_pairs_other [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (hkey : a.all D.keyIsId = true) (xs : List (Row D a))
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (bb : Bag D b) {x d : Row D a} (hxd : x ≠ d) :
    (evalBagMap (bb.map (Row.append d)) fun z =>
        (((evalE M (.row (Row.append x z) (.rel xs ρ)) (depJoinOverDomain.domainCond c)).map
          truthOf).map (z, ·)).map fun m => (m.1.select (Cols.dropDomain a b), m.2)).map
        (fun m => m.filter fun p => p.2 ≠ some false) =
      Outcomes.pure 0 := by
  rw [evalBagMap_map]
  simp only [evalE_domainCond M ρ hkey xs c x d, hxd, ↓reduceIte, Outcomes.map_pure,
    evalBagMap_pure]
  refine congrArg Outcomes.pure (Multiset.filter_eq_nil.mpr fun p hp => ?_)
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hp
  exact not_not.mpr rfl

/-- Summing the outcomes of a bag `x` added to `rest`, where every element of `rest`
has the one outcome `0`, is the outcome of `x`. -/
private theorem evalBagMap_cons_rest {α β : Type} {x : α} {rest : Multiset α}
    {T : α → Outcomes (Multiset β)} (h : ∀ d ∈ rest, T d = Outcomes.pure 0) :
    (evalBagMap (x ::ₘ rest) T).map Multiset.join = T x := by
  rw [evalBagMap_cons, evalBagMap_congr h, evalBagMap_pure, Outcomes.both_pure_right,
    Outcomes.bind_pure_comp, Outcomes.map_map]
  refine (Outcomes.map_congr_mem fun m _ => ?_).trans (Outcomes.map_id _)
  simp only [Function.comp_apply, Multiset.join, Multiset.map_const', Multiset.sum_cons,
    Multiset.sum_replicate, nsmul_zero, add_zero, id]

/-- One left row `x`, joined back to the domain's dependent join of the domain
`dom` (which holds `x` once) with the right rows `bb`, gives what the original
dependent join gives it, once the domain row is dropped. -/
private theorem perLeftRow_domain [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : DepKind) {a b : Schema D} (hkey : a.all D.keyIsId = true)
    (xs : List (Row D a)) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (bb : Row D a → Bag D b)
    {dom : Bag D a} {x : Row D a} (hdom : dom = x ::ₘ dom.erase x)
    (hne : ∀ d ∈ dom.erase x, d ≠ x) :
    (perLeftRow k (fun _ => Outcomes.pure (dom.map fun d => (bb d).map (Row.append d)).join)
        (fun x z => (evalE M (.row (Row.append x z) (.rel xs ρ))
          (depJoinOverDomain.domainCond c)).map truthOf) x).map
        (Multiset.map fun z => z.select (k.keepCols (Cols.dropDomain a b))) =
      perLeftRow k (fun _ => Outcomes.pure (bb x))
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) x := by
  rw [perLeftRow_eq_bag, perLeftRow_eq_bag, Outcomes.bind_pure, Outcomes.bind_pure,
    Outcomes.map_bind]
  simp only [← DepKind.joinBag_map_select]
  rw [← Outcomes.bind_map, map_evalBagMap, bind_joinBag_filter,
    bind_joinBag_filter k x (evalBagMap (bb x) _)]
  congr 1
  have hG : ∀ z : Row D (a ++ b), (((evalE M (.row (Row.append x z) (.rel xs ρ))
      (depJoinOverDomain.domainCond c)).map truthOf).map (z, ·) |>.map
        fun m => (m.1.select (Cols.dropDomain a b), m.2)).Nonempty :=
    fun z => Outcomes.map_nonempty _ (Outcomes.map_nonempty _ (evalE_map_truthOf_nonempty M _ _))
  have hjoin : (fun m : Multiset (Multiset (Row D b × Option Bool)) =>
      m.join.filter fun p => p.2 ≠ some false) =
      fun m => (m.map fun n => n.filter fun p => p.2 ≠ some false).join :=
    funext fun m => Multiset.filter_join m _
  have hcomp : (fun m : Multiset (Multiset (Row D b × Option Bool)) =>
      (m.map fun n => n.filter fun p => p.2 ≠ some false).join) =
      Multiset.join ∘ Multiset.map (fun n => n.filter fun p => p.2 ≠ some false) := rfl
  rw [evalBagMap_join _ hG, Outcomes.map_map, Function.comp_def, hjoin, hcomp, ← Outcomes.map_map,
    map_evalBagMap, evalBagMap_map, hdom,
    evalBagMap_cons_rest fun d hd => domain_pairs_other M ρ hkey xs c (bb d) (hne d hd).symm,
    evalBagMap_map]
  congr 1
  refine evalBagMap_congr fun y _ => ?_
  have hy : (Row.append x y).select (Cols.dropDomain a b) = y := by
    rw [Cols.dropDomain, Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr x y z),
      Row.select_id]
  simp only [evalE_domainCond M ρ hkey xs c x x, ↓reduceIte, Outcomes.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, hy]

/-- The body of `depJoinOverDomain`, with the left input bound to the rows `xs`, is
the original dependent join over those rows. -/
private theorem eval_domainBody [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : DepKind) {a b : Schema D} (r : Plan D (.row a :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hkey : a.all D.keyIsId = true)
    (rr : Row D a → Outcome (Bag D b)) (hrr : ∀ x, eval M (.row x ρ) r = {rr x})
    (hnd : ∀ x, rr x ≠ .diverge)
    (hcond : (∀ x, rr x ≠ .err) ∨ ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c)
    (xs : List (Row D a)) :
    eval M (.rel xs ρ) (.project (.join k.toJoin (.relRef .here) (depJoinOverDomain.domainJoin r)
        (depJoinOverDomain.domainCond c)) (Exprs.ofCols (DepKind.keepCols (Cols.dropDomain a b) k))) =
      evalPerLeftRow k (xs : Bag D a) (fun x => eval M (.row x ρ) r) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
  have hDJ : eval M (.rel xs ρ) (depJoinOverDomain.domainJoin r) =
      (distinctOutcomes (xs : Bag D a)).bind fun dom =>
        evalPerLeftRow .inner dom (fun d => {rr d}) fun _ _ => Outcomes.pure (some true) := by
    simp only [depJoinOverDomain.domainJoin, eval, Valuation.lookupRel, Outcomes.bind_pure]
    congr 1; funext dom
    congr 1
    · funext d; rw [eval_rename M (RenAgrees.lift_row ⟨fun _ => rfl, fun _ => rfl⟩ d) r, hrr]
    · funext d y; simp only [Expr.trueLit, evalE, Outcomes.map_pure, truthOf_ofBool]
  have hdne : (distinctOutcomes (xs : Bag D a)).Nonempty := by
    have h := eval_nonempty M (.rel xs ρ) (.distinct (.relRef (s := a) .here))
    simp only [eval, Valuation.lookupRel, Outcomes.bind_pure] at h
    exact h
  rw [eval_project_ofCols, eval_join_toJoin,
    show eval M (.rel xs ρ) (.relRef .here) = Outcomes.pure (xs : Bag D a) from rfl,
    Outcomes.both_pure_left, hDJ, Outcomes.bind_assoc, Outcomes.map_bind]
  by_cases herr : ∃ x ∈ (xs : Bag D a), rr x = .err
  · -- A failing right side fails both: the original at that row, the rewrite at the
    -- domain row equal to it.
    obtain ⟨x, hx, hex⟩ := herr
    have hc_nd : ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c :=
      hcond.resolve_left fun hne => hne x hex
    have hr_nd : ∀ x, .diverge ∉ eval M (.row x ρ) r := fun x hd =>
      hnd x (by rw [hrr x] at hd; exact (Set.mem_singleton_iff.mp hd).symm)
    rw [evalPerLeftRow_eq_err k (fun _ => eval_nonempty M _ r)
      (fun _ _ => evalE_map_truthOf_nonempty M _ c) hr_nd
      (fun x y => diverge_not_mem_map_truthOf (hc_nd x y)) hx (by rw [hrr, hex]; rfl)]
    refine (Outcomes.bind_congr_mem (f₂ := fun _ => Outcomes.err) fun dom hdom => ?_).trans
      (Outcomes.bind_const hdne (error_not_mem_distinctOutcomes _) (diverge_not_mem_distinctOutcomes _))
    obtain ⟨out, hrep, hout⟩ := hdom
    cases hout
    have hxo : x ∈ dom := by
      rw [(domain_eq_cons hkey hrep hx).1]; exact Multiset.mem_cons_self x _
    rw [evalPerLeftRow_eq_err .inner (fun _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
      (fun d hd => hnd d (Set.mem_singleton_iff.mp hd).symm)
      (fun _ _ => Outcomes.diverge_not_mem_pure _) hxo
      (by rw [hex]; rfl), Outcomes.bind_err, Outcomes.map_err]
  · -- Otherwise every left row has one bag of right rows, and each left row is
    -- joined back to its own domain row only (`perLeftRow_domain`).
    have hok : ∀ x ∈ (xs : Bag D a), ∃ br, rr x = .ok br := fun x hx => by
      cases h : rr x with
      | err => exact absurd ⟨x, hx, h⟩ herr
      | diverge => exact absurd h (hnd x)
      | ok br => exact ⟨br, rfl⟩
    let bb : Row D a → Bag D b := fun x => match rr x with
      | .ok br => br
      | .err => 0
      | .diverge => 0
    have hbb : ∀ x ∈ (xs : Bag D a), rr x = .ok (bb x) := fun x hx => by
      obtain ⟨br, hbr⟩ := hok x hx
      simp only [bb, hbr]
    refine (Outcomes.bind_congr_mem (f₂ := fun _ => _) fun dom hdom => ?_).trans
      (Outcomes.bind_const hdne (error_not_mem_distinctOutcomes _) (diverge_not_mem_distinctOutcomes _))
    obtain ⟨out, hrep, hout⟩ := hdom
    cases hout
    rw [evalPerLeftRow_inner_true dom bb fun d hd => by rw [hbb d (hrep.1 d hd)]; rfl,
      Outcomes.bind_pure, evalPerLeftRow_eq, evalPerLeftRow_eq, Outcomes.map_map]
    have hjoin : ((Multiset.map fun z : Row D (k.toJoin.out D a (a ++ b)) =>
          z.select (k.keepCols (Cols.dropDomain a b))) ∘ Multiset.join) =
        Multiset.join ∘ Multiset.map (Multiset.map fun z : Row D (k.toJoin.out D a (a ++ b)) =>
          z.select (k.keepCols (Cols.dropDomain a b))) :=
      funext fun _ => Multiset.map_join _ _
    rw [hjoin, ← Outcomes.map_map, map_evalBagMap]
    congr 1
    refine evalBagMap_congr fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := domain_eq_cons hkey hrep hx
    rw [perLeftRow_domain M ρ k hkey xs c bb h₁ h₂]
    simp only [perLeftRow, hrr, hbb x hx]
    rfl

/-- A dependent join of any kind is the dependent join over its domain, joined
back: `l ⋈dep[c] r` equals `depJoinOverDomain k l r c`, which binds `l` with
`letRel`, evaluates `r` once per distinct row `d` of `l` (`δ(L) ⋈dep[TRUE] r`), and
joins each left row `x` to the rows `d ++ y` with `x IS NOT DISTINCT FROM d` on
`CASE WHEN x IS NOT DISTINCT FROM d THEN c(x, y) ELSE FALSE END`, dropping `d`.
Needs `keyIsId` on every column of `l` (so the domain row grouping-equal to `x` is
`x`; counterexample with `0.0` and `-0.0` in `Tests/DepJoinPush.lean`), `r`
deterministic, and `r` terminating. -/
theorem depJoin_domain [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hkey : a.all D.keyIsId = true)
    (hdet : Plan.Deterministic C r) (ht : Plan.Terminates C r)
    (hcond : Plan.ErrorFree C r ∨ Expr.Terminates C c) :
    Equiv C (.depJoin k l r c) (depJoinOverDomain k l r c) := by
  intro M hM ρ
  obtain ⟨rr, hrr⟩ : ∃ rr : Row D a → Outcome (Bag D b), ∀ x, eval M (.row x ρ) r = {rr x} :=
    Classical.axiomOfChoice fun x =>
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M _ r) (hdet M hM _)
  have hnd : ∀ x, rr x ≠ .diverge := fun x hd =>
    ht M hM (.row x ρ) (by rw [hrr x, hd]; rfl)
  have hcond' : (∀ x, rr x ≠ .err) ∨ ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c :=
    hcond.imp
      (fun hef x he => hef M hM (.row x ρ) (by rw [hrr x, he]; rfl))
      (fun hct x y => hct M hM (.row (Row.append x y) ρ))
  show ((eval M ρ l).bind fun bl => overLists bl fun xs => eval M (.rel xs ρ) _) =
    (eval M ρ l).bind fun bl => evalPerLeftRow k bl _ _
  congr 1; funext bl
  simp only [eval_domainBody M ρ k r c hkey rr hrr hnd hcond']
  exact overLists_eq bl fun b => evalPerLeftRow k b (fun x => eval M (.row x ρ) r) fun x y =>
    (evalE M (.row (Row.append x y) ρ) c).map truthOf

/-- `Cols.findCol?` is a right inverse of `Cols.get`. -/
theorem Cols.get_of_findCol? {a : Schema D} :
    {d : Schema D} → (cols : Cols a d) → {t : D.Ty} → (c : Col a t) → {c' : Col d t} →
    cols.findCol? c = some c' → cols.get c' = c
  | [], .nil, _, _, _, h => by cases h
  | u :: _, .cons col cols, t, c, c', h => by
    simp only [Cols.findCol?] at h
    split at h
    · rename_i hty; subst hty
      split at h
      · rename_i hsame
        cases Option.some.inj h
        exact Col.eq_of_sameAs col c hsame
      · obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
        exact Cols.get_of_findCol? cols c hd'
    · obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
      exact Cols.get_of_findCol? cols c hd'

private theorem pren_findCol?_rightInv {Γ : Ctx D} {a d : Schema D} (domCols : Cols a d) :
    (PRen.mapHead (Γ := Γ) (Cols.findCol? domCols)).RightInv
      (Ren.mapHead (Γ := Γ) (Cols.get domCols)) where
  var x y hx := by
    cases x with
    | here c =>
      simp only [PRen.mapHead, Option.map_eq_some_iff] at hx
      obtain ⟨c', hc', rfl⟩ := hx
      exact congrArg Var.here (Cols.get_of_findCol? domCols c hc')
    | there w =>
      simp only [PRen.mapHead, Option.some.injEq] at hx
      subst hx; rfl
  rel r q hr := by
    cases r with
    | there w =>
      simp only [PRen.mapHead, Option.some.injEq] at hr
      subst hr; rfl

private theorem evalE_domainCondProj [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a d b : Schema D} (domCols : Cols a d) (hkey : d.all D.keyIsId = true)
    (xs : List (Row D a)) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (x : Row D a) (dv : Row D d) (y : Row D b) :
    (evalE M (.row (Row.append x (Row.append dv y)) (.rel xs ρ))
        (depJoinOverDomainProj.domainCondProj domCols c)).map truthOf =
      if x.select domCols = dv then (evalE M (.row (Row.append x y) ρ) c).map truthOf
      else Outcomes.pure (some false) := by
  have hx : (Row.append x (Row.append dv y)).select (domCols.map Col.inl) = x.select domCols :=
    Row.select_map_eq x (Row.append x (Row.append dv y)) Col.inl
      (fun z => Row.get_append_inl x (Row.append dv y) z) domCols
  have hd : (Row.append x (Row.append dv y)).select
      ((Cols.id d).map fun z => Col.inr (Col.inl z)) = dv := by
    rw [Row.select_map_eq dv _ (fun z => Col.inr (Col.inl z))
      (fun z => by rw [Row.get_append_inr, Row.get_append_inl]), Row.select_id]
  have hy : (Row.append dv y).select (Cols.dropDomain d b) = y := by
    rw [Cols.dropDomain, Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr dv y z),
      Row.select_id]
  rw [depJoinOverDomainProj.domainCondProj, evalE, evalE_colsNotDistinct, hx, hd,
    Outcomes.bind_pure, truthOf_ofBool]
  by_cases hxd : x.select domCols = dv
  · rw [hxd]
    have hkx : Row.keyEq dv dv = true := (Row.keyEq_iff_key_eq dv dv).mpr rfl
    simp only [hkx, ↓reduceIte]
    rw [evalE_selectRight, hy, evalE_rename M (RenAgrees.lift_row ⟨fun _ => rfl, fun _ => rfl⟩ _) c]
  · have hkx : Row.keyEq (x.select domCols) dv = false := by
      cases h : Row.keyEq (x.select domCols) dv
      · rfl
      · exact absurd (Row.eq_of_key_eq hkey ((Row.keyEq_iff_key_eq _ _).mp h)) hxd
    simp only [hkx, hxd, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    rw [Expr.falseLit, evalE, Outcomes.map_pure, truthOf_ofBool]

private theorem domain_pairs_otherProj [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a d b : Schema D} (domCols : Cols a d) (hkey : d.all D.keyIsId = true)
    (xs : List (Row D a)) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (bb : Bag D b)
    {x : Row D a} {dv : Row D d} (hxd : x.select domCols ≠ dv) :
    (evalBagMap (bb.map (Row.append dv)) fun z =>
        (((evalE M (.row (Row.append x z) (.rel xs ρ))
            (depJoinOverDomainProj.domainCondProj domCols c)).map
          truthOf).map (z, ·)).map fun m => (m.1.select (Cols.dropDomain d b), m.2)).map
        (fun m => m.filter fun p => p.2 ≠ some false) =
      Outcomes.pure 0 := by
  rw [evalBagMap_map]
  simp only [evalE_domainCondProj M ρ domCols hkey xs c x dv, hxd, ↓reduceIte, Outcomes.map_pure,
    evalBagMap_pure]
  refine congrArg Outcomes.pure (Multiset.filter_eq_nil.mpr fun p hp => ?_)
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hp
  exact not_not.mpr rfl

private theorem perLeftRow_domainProj [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : DepKind) {a d b : Schema D} (domCols : Cols a d)
    (hkey : d.all D.keyIsId = true) (xs : List (Row D a))
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (bb : Row D d → Bag D b)
    {dom : Bag D d} {x : Row D a}
    (hdom : dom = x.select domCols ::ₘ dom.erase (x.select domCols))
    (hne : ∀ dv ∈ dom.erase (x.select domCols), dv ≠ x.select domCols) :
    (perLeftRow k (fun _ => Outcomes.pure (dom.map fun dv => (bb dv).map (Row.append dv)).join)
        (fun x z => (evalE M (.row (Row.append x z) (.rel xs ρ))
          (depJoinOverDomainProj.domainCondProj domCols c)).map truthOf) x).map
        (Multiset.map fun z => z.select (k.keepCols (Cols.dropDomain d b))) =
      perLeftRow k (fun _ => Outcomes.pure (bb (x.select domCols)))
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) x := by
  rw [perLeftRow_eq_bag, perLeftRow_eq_bag, Outcomes.bind_pure, Outcomes.bind_pure,
    Outcomes.map_bind]
  simp only [← DepKind.joinBag_map_select]
  rw [← Outcomes.bind_map, map_evalBagMap, bind_joinBag_filter,
    bind_joinBag_filter k x (evalBagMap (bb (x.select domCols)) _)]
  congr 1
  have hG : ∀ z : Row D (d ++ b), (((evalE M (.row (Row.append x z) (.rel xs ρ))
      (depJoinOverDomainProj.domainCondProj domCols c)).map truthOf).map (z, ·) |>.map
        fun m => (m.1.select (Cols.dropDomain d b), m.2)).Nonempty :=
    fun z => Outcomes.map_nonempty _ (Outcomes.map_nonempty _ (evalE_map_truthOf_nonempty M _ _))
  have hjoin : (fun m : Multiset (Multiset (Row D b × Option Bool)) =>
      m.join.filter fun p => p.2 ≠ some false) =
      fun m => (m.map fun n => n.filter fun p => p.2 ≠ some false).join :=
    funext fun m => Multiset.filter_join m _
  have hcomp : (fun m : Multiset (Multiset (Row D b × Option Bool)) =>
      (m.map fun n => n.filter fun p => p.2 ≠ some false).join) =
      Multiset.join ∘ Multiset.map (fun n => n.filter fun p => p.2 ≠ some false) := rfl
  rw [evalBagMap_join _ hG, Outcomes.map_map, Function.comp_def, hjoin, hcomp, ← Outcomes.map_map,
    map_evalBagMap, evalBagMap_map, hdom,
    evalBagMap_cons_rest fun dv hdv => domain_pairs_otherProj M ρ domCols hkey xs c (bb dv) (hne dv hdv).symm,
    evalBagMap_map]
  congr 1
  refine evalBagMap_congr fun y _ => ?_
  have hy : (Row.append (x.select domCols) y).select (Cols.dropDomain d b) = y := by
    rw [Cols.dropDomain, Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr _ y z),
      Row.select_id]
  simp only [evalE_domainCondProj M ρ domCols hkey xs c x (x.select domCols), ↓reduceIte,
    Outcomes.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, hy]

private theorem eval_domainBodyProj [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (k : DepKind) {a d b : Schema D} (domCols : Cols a d)
    (r' : Plan D (.row d :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hkey : d.all D.keyIsId = true)
    (rr : Row D d → Outcome (Bag D b)) (hrr : ∀ dv, eval M (.row dv ρ) r' = {rr dv})
    (hnd : ∀ dv, rr dv ≠ .diverge)
    (hcond : (∀ dv, rr dv ≠ .err) ∨ ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c)
    (xs : List (Row D a)) :
    eval M (.rel xs ρ) (.project (.join k.toJoin (.relRef .here)
        (depJoinOverDomainProj.domainJoinProj domCols r')
        (depJoinOverDomainProj.domainCondProj domCols c))
      (Exprs.ofCols (DepKind.keepCols (Cols.dropDomain d b) k))) =
      evalPerLeftRow k (xs : Bag D a) (fun x => eval M (.row (x.select domCols) ρ) r') fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
  let projBag : Bag D d := (xs : Bag D a).map (·.select domCols)
  have hDist : eval M (.rel xs ρ) (.distinct (.project (.relRef (s := a) .here) (Exprs.ofCols domCols))) =
      distinctOutcomes projBag := by
    change (eval M (.rel xs ρ) (.project (.relRef (s := a) .here) (Exprs.ofCols domCols))).bind
      distinctOutcomes = distinctOutcomes projBag
    rw [eval_project_ofCols]
    simp only [eval, Valuation.lookupRel, Outcomes.map_pure, Outcomes.bind_pure, projBag]
  have hDJ : eval M (.rel xs ρ) (depJoinOverDomainProj.domainJoinProj domCols r') =
      (distinctOutcomes projBag).bind fun dom =>
        evalPerLeftRow .inner dom (fun dv => {rr dv}) fun _ _ => Outcomes.pure (some true) := by
    change (eval M (.rel xs ρ) (.distinct (.project (.relRef (s := a) .here) (Exprs.ofCols domCols)))).bind
      (fun dom => evalPerLeftRow .inner dom _ _) = _
    rw [hDist]
    congr 1; funext dom
    congr 1
    · funext dv; rw [eval_rename M (RenAgrees.lift_row ⟨fun _ => rfl, fun _ => rfl⟩ dv) r', hrr]
    · funext dv y; simp only [Expr.trueLit, evalE, Outcomes.map_pure, truthOf_ofBool]
  have hdne : (distinctOutcomes projBag).Nonempty := by
    rw [← hDist]
    exact eval_nonempty M (.rel xs ρ) (.distinct (.project (.relRef (s := a) .here) (Exprs.ofCols domCols)))
  rw [eval_project_ofCols, eval_join_toJoin,
    show eval M (.rel xs ρ) (.relRef .here) = Outcomes.pure (xs : Bag D a) from rfl,
    Outcomes.both_pure_left, hDJ, Outcomes.bind_assoc, Outcomes.map_bind]
  by_cases herr : ∃ x ∈ (xs : Bag D a), rr (x.select domCols) = .err
  · obtain ⟨x, hx, hex⟩ := herr
    have hc_nd : ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c :=
      hcond.resolve_left fun hne => hne (x.select domCols) hex
    have hr_nd : ∀ x : Row D a, .diverge ∉ eval M (.row (x.select domCols) ρ) r' := fun x hd =>
      hnd (x.select domCols) (by rw [hrr] at hd; exact (Set.mem_singleton_iff.mp hd).symm)
    rw [evalPerLeftRow_eq_err k (fun _ => eval_nonempty M _ r')
      (fun _ _ => evalE_map_truthOf_nonempty M _ c) hr_nd
      (fun x y => diverge_not_mem_map_truthOf (hc_nd x y)) hx (by rw [hrr, hex]; rfl)]
    refine (Outcomes.bind_congr_mem (f₂ := fun _ => Outcomes.err) fun dom hdom => ?_).trans
      (Outcomes.bind_const hdne (error_not_mem_distinctOutcomes _) (diverge_not_mem_distinctOutcomes _))
    obtain ⟨out, hrep, hout⟩ := hdom
    cases hout
    have hxd : x.select domCols ∈ projBag := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
    have hxo : x.select domCols ∈ dom := by
      rw [(domain_eq_cons hkey hrep hxd).1]; exact Multiset.mem_cons_self _ _
    rw [evalPerLeftRow_eq_err .inner (fun _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
      (fun dv hd => hnd dv (Set.mem_singleton_iff.mp hd).symm)
      (fun _ _ => Outcomes.diverge_not_mem_pure _) hxo
      (by rw [hex]; rfl), Outcomes.bind_err, Outcomes.map_err]
  · have hok : ∀ dv ∈ projBag, ∃ br, rr dv = .ok br := fun dv hdv => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hdv
      cases h : rr (x.select domCols) with
      | err => exact absurd ⟨x, hx, h⟩ herr
      | diverge => exact absurd h (hnd _)
      | ok br => exact ⟨br, rfl⟩
    let bb : Row D d → Bag D b := fun dv => match rr dv with
      | .ok br => br
      | .err => 0
      | .diverge => 0
    have hbb : ∀ dv ∈ projBag, rr dv = .ok (bb dv) := fun dv hdv => by
      obtain ⟨br, hbr⟩ := hok dv hdv
      simp only [bb, hbr]
    refine (Outcomes.bind_congr_mem (f₂ := fun _ => _) fun dom hdom => ?_).trans
      (Outcomes.bind_const hdne (error_not_mem_distinctOutcomes _) (diverge_not_mem_distinctOutcomes _))
    obtain ⟨out, hrep, hout⟩ := hdom
    cases hout
    rw [evalPerLeftRow_inner_true dom bb fun dv hdv => by rw [hbb dv (hrep.1 dv hdv)]; rfl,
      Outcomes.bind_pure, evalPerLeftRow_eq, evalPerLeftRow_eq, Outcomes.map_map]
    have hjoin : ((Multiset.map fun z : Row D (k.toJoin.out D a (d ++ b)) =>
          z.select (k.keepCols (Cols.dropDomain d b))) ∘ Multiset.join) =
        Multiset.join ∘ Multiset.map (Multiset.map fun z : Row D (k.toJoin.out D a (d ++ b)) =>
          z.select (k.keepCols (Cols.dropDomain d b))) :=
      funext fun _ => Multiset.map_join _ _
    rw [hjoin, ← Outcomes.map_map, map_evalBagMap]
    congr 1
    refine evalBagMap_congr fun x hx => ?_
    have hxd : x.select domCols ∈ projBag := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := domain_eq_cons hkey hrep hxd
    rw [perLeftRow_domainProj M ρ k domCols hkey xs c bb h₁ h₂]
    simp only [perLeftRow, hrr, hbb (x.select domCols) hxd]
    rfl

/-- Projected-domain form of `depJoin_domain`: when `r` reads only the columns
`domCols : Cols a d` of `l` (`r = r'.rename (Ren.mapHead domCols.get)`), `l ⋈dep[c] r`
equals `depJoinOverDomainProj k l domCols r' c`, requiring `keyIsId` only on `d`
rather than all of `a`. -/
theorem depJoin_domain_proj [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a d b : Schema D} (l : Plan D Γ a) (domCols : Cols a d) (r' : Plan D (.row d :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hkey : d.all D.keyIsId = true)
    (hdet : Plan.Deterministic C r') (ht : Plan.Terminates C r')
    (hcond : Plan.ErrorFree C r' ∨ Expr.Terminates C c) :
    Equiv C (.depJoin k l (r'.rename (Ren.mapHead domCols.get)) c)
      (depJoinOverDomainProj k l domCols r' c) := by
  intro M hM ρ
  obtain ⟨rr, hrr⟩ : ∃ rr : Row D d → Outcome (Bag D b), ∀ dv, eval M (.row dv ρ) r' = {rr dv} :=
    Classical.axiomOfChoice fun dv =>
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M _ r') (hdet M hM _)
  have hnd : ∀ dv, rr dv ≠ .diverge := fun dv hd =>
    ht M hM (.row dv ρ) (by rw [hrr dv, hd]; rfl)
  have hcond' : (∀ dv, rr dv ≠ .err) ∨ ∀ x y, .diverge ∉ evalE M (.row (Row.append x y) ρ) c :=
    hcond.imp
      (fun hef dv he => hef M hM (.row dv ρ) (by rw [hrr dv, he]; rfl))
      (fun hct x y => hct M hM (.row (Row.append x y) ρ))
  have hren : ∀ x : Row D a,
      eval M (.row x ρ) (r'.rename (Ren.mapHead domCols.get)) =
        eval M (.row (x.select domCols) ρ) r' := fun x =>
    eval_rename M (RenAgrees.mapHead domCols.get ρ fun col => (Row.get_select x domCols col).symm) r'
  show ((eval M ρ l).bind fun bl => overLists bl fun xs => eval M (.rel xs ρ) _) =
    (eval M ρ l).bind fun bl => evalPerLeftRow k bl _ _
  congr 1; funext bl
  simp only [eval_domainBodyProj M ρ k domCols r' c hkey rr hrr hnd hcond']
  rw [show (fun x => eval M (.row x ρ) (r'.rename (Ren.mapHead domCols.get))) =
      (fun x => eval M (.row (x.select domCols) ρ) r') from funext hren]
  exact overLists_eq bl fun b => evalPerLeftRow k b (fun x => eval M (.row (x.select domCols) ρ) r')
    fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf

/-- `depJoinDomain C` is sound: `Equiv` (`depJoin_domain` and `depJoin_domain_proj`). -/
theorem depJoinDomain_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinDomain C p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    simp only [depJoinDomain] at h
    split at h
    · split at h
      · split at h
        · rename_i _ _ r' hren
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            have hreq : r'.rename (Ren.mapHead _) = r :=
              Plan.rename_renameOpt (pren_findCol?_rightInv _) r hren
            have hgoal := depJoin_domain_proj C k l
              ((Cols.id _).filterByIdx (fun x => (Plan.usedColsAt 0 r).contains x)).2
              r' c hc.1.1 (Plan.deterministic_sound hc.1.2)
              (Plan.terminates_sound (r'.deterministic_terminates hc.1.2))
              (hc.2.imp Plan.errorFree_sound Expr.terminates_sound)
            rw [hreq] at hgoal
            exact hgoal
          · cases h
        · split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            exact depJoin_domain C k l r c hc.1.1 (Plan.deterministic_sound hc.1.2)
              (Plan.terminates_sound (r.deterministic_terminates hc.1.2))
              (hc.2.imp Plan.errorFree_sound Expr.terminates_sound)
          · cases h
      · split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          exact depJoin_domain C k l r c hc.1.1 (Plan.deterministic_sound hc.1.2)
            (Plan.terminates_sound (r.deterministic_terminates hc.1.2))
            (hc.2.imp Plan.errorFree_sound Expr.terminates_sound)
        · cases h
    · cases h
  | _ => cases h

end Sqlemma

namespace Sqlemma
variable {D : Dialect}

/-! ## Non-vacuity examples -/

/-- `depJoin_filter` on `EXISTS (SELECT * FROM t₂ WHERE e)`, `e` reading the outer
row, as the `semi` dependent join it becomes. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (e : Expr D [.row t₂.schema, .row t₁.schema] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .semi (.scan t₁) (.filter (.scan t₂) e) (.lit (some (D.ofBool true))))
      (.depJoin .semi (.scan t₁) (.scan t₂)
        (.ite (e.rename Ren.merge) (.lit (some (D.ofBool true))) .falseLit)) :=
  depJoin_filter [] .semi (.scan t₁) (.scan t₂) e _ (Or.inr (Expr.errorFree_sound rfl))
    (Or.inr (Expr.terminates_sound rfl))

/-- `depJoin_project_cols` on a `left` dependent join with a right side
projected to its first column. -/
example [LawfulDialect D] (t₁ : Table D) (u v : D.Ty)
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) []
      (.depJoin .left (.scan t₁) (.project (.scan ⟨"t₂", [u, v]⟩) (Exprs.ofCols (.cons .here .nil)))
        c)
      (depJoinSelectRight (.scan t₁) (.scan ⟨"t₂", [u, v]⟩) (.cons .here .nil) c .left) :=
  depJoin_project_cols [] .left (.scan t₁) _ _ c

/-- `depJoin_domain` on base tables, `keyIsId` holding on the left table's columns. -/
example [LawfulDialect D] (t₁ t₂ : Table D) (hkey : t₁.schema.all D.keyIsId = true)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .left (.scan t₁) (.scan t₂) c)
      (depJoinOverDomain .left (.scan t₁) (.scan t₂) c) :=
  depJoin_domain [] .left (.scan t₁) (.scan t₂) c hkey (Plan.deterministic_sound rfl)
    (Plan.terminates_sound rfl) (Or.inl (Plan.errorFree_sound rfl))

/-- `depJoin_domain_proj` on a two-column left table where only the first column
has `keyIsId`, and the right side reads only that first column. -/
example [LawfulDialect D] (u v : D.Ty) (hu : D.keyIsId u = true) (t₂ : Table D)
    (r' : Plan D [.row [u]] t₂.schema) (hrdet : r'.deterministic = true)
    (href : r'.errorFree = true)
    (c : Expr D [.row ([u, v] ++ t₂.schema)] D.boolTy) :
    Equiv (Γ := []) []
      (.depJoin .left (.scan ⟨"t₁", [u, v]⟩)
        (r'.rename (Ren.mapHead (Cols.get (.cons .here .nil)))) c)
      (depJoinOverDomainProj .left (.scan ⟨"t₁", [u, v]⟩) (.cons .here .nil) r' c) :=
  depJoin_domain_proj [] .left (.scan ⟨"t₁", [u, v]⟩) (.cons .here .nil) r' c
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, hu])
    (Plan.deterministic_sound hrdet)
    (Plan.terminates_sound (r'.deterministic_terminates hrdet))
    (Or.inl (Plan.errorFree_sound href))

end Sqlemma
