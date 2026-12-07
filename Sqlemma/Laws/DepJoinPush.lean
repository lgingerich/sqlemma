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
END`: `E` is the filter's predicate and `P` the condition. -/
theorem evalBagFilter_bind_joinBag {a b : Schema D} (k : DepKind) (x : Row D a) (br : Bag D b)
    (E P : Row D b → Outcomes (Option Bool)) (hE : ∀ y, (E y).Nonempty)
    (hP : ∀ y, (P y).Nonempty) :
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
      ← evalBagMap_bind _ hF fun m => evalBagMap_nonempty m hg, Outcomes.bind_assoc]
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
for every kind. The `CASE` evaluates `c` only on the right rows `e` keeps, as the
filter does, and gives the others `FALSE`, which no kind tells from a missing
row. -/
theorem depJoin_filter [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (e : Expr D (.row b :: .row a :: Γ) D.boolTy) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C (.depJoin k l (.filter r e) c)
      (.depJoin k l r (.ite (e.rename Ren.merge) c .falseLit)) := by
  intro M _ ρ
  change eval M ρ (.depJoin k l r _) = eval M ρ (.depJoin k l (.filter r e) c)
  simp only [eval]
  congr 1; funext bl
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq]
  congr 2; funext x
  rw [perLeftRow_eq_bag, perLeftRow_eq_bag, Outcomes.bind_assoc]
  congr 1; funext br
  rw [evalBagFilter_bind_joinBag k x br _ _ (fun y => evalE_map_truthOf_nonempty M _ e)
    (fun y => evalE_map_truthOf_nonempty M _ c)]
  simp only [evalE_ite_falseLit]

/-- `depJoinFilter` is sound: `Equiv` (`depJoin_filter`). -/
theorem depJoinFilter_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinFilter p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases r with
    | filter r e =>
      simp only [depJoinFilter, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact depJoin_filter C k l r e c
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
    simp [pure, Except.pure, Except.map, List.map_map, Function.comp_def, Row.select_keepRight]
  | left | single =>
    simp only [DepKind.joinRows, hf, DepKind.keepCols]
    generalize ms.filter (fun m => m.2 == some true) = L
    rcases L with _ | ⟨m, _ | ⟨m', L⟩⟩ <;>
      simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.map, List.map_map,
        Function.comp_def, Row.select_keepRight, Row.select_nulls]
  | semi | anti =>
    simp only [DepKind.joinRows, DepKind.keepCols, hany]
    simp [pure, Except.pure, Except.map, Row.select_id]
  | antiNA =>
    simp only [DepKind.joinRows, DepKind.keepCols, hall]
    simp [pure, Except.pure, Except.map, Row.select_id]
  | mark | mark2 =>
    simp [DepKind.joinRows, DepKind.keepCols, pure, Except.pure, Except.map, Row.select_id,
      List.map_map, Function.comp_def]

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

/-! ## Non-vacuity examples -/

/-- `depJoin_filter` on `EXISTS (SELECT * FROM t₂ WHERE e)`, `e` reading the outer
row, as the `semi` dependent join it becomes. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (e : Expr D [.row t₂.schema, .row t₁.schema] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .semi (.scan t₁) (.filter (.scan t₂) e) (.lit (some (D.ofBool true))))
      (.depJoin .semi (.scan t₁) (.scan t₂)
        (.ite (e.rename Ren.merge) (.lit (some (D.ofBool true))) .falseLit)) :=
  depJoin_filter [] .semi (.scan t₁) (.scan t₂) e _

/-- `depJoin_project_cols` on a `left` dependent join with a right side
projected to its first column. -/
example [LawfulDialect D] (t₁ : Table D) (u v : D.Ty)
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) []
      (.depJoin .left (.scan t₁) (.project (.scan ⟨"t₂", [u, v]⟩) (Exprs.ofCols (.cons .here .nil)))
        c)
      (depJoinSelectRight (.scan t₁) (.scan ⟨"t₂", [u, v]⟩) (.cons .here .nil) c .left) :=
  depJoin_project_cols [] .left (.scan t₁) _ _ c

end Sqlemma
