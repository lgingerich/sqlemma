module

public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.DepJoinSetOp
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Join

/-!
# An `inner` dependent join through a computing projection, a join and `VALUES`: laws

Soundness of `depJoinProjectExprs`, `depJoinJoin` and `depJoinValues`
(`Rewrite/DepJoinPush.lean`; `SPEC.md` §6.5, §8.2 item 2, §12 M3.4).

* An `inner` dependent join's condition is a filter above the same join on `TRUE`
  (`depJoin_inner_filter`): both evaluate the condition on every joined row and
  keep the rows where it is `TRUE`. Each law below is stated on `TRUE` and lifted
  to any condition through it.
* On `TRUE`, the dependent join of `l` with `π[es](r)` is the projection of the
  dependent join of `l` with `r` to `l`'s columns and `es`
  (`depJoin_project_exprs_true`): each left row's right rows are computed on the
  same pairs either way.
* On `TRUE`, the dependent join of `l` with a one-row `VALUES (es)` is the
  projection of `l` to its columns and `es` (`depJoin_values_true`).
* On `TRUE`, the dependent join of `l` with `r₁ ⋈[e] r₂`, where `r₂` does not read
  the left row, is the join of `l ⋈dep[TRUE] r₁` with `r₂`, its columns put back in
  order. Per choice of `r₂`'s bag the two agree (`join_pure_eq`); the join makes
  one such choice for every left row, where the dependent join makes one per left
  row, so the law is `Refines` (`depJoin_join_true`), and `Equiv` when `r₂` is
  deterministic (`depJoin_join_true_equiv`). Either needs `r₂` error-free: the
  dependent join does not evaluate `r₂` over an empty left input, the join does
  (counterexample in `Tests/DepJoinPush.lean`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

private theorem map_ne {α β : Type} {o : Outcomes α} (f : α → β) (h : o.Nonempty) :
    (o.map f).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.map f, r, hr, rfl⟩

/-! ## The condition as a filter -/

/-- `p.filterUnlessTrue c` is `σ[c](p)`: by definition, or, when `c` is the literal
`TRUE`, by `filter_true`. -/
theorem filter_filterUnlessTrue [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (c : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter p c) (p.filterUnlessTrue c) := by
  unfold Plan.filterUnlessTrue
  split
  · rename_i h
    rw [Expr.eq_lit_of_boolLit? h]
    exact filter_true p
  · exact Rel.refl _ C _

/-- A per-left-row bag operation `Φ` that sums over a sum of bags can be applied to
each left row's part of a per-left-row sum. -/
private theorem bind_join_evalBagMap {α β γ : Type} (bl : Multiset α)
    {F : α → Outcomes (Multiset β)} (hF : ∀ x, (F x).Nonempty)
    {Φ : Multiset β → Outcomes (Multiset γ)} (hΦ : ∀ B, (Φ B).Nonempty)
    (hadd : ∀ Bs : Multiset (Multiset β), Φ Bs.join = (evalBagMap Bs Φ).map Multiset.join) :
    ((evalBagMap bl F).map Multiset.join).bind Φ =
      (evalBagMap bl fun x => (F x).bind Φ).map Multiset.join := by
  rw [Outcomes.bind_map]
  simp only [hadd]
  rw [← Outcomes.map_bind, evalBagMap_bind bl hF hΦ]

/-- A sum of bags is the bind of the bag of them by the identity. -/
private theorem join_eq_bind {β : Type} (Bs : Multiset (Multiset β)) : Bs.join = Bs.bind id := by
  rw [Multiset.bind, Multiset.map_id]

/-- One left row's outcomes, for any right side: its outcomes for each bag of its
right side. -/
private theorem perLeftRow_eq_bind {a b : Schema D} (k : DepKind)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    (x : Row D a) :
    perLeftRow k right p x = (right x).bind fun br => perLeftRow k (fun _ => Outcomes.pure br) p x := by
  simp only [perLeftRow, Outcomes.bind_pure]

/-- An `inner` dependent join is the filter of the same join on `TRUE` by its
condition: `l ⋈dep[c] r` equals `σ[c](l ⋈dep[TRUE] r)`. Both evaluate `c` on every
left row joined with every row of its right side, and keep the rows where it is
`TRUE`. -/
theorem depJoin_inner_filter [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C (.depJoin .inner l r c) (.filter (.depJoin .inner l r .trueLit) c) := by
  intro M _ ρ
  have hQ : ∀ z, ((evalE M (.row z ρ) c).map truthOf).Nonempty :=
    fun z => evalE_map_truthOf_nonempty M _ c
  show (eval M ρ (.depJoin .inner l r .trueLit)).bind
      (fun b => evalBagFilter b fun z => (evalE M (.row z ρ) c).map truthOf) =
    (eval M ρ l).bind fun bl => evalPerLeftRow .inner bl (fun x => eval M (.row x ρ) r) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf
  rw [eval_depJoin_inner_true, Outcomes.bind_assoc]
  congr 1; funext bl
  rw [bind_join_evalBagMap bl (fun x => map_ne _ (eval_nonempty M _ r))
    (fun B => evalBagFilter_nonempty B hQ) fun Bs => by
      rw [join_eq_bind, evalBagFilter_bind Bs id hQ]; rfl, evalPerLeftRow_eq]
  congr 2; funext x
  rw [perLeftRow_eq_bind, Outcomes.bind_map]
  congr 1; funext br
  exact (perLeftRow_inner br (fun z => (evalE M (.row z ρ) c).map truthOf) x).symm

/-- An `inner` dependent join's law on `TRUE`, `l ⋈dep[TRUE] r` into `q`, lifted to
any condition `c`: `l ⋈dep[c] r` into `q.filterUnlessTrue c`. -/
private theorem depJoin_inner_of_true [LawfulDialect D] {g : Guarantee} (C : List (Constraint D))
    {Γ : Ctx D} {a b : Schema D} {l : Plan D Γ a} {r : Plan D (.row a :: Γ) b}
    {q : Plan D Γ (a ++ b)} (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (h : Rel g C (.depJoin .inner l r .trueLit) q) :
    Rel g C (.depJoin .inner l r c) (q.filterUnlessTrue c) :=
  Rel.trans (Rel.of_equiv g (depJoin_inner_filter C l r c))
    (Rel.trans (filter_congr h (Expr.Rel.refl g C c))
      (Rel.of_equiv g (filter_filterUnlessTrue C q c)))

/-! ## A computing projection on the right side -/

/-- A `project` over a per-left-row sum maps each left row's part. -/
private theorem bind_join_evalBagMap_map {α β γ : Type} (bl : Multiset α)
    {F : α → Outcomes (Multiset β)} (hF : ∀ x, (F x).Nonempty)
    {H : β → Outcomes γ} (hH : ∀ z, (H z).Nonempty) :
    ((evalBagMap bl F).map Multiset.join).bind (fun B => evalBagMap B H) =
      (evalBagMap bl fun x => (F x).bind fun B => evalBagMap B H).map Multiset.join :=
  bind_join_evalBagMap bl hF (fun B => evalBagMap_nonempty B hH) fun Bs => evalBagMap_join Bs hH

/-- On `TRUE`, an `inner` dependent join with a projection `π[es](r)` on its right
side is the projection of the dependent join with `r` to the left row and `es`:
`l ⋈dep[TRUE] π[es](r)` equals `π[l's columns, es](l ⋈dep[TRUE] r)`. Each left row
joined with each of its right rows has `es` computed once on either side. -/
theorem depJoin_project_exprs_true [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') :
    Equiv C (.depJoin .inner l (.project r es) .trueLit)
      (.project (.depJoin .inner l r .trueLit)
        (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))) := by
  intro M _ ρ
  show (eval M ρ (.depJoin .inner l r .trueLit)).bind (fun B => evalBagMap B fun z =>
      evalEs M (.row z ρ) (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))) =
    eval M ρ (.depJoin .inner l (.project r es) .trueLit)
  rw [eval_depJoin_inner_true, eval_depJoin_inner_true, Outcomes.bind_assoc]
  congr 1; funext bl
  rw [bind_join_evalBagMap_map bl (fun x => map_ne _ (eval_nonempty M _ r))
    (fun z => evalEs_nonempty M _ _)]
  congr 2; funext x
  simp only [eval]
  rw [Outcomes.bind_map, Outcomes.map_bind]
  congr 1; funext br
  rw [evalBagMap_map, map_evalBagMap]
  refine evalBagMap_congr fun y _ => ?_
  rw [evalEs_prependCols, Row.select_id_inl, evalEs_merge]

/-- An `inner` dependent join with a projection of any expressions at the top of
its right side moves the projection above the join and the condition into a filter
above it: `l ⋈dep[c] π[es](r)` equals `σ[c](π[l's columns, es](l ⋈dep[TRUE] r))`
(`filterUnlessTrue`, no filter on `TRUE`). The expressions are computed on each
left row joined with each of its right rows, as in the original, so no hypothesis
is needed. -/
theorem depJoin_project_exprs [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    Equiv C (.depJoin .inner l (.project r es) c)
      ((Plan.project (.depJoin .inner l r .trueLit)
        (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c (depJoin_project_exprs_true C l r es)

/-- `depJoinProjectExprs` is sound: `Equiv` (`depJoin_project_exprs`). -/
theorem depJoinProjectExprs_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinProjectExprs p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | project r es =>
        simp only [depJoinProjectExprs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact depJoin_project_exprs C l r es c
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## A one-row `VALUES` on the right side -/

/-- On `TRUE`, an `inner` dependent join with a one-row `VALUES (es)` is the
projection of the left input to its columns and `es`. -/
theorem depJoin_values_true [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (es : Exprs D (.row a :: Γ) b) :
    Equiv C (.depJoin .inner l (.values (.cons es .nil)) .trueLit)
      (.project l (Exprs.prependCols (Cols.id a) es)) := by
  intro M _ ρ
  show (eval M ρ l).bind (fun bl => evalBagMap bl fun x =>
      evalEs M (.row x ρ) (Exprs.prependCols (Cols.id a) es)) =
    eval M ρ (.depJoin .inner l (.values (.cons es .nil)) .trueLit)
  rw [eval_depJoin_inner_true]
  congr 1; funext bl
  have hrow : ∀ x : Row D a, (eval M (.row x ρ) (.values (.cons es .nil))).map
      (Multiset.map (Row.append x)) =
      ((evalEs M (.row x ρ) (Exprs.prependCols (Cols.id a) es)).map fun z => {z}) := by
    intro x
    simp only [eval, evalRows, Outcomes.both_pure_right, Outcomes.bind_pure_comp,
      Outcomes.map_map, evalEs_prependCols, Row.select_id]
    rfl
  simp only [hrow]
  rw [← map_evalBagMap, Outcomes.map_map]
  refine ((Outcomes.map_congr_mem fun m _ => ?_).trans (Outcomes.map_id _)).symm
  exact (Multiset.bind_singleton m id).trans (Multiset.map_id m)

/-- An `inner` dependent join with a one-row `VALUES (es)` on its right side, whose
expressions may read the left row, is a projection of the left input:
`l ⋈dep[c] VALUES (es)` equals `σ[c](π[l's columns, es](l))` (`filterUnlessTrue`, no
filter on `TRUE`). Each left row's one right row is computed once on either side. -/
theorem depJoin_values [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (es : Exprs D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C (.depJoin .inner l (.values (.cons es .nil)) c)
      ((Plan.project l (Exprs.prependCols (Cols.id a) es)).filterUnlessTrue c) :=
  depJoin_inner_of_true C c (depJoin_values_true C l es)

/-- `depJoinValues` is sound: `Equiv` (`depJoin_values`). -/
theorem depJoinValues_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinValues p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | values rs =>
        cases rs with
        | cons es rs =>
          cases rs with
          | nil =>
            simp only [depJoinValues, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact depJoin_values C l es c
          | cons _ _ => cases h
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## A join with one uncorrelated input on the right side -/

/-- An expression of the right side's join, read on the row `(x ++ y₁) ++ y₂` of the
rewritten join through `Expr.assocJoined`, sees what it sees on the row `y₁ ++ y₂`
under the left row `x`. -/
theorem evalE_assocJoined (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {a b₁ b₂ : Schema D}
    (x : Row D a) (y₁ : Row D b₁) (y₂ : Row D b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) :
    evalE M (.row (Row.append (Row.append x y₁) y₂) ρ) e.assocJoined =
      evalE M (.row (Row.append y₁ y₂) (.row x ρ)) e := by
  unfold Expr.assocJoined
  rw [evalE_rename M (RenAgrees.mapHead (r := Row.append x (Row.append y₁ y₂))
    (r' := Row.append (Row.append x y₁) y₂) _ ρ fun c => by
      rw [← Row.get_select, Row.select_assocLeft]), evalE_merge]

/-- The rows of an `inner` join of bags `bl` and `br` on the row predicate `q`, as
`eval` computes them. -/
private def innerJoinBag {s t : Schema D} (bl : Bag D s) (br : Bag D t)
    (q : Row D (s ++ t) → Outcomes (Option Bool)) : Outcomes (Bag D (s ++ t)) :=
  evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) q

private theorem product_map_left {α α' β : Type} (f : α → α') (s : Multiset α)
    (t : Multiset β) : (s.map f).product t = (s.product t).map (Prod.map f id) := by
  simp [Multiset.product, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]

private theorem join_product_map {α β γ : Type} (Bs : Multiset (Multiset α)) (t : Multiset β)
    (h : α × β → γ) : (Bs.join.product t).map h = Bs.bind fun B => (B.product t).map h := by
  simp only [Multiset.product, Multiset.map_bind]
  rw [join_eq_bind, Multiset.bind_assoc]
  rfl

/-- The joined rows of a sum of left bags are the sum of each one's joined rows. -/
private theorem innerJoinBag_join {s t : Schema D} (Bs : Multiset (Bag D s)) (br : Bag D t)
    {q : Row D (s ++ t) → Outcomes (Option Bool)} (hq : ∀ z, (q z).Nonempty) :
    innerJoinBag Bs.join br q = (evalBagMap Bs fun B => innerJoinBag B br q).map Multiset.join := by
  unfold innerJoinBag
  rw [join_product_map, evalBagFilter_bind Bs _ hq]

/-- One left row `x`, one bag `b1` of `r₁` under it and one bag `b2` of `r₂`: the
joined rows of `b1` and `b2` on `e`, prefixed by `x`, are the joined rows of
`x`'s prefixed `b1` and `b2` on `e.assocJoined`, columns put back in order. -/
private theorem innerJoinBag_assoc (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a b₁ b₂ : Schema D} (x : Row D a) (b1 : Bag D b₁) (b2 : Bag D b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) :
    (innerJoinBag (b1.map (Row.append x)) b2 fun z =>
        (evalE M (.row z ρ) e.assocJoined).map truthOf).map
        (Multiset.map fun r => r.select (Cols.assocLeft a b₁ b₂)) =
      (innerJoinBag b1 b2 fun y => (evalE M (.row y (.row x ρ)) e).map truthOf).map
        (Multiset.map (Row.append x)) := by
  unfold innerJoinBag
  rw [product_map_left, Multiset.map_map, evalBagFilter_map, evalBagFilter_map,
    Outcomes.map_map, Outcomes.map_map]
  simp only [Function.comp_def, Prod.map, id, evalE_assocJoined, Multiset.map_map,
    Row.select_assocLeft]

/-- A sum of per-left-row bags, mapped row by row, is the sum of the mapped bags. -/
private theorem map_join_evalBagMap {α β γ : Type} (bl : Multiset α)
    (H : α → Outcomes (Multiset β)) (k : β → γ) :
    ((evalBagMap bl H).map Multiset.join).map (Multiset.map k) =
      (evalBagMap bl fun x => (H x).map (Multiset.map k)).map Multiset.join := by
  rw [Outcomes.map_map, ← map_evalBagMap, Outcomes.map_map]
  congr 1; funext m
  simp only [Function.comp_apply, Multiset.map_join]

/-- The original plan's outcomes, given the outcomes `O₂` of `r₂`. -/
private def depJoinJoinLhs [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (O₂ : Outcomes (Bag D b₂)) :
    Outcomes (Bag D (a ++ (b₁ ++ b₂))) :=
  (eval M ρ l).bind fun bl => (evalBagMap bl fun x =>
    (Outcomes.both (eval M (.row x ρ) r₁) O₂ fun b1 b2 =>
      innerJoinBag b1 b2 fun y => (evalE M (.row y (.row x ρ)) e).map truthOf).map
        (Multiset.map (Row.append x))).map Multiset.join

/-- The rewritten plan's outcomes, given the outcomes `O₂` of `r₂`. -/
private def depJoinJoinRhs [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (O₂ : Outcomes (Bag D b₂)) :
    Outcomes (Bag D (a ++ (b₁ ++ b₂))) :=
  (Outcomes.both (eval M ρ (.depJoin .inner l r₁ .trueLit)) O₂ fun B b2 =>
    innerJoinBag B b2 fun z => (evalE M (.row z ρ) e.assocJoined).map truthOf).map
      (Multiset.map fun r => r.select (Cols.assocLeft a b₁ b₂))

/-- For one bag `b2` of `r₂`, the two sides agree: the join evaluates `r₂` once and
the dependent join under every left row, and with one bag both see the same one. -/
private theorem depJoinJoin_pure [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (b2 : Bag D b₂) :
    depJoinJoinRhs M ρ l r₁ e (Outcomes.pure b2) = depJoinJoinLhs M ρ l r₁ e (Outcomes.pure b2) := by
  have hq : ∀ z, ((evalE M (.row z ρ) e.assocJoined).map truthOf).Nonempty :=
    fun z => evalE_map_truthOf_nonempty M _ _
  unfold depJoinJoinRhs depJoinJoinLhs
  simp only [Outcomes.both_pure_right]
  rw [eval_depJoin_inner_true, Outcomes.bind_assoc, Outcomes.map_bind]
  congr 1; funext bl
  rw [bind_join_evalBagMap bl (fun x => map_ne _ (eval_nonempty M _ r₁))
    (Φ := fun B => innerJoinBag B b2 fun z => (evalE M (.row z ρ) e.assocJoined).map truthOf)
    (fun B => evalBagFilter_nonempty _ hq) fun Bs => innerJoinBag_join Bs b2 hq,
    map_join_evalBagMap]
  congr 2; funext x
  rw [Outcomes.bind_map, Outcomes.map_bind, Outcomes.map_bind]
  congr 1; funext b1
  exact innerJoinBag_assoc M ρ x b1 b2 e

/-- The original plan's outcomes depend monotonically on `r₂`'s. -/
private theorem depJoinJoinLhs_mono [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) {O O' : Outcomes (Bag D b₂)}
    (h : O' ⊆ O) : depJoinJoinLhs M ρ l r₁ e O' ⊆ depJoinJoinLhs M ρ l r₁ e O :=
  Outcomes.Rel.bind (g := .refines) (Outcomes.Rel.refl _ _) fun bl =>
    Outcomes.Rel.map _ (Outcomes.Rel.evalBagMap bl fun _ =>
      Outcomes.Rel.map _ (Outcomes.Rel.both (Outcomes.Rel.refl _ _) h
        fun _ _ => Outcomes.Rel.refl _ _))

private theorem eval_depJoinJoin_lhs [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (r₂ : Plan D Γ b₂) (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) :
    eval M ρ (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) .trueLit) =
      depJoinJoinLhs M ρ l r₁ e (eval M ρ r₂) := by
  rw [eval_depJoin_inner_true]
  unfold depJoinJoinLhs innerJoinBag
  simp only [eval, eval_weaken]

private theorem eval_depJoinJoin_rhs [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (r₂ : Plan D Γ b₂) (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) :
    eval M ρ (.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))) =
      depJoinJoinRhs M ρ l r₁ e (eval M ρ r₂) := by
  rw [eval_project_ofCols]
  rfl

/-- On `TRUE`, an `inner` dependent join whose right side is an `inner` join
`r₁ ⋈[e] r₂`, where `r₂` does not read the left row (it is `r₂` weakened past the
left row's frame) and cannot fail, is refined by the join of `l ⋈dep[TRUE] r₁` with
`r₂` on `e`, its columns put back in order:
`l ⋈dep[TRUE] (r₁ ⋈[e] r₂)` into `π[assoc]((l ⋈dep[TRUE] r₁) ⋈[e'] r₂)`. The
dependent join evaluates `r₂` once per left row, so each left row may see a
different bag of a nondeterministic `r₂`; the join sees one bag for all, which is
one of the original's choices. Without `ErrorFree r₂` the law is false: over an
empty left input the original never evaluates `r₂`, the join does
(`Tests/DepJoinPush.lean`). -/
theorem depJoin_join_true [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (h₂ : Plan.ErrorFree C r₂) :
    Refines C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) .trueLit)
      (.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))) := by
  intro M hM ρ
  rw [eval_depJoinJoin_lhs, eval_depJoinJoin_rhs]
  intro z hz
  obtain ⟨w, ⟨rx, hrx, ry, hry, hm⟩, rfl⟩ := hz
  cases ry with
  | error u => exact absurd hry (h₂ M hM ρ)
  | ok b2 =>
    have hz : w.map (Multiset.map fun r => r.select (Cols.assocLeft a b₁ b₂)) ∈
        depJoinJoinRhs M ρ l r₁ e (Outcomes.pure b2) :=
      ⟨w, ⟨rx, hrx, .ok b2, Set.mem_singleton _, hm⟩, rfl⟩
    rw [depJoinJoin_pure] at hz
    exact depJoinJoinLhs_mono M ρ l r₁ e (Set.singleton_subset_iff.mpr hry) hz

/-- `depJoin_join_true` at `Equiv` when `r₂` is also deterministic: it then has one
bag, which both sides see. -/
theorem depJoin_join_true_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (h₂ : Plan.ErrorFree C r₂)
    (hd : Plan.Deterministic C r₂) :
    Equiv C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) .trueLit)
      (.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))) := by
  intro M hM ρ
  show _ = _
  rw [eval_depJoinJoin_lhs, eval_depJoinJoin_rhs]
  obtain ⟨r, hr⟩ :=
    outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ r₂) (hd M hM ρ)
  cases r with
  | error u => exact absurd (hr ▸ Set.mem_singleton _) (h₂ M hM ρ)
  | ok b2 =>
    rw [hr]
    exact depJoinJoin_pure M ρ l r₁ e b2

/-- An `inner` dependent join whose right side is an `inner` join `r₁ ⋈[e] r₂`, with
`r₂` not reading the left row and error-free, is refined by the join of
`l ⋈dep[TRUE] r₁` with `r₂`, columns put back in order, under its condition `c`
(`filterUnlessTrue`, no filter on `TRUE`). See `depJoin_join_true`. -/
theorem depJoin_join [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ (b₁ ++ b₂)) :: Γ) D.boolTy) (h₂ : Plan.ErrorFree C r₂) :
    Refines C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c (depJoin_join_true C l r₁ r₂ e h₂)

/-- `depJoin_join` at `Equiv` when `r₂` is also deterministic. -/
theorem depJoin_join_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ (b₁ ++ b₂)) :: Γ) D.boolTy) (h₂ : Plan.ErrorFree C r₂)
    (hd : Plan.Deterministic C r₂) :
    Equiv C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c (depJoin_join_true_equiv C l r₁ r₂ e h₂ hd)

/-- `depJoinJoin` is sound: with `r₂` uncorrelated, `depJoin_join` (`Refines`) or
`depJoin_join_equiv` (`Equiv`, `r₂` deterministic); with only `r₁` uncorrelated, the
join's inputs are swapped by `join_comm` under the dependent join (`Equiv`). -/
theorem depJoinJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinJoin p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | join k' r₁ r₂ e =>
        cases k' with
        | inner =>
          simp only [depJoinJoin] at h
          cases hs : r₂.strengthen with
          | some r₂' =>
            rw [hs] at h
            have hr₂ := Plan.rename_weaken_of_strengthen hs
            subst hr₂
            cases hef : r₂'.errorFree with
            | true =>
              simp only [hef, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              cases hdet : r₂'.deterministic with
              | true =>
                exact depJoin_join_equiv C l r₁ r₂' e c (Plan.errorFree_sound hef)
                  (Plan.deterministic_sound hdet)
              | false => exact depJoin_join C l r₁ r₂' e c (Plan.errorFree_sound hef)
            | false => simp [hef] at h
          | none =>
            rw [hs] at h
            cases hs₁ : r₁.strengthen with
            | some _ =>
              rw [hs₁] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact depJoin_congr .inner (Rel.refl _ C l) (join_comm r₁ r₂ e)
                (Expr.Rel.refl _ C c)
            | none => rw [hs₁] at h; cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

/-- `depJoin_inner_filter` on base tables and any condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .inner (.scan t₁) (.scan t₂) c)
      (.filter (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit) c) :=
  depJoin_inner_filter [] (.scan t₁) (.scan t₂) c

/-- `depJoin_project_exprs` on base tables, any expressions and any condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D) (u : D.Ty)
    (es : Exprs D [.row t₂.schema, .row t₁.schema] [u])
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .inner (.scan t₁) (.project (.scan t₂) es) c)
      ((Plan.project (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit)
        (Exprs.prependCols ((Cols.id t₁.schema).map Col.inl) (es.rename Ren.merge))).filterUnlessTrue
          c) :=
  depJoin_project_exprs [] (.scan t₁) (.scan t₂) es c

/-- `depJoin_values` on a base table, a one-row `VALUES` and any condition. -/
example [LawfulDialect D] (t₁ : Table D) (u : D.Ty) (es : Exprs D [.row t₁.schema] [u])
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .inner (.scan t₁) (.values (.cons es .nil)) c)
      ((Plan.project (.scan t₁) (Exprs.prependCols (Cols.id t₁.schema) es)).filterUnlessTrue c) :=
  depJoin_values [] (.scan t₁) es c

/-- `depJoin_join` on base tables: a scan cannot fail. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (e : Expr D [.row (t₂.schema ++ t₃.schema), .row t₁.schema] D.boolTy)
    (c : Expr D [.row (t₁.schema ++ (t₂.schema ++ t₃.schema))] D.boolTy) :
    Refines (Γ := []) []
      (.depJoin .inner (.scan t₁)
        (.join .inner (.scan t₂) ((Plan.scan t₃).rename (Ren.weaken [] (.row t₁.schema))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit) (.scan t₃)
        e.assocJoined) (Exprs.ofCols (Cols.assocLeft _ _ _))).filterUnlessTrue c) :=
  depJoin_join [] (.scan t₁) (.scan t₂) (.scan t₃) e c (Plan.errorFree_sound rfl)

/-- `depJoin_join_equiv` on base tables: a scan cannot fail and is deterministic. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (e : Expr D [.row (t₂.schema ++ t₃.schema), .row t₁.schema] D.boolTy)
    (c : Expr D [.row (t₁.schema ++ (t₂.schema ++ t₃.schema))] D.boolTy) :
    Equiv (Γ := []) []
      (.depJoin .inner (.scan t₁)
        (.join .inner (.scan t₂) ((Plan.scan t₃).rename (Ren.weaken [] (.row t₁.schema))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit) (.scan t₃)
        e.assocJoined) (Exprs.ofCols (Cols.assocLeft _ _ _))).filterUnlessTrue c) :=
  depJoin_join_equiv [] (.scan t₁) (.scan t₂) (.scan t₃) e c (Plan.errorFree_sound rfl)
    (Plan.deterministic_sound rfl)

end Sqlemma
