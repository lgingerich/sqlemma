module

public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.DepJoinSetOp
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Join
public import Sqlemma.Laws.JoinElim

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
each left row's part of a per-left-row sum, when `F` and `Φ` cannot mix
divergence with error. -/
private theorem bind_join_evalBagMap {α β γ : Type} (bl : Multiset α)
    {F : α → Outcomes (Multiset β)} (hF : ∀ x, (F x).Nonempty)
    {Φ : Multiset β → Outcomes (Multiset γ)} (hΦ : ∀ B, (Φ B).Nonempty)
    (hcond : (∃ x, .diverge ∈ F x) → ∀ B, .err ∉ Φ B)
    (hcond₂ : (∃ x, .err ∈ F x) → ∀ B, .diverge ∉ Φ B)
    (hadd : ∀ Bs : Multiset (Multiset β), Φ Bs.join = (evalBagMap Bs Φ).map Multiset.join) :
    ((evalBagMap bl F).map Multiset.join).bind Φ =
      (evalBagMap bl fun x => (F x).bind Φ).map Multiset.join := by
  rw [Outcomes.bind_map]
  simp only [hadd]
  rw [← Outcomes.map_bind, evalBagMap_bind bl hF hΦ hcond hcond₂]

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
condition: `l ⋈dep[c] r` equals `σ[c](l ⋈dep[TRUE] r)`, when `r` and `c` cannot
mix divergence with error. -/
theorem depJoin_inner_filter [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcond : Plan.Terminates C r ∨ Expr.ErrorFree C c)
    (hcond₂ : Plan.ErrorFree C r ∨ Expr.Terminates C c) :
    Equiv C (.depJoin .inner l r c) (.filter (.depJoin .inner l r .trueLit) c) := by
  intro M hM ρ
  have hQ : ∀ z, ((evalE M (.row z ρ) c).map truthOf).Nonempty :=
    fun z => evalE_map_truthOf_nonempty M _ c
  show (eval M ρ (.depJoin .inner l r .trueLit)).bind
      (fun b => evalBagFilter b fun z => (evalE M (.row z ρ) c).map truthOf) =
    (eval M ρ l).bind fun bl => evalPerLeftRow .inner bl (fun x => eval M (.row x ρ) r) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf
  rw [eval_depJoin_inner_true, Outcomes.bind_assoc]
  congr 1; funext bl
  rw [bind_join_evalBagMap bl (fun x => map_ne _ (eval_nonempty M _ r))
    (fun B => evalBagFilter_nonempty B hQ)
    (fun ⟨x, hx⟩ B => by
      rcases hcond with ht | hef
      · exact absurd hx (Outcomes.diverge_not_mem_map (ht M hM (.row x ρ)))
      · exact error_not_mem_evalBagFilter fun z => Outcomes.error_not_mem_map (hef M hM (.row z ρ)))
    (fun ⟨x, hx⟩ B => by
      rcases hcond₂ with hef | ht
      · exact absurd hx (Outcomes.error_not_mem_map (hef M hM (.row x ρ)))
      · exact diverge_not_mem_evalBagFilter fun z => Outcomes.diverge_not_mem_map (ht M hM (.row z ρ)))
    fun Bs => by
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
    (hcond : Plan.Terminates C r ∨ Expr.ErrorFree C c)
    (hcond₂ : Plan.ErrorFree C r ∨ Expr.Terminates C c)
    (h : Rel g C (.depJoin .inner l r .trueLit) q) :
    Rel g C (.depJoin .inner l r c) (q.filterUnlessTrue c) :=
  Rel.trans (Rel.of_equiv g (depJoin_inner_filter C l r c hcond hcond₂))
    (Rel.trans (filter_congr h (Expr.Rel.refl g C c))
      (Rel.of_equiv g (filter_filterUnlessTrue C q c)))

/-! ## A computing projection on the right side -/

/-- A `project` over a per-left-row sum maps each left row's part. -/
private theorem bind_join_evalBagMap_map {α β γ : Type} (bl : Multiset α)
    {F : α → Outcomes (Multiset β)} (hF : ∀ x, (F x).Nonempty)
    {H : β → Outcomes γ} (hH : ∀ z, (H z).Nonempty)
    (hcond : (∃ x, .diverge ∈ F x) → ∀ z, .err ∉ H z)
    (hcond₂ : (∃ x, .err ∈ F x) → ∀ z, .diverge ∉ H z) :
    ((evalBagMap bl F).map Multiset.join).bind (fun B => evalBagMap B H) =
      (evalBagMap bl fun x => (F x).bind fun B => evalBagMap B H).map Multiset.join :=
  bind_join_evalBagMap bl hF (fun B => evalBagMap_nonempty B hH)
    (fun hex _ => error_not_mem_evalBagMap (hcond hex))
    (fun hex _ => diverge_not_mem_evalBagMap (hcond₂ hex))
    fun Bs => evalBagMap_join Bs hH

/-- On `TRUE`, an `inner` dependent join with a projection `π[es](r)` on its right
side is the projection of the dependent join with `r` to the left row and `es`:
`l ⋈dep[TRUE] π[es](r)` equals `π[l's columns, es](l ⋈dep[TRUE] r)`, when `r`
and `es` cannot mix divergence with error. -/
theorem depJoin_project_exprs_true [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b')
    (hcond : Plan.Terminates C r ∨ Exprs.ErrorFree C es)
    (hcond₂ : Plan.ErrorFree C r ∨ Exprs.Terminates C es) :
    Equiv C (.depJoin .inner l (.project r es) .trueLit)
      (.project (.depJoin .inner l r .trueLit)
        (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))) := by
  intro M hM ρ
  show (eval M ρ (.depJoin .inner l r .trueLit)).bind (fun B => evalBagMap B fun z =>
      evalEs M (.row z ρ) (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))) =
    eval M ρ (.depJoin .inner l (.project r es) .trueLit)
  rw [eval_depJoin_inner_true, eval_depJoin_inner_true, Outcomes.bind_assoc]
  congr 1; funext bl
  rw [bind_join_evalBagMap_map bl (fun x => map_ne _ (eval_nonempty M _ r))
    (fun z => evalEs_nonempty M _ _)
    (fun ⟨x, hx⟩ z => by
      rcases hcond with ht | hef
      · exact absurd hx (Outcomes.diverge_not_mem_map (ht M hM (.row x ρ)))
      · rw [evalEs_prependCols]
        obtain ⟨x', y', rfl⟩ : ∃ x' y', z = Row.append x' y' :=
          ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
        rw [evalEs_merge]
        exact Outcomes.error_not_mem_map (hef M hM (.row y' (.row x' ρ))))
    (fun ⟨x, hx⟩ z => by
      rcases hcond₂ with hef | ht
      · exact absurd hx (Outcomes.error_not_mem_map (hef M hM (.row x ρ)))
      · rw [evalEs_prependCols]
        obtain ⟨x', y', rfl⟩ : ∃ x' y', z = Row.append x' y' :=
          ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
        rw [evalEs_merge]
        exact Outcomes.diverge_not_mem_map (ht M hM (.row y' (.row x' ρ))))]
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
(`filterUnlessTrue`, no filter on `TRUE`). -/
theorem depJoin_project_exprs [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hcond1 : Plan.Terminates C r ∨ Exprs.ErrorFree C es)
    (hcond1₂ : Plan.ErrorFree C r ∨ Exprs.Terminates C es)
    (hcond2 : Plan.Terminates C (.project r es) ∨ Expr.ErrorFree C c)
    (hcond2₂ : Plan.ErrorFree C (.project r es) ∨ Expr.Terminates C c) :
    Equiv C (.depJoin .inner l (.project r es) c)
      ((Plan.project (.depJoin .inner l r .trueLit)
        (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c hcond2 hcond2₂ (depJoin_project_exprs_true C l r es hcond1 hcond1₂)

/-- `Sub.ofDepRightExprs es` agrees with evaluating `es` on `(y, x)`. -/
private theorem subAgrees_ofDepRightExprs [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a b b' : Schema D} (ρ : Valuation D Γ) (x : Row D a) (y : Row D b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (y' : Row D b')
    (hes : evalEs M (.row y (.row x ρ)) es = Outcomes.pure y') :
    SubAgrees M (Sub.ofDepRightExprs es) (.row (Row.append x y') ρ) (.row (Row.append x y) ρ) := by
  refine ⟨?_, fun r => by cases r; rfl⟩
  intro t v
  cases v with
  | there v' => rfl
  | here col =>
    simp only [Sub.ofDepRightExprs, Valuation.lookup]
    cases hsp : col.split with
    | inl ca =>
      have hcol : col = Col.inl ca := by
        have hsplit_inl : ∀ {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t)
            (ca : Col a t), c.split = .inl ca → c = Col.inl ca := by
          intro a
          induction a with
          | nil => intro b t c ca h; cases h
          | cons _ _ ih =>
            intro b t c ca h
            cases c with
            | here => cases h; rfl
            | there c' =>
              simp only [Col.split] at h
              cases h' : c'.split with
              | inl ca' => rw [h'] at h; cases h; exact congrArg Col.there (ih c' ca' h')
              | inr _ => rw [h'] at h; cases h
        exact hsplit_inl col ca hsp
      subst hcol
      simp only [evalE, Valuation.lookup, Row.get_append_inl]
    | inr cb' =>
      have hcol : col = Col.inr cb' := by
        have hsplit_inr : ∀ {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t)
            (cb : Col b t), c.split = .inr cb → c = Col.inr cb := by
          intro a
          induction a with
          | nil => intro b t c cb h; cases h; rfl
          | cons _ _ ih =>
            intro b t c cb h
            cases c with
            | here => cases h
            | there c' =>
              simp only [Col.split] at h
              cases h' : c'.split with
              | inl _ => rw [h'] at h; cases h
              | inr cb'' => rw [h'] at h; cases h; exact congrArg Col.there (ih c' cb h')
        exact hsplit_inr col cb' hsp
      subst hcol
      rw [Row.get_append_inr, evalE_rename M (RenAgrees.merge ρ x y) (es.get cb')]
      exact evalE_get_of_evalEs_pure M (.row y (.row x ρ)) es y' hes cb'

/-- Shared per-left-row core for `depJoinProjectExprs` on `.semi`, `.anti`, and `.antiNA`. -/
private theorem eval_depJoin_project_exprs_core [LawfulDialect D] {Γ : Ctx D}
    {a b b' : Schema D} (outFn : Row D a → List (Option Bool) → Bag D a)
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) (es : Exprs D (.row b :: .row a :: Γ) b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true)
    (M : Model D) (ρ : Valuation D Γ) :
    (eval M ρ l).bind (fun bl =>
      (evalBagMap bl fun x =>
        (eval M (.row x ρ) r).bind fun br =>
          overLists br fun rs =>
            (evalListMap rs fun y =>
              ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofDepRightExprs es))).map truthOf).map (y, ·)).bind
              fun ms => Outcomes.pure (outFn x (ms.map Prod.snd))).map Multiset.join) =
    (eval M ρ l).bind (fun bl =>
      (evalBagMap bl fun x =>
        (eval M (.row x ρ) (.project r es)).bind fun br =>
          overLists br fun rs =>
            (evalListMap rs fun y =>
              ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
              fun ms => Outcomes.pure (outFn x (ms.map Prod.snd))).map Multiset.join) := by
  refine Outcomes.bind_congr_mem fun bl _ => ?_
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  have hproj : eval M (.row x ρ) (.project r es) =
      (eval M (.row x ρ) r).bind (fun br => evalBagMap br fun y => evalEs M (.row y (.row x ρ)) es) := rfl
  rw [hproj, Outcomes.bind_assoc]
  refine Outcomes.bind_congr_mem fun br _ => ?_
  have hdet_es : ∀ y : Row D b, ∃ y' : Row D b', evalEs M (.row y (.row x ρ)) es = Outcomes.pure y' := by
    intro y
    obtain ⟨res, hres⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
      (evalEs_nonempty M (.row y (.row x ρ)) es)
      (evalEs_subsingleton_of_deterministic M (.row y (.row x ρ)) es hdet)
    cases res with
    | err =>
      have : .err ∈ evalEs M (.row y (.row x ρ)) es := hres ▸ rfl
      exact absurd this (evalEs_errorFree M (.row y (.row x ρ)) es hef)
    | diverge =>
      have : .diverge ∈ evalEs M (.row y (.row x ρ)) es := hres ▸ rfl
      exact absurd this (evalEs_terminates M (.row y (.row x ρ)) es (es.errorFree_terminates hef))
    | ok y' => exact ⟨y', hres⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hdet_es
  have hmap_es : evalBagMap br (fun y => evalEs M (.row y (.row x ρ)) es) = Outcomes.pure (br.map f) := by
    refine Quotient.inductionOn br fun rs => ?_
    change evalBagMap (rs : Bag D b) _ = Outcomes.pure ((rs : Bag D b).map f)
    rw [evalBagMap_ofList]
    have hlm : ∀ ys : List (Row D b),
        evalListMap ys (fun y => evalEs M (.row y (.row x ρ)) es) = Outcomes.pure (ys.map f) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [evalListMap, hf y, ih, Outcomes.both_pure_left, Outcomes.bind_pure, List.map_cons]
    rw [hlm rs, Outcomes.map_pure]; rfl
  rw [hmap_es, Outcomes.bind_pure]
  have heq_p : ∀ y : Row D b,
      (evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofDepRightExprs es))).map truthOf =
        (evalE M (.row (Row.append x (f y)) ρ) c).map truthOf := by
    intro y
    rw [evalE_subst M (subAgrees_ofDepRightExprs M ρ x y es (f y) (hf y)) c]
  have hlist_map : ∀ (rs : List (Row D b)),
      (evalListMap rs fun y =>
          ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofDepRightExprs es))).map truthOf).map (y, ·)).bind
          (fun ms => Outcomes.pure (outFn x (ms.map Prod.snd))) =
        (evalListMap (rs.map f) fun y' =>
            ((evalE M (.row (Row.append x y') ρ) c).map truthOf).map (y', ·)).bind
          (fun ms => Outcomes.pure (outFn x (ms.map Prod.snd))) := by
    intro rs
    have hmap_ms : ∀ (ys : List (Row D b)),
        evalListMap (ys.map f) (fun y' =>
            ((evalE M (.row (Row.append x y') ρ) c).map truthOf).map (y', ·)) =
          (evalListMap ys fun y =>
              ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofDepRightExprs es))).map truthOf).map (y, ·)).map
            (List.map fun (y, v) => (f y, v)) := by
      intro ys
      induction ys with
      | nil => simp only [List.map_nil, evalListMap, Outcomes.map_pure]
      | cons y ys ih =>
        simp only [List.map_cons, evalListMap, ih, heq_p y, Outcomes.both_map_right,
          Outcomes.map_both, Outcomes.map_pure]
        have hpair : (((evalE M (.row (Row.append x (f y)) ρ) c).map truthOf).map (f y, ·)) =
            (((evalE M (.row (Row.append x (f y)) ρ) c).map truthOf).map (y, ·)).map
              (fun (y, v) => (f y, v)) := by
          simp only [Outcomes.map_map]; rfl
        rw [hpair, Outcomes.both_map_left]
    rw [hmap_ms rs, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun ms _ => ?_
    have hsnd : (ms.map fun (y, v) => (f y, v)).map Prod.snd = ms.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [hsnd]
  ext res
  simp only [overLists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rs, hrs, hres⟩
    refine ⟨rs.map f, ?_, ?_⟩
    · rw [← hrs]; rfl
    · exact (hlist_map rs) ▸ hres
  · rintro ⟨rs', hrs', hres⟩
    obtain ⟨rs₀, hrs₀⟩ := Quotient.exists_rep br
    have hperm : (rs₀.map f).Perm rs' := by
      rw [← Multiset.coe_eq_coe]
      have hrs₀' : (rs₀ : Bag D b) = br := hrs₀
      have h1 : ((rs₀.map f : List (Row D b')) : Bag D b') = (rs₀ : Bag D b).map f := rfl
      rw [h1, hrs₀', hrs']
    obtain ⟨rs, hprs, rfl⟩ := list_map_perm_lift f rs₀ rs' hperm
    exact ⟨rs, (Multiset.coe_eq_coe.mpr hprs).trans hrs₀, (hlist_map rs).symm ▸ hres⟩

/-- Pulling a right-side projection into a `.semi` dependent join condition is
`Equiv` when `es` is statically error-free and deterministic. -/
theorem depJoin_semi_project_exprs [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true) :
    Equiv C (.depJoin .semi l (.project r es) c)
      (.depJoin (b := b) .semi l r (c.subst (Sub.ofDepRightExprs es))) := by
  intro M _ ρ
  show eval M ρ (.depJoin (b := b) .semi l r (c.subst (Sub.ofDepRightExprs es))) =
    eval M ρ (.depJoin .semi l (.project r es) c)
  have h := eval_depJoin_project_exprs_core
    (fun x vs => if vs.any (· == some true) then ({x} : Bag D a) else 0)
    l r es c hef hdet M ρ
  have hj : ∀ {s : Schema D} (x : Row D a) (ms : List (Row D s × Option Bool)),
      Outcomes.ofExcept (Except.map Multiset.ofList (DepKind.joinRows .semi x ms)) =
        Outcomes.pure (if (ms.map Prod.snd).any (· == some true) then ({x} : Bag D a) else 0) := by
    intro s x ms
    simp only [DepKind.joinRows, List.any_map, Function.comp_def]
    cases ms.any (fun m => m.2 == some true) <;> rfl
  simp only [eval, evalPerLeftRow_eq]
  unfold perLeftRow
  simpa only [eval, hj] using h

/-- Pulling a right-side projection into an `.anti` dependent join condition is
`Equiv` when `es` is statically error-free and deterministic. -/
theorem depJoin_anti_project_exprs [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true) :
    Equiv C (.depJoin .anti l (.project r es) c)
      (.depJoin (b := b) .anti l r (c.subst (Sub.ofDepRightExprs es))) := by
  intro M _ ρ
  show eval M ρ (.depJoin (b := b) .anti l r (c.subst (Sub.ofDepRightExprs es))) =
    eval M ρ (.depJoin .anti l (.project r es) c)
  have h := eval_depJoin_project_exprs_core
    (fun x vs => if vs.any (· == some true) then (0 : Bag D a) else {x})
    l r es c hef hdet M ρ
  have hj : ∀ {s : Schema D} (x : Row D a) (ms : List (Row D s × Option Bool)),
      Outcomes.ofExcept (Except.map Multiset.ofList (DepKind.joinRows .anti x ms)) =
        Outcomes.pure (if (ms.map Prod.snd).any (· == some true) then (0 : Bag D a) else {x}) := by
    intro s x ms
    simp only [DepKind.joinRows, List.any_map, Function.comp_def]
    cases ms.any (fun m => m.2 == some true) <;> rfl
  simp only [eval, evalPerLeftRow_eq]
  unfold perLeftRow
  simpa only [eval, hj] using h

/-- Pulling a right-side projection into an `.antiNA` dependent join condition is
`Equiv` when `es` is statically error-free and deterministic. -/
theorem depJoin_antiNA_project_exprs [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (es : Exprs D (.row b :: .row a :: Γ) b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true) :
    Equiv C (.depJoin .antiNA l (.project r es) c)
      (.depJoin (b := b) .antiNA l r (c.subst (Sub.ofDepRightExprs es))) := by
  intro M _ ρ
  show eval M ρ (.depJoin (b := b) .antiNA l r (c.subst (Sub.ofDepRightExprs es))) =
    eval M ρ (.depJoin .antiNA l (.project r es) c)
  have h := eval_depJoin_project_exprs_core
    (fun x vs => if vs.all (· == some false) then ({x} : Bag D a) else 0)
    l r es c hef hdet M ρ
  have hj : ∀ {s : Schema D} (x : Row D a) (ms : List (Row D s × Option Bool)),
      Outcomes.ofExcept (Except.map Multiset.ofList (DepKind.joinRows .antiNA x ms)) =
        Outcomes.pure (if (ms.map Prod.snd).all (· == some false) then ({x} : Bag D a) else 0) := by
    intro s x ms
    simp only [DepKind.joinRows, List.all_map, Function.comp_def]
    cases ms.all (fun m => m.2 == some false) <;> rfl
  simp only [eval, evalPerLeftRow_eq]
  unfold perLeftRow
  simpa only [eval, hj] using h

/-- `depJoinProjectExprs` is sound: `Equiv`. -/
theorem depJoinProjectExprs_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinProjectExprs p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | project r es =>
        simp only [depJoinProjectExprs] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
          have h1 : Plan.Terminates C r ∨ Exprs.ErrorFree C es :=
            hcond.1.1.1.imp Plan.terminates_sound Exprs.errorFree_sound
          have h1₂ : Plan.ErrorFree C r ∨ Exprs.Terminates C es :=
            hcond.1.1.2.imp Plan.errorFree_sound Exprs.terminates_sound
          have h2 : Plan.Terminates C (.project r es) ∨ Expr.ErrorFree C c :=
            hcond.1.2.imp
              (fun ht => Plan.terminates_sound (by simp only [Plan.terminates, ht.1, ht.2, Bool.and_self]))
              Expr.errorFree_sound
          have h2₂ : Plan.ErrorFree C (.project r es) ∨ Expr.Terminates C c :=
            hcond.2.imp
              (fun hef => Plan.errorFree_sound (by simp only [Plan.errorFree, hef.1, hef.2, Bool.and_self]))
              Expr.terminates_sound
          exact depJoin_project_exprs C l r es c h1 h1₂ h2 h2₂
        · cases h
      | _ => cases h
    | semi =>
      cases r with
      | project r es =>
        simp only [depJoinProjectExprs] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact depJoin_semi_project_exprs C l r es c hcond.1 hcond.2
        · cases h
      | _ => cases h
    | anti =>
      cases r with
      | project r es =>
        simp only [depJoinProjectExprs] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact depJoin_anti_project_exprs C l r es c hcond.1 hcond.2
        · cases h
      | _ => cases h
    | antiNA =>
      cases r with
      | project r es =>
        simp only [depJoinProjectExprs] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact depJoin_antiNA_project_exprs C l r es c hcond.1 hcond.2
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `depJoin_semi_project_exprs`. -/
example [LawfulDialect D] {t : D.Ty} :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let es : Exprs D (.row [t] :: .row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.depJoin .semi (.scan l) (.project (.scan r) es) c)
      (.depJoin .semi (.scan l) (.scan r) (c.subst (Sub.ofDepRightExprs es))) := by
  intro l r es c
  exact depJoin_semi_project_exprs [] (.scan l) (.scan r) es c
    (by simp [es, Exprs.errorFree, Expr.errorFree])
    (by simp [es, Exprs.deterministic, Expr.deterministic])

/-- Concrete non-vacuity example for `depJoin_anti_project_exprs`. -/
example [LawfulDialect D] {t : D.Ty} :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let es : Exprs D (.row [t] :: .row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.depJoin .anti (.scan l) (.project (.scan r) es) c)
      (.depJoin .anti (.scan l) (.scan r) (c.subst (Sub.ofDepRightExprs es))) := by
  intro l r es c
  exact depJoin_anti_project_exprs [] (.scan l) (.scan r) es c
    (by simp [es, Exprs.errorFree, Expr.errorFree])
    (by simp [es, Exprs.deterministic, Expr.deterministic])

/-- Concrete non-vacuity example for `depJoin_antiNA_project_exprs`. -/
example [LawfulDialect D] {t : D.Ty} :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let es : Exprs D (.row [t] :: .row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.depJoin .antiNA (.scan l) (.project (.scan r) es) c)
      (.depJoin .antiNA (.scan l) (.scan r) (c.subst (Sub.ofDepRightExprs es))) := by
  intro l r es c
  exact depJoin_antiNA_project_exprs [] (.scan l) (.scan r) es c
    (by simp [es, Exprs.errorFree, Expr.errorFree])
    (by simp [es, Exprs.deterministic, Expr.deterministic])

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
filter on `TRUE`), when `es` terminates or `c` cannot fail. -/
theorem depJoin_values [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (es : Exprs D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcond : Exprs.Terminates C es ∨ Expr.ErrorFree C c)
    (hcond₂ : Exprs.ErrorFree C es ∨ Expr.Terminates C c) :
    Equiv C (.depJoin .inner l (.values (.cons es .nil)) c)
      ((Plan.project l (Exprs.prependCols (Cols.id a) es)).filterUnlessTrue c) :=
  depJoin_inner_of_true C c
    (hcond.imp (fun ht M hM ρ => by
      simp only [eval, evalRows]
      exact Outcomes.diverge_not_mem_both (ht M hM ρ) (Outcomes.diverge_not_mem_pure _)
        (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)) id)
    (hcond₂.imp (fun hef M hM ρ => by
      simp only [eval, evalRows]
      exact Outcomes.error_not_mem_both (hef M hM ρ) (Outcomes.error_not_mem_pure _)
        (fun _ _ _ _ => Outcomes.error_not_mem_pure _)) id)
    (depJoin_values_true C l es)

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
            simp only [depJoinValues] at h
            split at h
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
              exact depJoin_values C l es c
                (hc.1.imp Exprs.terminates_sound Expr.errorFree_sound)
                (hc.2.imp Exprs.errorFree_sound Expr.terminates_sound)
            · cases h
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
the dependent join under every left row, and with one bag both see the same one,
when `r₁` does not diverge while `e` errors. -/
private theorem depJoinJoin_pure [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (b2 : Bag D b₂)
    (hcond : (∃ x, .diverge ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .err ∉ evalE M (.row y (.row x ρ)) e)
    (hcond₂ : (∃ x, .err ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .diverge ∉ evalE M (.row y (.row x ρ)) e) :
    depJoinJoinRhs M ρ l r₁ e (Outcomes.pure b2) = depJoinJoinLhs M ρ l r₁ e (Outcomes.pure b2) := by
  have hq : ∀ z, ((evalE M (.row z ρ) e.assocJoined).map truthOf).Nonempty :=
    fun z => evalE_map_truthOf_nonempty M _ _
  unfold depJoinJoinRhs depJoinJoinLhs
  simp only [Outcomes.both_pure_right]
  rw [eval_depJoin_inner_true, Outcomes.bind_assoc, Outcomes.map_bind]
  congr 1; funext bl
  rw [bind_join_evalBagMap bl (fun x => map_ne _ (eval_nonempty M _ r₁))
    (Φ := fun B => innerJoinBag B b2 fun z => (evalE M (.row z ρ) e.assocJoined).map truthOf)
    (fun B => evalBagFilter_nonempty _ hq)
    (fun ⟨x, hx⟩ B => error_not_mem_evalBagFilter fun z => by
      obtain ⟨xy₁, y₂, rfl⟩ : ∃ xy₁ y₂, z = Row.append xy₁ y₂ :=
        ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
      obtain ⟨x', y₁, rfl⟩ : ∃ x' y₁, xy₁ = Row.append x' y₁ :=
        ⟨(Row.split xy₁).1, (Row.split xy₁).2, (Row.append_split xy₁).symm⟩
      rw [evalE_assocJoined]
      exact Outcomes.error_not_mem_map (hcond ⟨x, by
        obtain ⟨r, hr, hrm⟩ := hx; cases r <;> cases hrm; exact hr⟩ x' (Row.append y₁ y₂)))
    (fun ⟨x, hx⟩ B => diverge_not_mem_evalBagFilter fun z => by
      obtain ⟨xy₁, y₂, rfl⟩ : ∃ xy₁ y₂, z = Row.append xy₁ y₂ :=
        ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
      obtain ⟨x', y₁, rfl⟩ : ∃ x' y₁, xy₁ = Row.append x' y₁ :=
        ⟨(Row.split xy₁).1, (Row.split xy₁).2, (Row.append_split xy₁).symm⟩
      rw [evalE_assocJoined]
      exact Outcomes.diverge_not_mem_map (hcond₂ ⟨x, by
        obtain ⟨r, hr, hrm⟩ := hx; cases r <;> cases hrm; exact hr⟩ x' (Row.append y₁ y₂)))
    fun Bs => innerJoinBag_join Bs b2 hq,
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
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (h₂ : Plan.ErrorFree C r₂) (ht₂ : Plan.Terminates C r₂)
    (hcond : Plan.Terminates C r₁ ∨ Expr.ErrorFree C e)
    (hcond₂ : Plan.ErrorFree C r₁ ∨ Expr.Terminates C e) :
    Refines C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) .trueLit)
      (.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))) := by
  intro M hM ρ
  rw [eval_depJoinJoin_lhs, eval_depJoinJoin_rhs]
  intro z hz
  obtain ⟨w, ⟨rx, hrx, ry, hry, hm⟩, rfl⟩ := hz
  cases ry with
  | err => exact absurd hry (h₂ M hM ρ)
  | diverge => exact absurd hry (ht₂ M hM ρ)
  | ok b2 =>
    have hz : w.map (Multiset.map fun r => r.select (Cols.assocLeft a b₁ b₂)) ∈
        depJoinJoinRhs M ρ l r₁ e (Outcomes.pure b2) :=
      ⟨w, ⟨rx, hrx, .ok b2, Set.mem_singleton _, hm⟩, rfl⟩
    rw [depJoinJoin_pure M ρ l r₁ e b2
      (fun ⟨x, hx⟩ x' y => by
        rcases hcond with ht | hef
        · exact absurd hx (ht M hM (.row x ρ))
        · exact hef M hM (.row y (.row x' ρ)))
      (fun ⟨x, hx⟩ x' y => by
        rcases hcond₂ with hef | ht
        · exact absurd hx (hef M hM (.row x ρ))
        · exact ht M hM (.row y (.row x' ρ)))] at hz
    exact depJoinJoinLhs_mono M ρ l r₁ e (Set.singleton_subset_iff.mpr hry) hz

/-- `depJoin_join_true` at `Equiv` when `r₂` is also deterministic: it then has one
bag, which both sides see. -/
theorem depJoin_join_true_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (h₂ : Plan.ErrorFree C r₂) (ht₂ : Plan.Terminates C r₂) (hd : Plan.Deterministic C r₂)
    (hcond : Plan.Terminates C r₁ ∨ Expr.ErrorFree C e)
    (hcond₂ : Plan.ErrorFree C r₁ ∨ Expr.Terminates C e) :
    Equiv C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) .trueLit)
      (.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))) := by
  intro M hM ρ
  show _ = _
  rw [eval_depJoinJoin_lhs, eval_depJoinJoin_rhs]
  obtain ⟨r, hr⟩ :=
    outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ r₂) (hd M hM ρ)
  cases r with
  | err => exact absurd (hr ▸ Set.mem_singleton _) (h₂ M hM ρ)
  | diverge => exact absurd (hr ▸ Set.mem_singleton _) (ht₂ M hM ρ)
  | ok b2 =>
    rw [hr]
    exact depJoinJoin_pure M ρ l r₁ e b2
      (fun ⟨x, hx⟩ x' y => by
        rcases hcond with ht | hef
        · exact absurd hx (ht M hM (.row x ρ))
        · exact hef M hM (.row y (.row x' ρ)))
      (fun ⟨x, hx⟩ x' y => by
        rcases hcond₂ with hef | ht
        · exact absurd hx (hef M hM (.row x ρ))
        · exact ht M hM (.row y (.row x' ρ)))

/-- An `inner` dependent join whose right side is an `inner` join `r₁ ⋈[e] r₂`, with
`r₂` not reading the left row, error-free, and terminating, is refined by the join of
`l ⋈dep[TRUE] r₁` with `r₂`, columns put back in order, under its condition `c`
(`filterUnlessTrue`, no filter on `TRUE`). See `depJoin_join_true`. -/
theorem depJoin_join [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ (b₁ ++ b₂)) :: Γ) D.boolTy)
    (h₂ : Plan.ErrorFree C r₂) (ht₂ : Plan.Terminates C r₂)
    (hcond1 : Plan.Terminates C r₁ ∨ Expr.ErrorFree C e)
    (hcond1₂ : Plan.ErrorFree C r₁ ∨ Expr.Terminates C e)
    (hcond2 : Plan.Terminates C (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.ErrorFree C c)
    (hcond2₂ : Plan.ErrorFree C (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.Terminates C c) :
    Refines C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c hcond2 hcond2₂ (depJoin_join_true C l r₁ r₂ e h₂ ht₂ hcond1 hcond1₂)

/-- `depJoin_join` at `Equiv` when `r₂` is also deterministic. -/
theorem depJoin_join_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ (b₁ ++ b₂)) :: Γ) D.boolTy)
    (h₂ : Plan.ErrorFree C r₂) (ht₂ : Plan.Terminates C r₂) (hd : Plan.Deterministic C r₂)
    (hcond1 : Plan.Terminates C r₁ ∨ Expr.ErrorFree C e)
    (hcond1₂ : Plan.ErrorFree C r₁ ∨ Expr.Terminates C e)
    (hcond2 : Plan.Terminates C (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.ErrorFree C c)
    (hcond2₂ : Plan.ErrorFree C (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.Terminates C c) :
    Equiv C (.depJoin .inner l (.join .inner r₁ (r₂.rename (Ren.weaken Γ (.row a))) e) c)
      ((Plan.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂ e.assocJoined)
        (Exprs.ofCols (Cols.assocLeft a b₁ b₂))).filterUnlessTrue c) :=
  depJoin_inner_of_true C c hcond2 hcond2₂ (depJoin_join_true_equiv C l r₁ r₂ e h₂ ht₂ hd hcond1 hcond1₂)

/-! ## `semi`, `anti`, `antiNA` joins on the right side -/

/-- Nonemptiness of `perLeftRow` when the right side is pure and the predicate is total. -/
private theorem perLeftRow_pure_nonempty {s t : Schema D} (k : DepKind) (br : Bag D t)
    {q : Row D s → Row D t → Outcomes (Option Bool)} (hq : ∀ x y, (q x y).Nonempty) (x : Row D s) :
    (perLeftRow k (fun _ => Outcomes.pure br) q x).Nonempty := by
  simp only [perLeftRow, Outcomes.bind_pure]
  obtain ⟨xs, hxs⟩ := Quot.exists_rep br
  obtain ⟨r, hr⟩ := Outcomes.bind_nonempty
    (evalListMap_nonempty (fun y => map_ne _ (hq x y)) xs)
    (fun ms => ⟨_, Set.mem_singleton _⟩)
  exact ⟨r, xs, hxs, hr⟩

/-- `evalPerLeftRow` over a sum of left bags sums each bag's `evalPerLeftRow`. -/
private theorem evalPerLeftRow_join {s t : Schema D} (k : DepKind) (Bs : Multiset (Bag D s))
    (br : Bag D t) {q : Row D s → Row D t → Outcomes (Option Bool)}
    (hq : ∀ x y, (q x y).Nonempty) :
    evalPerLeftRow k Bs.join (fun _ => Outcomes.pure br) q =
      (evalBagMap Bs fun B => evalPerLeftRow k B (fun _ => Outcomes.pure br) q).map Multiset.join := by
  simp only [evalPerLeftRow_eq]
  rw [evalBagMap_join Bs (perLeftRow_pure_nonempty k br hq), Outcomes.map_map,
    ← map_evalBagMap, Outcomes.map_map]
  congr 1; funext m
  simp only [Function.comp_apply]
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.join_zero, Multiset.map_zero]
  | cons a s ih => simp only [Multiset.join_cons, Multiset.map_cons, Multiset.join_add, ih]

/-- Nonemptiness of `evalPerLeftRow` when the right side is pure and the predicate is total. -/
private theorem evalPerLeftRow_pure_nonempty {s t : Schema D} (k : DepKind) (B : Bag D s)
    (br : Bag D t) {q : Row D s → Row D t → Outcomes (Option Bool)}
    (hq : ∀ x y, (q x y).Nonempty) :
    (evalPerLeftRow k B (fun _ => Outcomes.pure br) q).Nonempty := by
  rw [evalPerLeftRow_eq]
  exact map_ne _ (evalBagMap_nonempty B (perLeftRow_pure_nonempty k br hq))

/-- For `k ∈ {.semi, .anti, .antiNA}`, `evalPerLeftRow` on `b1.map (Row.append x)` with
`e.assocJoined` equals `evalPerLeftRow` on `b1` with `e`, prefixed by `x`. -/
private theorem evalPerLeftRow_filterKind_assoc (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a b₁ b₂ : Schema D} (k : DepKind) (hk : k = .semi ∨ k = .anti ∨ k = .antiNA)
    (x : Row D a) (b1 : Bag D b₁) (b2 : Bag D b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (hcast : ∀ s t, k.toJoin.out D s t = s) :
    hcast (a ++ b₁) b₂ ▸
      evalPerLeftRow k (b1.map (Row.append x)) (fun _ => Outcomes.pure b2) (fun z y =>
        (evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf) =
      (hcast b₁ b₂ ▸
        evalPerLeftRow k b1 (fun _ => Outcomes.pure b2) (fun y₁ y₂ =>
          (evalE M (.row (Row.append y₁ y₂) (.row x ρ)) e).map truthOf)).map
          (Multiset.map (Row.append x)) := by
  rcases hk with rfl | rfl | rfl <;>
  · simp only [evalPerLeftRow_eq, evalBagMap_map, map_join_evalBagMap]
    congr 1; apply evalBagMap_congr; intro y₁ _
    simp only [perLeftRow, Outcomes.bind_pure, map_overLists]
    congr 1; funext xs
    simp only [evalE_assocJoined, Outcomes.map_bind]
    congr 1; funext ms
    simp only [DepKind.joinRows]
    split <;>
    · simp only [pure, Except.pure, Except.map, Outcomes.ofExcept]
      show Outcomes.pure _ = Outcomes.map (Multiset.map x.append) (Outcomes.pure _)
      rw [Outcomes.map_pure]
      rfl

/-- Error-freedom of `evalPerLeftRow` for `.semi`/`.anti`/`.antiNA` when the
right bag is pure and the condition cannot error. -/
private theorem error_not_mem_evalPerLeftRow_filterKind {s t : Schema D} {k : DepKind}
    (hk : k = .semi ∨ k = .anti ∨ k = .antiNA) (B : Bag D s) (br : Bag D t)
    {q : Row D s → Row D t → Outcomes (Option Bool)} (hq : ∀ x y, .err ∉ q x y) :
    .err ∉ evalPerLeftRow k B (fun _ => Outcomes.pure br) q := by
  rw [evalPerLeftRow_eq]
  refine Outcomes.error_not_mem_map (error_not_mem_evalBagMap fun x => ?_)
  simp only [perLeftRow, Outcomes.bind_pure]
  rintro ⟨ys, _, herr⟩
  refine Outcomes.error_not_mem_bind
    (error_not_mem_evalListMap (fun y => Outcomes.error_not_mem_map (hq x y)) ys)
    (fun ms _ herr' => ?_) herr
  rcases hk with rfl | rfl | rfl <;>
    simp only [DepKind.joinRows] at herr' <;>
    split at herr' <;>
    simp only [pure, Except.pure, Except.map, Outcomes.ofExcept, Outcome.ofExcept,
      Set.mem_singleton_iff, reduceCtorEq] at herr'

/-- Helper for `depJoin_filterJoin_true` shared across `.semi`, `.anti`, `.antiNA`. -/
private theorem depJoin_filterJoin_pure [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b₁ b₂ : Schema D} (k : DepKind)
    (hk : k = .semi ∨ k = .anti ∨ k = .antiNA) (hcast : ∀ s t, k.toJoin.out D s t = s)
    (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) (b2 : Bag D b₂)
    (hcond : (∃ x, .diverge ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .err ∉ evalE M (.row y (.row x ρ)) e)
    (hcond₂ : (∃ x, .err ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .diverge ∉ evalE M (.row y (.row x ρ)) e) :
    (Outcomes.both (eval M ρ (.depJoin .inner l r₁ .trueLit)) (Outcomes.pure b2) fun B br =>
      hcast (a ++ b₁) b₂ ▸ evalPerLeftRow k B (fun _ => Outcomes.pure br) fun z y =>
        (evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf) =
    (eval M ρ l).bind fun bl => (evalBagMap bl fun x =>
      (Outcomes.both (eval M (.row x ρ) r₁) (Outcomes.pure b2) fun b1 br =>
        hcast b₁ b₂ ▸ evalPerLeftRow k b1 (fun _ => Outcomes.pure br) fun y₁ y₂ =>
          (evalE M (.row (Row.append y₁ y₂) (.row x ρ)) e).map truthOf).map
            (Multiset.map (Row.append x))).map Multiset.join := by
  have hq : ∀ z y, ((evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf).Nonempty :=
    fun _ _ => evalE_map_truthOf_nonempty M _ _
  have go : ∀ (k' : DepKind) (hk' : k' = .semi ∨ k' = .anti ∨ k' = .antiNA)
      (hc : ∀ s t, k'.toJoin.out D s t = s),
      (Outcomes.both (eval M ρ (.depJoin .inner l r₁ .trueLit)) (Outcomes.pure b2) fun B br =>
        hc (a ++ b₁) b₂ ▸ evalPerLeftRow k' B (fun _ => Outcomes.pure br) fun z y =>
          (evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf) =
      (eval M ρ l).bind fun bl => (evalBagMap bl fun x =>
        (Outcomes.both (eval M (.row x ρ) r₁) (Outcomes.pure b2) fun b1 br =>
          hc b₁ b₂ ▸ evalPerLeftRow k' b1 (fun _ => Outcomes.pure br) fun y₁ y₂ =>
            (evalE M (.row (Row.append y₁ y₂) (.row x ρ)) e).map truthOf).map
              (Multiset.map (Row.append x))).map Multiset.join := by
    intro k' hk' hc
    have hbody := fun x b1 => evalPerLeftRow_filterKind_assoc M ρ k' hk' x b1 b2 e hc
    rcases hk' with rfl | rfl | rfl <;>
    · simp only [Outcomes.both_pure_right]
      rw [eval_depJoin_inner_true, Outcomes.bind_assoc]
      congr 1; funext bl
      rw [bind_join_evalBagMap bl (fun x => map_ne _ (eval_nonempty M _ r₁))
        (fun B => evalPerLeftRow_pure_nonempty _ B b2 hq)
        (fun ⟨x, hx⟩ B => error_not_mem_evalPerLeftRow_filterKind
          (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          B b2 fun z y => by
            obtain ⟨x', y₁, rfl⟩ : ∃ x' y₁, z = Row.append x' y₁ :=
              ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
            rw [evalE_assocJoined]
            exact Outcomes.error_not_mem_map (hcond ⟨x, by
              obtain ⟨r, hr, hrm⟩ := hx; cases r <;> cases hrm; exact hr⟩ x' (Row.append y₁ y)))
        (fun ⟨x, hx⟩ B => diverge_not_mem_evalPerLeftRow _ B (fun _ => Outcomes.diverge_not_mem_pure _)
          fun z y => by
            obtain ⟨x', y₁, rfl⟩ : ∃ x' y₁, z = Row.append x' y₁ :=
              ⟨(Row.split z).1, (Row.split z).2, (Row.append_split z).symm⟩
            rw [evalE_assocJoined]
            exact Outcomes.diverge_not_mem_map (hcond₂ ⟨x, by
              obtain ⟨r, hr, hrm⟩ := hx; cases r <;> cases hrm; exact hr⟩ x' (Row.append y₁ y)))
        (fun Bs => evalPerLeftRow_join _ Bs b2 hq)]
      congr 1; apply evalBagMap_congr; intro x _
      rw [Outcomes.bind_map, Outcomes.map_bind]
      congr 1; funext b1
      exact hbody x b1
  exact go k hk hcast

/-- On `TRUE`, an `inner` dependent join whose right side is a `.semi`/`.anti`/`.antiNA` join
`r₁ ⋈[k, e] r₂` with `r₂` uncorrelated, error-free, and terminating is refined by
`(l ⋈dep[TRUE] r₁) ⋈[k, e'] r₂` (and equivalent when `r₂` is deterministic). -/
private theorem depJoin_filterJoin_rel [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b₁ b₂ : Schema D} (k : DepKind) (hk : k = .semi ∨ k = .anti ∨ k = .antiNA)
    (hcast : ∀ s t, k.toJoin.out D s t = s)
    (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁) (r₂ : Plan D Γ b₂)
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
    (h₂ : Plan.ErrorFree C r₂) (ht₂ : Plan.Terminates C r₂)
    (hcond : Plan.Terminates C r₁ ∨ Expr.ErrorFree C e)
    (hcond₂ : Plan.ErrorFree C r₁ ∨ Expr.Terminates C e) (g : Guarantee)
    (hg : g = .refines ∨ (g = .equiv ∧ Plan.Deterministic C r₂)) :
    ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ),
      Outcomes.Rel g
        ((eval M ρ l).bind fun bl => (evalBagMap bl fun x =>
          (Outcomes.both (eval M (.row x ρ) r₁) (eval M ρ r₂) fun b1 br =>
            hcast b₁ b₂ ▸ evalPerLeftRow k b1 (fun _ => Outcomes.pure br) fun y₁ y₂ =>
              (evalE M (.row (Row.append y₁ y₂) (.row x ρ)) e).map truthOf).map
                (Multiset.map (Row.append x))).map Multiset.join)
        (Outcomes.both (eval M ρ (.depJoin .inner l r₁ .trueLit)) (eval M ρ r₂) fun B br =>
          hcast (a ++ b₁) b₂ ▸ evalPerLeftRow k B (fun _ => Outcomes.pure br) fun z y =>
            (evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf) := by
  intro M hM ρ
  have hcond' : (∃ x, .diverge ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .err ∉ evalE M (.row y (.row x ρ)) e := by
    rintro ⟨x, hx⟩ x' y
    rcases hcond with ht | hef
    · exact absurd hx (ht M hM (.row x ρ))
    · exact hef M hM (.row y (.row x' ρ))
  have hcond₂' : (∃ x, .err ∈ eval M (.row x ρ) r₁) →
      ∀ x y, .diverge ∉ evalE M (.row y (.row x ρ)) e := by
    rintro ⟨x, hx⟩ x' y
    rcases hcond₂ with hef | ht
    · exact absurd hx (hef M hM (.row x ρ))
    · exact ht M hM (.row y (.row x' ρ))
  rcases hg with rfl | ⟨rfl, hd⟩
  · intro z hz
    obtain ⟨rx, hrx, ry, hry, hm⟩ := hz
    cases ry with
    | err => exact absurd hry (h₂ M hM ρ)
    | diverge => exact absurd hry (ht₂ M hM ρ)
    | ok b2 =>
      have hz' : z ∈ Outcomes.both (eval M ρ (.depJoin .inner l r₁ .trueLit)) (Outcomes.pure b2)
          fun B br => hcast (a ++ b₁) b₂ ▸ evalPerLeftRow k B (fun _ => Outcomes.pure br) fun z y =>
            (evalE M (.row (Row.append z y) ρ) e.assocJoined).map truthOf :=
        ⟨rx, hrx, .ok b2, Set.mem_singleton _, hm⟩
      rw [depJoin_filterJoin_pure M ρ k hk hcast l r₁ e b2 hcond' hcond₂'] at hz'
      exact Outcomes.Rel.bind (g := .refines) (Outcomes.Rel.refl _ _) (fun bl =>
        Outcomes.Rel.map _ (Outcomes.Rel.evalBagMap bl fun _ =>
          Outcomes.Rel.map _ (Outcomes.Rel.both (Outcomes.Rel.refl _ _)
            (Set.singleton_subset_iff.mpr hry) fun _ _ => Outcomes.Rel.refl _ _))) hz'
  · obtain ⟨r, hr⟩ :=
      outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ r₂) (hd M hM ρ)
    cases r with
    | err => exact absurd (hr ▸ Set.mem_singleton _) (h₂ M hM ρ)
    | diverge => exact absurd (hr ▸ Set.mem_singleton _) (ht₂ M hM ρ)
    | ok b2 =>
      show _ = _
      rw [hr]
      exact depJoin_filterJoin_pure M ρ k hk hcast l r₁ e b2 hcond' hcond₂'

/-- `depJoinJoin` is sound: with `r₂` uncorrelated and error-free on `.inner`, `.semi`, `.anti`,
or `.antiNA`, pushes the dependent join into `r₁` (`Refines`, or `Equiv` when `r₂` is
deterministic); on `.inner` when `r₂` cannot be pulled out and `r₁` is uncorrelated and error-free,
commutes the right side's join by `join_comm` (`Equiv`). -/
theorem depJoinJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinJoin p = some (q, g)) : Rel g C p q := by
  have hcomm : ∀ {a b₁ b₂ : Schema D} (l : Plan D Γ a) (r₁ : Plan D (.row a :: Γ) b₁)
      (r₂ : Plan D (.row a :: Γ) b₂) (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
      (c : Expr D (.row (a ++ (b₁ ++ b₂)) :: Γ) D.boolTy)
      {q' : Plan D Γ (a ++ (b₁ ++ b₂))} {g' : Guarantee},
      (match r₁.strengthen with
        | some r₁' =>
          if r₁'.errorFree then
            some (.depJoin .inner l (.project (.join .inner r₂ r₁ (e.rename (Ren.mapHead Col.swap)))
              (Exprs.ofCols (Cols.swap b₁ b₂))) c, .equiv)
          else none
        | none => none) = some (q', g') →
      Rel g' C (.depJoin .inner l (.join .inner r₁ r₂ e) c) q' := by
    intro a b₁ b₂ l r₁ r₂ e c q' g' h'
    cases hs₁ : r₁.strengthen with
    | none => rw [hs₁] at h'; cases h'
    | some r₁' =>
      rw [hs₁] at h'
      cases hef₁ : r₁'.errorFree with
      | false => simp only [hef₁, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h'
      | true =>
        simp only [hef₁, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact depJoin_congr .inner (Rel.refl _ C l) (join_comm r₁ r₂ e) (Expr.Rel.refl _ C c)
  have hjoinCond : ∀ {a b₁ b₂ : Schema D} (k' : JoinKind)
      (hk' : k' = .inner ∨ k' = .semi ∨ k' = .anti ∨ k' = .antiNA)
      (r₁ : Plan D (.row a :: Γ) b₁) (r₂' : Plan D Γ b₂)
      (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy)
      (c : Expr D (.row (a ++ k'.out D b₁ b₂) :: Γ) D.boolTy),
      r₂'.errorFree = true →
      ((r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
        ((r₁.terminates && e.terminates) || c.errorFree) &&
        ((r₁.errorFree && e.errorFree) || c.terminates)) = true →
      (Plan.Terminates C r₁ ∨ Expr.ErrorFree C e) ∧
      (Plan.ErrorFree C r₁ ∨ Expr.Terminates C e) ∧
      (Plan.Terminates C (.join k' r₁ (r₂'.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.ErrorFree C c) ∧
      (Plan.ErrorFree C (.join k' r₁ (r₂'.rename (Ren.weaken Γ (.row a))) e) ∨ Expr.Terminates C c) := by
    intro a b₁ b₂ k' hk' r₁ r₂' e c hef₂ hcond
    have hef₂_w : Plan.ErrorFree C (r₂'.rename (Ren.weaken Γ (.row a))) := by
      intro M hM ρ; cases ρ with
      | row x ρ' => rw [eval_weaken]; exact Plan.errorFree_sound hef₂ M hM ρ'
    have ht₂ : Plan.Terminates C (r₂'.rename (Ren.weaken Γ (.row a))) := by
      intro M hM ρ; cases ρ with
      | row x ρ' => rw [eval_weaken]; exact Plan.terminates_sound (r₂'.errorFree_terminates hef₂) M hM ρ'
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
    refine ⟨hcond.1.1.1.imp Plan.terminates_sound Expr.errorFree_sound,
      hcond.1.1.2.imp Plan.errorFree_sound Expr.terminates_sound, ?_, ?_⟩
    · rcases hcond.1.2 with ⟨ht1, hte⟩ | hce
      · refine Or.inl fun M hM ρ => ?_
        have hr₁ := Plan.terminates_sound ht1 M hM ρ
        have hr₂ := ht₂ M hM ρ
        have he : ∀ r, .diverge ∉ (evalE M (.row r ρ) e).map truthOf := fun r =>
          Outcomes.diverge_not_mem_map (Expr.terminates_sound hte M hM (.row r ρ))
        rcases hk' with rfl | rfl | rfl | rfl
        · exact Outcomes.diverge_not_mem_both hr₁ hr₂ fun bl br _ _ => diverge_not_mem_evalBagFilter he
        · exact Outcomes.diverge_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            diverge_not_mem_evalPerLeftRow .semi bl (fun _ => Outcomes.diverge_not_mem_pure _)
              fun x y => he (Row.append x y)
        · exact Outcomes.diverge_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            diverge_not_mem_evalPerLeftRow .anti bl (fun _ => Outcomes.diverge_not_mem_pure _)
              fun x y => he (Row.append x y)
        · exact Outcomes.diverge_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            diverge_not_mem_evalPerLeftRow .antiNA bl (fun _ => Outcomes.diverge_not_mem_pure _)
              fun x y => he (Row.append x y)
      · exact Or.inr (Expr.errorFree_sound hce)
    · rcases hcond.2 with ⟨hef1, hefe⟩ | hct
      · refine Or.inl fun M hM ρ => ?_
        have hr₁ := Plan.errorFree_sound hef1 M hM ρ
        have hr₂ := hef₂_w M hM ρ
        have he : ∀ r, .err ∉ (evalE M (.row r ρ) e).map truthOf := fun r =>
          Outcomes.error_not_mem_map (Expr.errorFree_sound hefe M hM (.row r ρ))
        rcases hk' with rfl | rfl | rfl | rfl
        · exact Outcomes.error_not_mem_both hr₁ hr₂ fun bl br _ _ => error_not_mem_evalBagFilter he
        · exact Outcomes.error_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            error_not_mem_evalPerLeftRow_filterKind (Or.inl rfl) bl br fun x y => he (Row.append x y)
        · exact Outcomes.error_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            error_not_mem_evalPerLeftRow_filterKind (Or.inr (Or.inl rfl)) bl br fun x y => he (Row.append x y)
        · exact Outcomes.error_not_mem_both hr₁ hr₂ fun bl br _ _ =>
            error_not_mem_evalPerLeftRow_filterKind (Or.inr (Or.inr rfl)) bl br fun x y => he (Row.append x y)
      · exact Or.inr (Expr.terminates_sound hct)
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
            dsimp only at h
            split at h
            · rename_i hguard
              have hef₂ : r₂'.errorFree = true := by
                simp only [Bool.and_eq_true] at hguard; exact hguard.1.1.1.1
              have hcond : ((r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
                  ((r₁.terminates && e.terminates) || c.errorFree) &&
                  ((r₁.errorFree && e.errorFree) || c.terminates)) = true := by
                simp only [Bool.and_eq_true] at hguard ⊢
                exact ⟨⟨⟨hguard.1.1.1.2, hguard.1.1.2⟩, hguard.1.2⟩, hguard.2⟩
              have hr₂ := Plan.rename_weaken_of_strengthen hs
              subst hr₂
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hc1, hc1₂, hc2, hc2₂⟩ := hjoinCond .inner (Or.inl rfl) r₁ r₂' e c hef₂ hcond
              have ht₂ := Plan.terminates_sound (C := C) (r₂'.errorFree_terminates hef₂)
              cases hdet : r₂'.deterministic with
              | true =>
                exact depJoin_join_equiv C l r₁ r₂' e c (Plan.errorFree_sound hef₂) ht₂
                  (Plan.deterministic_sound hdet) hc1 hc1₂ hc2 hc2₂
              | false =>
                exact depJoin_join C l r₁ r₂' e c (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ hc2 hc2₂
            · exact hcomm l r₁ r₂ e c h
          | none =>
            rw [hs] at h
            exact hcomm l r₁ r₂ e c h
        | semi =>
          simp only [depJoinJoin] at h
          cases hs : r₂.strengthen with
          | none => rw [hs] at h; cases h
          | some r₂' =>
            rw [hs] at h
            dsimp only at h
            split at h
            · rename_i hguard
              have hef₂ : r₂'.errorFree = true := by
                simp only [Bool.and_eq_true] at hguard; exact hguard.1.1.1.1
              have hcond : ((r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
                  ((r₁.terminates && e.terminates) || c.errorFree) &&
                  ((r₁.errorFree && e.errorFree) || c.terminates)) = true := by
                simp only [Bool.and_eq_true] at hguard ⊢
                exact ⟨⟨⟨hguard.1.1.1.2, hguard.1.1.2⟩, hguard.1.2⟩, hguard.2⟩
              have hr₂ := Plan.rename_weaken_of_strengthen hs
              subst hr₂
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hc1, hc1₂, hc2, hc2₂⟩ := hjoinCond .semi (Or.inr (Or.inl rfl)) r₁ r₂' e c hef₂ hcond
              have ht₂ := Plan.terminates_sound (C := C) (r₂'.errorFree_terminates hef₂)
              cases hdet : r₂'.deterministic with
              | true =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .semi (Or.inl rfl) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .equiv
                    (Or.inr ⟨rfl, Plan.deterministic_sound hdet⟩) M hM ρ
              | false =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .semi (Or.inl rfl) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .refines (Or.inl rfl) M hM ρ
            · cases h
        | anti =>
          simp only [depJoinJoin] at h
          cases hs : r₂.strengthen with
          | none => rw [hs] at h; cases h
          | some r₂' =>
            rw [hs] at h
            dsimp only at h
            split at h
            · rename_i hguard
              have hef₂ : r₂'.errorFree = true := by
                simp only [Bool.and_eq_true] at hguard; exact hguard.1.1.1.1
              have hcond : ((r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
                  ((r₁.terminates && e.terminates) || c.errorFree) &&
                  ((r₁.errorFree && e.errorFree) || c.terminates)) = true := by
                simp only [Bool.and_eq_true] at hguard ⊢
                exact ⟨⟨⟨hguard.1.1.1.2, hguard.1.1.2⟩, hguard.1.2⟩, hguard.2⟩
              have hr₂ := Plan.rename_weaken_of_strengthen hs
              subst hr₂
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hc1, hc1₂, hc2, hc2₂⟩ := hjoinCond .anti (Or.inr (Or.inr (Or.inl rfl))) r₁ r₂' e c hef₂ hcond
              have ht₂ := Plan.terminates_sound (C := C) (r₂'.errorFree_terminates hef₂)
              cases hdet : r₂'.deterministic with
              | true =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .anti (Or.inr (Or.inl rfl)) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .equiv
                    (Or.inr ⟨rfl, Plan.deterministic_sound hdet⟩) M hM ρ
              | false =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .anti (Or.inr (Or.inl rfl)) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .refines (Or.inl rfl) M hM ρ
            · cases h
        | antiNA =>
          simp only [depJoinJoin] at h
          cases hs : r₂.strengthen with
          | none => rw [hs] at h; cases h
          | some r₂' =>
            rw [hs] at h
            dsimp only at h
            split at h
            · rename_i hguard
              have hef₂ : r₂'.errorFree = true := by
                simp only [Bool.and_eq_true] at hguard; exact hguard.1.1.1.1
              have hcond : ((r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
                  ((r₁.terminates && e.terminates) || c.errorFree) &&
                  ((r₁.errorFree && e.errorFree) || c.terminates)) = true := by
                simp only [Bool.and_eq_true] at hguard ⊢
                exact ⟨⟨⟨hguard.1.1.1.2, hguard.1.1.2⟩, hguard.1.2⟩, hguard.2⟩
              have hr₂ := Plan.rename_weaken_of_strengthen hs
              subst hr₂
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hc1, hc1₂, hc2, hc2₂⟩ := hjoinCond .antiNA (Or.inr (Or.inr (Or.inr rfl))) r₁ r₂' e c hef₂ hcond
              have ht₂ := Plan.terminates_sound (C := C) (r₂'.errorFree_terminates hef₂)
              cases hdet : r₂'.deterministic with
              | true =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .antiNA (Or.inr (Or.inr rfl)) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .equiv
                    (Or.inr ⟨rfl, Plan.deterministic_sound hdet⟩) M hM ρ
              | false =>
                exact depJoin_inner_of_true C c hc2 hc2₂ fun M hM ρ => by
                  rw [eval_depJoin_inner_true]
                  simp only [eval, eval_weaken]
                  exact depJoin_filterJoin_rel C .antiNA (Or.inr (Or.inr rfl)) (fun _ _ => rfl) l r₁ r₂' e
                    (Plan.errorFree_sound hef₂) ht₂ hc1 hc1₂ .refines (Or.inl rfl) M hM ρ
            · cases h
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
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))

/-- `depJoin_project_exprs` on base tables, any expressions and any condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D) (u : D.Ty)
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .inner (.scan t₁) (.project (.scan t₂) (.cons (.lit none) .nil)) c)
      ((Plan.project (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit)
        (Exprs.prependCols ((Cols.id t₁.schema).map Col.inl)
          ((Exprs.cons (.lit none) .nil : Exprs D [.row t₂.schema, .row t₁.schema] [u]).rename Ren.merge))).filterUnlessTrue
          c) :=
  depJoin_project_exprs [] (.scan t₁) (.scan t₂) (.cons (.lit none) .nil) c
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))

/-- `depJoin_values` on a base table, a one-row `VALUES` and any condition. -/
example [LawfulDialect D] (t₁ : Table D) (u : D.Ty)
    (c : Expr D [.row (t₁.schema ++ [u])] D.boolTy) :
    Equiv (Γ := []) [] (.depJoin .inner (.scan t₁) (.values (.cons (.cons (.lit none) .nil) .nil)) c)
      ((Plan.project (.scan t₁) (Exprs.prependCols (Cols.id t₁.schema) (.cons (.lit none) .nil))).filterUnlessTrue c) :=
  depJoin_values [] (.scan t₁) (.cons (.lit none) .nil) c
    (Or.inl (Exprs.terminates_sound rfl)) (Or.inl (Exprs.errorFree_sound rfl))

/-- `depJoin_join` on base tables: a scan cannot fail. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c : Expr D [.row (t₁.schema ++ (t₂.schema ++ t₃.schema))] D.boolTy) :
    Refines (Γ := []) []
      (.depJoin .inner (.scan t₁)
        (.join .inner (.scan t₂) ((Plan.scan t₃).rename (Ren.weaken [] (.row t₁.schema))) .trueLit) c)
      ((Plan.project (.join .inner (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit) (.scan t₃)
        (Expr.trueLit (Γ := .row (t₂.schema ++ t₃.schema) :: .row t₁.schema :: [])).assocJoined)
        (Exprs.ofCols (Cols.assocLeft _ _ _))).filterUnlessTrue c) :=
  depJoin_join [] (.scan t₁) (.scan t₂) (.scan t₃) .trueLit c
    (Plan.errorFree_sound rfl) (Plan.terminates_sound rfl)
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))

/-- `depJoin_join_equiv` on base tables: a scan cannot fail and is deterministic. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c : Expr D [.row (t₁.schema ++ (t₂.schema ++ t₃.schema))] D.boolTy) :
    Equiv (Γ := []) []
      (.depJoin .inner (.scan t₁)
        (.join .inner (.scan t₂) ((Plan.scan t₃).rename (Ren.weaken [] (.row t₁.schema))) .trueLit) c)
      ((Plan.project (.join .inner (.depJoin .inner (.scan t₁) (.scan t₂) .trueLit) (.scan t₃)
        (Expr.trueLit (Γ := .row (t₂.schema ++ t₃.schema) :: .row t₁.schema :: [])).assocJoined)
        (Exprs.ofCols (Cols.assocLeft _ _ _))).filterUnlessTrue c) :=
  depJoin_join_equiv [] (.scan t₁) (.scan t₂) (.scan t₃) .trueLit c
    (Plan.errorFree_sound rfl) (Plan.terminates_sound rfl) (Plan.deterministic_sound rfl)
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))
    (Or.inl (Plan.terminates_sound rfl)) (Or.inl (Plan.errorFree_sound rfl))

end Sqlemma
