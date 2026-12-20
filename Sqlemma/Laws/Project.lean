module

public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Project

/-!
# Projection laws

Proves the projection laws of `SPEC.md` §12 step 6 and the soundness of the rules
in `Rewrite/Project.lean` (`SPEC.md` §6.5, §8.1):

* the identity projection (`project_id`): an equivalence;
* fusion of stacked projections (`project_fuse`, `project_fuse_equiv`): when the
  inner list is deterministic, an error-removing refinement, and an equivalence
  when it also cannot fail;
* pruning an inner projection to the columns an outer column list selects
  (`project_prune`, `project_prune_equiv`): fusion's special case, an
  equivalence already when the expressions it drops cannot fail;
* a projection through `UNION ALL` (`project_push_union`): an equivalence.

Fusion and pruning take `Exprs.Deterministic C es₁` explicitly because the
rewrite copies inner expressions into the outer list.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Errors and outcomes of an expression list -/

/-- An expression list fails only where one of its expressions fails. -/
private theorem exists_error_mem_get (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → .err ∈ evalEs M ρ es →
      ∃ (t : D.Ty) (c : Col ts t), .err ∈ evalE M ρ (es.get c)
  | _, .nil, h => by cases h
  | _, .cons _ es, h => by
    obtain ⟨rx, hrx, ry, hry, hm⟩ := h
    cases rx with
    | err => exact ⟨_, .here, hrx⟩
    | diverge =>
      cases ry with
      | err =>
        obtain ⟨t, c, hc⟩ := exists_error_mem_get M ρ es hry
        exact ⟨t, .there c, hc⟩
      | diverge => cases hm
      | ok _ => cases hm
    | ok _ =>
      cases ry with
      | err =>
        obtain ⟨t, c, hc⟩ := exists_error_mem_get M ρ es hry
        exact ⟨t, .there c, hc⟩
      | diverge => cases hm
      | ok _ => cases hm

/-- A selection from an expression list fails wherever a selected expression fails. -/
private theorem error_mem_evalEs_select [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D Γ ts) {t : D.Ty} {c : Col ts t}
    (he : .err ∈ evalE M ρ (es.get c)) :
    {us : Schema D} → (cs : Cols ts us) → cs.contains c = true →
      .err ∈ evalEs M ρ (es.select cs)
  | [], .nil, h => by cases h
  | _ :: _, .cons d ds, h => by
    simp only [Cols.contains, Bool.or_eq_true] at h
    rcases h with hd | hds
    · obtain rfl := Col.ty_eq_of_sameAs d c hd
      obtain rfl := Col.eq_of_sameAs d c hd
      obtain ⟨ry, hry⟩ := evalEs_nonempty M ρ (es.select ds)
      exact ⟨.err, he, ry, hry, by cases ry <;> first | rfl | exact Or.inl rfl⟩
    · obtain ⟨rx, hrx⟩ := evalE_nonempty M ρ (es.get d)
      exact ⟨rx, hrx, .err, error_mem_evalEs_select M ρ es he ds hds,
        by cases rx <;> first | rfl | exact Or.inl rfl⟩

/-- If every column of `es` has a non-error outcome, `es` has a non-error outcome
(either `.diverge` or `.ok`). -/
private theorem exists_nonErr_evalEs (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) →
    (∀ {t : D.Ty} (c : Col ts t), ∃ x ∈ evalE M ρ (es.get c), x ≠ .err) →
      ∃ r' ∈ evalEs M ρ es, r' ≠ .err
  | _, .nil, _ => ⟨.ok .nil, rfl, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
  | _, .cons _ es, h => by
    obtain ⟨rx, hrx, hne_x⟩ := h .here
    obtain ⟨ry, hry, hne_y⟩ := exists_nonErr_evalEs M ρ es fun c => h (.there c)
    cases rx with
    | err => exact absurd rfl hne_x
    | diverge =>
      cases ry with
      | err => exact absurd rfl hne_y
      | diverge =>
        exact ⟨.diverge, ⟨.diverge, hrx, .diverge, hry, rfl⟩,
          by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
      | ok _ =>
        exact ⟨.diverge, ⟨.diverge, hrx, .ok _, hry, rfl⟩,
          by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
    | ok v =>
      cases ry with
      | err => exact absurd rfl hne_y
      | diverge =>
        exact ⟨.diverge, ⟨.ok v, hrx, .diverge, hry, rfl⟩,
          by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
      | ok rs =>
        exact ⟨.ok (.cons v rs), Outcomes.ok_mem_both.mpr ⟨v, rs, hrx, hry, rfl⟩,
          by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩

/-- If an expression list does not diverge, none of its columns diverges. -/
private theorem diverge_not_mem_get_of_evalEs [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → .diverge ∉ evalEs M ρ es →
    ∀ {t : D.Ty} (c : Col ts t), .diverge ∉ evalE M ρ (es.get c)
  | [], .nil, _, _, c => nomatch c
  | _ :: _, .cons _e es, hnd, _, .here => fun hd =>
    hnd (Outcomes.diverge_mem_both_left (evalEs_nonempty M ρ es) hd)
  | _ :: _, .cons e es, hnd, _, .there c =>
    diverge_not_mem_get_of_evalEs M ρ es
      (fun hd => hnd (Outcomes.diverge_mem_both_right (evalE_nonempty M ρ e) hd)) c

/-- Selecting columns from a non-diverging expression list does not diverge. -/
private theorem diverge_not_mem_evalEs_select [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D Γ ts) (hnd : .diverge ∉ evalEs M ρ es) :
    {us : Schema D} → (cs : Cols ts us) → .diverge ∉ evalEs M ρ (es.select cs)
  | [], .nil => Outcomes.diverge_not_mem_pure _
  | _ :: _, .cons d ds =>
    Outcomes.diverge_not_mem_both (diverge_not_mem_get_of_evalEs M ρ es hnd d)
      (diverge_not_mem_evalEs_select M ρ es hnd ds) (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

/-- If a selection from a non-diverging `es` has a non-error outcome, every
selected column of `es` has a non-error outcome. -/
private theorem exists_nonErr_get_of_nonErr_mem_select [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D Γ ts) (hnd : .diverge ∉ evalEs M ρ es) {t : D.Ty} {c : Col ts t} :
    {us : Schema D} → (cs : Cols ts us) → {y : Outcome (Row D us)} →
    y ∈ evalEs M ρ (es.select cs) → y ≠ .err → cs.contains c = true →
      ∃ x ∈ evalE M ρ (es.get c), x ≠ .err
  | [], .nil, _, _, _, h => by cases h
  | _ :: _, .cons d ds, y, hy, hne, h => by
    obtain ⟨rx, hrx, ry, hry, hm⟩ := hy
    have hnd_x : rx ≠ .diverge := fun hd =>
      diverge_not_mem_get_of_evalEs M ρ es hnd d (hd ▸ hrx)
    have hnd_y : ry ≠ .diverge := fun hd =>
      diverge_not_mem_evalEs_select M ρ es hnd ds (hd ▸ hry)
    have hne_x : rx ≠ .err := by
      rintro rfl
      have : y = .err := by
        cases ry with
        | diverge => exact absurd rfl hnd_y
        | err => exact hm
        | ok _ => exact hm
      exact hne this
    have hne_y : ry ≠ .err := by
      rintro rfl
      have : y = .err := by
        cases rx with
        | diverge => exact absurd rfl hnd_x
        | err => exact hm
        | ok _ => exact hm
      exact hne this
    simp only [Cols.contains, Bool.or_eq_true] at h
    rcases h with hd | hds
    · obtain rfl := Col.ty_eq_of_sameAs d c hd
      obtain rfl := Col.eq_of_sameAs d c hd
      exact ⟨rx, hrx, hne_x⟩
    · exact exists_nonErr_get_of_nonErr_mem_select M ρ es hnd ds hry hne_y hds

/-! ## Fusion and pruning -/

/-- Both sides of `project_fuse`, related by `g` when `es₁` is deterministic and
terminating and either `g` removes errors or the fused list only fails wherever
`es₁` fails (and does not diverge on any row when `es₁` can fail). -/
private theorem project_fuse_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {s s' s'' : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s')
    (es₂ : Exprs D (.row s' :: Γ) s'')
    (hes₁_det : ∀ r, (evalEs M (.row r ρ) es₁).Subsingleton)
    (hes₁_term : ∀ r, .diverge ∉ evalEs M (.row r ρ) es₁) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ r, .err ∈ evalEs M (.row r ρ) es₁ →
      evalEs M (.row r ρ) (es₂.subst (Sub.ofExprs es₁)) = Outcomes.err ∧
        ∀ r', .diverge ∉ evalEs M (.row r' ρ) (es₂.subst (Sub.ofExprs es₁)))) :
    Outcomes.Rel g (eval M ρ (.project (.project p es₁) es₂))
      (eval M ρ (.project p (es₂.subst (Sub.ofExprs es₁)))) := by
  obtain ⟨G₁, k₁, hG₁, hk₁⟩ := exists_det_evalEs M ρ es₁ hes₁_det
  have hG₁_nd : ∀ x, G₁ x ≠ .diverge := fun x hd => hes₁_term x (by rw [hG₁ x, hd]; rfl)
  simp only [eval, Outcomes.bind_assoc, hG₁]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  have hnd : ¬ ∃ x ∈ b, G₁ x = .diverge := fun ⟨x, _, hd⟩ => hG₁_nd x hd
  have herr : (∃ x ∈ b, G₁ x = .err) →
      ((evalBagMap b fun x => {G₁ x}).bind fun b' =>
        evalBagMap b' fun y => evalEs M (.row y ρ) es₂) = Outcomes.err := fun h => by
    rw [evalBagMap_singleton b G₁ k₁ hk₁]
    simp only [h, hnd, ↓reduceIte, Outcomes.bind_err]
  refine Outcomes.Rel.of_eq_of_err
    (F := (∃ x ∈ b, G₁ x = .err) ∧
      evalBagMap b (fun x => evalEs M (.row x ρ) (es₂.subst (Sub.ofExprs es₁))) ≠ Outcomes.err)
    (fun hF => ?_) (fun hF => by rw [herr hF.1]; rfl) ?_
  · by_cases hGb : ∃ x ∈ b, G₁ x = .err
    · rw [herr hGb, not_and_not_right.mp hF hGb]
    · rw [evalBagMap_singleton b G₁ k₁ hk₁]
      simp only [hGb, hnd, ↓reduceIte, Outcomes.bind_pure, evalBagMap_map]
      refine evalBagMap_congr fun x hx => ?_
      have hne : G₁ x ≠ .err := fun he => hGb ⟨x, hx, he⟩
      have hmem : .ok (k₁ x) ∈ evalEs M (.row x ρ) es₁ := by
        rw [hG₁ x, hk₁ x hne (hG₁_nd x)]; rfl
      exact evalEs_subst M (SubAgrees.ofExprs M hmem (hes₁_det x)) es₂
  · refine hg.imp_right (And.imp_right fun hes ⟨⟨x, hx, hGx⟩, hne⟩ => hne ?_)
    obtain ⟨hxe, hnd_fused⟩ := hes x (by rw [hG₁ x, hGx]; rfl)
    exact evalBagMap_eq_err_of_mem
      (fun r => evalEs_nonempty M (.row r ρ) (es₂.subst (Sub.ofExprs es₁))) hnd_fused hx hxe

/-- Fusing stacked projections, `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, where
`es₂[es₁]` is `es₂.subst (Sub.ofExprs es₁)`, is an error-removing refinement
(`RefinesRemoveErr`) when `es₁` is deterministic and terminating: if the original
cannot fail, `es₁` succeeds on every row of `p`, where `es₂[es₁]` returns what
`es₂` returns on the projected row. The rewrite no longer evaluates an inner
expression that `es₂` does not read, or reads only where `CASE` or `COALESCE`
does not evaluate it, so an error of the original can disappear (`SPEC.md` §6.5).
Determinism of `es₁` is needed because the rewrite copies inner expressions into
`es₂`, and termination prevents dropping a diverging inner expression. -/
theorem project_fuse [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s s' s'' : Schema D}
    (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s') (es₂ : Exprs D (.row s' :: Γ) s'')
    (hes₁_det : Exprs.Deterministic C es₁) (hes₁_term : Exprs.Terminates C es₁) :
    RefinesRemoveErr C (.project (.project p es₁) es₂)
      (.project p (es₂.subst (Sub.ofExprs es₁))) :=
  fun M hM ρ => project_fuse_rel p es₁ es₂ (fun r => hes₁_det M hM (.row r ρ))
    (fun r => hes₁_term M hM (.row r ρ)) (Or.inl rfl)

/-- Fusing stacked projections, `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, is an
equivalence (`Equiv`) when the inner list `es₁` is semantically error-free,
deterministic, and terminating (`SPEC.md` §6.5). Without error-freedom this is
not an equivalence: an inner expression that fails on a row and that `es₂` does
not read makes the original fail and not the rewrite (`Tests/Project.lean`). -/
theorem project_fuse_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s s' s'' : Schema D}
    (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s') (es₂ : Exprs D (.row s' :: Γ) s'')
    (hes : Exprs.ErrorFree C es₁) (hes₁_det : Exprs.Deterministic C es₁)
    (hes₁_term : Exprs.Terminates C es₁) :
    Equiv C (.project (.project p es₁) es₂) (.project p (es₂.subst (Sub.ofExprs es₁))) :=
  fun M hM ρ => project_fuse_rel p es₁ es₂ (fun r => hes₁_det M hM (.row r ρ))
    (fun r => hes₁_term M hM (.row r ρ))
    (Or.inr ⟨rfl, fun r he => absurd he (hes M hM (.row r ρ))⟩)

/-- Pruning an inner projection to the columns an outer column list selects,
`π[cs](π[es](p)) → π[es.select cs](p)`, is an error-removing refinement
(`RefinesRemoveErr`) when `es` is deterministic and terminating: it is
`project_fuse` on a column list (`Exprs.ofCols_subst_ofExprs`). An expression of
`es` that `cs` does not select is no longer evaluated (`SPEC.md` §6.5). -/
theorem project_prune [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s ts us : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts) (cs : Cols ts us)
    (hes_det : Exprs.Deterministic C es) (hes_term : Exprs.Terminates C es) :
    RefinesRemoveErr C (.project (.project p es) (Exprs.ofCols cs)) (.project p (es.select cs)) := by
  rw [← Exprs.ofCols_subst_ofExprs es cs]
  exact project_fuse p es _ hes_det hes_term

/-- Pruning an inner projection to the columns an outer column list selects,
`π[cs](π[es](p)) → π[es.select cs](p)`, is an equivalence (`Equiv`) when `es` is
deterministic and terminating, and every expression of `es` that `cs` does not
select is semantically error-free (`SPEC.md` §6.5). Selected expressions may
fail: they fail on both sides. This is finer than `project_fuse_equiv`, which
asks it of every expression of `es`. Without it this is not an equivalence: a
dropped expression that fails makes the original fail and not the rewrite
(`Tests/Project.lean`). -/
theorem project_prune_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s ts us : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts) (cs : Cols ts us)
    (hdrop : ∀ {t : D.Ty} (c : Col ts t), cs.contains c = false → Expr.ErrorFree C (es.get c))
    (hes_det : Exprs.Deterministic C es) (hes_term : Exprs.Terminates C es) :
    Equiv C (.project (.project p es) (Exprs.ofCols cs)) (.project p (es.select cs)) := by
  intro M hM ρ
  -- Where `es` fails, its determinism forces it to only fail, and since no dropped
  -- column can fail, the selected columns can only fail as well.
  have hes : ∀ r, .err ∈ evalEs M (.row r ρ) es →
      evalEs M (.row r ρ) ((Exprs.ofCols cs).subst (Sub.ofExprs es)) = Outcomes.err ∧
        ∀ r', .diverge ∉ evalEs M (.row r' ρ) ((Exprs.ofCols cs).subst (Sub.ofExprs es)) := by
    intro r he
    rw [Exprs.ofCols_subst_ofExprs]
    refine ⟨?_, fun r' => diverge_not_mem_evalEs_select M (.row r' ρ) es (hes_term M hM (.row r' ρ)) cs⟩
    ext y
    simp only [Outcomes.err, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hall : ∀ {t : D.Ty} (c : Col ts t), ∃ x ∈ evalE M (.row r ρ) (es.get c), x ≠ .err := by
        intro t c
        cases hcs : cs.contains c with
        | true =>
          exact exists_nonErr_get_of_nonErr_mem_select M (.row r ρ) es (hes_term M hM (.row r ρ)) cs hy hne hcs
        | false =>
          obtain ⟨x, hx⟩ := evalE_nonempty M (.row r ρ) (es.get c)
          exact ⟨x, hx, fun heq => hdrop c hcs M hM (.row r ρ) (heq ▸ hx)⟩
      obtain ⟨r₀, hr₀, hr₀_ne⟩ := exists_nonErr_evalEs M (.row r ρ) es hall
      exact hr₀_ne (hes_det M hM (.row r ρ) hr₀ he)
    · rintro rfl
      obtain ⟨t, c, hc⟩ := exists_error_mem_get M (.row r ρ) es he
      cases hcs : cs.contains c with
      | false => exact absurd hc (hdrop c hcs M hM (.row r ρ))
      | true => exact error_mem_evalEs_select M (.row r ρ) es hc cs hcs
  have h := project_fuse_rel (M := M) (ρ := ρ) p es (Exprs.ofCols cs)
    (fun r => hes_det M hM (.row r ρ)) (fun r => hes_term M hM (.row r ρ)) (Or.inr ⟨rfl, hes⟩)
  rwa [Exprs.ofCols_subst_ofExprs] at h

/-! ## Identity and `UNION ALL` -/

/-- Dropping the identity projection, `π[c₀, …, cₙ](p) → p`, where the list
selects every column of `p` in order, is an equivalence (`Equiv`): column
references cannot fail, and the projection returns each row unchanged
(`SPEC.md` §6.5). -/
theorem project_id {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Equiv C (.project p (Exprs.ofCols (Cols.id s))) p := by
  intro M _ ρ
  show eval M ρ p = eval M ρ (.project p (Exprs.ofCols (Cols.id s)))
  rw [eval_project_ofCols]
  simp only [Row.select_id]
  ext r
  constructor
  · intro hr
    refine ⟨r, hr, ?_⟩
    cases r <;> simp only [Outcome.map, Multiset.map_id']
  · rintro ⟨x, hx, rfl⟩
    cases x <;> simpa only [Outcome.map, Multiset.map_id'] using hx

/-- Pushing a projection into both inputs of a `UNION ALL`,
`π[es](l ∪ r) → π[es](l) ∪ π[es](r)`, is an equivalence (`Equiv`) when `es` is
error-free and terminating, both inputs are error-free and terminating, or both
inputs and `es` all terminate (`SPEC.md` §6.5). -/
theorem project_push_union [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (l r : Plan D Γ s) (es : Exprs D (.row s :: Γ) s')
    (hcond : (Exprs.ErrorFree C es ∧ Exprs.Terminates C es) ∨
      (Plan.ErrorFree C l ∧ Plan.Terminates C l ∧ Plan.ErrorFree C r ∧ Plan.Terminates C r) ∨
      (Plan.Terminates C l ∧ Plan.Terminates C r ∧ Exprs.Terminates C es)) :
    Equiv C (.project (.setOp .union true l r) es)
      (.setOp .union true (.project l es) (.project r es)) := by
  intro M hM ρ
  have hM' : ∀ b : Bag D s, (evalBagMap b fun x => evalEs M (.row x ρ) es).Nonempty :=
    fun b => evalBagMap_nonempty b fun x => evalEs_nonempty M (.row x ρ) es
  have hLd : .diverge ∈ eval M ρ l → ∀ br, .ok br ∈ eval M ρ r →
      .err ∉ evalBagMap br fun x => evalEs M (.row x ρ) es := by
    intro hdl _ _
    rcases hcond with ⟨hef, _⟩ | ⟨_, htl, _, _⟩ | ⟨htl, _, _⟩
    · exact error_not_mem_evalBagMap fun x => hef M hM (.row x ρ)
    · exact absurd hdl (htl M hM ρ)
    · exact absurd hdl (htl M hM ρ)
  have hLe : .err ∈ eval M ρ l → ∀ br, .ok br ∈ eval M ρ r →
      .diverge ∉ evalBagMap br fun x => evalEs M (.row x ρ) es := by
    intro hel _ _
    rcases hcond with ⟨_, het⟩ | ⟨hlef, _, _, _⟩ | ⟨_, _, het⟩
    · exact diverge_not_mem_evalBagMap fun x => het M hM (.row x ρ)
    · exact absurd hel (hlef M hM ρ)
    · exact diverge_not_mem_evalBagMap fun x => het M hM (.row x ρ)
  have hRd : .diverge ∈ eval M ρ r → ∀ bl, .ok bl ∈ eval M ρ l →
      .err ∉ evalBagMap bl fun x => evalEs M (.row x ρ) es := by
    intro hdr _ _
    rcases hcond with ⟨hef, _⟩ | ⟨_, _, _, htr⟩ | ⟨_, htr, _⟩
    · exact error_not_mem_evalBagMap fun x => hef M hM (.row x ρ)
    · exact absurd hdr (htr M hM ρ)
    · exact absurd hdr (htr M hM ρ)
  have hRe : .err ∈ eval M ρ r → ∀ bl, .ok bl ∈ eval M ρ l →
      .diverge ∉ evalBagMap bl fun x => evalEs M (.row x ρ) es := by
    intro her _ _
    rcases hcond with ⟨_, het⟩ | ⟨_, _, href, _⟩ | ⟨_, _, het⟩
    · exact diverge_not_mem_evalBagMap fun x => het M hM (.row x ρ)
    · exact absurd her (href M hM ρ)
    · exact diverge_not_mem_evalBagMap fun x => het M hM (.row x ρ)
  simp only [Outcomes.Rel, eval, ↓reduceIte, Outcomes.bind_both, Outcomes.bind_pure,
    Outcomes.both_bind_bind _ hM' hM' hLd hLe hRd hRe]
  congr 1; funext bl br
  exact (evalBagMap_add bl br fun x => evalEs_nonempty M (.row x ρ) es).symm

/-! ## Rule soundness -/

/-- Soundness of `projectId`. -/
theorem projectId_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectId p = some (q, g)) :
    Rel g C p q := by
  unfold projectId at h
  split at h
  · split at h
    · rename_i cs hcs
      split at h
      · rename_i hs
        subst hs
        obtain ⟨hid, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        rw [← Exprs.ofCols_of_asCols _ hcs, Cols.eq_of_sameAs cs _ hid]
        exact project_id _
      · cases h
    · cases h
  · cases h

/-- Soundness of `projectFuse`. -/
theorem projectFuse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectFuse p = some (q, g)) :
    Rel g C p q := by
  unfold projectFuse at h
  split at h
  · rename_i p₀ es₁ es₂
    split at h
    · rename_i hdet
      dsimp only at h
      obtain ⟨_, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      have hd := Exprs.deterministic_sound (C := C) hdet
      have ht := Exprs.terminates_sound (C := C) (es₁.deterministic_terminates hdet)
      by_cases hes : es₁.errorFree = true
      · simp only [hes]
        exact project_fuse_equiv p₀ es₁ es₂ (Exprs.errorFree_sound hes) hd ht
      · simp only [hes]
        exact project_fuse p₀ es₁ es₂ hd ht
    · cases h
  · cases h

/-- Soundness of `projectPrune`. -/
theorem projectPrune_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : projectPrune p = some (q, g)) :
    Rel g C p q := by
  unfold projectPrune at h
  split at h
  · rename_i p₀ es es₂
    split at h
    · rename_i cs hcs
      obtain ⟨hdet, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      have hd := Exprs.deterministic_sound (C := C) hdet
      have ht := Exprs.terminates_sound (C := C) (es.deterministic_terminates hdet)
      rw [← Exprs.ofCols_of_asCols _ hcs]
      by_cases hef : (es.errorFreeExcept fun c => cs.contains c) = true
      · simp only [hef]
        exact project_prune_equiv p₀ es cs (fun c hc => Exprs.errorFreeExcept_sound hef c hc) hd ht
      · simp only [hef]
        exact project_prune p₀ es cs hd ht
    · cases h
  · cases h

/-- Soundness of `projectPushUnion`. -/
theorem projectPushUnion_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPushUnion p = some (q, g)) :
    Rel g C p q := by
  unfold projectPushUnion at h
  split at h
  · rename_i l r es
    obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
    rcases hcond with (hef | ⟨hlef, href⟩) | ⟨⟨hlt, hrt⟩, het⟩
    · exact project_push_union l r es (Or.inl ⟨Exprs.errorFree_sound hef,
        Exprs.terminates_sound (es.errorFree_terminates hef)⟩)
    · exact project_push_union l r es (Or.inr (Or.inl ⟨Plan.errorFree_sound hlef,
        Plan.terminates_sound (l.errorFree_terminates hlef), Plan.errorFree_sound href,
        Plan.terminates_sound (r.errorFree_terminates href)⟩))
    · exact project_push_union l r es (Or.inr (Or.inr ⟨Plan.terminates_sound hlt,
        Plan.terminates_sound hrt, Exprs.terminates_sound het⟩))
  · cases h

/-! ## Pulling a column projection out of an inner join -/

private theorem row_select_map_inl {a b : Schema D} (rl : Row D a) (rr : Row D b) :
    {ts : Schema D} → (cols : Cols a ts) →
      (Row.append rl rr).select (cols.map Col.inl) = rl.select cols
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Cols.map, Row.select, Row.get_append_inl, row_select_map_inl rl rr cs]

private theorem row_select_map_inr {a b : Schema D} (rl : Row D a) (rr : Row D b) :
    {ts : Schema D} → (cols : Cols b ts) →
      (Row.append rl rr).select (cols.map Col.inr) = rr.select cols
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Cols.map, Row.select, Row.get_append_inr, row_select_map_inr rl rr cs]

private theorem row_select_append_left {a a' b : Schema D} (cols : Cols a a')
    (rl : Row D a) (rr : Row D b) :
    (Row.append rl rr).select ((cols.map Col.inl).append ((Cols.id b).map Col.inr)) =
      Row.append (rl.select cols) rr := by
  rw [Row.select_append, row_select_map_inl, row_select_map_inr, Row.select_id]

private theorem row_select_append_right {a b b' : Schema D} (cols : Cols b b')
    (rl : Row D a) (rr : Row D b) :
    (Row.append rl rr).select (((Cols.id a).map Col.inl).append (cols.map Col.inr)) =
      Row.append rl (rr.select cols) := by
  rw [Row.select_append, row_select_map_inl, row_select_map_inr, Row.select_id]

private theorem get_append_selectLeft {a a' b : Schema D} (cols : Cols a a')
    (rl : Row D a) (rr : Row D b) {t : D.Ty} (c : Col (a' ++ b) t) :
    (Row.append rl rr).get (Col.selectLeft cols c) = (Row.append (rl.select cols) rr).get c := by
  simp only [Col.selectLeft]
  cases hs : Col.split c with
  | inl ca =>
    rw [← Col.eq_inl_of_split c hs, Row.get_append_inl, Row.get_append_inl, Row.get_select]
  | inr cb =>
    rw [← Col.eq_inr_of_split c hs, Row.get_append_inr, Row.get_append_inr]

private theorem get_append_selectRightJoin {a b b' : Schema D} (cols : Cols b b')
    (rl : Row D a) (rr : Row D b) {t : D.Ty} (c : Col (a ++ b') t) :
    (Row.append rl rr).get (Col.selectRightJoin cols c) = (Row.append rl (rr.select cols)).get c := by
  simp only [Col.selectRightJoin]
  cases hs : Col.split c with
  | inl ca =>
    rw [← Col.eq_inl_of_split c hs, Row.get_append_inl, Row.get_append_inl]
  | inr cb =>
    rw [← Col.eq_inr_of_split c hs, Row.get_append_inr, Row.get_append_inr, Row.get_select]

/-- Pulling a column-only projection out of the left input of an inner join is
unconditionally an equivalence (`Equiv`). -/
theorem project_pull_join_left {C : List (Constraint D)} {Γ : Ctx D} {a a' b : Schema D}
    (l : Plan D Γ a) (cols : Cols a a') (r : Plan D Γ b)
    (c : Expr D (.row (a' ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.join .inner (.project l (Exprs.ofCols cols)) r c)
      (.project
        (.join .inner l r (c.rename (Ren.mapHead (Col.selectLeft cols))))
        (Exprs.ofCols ((cols.map Col.inl).append ((Cols.id b).map Col.inr)))) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_project_ofCols,
    Outcomes.map_both, Outcomes.both_map_left]
  congr 1; funext bl br
  rw [evalBagFilter_map, Outcomes.map_map]
  have hcomp : ((Multiset.map fun row : Row D (a ++ b) =>
        row.select ((cols.map Col.inl).append ((Cols.id b).map Col.inr))) ∘
      Multiset.map fun xy : Row D a × Row D b => Row.append xy.1 xy.2) =
      Multiset.map fun xy : Row D a × Row D b => Row.append (xy.1.select cols) xy.2 := by
    funext s
    simp only [Function.comp_def, Multiset.map_map]
    congr 1; funext xy
    exact row_select_append_left cols xy.1 xy.2
  rw [hcomp]
  have hpred : (fun xy : Row D a × Row D b =>
      (evalE M (.row (Row.append xy.1 xy.2) ρ) (c.rename (Ren.mapHead (Col.selectLeft cols)))).map
        truthOf) =
      (fun xy : Row D a × Row D b =>
        (evalE M (.row (Row.append (xy.1.select cols) xy.2) ρ) c).map truthOf) := by
    funext xy
    rw [evalE_rename M (RenAgrees.mapHead (Col.selectLeft cols) ρ
      (get_append_selectLeft cols xy.1 xy.2)) c]
  rw [hpred,
    ← evalBagFilter_map (bl.product br) (fun xy => Row.append (xy.1.select cols) xy.2)
      (fun xy => (evalE M (.row xy ρ) c).map truthOf)]
  congr 1
  simp only [Multiset.product, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
    Function.comp_def]

/-- Pulling a column-only projection out of the right input of an inner join is
unconditionally an equivalence (`Equiv`). -/
theorem project_pull_join_right {C : List (Constraint D)} {Γ : Ctx D} {a b b' : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (cols : Cols b b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    Equiv C
      (.join .inner l (.project r (Exprs.ofCols cols)) c)
      (.project
        (.join .inner l r (c.rename (Ren.mapHead (Col.selectRightJoin cols))))
        (Exprs.ofCols (((Cols.id a).map Col.inl).append (cols.map Col.inr)))) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_project_ofCols,
    Outcomes.map_both, Outcomes.both_map_right]
  congr 1; funext bl br
  rw [evalBagFilter_map, Outcomes.map_map]
  have hcomp : ((Multiset.map fun row : Row D (a ++ b) =>
        row.select (((Cols.id a).map Col.inl).append (cols.map Col.inr))) ∘
      Multiset.map fun xy : Row D a × Row D b => Row.append xy.1 xy.2) =
      Multiset.map fun xy : Row D a × Row D b => Row.append xy.1 (xy.2.select cols) := by
    funext s
    simp only [Function.comp_def, Multiset.map_map]
    congr 1; funext xy
    exact row_select_append_right cols xy.1 xy.2
  rw [hcomp]
  have hpred : (fun xy : Row D a × Row D b =>
      (evalE M (.row (Row.append xy.1 xy.2) ρ) (c.rename (Ren.mapHead (Col.selectRightJoin cols)))).map
        truthOf) =
      (fun xy : Row D a × Row D b =>
        (evalE M (.row (Row.append xy.1 (xy.2.select cols)) ρ) c).map truthOf) := by
    funext xy
    rw [evalE_rename M (RenAgrees.mapHead (Col.selectRightJoin cols) ρ
      (get_append_selectRightJoin cols xy.1 xy.2)) c]
  rw [hpred,
    ← evalBagFilter_map (bl.product br) (fun xy => Row.append xy.1 (xy.2.select cols))
      (fun xy => (evalE M (.row xy ρ) c).map truthOf)]
  congr 1
  simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]

/-- Soundness of `projectPullJoinLeft`. -/
theorem projectPullJoinLeft_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPullJoinLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      cases l with
      | project l' es =>
        simp only [projectPullJoinLeft] at h
        cases hcols : es.asCols with
        | none => simp only [hcols] at h; cases h
        | some cols =>
          simp only [hcols, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [← Exprs.ofCols_of_asCols es hcols]
          exact project_pull_join_left l' cols r c
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- Soundness of `projectPullJoinRight`. -/
theorem projectPullJoinRight_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPullJoinRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      cases r with
      | project r' es =>
        simp only [projectPullJoinRight] at h
        cases hcols : es.asCols with
        | none => simp only [hcols] at h; cases h
        | some cols =>
          simp only [hcols, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [← Exprs.ofCols_of_asCols es hcols]
          exact project_pull_join_right l r' cols c
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem evalBagMap_post_map {α β γ : Type} (b : Multiset α) (f : α → Outcomes β)
    (k : β → γ) :
    (evalBagMap b f).map (Multiset.map k) = evalBagMap b fun x => (f x).map k := by
  induction b using Multiset.induction_on with
  | empty =>
    rw [evalBagMap_zero, evalBagMap_zero, Outcomes.map_pure, Multiset.map_zero]
  | cons x xs ih =>
    rw [evalBagMap_cons, evalBagMap_cons, Outcomes.map_both, ← ih, Outcomes.both_map_left,
      Outcomes.both_map_right]
    congr 1; funext y ys
    rw [Outcomes.map_pure, Multiset.map_cons]

/-- Pulling a column-only projection out of the left input of a semi-join is
unconditionally an equivalence (`Equiv`). -/
theorem project_pull_semi_left {C : List (Constraint D)} {Γ : Ctx D} {a a' b : Schema D}
    (l : Plan D Γ a) (cols : Cols a a') (r : Plan D Γ b)
    (c : Expr D (.row (a' ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.join .semi (.project l (Exprs.ofCols cols)) r c)
      (.project
        (.join .semi l r (c.rename (Ren.mapHead (Col.selectLeft cols))))
        (Exprs.ofCols cols)) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  rw [eval_project_ofCols]
  symm
  show Outcomes.both (eval M ρ (.project l (Exprs.ofCols cols))) (eval M ρ r)
      (fun bl br => evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf) =
    (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) (c.rename (Ren.mapHead (Col.selectLeft cols)))).map
          truthOf).map (Multiset.map fun row => row.select cols)
  rw [eval_project_ofCols, Outcomes.map_both, Outcomes.both_map_left]
  congr 1; funext bl br
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq, evalBagMap_map, Outcomes.map_map]
  have hjoin : ((Multiset.map fun row : Row D a => row.select cols) ∘ Multiset.join) =
      (Multiset.join ∘ Multiset.map (Multiset.map fun row : Row D a => row.select cols)) := by
    funext bs
    simp only [Function.comp_def, Multiset.map_join]
  rw [hjoin, ← Outcomes.map_map, evalBagMap_post_map]
  congr 1
  apply evalBagMap_congr
  intro x _
  simp only [perLeftRow, Outcomes.bind_pure]
  rw [map_overLists]
  congr 1; funext ys
  rw [Outcomes.map_bind]
  have hpred : (fun y : Row D b =>
      Outcomes.map (fun t => (y, t))
        ((evalE M (.row (Row.append (x.select cols) y) ρ) c).map truthOf)) =
      (fun y : Row D b =>
        Outcomes.map (fun t => (y, t))
          ((evalE M (.row (Row.append x y) ρ) (c.rename (Ren.mapHead (Col.selectLeft cols)))).map
            truthOf)) := by
    funext y
    rw [evalE_rename M (RenAgrees.mapHead (Col.selectLeft cols) ρ
      (get_append_selectLeft cols x y)) c]
  rw [hpred]
  congr 1; funext ms
  simp only [DepKind.joinRows]
  split <;>
  · change Outcomes.pure (Multiset.ofList _) =
      (Outcomes.pure (Multiset.ofList _)).map (Multiset.map fun row : Row D a => row.select cols)
    rw [Outcomes.map_pure]
    rfl

/-- Pulling a column-only projection out of the left input of an anti-join is
unconditionally an equivalence (`Equiv`). -/
theorem project_pull_anti_left {C : List (Constraint D)} {Γ : Ctx D} {a a' b : Schema D}
    (l : Plan D Γ a) (cols : Cols a a') (r : Plan D Γ b)
    (c : Expr D (.row (a' ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.join .anti (.project l (Exprs.ofCols cols)) r c)
      (.project
        (.join .anti l r (c.rename (Ren.mapHead (Col.selectLeft cols))))
        (Exprs.ofCols cols)) := by
  intro M _ ρ
  simp only [Outcomes.Rel]
  rw [eval_project_ofCols]
  symm
  show Outcomes.both (eval M ρ (.project l (Exprs.ofCols cols))) (eval M ρ r)
      (fun bl br => evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf) =
    (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) (c.rename (Ren.mapHead (Col.selectLeft cols)))).map
          truthOf).map (Multiset.map fun row => row.select cols)
  rw [eval_project_ofCols, Outcomes.map_both, Outcomes.both_map_left]
  congr 1; funext bl br
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq, evalBagMap_map, Outcomes.map_map]
  have hjoin : ((Multiset.map fun row : Row D a => row.select cols) ∘ Multiset.join) =
      (Multiset.join ∘ Multiset.map (Multiset.map fun row : Row D a => row.select cols)) := by
    funext bs
    simp only [Function.comp_def, Multiset.map_join]
  rw [hjoin, ← Outcomes.map_map, evalBagMap_post_map]
  congr 1
  apply evalBagMap_congr
  intro x _
  simp only [perLeftRow, Outcomes.bind_pure]
  rw [map_overLists]
  congr 1; funext ys
  rw [Outcomes.map_bind]
  have hpred : (fun y : Row D b =>
      Outcomes.map (fun t => (y, t))
        ((evalE M (.row (Row.append (x.select cols) y) ρ) c).map truthOf)) =
      (fun y : Row D b =>
        Outcomes.map (fun t => (y, t))
          ((evalE M (.row (Row.append x y) ρ) (c.rename (Ren.mapHead (Col.selectLeft cols)))).map
            truthOf)) := by
    funext y
    rw [evalE_rename M (RenAgrees.mapHead (Col.selectLeft cols) ρ
      (get_append_selectLeft cols x y)) c]
  rw [hpred]
  congr 1; funext ms
  simp only [DepKind.joinRows]
  split <;>
  · change Outcomes.pure (Multiset.ofList _) =
      (Outcomes.pure (Multiset.ofList _)).map (Multiset.map fun row : Row D a => row.select cols)
    rw [Outcomes.map_pure]
    rfl

/-- Soundness of `projectPullSemiAntiLeft`. -/
theorem projectPullSemiAntiLeft_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : projectPullSemiAntiLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | semi =>
      cases l with
      | project l' es =>
        simp only [projectPullSemiAntiLeft] at h
        cases hcols : es.asCols with
        | none => simp only [hcols] at h; cases h
        | some cols =>
          simp only [hcols, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [← Exprs.ofCols_of_asCols es hcols]
          exact project_pull_semi_left l' cols r c
      | _ => cases h
    | anti =>
      cases l with
      | project l' es =>
        simp only [projectPullSemiAntiLeft] at h
        cases hcols : es.asCols with
        | none => simp only [hcols] at h; cases h
        | some cols =>
          simp only [hcols, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [← Exprs.ofCols_of_asCols es hcols]
          exact project_pull_anti_left l' cols r c
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

open Examples

/-- Concrete example: `project_id` on a base table. -/
example (t : Table D) : Equiv (Γ := []) [] (.project (.scan t) (Exprs.ofCols (Cols.id t.schema)))
    (.scan t) :=
  project_id (.scan t)

/-- Concrete example: `project_fuse` with an inner `NOT (TRUE IS NULL)`, which the
analysis finds deterministic, under any outer projection. -/
example [LawfulDialect D] (t : Table D) {s'' : Schema D} (es₂ : Exprs D [.row [D.boolTy]] s'') :
    RefinesRemoveErr [] (.project (.project (.scan t) (.cons (.not trueIsNull) .nil)) es₂)
      (.project (.scan t) (es₂.subst (Sub.ofExprs (.cons (.not trueIsNull) .nil)))) :=
  project_fuse (.scan t) _ es₂ (Exprs.deterministic_sound rfl) (Exprs.terminates_sound rfl)

/-- Concrete example: `project_fuse_equiv` under an inner `TRUE IS NULL`, which
cannot fail. -/
example [LawfulDialect D] (t : Table D) {s'' : Schema D} (es₂ : Exprs D [.row [D.boolTy]] s'') :
    Equiv [] (.project (.project (.scan t) (.cons trueIsNull .nil)) es₂)
      (.project (.scan t) (es₂.subst (Sub.ofExprs (.cons trueIsNull .nil)))) :=
  project_fuse_equiv (.scan t) (.cons trueIsNull .nil) es₂
    (Exprs.errorFree_sound rfl) (Exprs.deterministic_sound rfl) (Exprs.terminates_sound rfl)

/-- Concrete example: `project_prune` keeping the first of two projected columns. -/
example [LawfulDialect D] (t : Table D) :
    let es : Exprs D [.row t.schema] [D.boolTy, D.boolTy] := .cons trueIsNull (.cons trueIsNull .nil)
    RefinesRemoveErr [] (.project (.project (.scan t) es) (Exprs.ofCols (.cons .here .nil)))
      (.project (.scan t) (es.select (.cons .here .nil))) :=
  project_prune (.scan t) _ (.cons .here .nil) (Exprs.deterministic_sound rfl)
    (Exprs.terminates_sound rfl)

/-- Concrete example: `project_prune_equiv` keeping a first column `e` that the
analysis finds deterministic and dropping a second `TRUE IS NULL`, which cannot
fail; the kept expression may fail. -/
example [LawfulDialect D] (t : Table D) {a : D.Ty} (e : Expr D [.row t.schema] a)
    (he : e.deterministic = true) :
    Equiv [] (.project (.project (.scan t) (.cons e (.cons trueIsNull .nil)))
        (Exprs.ofCols (.cons .here .nil)))
      (.project (.scan t) ((Exprs.cons e (.cons trueIsNull .nil)).select (.cons .here .nil))) :=
  project_prune_equiv (.scan t) _ (.cons .here .nil) (fun c hc => by
    cases c with
    | here => simp only [Cols.contains, Col.sameAs, Bool.or_false, Bool.true_eq_false] at hc
    | there c =>
      cases c with
      | here => exact Expr.errorFree_sound rfl
      | there c => cases c)
    (Exprs.deterministic_sound (by simp [Exprs.deterministic, Expr.deterministic, he]))
    (Exprs.terminates_sound ((Exprs.cons e (.cons trueIsNull .nil)).deterministic_terminates
      (by simp [Exprs.deterministic, Expr.deterministic, he])))

/-- Concrete example: `project_push_union` on a base table and a filter of it. -/
example [LawfulDialect D] (t : Table D) {s' : Schema D}
    (es : Exprs D [.row t.schema] s') :
    Equiv [] (.project (.setOp .union true (.scan t) (.filter (.scan t) trueIsNull)) es)
      (.setOp .union true (.project (.scan t) es) (.project (.filter (.scan t) trueIsNull) es)) :=
  project_push_union (.scan t) (.filter (.scan t) trueIsNull) es
    (Or.inr (Or.inl ⟨Plan.errorFree_sound rfl, Plan.terminates_sound rfl,
      Plan.errorFree_sound rfl, Plan.terminates_sound rfl⟩))

/-- Concrete example: `project_pull_join_left` on a base table with identity column selection. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .inner (.project (.scan t₁) (Exprs.ofCols (Cols.id t₁.schema))) (.scan t₂) c)
      (.project
        (.join .inner (.scan t₁) (.scan t₂) (c.rename (Ren.mapHead (Col.selectLeft (Cols.id t₁.schema)))))
        (Exprs.ofCols (((Cols.id t₁.schema).map Col.inl).append ((Cols.id t₂.schema).map Col.inr)))) :=
  project_pull_join_left (.scan t₁) (Cols.id t₁.schema) (.scan t₂) c

/-- Concrete example: `project_pull_join_right` on a base table with identity column selection. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .inner (.scan t₁) (.project (.scan t₂) (Exprs.ofCols (Cols.id t₂.schema))) c)
      (.project
        (.join .inner (.scan t₁) (.scan t₂) (c.rename (Ren.mapHead (Col.selectRightJoin (Cols.id t₂.schema)))))
        (Exprs.ofCols (((Cols.id t₁.schema).map Col.inl).append ((Cols.id t₂.schema).map Col.inr)))) :=
  project_pull_join_right (.scan t₁) (.scan t₂) (Cols.id t₂.schema) c

/-- Concrete example: `project_pull_semi_left` on base tables with identity column selection. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .semi (.project (.scan t₁) (Exprs.ofCols (Cols.id t₁.schema))) (.scan t₂) c)
      (.project
        (.join .semi (.scan t₁) (.scan t₂) (c.rename (Ren.mapHead (Col.selectLeft (Cols.id t₁.schema)))))
        (Exprs.ofCols (Cols.id t₁.schema))) :=
  project_pull_semi_left (.scan t₁) (Cols.id t₁.schema) (.scan t₂) c

/-- Concrete example: `project_pull_anti_left` on base tables with identity column selection. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv [] (.join .anti (.project (.scan t₁) (Exprs.ofCols (Cols.id t₁.schema))) (.scan t₂) c)
      (.project
        (.join .anti (.scan t₁) (.scan t₂) (c.rename (Ren.mapHead (Col.selectLeft (Cols.id t₁.schema)))))
        (Exprs.ofCols (Cols.id t₁.schema))) :=
  project_pull_anti_left (.scan t₁) (Cols.id t₁.schema) (.scan t₂) c

end Sqlemma
