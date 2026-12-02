module

public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Project

/-!
# Projection laws

Proves the projection laws of `SPEC.md` §12 step 6 and the soundness of the rules
in `Rewrite/Project.lean` (`SPEC.md` §6.5, §8.1):

* the identity projection (`project_id`): an equivalence;
* fusion of stacked projections (`project_fuse`, `project_fuse_equiv`):
  unconditionally an error-removing refinement, and an equivalence when the inner
  list cannot fail;
* pruning an inner projection to the columns an outer column list selects
  (`project_prune`, `project_prune_equiv`): fusion's special case, an
  equivalence already when the expressions it drops cannot fail;
* a projection through `UNION ALL` (`project_union`): an equivalence.

Fusion copies inner expressions into the outer list, which is sound only because
Core expressions are deterministic: each copy returns what the original returns
(`exists_det_evalEs`, `SubAgrees.ofExprs`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Columns and column lists -/

/-- Two columns at the same position have the same type. -/
theorem Col.ty_eq_of_sameAs : {s : Schema D} → {t u : D.Ty} → (c : Col s t) → (d : Col s u) →
    c.sameAs d = true → t = u
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .there c, .there d, h => Col.ty_eq_of_sameAs c d h
  | _, _, _, .here, .there _, h => by simp only [Col.sameAs, Bool.false_eq_true] at h
  | _, _, _, .there _, .here, h => by simp only [Col.sameAs, Bool.false_eq_true] at h

/-- Two columns of one type at the same position are equal. -/
theorem Col.eq_of_sameAs : {s : Schema D} → {t : D.Ty} → (c d : Col s t) →
    c.sameAs d = true → c = d
  | _, _, .here, .here, _ => rfl
  | _, _, .there c, .there d, h => congrArg Col.there (Col.eq_of_sameAs c d h)
  | _, _, .here, .there _, h => by simp only [Col.sameAs, Bool.false_eq_true] at h
  | _, _, .there _, .here, h => by simp only [Col.sameAs, Bool.false_eq_true] at h

/-- Two selections of one type that pick the same positions are equal. -/
theorem Cols.eq_of_sameAs {s : Schema D} : {ts : Schema D} → (cs ds : Cols s ts) →
    cs.sameAs ds = true → cs = ds
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons c cs, .cons d ds, h => by
    -- `Cols.sameAs` has no equation lemmas (its catch-all overlaps indexed patterns);
    -- the step is definitional.
    have h' : (c.sameAs d && cs.sameAs ds) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Col.eq_of_sameAs c d h'.1, Cols.eq_of_sameAs cs ds h'.2]

/-- `Exprs.asCols` reads back the column list `Exprs.ofCols` writes. -/
theorem Exprs.ofCols_of_asCols {Γ : Ctx D} {s : Schema D} : {ts : Schema D} →
    (es : Exprs D (.row s :: Γ) ts) → {cs : Cols s ts} → es.asCols = some cs →
    Exprs.ofCols cs = es
  | _, .nil, _, h => by
    simp only [Exprs.asCols, Option.some.injEq] at h
    subst h
    rfl
  | _, .cons e es, _, h => by
    cases e with
    | var v =>
      cases v with
      | here c =>
        simp only [Exprs.asCols, Option.map_eq_some_iff] at h
        obtain ⟨cs', hcs', rfl⟩ := h
        simp only [Exprs.ofCols, Exprs.ofCols_of_asCols es hcs']
      | there _ => cases h
    | _ => cases h

/-- Reading an outer column list through `Sub.ofExprs es` selects from `es`: the
syntactic bridge from projection fusion to pruning. -/
theorem Exprs.ofCols_subst_ofExprs {Γ : Ctx D} {s ts : Schema D}
    (es : Exprs D (.row s :: Γ) ts) :
    {us : Schema D} → (cs : Cols ts us) → (Exprs.ofCols cs).subst (Sub.ofExprs es) = es.select cs
  | [], .nil => rfl
  | _ :: _, .cons c cs => congrArg (Exprs.cons (es.get c)) (Exprs.ofCols_subst_ofExprs es cs)

/-- `Exprs.errorFreeExcept` reads true only if every expression at a column `keep`
rejects is statically error-free. -/
private theorem Exprs.errorFree_get_of_errorFreeExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.errorFreeExcept keep = true → {t : D.Ty} → (c : Col ts t) → keep c = false →
    (es.get c).errorFree = true
  | _, .cons e _, _, h, _, .here, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true,
      false_or] at h
    exact h.1
  | _, .cons _ es, _, h, _, .there c, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true] at h
    exact Exprs.errorFree_get_of_errorFreeExcept es h.2 c hc

/-- Soundness of `Exprs.errorFreeExcept`: every expression at a column `keep`
rejects cannot fail. -/
theorem Exprs.errorFreeExcept_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} {keep : {t : D.Ty} → Col ts t → Bool}
    (h : es.errorFreeExcept keep = true) {t : D.Ty} (c : Col ts t) (hc : keep c = false) :
    Expr.ErrorFree C (es.get c) :=
  Expr.errorFree_sound (Exprs.errorFree_get_of_errorFreeExcept es h c hc)

/-! ## Errors of an expression list -/

/-- An expression list fails only where one of its expressions fails. -/
private theorem exists_error_mem_get (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → .error () ∈ evalEs M ρ es →
      ∃ (t : D.Ty) (c : Col ts t), .error () ∈ evalE M ρ (es.get c)
  | _, .nil, h => by cases h
  | _, .cons _ es, h => by
    obtain ⟨rx, hrx, ry, hry, hm⟩ := h
    cases rx with
    | error u => cases u; exact ⟨_, .here, hrx⟩
    | ok _ =>
      cases ry with
      | error u =>
        cases u
        obtain ⟨t, c, hc⟩ := exists_error_mem_get M ρ es hry
        exact ⟨t, .there c, hc⟩
      | ok _ => cases hm

/-- A selection from an expression list fails wherever a selected expression fails. -/
private theorem error_mem_evalEs_select (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D Γ ts) {t : D.Ty} {c : Col ts t}
    (he : .error () ∈ evalE M ρ (es.get c)) :
    {us : Schema D} → (cs : Cols ts us) → cs.contains c = true →
      .error () ∈ evalEs M ρ (es.select cs)
  | [], .nil, h => by cases h
  | _ :: _, .cons d ds, h => by
    simp only [Cols.contains, Bool.or_eq_true] at h
    rcases h with hd | hds
    · obtain rfl := Col.ty_eq_of_sameAs d c hd
      obtain rfl := Col.eq_of_sameAs d c hd
      obtain ⟨ry, hry⟩ := evalEs_nonempty M ρ (es.select ds)
      exact ⟨.error (), he, ry, hry, by cases ry <;> rfl⟩
    · obtain ⟨rx, hrx⟩ := evalE_nonempty M ρ (es.get d)
      exact ⟨rx, hrx, .error (), error_mem_evalEs_select M ρ es he ds hds, by cases rx <;> rfl⟩

/-! ## Fusion and pruning -/

/-- On one bag `b` on which a deterministic projection `G₁` (with values `k₁`)
cannot fail, projecting by `G₁` and then by `G₂` is projecting by `H`, when `H`
is `G₂` after `k₁` wherever `G₁` succeeds. -/
private theorem project_fuse_bag {α β γ : Type} (b : Multiset α)
    {G₁ : α → Except Unit β} {k₁ : α → β} (hk₁ : ∀ x, G₁ x ≠ .error () → G₁ x = .ok (k₁ x))
    {G₂ : β → Except Unit γ} {k₂ : β → γ} (hk₂ : ∀ y, G₂ y ≠ .error () → G₂ y = .ok (k₂ y))
    {H : α → Except Unit γ} {kH : α → γ} (hkH : ∀ x, H x ≠ .error () → H x = .ok (kH x))
    (hH : ∀ x, G₁ x ≠ .error () → H x = G₂ (k₁ x)) (hG : ¬ ∃ x ∈ b, G₁ x = .error ()) :
    ((evalBagMap b fun x => {G₁ x}).bind fun b' => evalBagMap b' fun y => {G₂ y}) =
      evalBagMap b fun x => {H x} := by
  have hHb : ∀ x ∈ b, H x = G₂ (k₁ x) := fun x hx => hH x fun he => hG ⟨x, hx, he⟩
  have hiff : (∃ y ∈ b.map k₁, G₂ y = .error ()) ↔ ∃ x ∈ b, H x = .error () := by
    simp only [Multiset.mem_map, exists_exists_and_eq_and]
    exact exists_congr fun x => and_congr_right fun hx => by rw [hHb x hx]
  rw [evalBagMap_singleton b G₁ k₁ hk₁]
  simp only [hG, ↓reduceIte, Outcomes.bind_pure]
  rw [evalBagMap_singleton _ G₂ k₂ hk₂, evalBagMap_singleton b H kH hkH]
  by_cases he : ∃ x ∈ b, H x = .error ()
  · simp only [he, hiff.mpr he, ↓reduceIte]
  · simp only [he, mt hiff.mp he, ↓reduceIte, Multiset.map_map]
    refine congrArg Outcomes.pure (Multiset.map_congr rfl fun x hx => ?_)
    have hne : G₂ (k₁ x) ≠ .error () := fun h => he ⟨x, hx, (hHb x hx).trans h⟩
    have hok := (hkH x ((hHb x hx).symm ▸ hne)).symm.trans ((hHb x hx).trans (hk₂ _ hne))
    exact (Except.ok.inj hok).symm

/-- Both sides of `project_fuse`, related by `g` when either `g` removes errors or
the fused list fails wherever the inner list does. -/
private theorem project_fuse_rel {M : Model D} {Γ : Ctx D} {s s' s'' : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s')
    (es₂ : Exprs D (.row s' :: Γ) s'') {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ r, .error () ∈ evalEs M (.row r ρ) es₁ →
      .error () ∈ evalEs M (.row r ρ) (es₂.subst (Sub.ofExprs es₁)))) :
    Outcomes.Rel g (eval M ρ (.project (.project p es₁) es₂))
      (eval M ρ (.project p (es₂.subst (Sub.ofExprs es₁)))) := by
  obtain ⟨G₁, k₁, hG₁, hk₁⟩ := exists_det_evalEs M ρ es₁
  obtain ⟨G₂, k₂, hG₂, hk₂⟩ := exists_det_evalEs M ρ es₂
  obtain ⟨H, kH, hH, hkH⟩ := exists_det_evalEs M ρ (es₂.subst (Sub.ofExprs es₁))
  -- Where `es₁` succeeds, the fused list reads the projected row (`evalEs_subst`).
  have hHk : ∀ r, G₁ r ≠ .error () → H r = G₂ (k₁ r) := fun r hr => by
    have hmem : .ok (k₁ r) ∈ evalEs M (.row r ρ) es₁ := by rw [hG₁ r, hk₁ r hr]; rfl
    have h := evalEs_subst M (SubAgrees.ofExprs M hmem) es₂
    rw [hH r, hG₂ (k₁ r)] at h
    exact Set.singleton_injective h
  simp only [eval, Outcomes.bind_assoc, hG₁, hG₂, hH]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  have herr : (∃ x ∈ b, G₁ x = .error ()) →
      ((evalBagMap b fun x => {G₁ x}).bind fun b' => evalBagMap b' fun y => {G₂ y}) =
        Outcomes.err := fun h => by
    rw [evalBagMap_singleton b G₁ k₁ hk₁]
    simp only [h, ↓reduceIte, Outcomes.bind_err]
  rcases hg with rfl | ⟨rfl, hes⟩
  · intro hne
    have hGb : ¬ ∃ x ∈ b, G₁ x = .error () := fun h => hne (by rw [herr h]; rfl)
    rw [project_fuse_bag b hk₁ hk₂ hkH hHk hGb]
  · by_cases hGb : ∃ x ∈ b, G₁ x = .error ()
    · obtain ⟨x, hx, hGx⟩ := hGb
      have hHx : H x = .error () := by
        have h := hes x (by rw [hG₁ x, hGx]; rfl)
        rw [hH x] at h
        exact (Set.mem_singleton_iff.mp h).symm
      have hex : ∃ x ∈ b, H x = .error () := ⟨x, hx, hHx⟩
      refine Eq.trans ?_ (herr ⟨x, hx, hGx⟩).symm
      rw [evalBagMap_singleton b H kH hkH]
      simp only [hex, ↓reduceIte]
    · exact (project_fuse_bag b hk₁ hk₂ hkH hHk hGb).symm

/-- Fusing stacked projections, `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, where
`es₂[es₁]` is `es₂.subst (Sub.ofExprs es₁)`, is unconditionally an error-removing
refinement (`RefinesRemoveErr`): if the original cannot fail, `es₁` succeeds on
every row of `p`, where `es₂[es₁]` returns what `es₂` returns on the projected
row. The rewrite no longer evaluates an inner expression that `es₂` does not
read, or reads only where `CASE` or `COALESCE` does not evaluate it, so an error
of the original can disappear (`SPEC.md` §6.5). The rewrite copies inner
expressions into the outer list, which relies on Core expressions being
deterministic: a copy returns what the original returns. -/
theorem project_fuse {C : List (Constraint D)} {Γ : Ctx D} {s s' s'' : Schema D}
    (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s') (es₂ : Exprs D (.row s' :: Γ) s'') :
    RefinesRemoveErr C (.project (.project p es₁) es₂)
      (.project p (es₂.subst (Sub.ofExprs es₁))) :=
  fun _ _ _ => project_fuse_rel p es₁ es₂ (Or.inl rfl)

/-- Fusing stacked projections, `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)`, is an
equivalence (`Equiv`) when the inner list `es₁` is semantically error-free
(`SPEC.md` §6.5). Without it this is not an equivalence: an inner expression that
fails on a row and that `es₂` does not read makes the original fail and not the
rewrite (`Tests/Project.lean`). Relies on Core expressions being deterministic,
as `project_fuse` does. -/
theorem project_fuse_equiv {C : List (Constraint D)} {Γ : Ctx D} {s s' s'' : Schema D}
    (p : Plan D Γ s) (es₁ : Exprs D (.row s :: Γ) s') (es₂ : Exprs D (.row s' :: Γ) s'')
    (hes : Exprs.ErrorFree C es₁) :
    Equiv C (.project (.project p es₁) es₂) (.project p (es₂.subst (Sub.ofExprs es₁))) :=
  fun M hM ρ => project_fuse_rel p es₁ es₂
    (Or.inr ⟨rfl, fun r he => absurd he (hes M hM (.row r ρ))⟩)

/-- Pruning an inner projection to the columns an outer column list selects,
`π[cs](π[es](p)) → π[es.select cs](p)`, is unconditionally an error-removing
refinement (`RefinesRemoveErr`): it is `project_fuse` on a column list
(`Exprs.ofCols_subst_ofExprs`). An expression of `es` that `cs` does not select
is no longer evaluated (`SPEC.md` §6.5). -/
theorem project_prune {C : List (Constraint D)} {Γ : Ctx D} {s ts us : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts) (cs : Cols ts us) :
    RefinesRemoveErr C (.project (.project p es) (Exprs.ofCols cs)) (.project p (es.select cs)) := by
  rw [← Exprs.ofCols_subst_ofExprs es cs]
  exact project_fuse p es _

/-- Pruning an inner projection to the columns an outer column list selects,
`π[cs](π[es](p)) → π[es.select cs](p)`, is an equivalence (`Equiv`) when every
expression of `es` that `cs` does not select is semantically error-free
(`SPEC.md` §6.5). Selected expressions may fail: they fail on both sides. This is
finer than `project_fuse_equiv`, which asks it of every expression of `es`.
Without it this is not an equivalence: a dropped expression that fails makes the
original fail and not the rewrite (`Tests/Project.lean`). -/
theorem project_prune_equiv {C : List (Constraint D)} {Γ : Ctx D} {s ts us : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) ts) (cs : Cols ts us)
    (hdrop : ∀ {t : D.Ty} (c : Col ts t), cs.contains c = false → Expr.ErrorFree C (es.get c)) :
    Equiv C (.project (.project p es) (Exprs.ofCols cs)) (.project p (es.select cs)) := by
  intro M hM ρ
  -- The pruned list fails wherever `es` does: only a selected expression can fail.
  have hes : ∀ r, .error () ∈ evalEs M (.row r ρ) es →
      .error () ∈ evalEs M (.row r ρ) ((Exprs.ofCols cs).subst (Sub.ofExprs es)) := by
    intro r he
    rw [Exprs.ofCols_subst_ofExprs]
    obtain ⟨t, c, hc⟩ := exists_error_mem_get M (.row r ρ) es he
    cases hcs : cs.contains c with
    | false => exact absurd hc (hdrop c hcs M hM (.row r ρ))
    | true => exact error_mem_evalEs_select M (.row r ρ) es hc cs hcs
  have h := project_fuse_rel (M := M) (ρ := ρ) p es (Exprs.ofCols cs) (Or.inr ⟨rfl, hes⟩)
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
    cases r <;> simp only [Except.map, Multiset.map_id']
  · rintro ⟨x, hx, rfl⟩
    cases x <;> simpa only [Except.map, Multiset.map_id'] using hx

/-- Pushing a projection into both inputs of a `UNION ALL`,
`π[es](l ∪ r) → π[es](l) ∪ π[es](r)`, is unconditionally an equivalence (`Equiv`):
both sides evaluate `es` on every row of both inputs (`SPEC.md` §6.5). -/
theorem project_union {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (l r : Plan D Γ s) (es : Exprs D (.row s :: Γ) s') :
    Equiv C (.project (.setOp .union true l r) es)
      (.setOp .union true (.project l es) (.project r es)) := by
  intro M _ ρ
  obtain ⟨G, k, hG, hk⟩ := exists_det_evalEs M ρ es
  have hmap := fun b : Bag D s => evalBagMap_singleton b G k hk
  have hne : ∀ b : Bag D s, (evalBagMap b fun x => {G x}).Nonempty := fun b => by
    rw [hmap b]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  simp only [Outcomes.Rel, eval, ↓reduceIte, hG, Outcomes.bind_both, Outcomes.bind_pure,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) hne hne]
  congr 1; funext bl br
  have hr₀ := hne br
  rw [hmap bl, hmap br, hmap (bl + br)] at *
  by_cases hl : ∃ x ∈ bl, G x = .error ()
  · have hs : ∃ x ∈ bl + br, G x = .error () :=
      let ⟨x, hx, h⟩ := hl
      ⟨x, Multiset.mem_add.mpr (Or.inl hx), h⟩
    simp only [hl, hs, ↓reduceIte]
    exact Outcomes.both_err_left hr₀ _
  · by_cases hr : ∃ x ∈ br, G x = .error ()
    · have hs : ∃ x ∈ bl + br, G x = .error () :=
        let ⟨x, hx, h⟩ := hr
        ⟨x, Multiset.mem_add.mpr (Or.inr hx), h⟩
      simp only [hl, hr, hs, ↓reduceIte, Outcomes.both_pure_left, Outcomes.bind_err]
    · have hs : ¬ ∃ x ∈ bl + br, G x = .error () := fun ⟨x, hx, h⟩ =>
        (Multiset.mem_add.mp hx).elim (fun hx => hl ⟨x, hx, h⟩) (fun hx => hr ⟨x, hx, h⟩)
      simp only [hl, hr, hs, ↓reduceIte, Outcomes.both_pure_left, Outcomes.bind_pure,
        Multiset.map_add]

/-! ## Rule soundness -/

/-- Soundness of `projectId` at `Equiv`. -/
theorem projectId_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : projectId p = some q) :
    Equiv C p q := by
  cases p with
  | project p₀ es =>
    simp only [projectId] at h
    split at h
    · rename_i cs hcs
      split at h
      · rename_i hs
        subst hs
        split at h
        · rename_i hid
          cases h
          rw [← Exprs.ofCols_of_asCols es hcs, Cols.eq_of_sameAs cs _ hid]
          exact project_id p₀
        · cases h
      · cases h
    · cases h
  | _ => simp only [projectId, reduceCtorEq] at h

/-- Soundness of `projectFuse` at `RefinesRemoveErr`. -/
theorem projectFuse_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : projectFuse p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | project p' es₂ =>
    cases p' with
    | project p₀ es₁ =>
      simp only [projectFuse, Option.some.injEq] at h
      subst h
      exact project_fuse p₀ es₁ es₂
    | _ => simp only [projectFuse, reduceCtorEq] at h
  | _ => simp only [projectFuse, reduceCtorEq] at h

/-- Soundness of `projectFuseEquiv` at `Equiv`. -/
theorem projectFuseEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : projectFuseEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | project p' es₂ =>
    cases p' with
    | project p₀ es₁ =>
      simp only [projectFuseEquiv] at h
      split at h
      · rename_i hes
        cases h
        exact project_fuse_equiv p₀ es₁ es₂ (Exprs.errorFree_sound hes)
      · cases h
    | _ => simp only [projectFuseEquiv, reduceCtorEq] at h
  | _ => simp only [projectFuseEquiv, reduceCtorEq] at h

/-- Soundness of `projectPruneEquiv` at `Equiv`. -/
theorem projectPruneEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : projectPruneEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | project p' es₂ =>
    cases p' with
    | project p₀ es =>
      simp only [projectPruneEquiv] at h
      split at h
      · rename_i cs hcs
        split at h
        · rename_i hef
          cases h
          rw [← Exprs.ofCols_of_asCols es₂ hcs]
          exact project_prune_equiv p₀ es cs fun c hc => Exprs.errorFreeExcept_sound hef c hc
        · cases h
      · cases h
    | _ => simp only [projectPruneEquiv, reduceCtorEq] at h
  | _ => simp only [projectPruneEquiv, reduceCtorEq] at h

/-- Soundness of `projectPushUnion` at `Equiv`. -/
theorem projectPushUnion_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : projectPushUnion p = some q) :
    Equiv C p q := by
  cases p with
  | project p' es =>
    cases p' with
    | setOp op all l r =>
      cases op with
      | union =>
        cases all with
        | true =>
          simp only [projectPushUnion, Option.some.injEq] at h
          subst h
          exact project_union l r es
        | false => simp only [projectPushUnion, reduceCtorEq] at h
    | _ => simp only [projectPushUnion, reduceCtorEq] at h
  | _ => simp only [projectPushUnion, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

/-- `TRUE IS NULL`, which is `FALSE`: an expression that cannot fail, for the
examples. -/
private abbrev trueIsNull {Γ : Ctx D} : Expr D Γ D.boolTy := .isNull (.lit (some (D.ofBool true)))

/-- Concrete example: `project_id` on a base table. -/
example (t : Table D) : Equiv (Γ := []) [] (.project (.scan t) (Exprs.ofCols (Cols.id t.schema)))
    (.scan t) :=
  project_id (.scan t)

/-- Concrete example: `project_fuse` with any two projections of a base table. -/
example (t : Table D) {s' s'' : Schema D} (es₁ : Exprs D [.row t.schema] s')
    (es₂ : Exprs D [.row s'] s'') :
    RefinesRemoveErr [] (.project (.project (.scan t) es₁) es₂)
      (.project (.scan t) (es₂.subst (Sub.ofExprs es₁))) :=
  project_fuse (.scan t) es₁ es₂

/-- Concrete example: `project_fuse_equiv` under an inner `TRUE IS NULL`, which
cannot fail. -/
example [LawfulDialect D] (t : Table D) {s'' : Schema D} (es₂ : Exprs D [.row [D.boolTy]] s'') :
    Equiv [] (.project (.project (.scan t) (.cons trueIsNull .nil)) es₂)
      (.project (.scan t) (es₂.subst (Sub.ofExprs (.cons trueIsNull .nil)))) :=
  project_fuse_equiv (.scan t) (.cons trueIsNull .nil) es₂ (Exprs.errorFree_sound rfl)

/-- Concrete example: `project_prune` keeping the first of two projected columns. -/
example (t : Table D) {a b : D.Ty} (es : Exprs D [.row t.schema] [a, b]) :
    RefinesRemoveErr [] (.project (.project (.scan t) es) (Exprs.ofCols (.cons .here .nil)))
      (.project (.scan t) (es.select (.cons .here .nil))) :=
  project_prune (.scan t) es (.cons .here .nil)

/-- Concrete example: `project_prune_equiv` keeping any first column and dropping a
second `TRUE IS NULL`, which cannot fail; the kept expression may fail. -/
example [LawfulDialect D] (t : Table D) {a : D.Ty} (e : Expr D [.row t.schema] a) :
    Equiv [] (.project (.project (.scan t) (.cons e (.cons trueIsNull .nil)))
        (Exprs.ofCols (.cons .here .nil)))
      (.project (.scan t) ((Exprs.cons e (.cons trueIsNull .nil)).select (.cons .here .nil))) :=
  project_prune_equiv (.scan t) _ (.cons .here .nil) fun c hc => by
    cases c with
    | here => simp only [Cols.contains, Col.sameAs, Bool.or_false, Bool.true_eq_false] at hc
    | there c =>
      cases c with
      | here => exact Expr.errorFree_sound rfl
      | there c => cases c

/-- Concrete example: `project_union` on a base table and a filter of it. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) {s' : Schema D}
    (es : Exprs D [.row t.schema] s') :
    Equiv [] (.project (.setOp .union true (.scan t) (.filter (.scan t) e)) es)
      (.setOp .union true (.project (.scan t) es) (.project (.filter (.scan t) e) es)) :=
  project_union (.scan t) (.filter (.scan t) e) es

end Sqlemma
