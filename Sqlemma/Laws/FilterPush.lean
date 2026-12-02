module

public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Subst

/-!
# Filter pushdown

Proves the filter laws of `SPEC.md` §12 step 6 that move a filter below another
operator, and the soundness of their rules in `Rewrite/Filter.lean`
(`SPEC.md` §6.5, §8.1):

* below `distinct` (`filter_distinct`, `filter_distinct_equiv`): unconditionally
  a choice refinement, and an equivalence when the predicate has one truth value
  on each key class;
* below `project` (`filter_project`, `filter_project_equiv`): unconditionally an
  error-removing refinement, and an equivalence when the projected expressions
  cannot fail;
* into an inner join's condition (`filter_join`), an equivalence when the filter
  cannot fail;
* below one side of an inner join (`filter_join_left_equiv`, `filter_join_left`,
  `filter_join_right_equiv`, `filter_join_right`), when the filter cannot fail:
  an equivalence if the join condition cannot fail either, and an error-removing
  refinement otherwise.

The proofs read each Core expression as a deterministic function of the row
(`exists_det_truthOf`, `evalEs_subsingleton`), so no law states a determinism
hypothesis on an expression. The pushed filter below `project` copies the
projected expressions into its predicate, which is sound only because those
copies return the same value as the originals.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Below `distinct` -/

/-- On one bag `b` and a deterministic reading `f` of the predicate, every outcome
of filtering and then choosing representatives is an outcome of choosing
representatives and then filtering. An error on a row `x` is reached by a
representative set containing `x`; a representative set of the surviving rows
extends to one of `b` with no further survivor (`exists_isDistinctRep_filter`). -/
private theorem filter_distinct_bag {s : Schema D} (b : Bag D s)
    (f : Row D s → Except Unit (Option Bool)) :
    Outcomes.Rel .refines ((distinctOutcomes b).bind fun out => evalBagFilter out fun x => {f x})
      ((evalBagFilter b fun x => {f x}).bind distinctOutcomes) := by
  intro r hr
  rw [evalBagFilter_singleton] at hr
  by_cases herr : ∃ x ∈ b, f x = .error ()
  · simp only [herr, ↓reduceIte] at hr
    rw [Outcomes.bind_err, Outcomes.err, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨x, hx, hfx⟩ := herr
    obtain ⟨out, hrep, hxo⟩ := exists_isDistinctRep_mem hx
    have hout : ∃ y ∈ out, f y = .error () := ⟨x, hxo, hfx⟩
    refine Or.inr ⟨out, ⟨out, hrep, rfl⟩, ?_⟩
    simp only [evalBagFilter_singleton, hout, ↓reduceIte]
    rfl
  · simp only [herr, ↓reduceIte, Outcomes.bind_pure] at hr
    obtain ⟨out', hrep', rfl⟩ := hr
    obtain ⟨out, hrep, hfil⟩ := exists_isDistinctRep_filter b _ hrep'
    have hout : ¬ ∃ y ∈ out, f y = .error () := fun ⟨y, hy, hfy⟩ => herr ⟨y, hrep.1 y hy, hfy⟩
    refine Or.inr ⟨out, ⟨out, hrep, rfl⟩, ?_⟩
    simp only [evalBagFilter_singleton, hout, ↓reduceIte, hfil]
    rfl

/-- On one bag `b` and a deterministic reading `f` of the predicate that is the
same on key-equal rows, choosing representatives and then filtering has exactly
the outcomes of filtering and then choosing representatives. -/
private theorem filter_distinct_bag_equiv {s : Schema D} (b : Bag D s)
    (f : Row D s → Except Unit (Option Bool))
    (hf : ∀ x y : Row D s, Row.key x = Row.key y → f x = f y) :
    ((distinctOutcomes b).bind fun out => evalBagFilter out fun x => {f x}) =
      (evalBagFilter b fun x => {f x}).bind distinctOutcomes := by
  refine Set.Subset.antisymm ?_ (filter_distinct_bag b f)
  rintro r (⟨rfl, ⟨_, _, herr⟩⟩ | ⟨out, ⟨out₀, hrep, hout⟩, hr⟩)
  · cases herr
  · cases hout
    simp only [evalBagFilter_singleton] at hr
    by_cases herr : ∃ x ∈ out, f x = .error ()
    · have hb : ∃ y ∈ b, f y = .error () :=
        let ⟨x, hx, hfx⟩ := herr
        ⟨x, hrep.1 x hx, hfx⟩
      simp only [herr, ↓reduceIte] at hr
      simp only [evalBagFilter_singleton, hb, ↓reduceIte, Outcomes.bind_err]
      exact hr
    · have hb : ¬ ∃ y ∈ b, f y = .error () := by
        rintro ⟨y, hy, hfy⟩
        obtain ⟨z, hz, hkz⟩ := Multiset.mem_map.mp (hrep.2.2 y hy)
        exact herr ⟨z, hz, (hf z y hkz).trans hfy⟩
      simp only [herr, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff] at hr
      subst hr
      simp only [evalBagFilter_singleton, hb, ↓reduceIte, Outcomes.bind_pure]
      exact ⟨_, hrep.filter _ fun x _ y _ hxy => by rw [hf x y hxy], rfl⟩

/-- A predicate that respects keys, at a dialect whose Boolean grouping keys are
injective, has the same truth value on key-equal rows: `Expr.RespectsKeys` gives
key-equal Booleans, and `keyIsId_spec` makes them equal. -/
private theorem det_eq_of_key_eq [LawfulDialect D] {C : List (Constraint D)} {M : Model D}
    (hM : M ⊨ C) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ) {e : Expr D (.row s :: Γ) D.boolTy}
    (hk : Expr.RespectsKeys C e) (hb : D.keyIsId D.boolTy = true)
    {f : Row D s → Except Unit (Option Bool)} (hf : ∀ r, (evalE M (.row r ρ) e).map truthOf = {f r})
    {x y : Row D s} (hxy : Row.key x = Row.key y) : f x = f y := by
  have hag := hk M hM (.row x ρ) (.row y ρ) (.row hxy (Valuation.KeyEq.refl ρ))
  have hmem : ∀ (r : Row D s) {v}, v ∈ evalE M (.row r ρ) e → f r = v.map truthOf := by
    intro r v hv
    have h : v.map truthOf ∈ (evalE M (.row r ρ) e).map truthOf := ⟨v, hv, rfl⟩
    rw [hf r] at h
    exact h.symm
  obtain ⟨vx, hvx⟩ := evalE_nonempty M (.row x ρ) e
  cases vx with
  | error u =>
    cases u
    rw [hmem x hvx, hmem y (hag.1 hvx)]
  | ok a =>
    obtain ⟨a', ha', hkey⟩ := hag.2 a hvx
    have haa : a = a' :=
      Option.map_injective (fun u v h => LawfulDialect.keyIsId_spec _ hb u v h) hkey
    rw [hmem x hvx, hmem y ha', haa]

/-- Pushing a filter below `distinct`, `σ[e](δ(p)) → δ(σ[e](p))`, is unconditionally
a choice refinement (`Refines`): whatever the rewrite returns, the original returns
under some choice of representatives (`SPEC.md` §5.1, §6.5). It is not an
equivalence when `gkey` is not injective and `e` tells apart key-equal rows: the
original may keep a representative `e` rejects, where the rewrite keeps one `e`
accepts (`Tests/FilterPush.lean`). -/
theorem filter_distinct {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Refines C (.filter (.distinct p) e) (.distinct (.filter p e)) := by
  intro M _ ρ
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  simp only [eval, Outcomes.bind_assoc, hf]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b => filter_distinct_bag b f

/-- Pushing a filter below `distinct`, `σ[e](δ(p)) → δ(σ[e](p))`, is an equivalence
(`Equiv`) when `e` respects keys and the dialect's Boolean grouping keys are
injective: `e` then has one truth value on each key class, so which
representative is kept does not matter (`SPEC.md` §5.1, §6.5, §7). -/
theorem filter_distinct_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (hk : Expr.RespectsKeys C e) (hb : D.keyIsId D.boolTy = true) :
    Equiv C (.filter (.distinct p) e) (.distinct (.filter p e)) := by
  intro M hM ρ
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  simp only [eval, Outcomes.bind_assoc, hf]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b =>
    (filter_distinct_bag_equiv b f fun _ _ hxy => det_eq_of_key_eq hM ρ hk hb hf hxy).symm

/-! ## Below `project` -/

/-- On one bag `b` on which a deterministic projection `G` (with values `k`) cannot
fail, projecting and then filtering by `f` is filtering by `h` and then
projecting, when `h` is `f` after `k` wherever `G` succeeds. -/
private theorem filter_project_bag {α β : Type} (b : Multiset α) (G : α → Except Unit β)
    (k : α → β) (hk : ∀ x, G x ≠ .error () → G x = .ok (k x))
    (f : β → Except Unit (Option Bool)) (h : α → Except Unit (Option Bool))
    (hh : ∀ x, G x ≠ .error () → h x = f (k x)) (hG : ¬ ∃ x ∈ b, G x = .error ()) :
    ((evalBagMap b fun x => {G x}).bind fun b' => evalBagFilter b' fun y => {f y}) =
      (evalBagFilter b fun x => {h x}).bind fun b'' => evalBagMap b'' fun x => {G x} := by
  have hhb : ∀ x ∈ b, h x = f (k x) := fun x hx => hh x fun he => hG ⟨x, hx, he⟩
  have hiff : (∃ y ∈ b.map k, f y = .error ()) ↔ ∃ x ∈ b, h x = .error () := by
    simp only [Multiset.mem_map, exists_exists_and_eq_and]
    exact exists_congr fun x => and_congr_right fun hx => by rw [hhb x hx]
  have hGf : ¬ ∃ x ∈ b.filter (fun x => isOkTrue (h x) = true), G x = .error () :=
    fun ⟨x, hx, hGx⟩ => hG ⟨x, (Multiset.mem_filter.mp hx).1, hGx⟩
  simp only [evalBagMap_singleton _ G k hk, hG, ↓reduceIte, Outcomes.bind_pure,
    evalBagFilter_singleton]
  by_cases he : ∃ x ∈ b, h x = .error ()
  · simp only [he, hiff.mpr he, ↓reduceIte, Outcomes.bind_err]
  · simp only [he, mt hiff.mp he, ↓reduceIte, Outcomes.bind_pure, hGf, Multiset.filter_map]
    refine congrArg (fun m => Outcomes.pure (Multiset.map k m)) (Multiset.filter_congr fun x hx => ?_)
    simp only [Function.comp_apply, hhb x hx]

/-- Both sides of `filter_project`, related by `g` when either `g` removes errors
or `es` cannot fail. -/
private theorem filter_project_rel {M : Model D} {Γ : Ctx D} {s s' : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s')
    (e : Expr D (.row s' :: Γ) D.boolTy) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ r, .error () ∉ evalEs M (.row r ρ) es)) :
    Outcomes.Rel g (eval M ρ (.filter (.project p es) e))
      (eval M ρ (.project (.filter p (e.subst (Sub.ofExprs es))) es)) := by
  obtain ⟨G, k, hG, hk⟩ := exists_det_evalEs M ρ es
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  obtain ⟨h, hh⟩ := exists_det_truthOf M ρ (e.subst (Sub.ofExprs es))
  -- Where `es` succeeds, the pushed predicate reads the projected row (`evalE_subst`).
  have hhk : ∀ r, G r ≠ .error () → h r = f (k r) := fun r hr => by
    have hmem : .ok (k r) ∈ evalEs M (.row r ρ) es := by rw [hG r, hk r hr]; rfl
    have hfr := hf (k r)
    rw [← evalE_subst M (SubAgrees.ofExprs M hmem) e, hh r] at hfr
    exact Set.singleton_injective hfr
  simp only [eval, Outcomes.bind_assoc, hG, hf, hh]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  -- On each bag the sides agree unless `es` fails on one of its rows, and then the
  -- original fails.
  exact Outcomes.Rel.of_eq_of_err (fun hGb => (filter_project_bag b G k hk f h hhk hGb).symm)
    (fun hGb => by simp only [evalBagMap_singleton b G k hk, hGb, ↓reduceIte, Outcomes.bind_err]; rfl)
    (hg.imp_right (And.imp_right fun hes ⟨x, _, hGx⟩ => hes x (by rw [hG x, hGx]; rfl)))

/-- Pushing a filter below a `project`, `σ[e](π[es](p)) → π[es](σ[e[es]](p))`,
where `e[es]` is `e.subst (Sub.ofExprs es)`, is unconditionally an error-removing
refinement (`RefinesRemoveErr`): if the original cannot fail, `es` succeeds on
every row of `p`, where `e[es]` has the truth value of `e` on the projected row;
the rewrite evaluates `es` only on the rows the filter keeps (`SPEC.md` §6.5).
The rewrite copies `es` into the predicate, which relies on Core expressions
being deterministic: a copy returns what the original returns. -/
theorem filter_project {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s') (e : Expr D (.row s' :: Γ) D.boolTy) :
    RefinesRemoveErr C (.filter (.project p es) e)
      (.project (.filter p (e.subst (Sub.ofExprs es))) es) :=
  fun _ _ _ => filter_project_rel p es e (Or.inl rfl)

/-- Pushing a filter below a `project`, `σ[e](π[es](p)) → π[es](σ[e[es]](p))`, is an
equivalence (`Equiv`) when the projected expressions `es` are semantically
error-free (`SPEC.md` §6.5). Without it this is not an equivalence: an `es` that
fails on a row the filter rejects makes the original fail and not the rewrite
(`Tests/FilterPush.lean`). -/
theorem filter_project_equiv {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s') (e : Expr D (.row s' :: Γ) D.boolTy)
    (hes : Exprs.ErrorFree C es) :
    Equiv C (.filter (.project p es) e) (.project (.filter p (e.subst (Sub.ofExprs es))) es) :=
  fun M hM ρ => filter_project_rel p es e (Or.inr ⟨rfl, fun r => hes M hM (.row r ρ)⟩)

/-! ## Into an inner join's condition -/

/-- Moving a filter into an inner join's condition, `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`,
is an equivalence (`Equiv`) when `e` is semantically error-free: filter split
and merge on the bag of pairs (`SPEC.md` §6.5). Without it this is not a law:
`c ∧ e` evaluates `e` on the pairs `c` rejects (`Tests/Filter.lean`). -/
theorem filter_join [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) :
    Equiv C (.filter (.join .inner l r c) e) (.join .inner l r (.and c e)) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_both, evalE_and_map_truthOf]
  congr 1; funext bl br
  exact evalBagFilter_and _ (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) e)
    (fun xy _ => error_not_mem_map_truthOf (he M hM (.row xy ρ)))

/-! ## Below one side of an inner join -/

/-- Both sides of `filter_join_left`, related by `g` when `e` cannot fail, and
either `g` removes errors or `c` cannot fail either (`evalBagFilter_bind_filter_rel`
on each pair of input bags). -/
private theorem filter_join_left_rel {M : Model D} {Γ : Ctx D} {a b : Schema D}
    {ρ : Valuation D Γ} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : ∀ x, .error () ∉ evalE M (.row x ρ) e) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ xy, .error () ∉ evalE M (.row xy ρ) c)) :
    Outcomes.Rel g (eval M ρ (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl))))
      (eval M ρ (.join .inner (.filter l e) r c)) := by
  obtain ⟨fc, hfc⟩ := exists_det_truthOf M ρ c
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inl))).map truthOf = {fe xy.split.1} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inl ρ (Row.get_append_inl xy.split.1 xy.split.2)) e]
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hR,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
      (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
      fun _ => ⟨_, rfl⟩]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (eval_nonempty M ρ l) (eval_nonempty M ρ r)
    (Outcomes.Rel.refl g _) (Outcomes.Rel.refl g _) fun bl br => ?_
  simp only [Outcomes.both_pure_right, hfc, hfe, hfe',
    evalBagFilter_bind_ne_error bl (det_ne_error hfe he)]
  exact evalBagFilter_bind_filter_rel _ _ fc fe (fun xy => xy.split.1) (det_ne_error hfe he)
    (map_append_product_filter_left bl br _) (hg.imp_right (And.imp_right (det_ne_error hfc)))

/-- Both sides of `filter_join_right`, related by `g` under the hypotheses of
`filter_join_left_rel`. -/
private theorem filter_join_right_rel {M : Model D} {Γ : Ctx D} {a b : Schema D}
    {ρ : Valuation D Γ} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : ∀ y, .error () ∉ evalE M (.row y ρ) e) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ xy, .error () ∉ evalE M (.row xy ρ) c)) :
    Outcomes.Rel g (eval M ρ (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr))))
      (eval M ρ (.join .inner l (.filter r e) c)) := by
  obtain ⟨fc, hfc⟩ := exists_det_truthOf M ρ c
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inr))).map truthOf = {fe xy.split.2} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inr ρ (Row.get_append_inr xy.split.1 xy.split.2)) e]
  have hL : eval M ρ l = (eval M ρ l).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hL,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) (fun _ => ⟨_, rfl⟩)
      fun br => evalBagFilter_nonempty br fun y => evalE_map_truthOf_nonempty M (.row y ρ) e]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (eval_nonempty M ρ l) (eval_nonempty M ρ r)
    (Outcomes.Rel.refl g _) (Outcomes.Rel.refl g _) fun bl br => ?_
  simp only [Outcomes.both_pure_left, hfc, hfe, hfe',
    evalBagFilter_bind_ne_error br (det_ne_error hfe he)]
  exact evalBagFilter_bind_filter_rel _ _ fc fe (fun xy => xy.split.2) (det_ne_error hfe he)
    (map_append_product_filter_right bl br _) (hg.imp_right (And.imp_right (det_ne_error hfc)))

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an equivalence (`Equiv`) when `e` and `c` are semantically error-free
(`SPEC.md` §6.5). -/
theorem filter_join_left_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e) (hc : Expr.ErrorFree C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) :=
  fun M hM ρ => filter_join_left_rel l r c e (fun x => he M hM (.row x ρ))
    (Or.inr ⟨rfl, fun xy => hc M hM (.row xy ρ)⟩)

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free: `c` is evaluated only on the pairs whose left row `e` keeps
(`SPEC.md` §6.5). Without it this is not a law: the pushed filter evaluates `e`
on left rows that have no pair, for instance when `r` is empty
(`Tests/Filter.lean`). -/
theorem filter_join_left {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) :=
  fun M hM ρ => filter_join_left_rel l r c e (fun x => he M hM (.row x ρ)) (Or.inl rfl)

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an equivalence (`Equiv`) when `e` and `c` are semantically error-free
(`SPEC.md` §6.5). -/
theorem filter_join_right_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e) (hc : Expr.ErrorFree C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) :=
  fun M hM ρ => filter_join_right_rel l r c e (fun y => he M hM (.row y ρ))
    (Or.inr ⟨rfl, fun xy => hc M hM (.row xy ρ)⟩)

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free: `c` is evaluated only on the pairs whose right row `e` keeps
(`SPEC.md` §6.5). -/
theorem filter_join_right {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) :=
  fun M hM ρ => filter_join_right_rel l r c e (fun y => he M hM (.row y ρ)) (Or.inl rfl)

/-! ## Rule soundness -/

/-- Soundness of `filterPushDistinct` at `Refines`. -/
theorem filterPushDistinct_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterPushDistinct p = some q) :
    Refines C p q := by
  unfold filterPushDistinct at h
  split at h
  · cases h; exact filter_distinct _ _
  · cases h

/-- Soundness of `filterPushDistinctEquiv` at `Equiv`. -/
theorem filterPushDistinctEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushDistinctEquiv p = some q) :
    Equiv C p q := by
  unfold filterPushDistinctEquiv at h
  split at h
  · obtain ⟨hkb, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true] at hkb
    exact filter_distinct_equiv _ _ (Expr.respectsKeys_sound hkb.1) hkb.2
  · cases h

/-- Soundness of `filterPushProject` at `RefinesRemoveErr`. -/
theorem filterPushProject_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterPushProject p = some q) :
    RefinesRemoveErr C p q := by
  unfold filterPushProject at h
  split at h
  · cases h; exact filter_project _ _ _
  · cases h

/-- Soundness of `filterPushProjectEquiv` at `Equiv`. -/
theorem filterPushProjectEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushProjectEquiv p = some q) :
    Equiv C p q := by
  unfold filterPushProjectEquiv at h
  split at h
  · obtain ⟨hes, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact filter_project_equiv _ _ _ (Exprs.errorFree_sound hes)
  · cases h

/-- Soundness of `filterIntoJoin` at `Equiv`. -/
theorem filterIntoJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterIntoJoin p = some q) :
    Equiv C p q := by
  unfold filterIntoJoin at h
  split at h
  · obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact filter_join _ _ _ _ (Expr.errorFree_sound he)
  · cases h

/-- Soundness of `filterPushJoinLeft` at `RefinesRemoveErr`. The rule reads the
predicate on the left columns with `renameOpt`, which the renaming back to the
join's columns inverts (`Expr.rename_renameOpt`). -/
theorem filterPushJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinLeft p = some q) :
    RefinesRemoveErr C p q := by
  unfold filterPushJoinLeft at h
  split at h
  · split at h
    · rename_i hren
      obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      rw [← Expr.rename_renameOpt
        (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) _ hren]
      exact filter_join_left _ _ _ _ (Expr.errorFree_sound he)
    · cases h
  · cases h

/-- Soundness of `filterPushJoinLeftEquiv` at `Equiv`. -/
theorem filterPushJoinLeftEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinLeftEquiv p = some q) :
    Equiv C p q := by
  unfold filterPushJoinLeftEquiv at h
  split at h
  · split at h
    · rename_i hren
      obtain ⟨hec, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true] at hec
      rw [← Expr.rename_renameOpt
        (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) _ hren]
      exact filter_join_left_equiv _ _ _ _ (Expr.errorFree_sound hec.1) (Expr.errorFree_sound hec.2)
    · cases h
  · cases h

/-- Soundness of `filterPushJoinRight` at `RefinesRemoveErr`. -/
theorem filterPushJoinRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinRight p = some q) :
    RefinesRemoveErr C p q := by
  unfold filterPushJoinRight at h
  split at h
  · split at h
    · rename_i hren
      obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      rw [← Expr.rename_renameOpt
        (PRen.mapHead_rightInv fun col _ hc => Col.inr_of_dropLeft col hc) _ hren]
      exact filter_join_right _ _ _ _ (Expr.errorFree_sound he)
    · cases h
  · cases h

/-- Soundness of `filterPushJoinRightEquiv` at `Equiv`. -/
theorem filterPushJoinRightEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushJoinRightEquiv p = some q) :
    Equiv C p q := by
  unfold filterPushJoinRightEquiv at h
  split at h
  · split at h
    · rename_i hren
      obtain ⟨hec, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true] at hec
      rw [← Expr.rename_renameOpt
        (PRen.mapHead_rightInv fun col _ hc => Col.inr_of_dropLeft col hc) _ hren]
      exact filter_join_right_equiv _ _ _ _ (Expr.errorFree_sound hec.1) (Expr.errorFree_sound hec.2)
    · cases h
  · cases h

/-! ## Non-vacuity examples -/

open Examples

/-- Concrete example: `filter_distinct` on a base table with any predicate. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Refines [] (.filter (.distinct (.scan t)) e) (.distinct (.filter (.scan t) e)) :=
  filter_distinct (.scan t) e

-- The example of `filter_distinct_equiv` is in `Dialects/PostgresLawful.lean`: its
-- hypothesis `keyIsId boolTy` holds of a concrete dialect, which this polymorphic
-- module does not import.

/-- Concrete example: `filter_project` with any projection and predicate. -/
example (t : Table D) {s' : Schema D} (es : Exprs D [.row t.schema] s')
    (e : Expr D [.row s'] D.boolTy) :
    RefinesRemoveErr [] (.filter (.project (.scan t) es) e)
      (.project (.filter (.scan t) (e.subst (Sub.ofExprs es))) es) :=
  filter_project (.scan t) es e

/-- Concrete example: `filter_project_equiv` projecting `TRUE IS NULL`, which cannot
fail. -/
example [LawfulDialect D] (t : Table D) (e : Expr D [.row [D.boolTy]] D.boolTy) :
    Equiv []
      (.filter (.project (.scan t) (.cons trueIsNull .nil)) e)
      (.project (.filter (.scan t) (e.subst (Sub.ofExprs (.cons trueIsNull .nil))))
        (.cons trueIsNull .nil)) :=
  filter_project_equiv (.scan t) (.cons trueIsNull .nil) e (Exprs.errorFree_sound rfl)

/-- Concrete example: `filter_join` on two base tables with `TRUE IS NULL`. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c) trueIsNull)
      (.join .inner (.scan t₁) (.scan t₂) (.and c trueIsNull)) :=
  filter_join (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_left_equiv` on two base tables. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) trueIsNull)
        ((trueIsNull : Expr D [.row t₁.schema] D.boolTy).rename
          (Ren.mapHead (Col.inl (b := t₂.schema)))))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) trueIsNull) :=
  filter_join_left_equiv (.scan t₁) (.scan t₂) trueIsNull trueIsNull
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_left` applies with an arbitrary join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c)
        ((trueIsNull : Expr D [.row t₁.schema] D.boolTy).rename
          (Ren.mapHead (Col.inl (b := t₂.schema)))))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) c) :=
  filter_join_left (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_right_equiv` on two base tables. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) trueIsNull)
        ((trueIsNull : Expr D [.row t₂.schema] D.boolTy).rename
          (Ren.mapHead (Col.inr (a := t₁.schema)))))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) trueIsNull) :=
  filter_join_right_equiv (.scan t₁) (.scan t₂) trueIsNull trueIsNull
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)

/-- Concrete example: `filter_join_right` applies with an arbitrary join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c)
        ((trueIsNull : Expr D [.row t₂.schema] D.boolTy).rename
          (Ren.mapHead (Col.inr (a := t₁.schema)))))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) c) :=
  filter_join_right (.scan t₁) (.scan t₂) c trueIsNull (Expr.errorFree_sound rfl)

end Sqlemma
