module

public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Filter

/-!
# Filter pushdown below `distinct` and `project`

Proves the filter laws of `SPEC.md` §12 step 6 that move a filter below
`distinct` or below a `project`, and the soundness of their rules in
`Rewrite/Filter.lean` (`SPEC.md` §6.5, §8.1):

* below `distinct` (`filter_distinct`, `filter_distinct_equiv`): unconditionally
  a choice refinement, and an equivalence when the predicate has one truth value
  on each key class;
* below `project` (`filter_project`, `filter_project_equiv`): unconditionally an
  error-removing refinement, and an equivalence when the projected expressions
  cannot fail.

Both proofs read each Core expression as a deterministic function of the row
(`exists_det_truthOf`, `evalEs_subsingleton`): the pushed filter below `project`
copies the projected expressions into its predicate, which is sound only because
those copies return the same value as the originals.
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

/-- The row of `NULL`s: the value a total reading of a projection takes where the
projection fails, which no law observes. -/
private def nullRow : (s : Schema D) → Row D s
  | [] => .nil
  | _ :: s => .cons none (nullRow s)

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
  obtain ⟨G, hG⟩ : ∃ G : Row D s → Except Unit (Row D s'),
      ∀ r, evalEs M (.row r ρ) es = {G r} :=
    Classical.axiomOfChoice fun r => outcomes_eq_singleton_of_nonempty_subsingleton
      (evalEs_nonempty M (.row r ρ) es) (evalEs_subsingleton M (.row r ρ) es)
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ e
  obtain ⟨h, hh⟩ := exists_det_truthOf M ρ (e.subst (Sub.ofExprs es))
  let k : Row D s → Row D s' := fun r =>
    match G r with
    | .ok r' => r'
    | .error _ => nullRow s'
  have hk : ∀ r, G r ≠ .error () → G r = .ok (k r) := fun r hr => by
    cases hGr : G r with
    | error u => cases u; exact absurd hGr hr
    | ok r' => simp only [k, hGr]
  -- Where `es` succeeds, the pushed predicate reads the projected row (`evalE_subst`).
  have hhk : ∀ r, G r ≠ .error () → h r = f (k r) := fun r hr => by
    have hmem : .ok (k r) ∈ evalEs M (.row r ρ) es := by rw [hG r, hk r hr]; rfl
    have hfr := hf (k r)
    rw [← evalE_subst M (SubAgrees.ofExprs M hmem) e, hh r] at hfr
    exact Set.singleton_injective hfr
  simp only [eval, Outcomes.bind_assoc, hG, hf, hh]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  rcases hg with rfl | ⟨rfl, hes⟩
  · intro hne
    have hGb : ¬ ∃ x ∈ b, G x = .error () := fun hex => hne (by
      simp only [evalBagMap_singleton b G k hk, hex, ↓reduceIte, Outcomes.bind_err]
      rfl)
    rw [filter_project_bag b G k hk f h hhk hGb]
  · have hGb : ¬ ∃ x ∈ b, G x = .error () := fun ⟨x, _, hGx⟩ =>
      hes x (by rw [hG x, hGx]; rfl)
    exact (filter_project_bag b G k hk f h hhk hGb).symm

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

/-! ## Rule soundness -/

/-- Soundness of `filterPushDistinct` at `Refines`. -/
theorem filterPushDistinct_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterPushDistinct p = some q) :
    Refines C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | distinct p₀ =>
      simp only [filterPushDistinct, Option.some.injEq] at h
      subst h
      exact filter_distinct p₀ e
    | _ => simp only [filterPushDistinct, reduceCtorEq] at h
  | _ => simp only [filterPushDistinct, reduceCtorEq] at h

/-- Soundness of `filterPushDistinctEquiv` at `Equiv`. -/
theorem filterPushDistinctEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushDistinctEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | distinct p₀ =>
      simp only [filterPushDistinctEquiv] at h
      split at h
      · rename_i hkb
        simp only [Bool.and_eq_true] at hkb
        cases h
        exact filter_distinct_equiv p₀ e (Expr.respectsKeys_sound hkb.1) hkb.2
      · cases h
    | _ => simp only [filterPushDistinctEquiv, reduceCtorEq] at h
  | _ => simp only [filterPushDistinctEquiv, reduceCtorEq] at h

/-- Soundness of `filterPushProject` at `RefinesRemoveErr`. -/
theorem filterPushProject_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : filterPushProject p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | project p₀ es =>
      simp only [filterPushProject, Option.some.injEq] at h
      subst h
      exact filter_project p₀ es e
    | _ => simp only [filterPushProject, reduceCtorEq] at h
  | _ => simp only [filterPushProject, reduceCtorEq] at h

/-- Soundness of `filterPushProjectEquiv` at `Equiv`. -/
theorem filterPushProjectEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : filterPushProjectEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | filter p' e =>
    cases p' with
    | project p₀ es =>
      simp only [filterPushProjectEquiv] at h
      split at h
      · rename_i hes
        cases h
        exact filter_project_equiv p₀ es e (Exprs.errorFree_sound hes)
      · cases h
    | _ => simp only [filterPushProjectEquiv, reduceCtorEq] at h
  | _ => simp only [filterPushProjectEquiv, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

/-- `TRUE IS NULL`, which is `FALSE`: a predicate that cannot fail and respects
keys, for the examples. -/
private abbrev trueIsNull {Γ : Ctx D} : Expr D Γ D.boolTy := .isNull (.lit (some (D.ofBool true)))

/-- Concrete example: `filter_distinct` on a base table with any predicate. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Refines [] (.filter (.distinct (.scan t)) e) (.distinct (.filter (.scan t) e)) :=
  filter_distinct (.scan t) e

/-- Concrete example: `filter_distinct_equiv` on a base table, at any dialect whose
Boolean keys are injective (`Postgres` is one). -/
example [LawfulDialect D] (hb : D.keyIsId D.boolTy = true) (t : Table D) :
    Equiv (Γ := []) [] (.filter (.distinct (.scan t)) trueIsNull)
      (.distinct (.filter (.scan t) trueIsNull)) :=
  filter_distinct_equiv (.scan t) trueIsNull (Expr.respectsKeys_sound rfl) hb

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

end Sqlemma
