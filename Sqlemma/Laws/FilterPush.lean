module

public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Subst

/-!
# Filter pushdown

Proves the filter laws of `SPEC.md` §12 step 6 that move a filter below another
operator, and the soundness of their rules in `Rewrite/Filter.lean`
(`SPEC.md` §6.5, §8.1):

* below `distinct` (`filter_push_distinct`, `filter_push_distinct_equiv`):
  unconditionally a choice refinement, and an equivalence when the predicate has
  one outcome set on each key class;
* below `project` (`filter_push_project`, `filter_push_project_equiv`): when the
  projected expressions are deterministic, an error-removing refinement, and an
  equivalence when they also cannot fail;
* into an inner join's condition (`filter_into_join`), an equivalence when the
  filter cannot fail;
* below one side of an inner join (`filter_push_join_left_equiv`,
  `filter_push_join_left`, `filter_push_join_right_equiv`,
  `filter_push_join_right`), when the filter cannot fail: an error-removing
  refinement unconditionally, and an equivalence when the filter is also
  deterministic and the join condition cannot fail.

Every determinism hypothesis is explicit: `filter_push_project*` asks
`Exprs.Deterministic C es` because the rewrite copies `es` into the pushed
predicate, and `filter_push_join_{left,right}_equiv` asks `Expr.Deterministic C e`
because the rewrite evaluates `e` once per input row instead of once per pair.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Below `distinct` -/

private theorem diverge_mem_evalListFilter_iff {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ {xs : List α}, .diverge ∈ evalListFilter xs p ↔
      (∃ x ∈ xs, .diverge ∈ p x) ∧ ∀ y ∈ xs, ∃ r ∈ p y, r ≠ .err
  | [] => by
    simp only [evalListFilter, Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq,
      List.not_mem_nil, false_and, exists_false]
  | x :: xs => by
    constructor
    · rintro ⟨rx, hrx, rxs, hrxs, hm⟩
      cases rx with
      | err => cases rxs <;> cases hm
      | diverge =>
        cases rxs with
        | err => cases hm
        | diverge =>
          obtain ⟨_, hall⟩ := diverge_mem_evalListFilter_iff.mp hrxs
          refine ⟨⟨x, List.mem_cons_self, hrx⟩, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨.diverge, hrx, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
          · exact hall y hy'
        | ok bs =>
          have hall : ∀ y ∈ xs, ∃ r ∈ p y, r ≠ .err := fun y hy => by
            have hok : .ok (bs : Multiset α) ∈ evalBagFilter (xs : Multiset α) p :=
              ⟨xs, rfl, .ok bs, hrxs, rfl⟩
            obtain ⟨bDrop, hsplit, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hok
            have hy' : y ∈ (bs : Multiset α) + bDrop := hsplit ▸ Multiset.mem_coe.mpr hy
            rcases Multiset.mem_add.mp hy' with h1 | h2
            · exact ⟨.ok (some true), hkeep y h1, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
            · obtain ⟨v, _, hv⟩ := hdrop y h2
              exact ⟨.ok v, hv, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
          refine ⟨⟨x, List.mem_cons_self, hrx⟩, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨.diverge, hrx, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
          · exact hall y hy'
      | ok v =>
        cases rxs with
        | err => cases hm
        | ok _ => cases hm
        | diverge =>
          obtain ⟨⟨z, hz, hzd⟩, hall⟩ := diverge_mem_evalListFilter_iff.mp hrxs
          refine ⟨⟨z, List.mem_cons_of_mem x hz, hzd⟩, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨.ok v, hrx, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩
          · exact hall y hy'
    · rintro ⟨⟨z, hz, hzd⟩, hall⟩
      have hall_xs : ∀ y ∈ xs, ∃ r ∈ p y, r ≠ .err := fun y hy => hall y (List.mem_cons_of_mem x hy)
      rcases List.mem_cons.mp hz with rfl | hz'
      · by_cases hxd : ∃ y ∈ xs, .diverge ∈ p y
        · exact ⟨.diverge, hzd, .diverge, diverge_mem_evalListFilter_iff.mpr ⟨hxd, hall_xs⟩, rfl⟩
        · have hok : ∃ bs : List α, .ok bs ∈ evalListFilter xs p := by
            clear hzd hall hz
            induction xs with
            | nil => exact ⟨[], rfl⟩
            | cons a as ih =>
              have ha : ∃ v, .ok v ∈ p a := by
                obtain ⟨r, hr, hne⟩ := hall_xs a List.mem_cons_self
                cases r with
                | err => exact absurd rfl hne
                | diverge => exact absurd ⟨a, List.mem_cons_self, hr⟩ hxd
                | ok v => exact ⟨v, hr⟩
              obtain ⟨v, hv⟩ := ha
              have hxd' : ¬ ∃ y ∈ as, .diverge ∈ p y :=
                fun ⟨y, hy, hyd⟩ => hxd ⟨y, List.mem_cons_of_mem a hy, hyd⟩
              have hall' : ∀ y ∈ as, ∃ r ∈ p y, r ≠ .err :=
                fun y hy => hall_xs y (List.mem_cons_of_mem a hy)
              obtain ⟨bs, hbs⟩ := ih hall' hxd'
              exact ⟨if v = some true then a :: bs else bs, .ok v, hv, .ok bs, hbs, rfl⟩
          obtain ⟨bs, hbs⟩ := hok
          exact ⟨.diverge, hzd, .ok bs, hbs, rfl⟩
      · obtain ⟨rx, hrx, hne⟩ := hall x List.mem_cons_self
        have hxs_div : .diverge ∈ evalListFilter xs p :=
          diverge_mem_evalListFilter_iff.mpr ⟨⟨z, hz', hzd⟩, hall_xs⟩
        cases rx with
        | err => exact absurd rfl hne
        | diverge => exact ⟨.diverge, hrx, .diverge, hxs_div, rfl⟩
        | ok v => exact ⟨.ok v, hrx, .diverge, hxs_div, rfl⟩

private theorem diverge_mem_evalBagFilter_iff {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} :
    .diverge ∈ evalBagFilter b p ↔
      (∃ x ∈ b, .diverge ∈ p x) ∧ ∀ y ∈ b, ∃ r ∈ p y, r ≠ .err := by
  refine Quotient.inductionOn b fun xs => ?_
  change .diverge ∈ evalBagFilter (xs : Multiset α) p ↔ _
  rw [evalBagFilter_ofList]
  constructor
  · rintro ⟨r, hr, hrm⟩
    cases r <;> cases hrm
    obtain ⟨⟨x, hx, hxd⟩, hall⟩ := diverge_mem_evalListFilter_iff.mp hr
    exact ⟨⟨x, Multiset.mem_coe.mpr hx, hxd⟩, fun y hy => hall y (Multiset.mem_coe.mp hy)⟩
  · rintro ⟨⟨x, hx, hxd⟩, hall⟩
    exact ⟨.diverge, diverge_mem_evalListFilter_iff.mpr
      ⟨⟨x, Multiset.mem_coe.mp hx, hxd⟩, fun y hy => hall y (Multiset.mem_coe.mpr hy)⟩, rfl⟩

/-- On one bag `b` and any total predicate `p`, every outcome of filtering and
then choosing representatives is an outcome of choosing representatives and then
filtering. -/
private theorem filter_push_distinct_bag {s : Schema D} (b : Bag D s)
    (p : Row D s → Outcomes (Option Bool)) (hp : ∀ x, (p x).Nonempty) :
    Outcomes.Rel .refines ((distinctOutcomes b).bind fun out => evalBagFilter out p)
      ((evalBagFilter b p).bind distinctOutcomes) := by
  rintro r (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b', hb', hr⟩)
  · obtain ⟨x, hx, hxe⟩ := (error_mem_evalBagFilter_iff hp).mp herr
    obtain ⟨out, hrep, hxo⟩ := exists_isDistinctRep_mem hx
    exact Or.inr (Or.inr ⟨out, ⟨out, hrep, rfl⟩, error_mem_evalBagFilter_of_mem hp hxo hxe⟩)
  · obtain ⟨⟨x, hx, hxd⟩, hnoerr⟩ := diverge_mem_evalBagFilter_iff.mp hdiv
    obtain ⟨out, hrep, hxo⟩ := exists_isDistinctRep_mem hx
    exact Or.inr (Or.inr ⟨out, ⟨out, hrep, rfl⟩,
      diverge_mem_evalBagFilter_iff.mpr ⟨⟨x, hxo, hxd⟩, fun y hy => hnoerr y (hrep.1 y hy)⟩⟩)
  · obtain ⟨out', hrep', rfl⟩ := hr
    obtain ⟨bDrop, hb_split, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hb'
    let bRest := b.filter fun x => Row.key x ∉ out'.map Row.key
    obtain ⟨repRest, hrepRest⟩ := exists_isDistinctRep bRest
    have hrest_sub : ∀ x ∈ bRest, x ∈ bDrop := by
      intro x hx
      obtain ⟨hxb, hnotk⟩ := Multiset.mem_filter.mp hx
      have hnotb' : x ∉ b' := fun hxb' => hnotk (hrep'.2.2 x hxb')
      rw [hb_split, Multiset.mem_add] at hxb
      exact hxb.resolve_left hnotb'
    have hrep : IsDistinctRep b (out' + repRest) := by
      refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
      · rcases Multiset.mem_add.mp hy with hy' | hy'
        · exact hb_split ▸ Multiset.mem_add.mpr (Or.inl (hrep'.1 y hy'))
        · exact (Multiset.mem_filter.mp (hrepRest.1 y hy')).1
      · rw [Multiset.map_add, Multiset.nodup_add]
        refine ⟨hrep'.2.1, hrepRest.2.1, Multiset.disjoint_left.mpr fun {k} hk₁ hk₂ => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk₂
        exact (Multiset.mem_filter.mp (hrepRest.1 y hy)).2 hk₁
      · rw [Multiset.map_add, Multiset.mem_add]
        by_cases hk : Row.key y ∈ out'.map Row.key
        · exact Or.inl hk
        · exact Or.inr (hrepRest.2.2 y (Multiset.mem_filter.mpr ⟨hy, hk⟩))
    exact Or.inr (Or.inr ⟨out' + repRest, ⟨out' + repRest, hrep, rfl⟩,
      ok_mem_evalBagFilter_iff.mpr ⟨repRest, rfl, fun y hy => hkeep y (hrep'.1 y hy),
        fun y hy => hdrop y (hrest_sub y (hrepRest.1 y hy))⟩⟩)

/-- On one bag `b` and any total predicate `p` with the same outcome set on
key-equal rows, choosing representatives and then filtering has exactly the
outcomes of filtering and then choosing representatives. -/
private theorem filter_push_distinct_bag_equiv {s : Schema D} (b : Bag D s)
    (p : Row D s → Outcomes (Option Bool)) (hp : ∀ x, (p x).Nonempty)
    (hp_eq : ∀ x y : Row D s, Row.key x = Row.key y → p x = p y) :
    ((distinctOutcomes b).bind fun out => evalBagFilter out p) =
      (evalBagFilter b p).bind distinctOutcomes := by
  refine Set.Subset.antisymm ?_ (filter_push_distinct_bag b p hp)
  rintro r (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨out, ⟨out₀, hrep, hout⟩, hr⟩)
  · exact absurd herr (error_not_mem_distinctOutcomes b)
  · exact absurd hdiv (diverge_not_mem_distinctOutcomes b)
  · cases hout
    cases r with
    | err =>
      obtain ⟨x, hx, hxe⟩ := (error_mem_evalBagFilter_iff hp).mp hr
      exact Or.inl ⟨rfl, error_mem_evalBagFilter_of_mem hp (hrep.1 x hx) hxe⟩
    | diverge =>
      obtain ⟨⟨x, hx, hxd⟩, hnoerr⟩ := diverge_mem_evalBagFilter_iff.mp hr
      refine Or.inr (Or.inl ⟨rfl, diverge_mem_evalBagFilter_iff.mpr ⟨⟨x, hrep.1 x hx, hxd⟩, ?_⟩⟩)
      intro y hy
      obtain ⟨z, hz, hkz⟩ := Multiset.mem_map.mp (hrep.2.2 y hy)
      rw [← hp_eq z y hkz]
      exact hnoerr z hz
    | ok out' =>
      obtain ⟨outDrop, hout_split, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hr
      let b' := b.filter fun x => Row.key x ∈ out'.map Row.key
      let bDrop := b.filter fun x => Row.key x ∉ out'.map Row.key
      have hb' : .ok b' ∈ evalBagFilter b p := by
        refine ok_mem_evalBagFilter_iff.mpr
          ⟨bDrop, (Multiset.filter_add_not _ b).symm, fun y hy => ?_, fun y hy => ?_⟩
        · obtain ⟨_, hk⟩ := Multiset.mem_filter.mp hy
          obtain ⟨z, hz, hkz⟩ := Multiset.mem_map.mp hk
          rw [← hp_eq z y hkz]
          exact hkeep z hz
        · obtain ⟨hyb, hnotk⟩ := Multiset.mem_filter.mp hy
          obtain ⟨z, hz, hkz⟩ := Multiset.mem_map.mp (hrep.2.2 y hyb)
          have hnotz : z ∉ out' := fun hz' => hnotk (hkz ▸ Multiset.mem_map_of_mem Row.key hz')
          rw [hout_split, Multiset.mem_add] at hz
          rw [← hp_eq z y hkz]
          exact hdrop z (hz.resolve_left hnotz)
      have hrep' : IsDistinctRep b' out' := by
        have hle : out' ≤ out := hout_split ▸ Multiset.le_add_right out' outDrop
        exact ⟨fun y hy => Multiset.mem_filter.mpr
            ⟨hrep.1 y (Multiset.mem_of_le hle hy), Multiset.mem_map_of_mem Row.key hy⟩,
          Multiset.nodup_of_le (Multiset.map_le_map hle) hrep.2.1,
          fun y hy => (Multiset.mem_filter.mp hy).2⟩
      exact Or.inr (Or.inr ⟨b', hb', ⟨out', hrep', rfl⟩⟩)

/-- A predicate that respects keys, at a dialect whose Boolean grouping keys are
injective, has the same truth-value outcome set on key-equal rows. -/
private theorem evalE_map_truthOf_eq_of_key_eq [LawfulDialect D] {C : List (Constraint D)}
    {M : Model D} (hM : M ⊨ C) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    {e : Expr D (.row s :: Γ) D.boolTy} (hk : Expr.RespectsKeys C e)
    (hb : D.keyIsId D.boolTy = true) {x y : Row D s} (hxy : Row.key x = Row.key y) :
    (evalE M (.row x ρ) e).map truthOf = (evalE M (.row y ρ) e).map truthOf := by
  have hsub : ∀ {u v : Row D s}, Row.key u = Row.key v →
      (evalE M (.row u ρ) e).map truthOf ⊆ (evalE M (.row v ρ) e).map truthOf := by
    intro u v huv r hr
    have hag := hk M hM (.row u ρ) (.row v ρ) (.row huv (Valuation.KeyEq.refl ρ))
    rcases hr with ⟨w, hw, rfl⟩
    cases w with
    | err => exact ⟨.err, hag.1 hw, rfl⟩
    | diverge => exact ⟨.diverge, hag.2.1 hw, rfl⟩
    | ok a =>
      obtain ⟨a', ha', hkey⟩ := hag.2.2 a hw
      have haa : a = a' :=
        Option.map_injective (fun a₁ a₂ h => LawfulDialect.keyIsId_spec _ hb a₁ a₂ h) hkey
      exact ⟨.ok a', ha', by rw [haa]⟩
  exact Set.Subset.antisymm (hsub hxy) (hsub hxy.symm)

/-- Pushing a filter below `distinct`, `σ[e](δ(p)) → δ(σ[e](p))`, is unconditionally
a choice refinement (`Refines`): whatever the rewrite returns, the original returns
under some choice of representatives (`SPEC.md` §5.1, §6.5). It is not an
equivalence when `gkey` is not injective and `e` tells apart key-equal rows: the
original may keep a representative `e` rejects, where the rewrite keeps one `e`
accepts (`Tests/FilterPush.lean`). -/
theorem filter_push_distinct [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Refines C (.filter (.distinct p) e) (.distinct (.filter p e)) := by
  intro M _ ρ
  simp only [eval, Outcomes.bind_assoc]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b =>
    filter_push_distinct_bag b _ fun x => evalE_map_truthOf_nonempty M (.row x ρ) e

/-- Pushing a filter below `distinct`, `σ[e](δ(p)) → δ(σ[e](p))`, is an equivalence
(`Equiv`) when `e` respects keys and the dialect's Boolean grouping keys are
injective: `e` then has one outcome set on each key class, so which
representative is kept does not matter (`SPEC.md` §5.1, §6.5, §7). -/
theorem filter_push_distinct_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy)
    (hk : Expr.RespectsKeys C e) (hb : D.keyIsId D.boolTy = true) :
    Equiv C (.filter (.distinct p) e) (.distinct (.filter p e)) := by
  intro M hM ρ
  simp only [eval, Outcomes.bind_assoc]
  exact Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun b =>
    (filter_push_distinct_bag_equiv b _ (fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
      fun _ _ hxy => evalE_map_truthOf_eq_of_key_eq hM ρ hk hb hxy).symm

/-! ## Below `project` -/

/-- On one bag `b` on which a deterministic projection `G` (with values `k`) cannot
fail, projecting and then filtering by `p` is filtering by `q` and then
projecting, when `q` agrees with `p ∘ k` on every element of `b`. -/
private theorem filter_push_project_bag {α β : Type} (b : Multiset α) (G : α → Outcome β)
    (k : α → β) (hk : ∀ x, G x ≠ .err → G x ≠ .diverge → G x = .ok (k x))
    (p : β → Outcomes (Option Bool)) (q : α → Outcomes (Option Bool))
    (hq : ∀ x ∈ b, q x = p (k x)) (hG : ¬ ∃ x ∈ b, G x = .err)
    (hGd : ¬ ∃ x ∈ b, G x = .diverge) :
    ((evalBagMap b fun x => {G x}).bind fun b' => evalBagFilter b' p) =
      (evalBagFilter b q).bind fun b'' => evalBagMap b'' fun x => {G x} := by
  rw [evalBagMap_singleton b G k hk]
  simp only [hG, hGd, ↓reduceIte, Outcomes.bind_pure, evalBagFilter_map,
    ← evalBagFilter_congr hq, ← Outcomes.bind_pure_comp]
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b'', hb'', hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · have hGb'' : ¬ ∃ x ∈ b'', G x = .err :=
        fun ⟨x, hx, hGx⟩ => hG ⟨x, (mem_of_ok_mem_evalBagFilter hb'' x hx).1, hGx⟩
      have hGdb'' : ¬ ∃ x ∈ b'', G x = .diverge :=
        fun ⟨x, hx, hGx⟩ => hGd ⟨x, (mem_of_ok_mem_evalBagFilter hb'' x hx).1, hGx⟩
      refine Or.inr (Or.inr ⟨b'', hb'', ?_⟩)
      dsimp only
      rw [evalBagMap_singleton b'' G k hk]
      simpa only [hGb'', hGdb'', ↓reduceIte] using hr
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b'', hb'', hr⟩)
    · exact Or.inl ⟨rfl, herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
    · have hGb'' : ¬ ∃ x ∈ b'', G x = .err :=
        fun ⟨x, hx, hGx⟩ => hG ⟨x, (mem_of_ok_mem_evalBagFilter hb'' x hx).1, hGx⟩
      have hGdb'' : ¬ ∃ x ∈ b'', G x = .diverge :=
        fun ⟨x, hx, hGx⟩ => hGd ⟨x, (mem_of_ok_mem_evalBagFilter hb'' x hx).1, hGx⟩
      dsimp only at hr
      rw [evalBagMap_singleton b'' G k hk] at hr
      simp only [hGb'', hGdb'', ↓reduceIte] at hr
      exact Or.inr (Or.inr ⟨b'', hb'', hr⟩)

/-- Both sides of `filter_push_project`, related by `g` when `es` is deterministic
and terminating, and either `g` removes errors or `es` cannot fail. -/
private theorem filter_push_project_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {s s' : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s')
    (e : Expr D (.row s' :: Γ) D.boolTy)
    (hes_det : ∀ r, (evalEs M (.row r ρ) es).Subsingleton)
    (hes_term : ∀ r, .diverge ∉ evalEs M (.row r ρ) es) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ r, .err ∉ evalEs M (.row r ρ) es)) :
    Outcomes.Rel g (eval M ρ (.filter (.project p es) e))
      (eval M ρ (.project (.filter p (e.subst (Sub.ofExprs es))) es)) := by
  obtain ⟨G, k, hG, hk⟩ := exists_det_evalEs M ρ es hes_det
  simp only [eval, Outcomes.bind_assoc, hG]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  have hGd : ¬ ∃ x ∈ b, G x = .diverge := fun ⟨x, _, hGx⟩ =>
    hes_term x (by rw [hG x, hGx]; rfl)
  refine Outcomes.Rel.of_eq_of_err (F := ∃ x ∈ b, G x = .err) (fun hGb => ?_)
    (fun hGb => by simp only [evalBagMap_singleton b G k hk, hGb, ↓reduceIte, Outcomes.bind_err]; rfl)
    (hg.imp_right (And.imp_right fun hes ⟨x, _, hGx⟩ => hes x (by rw [hG x, hGx]; rfl)))
  refine (filter_push_project_bag b G k hk _ _ (fun x hx => ?_) hGb hGd).symm
  have hne : G x ≠ .err := fun he => hGb ⟨x, hx, he⟩
  have hnd : G x ≠ .diverge := fun hd => hGd ⟨x, hx, hd⟩
  have hmem : .ok (k x) ∈ evalEs M (.row x ρ) es := by rw [hG x, hk x hne hnd]; rfl
  rw [evalE_subst M (SubAgrees.ofExprs M hmem (hes_det x)) e]

/-- Pushing a filter below a `project`, `σ[e](π[es](p)) → π[es](σ[e[es]](p))`,
is an error-removing refinement (`RefinesRemoveErr`) when `es` is deterministic
and terminating (`SPEC.md` §6.5). -/
theorem filter_push_project [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s') (e : Expr D (.row s' :: Γ) D.boolTy)
    (hes_det : Exprs.Deterministic C es) (hes_term : Exprs.Terminates C es) :
    RefinesRemoveErr C (.filter (.project p es) e)
      (.project (.filter p (e.subst (Sub.ofExprs es))) es) :=
  fun M hM ρ => filter_push_project_rel p es e
    (fun r => hes_det M hM (.row r ρ)) (fun r => hes_term M hM (.row r ρ)) (Or.inl rfl)

/-- Pushing a filter below a `project`, `σ[e](π[es](p)) → π[es](σ[e[es]](p))`, is
an equivalence (`Equiv`) when `es` is error-free, terminating, and deterministic
(`SPEC.md` §6.5). -/
theorem filter_push_project_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    (p : Plan D Γ s) (es : Exprs D (.row s :: Γ) s') (e : Expr D (.row s' :: Γ) D.boolTy)
    (hes : Exprs.ErrorFree C es) (hes_det : Exprs.Deterministic C es)
    (hes_term : Exprs.Terminates C es) :
    Equiv C (.filter (.project p es) e) (.project (.filter p (e.subst (Sub.ofExprs es))) es) :=
  fun M hM ρ => filter_push_project_rel p es e
    (fun r => hes_det M hM (.row r ρ)) (fun r => hes_term M hM (.row r ρ))
    (Or.inr ⟨rfl, fun r => hes M hM (.row r ρ)⟩)

/-! ## Into an inner join's condition -/

/-- Moving a filter into an inner join's condition, `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`,
is an equivalence (`Equiv`) when `e` is semantically error-free and terminating
(`SPEC.md` §6.5). -/
theorem filter_into_join [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) :
    Equiv C (.filter (.join .inner l r c) e) (.join .inner l r (.and c e)) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.bind_both, evalE_and_map_truthOf]
  congr 1; funext bl br
  exact evalBagFilter_and _ (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) e)
    (fun xy _ => error_not_mem_map_truthOf (he M hM (.row xy ρ)))
    (fun xy _ => diverge_not_mem_map_truthOf (het M hM (.row xy ρ)))

/-! ## Below one side of an inner join -/

/-- Bag-level `RefinesRemoveErr` core shared by `filter_push_join_left` and
`filter_push_join_right`: when `pe` cannot fail or diverge and `pc` cannot
diverge, filtering `b` by `pe` first and then forming the pairs and filtering by
`pc` refines removing errors from forming all pairs, filtering by `pc`, and then
filtering by `pe ∘ proj`. -/
private theorem filter_push_join_bag_removeErr {α β : Type} (b : Multiset α)
    (pairs : Multiset α → Multiset β)
    (hpairs_add : ∀ b₁ b₂, pairs (b₁ + b₂) = pairs b₁ + pairs b₂)
    (proj : β → α) (hproj : ∀ b' y, y ∈ pairs b' → proj y ∈ b')
    (pc : β → Outcomes (Option Bool)) (hpc : ∀ y, (pc y).Nonempty)
    (hpc_nd : ∀ y, .diverge ∉ pc y)
    (pe : α → Outcomes (Option Bool)) (hpe_ne : ∀ x, .err ∉ pe x)
    (hpe_nd : ∀ x, .diverge ∉ pe x) :
    Outcomes.Rel .refinesRemoveErr
      ((evalBagFilter (pairs b) pc).bind fun bs => evalBagFilter bs fun y => pe (proj y))
      ((evalBagFilter b pe).bind fun b' => evalBagFilter (pairs b') pc) := by
  intro hne r hr
  have hno_c : ∀ y ∈ pairs b, .err ∉ pc y := fun y hy herr => hne <|
    Or.inl ⟨rfl, error_mem_evalBagFilter_of_mem hpc hy herr⟩
  rcases hr with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b', hb', hr⟩
  · exact absurd herr (error_not_mem_evalBagFilter hpe_ne)
  · exact absurd hdiv (diverge_not_mem_evalBagFilter hpe_nd)
  · obtain ⟨bDrop, hb_split, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hb'
    have hsum : pairs b = pairs b' + pairs bDrop := by rw [hb_split, hpairs_add]
    have hno_b' : ∀ y ∈ pairs b', .err ∉ pc y := fun y hy =>
      hno_c y (hsum ▸ Multiset.mem_add.mpr (Or.inl hy))
    have hno_rest : ∀ y ∈ pairs bDrop, .err ∉ pc y := fun y hy =>
      hno_c y (hsum ▸ Multiset.mem_add.mpr (Or.inr hy))
    cases r with
    | err =>
      obtain ⟨y, hy, hye⟩ := (error_mem_evalBagFilter_iff hpc).mp hr
      exact absurd hye (hno_b' y hy)
    | diverge =>
      exact absurd hr (diverge_not_mem_evalBagFilter hpc_nd)
    | ok out =>
      obtain ⟨r₂, hr₂⟩ := evalBagFilter_nonempty (pairs bDrop) hpc
      cases r₂ with
      | err =>
        obtain ⟨y, hy, hye⟩ := (error_mem_evalBagFilter_iff hpc).mp hr₂
        exact absurd hye (hno_rest y hy)
      | diverge =>
        exact absurd hr₂ (diverge_not_mem_evalBagFilter hpc_nd)
      | ok bs₂ =>
        have hbs : .ok (out + bs₂) ∈ evalBagFilter (pairs b) pc := by
          rw [hsum, evalBagFilter_add _ _ hpc]
          exact Outcomes.ok_mem_both.mpr ⟨out, bs₂, hr, hr₂, rfl⟩
        exact Or.inr (Or.inr ⟨out + bs₂, hbs, ok_mem_evalBagFilter_iff.mpr
          ⟨bs₂, rfl, fun y hy => hkeep (proj y) (hproj b' y (mem_of_ok_mem_evalBagFilter hr y hy).1),
            fun y hy => hdrop (proj y) (hproj bDrop y (mem_of_ok_mem_evalBagFilter hr₂ y hy).1)⟩⟩)

/-- Bag-level `Equiv` core shared by `filter_push_join_left_equiv` and
`filter_push_join_right_equiv`: when `fe` is deterministic, error-free, and
terminating, and `pc` is total, error-free, and terminating, filtering the pairs
by `fe ∘ proj` after `pc` equals filtering `b` by `fe` before forming pairs and
filtering by `pc`. -/
private theorem filter_push_join_bag_equiv {α β : Type} (b : Multiset α)
    (pairs : Multiset α → Multiset β)
    (hpairs_add : ∀ b₁ b₂, pairs (b₁ + b₂) = pairs b₁ + pairs b₂)
    (proj : β → α) (hproj : ∀ b' y, y ∈ pairs b' → proj y ∈ b')
    (pc : β → Outcomes (Option Bool)) (hpc : ∀ y, (pc y).Nonempty)
    (hpc_ne : ∀ y, .err ∉ pc y) (hpc_nd : ∀ y, .diverge ∉ pc y)
    (fe : α → Outcome (Option Bool)) (hfe_ne : ∀ x, fe x ≠ .err)
    (hfe_nd : ∀ x, fe x ≠ .diverge) :
    ((evalBagFilter (pairs b) pc).bind fun bs => evalBagFilter bs fun y => {fe (proj y)}) =
      (evalBagFilter b fun x => {fe x}).bind fun b' => evalBagFilter (pairs b') pc := by
  let Q : α → Prop := fun x => isOkTrue (fe x) = true
  have hQ_rhs : (evalBagFilter b fun x => {fe x}) = Outcomes.pure (b.filter Q) := by
    rw [evalBagFilter_singleton]
    have hno : ¬ ∃ x ∈ b, fe x = .err := fun ⟨x, _, hx⟩ => hfe_ne x hx
    have hnod : ¬ ∃ x ∈ b, fe x = .diverge := fun ⟨x, _, hx⟩ => hfe_nd x hx
    simp only [hno, hnod, ↓reduceIte, Q]
  have hQ_lhs : ∀ bs : Multiset β,
      (evalBagFilter bs fun y => {fe (proj y)}) = Outcomes.pure (bs.filter fun y => Q (proj y)) := by
    intro bs
    rw [evalBagFilter_singleton]
    have hno : ¬ ∃ y ∈ bs, fe (proj y) = .err := fun ⟨y, _, hy⟩ => hfe_ne (proj y) hy
    have hnod : ¬ ∃ y ∈ bs, fe (proj y) = .diverge := fun ⟨y, _, hy⟩ => hfe_nd (proj y) hy
    simp only [hno, hnod, ↓reduceIte, Q]
  rw [hQ_rhs, Outcomes.bind_pure]
  simp only [hQ_lhs]
  have hsplit : pairs b = pairs (b.filter Q) + pairs (b.filter fun x => ¬ Q x) := by
    rw [← hpairs_add, Multiset.filter_add_not]
  rw [hsplit, evalBagFilter_add _ _ hpc]
  set o₁ := evalBagFilter (pairs (b.filter Q)) pc
  set o₂ := evalBagFilter (pairs (b.filter fun x => ¬ Q x)) pc
  have hne₁ : .err ∉ o₁ := error_not_mem_evalBagFilter hpc_ne
  have hne₂ : .err ∉ o₂ := error_not_mem_evalBagFilter hpc_ne
  have hnd₁ : .diverge ∉ o₁ := diverge_not_mem_evalBagFilter hpc_nd
  have hnd₂ : .diverge ∉ o₂ := diverge_not_mem_evalBagFilter hpc_nd
  have hfil₁ : ∀ {b₁}, .ok b₁ ∈ o₁ → (b₁.filter fun y => Q (proj y)) = b₁ := fun hb₁ =>
    Multiset.filter_eq_self.mpr fun y hy =>
      (Multiset.mem_filter.mp (hproj _ y (mem_of_ok_mem_evalBagFilter hb₁ y hy).1)).2
  have hfil₂ : ∀ {b₂}, .ok b₂ ∈ o₂ → (b₂.filter fun y => Q (proj y)) = 0 := fun hb₂ =>
    Multiset.filter_eq_nil.mpr fun y hy =>
      (Multiset.mem_filter.mp (hproj _ y (mem_of_ok_mem_evalBagFilter hb₂ y hy).1)).2
  obtain ⟨r₂₀, hr₂₀⟩ := evalBagFilter_nonempty (pairs (b.filter fun x => ¬ Q x)) hpc
  cases r₂₀ with
  | err => exact absurd hr₂₀ hne₂
  | diverge => exact absurd hr₂₀ hnd₂
  | ok b₂₀ =>
    ext r
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bs, hbs, hr⟩)
      · exact absurd herr (Outcomes.error_not_mem_both hne₁ hne₂ fun _ _ _ _ =>
          Outcomes.error_not_mem_pure _)
      · exact absurd hdiv (Outcomes.diverge_not_mem_both hnd₁ hnd₂ fun _ _ _ _ =>
          Outcomes.diverge_not_mem_pure _)
      · obtain ⟨b₁, b₂, hb₁, hb₂, hbs⟩ := Outcomes.ok_mem_both.mp hbs
        cases Outcomes.ok_mem_pure.mp hbs
        dsimp only at hr
        rw [Multiset.filter_add, hfil₁ hb₁, hfil₂ hb₂, add_zero] at hr
        rw [Outcomes.pure, Set.mem_singleton_iff] at hr
        subst hr; exact hb₁
    · intro hr
      cases r with
      | err => exact absurd hr hne₁
      | diverge => exact absurd hr hnd₁
      | ok b₁ =>
        refine Or.inr (Or.inr ⟨b₁ + b₂₀, Outcomes.ok_mem_both.mpr ⟨b₁, b₂₀, hr, hr₂₀, rfl⟩, ?_⟩)
        dsimp only
        rw [Multiset.filter_add, hfil₁ hr, hfil₂ hr₂₀, add_zero]
        rfl

private theorem pairs_left_add {a b : Schema D} (br : Bag D b) (bl₁ bl₂ : Bag D a) :
    (((bl₁ + bl₂).product br).map fun xy => Row.append xy.1 xy.2) =
      ((bl₁.product br).map fun xy => Row.append xy.1 xy.2) +
        ((bl₂.product br).map fun xy => Row.append xy.1 xy.2) := by
  change (((bl₁ + bl₂) ×ˢ br).map _) = ((bl₁ ×ˢ br).map _) + ((bl₂ ×ˢ br).map _)
  rw [Multiset.add_product, Multiset.map_add]

private theorem pairs_right_add {a b : Schema D} (bl : Bag D a) (br₁ br₂ : Bag D b) :
    ((bl.product (br₁ + br₂)).map fun xy => Row.append xy.1 xy.2) =
      ((bl.product br₁).map fun xy => Row.append xy.1 xy.2) +
        ((bl.product br₂).map fun xy => Row.append xy.1 xy.2) := by
  change ((bl ×ˢ (br₁ + br₂)).map _) = ((bl ×ˢ br₁).map _) + ((bl ×ˢ br₂).map _)
  rw [Multiset.product_add, Multiset.map_add]

private theorem proj_left_mem {a b : Schema D} (br : Bag D b) (bl' : Bag D a) (xy : Row D (a ++ b))
    (h : xy ∈ (bl'.product br).map fun xy => Row.append xy.1 xy.2) : xy.split.1 ∈ bl' := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp h
  rw [Row.split_append]
  exact (Multiset.mem_product.mp hxy).1

private theorem proj_right_mem {a b : Schema D} (bl : Bag D a) (br' : Bag D b) (xy : Row D (a ++ b))
    (h : xy ∈ (bl.product br').map fun xy => Row.append xy.1 xy.2) : xy.split.2 ∈ br' := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp h
  rw [Row.split_append]
  exact (Multiset.mem_product.mp hxy).2

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an equivalence (`Equiv`) when `e` is semantically error-free and
deterministic and `c` is semantically error-free (`SPEC.md` §6.5). -/
theorem filter_push_join_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e)
    (het : Expr.Terminates C e) (he_det : Expr.Deterministic C e)
    (hc : Expr.ErrorFree C c) (hct : Expr.Terminates C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) := by
  intro M hM ρ
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e fun x => he_det M hM (.row x ρ)
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inl))).map truthOf = {fe xy.split.1} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inl ρ (Row.get_append_inl xy.split.1 xy.split.2)) e]
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hR,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
      (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
      (fun _ => ⟨_, rfl⟩)
      (fun _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .equiv _) (Outcomes.Rel.refl .equiv _) fun bl br => ?_
  simp only [Outcomes.Rel, Outcomes.both_pure_right, hfe, hfe']
  exact (filter_push_join_bag_equiv bl (fun bl' => (bl'.product br).map fun xy => Row.append xy.1 xy.2)
    (pairs_left_add br) (fun xy => xy.split.1) (proj_left_mem br)
    (fun xy => (evalE M (.row xy ρ) c).map truthOf)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => error_not_mem_map_truthOf (hc M hM (.row xy ρ)))
    (fun xy => diverge_not_mem_map_truthOf (hct M hM (.row xy ρ)))
    fe (det_ne_error hfe fun x => he M hM (.row x ρ))
    (det_ne_diverge hfe fun x => het M hM (.row x ρ))).symm

/-- Pushing a filter that reads only the left input below an inner join,
`σ[e'](l ⋈[c] r) → σ[e](l) ⋈[c] r` where `e'` is `e` read on the left columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free and terminating and `c` terminates (`SPEC.md` §6.5). -/
theorem filter_push_join_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row a :: Γ) D.boolTy) (he : Expr.ErrorFree C e)
    (het : Expr.Terminates C e) (hct : Expr.Terminates C c) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter l e) r c) := by
  intro M hM ρ
  have he' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inl))).map truthOf =
        (evalE M (.row xy.split.1 ρ) e).map truthOf := by
    intro xy
    rw [← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inl ρ (Row.get_append_inl xy.split.1 xy.split.2)) e]
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hR,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
      (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
      (fun _ => ⟨_, rfl⟩)
      (fun _ _ _ => Outcomes.error_not_mem_pure _)
      (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .refinesRemoveErr _) (Outcomes.Rel.refl .refinesRemoveErr _) fun bl br => ?_
  simp only [Outcomes.both_pure_right, he']
  exact filter_push_join_bag_removeErr bl (fun bl' => (bl'.product br).map fun xy => Row.append xy.1 xy.2)
    (pairs_left_add br) (fun xy => xy.split.1) (proj_left_mem br)
    (fun xy => (evalE M (.row xy ρ) c).map truthOf)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => diverge_not_mem_map_truthOf (hct M hM (.row xy ρ)))
    (fun x => (evalE M (.row x ρ) e).map truthOf)
    (fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))
    (fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ)))

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an equivalence (`Equiv`) when `e` is semantically error-free, terminating,
and deterministic, and `c` is error-free and terminating (`SPEC.md` §6.5). -/
theorem filter_push_join_right_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e)
    (het : Expr.Terminates C e) (he_det : Expr.Deterministic C e)
    (hc : Expr.ErrorFree C c) (hct : Expr.Terminates C c) :
    Equiv C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) := by
  intro M hM ρ
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e fun y => he_det M hM (.row y ρ)
  have hfe' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inr))).map truthOf = {fe xy.split.2} := by
    intro xy
    rw [← hfe, ← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inr ρ (Row.get_append_inr xy.split.1 xy.split.2)) e]
  have hL : eval M ρ l = (eval M ρ l).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hL,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) (fun _ => ⟨_, rfl⟩)
      (fun br => evalBagFilter_nonempty br fun y => evalE_map_truthOf_nonempty M (.row y ρ) e)
      (fun _ _ _ => error_not_mem_evalBagFilter fun y => error_not_mem_map_truthOf (he M hM (.row y ρ)))
      (fun _ _ _ => Outcomes.error_not_mem_pure _)]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .equiv _) (Outcomes.Rel.refl .equiv _) fun bl br => ?_
  simp only [Outcomes.Rel, Outcomes.both_pure_left, hfe, hfe']
  exact (filter_push_join_bag_equiv br (fun br' => (bl.product br').map fun xy => Row.append xy.1 xy.2)
    (pairs_right_add bl) (fun xy => xy.split.2) (proj_right_mem bl)
    (fun xy => (evalE M (.row xy ρ) c).map truthOf)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => error_not_mem_map_truthOf (hc M hM (.row xy ρ)))
    (fun xy => diverge_not_mem_map_truthOf (hct M hM (.row xy ρ)))
    fe (det_ne_error hfe fun y => he M hM (.row y ρ))
    (det_ne_diverge hfe fun y => het M hM (.row y ρ))).symm

/-- Pushing a filter that reads only the right input below an inner join,
`σ[e'](l ⋈[c] r) → l ⋈[c] σ[e](r)` where `e'` is `e` read on the right columns,
is an error-removing refinement (`RefinesRemoveErr`) when `e` is semantically
error-free and terminating and `c` terminates (`SPEC.md` §6.5). -/
theorem filter_push_join_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (e : Expr D (.row b :: Γ) D.boolTy) (he : Expr.ErrorFree C e)
    (het : Expr.Terminates C e) (hct : Expr.Terminates C c) :
    RefinesRemoveErr C (.filter (.join .inner l r c) (e.rename (Ren.mapHead Col.inr)))
      (.join .inner l (.filter r e) c) := by
  intro M hM ρ
  have he' : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e.rename (Ren.mapHead Col.inr))).map truthOf =
        (evalE M (.row xy.split.2 ρ) e).map truthOf := by
    intro xy
    rw [← Row.append_split xy, Row.split_append,
      evalE_rename M (RenAgrees.mapHead Col.inr ρ (Row.get_append_inr xy.split.1 xy.split.2)) e]
  have hL : eval M ρ l = (eval M ρ l).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs => rw [eval_join_inner, eval, hL,
    Outcomes.both_bind_bind _ (eval_nonempty M ρ r) (fun _ => ⟨_, rfl⟩)
      (fun br => evalBagFilter_nonempty br fun y => evalE_map_truthOf_nonempty M (.row y ρ) e)
      (fun _ _ _ => error_not_mem_evalBagFilter fun y => error_not_mem_map_truthOf (he M hM (.row y ρ)))
      (fun _ _ _ => Outcomes.error_not_mem_pure _)]
  rw [eval, eval_join_inner, Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .refinesRemoveErr _) (Outcomes.Rel.refl .refinesRemoveErr _) fun bl br => ?_
  simp only [Outcomes.both_pure_left, he']
  exact filter_push_join_bag_removeErr br (fun br' => (bl.product br').map fun xy => Row.append xy.1 xy.2)
    (pairs_right_add bl) (fun xy => xy.split.2) (proj_right_mem bl)
    (fun xy => (evalE M (.row xy ρ) c).map truthOf)
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c)
    (fun xy => diverge_not_mem_map_truthOf (hct M hM (.row xy ρ)))
    (fun y => (evalE M (.row y ρ) e).map truthOf)
    (fun y => error_not_mem_map_truthOf (he M hM (.row y ρ)))
    (fun y => diverge_not_mem_map_truthOf (het M hM (.row y ρ)))

/-! ## Rule soundness -/

/-- Soundness of `filterPushDistinct`. -/
theorem filterPushDistinct_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterPushDistinct p = some (q, g)) :
    Rel g C p q := by
  unfold filterPushDistinct at h
  split at h
  · rename_i p₀ e
    cases h
    by_cases hkb : (e.respectsKeys && D.keyIsId D.boolTy) = true
    · simp only [hkb]
      simp only [Bool.and_eq_true] at hkb
      exact filter_push_distinct_equiv p₀ e (Expr.respectsKeys_sound hkb.1) hkb.2
    · simp only [hkb]
      exact filter_push_distinct p₀ e
  · cases h

/-- Soundness of `filterPushProject`. -/
theorem filterPushProject_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterPushProject p = some (q, g)) :
    Rel g C p q := by
  unfold filterPushProject at h
  split at h
  · rename_i p₀ es e
    obtain ⟨hdet, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    have hd := Exprs.deterministic_sound (C := C) hdet
    have ht := Exprs.terminates_sound (C := C) (es.deterministic_terminates hdet)
    by_cases hes : es.errorFree = true
    · simp only [hes]
      exact filter_push_project_equiv p₀ es e (Exprs.errorFree_sound hes) hd ht
    · simp only [hes]
      exact filter_push_project p₀ es e hd ht
  · cases h

/-- Soundness of `filterIntoJoin`. -/
theorem filterIntoJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterIntoJoin p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p₀ e =>
    cases p₀ with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterIntoJoin] at h
        obtain ⟨he, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact filter_into_join _ _ _ _ (Expr.errorFree_sound he)
          (Expr.terminates_sound (e.errorFree_terminates he))
      | _ => simp only [filterIntoJoin, reduceCtorEq] at h
    | _ => simp only [filterIntoJoin, reduceCtorEq] at h
  | _ => simp only [filterIntoJoin, reduceCtorEq] at h

/-- Soundness of `filterPushJoinLeft`. The rule reads the predicate on the left
columns with `renameOpt`, which the renaming back to the join's columns inverts
(`Expr.rename_renameOpt`). -/
theorem filterPushJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterPushJoinLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p₀ e =>
    cases p₀ with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinLeft] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i he
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) e hren]
            split at h
            · rename_i hc; cases h
              simp only [Bool.and_eq_true] at hc
              exact filter_push_join_left_equiv l r c e' (Expr.errorFree_sound he)
                (Expr.terminates_sound (e'.errorFree_terminates he))
                (Expr.deterministic_sound hc.2) (Expr.errorFree_sound hc.1)
                (Expr.terminates_sound (c.errorFree_terminates hc.1))
            · obtain ⟨hct, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
              exact filter_push_join_left l r c e' (Expr.errorFree_sound he)
                (Expr.terminates_sound (e'.errorFree_terminates he))
                (Expr.terminates_sound hct)
          · cases h
      | _ => simp only [filterPushJoinLeft, reduceCtorEq] at h
    | _ => simp only [filterPushJoinLeft, reduceCtorEq] at h
  | _ => simp only [filterPushJoinLeft, reduceCtorEq] at h

/-- Soundness of `filterPushJoinRight`. -/
theorem filterPushJoinRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : filterPushJoinRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p₀ e =>
    cases p₀ with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [filterPushJoinRight] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropLeft) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i he
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inr_of_dropLeft col hc) e hren]
            split at h
            · rename_i hc; cases h
              simp only [Bool.and_eq_true] at hc
              exact filter_push_join_right_equiv l r c e' (Expr.errorFree_sound he)
                (Expr.terminates_sound (e'.errorFree_terminates he))
                (Expr.deterministic_sound hc.2) (Expr.errorFree_sound hc.1)
                (Expr.terminates_sound (c.errorFree_terminates hc.1))
            · obtain ⟨hct, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
              exact filter_push_join_right l r c e' (Expr.errorFree_sound he)
                (Expr.terminates_sound (e'.errorFree_terminates he))
                (Expr.terminates_sound hct)
          · cases h
      | _ => simp only [filterPushJoinRight, reduceCtorEq] at h
    | _ => simp only [filterPushJoinRight, reduceCtorEq] at h
  | _ => simp only [filterPushJoinRight, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

open Examples

/-- Concrete example: `filter_push_distinct` on a base table with any predicate. -/
example [LawfulDialect D] (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Refines [] (.filter (.distinct (.scan t)) e) (.distinct (.filter (.scan t) e)) :=
  filter_push_distinct (.scan t) e

-- The example of `filter_push_distinct_equiv` is in `Dialects/PostgresLawful.lean`: its
-- hypothesis `keyIsId boolTy` holds of a concrete dialect, which this polymorphic
-- module does not import.

/-- Concrete example: `filter_push_project` with any projection the analysis finds
deterministic, and any predicate. -/
example [LawfulDialect D] (t : Table D) {s' : Schema D} (es : Exprs D [.row t.schema] s')
    (hes : es.deterministic = true) (e : Expr D [.row s'] D.boolTy) :
    RefinesRemoveErr [] (.filter (.project (.scan t) es) e)
      (.project (.filter (.scan t) (e.subst (Sub.ofExprs es))) es) :=
  filter_push_project (.scan t) es e (Exprs.deterministic_sound hes)
    (Exprs.terminates_sound (es.deterministic_terminates hes))

/-- Concrete example: `filter_push_project_equiv` over a projection of `TRUE IS NULL`,
which cannot fail or diverge. -/
example [LawfulDialect D] (t : Table D) (e : Expr D [.row [D.boolTy]] D.boolTy) :
    Equiv [] (.filter (.project (.scan t) (.cons trueIsNull .nil)) e)
      (.project (.filter (.scan t) (e.subst (Sub.ofExprs (.cons trueIsNull .nil))))
        (.cons trueIsNull .nil)) :=
  filter_push_project_equiv (.scan t) (.cons trueIsNull .nil) e
    (Exprs.errorFree_sound rfl) (Exprs.deterministic_sound rfl) (Exprs.terminates_sound rfl)

/-- Concrete example: `filter_into_join` on two base tables with `TRUE IS NULL`. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.filter (.join .inner (.scan t₁) (.scan t₂) c) trueIsNull)
      (.join .inner (.scan t₁) (.scan t₂) (.and c trueIsNull)) :=
  filter_into_join (.scan t₁) (.scan t₂) c trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_push_join_left_equiv` with literal predicates. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) []
      (.filter (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (trueIsNull.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  filter_push_join_left_equiv (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_push_join_left` applies with a terminating join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    RefinesRemoveErr (Γ := []) []
      (.filter (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (trueIsNull.rename (Ren.mapHead Col.inl)))
      (.join .inner (.filter (.scan t₁) trueIsNull) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  filter_push_join_left (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_push_join_right_equiv` with literal predicates. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) []
      (.filter (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (trueIsNull.rename (Ren.mapHead Col.inr)))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) (.lit (some (D.ofBool true)))) :=
  filter_push_join_right_equiv (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_push_join_right` applies with a terminating join condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    RefinesRemoveErr (Γ := []) []
      (.filter (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (trueIsNull.rename (Ren.mapHead Col.inr)))
      (.join .inner (.scan t₁) (.filter (.scan t₂) trueIsNull) (.lit (some (D.ofBool true)))) :=
  filter_push_join_right (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.terminates_sound rfl)

/-- Soundness of `filterPullJoinLeft`. -/
theorem filterPullJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPullJoinLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      cases l with
      | filter l' e =>
        simp only [filterPullJoinLeft] at h
        split at h
        · rename_i hflags
          cases h
          simp only [Bool.and_eq_true] at hflags
          exact (filter_push_join_left_equiv l' r c e
            (Expr.errorFree_sound hflags.1.1)
            (Expr.terminates_sound (e.errorFree_terminates hflags.1.1))
            (Expr.deterministic_sound hflags.1.2)
            (Expr.errorFree_sound hflags.2)
            (Expr.terminates_sound (c.errorFree_terminates hflags.2))).symm
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- Soundness of `filterPullJoinRight`. -/
theorem filterPullJoinRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPullJoinRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      cases r with
      | filter r' e =>
        simp only [filterPullJoinRight] at h
        split at h
        · rename_i hflags
          cases h
          simp only [Bool.and_eq_true] at hflags
          exact (filter_push_join_right_equiv l r' c e
            (Expr.errorFree_sound hflags.1.1)
            (Expr.terminates_sound (e.errorFree_terminates hflags.1.1))
            (Expr.deterministic_sound hflags.1.2)
            (Expr.errorFree_sound hflags.2)
            (Expr.terminates_sound (c.errorFree_terminates hflags.2))).symm
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## Below the left side of a semi-join or anti-join -/

private theorem evalBagFilter_filter_subset {α : Type} {b b' : Multiset α}
    {pe : α → Outcomes (Option Bool)} {out : Multiset α}
    (hkeep : ∀ x ∈ b', .ok (some true) ∈ pe x)
    (hdrop : ∀ x ∈ b, ∃ v ≠ some true, .ok v ∈ pe x)
    (hsub₁ : ∀ x ∈ out, x ∈ b') (b₂ : Multiset α) (hsub₂ : ∀ x ∈ b₂, x ∈ b) :
    .ok out ∈ evalBagFilter (out + b₂) pe := by
  exact ok_mem_evalBagFilter_iff.mpr
    ⟨b₂, rfl, fun x hx => hkeep x (hsub₁ x hx), fun x hx => hdrop x (hsub₂ x hx)⟩

/-- Bag-level `RefinesRemoveErr` core for `filter_push_semi_left` and
`filter_push_anti_left`. -/
private theorem filter_push_bag_additive_removeErr {α : Type} (b : Multiset α)
    (F : Multiset α → Outcomes (Multiset α))
    (hF_add : ∀ b₁ b₂, F (b₁ + b₂) = Outcomes.both (F b₁) (F b₂) fun x y => Outcomes.pure (x + y))
    (hF_ne : ∀ b', (F b').Nonempty)
    (hF_nodiv : ∀ b', .diverge ∉ F b')
    (hF_mem : ∀ b' out, .ok out ∈ F b' → ∀ x ∈ out, x ∈ b')
    (pe : α → Outcomes (Option Bool)) (hpe_ne : ∀ x, .err ∉ pe x)
    (hpe_nd : ∀ x, .diverge ∉ pe x) :
    Outcomes.Rel .refinesRemoveErr
      ((F b).bind fun bs => evalBagFilter bs pe)
      ((evalBagFilter b pe).bind fun b' => F b') := by
  intro hne r hr
  have hno_F : .err ∉ F b := fun herr => hne (Or.inl ⟨rfl, herr⟩)
  rcases hr with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b', hb', hr⟩
  · exact absurd herr (error_not_mem_evalBagFilter hpe_ne)
  · exact absurd hdiv (diverge_not_mem_evalBagFilter hpe_nd)
  · obtain ⟨bDrop, hb_split, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hb'
    have hsum : F b = Outcomes.both (F b') (F bDrop) fun x y => Outcomes.pure (x + y) := by
      rw [hb_split, hF_add]
    have hno_b' : .err ∉ F b' := fun herr => hno_F <| by
      rw [hsum]; exact Outcomes.error_mem_both_left (hF_ne bDrop) herr
    have hno_drop : .err ∉ F bDrop := fun herr => hno_F <| by
      rw [hsum]; exact Outcomes.error_mem_both_right (hF_ne b') herr
    cases r with
    | err => exact absurd hr hno_b'
    | diverge => exact absurd hr (hF_nodiv b')
    | ok out =>
      obtain ⟨r₂, hr₂⟩ := hF_ne bDrop
      cases r₂ with
      | err => exact absurd hr₂ hno_drop
      | diverge => exact absurd hr₂ (hF_nodiv bDrop)
      | ok bs₂ =>
        have hbs : .ok (out + bs₂) ∈ F b := by
          rw [hsum]; exact Outcomes.ok_mem_both.mpr ⟨out, bs₂, hr, hr₂, rfl⟩
        exact Or.inr (Or.inr ⟨out + bs₂, hbs,
          evalBagFilter_filter_subset hkeep hdrop (hF_mem b' out hr) bs₂ (hF_mem bDrop bs₂ hr₂)⟩)

/-- Bag-level `Equiv` core for `filter_push_semi_left_equiv` and
`filter_push_anti_left_equiv`. -/
private theorem filter_push_bag_additive_equiv {α : Type} (b : Multiset α)
    (F : Multiset α → Outcomes (Multiset α))
    (hF_add : ∀ b₁ b₂, F (b₁ + b₂) = Outcomes.both (F b₁) (F b₂) fun x y => Outcomes.pure (x + y))
    (hF_ne : ∀ b', (F b').Nonempty)
    (hF_noerr : ∀ b', .err ∉ F b') (hF_nodiv : ∀ b', .diverge ∉ F b')
    (hF_mem : ∀ b' out, .ok out ∈ F b' → ∀ x ∈ out, x ∈ b')
    (fe : α → Outcome (Option Bool)) (hfe_ne : ∀ x, fe x ≠ .err)
    (hfe_nd : ∀ x, fe x ≠ .diverge) :
    ((F b).bind fun bs => evalBagFilter bs fun x => {fe x}) =
      ((evalBagFilter b fun x => {fe x}).bind fun b' => F b') := by
  let Q : α → Prop := fun x => isOkTrue (fe x) = true
  have hfilter : ∀ s : Multiset α,
      evalBagFilter s (fun x => {fe x}) = Outcomes.pure (s.filter Q) := fun s => by
    rw [evalBagFilter_singleton]
    have hno : ¬ ∃ x ∈ s, fe x = .err := fun ⟨x, _, hx⟩ => hfe_ne x hx
    have hnod : ¬ ∃ x ∈ s, fe x = .diverge := fun ⟨x, _, hx⟩ => hfe_nd x hx
    simp only [hno, hnod, ↓reduceIte, Q]
  rw [hfilter b, Outcomes.bind_pure]
  have hsplit : b = (b.filter Q) + (b.filter fun x => ¬ Q x) := (Multiset.filter_add_not Q b).symm
  conv_lhs => rw [hsplit, hF_add]
  simp only [hfilter]
  have hfil₁ : ∀ {b₁}, .ok b₁ ∈ F (b.filter Q) → b₁.filter Q = b₁ := fun hb₁ =>
    Multiset.filter_eq_self.mpr fun x hx => (Multiset.mem_filter.mp (hF_mem _ _ hb₁ x hx)).2
  have hfil₂ : ∀ {b₂}, .ok b₂ ∈ F (b.filter fun x => ¬ Q x) → b₂.filter Q = 0 := fun hb₂ =>
    Multiset.filter_eq_nil.mpr fun x hx => (Multiset.mem_filter.mp (hF_mem _ _ hb₂ x hx)).2
  obtain ⟨r₂₀, hr₂₀⟩ := hF_ne (b.filter fun x => ¬ Q x)
  cases r₂₀ with
  | err => exact absurd hr₂₀ (hF_noerr _)
  | diverge => exact absurd hr₂₀ (hF_nodiv _)
  | ok b₂₀ =>
    ext r
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bs, hbs, hr⟩)
      · exact absurd herr (Outcomes.error_not_mem_both (hF_noerr _) (hF_noerr _)
          fun _ _ _ _ => Outcomes.error_not_mem_pure _)
      · exact absurd hdiv (Outcomes.diverge_not_mem_both (hF_nodiv _) (hF_nodiv _)
          fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)
      · obtain ⟨b₁, b₂, hb₁, hb₂, hbs⟩ := Outcomes.ok_mem_both.mp hbs
        cases Outcomes.ok_mem_pure.mp hbs
        dsimp only at hr
        rw [Multiset.filter_add, hfil₁ hb₁, hfil₂ hb₂, add_zero] at hr
        rw [Outcomes.pure, Set.mem_singleton_iff] at hr
        subst hr; exact hb₁
    · intro hr
      cases r with
      | err => exact absurd hr (hF_noerr _)
      | diverge => exact absurd hr (hF_nodiv _)
      | ok b₁ =>
        refine Or.inr (Or.inr ⟨b₁ + b₂₀, Outcomes.ok_mem_both.mpr ⟨b₁, b₂₀, hr, hr₂₀, rfl⟩, ?_⟩)
        dsimp only
        rw [Multiset.filter_add, hfil₁ hr, hfil₂ hr₂₀, add_zero]
        rfl

private theorem perLeftRow_nonempty_const {a b : Schema D} (dk : DepKind)
    (br : Bag D b) (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, (p x y).Nonempty) (x : Row D a) :
    (perLeftRow dk (fun _ => Outcomes.pure br) p x).Nonempty := by
  simp only [perLeftRow, Outcomes.bind_pure]
  obtain ⟨ys, hys⟩ := Quotient.exists_rep br
  obtain ⟨r, hr⟩ := evalListMap_nonempty (f := fun y => (p x y).map (y, ·))
    (fun y => by obtain ⟨v, hv⟩ := hp x y; exact ⟨v.map (y, ·), ⟨v, hv, rfl⟩⟩) ys
  cases r with
  | err => exact ⟨.err, ys, hys, Or.inl ⟨rfl, hr⟩⟩
  | diverge => exact ⟨.diverge, ys, hys, Or.inr (Or.inl ⟨rfl, hr⟩)⟩
  | ok ms => exact ⟨Outcome.ofExcept ((dk.joinRows x ms).map Multiset.ofList), ys, hys,
      Or.inr (Or.inr ⟨ms, hr, rfl⟩)⟩

private theorem evalPerLeftRow_add_left {a b : Schema D} (dk : DepKind)
    (bl₁ bl₂ : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, (p x y).Nonempty) :
    evalPerLeftRow dk (bl₁ + bl₂) (fun _ => Outcomes.pure br) p =
      Outcomes.both (evalPerLeftRow dk bl₁ (fun _ => Outcomes.pure br) p)
        (evalPerLeftRow dk bl₂ (fun _ => Outcomes.pure br) p)
        (fun x y => Outcomes.pure (x + y)) := by
  rw [evalPerLeftRow_eq, evalPerLeftRow_eq, evalPerLeftRow_eq,
    evalBagMap_add _ _ (perLeftRow_nonempty_const dk br p hp),
    Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext x y
  rw [Outcomes.map_pure, Multiset.join_add]

private theorem evalPerLeftRow_nonempty_const {a b : Schema D} (dk : DepKind)
    (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, (p x y).Nonempty) :
    (evalPerLeftRow dk bl (fun _ => Outcomes.pure br) p).Nonempty := by
  rw [evalPerLeftRow_eq]
  obtain ⟨r, hr⟩ := evalBagMap_nonempty bl (perLeftRow_nonempty_const dk br p hp)
  exact ⟨r.map Multiset.join, ⟨r, hr, rfl⟩⟩

private theorem evalPerLeftRow_semi_anti_noerr {a b : Schema D} (dk : DepKind)
    (hdk : dk = .semi ∨ dk = .anti) (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp_ne : ∀ x y, .err ∉ p x y) :
    .err ∉ evalPerLeftRow dk bl (fun _ => Outcomes.pure br) p := by
  refine error_not_mem_evalPerLeftRow ?_ bl (fun _ => Outcomes.error_not_mem_pure _) hp_ne
  rcases hdk with rfl | rfl <;> decide

private theorem mem_evalPerLeftRow_semi {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) {out : Bag D a}
    (hout : .ok out ∈ evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) p) :
    ∀ x ∈ out, x ∈ bl := by
  rw [evalPerLeftRow_eq] at hout
  obtain ⟨r, hr, hmap⟩ := hout
  cases r with
  | err => cases hmap
  | diverge => cases hmap
  | ok bs =>
    cases hmap
    induction bl using Multiset.induction_on generalizing bs with
    | empty =>
      rw [evalBagMap_zero] at hr
      cases Outcomes.ok_mem_pure.mp hr
      intro x hx; simp at hx
    | cons z zs ih =>
      rw [evalBagMap_cons] at hr
      obtain ⟨b₁, bs₂, hb₁, hbs₂, hEq⟩ := Outcomes.ok_mem_both.mp hr
      cases Outcomes.ok_mem_pure.mp hEq
      intro x hx
      rw [Multiset.join_cons, Multiset.mem_add] at hx
      rcases hx with hx₁ | hx₂
      · simp only [perLeftRow, Outcomes.bind_pure] at hb₁
        obtain ⟨ys, _, hb₁⟩ := hb₁
        rcases hb₁ with ⟨habs, _⟩ | ⟨habs, _⟩ | ⟨ms, _, hb₁⟩
        · cases habs
        · cases habs
        · simp only [DepKind.joinRows] at hb₁
          split at hb₁
          · cases Outcomes.ok_mem_pure.mp hb₁
            have hxz : x = z := by simpa using hx₁
            rw [hxz]; exact Multiset.mem_cons_self z zs
          · cases Outcomes.ok_mem_pure.mp hb₁
            simp at hx₁
      · exact Multiset.mem_cons_of_mem (ih bs₂ hbs₂ x hx₂)

private theorem mem_evalPerLeftRow_anti {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) {out : Bag D a}
    (hout : .ok out ∈ evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) p) :
    ∀ x ∈ out, x ∈ bl := by
  rw [evalPerLeftRow_eq] at hout
  obtain ⟨r, hr, hmap⟩ := hout
  cases r with
  | err => cases hmap
  | diverge => cases hmap
  | ok bs =>
    cases hmap
    induction bl using Multiset.induction_on generalizing bs with
    | empty =>
      rw [evalBagMap_zero] at hr
      cases Outcomes.ok_mem_pure.mp hr
      intro x hx; simp at hx
    | cons z zs ih =>
      rw [evalBagMap_cons] at hr
      obtain ⟨b₁, bs₂, hb₁, hbs₂, hEq⟩ := Outcomes.ok_mem_both.mp hr
      cases Outcomes.ok_mem_pure.mp hEq
      intro x hx
      rw [Multiset.join_cons, Multiset.mem_add] at hx
      rcases hx with hx₁ | hx₂
      · simp only [perLeftRow, Outcomes.bind_pure] at hb₁
        obtain ⟨ys, _, hb₁⟩ := hb₁
        rcases hb₁ with ⟨habs, _⟩ | ⟨habs, _⟩ | ⟨ms, _, hb₁⟩
        · cases habs
        · cases habs
        · simp only [DepKind.joinRows] at hb₁
          split at hb₁
          · cases Outcomes.ok_mem_pure.mp hb₁
            simp at hx₁
          · cases Outcomes.ok_mem_pure.mp hb₁
            have hxz : x = z := by simpa using hx₁
            rw [hxz]; exact Multiset.mem_cons_self z zs
      · exact Multiset.mem_cons_of_mem (ih bs₂ hbs₂ x hx₂)

/-- Pushing a filter below the left side of a semi-join,
`σ[e](l ⋉[c] r) → σ[e](l) ⋉[c] r`, is an error-removing refinement
(`RefinesRemoveErr`) when `e` is error-free and terminating and `c` terminates. -/
theorem filter_push_semi_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e : Expr D (.row a :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) (hct : Expr.Terminates C c) :
    RefinesRemoveErr C (.filter (.join .semi l r c) e) (.join .semi (.filter l e) r c) := by
  intro M hM ρ
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e)) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  change (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      (fun bs => evalBagFilter bs fun x => (evalE M (.row x ρ) e).map truthOf) |>
    fun lhs => Outcomes.Rel .refinesRemoveErr lhs _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .refinesRemoveErr _)
    (Outcomes.Rel.refl .refinesRemoveErr _) fun bl br => ?_
  simp only [Outcomes.both_pure_right]
  exact filter_push_bag_additive_removeErr bl
    (fun bl' => evalPerLeftRow .semi bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .semi b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .semi bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => diverge_not_mem_evalPerLeftRow .semi bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_semi bl' br _ hout)
    (fun x => (evalE M (.row x ρ) e).map truthOf)
    (fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))
    (fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ)))

/-- Pushing a filter below the left side of a semi-join,
`σ[e](l ⋉[c] r) → σ[e](l) ⋉[c] r`, is an equivalence (`Equiv`) when `e` is
error-free, terminating, and deterministic and `c` is error-free and terminating. -/
theorem filter_push_semi_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e : Expr D (.row a :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) (he_det : Expr.Deterministic C e)
    (hc : Expr.ErrorFree C c) (hct : Expr.Terminates C c) :
    Equiv C (.filter (.join .semi l r c) e) (.join .semi (.filter l e) r c) := by
  intro M hM ρ
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e fun x => he_det M hM (.row x ρ)
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e)) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  change Outcomes.Rel .equiv
    ((Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      fun bs => evalBagFilter bs fun x => (evalE M (.row x ρ) e).map truthOf) _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .equiv _) (Outcomes.Rel.refl .equiv _) fun bl br => ?_
  simp only [Outcomes.Rel, Outcomes.both_pure_right, hfe]
  exact (filter_push_bag_additive_equiv bl
    (fun bl' => evalPerLeftRow .semi bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .semi b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .semi bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_semi_anti_noerr .semi (.inl rfl) bl' br _
      fun x y => error_not_mem_map_truthOf (hc M hM (.row (Row.append x y) ρ)))
    (fun bl' => diverge_not_mem_evalPerLeftRow .semi bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_semi bl' br _ hout)
    fe (det_ne_error hfe fun x => he M hM (.row x ρ))
    (det_ne_diverge hfe fun x => het M hM (.row x ρ))).symm

/-- Pushing a filter below the left side of an anti-join,
`σ[e](l ▷[c] r) → σ[e](l) ▷[c] r`, is an error-removing refinement
(`RefinesRemoveErr`) when `e` is error-free and terminating and `c` terminates. -/
theorem filter_push_anti_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e : Expr D (.row a :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) (hct : Expr.Terminates C c) :
    RefinesRemoveErr C (.filter (.join .anti l r c) e) (.join .anti (.filter l e) r c) := by
  intro M hM ρ
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e)) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  change (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      (fun bs => evalBagFilter bs fun x => (evalE M (.row x ρ) e).map truthOf) |>
    fun lhs => Outcomes.Rel .refinesRemoveErr lhs _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .refinesRemoveErr _)
    (Outcomes.Rel.refl .refinesRemoveErr _) fun bl br => ?_
  simp only [Outcomes.both_pure_right]
  exact filter_push_bag_additive_removeErr bl
    (fun bl' => evalPerLeftRow .anti bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .anti b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .anti bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => diverge_not_mem_evalPerLeftRow .anti bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_anti bl' br _ hout)
    (fun x => (evalE M (.row x ρ) e).map truthOf)
    (fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))
    (fun x => diverge_not_mem_map_truthOf (het M hM (.row x ρ)))

/-- Pushing a filter below the left side of an anti-join,
`σ[e](l ▷[c] r) → σ[e](l) ▷[c] r`, is an equivalence (`Equiv`) when `e` is
error-free, terminating, and deterministic and `c` is error-free and terminating. -/
theorem filter_push_anti_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e : Expr D (.row a :: Γ) D.boolTy)
    (he : Expr.ErrorFree C e) (het : Expr.Terminates C e) (he_det : Expr.Deterministic C e)
    (hc : Expr.ErrorFree C c) (hct : Expr.Terminates C c) :
    Equiv C (.filter (.join .anti l r c) e) (.join .anti (.filter l e) r c) := by
  intro M hM ρ
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e fun x => he_det M hM (.row x ρ)
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e)) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e)
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he M hM (.row x ρ)))]
  change Outcomes.Rel .equiv
    ((Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      fun bs => evalBagFilter bs fun x => (evalE M (.row x ρ) e).map truthOf) _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .equiv _) (Outcomes.Rel.refl .equiv _) fun bl br => ?_
  simp only [Outcomes.Rel, Outcomes.both_pure_right, hfe]
  exact (filter_push_bag_additive_equiv bl
    (fun bl' => evalPerLeftRow .anti bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .anti b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .anti bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_semi_anti_noerr .anti (.inr rfl) bl' br _
      fun x y => error_not_mem_map_truthOf (hc M hM (.row (Row.append x y) ρ)))
    (fun bl' => diverge_not_mem_evalPerLeftRow .anti bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_anti bl' br _ hout)
    fe (det_ne_error hfe fun x => he M hM (.row x ρ))
    (det_ne_diverge hfe fun x => het M hM (.row x ρ))).symm

/-- Soundness of `filterPushSemiAntiLeft`. -/
theorem filterPushSemiAntiLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPushSemiAntiLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p₀ e =>
    cases p₀ with
    | join k l r c =>
      cases k with
      | semi =>
        simp only [filterPushSemiAntiLeft] at h
        split at h
        · rename_i he
          split at h
          · rename_i hc; cases h
            simp only [Bool.and_eq_true] at hc
            exact filter_push_semi_left_equiv l r c e (Expr.errorFree_sound he)
              (Expr.terminates_sound (e.errorFree_terminates he))
              (Expr.deterministic_sound hc.2) (Expr.errorFree_sound hc.1)
              (Expr.terminates_sound (c.errorFree_terminates hc.1))
          · obtain ⟨hct, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            exact filter_push_semi_left l r c e (Expr.errorFree_sound he)
              (Expr.terminates_sound (e.errorFree_terminates he))
              (Expr.terminates_sound hct)
        · cases h
      | anti =>
        simp only [filterPushSemiAntiLeft] at h
        split at h
        · rename_i he
          split at h
          · rename_i hc; cases h
            simp only [Bool.and_eq_true] at hc
            exact filter_push_anti_left_equiv l r c e (Expr.errorFree_sound he)
              (Expr.terminates_sound (e.errorFree_terminates he))
              (Expr.deterministic_sound hc.2) (Expr.errorFree_sound hc.1)
              (Expr.terminates_sound (c.errorFree_terminates hc.1))
          · obtain ⟨hct, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            exact filter_push_anti_left l r c e (Expr.errorFree_sound he)
              (Expr.terminates_sound (e.errorFree_terminates he))
              (Expr.terminates_sound hct)
        · cases h
      | _ => simp only [filterPushSemiAntiLeft, reduceCtorEq] at h
    | _ => simp only [filterPushSemiAntiLeft, reduceCtorEq] at h
  | _ => simp only [filterPushSemiAntiLeft, reduceCtorEq] at h

/-- Concrete example: `filter_push_semi_left_equiv` with literal predicates. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) []
      (.filter (.join .semi (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true)))) trueIsNull)
      (.join .semi (.filter (.scan t₁) trueIsNull) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  filter_push_semi_left_equiv (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `filter_push_anti_left_equiv` with literal predicates. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) []
      (.filter (.join .anti (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true)))) trueIsNull)
      (.join .anti (.filter (.scan t₁) trueIsNull) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  filter_push_anti_left_equiv (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

/-! ## Pushing a left-only filter below a `LEFT OUTER JOIN` -/

/-- Every row emitted by `evalPerLeftRow .left bl (fun _ => Outcomes.pure br) p` has
its left half in `bl`. -/
private theorem mem_evalPerLeftRow_left {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) {out : Bag D (a ++ b)}
    (hout : .ok out ∈ evalPerLeftRow .left bl (fun _ => Outcomes.pure br) p) :
    ∀ xy ∈ out, (Row.split xy).1 ∈ bl := by
  rw [evalPerLeftRow_eq] at hout
  obtain ⟨r, hr, hmap⟩ := hout
  cases r with
  | err => cases hmap
  | diverge => cases hmap
  | ok bs =>
    cases hmap
    induction bl using Multiset.induction_on generalizing bs with
    | empty =>
      rw [evalBagMap_zero] at hr
      cases Outcomes.ok_mem_pure.mp hr
      intro xy hxy; simp at hxy
    | cons z zs ih =>
      rw [evalBagMap_cons] at hr
      obtain ⟨b₁, bs₂, hb₁, hbs₂, hEq⟩ := Outcomes.ok_mem_both.mp hr
      cases Outcomes.ok_mem_pure.mp hEq
      intro xy hxy
      rw [Multiset.join_cons, Multiset.mem_add] at hxy
      rcases hxy with hxy₁ | hxy₂
      · simp only [perLeftRow, Outcomes.bind_pure] at hb₁
        obtain ⟨ys, _, hb₁⟩ := hb₁
        rcases hb₁ with ⟨habs, _⟩ | ⟨habs, _⟩ | ⟨ms, _, hb₁⟩
        · cases habs
        · cases habs
        · simp only [DepKind.joinRows] at hb₁
          cases hflt : ms.filter (·.2 == some true) with
          | nil =>
            rw [hflt] at hb₁
            cases Outcomes.ok_mem_pure.mp hb₁
            have hxz : xy = Row.append z (Row.nulls b) := by simpa using hxy₁
            rw [hxz, Row.split_append]; exact Multiset.mem_cons_self z zs
          | cons m ms' =>
            rw [hflt] at hb₁
            cases Outcomes.ok_mem_pure.mp hb₁
            rw [Multiset.mem_coe, List.mem_map] at hxy₁
            obtain ⟨m', _, rfl⟩ := hxy₁
            rw [Row.split_append]; exact Multiset.mem_cons_self z zs
      · exact Multiset.mem_cons_of_mem (ih bs₂ hbs₂ xy hxy₂)

/-- `evalBagFilter` on a projected predicate keeps every element whose projection
is in `bKeep` and drops every element whose projection is in `bDrop`. -/
private theorem evalBagFilter_filter_proj_subset {α β : Type} (proj : β → α)
    {pe : α → Outcomes (Option Bool)} {bKeep bDrop : Multiset α}
    (hkeep : ∀ x ∈ bKeep, .ok (some true) ∈ pe x)
    (hdrop : ∀ x ∈ bDrop, ∃ t, t ≠ some true ∧ .ok t ∈ pe x)
    {bs₁ : Multiset β} (hmem₁ : ∀ y ∈ bs₁, proj y ∈ bKeep)
    (bs₂ : Multiset β) (hmem₂ : ∀ y ∈ bs₂, proj y ∈ bDrop) :
    .ok bs₁ ∈ evalBagFilter (bs₁ + bs₂) (fun y => pe (proj y)) :=
  ok_mem_evalBagFilter_iff.mpr
    ⟨bs₂, rfl, fun y hy => hkeep (proj y) (hmem₁ y hy), fun y hy => hdrop (proj y) (hmem₂ y hy)⟩

/-- Bag-level `RefinesRemoveErr` core for `filter_push_left_join_left`. -/
private theorem filter_push_bag_proj_removeErr {α β : Type} (proj : β → α) (b : Multiset α)
    (F : Multiset α → Outcomes (Multiset β))
    (hF_add : ∀ b₁ b₂, F (b₁ + b₂) = Outcomes.both (F b₁) (F b₂) fun x y => Outcomes.pure (x + y))
    (hF_ne : ∀ b', (F b').Nonempty)
    (hF_nodiv : ∀ b', .diverge ∉ F b')
    (hF_mem : ∀ b' out, .ok out ∈ F b' → ∀ y ∈ out, proj y ∈ b')
    (pe : α → Outcomes (Option Bool)) (hpe_ne : ∀ x, .err ∉ pe x)
    (hpe_nd : ∀ x, .diverge ∉ pe x) :
    Outcomes.Rel .refinesRemoveErr
      ((F b).bind fun bs => evalBagFilter bs fun y => pe (proj y))
      ((evalBagFilter b pe).bind fun b' => F b') := by
  intro hne r hr
  have hno_F : .err ∉ F b := fun herr => hne (Or.inl ⟨rfl, herr⟩)
  rcases hr with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b', hb', hr⟩
  · exact absurd herr (error_not_mem_evalBagFilter hpe_ne)
  · exact absurd hdiv (diverge_not_mem_evalBagFilter hpe_nd)
  · obtain ⟨bDrop, hb_split, hkeep, hdrop⟩ := ok_mem_evalBagFilter_iff.mp hb'
    have hsum : F b = Outcomes.both (F b') (F bDrop) fun x y => Outcomes.pure (x + y) := by
      rw [hb_split, hF_add]
    have hno_b' : .err ∉ F b' := fun herr => hno_F <| by
      rw [hsum]; exact Outcomes.error_mem_both_left (hF_ne bDrop) herr
    have hno_drop : .err ∉ F bDrop := fun herr => hno_F <| by
      rw [hsum]; exact Outcomes.error_mem_both_right (hF_ne b') herr
    cases r with
    | err => exact absurd hr hno_b'
    | diverge => exact absurd hr (hF_nodiv b')
    | ok out =>
      obtain ⟨r₂, hr₂⟩ := hF_ne bDrop
      cases r₂ with
      | err => exact absurd hr₂ hno_drop
      | diverge => exact absurd hr₂ (hF_nodiv bDrop)
      | ok bs₂ =>
        have hbs : .ok (out + bs₂) ∈ F b := by
          rw [hsum]; exact Outcomes.ok_mem_both.mpr ⟨out, bs₂, hr, hr₂, rfl⟩
        exact Or.inr (Or.inr ⟨out + bs₂, hbs,
          evalBagFilter_filter_proj_subset proj hkeep hdrop (hF_mem b' out hr) bs₂
            (hF_mem bDrop bs₂ hr₂)⟩)

/-- Bag-level `Equiv` core for `filter_push_left_join_left_equiv`. -/
private theorem filter_push_bag_proj_equiv {α β : Type} (proj : β → α) (b : Multiset α)
    (F : Multiset α → Outcomes (Multiset β))
    (hF_add : ∀ b₁ b₂, F (b₁ + b₂) = Outcomes.both (F b₁) (F b₂) fun x y => Outcomes.pure (x + y))
    (hF_ne : ∀ b', (F b').Nonempty)
    (hF_noerr : ∀ b', .err ∉ F b') (hF_nodiv : ∀ b', .diverge ∉ F b')
    (hF_mem : ∀ b' out, .ok out ∈ F b' → ∀ y ∈ out, proj y ∈ b')
    (fe : α → Outcome (Option Bool)) (hfe_ne : ∀ x, fe x ≠ .err)
    (hfe_nd : ∀ x, fe x ≠ .diverge) :
    ((F b).bind fun bs => evalBagFilter bs fun y => {fe (proj y)}) =
      ((evalBagFilter b fun x => {fe x}).bind fun b' => F b') := by
  let Q : α → Prop := fun x => isOkTrue (fe x) = true
  have hfilterA : evalBagFilter b (fun x => {fe x}) = Outcomes.pure (b.filter Q) := by
    rw [evalBagFilter_singleton]
    have hno : ¬ ∃ x ∈ b, fe x = .err := fun ⟨x, _, hx⟩ => hfe_ne x hx
    have hnod : ¬ ∃ x ∈ b, fe x = .diverge := fun ⟨x, _, hx⟩ => hfe_nd x hx
    simp only [hno, hnod, ↓reduceIte, Q]
  have hfilterB : ∀ s : Multiset β,
      evalBagFilter s (fun y => {fe (proj y)}) = Outcomes.pure (s.filter fun y => Q (proj y)) := fun s => by
    rw [evalBagFilter_singleton]
    have hno : ¬ ∃ y ∈ s, fe (proj y) = .err := fun ⟨y, _, hy⟩ => hfe_ne (proj y) hy
    have hnod : ¬ ∃ y ∈ s, fe (proj y) = .diverge := fun ⟨y, _, hy⟩ => hfe_nd (proj y) hy
    simp only [hno, hnod, ↓reduceIte, Q]
  rw [hfilterA, Outcomes.bind_pure]
  have hsplit : b = (b.filter Q) + (b.filter fun x => ¬ Q x) := (Multiset.filter_add_not Q b).symm
  conv_lhs => rw [hsplit, hF_add]
  simp only [hfilterB]
  have hfil₁ : ∀ {b₁}, .ok b₁ ∈ F (b.filter Q) → b₁.filter (fun y => Q (proj y)) = b₁ := fun hb₁ =>
    Multiset.filter_eq_self.mpr fun y hy => (Multiset.mem_filter.mp (hF_mem _ _ hb₁ y hy)).2
  have hfil₂ : ∀ {b₂}, .ok b₂ ∈ F (b.filter fun x => ¬ Q x) →
      b₂.filter (fun y => Q (proj y)) = 0 := fun hb₂ =>
    Multiset.filter_eq_nil.mpr fun y hy => (Multiset.mem_filter.mp (hF_mem _ _ hb₂ y hy)).2
  obtain ⟨r₂₀, hr₂₀⟩ := hF_ne (b.filter fun x => ¬ Q x)
  cases r₂₀ with
  | err => exact absurd hr₂₀ (hF_noerr _)
  | diverge => exact absurd hr₂₀ (hF_nodiv _)
  | ok b₂₀ =>
    ext r
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bs, hbs, hr⟩)
      · exact absurd herr (Outcomes.error_not_mem_both (hF_noerr _) (hF_noerr _)
          fun _ _ _ _ => Outcomes.error_not_mem_pure _)
      · exact absurd hdiv (Outcomes.diverge_not_mem_both (hF_nodiv _) (hF_nodiv _)
          fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)
      · obtain ⟨b₁, b₂, hb₁, hb₂, hbs⟩ := Outcomes.ok_mem_both.mp hbs
        cases Outcomes.ok_mem_pure.mp hbs
        dsimp only at hr
        rw [Multiset.filter_add, hfil₁ hb₁, hfil₂ hb₂, add_zero] at hr
        rw [Outcomes.pure, Set.mem_singleton_iff] at hr
        subst hr; exact hb₁
    · intro hr
      cases r with
      | err => exact absurd hr (hF_noerr _)
      | diverge => exact absurd hr (hF_nodiv _)
      | ok b₁ =>
        refine Or.inr (Or.inr ⟨b₁ + b₂₀, Outcomes.ok_mem_both.mpr ⟨b₁, b₂₀, hr, hr₂₀, rfl⟩, ?_⟩)
        dsimp only
        rw [Multiset.filter_add, hfil₁ hr, hfil₂ hr₂₀, add_zero]
        rfl

/-- Pushing a left-only filter below a `LEFT OUTER JOIN`,
`σ[e](l ⟕[c] r) → σ[e'](l) ⟕[c] r`, is an error-removing refinement
(`RefinesRemoveErr`) when `e'` is error-free and terminating and `c` terminates. -/
theorem filter_push_left_join_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e' : Expr D (.row a :: Γ) D.boolTy)
    (he' : Expr.ErrorFree C e') (he't : Expr.Terminates C e') (hct : Expr.Terminates C c) :
    RefinesRemoveErr C
      (.filter (.join .left l r c) (e'.rename (Ren.mapHead (Col.inl (a := a) (b := b)))))
      (.join .left (.filter l e') r c) := by
  intro M hM ρ
  have hren : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e'.rename (Ren.mapHead (Col.inl (a := a) (b := b))))).map truthOf =
      (evalE M (.row (Row.split xy).1 ρ) e').map truthOf := fun xy => by
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    rw [evalE_rename M (RenAgrees.mapHead Col.inl ρ fun col => Row.get_append_inl _ _ col) e']
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e')) (eval M ρ r) fun bl br =>
      evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e')
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he' M hM (.row x ρ)))]
  change Outcomes.Rel .refinesRemoveErr
    ((Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      fun bs => evalBagFilter bs fun xy =>
        (evalE M (.row xy ρ) (e'.rename (Ren.mapHead Col.inl))).map truthOf) _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .refinesRemoveErr _)
    (Outcomes.Rel.refl .refinesRemoveErr _) fun bl br => ?_
  simp only [Outcomes.both_pure_right, hren, evalOuterJoin_false_eq]
  exact filter_push_bag_proj_removeErr (fun xy => (Row.split xy).1) bl
    (fun bl' => evalPerLeftRow .left bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .left b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .left bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => diverge_not_mem_evalPerLeftRow .left bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_left bl' br _ hout)
    (fun x => (evalE M (.row x ρ) e').map truthOf)
    (fun x => error_not_mem_map_truthOf (he' M hM (.row x ρ)))
    (fun x => diverge_not_mem_map_truthOf (he't M hM (.row x ρ)))

/-- Pushing a left-only filter below a `LEFT OUTER JOIN`,
`σ[e](l ⟕[c] r) → σ[e'](l) ⟕[c] r`, is `Equiv` when `e'` is error-free,
terminating, and deterministic, and `c` is error-free and terminating. -/
theorem filter_push_left_join_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (e' : Expr D (.row a :: Γ) D.boolTy)
    (he' : Expr.ErrorFree C e') (he't : Expr.Terminates C e')
    (he'_det : Expr.Deterministic C e') (hc : Expr.ErrorFree C c) (hct : Expr.Terminates C c) :
    Equiv C
      (.filter (.join .left l r c) (e'.rename (Ren.mapHead (Col.inl (a := a) (b := b)))))
      (.join .left (.filter l e') r c) := by
  intro M hM ρ
  obtain ⟨fe, hfe⟩ := exists_det_truthOf M ρ e' fun x => he'_det M hM (.row x ρ)
  have hren : ∀ xy : Row D (a ++ b),
      (evalE M (.row xy ρ) (e'.rename (Ren.mapHead (Col.inl (a := a) (b := b))))).map truthOf =
      (evalE M (.row (Row.split xy).1 ρ) e').map truthOf := fun xy => by
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    rw [evalE_rename M (RenAgrees.mapHead Col.inl ρ fun col => Row.get_append_inl _ _ col) e']
  have hR : eval M ρ r = (eval M ρ r).bind Outcomes.pure := (Outcomes.bind_pure_self _).symm
  conv_rhs =>
    change Outcomes.both (eval M ρ (.filter l e')) (eval M ρ r) fun bl br =>
      evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
    rw [eval, hR,
      Outcomes.both_bind_bind _ (eval_nonempty M ρ r)
        (fun bl => evalBagFilter_nonempty bl fun x => evalE_map_truthOf_nonempty M (.row x ρ) e')
        (fun _ => ⟨_, rfl⟩)
        (fun _ _ _ => Outcomes.error_not_mem_pure _)
        (fun _ _ _ => error_not_mem_evalBagFilter fun x => error_not_mem_map_truthOf (he' M hM (.row x ρ)))]
  change Outcomes.Rel .equiv
    ((Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
      fun bs => evalBagFilter bs fun xy =>
        (evalE M (.row xy ρ) (e'.rename (Ren.mapHead Col.inl))).map truthOf) _
  rw [Outcomes.bind_both]
  refine Outcomes.Rel.both (Outcomes.Rel.refl .equiv _) (Outcomes.Rel.refl .equiv _) fun bl br => ?_
  simp only [Outcomes.Rel, Outcomes.both_pure_right, hren, hfe, evalOuterJoin_false_eq]
  exact (filter_push_bag_proj_equiv (fun xy => (Row.split xy).1) bl
    (fun bl' => evalPerLeftRow .left bl' (fun _ => Outcomes.pure br) fun x y =>
      (evalE M (.row (Row.append x y) ρ) c).map truthOf)
    (fun b₁ b₂ => evalPerLeftRow_add_left .left b₁ b₂ br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => evalPerLeftRow_nonempty_const .left bl' br _
      fun x y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
    (fun bl' => error_not_mem_evalPerLeftRow (by decide) bl'
      (fun _ => Outcomes.error_not_mem_pure _)
      fun x y => error_not_mem_map_truthOf (hc M hM (.row (Row.append x y) ρ)))
    (fun bl' => diverge_not_mem_evalPerLeftRow .left bl'
      (fun _ => Outcomes.diverge_not_mem_pure _)
      fun x y => diverge_not_mem_map_truthOf (hct M hM (.row (Row.append x y) ρ)))
    (fun bl' _ hout => mem_evalPerLeftRow_left bl' br _ hout)
    fe (det_ne_error hfe fun x => he' M hM (.row x ρ))
    (det_ne_diverge hfe fun x => he't M hM (.row x ρ))).symm

/-- Soundness of `filterPushLeftJoinLeft`. -/
theorem filterPushLeftJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPushLeftJoinLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | filter p₀ e =>
    cases p₀ with
    | join k l r c =>
      cases k with
      | left =>
        simp only [filterPushLeftJoinLeft] at h
        cases hren : e.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren, reduceCtorEq] at h
        | some e' =>
          simp only [hren] at h
          split at h
          · rename_i he'
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inl_of_dropRight col hc) e hren]
            split at h
            · rename_i hc; cases h
              simp only [Bool.and_eq_true] at hc
              exact filter_push_left_join_left_equiv l r c e' (Expr.errorFree_sound he')
                (Expr.terminates_sound (e'.errorFree_terminates he'))
                (Expr.deterministic_sound hc.2) (Expr.errorFree_sound hc.1)
                (Expr.terminates_sound (c.errorFree_terminates hc.1))
            · obtain ⟨hct, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
              exact filter_push_left_join_left l r c e' (Expr.errorFree_sound he')
                (Expr.terminates_sound (e'.errorFree_terminates he'))
                (Expr.terminates_sound hct)
          · cases h
      | _ => simp only [filterPushLeftJoinLeft, reduceCtorEq] at h
    | _ => simp only [filterPushLeftJoinLeft, reduceCtorEq] at h
  | _ => simp only [filterPushLeftJoinLeft, reduceCtorEq] at h

/-- Concrete non-vacuity example for `filter_push_left_join_left_equiv`. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) []
      (.filter (.join .left (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (trueIsNull.rename (Ren.mapHead (Col.inl (a := t₁.schema) (b := t₂.schema)))))
      (.join .left (.filter (.scan t₁) trueIsNull) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  filter_push_left_join_left_equiv (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))) trueIsNull
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

end Sqlemma
