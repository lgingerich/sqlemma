module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Laws.Rule
public import Sqlemma.Laws.Subquery
public import Sqlemma.Rewrite.DepJoin

/-!
# Dependent joins to joins: laws

Soundness of the rules of `Rewrite/DepJoin.lean` (`SPEC.md` §6.5, §8.2, §12 M3.3).

* Every kind of `join` is its dependent kind's per-left-row join over a right
  side evaluated once (`eval_join_toJoin`): by definition for six kinds, and by
  `evalBagFilter_product_eq` and `evalOuterJoin_false_eq` for `inner` and `left`.
* A dependent join whose right side does not read the left row is a `join` of
  the same kind when the right side cannot fail: `Refines`
  (`depJoin_to_join`), and `Equiv` when the right side is also deterministic
  (`depJoin_to_join_equiv`). The `join` evaluates its right side once, so it fails
  where the right side fails even over an empty left input (the dependent join
  does not evaluate it then): the error-freedom hypothesis is needed for either
  relation (`Tests/Decorrelate.lean` pins the counterexample). And it makes one
  choice of right bag for every left row, where the dependent join chooses per
  row: hence only `Refines` without determinism.
* A `single` join is a `left` join where it does not fail
  (`depJoin_single_left`, `join_single_left`), and is equal to it when the right
  side has at most one row (`..._equiv`).
* An `antiNA` join is an `anti` join when its condition is never `NULL`
  (`depJoin_antiNA_anti`, `join_antiNA_anti`).
* Composing these rules is sound (`Rule.andThen_sound`, `Laws/Rule.lean`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## A join, one left row at a time -/

/-- A `join` of the kind a dependent join kind stands for is that kind's
per-left-row join over the right side's bag, evaluated once. -/
theorem eval_join_toJoin [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (k : DepKind) {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    eval M ρ (.join k.toJoin l r c) = Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow k bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
  cases k with
  | inner =>
    simp only [eval]
    congr 1; funext bl br
    exact evalBagFilter_product_eq bl br fun _ => evalE_map_truthOf_nonempty M _ c
  | left =>
    simp only [eval]
    congr 1; funext bl br
    exact evalOuterJoin_false_eq bl br _
  | semi | anti | antiNA | mark | mark2 | single => rfl

/-! ## An uncorrelated dependent join -/

/-- A dependent join whose right side ignores the left row, evaluated by `eval`
with that right side's outcomes. -/
private theorem eval_depJoin_weaken (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    (k : DepKind) {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    eval M ρ (.depJoin k l (r.rename (Ren.weaken Γ (.row a))) c) =
      (eval M ρ l).bind fun bl => evalPerLeftRow k bl (fun _ => eval M ρ r) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
  simp only [eval, eval_weaken]

/-- A dependent join whose right side does not read the left row is refined by
the `join` of the same kind, when the right side neither fails nor diverges. -/
theorem depJoin_to_join [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hr : Plan.ErrorFree C r) (ht : Plan.Terminates C r) :
    Refines C (.depJoin k l (r.rename (Ren.weaken Γ (.row a))) c) (.join k.toJoin l r c) := by
  intro M hM ρ
  change eval M ρ (.join _ l r c) ⊆ eval M ρ (.depJoin _ l _ c)
  rw [eval_join_toJoin, Outcomes.both_eq_bind_bind _ _ (eval_nonempty M ρ r) (hr M hM ρ) (ht M hM ρ),
    eval_depJoin_weaken]
  refine Outcomes.Rel.bind (g := .refines) (Outcomes.Rel.refl _ _) fun bl => ?_
  rintro z (⟨rfl, he⟩ | ⟨rfl, hd⟩ | ⟨br, hbr, hz⟩)
  · exact absurd he (hr M hM ρ)
  · exact absurd hd (ht M hM ρ)
  · exact Outcomes.Rel.evalPerLeftRow (g := .refines) k bl
      (fun _ => Set.singleton_subset_iff.mpr hbr) (fun _ _ => Outcomes.Rel.refl _ _) hz

/-- A dependent join whose right side does not read the left row equals the
`join` of the same kind, when the right side neither fails nor diverges and is
deterministic. -/
theorem depJoin_to_join_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    (k : DepKind) {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hr : Plan.ErrorFree C r)
    (ht : Plan.Terminates C r) (hd : Plan.Deterministic C r) :
    Equiv C (.depJoin k l (r.rename (Ren.weaken Γ (.row a))) c) (.join k.toJoin l r c) := by
  intro M hM ρ
  change eval M ρ (.join _ l r c) = eval M ρ (.depJoin _ l _ c)
  obtain ⟨r₀, hr₀⟩ := outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ r)
    (hd M hM ρ)
  cases r₀ with
  | err => exact absurd (hr₀ ▸ rfl : .err ∈ eval M ρ r) (hr M hM ρ)
  | diverge => exact absurd (hr₀ ▸ rfl : .diverge ∈ eval M ρ r) (ht M hM ρ)
  | ok br =>
    have hpure : eval M ρ r = Outcomes.pure br := hr₀
    rw [eval_join_toJoin, eval_depJoin_weaken, hpure, Outcomes.both_pure_right]

/-- `depJoinToJoin` is sound: `Refines`, or `Equiv` when it certifies it
(`depJoin_to_join`, `depJoin_to_join_equiv`). -/
theorem depJoinToJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinToJoin p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    simp only [depJoinToJoin] at h
    split at h
    · rename_i r' hs
      rw [← Plan.rename_weaken_of_strengthen hs]
      split at h
      · rename_i hef
        cases h
        have hterm := Plan.terminates_sound (C := C) (r'.errorFree_terminates hef)
        split
        · rename_i hdet
          exact depJoin_to_join_equiv C k l r' c (Plan.errorFree_sound hef) hterm
            (Plan.deterministic_sound hdet)
        · exact depJoin_to_join C k l r' c (Plan.errorFree_sound hef) hterm
      · cases h
    · cases h
  | _ => cases h

/-! ## `single` to `left` -/

/-- A `single` join's output for one left row is the `left` join's when there is
at most one pair. -/
private theorem joinRows_single_eq_left {a b : Schema D} (x : Row D a)
    (ms : List (Row D b × Option Bool)) (h : ms.length ≤ 1) :
    DepKind.single.joinRows x ms = DepKind.left.joinRows x ms := by
  match ms, h with
  | [], _ => rfl
  | [m], _ =>
    simp only [DepKind.joinRows, List.filter_cons, List.filter_nil]
    cases m.2 == some true <;> rfl

/-- A `single` join's output for one left row is the `left` join's unless it
fails. -/
private theorem joinRows_single_left {a b : Schema D} (x : Row D a)
    (ms : List (Row D b × Option Bool)) :
    Outcomes.Rel .refinesRemoveErr
      (Outcomes.ofExcept ((DepKind.single.joinRows x ms).map Multiset.ofList))
      (Outcomes.ofExcept ((DepKind.left.joinRows x ms).map Multiset.ofList)) := by
  intro hne
  simp only [DepKind.joinRows] at hne ⊢
  generalize ms.filter (·.2 == some true) = hits at hne ⊢
  match hits with
  | [] => exact Set.Subset.refl _
  | [_] => exact Set.Subset.refl _
  | _ :: _ :: _ => exact absurd rfl hne

/-- Per left row, a `single` join is refined, up to its errors, by a `left` join. -/
theorem evalPerLeftRow_single_left {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    Outcomes.Rel .refinesRemoveErr (evalPerLeftRow .single bl right p)
      (evalPerLeftRow .left bl right p) :=
  Outcomes.Rel.map _ (Outcomes.Rel.evalBagMap bl fun x =>
    Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun br => Outcomes.Rel.overLists br fun _ =>
      Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun ms => joinRows_single_left x ms)

/-- `overLists` depends on its function only at presentations of its bag. -/
private theorem overLists_congr {α β : Type} {b : Multiset α} {f₁ f₂ : List α → Outcomes β}
    (h : ∀ xs : List α, (xs : Multiset α) = b → f₁ xs = f₂ xs) :
    overLists b f₁ = overLists b f₂ := by
  ext r
  constructor
  · rintro ⟨xs, hxs, hr⟩
    exact ⟨xs, hxs, h xs hxs ▸ hr⟩
  · rintro ⟨xs, hxs, hr⟩
    exact ⟨xs, hxs, (h xs hxs).symm ▸ hr⟩

/-- Per left row, a `single` join is a `left` join when every right bag has at
most one row. -/
theorem evalPerLeftRow_single_eq_left {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    (hr : ∀ x br, .ok br ∈ right x → br.card ≤ 1) :
    evalPerLeftRow .single bl right p = evalPerLeftRow .left bl right p := by
  simp only [evalPerLeftRow_eq]
  congr 2; funext x
  refine Outcomes.bind_congr_mem fun br hbr => overLists_congr fun ys hys => ?_
  have hlen : ys.length ≤ 1 := by
    rw [← Multiset.coe_card, hys]
    exact hr x br hbr
  refine Outcomes.bind_congr_mem fun ms hms => ?_
  rw [joinRows_single_eq_left x ms ((length_of_ok_mem_evalListMap hms).trans_le hlen)]

/-- A `single` dependent join is refined, up to its errors, by a `left` one. -/
theorem depJoin_single_left (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    RefinesRemoveErr C (.depJoin .single l r c) (.depJoin .left l r c) :=
  fun _ _ _ => Outcomes.Rel.bind (Outcomes.Rel.refl _ _) fun bl =>
    evalPerLeftRow_single_left bl _ _

/-- A `single` dependent join equals a `left` one when its right side has at most
one row. -/
theorem depJoin_single_left_equiv (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hr : Plan.AtMostOneRow C r) :
    Equiv C (.depJoin .single l r c) (.depJoin .left l r c) := by
  intro M hM ρ
  change eval M ρ (.depJoin .left l r c) = eval M ρ (.depJoin .single l r c)
  simp only [eval]
  congr 1; funext bl
  exact (evalPerLeftRow_single_eq_left bl _ _ fun x br hbr => hr M hM (.row x ρ) br hbr).symm

/-- A `single` join is refined, up to its errors, by a `left` join. -/
theorem join_single_left [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    RefinesRemoveErr C (.join .single l r c) (.join .left l r c) := by
  intro M _ ρ
  rw [eval_join_toJoin M ρ .single, eval_join_toJoin M ρ .left]
  exact Outcomes.Rel.both (Outcomes.Rel.refl _ _) (Outcomes.Rel.refl _ _) fun bl _ =>
    evalPerLeftRow_single_left bl _ _

/-- A `single` join equals a `left` join when its right side has at most one row. -/
theorem join_single_left_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hr : Plan.AtMostOneRow C r) :
    Equiv C (.join .single l r c) (.join .left l r c) := by
  intro M hM ρ
  change eval M ρ (.join DepKind.left.toJoin l r c) = eval M ρ (.join DepKind.single.toJoin l r c)
  rw [eval_join_toJoin, eval_join_toJoin]
  refine Outcomes.both_congr_mem fun bl br _ hbr => ?_
  refine (evalPerLeftRow_single_eq_left bl _ _ fun _ br' hbr' => ?_).symm
  cases Outcomes.ok_mem_pure.mp hbr'
  exact hr M hM ρ br hbr

/-- `singleToLeft C` is sound: `RefinesRemoveErr`, or `Equiv` when it certifies it
(`depJoin_single_left`, `join_single_left` and their `_equiv` forms). -/
theorem singleToLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : singleToLeft C p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k
    case single =>
      simp only [singleToLeft, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · rename_i hr
        exact depJoin_single_left_equiv C l r c (Plan.atMostOneRow_sound hr)
      · exact depJoin_single_left C l r c
    all_goals cases h
  | join k l r c =>
    cases k
    case single =>
      simp only [singleToLeft, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · rename_i hr
        exact join_single_left_equiv C l r c (Plan.atMostOneRow_sound hr)
      · exact join_single_left C l r c
    all_goals cases h
  | _ => cases h

/-! ## `antiNA` to `anti` -/

/-- With no `NULL` truth value, "every pair is `FALSE`" is "no pair is `TRUE`". -/
private theorem all_false_eq_not_any_true {b : Schema D} :
    ∀ ms : List (Row D b × Option Bool), (∀ m ∈ ms, m.2 ≠ none) →
      ms.all (·.2 == some false) = !ms.any (·.2 == some true)
  | [], _ => rfl
  | m :: ms, h => by
    have ih := all_false_eq_not_any_true ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    simp only [List.all_cons, List.any_cons, Bool.not_or, ih]
    rcases m with ⟨_, _ | _ | _⟩
    · exact absurd rfl (h _ List.mem_cons_self)
    · rfl
    · rfl

/-- Per left row, an `antiNA` join is an `anti` join when its condition is never
`NULL` on rows actually produced by the left and right inputs. -/
theorem evalPerLeftRow_antiNA_eq_anti_mem {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x ∈ bl, ∀ br, .ok br ∈ right x → ∀ y ∈ br, .ok none ∉ p x y) :
    evalPerLeftRow .antiNA bl right p = evalPerLeftRow .anti bl right p := by
  simp only [evalPerLeftRow_eq]
  refine congrArg (Outcomes.map Multiset.join) (evalBagMap_congr fun x hx => ?_)
  refine Outcomes.bind_congr_mem fun br hbr => overLists_congr fun ys hys => ?_
  refine Outcomes.bind_congr_mem fun ms hms => ?_
  have hnn : ∀ m ∈ ms, m.2 ≠ none := by
    intro m hm hnone
    obtain ⟨y, hy_ys, hy⟩ := exists_of_ok_mem_evalListMap ys hms m hm
    obtain ⟨t, ht, heq⟩ := Outcomes.ok_mem_map.mp hy
    cases heq
    have hy_br : y ∈ br := hys ▸ Multiset.mem_coe.mpr hy_ys
    exact hp x hx br hbr y hy_br (hnone ▸ ht)
  simp only [DepKind.joinRows, all_false_eq_not_any_true ms hnn]
  cases ms.any (·.2 == some true) <;> rfl

/-- Per left row, an `antiNA` join is an `anti` join when its condition is never
`NULL`. -/
theorem evalPerLeftRow_antiNA_eq_anti {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, .ok none ∉ p x y) :
    evalPerLeftRow .antiNA bl right p = evalPerLeftRow .anti bl right p :=
  evalPerLeftRow_antiNA_eq_anti_mem bl right p fun x _ _ _ y _ => hp x y

/-- A condition that is never `NULL` has no `NULL` truth value. -/
private theorem map_truthOf_ne_none {C : List (Constraint D)} {Γ : Ctx D}
    {c : Expr D Γ D.boolTy} (hc : Expr.NotNull C c) {M : Model D} (hM : M ⊨ C)
    (ρ : Valuation D Γ) : .ok none ∉ (evalE M ρ c).map truthOf := by
  intro h
  obtain ⟨v, hv, heq⟩ := Outcomes.ok_mem_map.mp h
  cases v with
  | none => exact hc M hM ρ hv
  | some _ => cases heq

/-- On a joined row `Row.append x y` whose left and right columns satisfy
`nl`/`nr`, `joinNotNullVars nl nr` holds only for non-`NULL` variables. -/
private theorem lookup_ne_none_of_joinNotNullVars {Γ : Ctx D} {a b : Schema D}
    {nl : ColSet a} {nr : ColSet b} {x : Row D a} {y : Row D b} (ρ : Valuation D Γ)
    (hx : ∀ {t : D.Ty} (ca : Col a t), nl.contains ca = true → x.get ca ≠ none)
    (hy : ∀ {t : D.Ty} (cb : Col b t), nr.contains cb = true → y.get cb ≠ none) :
    ∀ {t : D.Ty} (v : Var (.row (a ++ b) :: Γ) t),
      joinNotNullVars nl nr v = true → Valuation.lookup (.row (Row.append x y) ρ) v ≠ none
  | _, .there _, hv => by cases hv
  | _, .here col, hv => by
    simp only [joinNotNullVars] at hv
    cases hs : col.split with
    | inl ca =>
      rw [hs] at hv
      simp only [Valuation.lookup]
      rw [← Col.eq_inl_of_split col hs, Row.get_append_inl]
      exact hx ca hv
    | inr cb =>
      rw [hs] at hv
      simp only [Valuation.lookup]
      rw [← Col.eq_inr_of_split col hs, Row.get_append_inr]
      exact hy cb hv

/-- An `antiNA` dependent join equals an `anti` one when its condition is never
`NULL`. -/
theorem depJoin_antiNA_anti (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc : Expr.NotNull C c) :
    Equiv C (.depJoin .antiNA l r c) (.depJoin .anti l r c) := by
  intro M hM ρ
  change eval M ρ (.depJoin .anti l r c) = eval M ρ (.depJoin .antiNA l r c)
  simp only [eval]
  congr 1; funext bl
  exact (evalPerLeftRow_antiNA_eq_anti bl _ _ fun _ _ => map_truthOf_ne_none hc hM _).symm

/-- An `antiNA` join equals an `anti` join when its condition is never `NULL`. -/
theorem join_antiNA_anti (C : List (Constraint D)) {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc : Expr.NotNull C c) :
    Equiv C (.join .antiNA l r c) (.join .anti l r c) := by
  intro M hM ρ
  change eval M ρ (.join .anti l r c) = eval M ρ (.join .antiNA l r c)
  simp only [eval]
  congr 1; funext bl br
  exact (evalPerLeftRow_antiNA_eq_anti bl _ _ fun _ _ => map_truthOf_ne_none hc hM _).symm

/-- `antiNAToAnti C` is sound: it certifies `.equiv` whenever the condition is
statically non-`NULL` given the non-`NULL` columns of both inputs under `C`. -/
theorem antiNAToAnti_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : antiNAToAnti C p = some (q, g)) : Rel g C p q := by
  unfold antiNAToAnti at h
  split at h
  · split at h
    · rename_i l r c hc
      cases h
      intro M hM ρ
      change eval M ρ (.depJoin .anti l r c) = eval M ρ (.depJoin .antiNA l r c)
      simp only [eval]
      refine Outcomes.bind_congr_mem fun bl hbl => ?_
      refine (evalPerLeftRow_antiNA_eq_anti_mem bl _ _ fun x hx br hbr y hy => ?_).symm
      intro hnone
      obtain ⟨v, hv, heq⟩ := Outcomes.ok_mem_map.mp hnone
      cases v with
      | some _ => cases heq
      | none =>
        exact evalE_notNull M (lookup_ne_none_of_joinNotNullVars ρ
          (fun ca hca => Plan.notNullWith_sound hca M hM ρ bl hbl x hx)
          (fun cb hcb => Plan.notNullWith_sound hcb M hM (.row x ρ) br hbr y hy)) hc hv
    · cases h
  · split at h
    · rename_i l r c hc
      cases h
      intro M hM ρ
      change eval M ρ (.join .anti l r c) = eval M ρ (.join .antiNA l r c)
      simp only [eval]
      refine Outcomes.both_congr_mem fun bl br hbl hbr => ?_
      refine (evalPerLeftRow_antiNA_eq_anti_mem bl _ _ fun x hx br' hbr' y hy => ?_).symm
      cases Outcomes.ok_mem_pure.mp hbr'
      intro hnone
      obtain ⟨v, hv, heq⟩ := Outcomes.ok_mem_map.mp hnone
      cases v with
      | some _ => cases heq
      | none =>
        exact evalE_notNull M (lookup_ne_none_of_joinNotNullVars ρ
          (fun ca hca => Plan.notNullWith_sound hca M hM ρ bl hbl x hx)
          (fun cb hcb => Plan.notNullWith_sound hcb M hM ρ br hbr y hy)) hc hv
    · cases h
  · cases h

/-- `quantFilterToJoin` is sound: it composes two sound rules. -/
theorem quantFilterToJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : quantFilterToJoin p = some (q, g)) : Rel g C p q :=
  Rule.andThen_sound (fun h => filterQuantToDepJoin_sound h) (fun h => depJoinToJoin_sound h) h

/-! ## `CASE WHEN e THEN TRUE ELSE FALSE END` in boolean-only positions -/

private def normFalse : Option Bool → Option Bool
  | some true => some true
  | _ => some false

private theorem evalE_ite_true_false_truth [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    (evalE M ρ (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false))))).map truthOf =
      (evalE M ρ e).map (normFalse ∘ truthOf) := by
  rw [evalE, Outcomes.map_bind]
  have hite : ∀ v : Option (D.Val D.boolTy),
      (if truthOf v = some true then evalE M ρ (.lit (some (D.ofBool true)))
       else evalE M ρ (.lit (some (D.ofBool false)))).map truthOf =
      Outcomes.pure (normFalse (truthOf v)) := by
    intro v
    split
    · rename_i ht
      simp only [evalE, Outcomes.map_pure, truthOf_ofBool, ht, normFalse]
    · rename_i ht
      simp only [evalE, Outcomes.map_pure, truthOf_ofBool]
      cases htv : truthOf v with
      | none => rfl
      | some b => cases b; rfl; simp only [htv, not_true_eq_false] at ht
  simp only [hite]
  ext r
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨v, hv, hr⟩)
    · exact ⟨.err, herr, rfl⟩
    · exact ⟨.diverge, hdiv, rfl⟩
    · exact ⟨.ok v, hv, hr⟩
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | err => exact Or.inl ⟨rfl, hw⟩
    | diverge => exact Or.inr (Or.inl ⟨rfl, hw⟩)
    | ok v => exact Or.inr (Or.inr ⟨v, hw, rfl⟩)

private theorem normFalse_eq_some_true (t : Option Bool) :
    (normFalse t = some true) ↔ (t = some true) := by
  cases t with
  | none => decide
  | some b => cases b <;> decide

private theorem normFalse_beq_some_true (t : Option Bool) :
    (normFalse t == some true) = (t == some true) := by
  cases t with
  | none => rfl
  | some b => cases b <;> rfl

private theorem evalListFilter_normFalse {α : Type} (xs : List α)
    (p : α → Outcomes (Option Bool)) :
    evalListFilter xs (fun x => (p x).map normFalse) = evalListFilter xs p := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [evalListFilter, ih, Outcomes.both_map_left]
    congr 1; funext t ys
    simp only [normFalse_eq_some_true]

private theorem evalBagFilter_normFalse {α : Type} (b : Multiset α)
    (p : α → Outcomes (Option Bool)) :
    evalBagFilter b (fun x => (p x).map normFalse) = evalBagFilter b p := by
  simp only [evalBagFilter, evalListFilter_normFalse]

private theorem evalOuterJoin_normFalse {a b : Schema D} (full : Bool) (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalOuterJoin full bl br (fun x y => (p x y).map normFalse) = evalOuterJoin full bl br p := by
  have hpm : ∀ (ls : List (Row D a)) (rs : List (Row D b)),
      evalPairMatrix ls rs (fun x y => (p x y).map normFalse) = evalPairMatrix ls rs p := by
    intro ls rs
    simp only [evalPairMatrix, Outcomes.map_map]
    congr 1; funext x; congr 1; funext y; congr 1; funext t
    exact normFalse_beq_some_true t
  simp only [evalOuterJoin, hpm]

private theorem filter_map_normFalse {b : Schema D} :
    ∀ ms : List (Row D b × Option Bool),
      (ms.map fun m => (m.1, normFalse m.2)).filter (·.2 == some true) =
        ms.filter (·.2 == some true)
  | [] => rfl
  | (r, t) :: rest => by
    have ih := filter_map_normFalse rest
    cases t with
    | none => exact ih
    | some bv =>
      cases bv
      · exact ih
      · exact congrArg ((r, some true) :: ·) ih

private theorem any_map_normFalse {b : Schema D} (ms : List (Row D b × Option Bool)) :
    (ms.map fun m => (m.1, normFalse m.2)).any (·.2 == some true) =
      ms.any (·.2 == some true) := by
  rw [List.any_map]
  congr 1; funext m
  exact normFalse_beq_some_true m.2

private theorem joinRows_normFalse {a b : Schema D} {k : DepKind}
    (hk : k.toJoin.boolOnly = true) (x : Row D a) (ms : List (Row D b × Option Bool)) :
    k.joinRows x (ms.map fun m => (m.1, normFalse m.2)) = k.joinRows x ms := by
  cases k with
  | antiNA | mark => simp only [JoinKind.boolOnly] at hk; cases hk
  | inner | left | single => simp only [DepKind.joinRows, filter_map_normFalse]
  | semi | anti | mark2 => simp only [DepKind.joinRows, any_map_normFalse]

private theorem evalListMap_map_snd {α β γ : Type} (xs : List α)
    (f : α → Outcomes β) (g : β → γ) :
    evalListMap xs (fun x => (f x).map g) = (evalListMap xs f).map (List.map g) := by
  induction xs with
  | nil => simp only [evalListMap, Outcomes.map_pure, List.map_nil]
  | cons a as ih =>
    simp only [evalListMap, ih, Outcomes.both_map_left, Outcomes.both_map_right, Outcomes.map_both,
      Outcomes.map_pure, List.map_cons]

private theorem evalPerLeftRow_normFalse {a b : Schema D} {k : DepKind}
    (hk : k.toJoin.boolOnly = true) (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    evalPerLeftRow k bl right (fun x y => (p x y).map normFalse) = evalPerLeftRow k bl right p := by
  simp only [evalPerLeftRow_eq]
  refine congrArg (Outcomes.map Multiset.join) (congrArg (evalBagMap bl) (funext fun x => ?_))
  refine congrArg (Outcomes.bind (right x)) (funext fun br => ?_)
  refine congrArg (overLists br) (funext fun ys => ?_)
  have hlm : evalListMap ys (fun y => ((p x y).map normFalse).map (y, ·)) =
      (evalListMap ys (fun y => (p x y).map (y, ·))).map
        (List.map fun m : Row D b × Option Bool => (m.1, normFalse m.2)) := by
    rw [← evalListMap_map_snd]
    congr 1; funext y
    rw [Outcomes.map_map, Outcomes.map_map]
    rfl
  rw [hlm, Outcomes.bind_map]
  congr 1; funext ms
  rw [joinRows_normFalse hk x ms]

/-- Simplifying `CASE WHEN e THEN TRUE ELSE FALSE END` to `e` in a `filter`
predicate is unconditionally an equivalence (`Equiv`). -/
theorem filter_ite_true_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (p : Plan D Γ s) (e : Expr D (.row s :: Γ) D.boolTy) :
    Equiv C (.filter p (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false)))))
      (.filter p e) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval]
  congr 1; funext b
  have hp : (fun r => (evalE M (.row r ρ)
        (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false))))).map truthOf) =
      (fun r => ((evalE M (.row r ρ) e).map truthOf).map normFalse) := by
    funext r
    rw [evalE_ite_true_false_truth, Outcomes.map_map]
  rw [hp, evalBagFilter_normFalse]

/-- Simplifying `CASE WHEN e THEN TRUE ELSE FALSE END` to `e` in a
`JoinKind.boolOnly` join condition is unconditionally an equivalence (`Equiv`). -/
theorem join_ite_true_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} {k : JoinKind} (hk : k.boolOnly = true)
    (l : Plan D Γ a) (r : Plan D Γ b) (e : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C (.join k l r (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false)))))
      (.join k l r e) := by
  intro M _ ρ
  have hp : ∀ row : Row D (a ++ b),
      (evalE M (.row row ρ)
          (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false))))).map truthOf =
        ((evalE M (.row row ρ) e).map truthOf).map normFalse := fun row => by
    rw [evalE_ite_true_false_truth, Outcomes.map_map]
  cases k with
  | antiNA | mark => simp only [JoinKind.boolOnly] at hk; cases hk
  | inner =>
    simp only [Outcomes.Rel, eval_join_inner, hp]
    congr 1; funext bl br
    exact (evalBagFilter_normFalse _ _).symm
  | left =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalOuterJoin_normFalse false bl br _).symm
  | full =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalOuterJoin_normFalse true bl br _).symm
  | semi =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalPerLeftRow_normFalse (k := .semi) rfl bl _ _).symm
  | anti =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalPerLeftRow_normFalse (k := .anti) rfl bl _ _).symm
  | mark2 =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalPerLeftRow_normFalse (k := .mark2) rfl bl _ _).symm
  | single =>
    simp only [Outcomes.Rel, eval, hp]
    congr 1; funext bl br
    exact (evalPerLeftRow_normFalse (k := .single) rfl bl _ _).symm

/-- Replacing `CASE WHEN e THEN TRUE ELSE FALSE END` with `e` in any
`JoinKind.boolOnly` dependent join condition is an equivalence (`Equiv`). -/
theorem depJoin_ite_true_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} {k : DepKind} (hk : k.toJoin.boolOnly = true)
    (l : Plan D Γ a) (r : Plan D (.row a :: Γ) b)
    (e : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.depJoin k l r (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false)))))
      (.depJoin k l r e) := by
  intro M _ ρ
  have hp : ∀ row : Row D (a ++ b),
      (evalE M (.row row ρ)
          (.ite e (.lit (some (D.ofBool true))) (.lit (some (D.ofBool false))))).map truthOf =
        ((evalE M (.row row ρ) e).map truthOf).map normFalse := fun row => by
    rw [evalE_ite_true_false_truth, Outcomes.map_map]
  simp only [Outcomes.Rel, eval, hp]
  congr 1; funext bl
  exact (evalPerLeftRow_normFalse hk bl _ _).symm

/-- Soundness of `iteTrueFalseCond`. -/
theorem iteTrueFalseCond_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : iteTrueFalseCond p = some (q, g)) : Rel g C p q := by
  cases p with
  | filter p' c =>
    cases c with
    | ite e t f =>
      simp only [iteTrueFalseCond] at h
      obtain ⟨htf, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htf
      obtain rfl := Expr.eq_lit_of_boolLit? htf.1
      obtain rfl := Expr.eq_lit_of_boolLit? htf.2
      exact filter_ite_true_false p' e
    | _ => cases h
  | join k l r c =>
    cases c with
    | ite e t f =>
      simp only [iteTrueFalseCond] at h
      obtain ⟨htf, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htf
      obtain rfl := Expr.eq_lit_of_boolLit? htf.1.2
      obtain rfl := Expr.eq_lit_of_boolLit? htf.2
      exact join_ite_true_false htf.1.1 l r e
    | _ => cases h
  | depJoin k l r c =>
    cases c with
    | ite e t f =>
      simp only [iteTrueFalseCond] at h
      obtain ⟨htf, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htf
      obtain rfl := Expr.eq_lit_of_boolLit? htf.1.2
      obtain rfl := Expr.eq_lit_of_boolLit? htf.2
      exact depJoin_ite_true_false htf.1.1 l r e
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

/-- `depJoin_to_join_equiv` on a base table as the uncorrelated right side. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.depJoin .antiNA (.scan t₁) ((Plan.scan t₂).rename (Ren.weaken [] (.row t₁.schema))) c)
      (.join .antiNA (.scan t₁) (.scan t₂) c) :=
  depJoin_to_join_equiv [] .antiNA (.scan t₁) (.scan t₂) c (Plan.errorFree_sound rfl)
    (Plan.terminates_sound rfl) (Plan.deterministic_sound rfl)

/-- `depJoin_to_join` on a base table as the uncorrelated right side. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Refines []
      (.depJoin .inner (.scan t₁) ((Plan.scan t₂).rename (Ren.weaken [] (.row t₁.schema))) c)
      (.join .inner (.scan t₁) (.scan t₂) c) :=
  depJoin_to_join [] .inner (.scan t₁) (.scan t₂) c (Plan.errorFree_sound rfl)
    (Plan.terminates_sound rfl)

/-- `depJoin_single_left` and `join_single_left` on any right side and condition. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr [] (.join .single (.scan t₁) (.scan t₂) c)
      (.join .left (.scan t₁) (.scan t₂) c) :=
  join_single_left [] (.scan t₁) (.scan t₂) c

example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr [] (.depJoin .single (.scan t₁) (.scan t₂) c)
      (.depJoin .left (.scan t₁) (.scan t₂) c) :=
  depJoin_single_left [] (.scan t₁) (.scan t₂) c

/-- `depJoin_single_left_equiv` and `join_single_left_equiv` on a one-row right
side. -/
example [LawfulDialect D] (t : Table D) (c : Expr D [.row (t.schema ++ [])] D.boolTy) :
    Equiv [] (.join .single (.scan t) (.values (.cons .nil .nil)) c)
      (.join .left (.scan t) (.values (.cons .nil .nil)) c) :=
  join_single_left_equiv [] (.scan t) (.values (.cons .nil .nil)) c
    (Plan.atMostOneRow_sound rfl)

example [LawfulDialect D] (t : Table D) (c : Expr D [.row (t.schema ++ [])] D.boolTy) :
    Equiv [] (.depJoin .single (.scan t) (.values (.cons .nil .nil)) c)
      (.depJoin .left (.scan t) (.values (.cons .nil .nil)) c) :=
  depJoin_single_left_equiv [] (.scan t) (.values (.cons .nil .nil)) c
    (Plan.atMostOneRow_sound rfl)

/-- `depJoin_antiNA_anti` and `join_antiNA_anti` on the condition `TRUE`: `NOT
EXISTS`. -/
example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) [] (.depJoin .antiNA (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
      (.depJoin .anti (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  depJoin_antiNA_anti [] (.scan t₁) (.scan t₂) _ (Expr.notNull_sound rfl)

example [LawfulDialect D] (t₁ t₂ : Table D) :
    Equiv (Γ := []) [] (.join .antiNA (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
      (.join .anti (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true)))) :=
  join_antiNA_anti [] (.scan t₁) (.scan t₂) _ (Expr.notNull_sound rfl)

end Sqlemma
