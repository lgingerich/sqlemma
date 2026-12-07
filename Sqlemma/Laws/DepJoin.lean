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
the `join` of the same kind, when the right side cannot fail. -/
theorem depJoin_to_join [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D} (k : DepKind)
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hr : Plan.ErrorFree C r) :
    Refines C (.depJoin k l (r.rename (Ren.weaken Γ (.row a))) c) (.join k.toJoin l r c) := by
  intro M hM ρ
  change eval M ρ (.join _ l r c) ⊆ eval M ρ (.depJoin _ l _ c)
  rw [eval_join_toJoin, Outcomes.both_eq_bind_bind _ _ (eval_nonempty M ρ r) (hr M hM ρ),
    eval_depJoin_weaken]
  refine Outcomes.Rel.bind (g := .refines) (Outcomes.Rel.refl _ _) fun bl => ?_
  rintro z (⟨rfl, he⟩ | ⟨br, hbr, hz⟩)
  · exact absurd he (hr M hM ρ)
  · exact Outcomes.Rel.evalPerLeftRow (g := .refines) k bl
      (fun _ => Set.singleton_subset_iff.mpr hbr) (fun _ _ => Outcomes.Rel.refl _ _) hz

/-- A dependent join whose right side does not read the left row equals the
`join` of the same kind, when the right side cannot fail and is deterministic. -/
theorem depJoin_to_join_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    (k : DepKind) {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (hr : Plan.ErrorFree C r)
    (hd : Plan.Deterministic C r) :
    Equiv C (.depJoin k l (r.rename (Ren.weaken Γ (.row a))) c) (.join k.toJoin l r c) := by
  intro M hM ρ
  change eval M ρ (.join _ l r c) = eval M ρ (.depJoin _ l _ c)
  obtain ⟨r₀, hr₀⟩ := outcomes_eq_singleton_of_nonempty_subsingleton (eval_nonempty M ρ r)
    (hd M hM ρ)
  cases r₀ with
  | error u => exact absurd (hr₀ ▸ rfl : Except.error u ∈ eval M ρ r) (hr M hM ρ)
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
        split
        · rename_i hdet
          exact depJoin_to_join_equiv C k l r' c (Plan.errorFree_sound hef)
            (Plan.deterministic_sound hdet)
        · exact depJoin_to_join C k l r' c (Plan.errorFree_sound hef)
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
`NULL`. -/
theorem evalPerLeftRow_antiNA_eq_anti {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool))
    (hp : ∀ x y, .ok none ∉ p x y) :
    evalPerLeftRow .antiNA bl right p = evalPerLeftRow .anti bl right p := by
  simp only [evalPerLeftRow_eq]
  refine congrArg (Outcomes.map Multiset.join) (congrArg (evalBagMap bl) (funext fun x => ?_))
  refine congrArg (Outcomes.bind (right x)) (funext fun br => ?_)
  refine congrArg (overLists br) (funext fun ys => ?_)
  refine Outcomes.bind_congr_mem fun ms hms => ?_
  have hnn : ∀ m ∈ ms, m.2 ≠ none := by
    intro m hm hnone
    obtain ⟨y, _, hy⟩ := exists_of_ok_mem_evalListMap ys hms m hm
    obtain ⟨t, ht, heq⟩ := Outcomes.ok_mem_map.mp hy
    cases heq
    exact hp x y (hnone ▸ ht)
  simp only [DepKind.joinRows, all_false_eq_not_any_true ms hnn]
  cases ms.any (·.2 == some true) <;> rfl

/-- A condition that is never `NULL` has no `NULL` truth value. -/
private theorem map_truthOf_ne_none {C : List (Constraint D)} {Γ : Ctx D}
    {c : Expr D Γ D.boolTy} (hc : Expr.NotNull C c) {M : Model D} (hM : M ⊨ C)
    (ρ : Valuation D Γ) : .ok none ∉ (evalE M ρ c).map truthOf := by
  intro h
  obtain ⟨v, hv, heq⟩ := Outcomes.ok_mem_map.mp h
  cases v with
  | none => exact hc M hM ρ hv
  | some _ => cases heq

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

/-- `antiNAToAnti` is sound: it certifies `.equiv` (`depJoin_antiNA_anti`,
`join_antiNA_anti`). -/
theorem antiNAToAnti_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : antiNAToAnti p = some (q, g)) : Rel g C p q := by
  unfold antiNAToAnti at h
  split at h
  · split at h
    · rename_i l r c hc
      cases h
      exact depJoin_antiNA_anti C l r c (Expr.notNull_sound hc)
    · cases h
  · split at h
    · rename_i l r c hc
      cases h
      exact join_antiNA_anti C l r c (Expr.notNull_sound hc)
    · cases h
  · cases h

/-- `quantFilterToJoin` is sound: it composes two sound rules. -/
theorem quantFilterToJoin_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : quantFilterToJoin p = some (q, g)) : Rel g C p q :=
  Rule.andThen_sound (fun h => filterQuantToDepJoin_sound h) (fun h => depJoinToJoin_sound h) h

/-! ## Non-vacuity examples -/

/-- `depJoin_to_join_equiv` on a base table as the uncorrelated right side. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.depJoin .antiNA (.scan t₁) ((Plan.scan t₂).rename (Ren.weaken [] (.row t₁.schema))) c)
      (.join .antiNA (.scan t₁) (.scan t₂) c) :=
  depJoin_to_join_equiv [] .antiNA (.scan t₁) (.scan t₂) c (Plan.errorFree_sound rfl)
    (Plan.deterministic_sound rfl)

/-- `depJoin_to_join` on a base table as the uncorrelated right side. -/
example [LawfulDialect D] (t₁ t₂ : Table D)
    (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Refines []
      (.depJoin .inner (.scan t₁) ((Plan.scan t₂).rename (Ren.weaken [] (.row t₁.schema))) c)
      (.join .inner (.scan t₁) (.scan t₂) c) :=
  depJoin_to_join [] .inner (.scan t₁) (.scan t₂) c (Plan.errorFree_sound rfl)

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
