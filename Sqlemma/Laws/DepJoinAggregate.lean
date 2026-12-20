module

public import Sqlemma.Laws.Aggregate
public import Sqlemma.Laws.DepJoinPush

/-!
# A scalar aggregate on the right side of a dependent join: the law

Soundness of `depJoinAggregate` (`Rewrite/DepJoinPush.lean`; `SPEC.md` §6.5, §8.2
item 2, §12 M3.4): `l ⋈dep[TRUE] γ[; aggs](p)` over a left input unique on all its
columns equals `aggregateOverDomain l p aggs`, one aggregate of `l ⋈dep[TRUE] p`
grouped by the left row, left-joined back to `l`, with each call's value on no
rows where the left row has none (the count bug).

The proof reads both sides as one evaluation per left row `x`: the bag `B` of `p`
on `x`, then the calls on `B`.

* On the rewrite, the dependent join's rows are the pairs `(x, B)`, as rows
  `x ++ y` for `y` in `B`. Grouping them by the left row finds one group per left
  row with a nonempty `B` (`IsDistinctRep` of their keys is that list,
  `isDistinctRep_iff_of_mem`), and the group of `x` is `B` read through
  `Row.append x`, on which the shifted calls are the calls on `B`
  (`evalAggCalls_shiftRight`).
* The left join then pairs each left row `x` with its one group row or none
  (`perLeftRow_rejoin`), and the projection reads the calls' values, or their
  values on no rows (`evalAggCalls_zero`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Aggregate calls on no rows and on shifted rows -/

/-- The value of each call of `aggs` on no rows (`Dialect.aggOnEmpty`). -/
def AggCalls.onEmpty {s : Schema D} : {as : Schema D} → AggCalls D s as → Row D as
  | _, .nil => .nil
  | _, .cons c cs => .cons (D.aggOnEmpty c.op) (onEmpty cs)

/-- An aggregate call on no rows has one outcome, its value on no rows. -/
theorem evalAggCall_zero [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) : evalAggCall env c 0 = Outcomes.pure (D.aggOnEmpty c.op) := by
  have hf : aggFilterBag c.filter (0 : Bag D s) = 0 := by
    cases c.filter <;> simp only [aggFilterBag, Multiset.filter_zero]
  have hargs : ∀ xs, xs ∈ aggArgLists c (0 : Bag D s) ↔ xs = [] := by
    intro xs
    simp only [aggArgLists]
    split
    · constructor
      · rintro ⟨l, hl, -, -, rfl⟩
        cases l with
        | nil => rfl
        | cons y _ => exact absurd (hl y List.mem_cons_self) (Multiset.notMem_zero y)
      · rintro rfl
        exact ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
          ⟨fun _ h => absurd h (Multiset.notMem_zero _), Multiset.nodup_zero,
            fun _ h => absurd h (Multiset.notMem_zero _)⟩, rfl⟩
    · constructor
      · rintro ⟨l, hl, -, rfl⟩
        rw [Multiset.coe_eq_zero] at hl
        rw [hl, List.map_nil]
      · rintro rfl
        exact ⟨[], rfl, List.Pairwise.nil, rfl⟩
  ext o
  simp only [evalAggCall, hf, hargs, exists_eq_left, LawfulDialect.evalAgg_nil, Outcome.ofExcept,
    Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]

/-- Aggregate calls on no rows have one outcome, their values on no rows. -/
theorem evalAggCalls_zero [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) →
    evalAggCalls env aggs 0 = Outcomes.pure aggs.onEmpty
  | _, .nil => rfl
  | _, .cons c cs => by
    simp only [evalAggCalls, evalAggCall_zero, evalAggCalls_zero env cs, Outcomes.both_pure_left,
      Outcomes.bind_pure, AggCalls.onEmpty]

/-- The right part of a row `x ++ y`, read through `Cols.dropDomain`, is `y`. -/
theorem Row.select_dropDomain {a b : Schema D} (x : Row D a) (y : Row D b) :
    (Row.append x y).select (Cols.dropDomain a b) = y := by
  rw [Cols.dropDomain, Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr x y z),
    Row.select_id]

/-- Shifted sort keys compare rows `x ++ y` as the keys compare their right parts. -/
private theorem cmpRows_shiftRight {a b : Schema D} (x : Row D a) (y y' : Row D b) :
    (ks : List (SortKey b)) →
    cmpRows (ks.map fun k => ⟨k.ty, Col.inr k.col, k.desc, k.nullsFirst⟩) (Row.append x y)
      (Row.append x y') = cmpRows ks y y'
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, cmpRows, Row.get_append_inr, cmpRows_shiftRight x y y' ks]
    congr 1
    generalize y.get k.col = u
    generalize y'.get k.col = v
    cases u <;> cases v <;> rfl

/-- The argument lists of a shifted call on a group read through `Row.append x` are
the call's argument lists on the group. -/
private theorem aggArgLists_shiftRight {a b : Schema D} {r : D.Ty} (c : AggCall D b r)
    (x : Row D a) (fg : Bag D b) :
    aggArgLists (c.shiftRight a) (fg.map (Row.append x)) = aggArgLists c fg := by
  have hsel : ∀ y : Row D b, (Row.append x y).select (c.argCols.map Col.inr) = y.select c.argCols :=
    fun y => Row.select_map_eq y _ Col.inr (fun z => Row.get_append_inr x y z) c.argCols
  have hcmp : ∀ y y' : Row D b,
      cmpRows (c.shiftRight a).order (Row.append x y) (Row.append x y') = cmpRows c.order y y' :=
    fun y y' => cmpRows_shiftRight x y y' c.order
  -- A list of rows of `fg` read through `Row.append x` is the image of the list of
  -- their right parts.
  have hback : ∀ l' : List (Row D (a ++ b)), (∀ z ∈ l', z ∈ fg.map (Row.append x)) →
      l' = (l'.map fun z => z.select (Cols.dropDomain a b)).map (Row.append x) := by
    intro l' hl'
    rw [List.map_map]
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id l') |>.symm
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp (hl' z hz)
    simp only [Function.comp_apply, Row.select_dropDomain, id]
  have hpw : ∀ l : List (Row D b),
      (l.map (Row.append x)).Pairwise (fun u v => cmpRows (c.shiftRight a).order u v ≠ .gt) ↔
        l.Pairwise (fun u v => cmpRows c.order u v ≠ .gt) := by
    intro l
    rw [List.pairwise_map]
    simp only [hcmp]
  have hmapsel : ∀ l : List (Row D b),
      (l.map (Row.append x)).map (·.select (c.shiftRight a).argCols) = l.map (·.select c.argCols) := by
    intro l
    rw [List.map_map]
    exact List.map_congr_left fun y _ => hsel y
  have hfgsel : (fg.map (Row.append x)).map (·.select (c.shiftRight a).argCols) =
      fg.map (·.select c.argCols) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun y _ => hsel y
  have hd : (c.shiftRight a).distinct = c.distinct := rfl
  ext xs
  simp only [aggArgLists, hd]
  cases c.distinct with
  | true =>
    simp only [↓reduceIte, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l', hl', hpw', hrep, rfl⟩
      rw [hback l' hl'] at hpw' hrep ⊢
      refine ⟨l'.map fun z => z.select (Cols.dropDomain a b), fun y hy => ?_, (hpw _).mp hpw', ?_,
        hmapsel _⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp (hl' z hz)
        rw [Row.select_dropDomain]
        exact hy'
      · rwa [hmapsel, hfgsel] at hrep
    · rintro ⟨l, hl, hpwl, hrep, rfl⟩
      refine ⟨l.map (Row.append x), fun z hz => ?_, (hpw l).mpr hpwl, ?_, (hmapsel l).symm⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact Multiset.mem_map_of_mem _ (hl y hy)
      · rwa [hmapsel, hfgsel]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l', hl', hpw', rfl⟩
      have hmem : ∀ z ∈ l', z ∈ fg.map (Row.append x) := fun z hz => by
        rw [← hl']; exact Multiset.mem_coe.mpr hz
      rw [hback l' hmem] at hpw' hl' ⊢
      refine ⟨l'.map fun z => z.select (Cols.dropDomain a b), ?_, (hpw _).mp hpw', hmapsel _⟩
      have h := congrArg (Multiset.map fun z => z.select (Cols.dropDomain a b)) hl'
      simp only [Multiset.map_coe, List.map_map, Multiset.map_map] at h
      simpa only [Function.comp_def, Row.select_dropDomain, List.map_id', Multiset.map_id'] using h
    · rintro ⟨l, hl, hpwl, rfl⟩
      refine ⟨l.map (Row.append x), ?_, (hpw l).mpr hpwl, (hmapsel l).symm⟩
      rw [← hl, Multiset.map_coe]

/-- A shifted aggregate call on a group read through `Row.append x` is the call on
the group. -/
theorem evalAggCall_shiftRight {a b : Schema D} {r : D.Ty} (env : D.Env) (c : AggCall D b r)
    (x : Row D a) (B : Bag D b) :
    evalAggCall env (c.shiftRight a) (B.map (Row.append x)) = evalAggCall env c B := by
  have hfilt : aggFilterBag (c.shiftRight a).filter (B.map (Row.append x)) =
      (aggFilterBag c.filter B).map (Row.append x) := by
    change aggFilterBag (c.filter.map Col.inr) _ = _
    cases c.filter with
    | none => rfl
    | some col =>
      simp only [Option.map_some, aggFilterBag, Multiset.filter_map, Function.comp_def,
        Row.get_append_inr]
  simp only [evalAggCall, hfilt, aggArgLists_shiftRight]
  rfl

/-- Shifted aggregate calls on a group read through `Row.append x` are the calls on
the group. -/
theorem evalAggCalls_shiftRight {a b : Schema D} (env : D.Env) (x : Row D a) (B : Bag D b) :
    {as : Schema D} → (aggs : AggCalls D b as) →
    evalAggCalls env (aggs.shiftRight a) (B.map (Row.append x)) = evalAggCalls env aggs B
  | _, .nil => rfl
  | _, .cons c cs => by
    simp only [AggCalls.shiftRight, evalAggCalls, evalAggCall_shiftRight,
      evalAggCalls_shiftRight env x B cs]

/-! ## Bags of per-element results -/

private theorem map_of_ok_mem_evalListMap {α β γ : Type} {f : α → Outcomes β} {k : α → γ}
    {k' : β → γ} (hf : ∀ x w, .ok w ∈ f x → k' w = k x) :
    ∀ {xs : List α} {ys : List β}, .ok ys ∈ evalListMap xs f → ys.map k' = xs.map k
  | [], _, h => by cases Outcomes.ok_mem_pure.mp h; rfl
  | x :: _, _, h => by
    obtain ⟨y, ys, hy, hys, hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    simp only [List.map_cons, hf x y hy, map_of_ok_mem_evalListMap hf hys]

/-- A result of `evalBagMap` whose every element keeps a feature `k` of the element
it came from has the input's features. -/
theorem map_of_ok_mem_evalBagMap {α β γ : Type} {b : Multiset α} {b' : Multiset β}
    {f : α → Outcomes β} {k : α → γ} {k' : β → γ} (hf : ∀ x w, .ok w ∈ f x → k' w = k x)
    (h : .ok b' ∈ evalBagMap b f) : b'.map k' = b.map k := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp h
  simp only [Multiset.map_coe, map_of_ok_mem_evalListMap hf hys]

/-- Mapping the elements of `b` that satisfy `q` by `f` is mapping every element by
`h`, which returns through `g` an outcome of `f` on those elements and nothing on
the others, and keeping what `g` returns. -/
theorem evalBagMap_filter {α β γ : Type} (b : Multiset α) (q : α → Prop) [DecidablePred q]
    (f : α → Outcomes β) (h : α → Outcomes γ) (g : γ → Option β)
    (hq : ∀ z, q z → (h z).map g = (f z).map some)
    (hnq : ∀ z, ¬ q z → (h z).map g = Outcomes.pure none) :
    evalBagMap (b.filter q) f = (evalBagMap b h).map (Multiset.filterMap g) := by
  induction b using Multiset.induction_on with
  | empty =>
    simp only [Multiset.filter_zero, evalBagMap_zero, Outcomes.map_pure, Multiset.filterMap_zero]
  | cons x b ih =>
    let F : Option β → Multiset γ → Outcomes (Multiset β) := fun o ys =>
      Outcomes.pure (o.elim (Multiset.filterMap g ys) (· ::ₘ Multiset.filterMap g ys))
    have hF : (fun (y : γ) (ys : Multiset γ) =>
        (Outcomes.pure (y ::ₘ ys)).map (Multiset.filterMap g)) = fun y ys => F (g y) ys := by
      funext y ys
      rw [Outcomes.map_pure]
      cases hy : g y with
      | none => simp only [F, Multiset.filterMap_cons_none _ _ hy, Option.elim]
      | some v => simp only [F, Multiset.filterMap_cons_some _ _ _ hy, Option.elim]
    rw [evalBagMap_cons, Outcomes.map_both, hF, ← Outcomes.both_map_left (h x) _ g F]
    by_cases hx : q x
    · rw [Multiset.filter_cons_of_pos _ hx, evalBagMap_cons, ih, hq x hx, Outcomes.both_map_left,
        Outcomes.both_map_right]
      rfl
    · rw [Multiset.filter_cons_of_neg _ hx, ih, hnq x hx, Outcomes.both_pure_left,
        Outcomes.bind_pure_comp]
      rfl

/-- An `inner` per-left-row join on `TRUE` pairs each left row with each row of its
right side. -/
theorem evalPerLeftRow_inner_trueCond {a b : Schema D} (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) :
    evalPerLeftRow .inner bl right (fun _ _ => Outcomes.pure (some true)) =
      (evalBagMap bl fun x => (right x).map (Multiset.map (Row.append x))).map Multiset.join := by
  rw [evalPerLeftRow_eq]
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  rw [perLeftRow_eq_bag, ← Outcomes.bind_pure_comp]
  congr 1; funext br
  simp only [Outcomes.map_pure, evalBagMap_pure, Outcomes.bind_pure]
  refine Quotient.inductionOn br fun ys => ?_
  change DepKind.inner.joinBag x (Multiset.map _ (↑ys : Multiset (Row D b))) =
    Outcomes.pure (Multiset.map _ (↑ys : Multiset (Row D b)))
  rw [Multiset.map_coe, Multiset.map_coe]
  change Outcomes.ofExcept _ = _
  simp [DepKind.joinRows, Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Except.map, pure,
    Except.pure, List.filter_map, Function.comp_def, List.map_map]

/-! ## Grouping a dependent join by its left row -/

/-- The `DISTINCT` representatives of `b` are exactly a bag `S` without repeated keys
that has the members of `b`: no two members of `b` share a key, so each class has
one member to choose. -/
theorem isDistinctRep_iff_of_mem {s : Schema D}
    {b S out : Bag D s} (hS : (S.map Row.key).Nodup) (hmem : ∀ r, r ∈ b ↔ r ∈ S) :
    IsDistinctRep b out ↔ out = S := by
  constructor
  · rintro ⟨hsub, hnd, hcov⟩
    refine (Multiset.Nodup.ext (Multiset.Nodup.of_map _ hnd) (Multiset.Nodup.of_map _ hS)).mpr
      fun r => ⟨fun hr => (hmem r).mp (hsub r hr), fun hr => ?_⟩
    obtain ⟨o, ho, hk⟩ := Multiset.mem_map.mp (hcov r ((hmem r).mpr hr))
    rwa [← Multiset.inj_on_of_nodup_map hS o ((hmem o).mp (hsub o ho)) r hr hk]
  · rintro rfl
    exact ⟨fun r hr => (hmem r).mpr hr, hS, fun r hr => Multiset.mem_map_of_mem _ ((hmem r).mp hr)⟩

/-- The rows `x ++ y` of a dependent join whose left rows `x` came with the bags `B`
of right rows, from the pairs `(x, B)`. -/
def pairRows {a b : Schema D} (P : Multiset (Row D a × Bag D b)) : Bag D (a ++ b) :=
  (P.map fun z => z.2.map (Row.append z.1)).join

/-- The groups of `pairRows P` by the left row are the left rows with a nonempty
bag, once each. -/
private theorem distinctOutcomes_pairRows {a b : Schema D} {P : Multiset (Row D a × Bag D b)}
    (hP : (P.map fun z => Row.key z.1).Nodup) :
    distinctOutcomes ((pairRows P).map fun r => r.select ((Cols.id a).map Col.inl)) =
      Outcomes.pure ((P.filter fun z => z.2.card ≠ 0).map Prod.fst) := by
  have hS : (((P.filter fun z => z.2.card ≠ 0).map Prod.fst).map Row.key).Nodup := by
    rw [Multiset.map_map]
    exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ P)) hP
  have hmem : ∀ r, r ∈ (pairRows P).map (fun r => r.select ((Cols.id a).map Col.inl)) ↔
      r ∈ (P.filter fun z => z.2.card ≠ 0).map Prod.fst := by
    intro r
    constructor
    · intro hr
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hr
      obtain ⟨_, hs, hws⟩ := Multiset.mem_join.mp hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hs
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hws
      rw [Row.select_id_inl]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr
        ⟨hz, fun h => Multiset.notMem_zero y (Multiset.card_eq_zero.mp h ▸ hy)⟩)
    · intro hr
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      obtain ⟨hz, hc⟩ := Multiset.mem_filter.mp hz
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero fun h => hc (Multiset.card_eq_zero.mpr h)
      refine Multiset.mem_map.mpr ⟨Row.append z.1 y, Multiset.mem_join.mpr
        ⟨_, Multiset.mem_map_of_mem _ hz, Multiset.mem_map_of_mem _ hy⟩, Row.select_id_inl _ _⟩
  ext o
  simp only [distinctOutcomes, isDistinctRep_iff_of_mem hS hmem, Outcomes.pure,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]

/-- The group of the left row `x` in `pairRows P`, for `(x, B)` in `P`, is `B` read
through `Row.append x`. -/
private theorem pairRows_filter_key {a b : Schema D} {P : Multiset (Row D a × Bag D b)}
    (hP : (P.map fun z => Row.key z.1).Nodup) {x : Row D a} {B : Bag D b} (hz : (x, B) ∈ P) :
    (pairRows P).filter (fun r => Row.key (r.select ((Cols.id a).map Col.inl)) == Row.key x) =
      B.map (Row.append x) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
  rw [Multiset.map_cons, Multiset.nodup_cons] at hP
  simp only [pairRows, Multiset.map_cons, Multiset.join_cons, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
  · intro r hr
    obtain ⟨_, hs, hws⟩ := Multiset.mem_join.mp hr
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.mp hs
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hws
    rw [Row.select_id_inl, beq_iff_eq]
    exact fun h => hP.1 (Multiset.mem_map.mpr ⟨z, hz', h⟩)
  · intro r hr
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hr
    rw [Row.select_id_inl, beq_self_eq_true]

/-- Grouping `pairRows P` by the left row and evaluating the shifted calls is
evaluating the calls on each pair's bag, for the pairs with a nonempty bag. -/
private theorem evalGroupKeys_pairRows [LawfulDialect D] (env : D.Env) {a b as : Schema D}
    (aggs : AggCalls D b as) {P : Multiset (Row D a × Bag D b)}
    (hP : (P.map fun z => Row.key z.1).Nodup) :
    evalGroupKeys env ((Cols.id a).map Col.inl) (aggs.shiftRight a) (pairRows P) =
      (evalBagMap P fun z => if z.2.card = 0 then Outcomes.pure (z.1, none)
          else (evalAggCalls env aggs z.2).map fun av => (z.1, some av)).map
        (Multiset.filterMap fun w => w.2.map (Row.append w.1)) := by
  simp only [evalGroupKeys]
  rw [distinctOutcomes_pairRows hP, Outcomes.bind_pure, evalBagMap_map,
    evalBagMap_congr (f₂ := fun z => (evalAggCalls env aggs z.2).map (Row.append z.1))
      fun z hz => ?_]
  · refine evalBagMap_filter P _ _ _ _ (fun z hz => ?_) (fun z hz => ?_)
    · simp only [hz, ↓reduceIte, Outcomes.map_map]
      rfl
    · simp only [not_not.mp hz, ↓reduceIte, Outcomes.map_pure]
      rfl
  · rw [pairRows_filter_key hP (Multiset.mem_filter.mp hz).1, evalAggCalls_shiftRight]

/-! ## Joining the groups back to the left rows -/

/-- The row of `G` for a left row `x` with the calls' values `av`: the `TRUE` flag,
the key `x`, and `av`. -/
def groupRow {a as : Schema D} (x : Row D a) (av : Row D as) : Row D (D.boolTy :: (a ++ as)) :=
  .cons (some (D.ofBool true)) (Row.append x av)

/-- What the left join gives a left row with the calls' values `o` (`none` when it
has no group): its group row, or `NULL`s. -/
def rejoinRow {a as : Schema D} (x : Row D a) : Option (Row D as) → Row D (D.boolTy :: (a ++ as))
  | some av => groupRow x av
  | none => Row.nulls _

/-- The condition joining a left row `x` to a row `g` of `G` is grouping equality of
`x` and `g`'s key. -/
private theorem evalE_rejoinCond [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a as : Schema D} (ρ : Valuation D (.rel a :: Γ)) (x : Row D a)
    (g : Row D (D.boolTy :: (a ++ as))) :
    (evalE M (.row (Row.append x g) ρ) (aggregateOverDomain.rejoinCond (Γ := Γ))).map truthOf =
      Outcomes.pure (some (Row.keyEq x
        ((Row.append x g).select ((Cols.id a).map fun c => Col.inr (Col.there (Col.inl c)))))) := by
  rw [aggregateOverDomain.rejoinCond, evalE_colsNotDistinct, Row.select_id_inl, Outcomes.map_pure,
    truthOf_ofBool]

/-- The key a group row carries. -/
private theorem select_groupRow_key {a as : Schema D} (x k : Row D a) (av : Row D as) :
    (Row.append x (groupRow k av)).select ((Cols.id a).map fun c => Col.inr (Col.there (Col.inl c))) =
      k := by
  rw [Row.select_map_eq k _ (fun c => Col.inr (Col.there (Col.inl c)))
    (fun c => by rw [Row.get_append_inr]; exact Row.get_append_inl k av c), Row.select_id]

/-- The rows of `G` for pairs `w` of a left row and its calls' values. -/
def groupRows {a as : Schema D} (Q : Multiset (Row D a × Option (Row D as))) :
    Bag D (D.boolTy :: (a ++ as)) :=
  Q.filterMap fun w => w.2.map (groupRow w.1)

/-- One left row `x`, left-joined to `G` on its key, meets its own group row, or none
and is padded with `NULL`s. -/
private theorem perLeftRow_rejoin [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a as : Schema D} (ρ : Valuation D (.rel a :: Γ))
    {Q : Multiset (Row D a × Option (Row D as))} (hQ : (Q.map fun w => Row.key w.1).Nodup)
    {w : Row D a × Option (Row D as)} (hw : w ∈ Q) :
    perLeftRow .left (fun _ => Outcomes.pure (groupRows Q))
        (fun x g => (evalE M (.row (Row.append x g) ρ)
          (aggregateOverDomain.rejoinCond (Γ := Γ))).map truthOf) w.1 =
      Outcomes.pure {Row.append w.1 (rejoinRow w.1 w.2)} := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hw
  rw [Multiset.map_cons, Multiset.nodup_cons] at hQ
  rw [perLeftRow_eq_bag, Outcomes.bind_pure]
  simp only [evalE_rejoinCond, Outcomes.map_pure, evalBagMap_pure, Outcomes.bind_pure]
  rw [← DepKind.joinBag_filter_ne_false, Multiset.filter_map]
  -- The group rows of the other left rows carry other keys, so they are dropped.
  have hrest : (groupRows t).filter ((fun m => m.2 ≠ some false) ∘ fun g =>
      (g, some (Row.keyEq w.1 ((Row.append w.1 g).select
        ((Cols.id a).map fun c => Col.inr (Col.there (Col.inl c))))))) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun g hg => ?_
    obtain ⟨w', hw', hg'⟩ := (Multiset.mem_filterMap _ _).mp hg
    obtain ⟨av, -, rfl⟩ := Option.map_eq_some_iff.mp hg'
    have hne : Row.keyEq w.1 w'.1 = false := by
      cases h : Row.keyEq w.1 w'.1
      · rfl
      · exact absurd (Multiset.mem_map.mpr ⟨w', hw', ((Row.keyEq_iff_key_eq _ _).mp h).symm⟩) hQ.1
    simp only [Function.comp_apply, select_groupRow_key, hne, ne_eq, not_not]
  obtain ⟨x, o⟩ := w
  cases o with
  | none =>
    have hg : groupRows ((x, none) ::ₘ t) = groupRows t := Multiset.filterMap_cons_none _ _ rfl
    rw [hg, hrest, Multiset.map_zero]
    rfl
  | some av =>
    have hg : groupRows ((x, some av) ::ₘ t) = groupRow x av ::ₘ groupRows t :=
      Multiset.filterMap_cons_some _ _ _ rfl
    rw [hg]
    have hkx : Row.keyEq x x = true := (Row.keyEq_iff_key_eq x x).mpr rfl
    rw [Multiset.filter_cons_of_pos _ (by simp only [Function.comp_apply, select_groupRow_key, hkx,
      ne_eq, Option.some.injEq, Bool.true_eq_false, not_false_eq_true]), hrest, Multiset.map_cons,
      Multiset.map_zero, select_groupRow_key, hkx]
    rfl

/-- The left join of the left rows of `Q` to `G` gives each left row its group row,
or `NULL`s. -/
private theorem evalPerLeftRow_rejoin [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a as : Schema D} (ρ : Valuation D (.rel a :: Γ))
    {Q : Multiset (Row D a × Option (Row D as))} (hQ : (Q.map fun w => Row.key w.1).Nodup) :
    evalPerLeftRow .left (Q.map Prod.fst) (fun _ => Outcomes.pure (groupRows Q))
        (fun x g => (evalE M (.row (Row.append x g) ρ)
          (aggregateOverDomain.rejoinCond (Γ := Γ))).map truthOf) =
      Outcomes.pure (Q.map fun w => Row.append w.1 (rejoinRow w.1 w.2)) := by
  rw [evalPerLeftRow_eq, evalBagMap_map, evalBagMap_congr fun w hw =>
    perLeftRow_rejoin M ρ hQ hw, evalBagMap_pure, Outcomes.map_pure]
  exact congrArg Outcomes.pure (Multiset.bind_singleton Q _)

/-! ## The projection -/

/-- `prependCols cs es` on a row `w` is `w`'s columns `cs` followed by `es`. -/
theorem evalEs_prependCols (M : Model D) {Γ : Ctx D} {s us : Schema D} (w : Row D s)
    (ρ : Valuation D Γ) (es : Exprs D (.row s :: Γ) us) : {ts : Schema D} → (cs : Cols s ts) →
    evalEs M (.row w ρ) (Exprs.prependCols cs es) =
      (evalEs M (.row w ρ) es).map (Row.append (w.select cs))
  | [], .nil => (Outcomes.map_id _).symm
  | _ :: _, .cons c cs => by
    simp only [Exprs.prependCols, evalEs, evalE, Valuation.lookup, evalEs_prependCols M w ρ es cs,
      Outcomes.both_pure_left, Outcomes.bind_pure_comp]
    rw [Outcomes.map_map]
    rfl

/-- `orEmpty flag cols` on a row `w` is the calls' values on no rows when `w` is
`NULL` at `flag`, and `w`'s columns `cols` otherwise. -/
theorem evalEs_orEmpty [LawfulDialect D] (M : Model D) {Γ : Ctx D} {s b : Schema D} (w : Row D s)
    (ρ : Valuation D Γ) (flag : Col s D.boolTy) : {as : Schema D} → (aggs : AggCalls D b as) →
    (cols : Cols s as) →
    evalEs M (.row w ρ) (aggs.orEmpty flag cols) =
      Outcomes.pure (if (w.get flag).isNone then aggs.onEmpty else w.select cols)
  | [], .nil, .nil => by split <;> rfl
  | _ :: _, .cons c cs, .cons col cols => by
    simp only [AggCalls.orEmpty, evalEs, evalE, Valuation.lookup, evalEs_orEmpty M w ρ flag cs cols,
      Outcomes.bind_pure, truthOf_ofBool, Outcomes.both_pure_right]
    cases h : (w.get flag).isNone <;>
      simp only [↓reduceIte, Outcomes.bind_pure, Option.some.injEq, Bool.false_eq_true] <;> rfl

/-- The output expressions of `aggregateOverDomain` on a left row `x` joined to
`rejoinRow x o`: `x` with the calls' values `o`, or their values on no rows. -/
private theorem evalEs_rejoinOut [LawfulDialect D] (M : Model D) {Γ : Ctx D} {a b as : Schema D}
    (ρ : Valuation D (.rel a :: Γ)) (aggs : AggCalls D b as) (x : Row D a) (o : Option (Row D as)) :
    evalEs M (.row (Row.append x (rejoinRow x o)) ρ)
        (Exprs.prependCols ((Cols.id a).map Col.inl)
          (aggs.orEmpty (Col.inr .here) ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c))))) =
      Outcomes.pure (Row.append x (o.getD aggs.onEmpty)) := by
  rw [evalEs_prependCols, evalEs_orEmpty, Outcomes.map_pure, Row.select_id_inl, Row.get_append_inr]
  cases o with
  | none =>
    simp only [rejoinRow, Row.get_nulls, Option.isNone_none, ↓reduceIte, Option.getD_none]
  | some av =>
    have hav : (Row.append x (HList.cons (some (D.ofBool true)) (Row.append x av))).select
        ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c))) = av := by
      rw [Row.select_map_eq av _ (fun c => Col.inr (Col.there (Col.inr c)))
        (fun c => by rw [Row.get_append_inr]; exact Row.get_append_inr x av c), Row.select_id]
    simp only [rejoinRow, groupRow, Row.get, hav, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, Option.getD_some]

/-! ## The law -/

private theorem map_nonempty {α β : Type} {o : Outcomes α} (f : α → β) (h : o.Nonempty) :
    (o.map f).Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, r, hr, rfl⟩

/-- What one left row `x` gives on both sides: the bag of `p` on `x`, then `x` with
the calls' values on it. -/
private def perRow [LawfulDialect D] (M : Model D) {Γ : Ctx D} {a b as : Schema D}
    (ρ : Valuation D Γ) (p : Plan D (.row a :: Γ) b) (aggs : AggCalls D b as) (x : Row D a) :
    Outcomes (Row D (a ++ as)) :=
  (eval M (.row x ρ) p).bind fun B => (evalAggCalls M.env aggs B).map (Row.append x)

/-- The body of `aggregateOverDomain`, with the left input bound to rows `xs` without
repeated keys, gives each left row its own evaluation (`perRow`), when `p` does not
diverge while `aggs` errors. -/
private theorem eval_aggregateBody [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a b as : Schema D} (ρ : Valuation D Γ) (p : Plan D (.row a :: Γ) b) (aggs : AggCalls D b as)
    (xs : List (Row D a))
    (hnd : ((xs : Bag D a).map Row.key).Nodup)
    (hcond : (∃ x, .diverge ∈ eval M (.row x ρ) p) → ∀ B, .err ∉ evalAggCalls M.env aggs B) :
    eval M (.rel xs ρ) (.project (.join .left (.relRef .here) (aggregateOverDomain.grouped p aggs)
        aggregateOverDomain.rejoinCond)
      (Exprs.prependCols ((Cols.id a).map Col.inl)
        (aggs.orEmpty (Col.inr .here) ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c)))))) =
      evalBagMap (xs : Bag D a) (perRow M ρ p aggs) := by
  let Dom : Bag D a := xs
  let f : Row D a → Outcomes (Row D a × Bag D b) := fun x => (eval M (.row x ρ) p).map (x, ·)
  let h : Row D a × Bag D b → Outcomes (Row D a × Option (Row D as)) := fun z =>
    if z.2.card = 0 then Outcomes.pure (z.1, none)
    else (evalAggCalls M.env aggs z.2).map fun av => (z.1, some av)
  have hf : ∀ x, (f x).Nonempty := fun x => map_nonempty _ (eval_nonempty M _ p)
  have hh : ∀ z, (h z).Nonempty := fun z => by
    simp only [h]
    split
    · exact ⟨_, rfl⟩
    · exact map_nonempty _ (evalAggCalls_nonempty M.env aggs z.2)
  -- The dependent join of the bound rows with `p`.
  have hJ : eval M (.rel xs ρ) (.depJoin .inner (.relRef .here)
      (p.rename ((Ren.weaken Γ (.rel a)).lift (.row a))) .trueLit) =
      (evalBagMap Dom f).map pairRows := by
    simp only [eval, Valuation.lookupRel, Outcomes.bind_pure, Expr.trueLit, evalE,
      Outcomes.map_pure, truthOf_ofBool]
    rw [evalPerLeftRow_inner_trueCond, show (pairRows : Multiset (Row D a × Bag D b) → _) =
        Multiset.join ∘ Multiset.map (fun z : Row D a × Bag D b => z.2.map (Row.append z.1)) from rfl,
      ← Outcomes.map_map, map_evalBagMap]
    congr 1
    refine evalBagMap_congr fun x _ => ?_
    rw [eval_rename M (RenAgrees.lift_row ⟨fun _ => rfl, fun _ => rfl⟩ x) p]
    simp only [f, Outcomes.map_map]
    rfl
  -- `G`: the groups, each with its `TRUE` flag.
  have hG : eval M (.rel xs ρ) (aggregateOverDomain.grouped p aggs) =
      (evalBagMap Dom f).bind fun P => (evalBagMap P h).map groupRows := by
    simp only [aggregateOverDomain.grouped]
    rw [eval, eval, hJ, Outcomes.bind_map, Outcomes.bind_assoc]
    refine Outcomes.bind_congr_mem fun P hP => ?_
    have hPfst : P.map Prod.fst = Dom :=
      (map_of_ok_mem_evalBagMap (k := id) (fun x w hw => by
        obtain ⟨B, -, rfl⟩ := Outcomes.ok_mem_map.mp hw; rfl) hP).trans (Multiset.map_id _)
    have hPnd : (P.map fun z => Row.key z.1).Nodup := by
      have hm : (P.map fun z => Row.key z.1) = (P.map Prod.fst).map Row.key := by
        rw [Multiset.map_map]; rfl
      rw [hm, hPfst]; exact hnd
    rw [evalGroupKeys_pairRows M.env aggs hPnd, Outcomes.bind_map]
    simp only [evalEs, Expr.trueLit, evalE, evalEs_ofCols, Row.select_id, Outcomes.both_pure_left,
      Outcomes.map_pure, evalBagMap_pure, Outcomes.bind_pure_comp]
    refine Outcomes.map_congr_mem fun Q _ => ?_
    simp only [groupRows, Multiset.map_filterMap, Option.map_map]
    rfl
  rw [eval, show eval M (.rel xs ρ) (.join .left (.relRef .here) (aggregateOverDomain.grouped p aggs)
      aggregateOverDomain.rejoinCond) = _ from eval_join_toJoin M (.rel xs ρ) .left _ _ _,
    show eval M (.rel xs ρ) (.relRef (s := a) .here) = Outcomes.pure Dom from rfl,
    Outcomes.both_pure_left, hG]
  simp only [Outcomes.bind_assoc, Outcomes.bind_map]
  let final : Row D a × Option (Row D as) → Row D (a ++ as) := fun w =>
    Row.append w.1 (w.2.getD aggs.onEmpty)
  -- Each left row meets its own group row, or none, and reads the calls' values.
  refine (Outcomes.bind_congr_mem (f₂ := fun P => (evalBagMap P h).map (Multiset.map final))
    fun P hP => ?_).trans ?_
  · have hPfst : P.map Prod.fst = Dom :=
      (map_of_ok_mem_evalBagMap (k := id) (fun x w hw => by
        obtain ⟨B, -, rfl⟩ := Outcomes.ok_mem_map.mp hw; rfl) hP).trans (Multiset.map_id _)
    rw [← Outcomes.bind_pure_comp]
    refine Outcomes.bind_congr_mem fun Q hQ => ?_
    have hQfst : Q.map Prod.fst = Dom := by
      refine (map_of_ok_mem_evalBagMap (fun z w hw => ?_) hQ).trans hPfst
      simp only [h] at hw
      split at hw
      · rw [Outcomes.ok_mem_pure.mp hw]
      · obtain ⟨av, -, rfl⟩ := Outcomes.ok_mem_map.mp hw; rfl
    have hQnd : (Q.map fun w => Row.key w.1).Nodup := by
      have hm : (Q.map fun w => Row.key w.1) = (Q.map Prod.fst).map Row.key := by
        rw [Multiset.map_map]; rfl
      rw [hm, hQfst]; exact hnd
    rw [← hQfst, evalPerLeftRow_rejoin M (.rel xs ρ) hQnd, Outcomes.bind_pure, evalBagMap_map,
      evalBagMap_congr fun w _ => evalEs_rejoinOut M (.rel xs ρ) aggs w.1 w.2, evalBagMap_pure]
  -- One evaluation per left row: its bag of `p`, then the calls on it.
  · rw [← Outcomes.map_bind, evalBagMap_bind Dom hf hh (fun ⟨x, hx⟩ z => by
        simp only [h]
        split
        · exact Outcomes.error_not_mem_pure _
        · exact Outcomes.error_not_mem_map (hcond ⟨x, by
            obtain ⟨r, hr, hrm⟩ := hx; cases r <;> cases hrm; exact hr⟩ z.2))
      (fun _ z => by
        simp only [h]
        split
        · exact Outcomes.diverge_not_mem_pure _
        · exact Outcomes.diverge_not_mem_map (diverge_not_mem_evalAggCalls M.env aggs z.2)),
      map_evalBagMap]
    refine evalBagMap_congr fun x _ => ?_
    simp only [f, perRow, Outcomes.bind_map, Outcomes.map_bind]
    congr 1; funext B
    simp only [h]
    split
    · rename_i hB
      rw [Multiset.card_eq_zero.mp hB, evalAggCalls_zero, Outcomes.map_pure, Outcomes.map_pure]
      rfl
    · rw [Outcomes.map_map]
      rfl

/-- An `inner` dependent join of `l` with a scalar aggregate `γ[; aggs](p)` on `TRUE`
equals `aggregateOverDomain l p aggs`: `l` bound by `letRel` as `L`, the aggregate of
`L ⋈dep[TRUE] p` grouped by `L`'s columns with a `TRUE` flag, left-joined back to `L`
on grouping equality of the left row with the group key, and projected to the
left row and each call's value, or its value on no rows (`Dialect.aggOnEmpty`)
where the flag is `NULL`. Needs `l` unique on all its columns under `C`, by
grouping key (a left row with a duplicate would share its group, and be counted
twice in it); no two left rows then share a group, so no `keyIsId` is needed. -/
theorem depJoin_aggregate [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {a b as : Schema D} (l : Plan D Γ a) (p : Plan D (.row a :: Γ) b) (aggs : AggCalls D b as)
    (hu : Plan.UniqueKeys C l (Cols.id a))
    (hcond : Plan.Terminates C p ∨ AggCalls.ErrorFree aggs) :
    Equiv C (.depJoin .inner l (.aggregate p .scalar aggs) .trueLit)
      (aggregateOverDomain l p aggs) := by
  intro M hM ρ
  have hcond' : (∃ x, .diverge ∈ eval M (.row x ρ) p) → ∀ B, .err ∉ evalAggCalls M.env aggs B := by
    rintro ⟨x, hx⟩ B
    rcases hcond with ht | hef
    · exact absurd hx (ht M hM (.row x ρ))
    · exact hef M.env B
  show ((eval M ρ l).bind fun bl => overLists bl fun xs => eval M (.rel xs ρ)
      (.project (.join .left (.relRef .here) (aggregateOverDomain.grouped p aggs)
        aggregateOverDomain.rejoinCond)
      (Exprs.prependCols ((Cols.id a).map Col.inl)
        (aggs.orEmpty (Col.inr .here) ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c))))))) =
    (eval M ρ l).bind fun bl => evalPerLeftRow .inner bl
      (fun x => eval M (.row x ρ) (.aggregate p .scalar aggs)) fun x y =>
        (evalE M (.row (Row.append x y) ρ) Expr.trueLit).map truthOf
  refine Outcomes.bind_congr_mem fun bl hbl => ?_
  have hnd : (bl.map Row.key).Nodup := by
    have h := hu M hM ρ bl hbl
    simpa only [Row.select_id] using h
  -- The rewrite: one evaluation per left row, whatever list presents the left bag.
  have hover : (overLists bl fun xs => eval M (.rel xs ρ)
      (.project (.join .left (.relRef .here) (aggregateOverDomain.grouped p aggs)
        aggregateOverDomain.rejoinCond)
      (Exprs.prependCols ((Cols.id a).map Col.inl)
        (aggs.orEmpty (Col.inr .here) ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c))))))) =
      overLists bl fun _ => evalBagMap bl (perRow M ρ p aggs) := by
    ext r
    simp only [overLists, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨xs, hxs, hr⟩ <;> refine ⟨xs, hxs, ?_⟩
    · rwa [eval_aggregateBody M ρ p aggs xs (hxs ▸ hnd) hcond', hxs] at hr
    · rwa [eval_aggregateBody M ρ p aggs xs (hxs ▸ hnd) hcond', hxs]
  rw [hover, overLists_eq bl fun _ => evalBagMap bl (perRow M ρ p aggs)]
  -- The original: the same evaluation per left row, each as a one-row bag.
  have hcond_true : (fun (x : Row D a) (y : Row D ([] ++ as)) =>
      (evalE M (.row (Row.append x y) ρ) (Expr.trueLit : Expr D _ D.boolTy)).map truthOf) =
      fun _ _ => Outcomes.pure (some true) := by
    funext x y
    simp only [Expr.trueLit, evalE, Outcomes.map_pure, truthOf_ofBool]
  have hx : ∀ x, (eval M (.row x ρ) (.aggregate p .scalar aggs)).map
      (Multiset.map (Row.append x)) = (perRow M ρ p aggs x).map fun r => ({r} : Multiset _) :=
    fun x => by
      simp only [eval, perRow, Outcomes.map_bind, Outcomes.map_map]
      rfl
  rw [hcond_true, evalPerLeftRow_inner_trueCond]
  simp only [hx]
  rw [← map_evalBagMap, Outcomes.map_map]
  refine ((Outcomes.map_congr_mem fun m _ => ?_).trans (Outcomes.map_id _)).symm
  exact (Multiset.bind_singleton m id).trans (Multiset.map_id m)

/-- `depJoinAggregate C` is sound: `Equiv` (`depJoin_aggregate`). -/
theorem depJoinAggregate_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinAggregate C p = some (q, g)) : Rel g C p q := by
  cases p with
  | depJoin k l r c =>
    cases k with
    | inner =>
      cases r with
      | aggregate p grp aggs =>
        cases grp with
        | scalar =>
          simp only [depJoinAggregate, depJoinAggregate.ofGroup] at h
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true] at hc
            obtain rfl := Expr.eq_lit_of_boolLit? (of_decide_eq_true hc.1.1)
            rcases Bool.or_eq_true_iff.mp hc.2 with ht | hef
            · exact depJoin_aggregate C l p aggs (Plan.uniqueKeys_sound hc.1.2)
                (Or.inl (Plan.terminates_sound ht))
            · exact depJoin_aggregate C l p aggs (Plan.uniqueKeys_sound hc.1.2)
                (Or.inr (AggCalls.errorFree_sound hef))
          · cases h
        | keys cols => simp only [depJoinAggregate, depJoinAggregate.ofGroup, reduceCtorEq] at h
      | _ => cases h
    | _ => cases h
  | _ => cases h

end Sqlemma

namespace Sqlemma
variable {D : Dialect}

/-- `depJoin_aggregate` on the kind of left input `depJoinDomain` builds: the distinct
rows of a one-column base table. -/
example [LawfulDialect D] (u : D.Ty) (t₂ : Table D) {as : Schema D}
    (aggs : AggCalls D t₂.schema as) :
    Equiv (Γ := []) []
      (.depJoin .inner (.distinct (.scan ⟨"t₁", [u]⟩)) (.aggregate (.scan t₂) .scalar aggs) .trueLit)
      (aggregateOverDomain (.distinct (.scan ⟨"t₁", [u]⟩)) (.scan t₂) aggs) :=
  depJoin_aggregate [] _ _ aggs (Plan.uniqueKeys_sound rfl) (Or.inl (Plan.terminates_sound rfl))

end Sqlemma
