module

public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Unique
public import Sqlemma.Core.Bag
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.OuterJoin

/-!
# Soundness of `atMostOneRow`, `uniqueKeys` and `funcDeps`

Proves that the computable analyses of `Analyses/Unique.lean` imply the semantic
properties of `Analyses/Property.lean` (`SPEC.md` §7):

* `Plan.atMostOneRow_sound`: `p.atMostOneRow C = true → Plan.AtMostOneRow C p`
* `Plan.uniqueKeys_sound`: `p.uniqueKeys C cols = true → Plan.UniqueKeys C p cols`
* `Plan.funcDeps_sound`: `p.funcDeps C lhs rhs = true → Plan.FuncDep C p lhs rhs`
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Column selection and grouping-key helpers -/

/-- If `cs` contains `d`, then for any rows `r₁ r₂` whose `cs`-projections are
key-equal, their values at `d` are key-equal. -/
theorem Row.get_map_gkey_eq_of_contains {s : Schema D} {r₁ r₂ : Row D s} :
    {ks : Schema D} → {cs : Cols s ks} → {t : D.Ty} → {d : Col s t} →
    cs.contains d = true →
    Row.key (r₁.select cs) = Row.key (r₂.select cs) →
    (r₁.get d).map (D.gkey t) = (r₂.get d).map (D.gkey t)
  | _, .nil, _, _, hc, _ => by cases hc
  | _, .cons c cs, _, d, hc, hkey => by
    simp only [Cols.contains, Bool.or_eq_true] at hc
    simp only [Row.select, Row.key, HList.cons.injEq] at hkey
    rcases hc with hsame | hrest
    · have hty := Col.ty_eq_of_sameAs c d hsame
      subst hty
      have heq := Col.eq_of_sameAs c d hsame
      subst heq
      exact hkey.1
    · exact Row.get_map_gkey_eq_of_contains hrest hkey.2

/-- If `cs₁ ⊆ cs₂`, then key-equality on `cs₂` implies key-equality on `cs₁`. -/
theorem Row.key_select_eq_of_subset {s : Schema D} {r₁ r₂ : Row D s} :
    {ks₁ ks₂ : Schema D} → {cs₁ : Cols s ks₁} → {cs₂ : Cols s ks₂} →
    cs₁.subset cs₂ = true →
    Row.key (r₁.select cs₂) = Row.key (r₂.select cs₂) →
    Row.key (r₁.select cs₁) = Row.key (r₂.select cs₁)
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons c cs₁, cs₂, hsub, hkey => by
    simp only [Cols.subset, Bool.and_eq_true] at hsub
    simp only [Row.select, Row.key, HList.cons.injEq]
    exact ⟨Row.get_map_gkey_eq_of_contains hsub.1 hkey,
      Row.key_select_eq_of_subset hsub.2 hkey⟩

/-- Key-equality of full rows implies key-equality on any column selection. -/
theorem Row.key_select_eq_of_key_eq {s : Schema D} {r₁ r₂ : Row D s}
    (hkey : Row.key r₁ = Row.key r₂) :
    {ks : Schema D} → (cs : Cols s ks) →
    Row.key (r₁.select cs) = Row.key (r₂.select cs)
  | _, .nil => rfl
  | _, .cons c cs => by
    simp only [Row.select, Row.key, HList.cons.injEq]
    exact ⟨Row.get_map_gkey_eq hkey c, Row.key_select_eq_of_key_eq hkey cs⟩

/-- Key-equality on `cols` of appended rows implies key-equality on `cols.filterLeft`. -/
theorem Row.key_select_filterLeft {a b : Schema D} {x₁ x₂ : Row D a} {y₁ y₂ : Row D b} :
    {ks : Schema D} → (cols : Cols (a ++ b) ks) →
    Row.key ((Row.append x₁ y₁).select cols) = Row.key ((Row.append x₂ y₂).select cols) →
    Row.key (x₁.select cols.filterLeft.2) = Row.key (x₂.select cols.filterLeft.2)
  | _, .nil, _ => rfl
  | _, .cons c cs, hkey => by
    simp only [Row.select, Row.key, HList.cons.injEq] at hkey
    simp only [Cols.filterLeft]
    cases hs : c.split with
    | inl ca =>
      simp only [Row.select, Row.key, HList.cons.injEq]
      have hc := Col.eq_inl_of_split c hs
      rw [← hc, Row.get_append_inl, Row.get_append_inl] at hkey
      exact ⟨hkey.1, Row.key_select_filterLeft cs hkey.2⟩
    | inr _ =>
      exact Row.key_select_filterLeft cs hkey.2

/-- Key-equality on `cols` of appended rows implies key-equality on `cols.filterRight`. -/
theorem Row.key_select_filterRight {a b : Schema D} {x₁ x₂ : Row D a} {y₁ y₂ : Row D b} :
    {ks : Schema D} → (cols : Cols (a ++ b) ks) →
    Row.key ((Row.append x₁ y₁).select cols) = Row.key ((Row.append x₂ y₂).select cols) →
    Row.key (y₁.select cols.filterRight.2) = Row.key (y₂.select cols.filterRight.2)
  | _, .nil, _ => rfl
  | _, .cons c cs, hkey => by
    simp only [Row.select, Row.key, HList.cons.injEq] at hkey
    simp only [Cols.filterRight]
    cases hs : c.split with
    | inl _ =>
      exact Row.key_select_filterRight cs hkey.2
    | inr cb =>
      simp only [Row.select, Row.key, HList.cons.injEq]
      have hc := Col.eq_inr_of_split c hs
      rw [← hc, Row.get_append_inr, Row.get_append_inr] at hkey
      exact ⟨hkey.1, Row.key_select_filterRight cs hkey.2⟩


/-! ## Multiset `Nodup` and cardinality helpers -/

/-- If `(b.map f).Nodup` and equality under `g` implies equality under `f`, then `(b.map g).Nodup`. -/
theorem multiset_nodup_map_of_imp {α β γ : Type} {b : Multiset α} {f : α → β} {g : α → γ}
    (hf : (b.map f).Nodup) (himp : ∀ x ∈ b, ∀ y ∈ b, g x = g y → f x = f y) :
    (b.map g).Nodup := by
  induction b using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at hf ⊢
    refine ⟨fun hmem => ?_, ih hf.2 fun x hx y hy =>
      himp x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy)⟩
    obtain ⟨y, hy, hgy⟩ := Multiset.mem_map.mp hmem
    have hfy := himp y (Multiset.mem_cons_of_mem hy) a (Multiset.mem_cons_self a s) hgy
    exact hf.1 (Multiset.mem_map.mpr ⟨y, hy, hfy⟩)

/-- A bag of cardinality at most `1` has `Nodup` under any map. -/
theorem multiset_nodup_map_of_card_le_one {α β : Type} {b : Multiset α} (f : α → β)
    (hcard : b.card ≤ 1) : (b.map f).Nodup := by
  induction b using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | @cons a s _ =>
    rw [Multiset.card_cons] at hcard
    have hs : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hs
    rw [Multiset.map_cons, Multiset.map_zero]
    exact Multiset.nodup_singleton (f a)

/-- A bag with `Nodup` under a constant map has cardinality at most `1`. -/
private theorem multiset_card_le_one_of_nodup_const {α β : Type} {b : Multiset α} (k : β)
    (hnd : (b.map fun _ => k).Nodup) : b.card ≤ 1 := by
  induction b using Multiset.induction_on with
  | empty => simp only [Multiset.card_zero, Nat.zero_le]
  | @cons a s _ =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at hnd
    have hs : s = 0 := by
      cases hs' : s using Multiset.induction_on with
      | empty => rfl
      | cons x t =>
        exfalso
        exact hnd.1 (Multiset.mem_map.mpr ⟨x, hs' ▸ Multiset.mem_cons_self x t, rfl⟩)
    subst hs
    rw [Multiset.card_cons, Multiset.card_zero]

/-- If `(b.map f).Nodup`, any two elements of `b` with equal `f`-values are equal. -/
theorem eq_of_nodup_map {α β : Type} {b : Multiset α} {f : α → β}
    (hnd : (b.map f).Nodup) {x y : α} (hx : x ∈ b) (hy : y ∈ b) (hxy : f x = f y) :
    x = y := by
  classical
  by_contra hne
  have hle : ({x, y} : Multiset α) ≤ b := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hzx : z = x
    · subst hzx
      have hc : Multiset.count z ({z, y} : Multiset α) = 1 := by
        simp [hne]
      rw [hc]
      exact Multiset.count_pos.mpr hx
    · by_cases hzy : z = y
      · subst hzy
        have hc : Multiset.count z ({x, z} : Multiset α) = 1 := by
          simp [hzx]
        rw [hc]
        exact Multiset.count_pos.mpr hy
      · have hc : Multiset.count z ({x, y} : Multiset α) = 0 := by
          simp [hzx, hzy]
        rw [hc]
        exact Nat.zero_le _
  have hnd2 := Multiset.nodup_of_le (Multiset.map_le_map hle) hnd
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.nodup_cons, Multiset.mem_singleton] at hnd2
  exact hnd2.1 hxy

/-- If `(b.map (fun r => Row.key (r.select cols))).Nodup`, then `(b.map Row.key).Nodup`. -/
theorem nodup_map_key_of_nodup_select {s ks : Schema D} {b : Bag D s} {cols : Cols s ks}
    (h : (b.map fun r => Row.key (r.select cols)).Nodup) :
    (b.map Row.key).Nodup :=
  multiset_nodup_map_of_imp h fun _ _ _ _ hkey => Row.key_select_eq_of_key_eq hkey cols

/-- If `cols₁ ⊆ cols₂`, `Nodup` on `cols₁` implies `Nodup` on `cols₂`. -/
theorem nodup_select_of_subset {s ks₁ ks₂ : Schema D} {b : Bag D s}
    {cols₁ : Cols s ks₁} {cols₂ : Cols s ks₂} (hsub : cols₁.subset cols₂ = true)
    (h : (b.map fun r => Row.key (r.select cols₁)).Nodup) :
    (b.map fun r => Row.key (r.select cols₂)).Nodup :=
  multiset_nodup_map_of_imp h fun _ _ _ _ hkey => Row.key_select_eq_of_subset hsub hkey

/-- `Plan.isEmptyValues` implies every evaluated bag is empty. -/
private theorem eval_of_isEmptyValues {Γ : Ctx D} {s : Schema D} {p : Plan D Γ s}
    (h : p.isEmptyValues = true) (M : Model D) (ρ : Valuation D Γ) (b : Bag D s)
    (hb : .ok b ∈ eval M ρ p) : b = 0 := by
  cases p with
  | values rs =>
    cases rs with
    | nil => cases Outcomes.ok_mem_pure.mp hb; rfl
    | cons _ _ => cases h
  | _ => cases h

/-- `evalBagFilter` produces a sub-bag of its input. -/
private theorem le_of_ok_mem_evalBagFilter {α : Type} {b b' : Multiset α}
    {p : α → Outcomes (Option Bool)} (h : .ok b' ∈ evalBagFilter b p) : b' ≤ b := by
  obtain ⟨_, hadd, _⟩ := ok_mem_evalBagFilter_iff.mp h
  exact hadd ▸ Multiset.le_add_right b' _

/-- Every row of `b` satisfies `Row.allNotNull (r.select cols) = true` if every
column of `cols` is non-`NULL` in `r`. -/
private theorem allNotNull_of_allP {s : Schema D} (r : Row D s)
    {nn : {t : D.Ty} → Col s t → Bool} (hnn : ∀ {t : D.Ty} (c : Col s t), nn c = true → r.get c ≠ none) :
    {ks : Schema D} → (cols : Cols s ks) → cols.allP nn = true →
    Row.allNotNull (r.select cols) = true
  | _, .nil, _ => rfl
  | _, .cons c cs, hall => by
    simp only [Cols.allP, Bool.and_eq_true] at hall
    simp only [Row.select, Row.allNotNull, Bool.and_eq_true]
    exact ⟨Option.isSome_iff_ne_none.mpr (hnn c hall.1), allNotNull_of_allP r hnn cs hall.2⟩

/-- Soundness of `Constraint.tableHasUnique` under `M ⊨ C`. -/
theorem tableHasUnique_sound {C : List (Constraint D)} {M : Model D} (hM : M ⊨ C)
    (t : Table D) {ks : Schema D} (cols : Cols t.schema ks)
    (h : Constraint.tableHasUnique C t cols = true) :
    ((M.db.rows t : Bag D t.schema).map fun r => Row.key (r.select cols)).Nodup := by
  simp only [Constraint.tableHasUnique, List.any_eq_true] at h
  obtain ⟨c, hc, hmatch⟩ := h
  have hholds := hM c hc
  cases c with
  | primaryKey t' pkCols =>
    simp only at hmatch
    split at hmatch
    · rename_i heq
      cases heq
      exact nodup_select_of_subset hmatch hholds.2
    · cases hmatch
  | unique t' uCols nullsNotDistinct =>
    simp only at hmatch
    split at hmatch
    · rename_i heq
      cases heq
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hmatch
      cases nullsNotDistinct with
      | true =>
        simp only [Constraint.Holds, ↓reduceIte] at hholds
        exact nodup_select_of_subset hmatch.1 hholds
      | false =>
        simp only [Constraint.Holds, Bool.false_eq_true, ↓reduceIte] at hholds
        have hall : uCols.allP (Constraint.tableColNotNull C t) = true := by
          rcases hmatch.2 with hfalse | hall
          · cases hfalse
          · exact hall
        have hflt : (M.db.rows t : Bag D t.schema).filter (fun r => Row.allNotNull (r.select uCols)) =
            (M.db.rows t : Bag D t.schema) :=
          Multiset.filter_eq_self.mpr fun r hr =>
            allNotNull_of_allP r (fun c hc => tableColNotNull_sound hM t c hc r hr) uCols hall
        rw [hflt] at hholds
        exact nodup_select_of_subset hmatch.1 hholds
    · cases hmatch
  | notNull _ _ => cases hmatch
  | foreignKey _ _ _ _ => cases hmatch

/-- `sliceRows` has length at most `min fetch.getD xs.length xs.length`. -/
private theorem sliceRows_length_le {α : Type} (offset : Nat) (fetch : Option Nat) (xs : List α) :
    (sliceRows offset fetch xs).length ≤ xs.length ∧
    ∀ n, fetch = some n → (sliceRows offset fetch xs).length ≤ n := by
  cases fetch with
  | none =>
    simp only [sliceRows, List.length_drop, reduceCtorEq, false_implies, implies_true, and_true]
    omega
  | some n =>
    simp only [sliceRows, List.length_take, List.length_drop, Option.some.injEq]
    refine ⟨by omega, fun m hm => by subst hm; omega⟩

/-- `sliceRows` is a sub-bag of `xs`. -/
private theorem sliceRows_le {α : Type} (offset : Nat) (fetch : Option Nat) (xs : List α) :
    (sliceRows offset fetch xs : Multiset α) ≤ (xs : Multiset α) := by
  have hsub : (sliceRows offset fetch xs).Sublist xs := by
    cases fetch with
    | none => exact List.drop_sublist offset xs
    | some n => exact (List.take_sublist n _).trans (List.drop_sublist offset xs)
  exact Multiset.coe_le.mpr hsub.subperm

/-- Card bound for `IsDistinctRep`: a representative has at most as many rows as the input. -/
private theorem card_le_of_isDistinctRep {s : Schema D} {b out : Bag D s}
    (h : IsDistinctRep b out) : out.card ≤ b.card := by
  have hnd : out.Nodup := Multiset.Nodup.of_map Row.key h.2.1
  have hle : out ≤ b := (Multiset.le_iff_subset hnd).mpr h.1
  exact Multiset.card_le_card hle

/-- Card bound for `IsIntersectRep`: output has at most `min bl.card br.card` rows. -/
private theorem card_le_of_isIntersectRep {s : Schema D} {all : Bool} {bl br out : Bag D s}
    (h : IsIntersectRep all bl br out) : out.card ≤ bl.card ∧ out.card ≤ br.card := by
  have hleL : out.map Row.key ≤ bl.map Row.key := by
    rw [Multiset.le_iff_count]
    intro k
    rw [h.2 k]
    cases all with
    | true => simp only [↓reduceIte, Nat.min_le_left]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hp; exact hp.1
      · exact Nat.zero_le _
  have hleR : out.map Row.key ≤ br.map Row.key := by
    rw [Multiset.le_iff_count]
    intro k
    rw [h.2 k]
    cases all with
    | true => simp only [↓reduceIte, Nat.min_le_right]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hp; exact hp.2
      · exact Nat.zero_le _
  exact ⟨by simpa only [Multiset.card_map] using Multiset.card_le_card hleL,
    by simpa only [Multiset.card_map] using Multiset.card_le_card hleR⟩

/-- Card bound for `IsExceptRep`: output has at most `bl.card` rows. -/
private theorem card_le_of_isExceptRep {s : Schema D} {all : Bool} {bl br out : Bag D s}
    (h : IsExceptRep all bl br out) : out.card ≤ bl.card := by
  have hleL : out.map Row.key ≤ bl.map Row.key := by
    rw [Multiset.le_iff_count]
    intro k
    rw [h.2 k]
    cases all with
    | true => simp only [↓reduceIte, Nat.sub_le]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hp; exact hp.1
      · exact Nat.zero_le _
  simpa only [Multiset.card_map] using Multiset.card_le_card hleL

/-- Length of `outerJoinRows false ls rs grid` when `ls.length ≤ 1` and `rs.length ≤ 1`. -/
private theorem outerJoinRows_left_length_le_one {a b : Schema D}
    {ls : List (Row D a)} {rs : List (Row D b)} {grid : List (List Bool)}
    (hlen : grid.length = ls.length) (hl : ls.length ≤ 1) (hr : rs.length ≤ 1) :
    (outerJoinRows false ls rs grid).length ≤ 1 := by
  cases ls with
  | nil =>
    simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.zip_nil_left,
      List.flatMap_nil, List.filterMap_nil, List.append_nil, List.length_nil, Nat.zero_le]
  | cons x ls' =>
    simp only [List.length_cons] at hl
    cases ls' with
    | cons _ _ => simp only [List.length_cons] at hl; omega
    | nil =>
      cases grid with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons row grid' =>
        simp only [List.length_cons] at hlen
        cases grid' with
        | cons _ _ => simp only [List.length_cons] at hlen; omega
        | nil =>
          simp only [outerJoinRows, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil,
            Bool.false_eq_true, ↓reduceIte]
          cases hany : row.any id with
          | true =>
            simp only [↓reduceIte, List.append_nil]
            have hfm : ((rs.zip row).filterMap fun (y, m) =>
                if m then some (Row.append x y) else none).length ≤ (rs.zip row).length :=
              List.length_filterMap_le _ _
            have hzip : (rs.zip row).length ≤ rs.length := by
              simp only [List.length_zip, Nat.min_le_left]
            exact Nat.le_trans hfm (Nat.le_trans hzip hr)
          | false =>
            have hno : ((rs.zip row).filterMap fun (y, m) =>
                if m then some (Row.append x y) else none) = [] := by
              rw [List.filterMap_eq_nil_iff]
              intro ⟨y, m⟩ hmem
              have hm : m ∈ row := (List.of_mem_zip hmem).2
              cases m with
              | false => rfl
              | true =>
                have : row.any id = true := List.any_eq_true.mpr ⟨true, hm, rfl⟩
                rw [this] at hany
                cases hany
            rw [hno]
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_singleton,
              Nat.le_refl]

/-- `joinRows` outputs at most one row for a left row when its kind does
(`DepKind.oneRowPerLeft`) or when there is at most one right row. -/
private theorem DepKind.joinRows_length_le_one {a b : Schema D} {k : DepKind} {x : Row D a}
    {ms : List (Row D b × Option Bool)} {out : List (Row D (k.toJoin.out D a b))}
    (hj : k.joinRows x ms = .ok out) (h : k.oneRowPerLeft = true ∨ ms.length ≤ 1) :
    out.length ≤ 1 := by
  have hflt := List.length_filter_le (fun m : Row D b × Option Bool => m.2 == some true) ms
  cases k with
  | inner =>
    rw [← Except.ok.inj hj, List.length_map]
    have := h.resolve_left nofun
    omega
  | left =>
    simp only [DepKind.joinRows] at hj
    generalize ms.filter (·.2 == some true) = A at hj hflt
    have := h.resolve_left nofun
    match A, hj with
    | [], hj => rw [← Except.ok.inj hj]; rfl
    | _ :: _, hj =>
      rw [← Except.ok.inj hj, List.length_map]
      omega
  | single =>
    simp only [DepKind.joinRows] at hj
    split at hj
    · rw [← Except.ok.inj hj]; rfl
    · rw [← Except.ok.inj hj]; rfl
    · cases hj
  | semi | anti | antiNA =>
    have hout := (Except.ok.inj hj).symm
    split at hout <;> subst hout <;> simp only [List.length_singleton, List.length_nil] <;> omega
  | mark | mark2 => rw [← Except.ok.inj hj]; rfl

/-! ## Soundness of `Plan.atMostOneRow` -/

/-- Soundness of `Plan.atMostOneRow`: if `p.atMostOneRow C = true`, then every bag
`p` returns under `M ⊨ C` has cardinality at most `1` (`SPEC.md` §7). -/
theorem Plan.atMostOneRow_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} :
    {s : Schema D} → {p : Plan D Γ s} → p.atMostOneRow C = true → Plan.AtMostOneRow C p
  | _, .scan t, h => fun M hM _ b hb => by
    cases Outcomes.ok_mem_pure.mp hb
    have hnd := tableHasUnique_sound hM t .nil h
    exact multiset_card_le_one_of_nodup_const (HList.nil : RowKey D []) hnd
  | _, .values .nil, _ => fun _ _ _ b hb => by
    cases Outcomes.ok_mem_pure.mp hb
    simp only [Multiset.card_zero, Nat.zero_le]
  | _, .values (.cons _ .nil), _ => fun _ _ _ b hb => by
    obtain ⟨_, b', _, hb', hcons⟩ := Outcomes.ok_mem_both.mp hb
    cases Outcomes.ok_mem_pure.mp hb'
    cases Outcomes.ok_mem_pure.mp hcons
    rw [Multiset.card_cons, Multiset.card_zero]
  | _, .values (.cons _ (.cons _ _)), h => by cases h
  | _, .filter p _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨b₀, hb₀, hflt⟩ := Outcomes.ok_mem_bind.mp hb
    exact Nat.le_trans (Multiset.card_le_card (le_of_ok_mem_evalBagFilter hflt))
      (Plan.atMostOneRow_sound h M hM ρ b₀ hb₀)
  | _, .project p _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨b₀, hb₀, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    rw [card_of_ok_mem_evalBagMap hmap]
    exact Plan.atMostOneRow_sound h M hM ρ b₀ hb₀
  | _, .distinct p, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    exact Nat.le_trans (card_le_of_isDistinctRep hrep)
      (Plan.atMostOneRow_sound h M hM ρ b₀ hb₀)
  | _, .join .inner l r _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, hflt⟩ := Outcomes.ok_mem_both.mp hb
    have hle := Multiset.card_le_card (le_of_ok_mem_evalBagFilter hflt)
    rw [Multiset.card_map] at hle
    have hprod : (bl.product br).card = bl.card * br.card := Multiset.card_product bl br
    rw [hprod] at hle
    have hl := Plan.atMostOneRow_sound h.1 M hM ρ bl hbl
    have hr := Plan.atMostOneRow_sound h.2 M hM ρ br hbr
    have hmul : bl.card * br.card ≤ 1 * 1 := Nat.mul_le_mul hl hr
    omega
  | _, .join .left l r _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, ls, rs, hls, hrs, hmap⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨grid, hgrid, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    have hlen := length_of_ok_mem_evalListMap hgrid
    have hl : ls.length ≤ 1 := by
      have := Plan.atMostOneRow_sound h.1 M hM ρ bl hbl
      rw [← hls, Multiset.coe_card] at this
      exact this
    have hr : rs.length ≤ 1 := by
      have := Plan.atMostOneRow_sound h.2 M hM ρ br hbr
      rw [← hrs, Multiset.coe_card] at this
      exact this
    simpa only [Multiset.coe_card] using outerJoinRows_left_length_le_one hlen hl hr
  | _, .join .full _ _ _, h => by cases h
  | _, .join .semi l _ _, h | _, .join .anti l _ _, h | _, .join .antiNA l _ _, h
  | _, .join .mark l _ _, h | _, .join .mark2 l _ _, h
  | _, .join .single l _ _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    refine card_le_one_of_ok_mem_evalPerLeftRow hb (Plan.atMostOneRow_sound h M hM ρ bl hbl)
      fun _ _ _ hmi => ?_
    obtain ⟨_, _, _, _, _, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hmi
    simpa only [Multiset.coe_card] using DepKind.joinRows_length_le_one hj (.inl rfl)
  | _, .depJoin k l r _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    refine card_le_one_of_ok_mem_evalPerLeftRow hb (Plan.atMostOneRow_sound h.1 M hM ρ bl hbl)
      fun x _ _ hmi => ?_
    obtain ⟨br, hbr, _, hlen, _, hj, rfl⟩ := exists_of_ok_mem_perLeftRow hmi
    refine (Multiset.coe_card _).trans_le (DepKind.joinRows_length_le_one hj ?_)
    exact h.2.imp id fun hr => hlen ▸ Plan.atMostOneRow_sound hr M hM (.row x ρ) br hbr
  | _, .letRel _ body, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.atMostOneRow_sound h M hM (.rel xs ρ) b hb
  | _, .letRec _ _ _ body, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.atMostOneRow_sound h M hM (.rel xs ρ) b hb
  | _, .relRef _, h => by cases h
  | _, .setOp .union all l r, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, hout⟩ := Outcomes.ok_mem_both.mp hb
    rcases h with ⟨hlEmpty, hr⟩ | ⟨hrEmpty, hl⟩
    · have hbl0 := eval_of_isEmptyValues hlEmpty M ρ bl hbl
      subst hbl0
      cases all with
      | true =>
        cases Outcomes.ok_mem_pure.mp hout
        rw [zero_add]
        exact Plan.atMostOneRow_sound hr M hM ρ br hbr
      | false =>
        obtain ⟨out, hrep, heq⟩ := hout
        cases heq
        rw [zero_add] at hrep
        exact Nat.le_trans (card_le_of_isDistinctRep hrep)
          (Plan.atMostOneRow_sound hr M hM ρ br hbr)
    · have hbr0 := eval_of_isEmptyValues hrEmpty M ρ br hbr
      subst hbr0
      cases all with
      | true =>
        cases Outcomes.ok_mem_pure.mp hout
        rw [add_zero]
        exact Plan.atMostOneRow_sound hl M hM ρ bl hbl
      | false =>
        obtain ⟨out, hrep, heq⟩ := hout
        cases heq
        rw [add_zero] at hrep
        exact Nat.le_trans (card_le_of_isDistinctRep hrep)
          (Plan.atMostOneRow_sound hl M hM ρ bl hbl)
  | _, .setOp .intersect _ l r, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.or_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    have hcard := card_le_of_isIntersectRep hrep
    rcases h with hl | hr
    · exact Nat.le_trans hcard.1 (Plan.atMostOneRow_sound hl M hM ρ bl hbl)
    · exact Nat.le_trans hcard.2 (Plan.atMostOneRow_sound hr M hM ρ br hbr)
  | _, .setOp .except _ l _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    obtain ⟨bl, _, hbl, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    exact Nat.le_trans (card_le_of_isExceptRep hrep)
      (Plan.atMostOneRow_sound h M hM ρ bl hbl)
  | _, .limit p _ fetch offset, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow, Bool.or_eq_true] at h
    obtain ⟨b₀, hb₀, xs, hxs, _, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    have hlen := sliceRows_length_le offset fetch xs
    rcases h with hfetch | hp
    · cases fetch with
      | none => cases hfetch
      | some n =>
        cases n with
        | zero =>
          have := hlen.2 0 rfl
          simp only [Multiset.coe_card]; omega
        | succ m =>
          cases m with
          | zero =>
            have := hlen.2 1 rfl
            simp only [Multiset.coe_card]; omega
          | succ _ => cases hfetch
    · have hb₀card := Plan.atMostOneRow_sound hp M hM ρ b₀ hb₀
      rw [← hxs, Multiset.coe_card] at hb₀card
      simp only [Multiset.coe_card]; omega
  | _, .aggregate _ .scalar _, _ => fun _ _ _ b hb => by
    simp only [eval] at hb
    obtain ⟨_, _, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨_, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    simp only [Multiset.card_singleton, Nat.le_refl]
  | _, .window p _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hwin⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨xs, hxs, hmap⟩ := hwin
    obtain ⟨wrows, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    have hcard : b₀.card ≤ 1 := Plan.atMostOneRow_sound h M hM ρ b₀ hb₀
    rw [← hxs, Multiset.coe_card] at hcard
    simp only [Multiset.coe_card, List.length_zipWith]
    omega
  | _, .opaquePlan _ _, h => by cases h
  | _, .aggregate p (.keys _) _, h => fun M hM ρ b hb => by
    simp only [Plan.atMostOneRow] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hgk⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨reps, hreps, hmap⟩ := Outcomes.ok_mem_bind.mp hgk
    obtain ⟨out, hrep, hout⟩ := hreps
    cases hout
    rw [card_of_ok_mem_evalBagMap hmap]
    have hrc := card_le_of_isDistinctRep hrep
    rw [Multiset.card_map] at hrc
    exact Nat.le_trans hrc (Plan.atMostOneRow_sound h M hM ρ b₀ hb₀)

/-! ## Soundness of `Plan.uniqueKeys` -/

/-- If `es.extractCols cols = some origs`, then any row `r'` evaluated from `es` on
input row `r` satisfies `r'.select cols = r.select origs`. -/
private theorem select_of_extractCols (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s ts : Schema D} {es : Exprs D (.row s :: Γ) ts} {r : Row D s} {r' : Row D ts}
    (hrow : .ok r' ∈ evalEs M (.row r ρ) es) :
    {ks : Schema D} → (cols : Cols ts ks) → {origs : Cols s ks} →
    Exprs.extractCols es cols = some origs →
    r'.select cols = r.select origs
  | _, .nil, .nil, _ => rfl
  | _, .cons c cs, origs, h => by
    unfold Exprs.extractCols at h
    cases hget : es.get c with
    | var v =>
      rw [hget] at h
      cases v with
      | here orig =>
        cases hrest : Exprs.extractCols es cs with
        | none => rw [hrest] at h; cases h
        | some origs' =>
          rw [hrest] at h
          cases h
          have hev := evalEs_get M (.row r ρ) es c hrow
          rw [hget] at hev
          have hval : r'.get c = r.get orig := Outcomes.ok_mem_pure.mp hev
          simp only [Row.select, hval, select_of_extractCols M ρ hrow cs hrest]
      | there _ => cases h
    | lit _ | call _ _ | and _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _
      | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
      rw [hget] at h; cases h

/-- `evalBagMap` over `Exprs` whose `extractCols cols = some origs` maps `b` to a bag
whose `cols`-projected rows equal `b.map (·.select origs)`. -/
private theorem map_select_of_evalBagMap_extractCols (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s ts ks : Schema D} {es : Exprs D (.row s :: Γ) ts}
    {cols : Cols ts ks} {origs : Cols s ks} (hext : Exprs.extractCols es cols = some origs)
    {b : Bag D s} {b' : Bag D ts}
    (hmap : .ok b' ∈ evalBagMap b fun r => evalEs M (.row r ρ) es) :
    b'.map (fun r' => r'.select cols) = b.map (fun r => r.select origs) := by
  induction b using Quotient.inductionOn with
  | _ xs =>
    change .ok b' ∈ evalBagMap (xs : Bag D s) _ at hmap
    rw [evalBagMap_ofList] at hmap
    obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp hmap
    have hlist : ∀ {xs : List (Row D s)} {ys : List (Row D ts)},
        .ok ys ∈ evalListMap xs (fun r => evalEs M (.row r ρ) es) →
        ys.map (fun r' => r'.select cols) = xs.map (fun r => r.select origs) := by
      intro xs
      induction xs with
      | nil =>
        intro ys hys
        cases Outcomes.ok_mem_pure.mp hys
        rfl
      | cons x rest ih =>
        intro ys hys
        obtain ⟨y, ys', hy, hys', hcons⟩ := Outcomes.ok_mem_both.mp hys
        cases Outcomes.ok_mem_pure.mp hcons
        simp only [List.map_cons, select_of_extractCols M ρ hy cols hext, ih hys']
    change ((ys : Bag D ts).map _) = ((xs : Bag D s).map _)
    rw [Multiset.map_coe, Multiset.map_coe, hlist hys]

/-- Product of bags with unique left and right keys has unique combined keys. -/
private theorem nodup_product_append {a b ks : Schema D} {bl : Bag D a} {br : Bag D b}
    (cols : Cols (a ++ b) ks)
    (hl : (bl.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup)
    (hr : (br.map fun y => Row.key (y.select cols.filterRight.2)).Nodup) :
    (((bl.product br).map fun p => Row.append p.1 p.2).map
      fun r => Row.key (r.select cols)).Nodup := by
  rw [Multiset.map_map]
  induction bl using Multiset.induction_on with
  | empty =>
    have h0 : (0 : Bag D a).product br = 0 := by simp [Multiset.product]
    rw [h0, Multiset.map_zero]
    exact Multiset.nodup_zero
  | @cons x xs ih =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at hl
    have hcons : (x ::ₘ xs).product br = br.map (Prod.mk x) + xs.product br := by
      simp [Multiset.product]
    rw [hcons, Multiset.map_add, Multiset.nodup_add]
    refine ⟨?_, ih hl.2, ?_⟩
    · rw [Multiset.map_map]
      exact multiset_nodup_map_of_imp hr fun y₁ _ y₂ _ hkey =>
        Row.key_select_filterRight cols hkey
    · rw [Multiset.disjoint_left]
      intro k hk₁ hk₂
      obtain ⟨p₁, hp₁, rfl⟩ := Multiset.mem_map.mp hk₁
      obtain ⟨y₁, _, rfl⟩ := Multiset.mem_map.mp hp₁
      obtain ⟨⟨x₂, y₂⟩, hp₂, hkey⟩ := Multiset.mem_map.mp hk₂
      have hx₂ : x₂ ∈ xs := (Multiset.mem_product.mp hp₂).1
      have hkx := Row.key_select_filterLeft cols hkey
      exact hl.1 (Multiset.mem_map.mpr ⟨x₂, hx₂, hkx⟩)

/-- `outerJoinRows false ls rs grid` has `Nodup` projected keys on `cols` whenever
`ls` has `Nodup` on `cols.filterLeft` and `rs` has `Nodup` on `cols.filterRight`. -/
private theorem nodup_outerJoinRows_left {a b ks : Schema D} (cols : Cols (a ++ b) ks)
    {rs : List (Row D b)}
    (hr : ((rs : Bag D b).map fun y => Row.key (y.select cols.filterRight.2)).Nodup) :
    ∀ {ls : List (Row D a)} {grid : List (List Bool)},
      grid.length = ls.length →
      ((ls : Bag D a).map fun x => Row.key (x.select cols.filterLeft.2)).Nodup →
      (((outerJoinRows false ls rs grid : Bag D (a ++ b)).map
        fun r => Row.key (r.select cols))).Nodup
  | [], [], _, _ => by
    simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.zip_nil_left,
      List.flatMap_nil, List.filterMap_nil, List.append_nil, Multiset.coe_nil,
      Multiset.map_zero, Multiset.nodup_zero]
  | x :: xs, row :: grid, hlen, hl => by
    have hlen' : grid.length = xs.length := Nat.succ.inj hlen
    have hcons : ((x :: xs : List (Row D a)) : Bag D a) = x ::ₘ (xs : Bag D a) := rfl
    rw [hcons, Multiset.map_cons, Multiset.nodup_cons] at hl
    have ih := nodup_outerJoinRows_left cols hr hlen' hl.2
    let xMatches : List (Row D (a ++ b)) :=
      (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none
    let xsMatches : List (Row D (a ++ b)) :=
      (xs.zip grid).flatMap fun (x', row') =>
        (rs.zip row').filterMap fun (y, m) => if m then some (Row.append x' y) else none
    let xsPads : List (Row D (a ++ b)) :=
      (xs.zip grid).filterMap fun (x', row') =>
        if row'.any id then none else some (Row.append x' (Row.nulls b))
    have hsplit : (outerJoinRows false (x :: xs) rs (row :: grid) : Bag D (a ++ b)) =
        ((xMatches : Bag D (a ++ b)) +
          (if row.any id then 0 else {Row.append x (Row.nulls b)})) +
        (outerJoinRows false xs rs grid : Bag D (a ++ b)) := by
      have hout_xs : (outerJoinRows false xs rs grid : Bag D (a ++ b)) =
          (xsMatches : Bag D (a ++ b)) + (xsPads : Bag D (a ++ b)) := by
        simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          Multiset.coe_add, xsMatches, xsPads]
      have hout_x : (outerJoinRows false (x :: xs) rs (row :: grid) : Bag D (a ++ b)) =
          ((xMatches : Bag D (a ++ b)) + (xsMatches : Bag D (a ++ b))) +
          ((if row.any id then (0 : Bag D (a ++ b)) else {Row.append x (Row.nulls b)}) +
            (xsPads : Bag D (a ++ b))) := by
        cases hany : row.any id with
        | true =>
          simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
            List.flatMap_cons, List.filterMap_cons, hany, List.append_nil, zero_add,
            Multiset.coe_add, xMatches, xsMatches, xsPads]
        | false =>
          simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons,
            List.flatMap_cons, List.filterMap_cons, hany, List.append_nil,
            Multiset.coe_add, xMatches, xsMatches, xsPads]
          congr 1
      rw [hout_x, hout_xs]
      ac_rfl
    rw [hsplit, Multiset.map_add, Multiset.nodup_add]
    refine ⟨?_, ih, ?_⟩
    · cases hany : row.any id with
      | true =>
        simp only [↓reduceIte, add_zero]
        have hsub : ((rs.zip row).filterMap fun (y, m) => if m then some y else none).Sublist rs := by
          clear ih hl hr hlen hlen' hsplit hany xMatches xsMatches xsPads
          induction rs generalizing row with
          | nil => simp only [List.zip_nil_left, List.filterMap_nil, List.Sublist.slnil]
          | cons y ys ihy =>
            cases row with
            | nil => simp only [List.zip_nil_right, List.filterMap_nil, List.nil_sublist]
            | cons m ms =>
              simp only [List.zip_cons_cons, List.filterMap_cons]
              cases m with
              | true => exact List.Sublist.cons_cons y (ihy ms)
              | false => exact List.Sublist.cons y (ihy ms)
        have hmapEq : xMatches =
            ((rs.zip row).filterMap fun (y, m) => if m then some y else none).map (Row.append x) := by
          clear ih hl hr hlen hlen' hsplit hany hsub xsMatches xsPads
          dsimp only [xMatches]
          induction rs generalizing row with
          | nil => rfl
          | cons y ys ihy =>
            cases row with
            | nil => rfl
            | cons m ms =>
              simp only [List.zip_cons_cons, List.filterMap_cons]
              cases m with
              | true => simp only [↓reduceIte, List.map_cons, ihy ms]
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ihy ms]
        rw [hmapEq]
        have hndSub : (((((rs.zip row).filterMap fun (y, m) => if m then some y else none) : Bag D b)).map
            fun y => Row.key (y.select cols.filterRight.2)).Nodup :=
          Multiset.nodup_of_le (Multiset.map_le_map (Multiset.coe_le.mpr hsub.subperm)) hr
        have hcoeMap : ((((rs.zip row).filterMap fun (y, m) => if m then some y else none).map
            (Row.append x) : Bag D (a ++ b)).map fun r => Row.key (r.select cols)) =
            ((((rs.zip row).filterMap fun (y, m) => if m then some y else none) : Bag D b).map
              fun y => Row.key ((Row.append x y).select cols)) := by
          rw [← Multiset.map_coe, Multiset.map_map]
          rfl
        rw [hcoeMap]
        exact multiset_nodup_map_of_imp hndSub fun y₁ _ y₂ _ hkey =>
          Row.key_select_filterRight cols hkey
      | false =>
        have hno : xMatches = [] := by
          dsimp only [xMatches]
          rw [List.filterMap_eq_nil_iff]
          intro ⟨y, m⟩ hmem
          have hm : m ∈ row := (List.of_mem_zip hmem).2
          cases m with
          | false => rfl
          | true =>
            have : row.any id = true := List.any_eq_true.mpr ⟨true, hm, rfl⟩
            rw [this] at hany
            cases hany
        rw [hno]
        simp only [Bool.false_eq_true, ↓reduceIte, Multiset.coe_nil, zero_add,
          Multiset.map_singleton, Multiset.nodup_singleton]
    · rw [Multiset.disjoint_left]
      intro k hk₁ hk₂
      obtain ⟨r₁, hr₁, rfl⟩ := Multiset.mem_map.mp hk₁
      obtain ⟨r₂, hr₂, hkey⟩ := Multiset.mem_map.mp hk₂
      have hr₁_left : ∃ y₁ : Row D b, r₁ = Row.append x y₁ := by
        rcases Multiset.mem_add.mp hr₁ with hmatch | hpad
        · have hm := Multiset.mem_coe.mp hmatch
          dsimp only [xMatches] at hm
          rw [List.mem_filterMap] at hm
          obtain ⟨⟨y, m⟩, _, hsome⟩ := hm
          cases m with
          | true => simp only [↓reduceIte, Option.some.injEq] at hsome; exact ⟨y, hsome.symm⟩
          | false => simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hsome
        · cases hany : row.any id with
          | true =>
            rw [hany] at hpad
            simp only [↓reduceIte, Multiset.notMem_zero] at hpad
          | false =>
            rw [hany] at hpad
            simp only [Bool.false_eq_true, ↓reduceIte, Multiset.mem_singleton] at hpad
            exact ⟨Row.nulls b, hpad⟩
      obtain ⟨x₂, hx₂, hr₂_left⟩ := mem_outerJoinRows_left (Multiset.mem_coe.mp hr₂)
      obtain ⟨y₁, rfl⟩ := hr₁_left
      have hkx : Row.key (x₂.select cols.filterLeft.2) = Row.key (x.select cols.filterLeft.2) := by
        rcases hr₂_left with ⟨y₂, _, rfl⟩ | rfl
        · exact Row.key_select_filterLeft cols hkey
        · exact Row.key_select_filterLeft cols hkey
      exact hl.1 (Multiset.mem_map.mpr ⟨x₂, Multiset.mem_coe.mpr hx₂, hkx⟩)

/-- If `IsIntersectRep all bl br out` and `(bl.map (fun r => Row.key (r.select cols))).Nodup`,
then `(out.map (fun r => Row.key (r.select cols))).Nodup`. -/
private theorem nodup_select_of_isIntersectRep_left {s ks : Schema D} {all : Bool}
    {bl br out : Bag D s} {cols : Cols s ks}
    (hrep : IsIntersectRep all bl br out)
    (hbl : (bl.map fun r => Row.key (r.select cols)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup := by
  have hblKey : (bl.map Row.key).Nodup := nodup_map_key_of_nodup_select hbl
  have houtKey : (out.map Row.key).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro k
    rw [hrep.2 k]
    have hcnt := Multiset.nodup_iff_count_le_one.mp hblKey k
    cases all with
    | true => simp only [↓reduceIte]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
  refine multiset_nodup_map_of_imp houtKey fun r₁ hr₁ r₂ hr₂ hsel => ?_
  have hmem : ∀ r ∈ out, ∃ x ∈ bl, Row.key x = Row.key r := fun r hr => by
    have hcnt : 0 < (out.map Row.key).count (Row.key r) :=
      Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
    rw [hrep.2 (Row.key r)] at hcnt
    have hpos : 0 < (bl.map Row.key).count (Row.key r) := by
      cases all with
      | true => simp only [↓reduceIte] at hcnt; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
        split at hcnt
        · rename_i hp; exact hp.1
        · omega
    exact Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
  obtain ⟨x₁, hx₁, hkx₁⟩ := hmem r₁ hr₁
  obtain ⟨x₂, hx₂, hkx₂⟩ := hmem r₂ hr₂
  have hxEq : x₁ = x₂ := eq_of_nodup_map hbl hx₁ hx₂ (by
    rw [Row.key_select_eq_of_key_eq hkx₁ cols, hsel, ← Row.key_select_eq_of_key_eq hkx₂ cols])
  subst hxEq
  rw [← hkx₁, hkx₂]

/-- Symmetric version of `nodup_select_of_isIntersectRep_left` for the right input. -/
private theorem nodup_select_of_isIntersectRep_right {s ks : Schema D} {all : Bool}
    {bl br out : Bag D s} {cols : Cols s ks}
    (hrep : IsIntersectRep all bl br out)
    (hbr : (br.map fun r => Row.key (r.select cols)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup := by
  refine nodup_select_of_isIntersectRep_left (all := all) (bl := br) (br := bl) ?_ hbr
  refine ⟨by rw [add_comm]; exact hrep.1, fun k => ?_⟩
  rw [hrep.2 k]
  cases all with
  | true => simp only [↓reduceIte, Nat.min_comm]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (bl.map Row.key).count k > 0 <;> by_cases h2 : (br.map Row.key).count k > 0 <;>
      simp [h1, h2]

/-- If `IsExceptRep all bl br out` and `(bl.map (fun r => Row.key (r.select cols))).Nodup`,
then `(out.map (fun r => Row.key (r.select cols))).Nodup`. -/
private theorem nodup_select_of_isExceptRep {s ks : Schema D} {all : Bool}
    {bl br out : Bag D s} {cols : Cols s ks}
    (hrep : IsExceptRep all bl br out)
    (hbl : (bl.map fun r => Row.key (r.select cols)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup := by
  have hblKey : (bl.map Row.key).Nodup := nodup_map_key_of_nodup_select hbl
  have houtKey : (out.map Row.key).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro k
    rw [hrep.2 k]
    have hcnt := Multiset.nodup_iff_count_le_one.mp hblKey k
    cases all with
    | true => simp only [↓reduceIte]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
  refine multiset_nodup_map_of_imp houtKey fun r₁ hr₁ r₂ hr₂ hsel => ?_
  have heq := eq_of_nodup_map hbl (Multiset.mem_of_le hrep.1 hr₁) (Multiset.mem_of_le hrep.1 hr₂) hsel
  rw [heq]

/-- `Nodup` on `Row.key` for any `DISTINCT` (`all = false`) `IsIntersectRep`. -/
private theorem nodup_key_of_isIntersectRep_distinct {s : Schema D} {bl br out : Bag D s}
    (hrep : IsIntersectRep false bl br out) : (out.map Row.key).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro k
  rw [hrep.2 k]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- `Nodup` on `Row.key` for any `DISTINCT` (`all = false`) `IsExceptRep`. -/
private theorem nodup_key_of_isExceptRep_distinct {s : Schema D} {bl br out : Bag D s}
    (hrep : IsExceptRep false bl br out) : (out.map Row.key).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro k
  rw [hrep.2 k]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- For `aggregate p (.keys gcols) aggs`, the output rows have `Nodup` on the grouping-key
columns `(Cols.id gks).map Col.inl`. -/
private theorem nodup_evalBagMap_agg_keys {gks as : Schema D}
    {reps : Bag D gks} {b : Bag D (gks ++ as)}
    {f : Row D gks → Outcomes (Row D as)}
    (hreps : (reps.map Row.key).Nodup)
    (hmap : .ok b ∈ evalBagMap reps fun kv => (f kv).map (Row.append kv)) :
    (b.map fun r => Row.key (r.select ((Cols.id gks).map Col.inl))).Nodup := by
  have hproj : b.map (fun r => r.select ((Cols.id gks).map Col.inl)) = reps := by
    clear hreps
    induction reps using Quotient.inductionOn with
    | _ xs =>
      change .ok b ∈ evalBagMap (xs : Bag D gks) _ at hmap
      rw [evalBagMap_ofList] at hmap
      obtain ⟨ys, hys, rfl⟩ := Outcomes.ok_mem_map.mp hmap
      have hlist : ∀ {xs : List (Row D gks)} {ys : List (Row D (gks ++ as))},
          .ok ys ∈ evalListMap xs (fun kv => (f kv).map (Row.append kv)) →
          ys.map (fun r => r.select ((Cols.id gks).map Col.inl)) = xs := by
        intro xs
        induction xs with
        | nil =>
          intro ys hys
          cases Outcomes.ok_mem_pure.mp hys
          rfl
        | cons kv rest ih =>
          intro ys hys
          obtain ⟨r₁, rs₁, hr₁, hrs₁, hcons⟩ := Outcomes.ok_mem_both.mp hys
          cases Outcomes.ok_mem_pure.mp hcons
          obtain ⟨av, _, rfl⟩ := Outcomes.ok_mem_map.mp hr₁
          simp only [List.map_cons, Row.select_id_inl, ih hrs₁]
      change ((ys : Bag D (gks ++ as)).map _) = (xs : Bag D gks)
      rw [Multiset.map_coe, hlist hys]
  rw [show (b.map fun r => Row.key (r.select ((Cols.id gks).map Col.inl))) =
      (b.map fun r => r.select ((Cols.id gks).map Col.inl)).map Row.key by
    rw [Multiset.map_map]; rfl]
  rw [hproj]
  exact hreps

/-- Soundness of `Plan.uniqueKeys`: if `p.uniqueKeys C cols = true`, then `cols` is a
unique key of `p` under constraints `C` (`SPEC.md` §7). -/
theorem Plan.uniqueKeys_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} :
    {s ks : Schema D} → {p : Plan D Γ s} → {cols : Cols s ks} →
    p.uniqueKeys C cols = true → Plan.UniqueKeys C p cols
  | _, _, .scan t, cols, h => fun M hM _ b hb => by
    cases Outcomes.ok_mem_pure.mp hb
    exact tableHasUnique_sound hM t cols h
  | _, _, .values .nil, _, _ => fun _ _ _ b hb => by
    cases Outcomes.ok_mem_pure.mp hb
    exact Multiset.nodup_zero
  | _, _, .values (.cons _ .nil), _, _ => fun _ _ _ b hb => by
    obtain ⟨_, b', _, hb', hcons⟩ := Outcomes.ok_mem_both.mp hb
    cases Outcomes.ok_mem_pure.mp hb'
    cases Outcomes.ok_mem_pure.mp hcons
    simp only [Multiset.map_cons, Multiset.map_zero]
    exact Multiset.nodup_singleton _
  | _, _, .values (.cons _ (.cons _ _)), _, h => by cases h
  | _, _, .filter p _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨b₀, hb₀, hflt⟩ := Outcomes.ok_mem_bind.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalBagFilter hflt))
      (Plan.uniqueKeys_sound h M hM ρ b₀ hb₀)
  | _, _, .project p es, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true] at h
    obtain ⟨b₀, hb₀, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    rcases h with h1 | hproj
    · have hcard : b.card ≤ 1 := by
        rw [card_of_ok_mem_evalBagMap hmap]
        exact Plan.atMostOneRow_sound h1 M hM ρ b₀ hb₀
      exact multiset_nodup_map_of_card_le_one _ hcard
    · cases hext : Exprs.extractCols es cols with
      | none => rw [hext] at hproj; cases hproj
      | some origs =>
        rw [hext] at hproj
        have hsel := map_select_of_evalBagMap_extractCols M ρ hext hmap
        have hnd := Plan.uniqueKeys_sound hproj M hM ρ b₀ hb₀
        have heq : b.map (fun r' => Row.key (r'.select cols)) =
            b₀.map (fun r => Row.key (r.select origs)) := by
          rw [show b.map (fun r' => Row.key (r'.select cols)) =
              (b.map fun r' => r'.select cols).map Row.key by rw [Multiset.map_map]; rfl]
          rw [hsel, Multiset.map_map]
          rfl
        rw [heq]
        exact hnd
  | s, _, .distinct p, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true] at h
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    rcases h with hsub | hp
    · have hnd : (b.map fun r => Row.key (r.select (Cols.id s))).Nodup := by
        simpa only [Row.select_id] using hrep.2.1
      exact nodup_select_of_subset hsub hnd
    · have hb₀nd := Plan.uniqueKeys_sound hp M hM ρ b₀ hb₀
      have heq : b = b₀ := (isDistinctRep_iff_eq (nodup_map_key_of_nodup_select hb₀nd)).mp hrep
      rw [heq]
      exact hb₀nd
  | _, _, .join .inner l r _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, hflt⟩ := Outcomes.ok_mem_both.mp hb
    have hprod := nodup_product_append cols
      (Plan.uniqueKeys_sound h.1 M hM ρ bl hbl)
      (Plan.uniqueKeys_sound h.2 M hM ρ br hbr)
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalBagFilter hflt)) hprod
  | _, _, .join .left l r _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, ls, rs, hls, hrs, hmap⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨grid, hgrid, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    have hlen := length_of_ok_mem_evalListMap hgrid
    have hl := Plan.uniqueKeys_sound h.1 M hM ρ bl hbl
    have hr := Plan.uniqueKeys_sound h.2 M hM ρ br hbr
    rw [← hls] at hl
    rw [← hrs] at hr
    exact nodup_outerJoinRows_left cols hr hlen hl
  | _, _, .join .full _ _ _, _, h => by cases h
  | _, _, .join .semi l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_semi hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .join .anti l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_anti hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .join .antiNA l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_antiNA hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .semi l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_semi hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .anti l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_anti hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .antiNA l _ _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalPerLeftRow_antiNA hb))
      (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .join .mark _ _ _, _, h | _, _, .join .mark2 _ _ _, _, h
  | _, _, .join .single _ _ _, _, h | _, _, .depJoin .inner _ _ _, _, h
  | _, _, .depJoin .left _ _ _, _, h | _, _, .depJoin .mark _ _ _, _, h
  | _, _, .depJoin .mark2 _ _ _, _, h | _, _, .depJoin .single _ _ _, _, h
  | _, _, .relRef _, _, h => by cases h
  | _, _, .letRel _ body, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.uniqueKeys_sound h M hM (.rel xs ρ) b hb
  | _, _, .letRec _ _ _ body, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.uniqueKeys_sound h M hM (.rel xs ρ) b hb
  | s, _, .setOp .union false _ _, _, h => fun _ _ _ b hb => by
    obtain ⟨_, _, _, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    have hnd : (b.map fun r => Row.key (r.select (Cols.id s))).Nodup := by
      simpa only [Row.select_id] using hrep.2.1
    exact nodup_select_of_subset h hnd
  | _, _, .setOp .union true l r, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases Outcomes.ok_mem_pure.mp hout
    rcases h with ⟨hlEmpty, hr⟩ | ⟨hrEmpty, hl⟩
    · have hbl0 := eval_of_isEmptyValues hlEmpty M ρ bl hbl
      subst hbl0
      rw [zero_add]
      exact Plan.uniqueKeys_sound hr M hM ρ br hbr
    · have hbr0 := eval_of_isEmptyValues hrEmpty M ρ br hbr
      subst hbr0
      rw [add_zero]
      exact Plan.uniqueKeys_sound hl M hM ρ bl hbl
  | s, _, .setOp .intersect all l r, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    rcases h with (⟨hall, hsub⟩ | hl) | hr
    · cases all with
      | true => cases hall
      | false =>
        have hnd : (b.map fun r => Row.key (r.select (Cols.id s))).Nodup := by
          simpa only [Row.select_id] using nodup_key_of_isIntersectRep_distinct hrep
        exact nodup_select_of_subset hsub hnd
    · exact nodup_select_of_isIntersectRep_left hrep (Plan.uniqueKeys_sound hl M hM ρ bl hbl)
    · exact nodup_select_of_isIntersectRep_right hrep (Plan.uniqueKeys_sound hr M hM ρ br hbr)
  | s, _, .setOp .except all l _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨bl, _, hbl, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    rcases h with ⟨hall, hsub⟩ | hl
    · cases all with
      | true => cases hall
      | false =>
        have hnd : (b.map fun r => Row.key (r.select (Cols.id s))).Nodup := by
          simpa only [Row.select_id] using nodup_key_of_isExceptRep_distinct hrep
        exact nodup_select_of_subset hsub hnd
    · exact nodup_select_of_isExceptRep hrep (Plan.uniqueKeys_sound hl M hM ρ bl hbl)
  | _, _, .limit p _ fetch offset, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true] at h
    obtain ⟨b₀, hb₀, xs, hxs, _, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    rcases h with hfetch | hp
    · have hlen := sliceRows_length_le offset fetch xs
      cases fetch with
      | none => cases hfetch
      | some n =>
        cases n with
        | zero =>
          exact multiset_nodup_map_of_card_le_one _ (by
            have := hlen.2 0 rfl; simp only [Multiset.coe_card]; omega)
        | succ m =>
          cases m with
          | zero =>
            exact multiset_nodup_map_of_card_le_one _ (by
              have := hlen.2 1 rfl; simp only [Multiset.coe_card]; omega)
          | succ _ => cases hfetch
    · have hle : (sliceRows offset fetch xs : Bag D _) ≤ b₀ := hxs ▸ sliceRows_le offset fetch xs
      exact Multiset.nodup_of_le (Multiset.map_le_map hle) (Plan.uniqueKeys_sound hp M hM ρ b₀ hb₀)
  | _, _, .aggregate _ .scalar _, _, _ => fun _ _ _ b hb => by
    simp only [eval] at hb
    obtain ⟨_, _, hmap⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨_, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    simp only [Multiset.map_singleton, Multiset.nodup_singleton]
  | _, _, .window p _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hwin⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨xs, hxs, hmap⟩ := hwin
    obtain ⟨wrows, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    have hnd : (xs.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup := by
      have h' := Plan.uniqueKeys_sound h M hM ρ b₀ hb₀
      rw [← hxs] at h'
      exact Multiset.coe_nodup.mp h'
    have hzip : ∀ {a b' ks : Schema D} (cs : Cols (a ++ b') ks) (ls : List (Row D a))
        (rs : List (Row D b')),
        (ls.map fun x => Row.key (x.select cs.filterLeft.2)).Nodup →
        ((List.zipWith Row.append ls rs).map fun r => Row.key (r.select cs)).Nodup := by
      intro a b' ks cs ls
      induction ls with
      | nil => intro rs _; simp only [List.zipWith_nil_left, List.map_nil, List.nodup_nil]
      | cons x ls ih =>
        intro rs hnd'
        cases rs with
        | nil => simp only [List.zipWith_nil_right, List.map_nil, List.nodup_nil]
        | cons w rs =>
          simp only [List.map_cons, List.nodup_cons] at hnd'
          simp only [List.zipWith_cons_cons, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih rs hnd'.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨r, hr, hkey⟩ := hmem
          rw [List.mem_iff_getElem] at hr
          obtain ⟨idx, hidx, hr_eq⟩ := hr
          simp only [List.length_zipWith, List.getElem_zipWith] at hidx hr_eq
          rw [← hr_eq] at hkey
          have hkx := Row.key_select_filterLeft cs hkey
          exact hnd'.1 (List.mem_map.mpr ⟨ls[idx],
            List.getElem_mem (Nat.lt_of_lt_of_le hidx (Nat.min_le_left _ _)), hkx⟩)
    exact Multiset.coe_nodup.mpr (hzip cols xs wrows hnd)
  | _, _, .opaquePlan _ _, _, h => by cases h
  | _, _, .aggregate p (.keys _) _, _, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hgk⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨reps, hreps, hmap⟩ := Outcomes.ok_mem_bind.mp hgk
    obtain ⟨out, hrep, hout⟩ := hreps
    cases hout
    rcases h with h1 | hsub
    · have hcard : b.card ≤ 1 := by
        rw [card_of_ok_mem_evalBagMap hmap]
        have hrc := card_le_of_isDistinctRep hrep
        rw [Multiset.card_map] at hrc
        exact Nat.le_trans hrc (Plan.atMostOneRow_sound h1 M hM ρ b₀ hb₀)
      exact multiset_nodup_map_of_card_le_one _ hcard
    · exact nodup_select_of_subset hsub (nodup_evalBagMap_agg_keys hrep.2.1 hmap)

/-! ## Soundness of `Plan.funcDeps` -/

/-- Trivial base cases for a functional dependency: `col ∈ lhs` or `lhs` is a unique key. -/
private theorem funcDepCol_of_contains_or_unique [LawfulDialect D] {C : List (Constraint D)}
    {Γ : Ctx D} {s ls : Schema D} {t : D.Ty} {p : Plan D Γ s} {lhs : Cols s ls} {col : Col s t}
    (h : (lhs.contains col || p.uniqueKeys C lhs) = true)
    (M : Model D) (hM : M ⊨ C) (ρ : Valuation D Γ) (b : Bag D s) (hb : .ok b ∈ eval M ρ p)
    {r₁ r₂ : Row D s} (hr₁ : r₁ ∈ b) (hr₂ : r₂ ∈ b)
    (hkey : Row.key (r₁.select lhs) = Row.key (r₂.select lhs)) :
    (r₁.get col).map (D.gkey t) = (r₂.get col).map (D.gkey t) := by
  simp only [Bool.or_eq_true] at h
  rcases h with hcont | huniq
  · exact Row.get_map_gkey_eq_of_contains hcont hkey
  · have hnd := Plan.uniqueKeys_sound huniq M hM ρ b hb
    have heq := eq_of_nodup_map hnd hr₁ hr₂ hkey
    rw [heq]

/-- Soundness of `Plan.funcDepCol`: if `p.funcDepCol C lhs col = true`, then any two rows
of `p` agreeing on `lhs` by grouping-key equality agree on `col` by grouping-key equality. -/
theorem Plan.funcDepCol_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} :
    {s ls : Schema D} → {t : D.Ty} → {p : Plan D Γ s} → {lhs : Cols s ls} → {col : Col s t} →
    p.funcDepCol C lhs col = true →
    ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
      ∀ r₁ ∈ b, ∀ r₂ ∈ b,
        Row.key (r₁.select lhs) = Row.key (r₂.select lhs) →
        (r₁.get col).map (D.gkey t) = (r₂.get col).map (D.gkey t)
  | _, _, _, .scan _, _, _, h => fun M hM ρ b hb _ hr₁ _ hr₂ hkey =>
    funcDepCol_of_contains_or_unique h M hM ρ b hb hr₁ hr₂ hkey
  | _, _, _, .values _, _, _, h => fun M hM ρ b hb _ hr₁ _ hr₂ hkey =>
    funcDepCol_of_contains_or_unique h M hM ρ b hb hr₁ hr₂ hkey
  | _, _, _, .setOp .union _ _ _, _, _, h => fun M hM ρ b hb _ hr₁ _ hr₂ hkey =>
    funcDepCol_of_contains_or_unique h M hM ρ b hb hr₁ hr₂ hkey
  | _, _, _, .join .full _ _ _, _, _, h => fun M hM ρ b hb _ hr₁ _ hr₂ hkey =>
    funcDepCol_of_contains_or_unique h M hM ρ b hb hr₁ hr₂ hkey
  | _, _, _, .aggregate _ _ _, _, _, h
  | _, _, _, .join .mark _ _ _, _, _, h
  | _, _, _, .join .mark2 _ _ _, _, _, h | _, _, _, .join .single _ _ _, _, _, h
  | _, _, _, .depJoin .inner _ _ _, _, _, h | _, _, _, .depJoin .left _ _ _, _, _, h
  | _, _, _, .depJoin .mark _ _ _, _, _, h | _, _, _, .depJoin .mark2 _ _ _, _, _, h
  | _, _, _, .depJoin .single _ _ _, _, _, h | _, _, _, .relRef _, _, _, h
  | _, _, _, .opaquePlan _ _, _, _, h =>
    fun M hM ρ b hb _ hr₁ _ hr₂ hkey => funcDepCol_of_contains_or_unique h M hM ρ b hb hr₁ hr₂ hkey
  | _, _, _, .join .semi l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_semi hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .join .anti l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_anti hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .join .antiNA l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_antiNA hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .semi l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_semi hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .anti l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_anti hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .antiNA l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
      have hle := le_of_ok_mem_evalPerLeftRow_antiNA hjoin
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .letRel _ body, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hbody
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨_, _, xs, _, hbody'⟩ := Outcomes.ok_mem_bind.mp hb
      exact Plan.funcDepCol_sound hbody M hM (.rel xs ρ) b hbody' r₁ hr₁ r₂ hr₂ hkey
  | _, _, _, .letRec _ _ _ body, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hbody
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨_, _, xs, _, hbody'⟩ := Outcomes.ok_mem_bind.mp hb
      exact Plan.funcDepCol_sound hbody M hM (.rel xs ρ) b hbody' r₁ hr₁ r₂ hr₂ hkey
  | _, _, _, .filter p' e, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hp
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨b₀, hb₀, hflt⟩ := Outcomes.ok_mem_bind.mp hb
      have hle := le_of_ok_mem_evalBagFilter hflt
      exact Plan.funcDepCol_sound hp M hM ρ b₀ hb₀
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .distinct p', lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hp
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
      cases hout
      exact Plan.funcDepCol_sound hp M hM ρ b₀ hb₀ r₁ (hrep.1 r₁ hr₁) r₂ (hrep.1 r₂ hr₂) hkey
  | _, _, _, .limit p' _ fetch offset, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hp
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨b₀, hb₀, xs, hxs, _, hout⟩ := Outcomes.ok_mem_bind.mp hb
      cases hout
      have hle : (sliceRows offset fetch xs : Bag D _) ≤ b₀ := hxs ▸ sliceRows_le offset fetch xs
      exact Plan.funcDepCol_sound hp M hM ρ b₀ hb₀
        r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .setOp .except _ l _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hl
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, _, hbl, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
      cases hout
      exact Plan.funcDepCol_sound hl M hM ρ bl hbl
        r₁ (Multiset.mem_of_le hrep.1 hr₁) r₂ (Multiset.mem_of_le hrep.1 hr₂) hkey
  | _, _, _, .setOp .intersect all l r, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with (hbase | hl) | hr
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, br, hbl, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
      cases hout
      have hmemL : ∀ x ∈ b, ∃ xl ∈ bl, Row.key xl = Row.key x := fun x hx => by
        have hcnt : 0 < (b.map Row.key).count (Row.key x) :=
          Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [hrep.2 (Row.key x)] at hcnt
        have hpos : 0 < (bl.map Row.key).count (Row.key x) := by
          cases all with
          | true => simp only [↓reduceIte] at hcnt; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
            split at hcnt
            · rename_i hp; exact hp.1
            · omega
        exact Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      obtain ⟨x₁, hx₁, hkx₁⟩ := hmemL r₁ hr₁
      obtain ⟨x₂, hx₂, hkx₂⟩ := hmemL r₂ hr₂
      have hsel : Row.key (x₁.select lhs) = Row.key (x₂.select lhs) := by
        rw [Row.key_select_eq_of_key_eq hkx₁ lhs, hkey, ← Row.key_select_eq_of_key_eq hkx₂ lhs]
      have hcol := Plan.funcDepCol_sound hl M hM ρ bl hbl x₁ hx₁ x₂ hx₂ hsel
      rw [← Row.get_map_gkey_eq hkx₁ col, hcol, Row.get_map_gkey_eq hkx₂ col]
    · obtain ⟨bl, br, _, hbr, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
      cases hout
      have hmemR : ∀ x ∈ b, ∃ xr ∈ br, Row.key xr = Row.key x := fun x hx => by
        have hcnt : 0 < (b.map Row.key).count (Row.key x) :=
          Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [hrep.2 (Row.key x)] at hcnt
        have hpos : 0 < (br.map Row.key).count (Row.key x) := by
          cases all with
          | true => simp only [↓reduceIte] at hcnt; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
            split at hcnt
            · rename_i hp; exact hp.2
            · omega
        exact Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
      obtain ⟨x₁, hx₁, hkx₁⟩ := hmemR r₁ hr₁
      obtain ⟨x₂, hx₂, hkx₂⟩ := hmemR r₂ hr₂
      have hsel : Row.key (x₁.select lhs) = Row.key (x₂.select lhs) := by
        rw [Row.key_select_eq_of_key_eq hkx₁ lhs, hkey, ← Row.key_select_eq_of_key_eq hkx₂ lhs]
      have hcol := Plan.funcDepCol_sound hr M hM ρ br hbr x₁ hx₁ x₂ hx₂ hsel
      rw [← Row.get_map_gkey_eq hkx₁ col, hcol, Row.get_map_gkey_eq hkx₂ col]
  | _, _, _, .project p' es, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hproj
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨b₀, hb₀, hmap⟩ := Outcomes.ok_mem_bind.mp hb
      obtain ⟨x₁, hx₁, hrow₁⟩ := exists_of_ok_mem_evalBagMap hmap r₁ hr₁
      obtain ⟨x₂, hx₂, hrow₂⟩ := exists_of_ok_mem_evalBagMap hmap r₂ hr₂
      cases hget : es.get col with
      | lit c =>
        have hev₁ := evalEs_get M (.row x₁ ρ) es col hrow₁
        have hev₂ := evalEs_get M (.row x₂ ρ) es col hrow₂
        rw [hget] at hev₁ hev₂
        have h1 : r₁.get col = c := Outcomes.ok_mem_pure.mp hev₁
        have h2 : r₂.get col = c := Outcomes.ok_mem_pure.mp hev₂
        rw [h1, h2]
      | var v =>
        rw [hget] at hproj
        cases v with
        | here orig =>
          cases hext : Exprs.extractCols es lhs with
          | none => rw [hext] at hproj; cases hproj
          | some origLhs =>
            rw [hext] at hproj
            have hs₁ := select_of_extractCols M ρ hrow₁ lhs hext
            have hs₂ := select_of_extractCols M ρ hrow₂ lhs hext
            rw [hs₁, hs₂] at hkey
            have hev₁ := evalEs_get M (.row x₁ ρ) es col hrow₁
            have hev₂ := evalEs_get M (.row x₂ ρ) es col hrow₂
            rw [hget] at hev₁ hev₂
            have h1 : r₁.get col = x₁.get orig := Outcomes.ok_mem_pure.mp hev₁
            have h2 : r₂.get col = x₂.get orig := Outcomes.ok_mem_pure.mp hev₂
            rw [h1, h2]
            exact Plan.funcDepCol_sound hproj M hM ρ b₀ hb₀ x₁ hx₁ x₂ hx₂ hkey
        | there _ => cases hproj
      | call _ _ | and _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _
        | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
        rw [hget] at hproj; cases hproj
  | _, _, _, .join .inner l r _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hjoin
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, br, hbl, hbr, hflt⟩ := Outcomes.ok_mem_both.mp hb
      have hm₁ := (mem_of_ok_mem_evalBagFilter hflt r₁ hr₁).1
      have hm₂ := (mem_of_ok_mem_evalBagFilter hflt r₂ hr₂).1
      obtain ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩ := Multiset.mem_map.mp hm₁
      obtain ⟨⟨x₂, y₂⟩, hxy₂, rfl⟩ := Multiset.mem_map.mp hm₂
      obtain ⟨hx₁, hy₁⟩ := Multiset.mem_product.mp hxy₁
      obtain ⟨hx₂, hy₂⟩ := Multiset.mem_product.mp hxy₂
      cases hs : col.split with
      | inl ca =>
        rw [hs] at hjoin
        rw [← Col.eq_inl_of_split col hs, Row.get_append_inl, Row.get_append_inl]
        exact Plan.funcDepCol_sound hjoin M hM ρ bl hbl x₁ hx₁ x₂ hx₂
          (Row.key_select_filterLeft lhs hkey)
      | inr cb =>
        rw [hs] at hjoin
        rw [← Col.eq_inr_of_split col hs, Row.get_append_inr, Row.get_append_inr]
        exact Plan.funcDepCol_sound hjoin M hM ρ br hbr y₁ hy₁ y₂ hy₂
          (Row.key_select_filterRight lhs hkey)
  | _, _, _, .join .left l _ _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hjoin
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · obtain ⟨bl, _, hbl, _, ls, _, hls, _, hmap⟩ := Outcomes.ok_mem_both.mp hb
      obtain ⟨_, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
      subst hout
      cases hs : col.split with
      | inr _ => rw [hs] at hjoin; cases hjoin
      | inl ca =>
        rw [hs] at hjoin
        obtain ⟨x₁, hx₁, hrow₁⟩ := mem_outerJoinRows_left (Multiset.mem_coe.mp hr₁)
        obtain ⟨x₂, hx₂, hrow₂⟩ := mem_outerJoinRows_left (Multiset.mem_coe.mp hr₂)
        have hx₁bl : x₁ ∈ bl := hls ▸ Multiset.mem_coe.mpr hx₁
        have hx₂bl : x₂ ∈ bl := hls ▸ Multiset.mem_coe.mpr hx₂
        have hrow₁' : ∃ y₁, r₁ = Row.append x₁ y₁ := by
          rcases hrow₁ with ⟨y₁, _, rfl⟩ | rfl
          · exact ⟨y₁, rfl⟩
          · exact ⟨Row.nulls _, rfl⟩
        have hrow₂' : ∃ y₂, r₂ = Row.append x₂ y₂ := by
          rcases hrow₂ with ⟨y₂, _, rfl⟩ | rfl
          · exact ⟨y₂, rfl⟩
          · exact ⟨Row.nulls _, rfl⟩
        obtain ⟨y₁, rfl⟩ := hrow₁'
        obtain ⟨y₂, rfl⟩ := hrow₂'
        rw [← Col.eq_inl_of_split col hs, Row.get_append_inl, Row.get_append_inl]
        exact Plan.funcDepCol_sound hjoin M hM ρ bl hbl x₁ hx₁bl x₂ hx₂bl
          (Row.key_select_filterLeft lhs hkey)

  | _, _, _, .window p' calls, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepCol, Bool.or_eq_true] at h
    rcases h with hbase | hwin
    · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
    · simp only [eval] at hb
      obtain ⟨b₀, hb₀, hrest⟩ := Outcomes.ok_mem_bind.mp hb
      obtain ⟨xs, hxs, hmap⟩ := hrest
      obtain ⟨wrows, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
      subst hout
      cases hs : col.split with
      | inr _ => rw [hs] at hwin; cases hwin
      | inl ca =>
        rw [hs] at hwin
        have hm₁ : r₁ ∈ List.zipWith Row.append xs wrows := Multiset.mem_coe.mp hr₁
        have hm₂ : r₂ ∈ List.zipWith Row.append xs wrows := Multiset.mem_coe.mp hr₂
        rw [List.mem_iff_getElem] at hm₁ hm₂
        obtain ⟨i₁, hi₁, hreq₁⟩ := hm₁
        obtain ⟨i₂, hi₂, hreq₂⟩ := hm₂
        simp only [List.length_zipWith, List.getElem_zipWith] at hi₁ hreq₁ hi₂ hreq₂
        rw [← hreq₁, ← hreq₂] at hkey ⊢
        rw [← Col.eq_inl_of_split col hs, Row.get_append_inl, Row.get_append_inl]
        exact Plan.funcDepCol_sound hwin M hM ρ b₀ hb₀
          xs[i₁] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem (Nat.lt_of_lt_of_le hi₁ (Nat.min_le_left _ _))))
          xs[i₂] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem (Nat.lt_of_lt_of_le hi₂ (Nat.min_le_left _ _))))
          (Row.key_select_filterLeft lhs hkey)

/-- Soundness of `Plan.funcDeps`: if `p.funcDeps C lhs rhs = true`, then `lhs → rhs`
holds on `p` under constraints `C` (`SPEC.md` §7). -/
theorem Plan.funcDeps_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ls : Schema D} {p : Plan D Γ s} {lhs : Cols s ls} :
    {rs : Schema D} → {rhs : Cols s rs} →
    p.funcDeps C lhs rhs = true → Plan.FuncDep C p lhs rhs
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons c cs, h, M, hM, ρ, b, hb, r₁, hr₁, r₂, hr₂, hkey => by
    simp only [Plan.funcDeps, Cols.allP, Bool.and_eq_true] at h
    simp only [Row.select, Row.key, HList.cons.injEq]
    exact ⟨Plan.funcDepCol_sound h.1 M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey,
      Plan.funcDeps_sound h.2 M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey⟩

end Sqlemma
