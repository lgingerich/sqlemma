module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.JoinElim

/-!
# Join elimination laws and rule soundness

Proves the join-elimination laws (`SPEC.md` §6.5, §8.1, §12) and the soundness
of `Rewrite/JoinElim.lean`:

* `left_join_elim_unique` / `left_join_elim_unique_equiv`:
  `π[es](l ⟕[c] r) → π[es'](l)` when `es = es'.rename (Ren.mapHead Col.inl)`
  reads only left columns and `c` equates a unique key of `r` (at `eqIsKeyEq`
  types) to left columns. Certifies `Equiv` when `r` and `c` are `ErrorFree`,
  and `RefinesRemoveErr` otherwise.
* `inner_join_elim_fk`:
  `π[es](child ⋈[c] parent) → π[es'](child)` when `C` contains a `NOT NULL`
  foreign key from `child` to a unique key of `parent`, `c` is the exact
  equi-join on those columns (at `eqIsKeyEq` types), and `es` reads only
  `child` columns. Certifies `Equiv`.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Left-projection and partial-renaming helpers -/

/-- Extract the left half `a` of a row over `a ++ b`. -/
private def rowTakeLeft : {a b : Schema D} → Row D (a ++ b) → Row D a
  | [], _, _ => .nil
  | _ :: _, _, .cons x xs => .cons x (rowTakeLeft xs)

private theorem rowTakeLeft_append : {a b : Schema D} → (x : Row D a) → (y : Row D b) →
    rowTakeLeft (Row.append x y) = x
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons _ xs, y => congrArg (HList.cons _) (rowTakeLeft_append xs y)

private theorem rowTakeLeft_get : {a b : Schema D} → (xy : Row D (a ++ b)) →
    {t : D.Ty} → (c : Col a t) → (rowTakeLeft xy).get c = xy.get (Col.inl c)
  | _ :: _, _, .cons _ _, _, .here => rfl
  | _ :: _, _, .cons _ xs, _, .there c => rowTakeLeft_get xs c

private theorem evalEs_rename_inl (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a b ts : Schema D} (es' : Exprs D (.row a :: Γ) ts) (xy : Row D (a ++ b)) :
    evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl)) =
      evalEs M (.row (rowTakeLeft xy) ρ) es' :=
  evalEs_rename M (RenAgrees.mapHead Col.inl ρ fun c => (rowTakeLeft_get xy c).symm) es'

private theorem pren_dropRight_rightInv {Γ : Ctx D} {a b : Schema D} :
    (PRen.mapHead (Γ := Γ) (Col.dropRight (a := a) (b := b))).RightInv
      (Ren.mapHead (Γ := Γ) (Col.inl (a := a) (b := b))) where
  var x y hx := by
    cases x with
    | here c =>
      simp only [PRen.mapHead, Option.map_eq_some_iff] at hx
      obtain ⟨ca, hca, rfl⟩ := hx
      simp only [Ren.mapHead]
      exact congrArg Var.here (Col.inl_of_dropRight c hca)
    | there x =>
      simp only [PRen.mapHead, Option.some.injEq] at hx
      subst hx
      rfl
  rel r q hr := by
    cases r with
    | there r =>
      simp only [PRen.mapHead, Option.some.injEq] at hr
      subst hr
      rfl

/-! ## `extractEquiRightCols` specification -/

private theorem expr_asHeadCol?_eq {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    {e : Expr D (.row s :: Γ) t} {c : Col s t} (h : e.asHeadCol? = some c) :
    e = .var (.here c) := by
  cases e with
  | var v =>
    cases v with
    | here c' => simp only [Expr.asHeadCol?, Option.some.injEq] at h; subst h; rfl
    | there _ => cases h
  | _ => cases h

private theorem row_select_append {s ks₁ ks₂ : Schema D} (r : Row D s)
    (cs₁ : Cols s ks₁) (cs₂ : Cols s ks₂) :
    r.select (cs₁.append cs₂) = Row.append (r.select cs₁) (r.select cs₂) := by
  induction cs₁ with
  | nil => rfl
  | cons c cs₁ ih =>
    simp only [Cols.append, Row.select, Row.append, HList.append, ih]

private theorem row_key_append {s₁ s₂ : Schema D} (r₁ : Row D s₁) (r₂ : Row D s₂) :
    Row.key (Row.append r₁ r₂) = HList.append (Row.key r₁) (Row.key r₂) := by
  induction r₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [Row.append, Row.key, HList.append, ih]

private theorem evalE_eq_head_key_eq [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} {t : D.Ty} (ht : D.eqIsKeyEq t = true)
    (ca : Col a t) (cb : Col b t) (x : Row D a) (y₁ y₂ : Row D b)
    (h₁ : .ok (some true) ∈
      (evalE M (.row (Row.append x y₁) ρ) (.eq (.var (.here (Col.inl ca))) (.var (.here (Col.inr cb))))).map truthOf)
    (h₂ : .ok (some true) ∈
      (evalE M (.row (Row.append x y₂) ρ) (.eq (.var (.here (Col.inl ca))) (.var (.here (Col.inr cb))))).map truthOf) :
    (y₁.get cb).map (D.gkey t) = (y₂.get cb).map (D.gkey t) := by
  simp only [evalE, Valuation.lookup, Row.get_append_inl, Row.get_append_inr,
    Outcomes.both_pure_left, Outcomes.bind_pure] at h₁ h₂
  cases hx : x.get ca with
  | none =>
    rw [hx] at h₁
    dsimp only at h₁
    rw [Outcomes.map_pure] at h₁
    cases Outcomes.ok_mem_pure.mp h₁
  | some vx =>
    rw [hx] at h₁ h₂
    cases hy₁ : y₁.get cb with
    | none =>
      rw [hy₁] at h₁
      dsimp only at h₁
      rw [Outcomes.map_pure] at h₁
      cases Outcomes.ok_mem_pure.mp h₁
    | some vy₁ =>
      cases hy₂ : y₂.get cb with
      | none =>
        rw [hy₂] at h₂
        dsimp only at h₂
        rw [Outcomes.map_pure] at h₂
        cases Outcomes.ok_mem_pure.mp h₂
      | some vy₂ =>
        rw [hy₁] at h₁; dsimp only at h₁
        rw [hy₂] at h₂; dsimp only at h₂
        rw [LawfulDialect.eqIsKeyEq_spec t ht vx vy₁] at h₁
        rw [LawfulDialect.eqIsKeyEq_spec t ht vx vy₂] at h₂
        simp only [Except.map, Outcomes.ofExcept] at h₁ h₂
        change _ ∈ Outcomes.map truthOf (Outcomes.pure _) at h₁ h₂
        rw [Outcomes.map_pure, truthOf_ofTruth] at h₁ h₂
        have hk₁ := Outcomes.ok_mem_pure.mp h₁
        have hk₂ := Outcomes.ok_mem_pure.mp h₂
        simp only [Option.some.injEq] at hk₁ hk₂
        have h1 := of_decide_eq_true hk₁.symm
        have h2 := of_decide_eq_true hk₂.symm
        simp only [Option.map_some, h1.symm, h2]

private theorem evalE_eq_comm_sym [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {s : Schema D} {t : D.Ty} (ht : D.eqIsKeyEq t = true)
    (c₁ c₂ : Col s t) (r : Row D s) :
    (evalE M (.row r ρ) (.eq (.var (.here c₁)) (.var (.here c₂)))).map truthOf =
      (evalE M (.row r ρ) (.eq (.var (.here c₂)) (.var (.here c₁)))).map truthOf := by
  simp only [evalE, Valuation.lookup, Outcomes.both_pure_left, Outcomes.bind_pure]
  cases r.get c₁ with
  | none => cases r.get c₂ <;> rfl
  | some v₁ =>
    cases r.get c₂ with
    | none => rfl
    | some v₂ =>
      dsimp only
      rw [LawfulDialect.eqIsKeyEq_spec t ht v₁ v₂, LawfulDialect.eqIsKeyEq_spec t ht v₂ v₁]
      simp only [Except.map, Outcomes.ofExcept, eq_comm]

private theorem kleeneAnd_eq_some_true {a b : Option Bool} (h : some true = kleeneAnd a b) :
    a = some true ∧ b = some true := by
  cases a with
  | none =>
    cases b with
    | none => cases h
    | some bb => cases bb <;> cases h
  | some ba =>
    cases ba with
    | false =>
      cases b with
      | none => cases h
      | some bb => cases bb <;> cases h
    | true =>
      cases b with
      | none => cases h
      | some bb =>
        cases bb with
        | false => cases h
        | true => exact ⟨rfl, rfl⟩

/-- If a join condition `c` evaluates to `TRUE` on both `(x, y₁)` and `(x, y₂)`,
then `y₁` and `y₂` agree on every right column collected by `extractEquiRightCols c`. -/
private theorem expr_asVar?_eq {Γ : Ctx D} {t : D.Ty} {e : Expr D Γ t} {v : Var Γ t}
    (h : e.asVar? = some v) : e = .var v := by
  cases e with
  | var v' => simp only [Expr.asVar?, Option.some.injEq] at h; subst h; rfl
  | _ => cases h

private theorem splitHeadJoinVar_eq_inl {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    {v : Var (.row (a ++ b) :: Γ) t} {ca : Col a t}
    (h : splitHeadJoinVar v = some (.inl ca)) : v = .here (Col.inl ca) := by
  cases v with
  | here c =>
    simp only [splitHeadJoinVar, Option.some.injEq] at h
    exact congrArg Var.here (Col.eq_inl_of_split c h).symm
  | there _ => cases h

private theorem splitHeadJoinVar_eq_inr {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    {v : Var (.row (a ++ b) :: Γ) t} {cb : Col b t}
    (h : splitHeadJoinVar v = some (.inr cb)) : v = .here (Col.inr cb) := by
  cases v with
  | here c =>
    simp only [splitHeadJoinVar, Option.some.injEq] at h
    exact congrArg Var.here (Col.eq_inr_of_split c h).symm
  | there _ => cases h

private theorem extractEquiRightCols_spec [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (x : Row D a) (y₁ y₂ : Row D b) :
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) →
    .ok (some true) ∈ (evalE M (.row (Row.append x y₁) ρ) c).map truthOf →
    .ok (some true) ∈ (evalE M (.row (Row.append x y₂) ρ) c).map truthOf →
    Row.key (y₁.select (extractEquiRightCols c).2) =
      Row.key (y₂.select (extractEquiRightCols c).2) := by
  intro c h₁ h₂
  unfold extractEquiRightCols
  cases c with
  | and c₁ c₂ =>
    rw [evalE_and_map_truthOf] at h₁ h₂
    obtain ⟨v₁a, v₁b, hv₁a, hv₁b, hka₁⟩ := Outcomes.ok_mem_both.mp h₁
    obtain ⟨v₂a, v₂b, hv₂a, hv₂b, hka₂⟩ := Outcomes.ok_mem_both.mp h₂
    have h₁t := kleeneAnd_eq_some_true (Outcomes.ok_mem_pure.mp hka₁)
    have h₂t := kleeneAnd_eq_some_true (Outcomes.ok_mem_pure.mp hka₂)
    rw [h₁t.1] at hv₁a; rw [h₁t.2] at hv₁b
    rw [h₂t.1] at hv₂a; rw [h₂t.2] at hv₂b
    have ih₁ := extractEquiRightCols_spec M ρ x y₁ y₂ c₁ hv₁a hv₂a
    have ih₂ := extractEquiRightCols_spec M ρ x y₁ y₂ c₂ hv₁b hv₂b
    unfold extractEquiRightCols at ih₁ ih₂
    simp only [extractEquiRightColsAux, row_select_append, row_key_append, ih₁, ih₂]
  | eq e₁ e₂ =>
    rename_i t
    generalize hr : extractEquiRightColsAux splitHeadJoinVar (e₁.eq e₂) = res
    simp only [extractEquiRightColsAux] at hr
    cases ht : D.eqIsKeyEq t with
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hr
      subst hr; rfl
    | true =>
      simp only [ht, ↓reduceIte] at hr
      cases he₁ : e₁.asVar? with
      | none => simp only [he₁] at hr; subst hr; rfl
      | some v₁ =>
        cases he₂ : e₂.asVar? with
        | none => simp only [he₁, he₂] at hr; subst hr; rfl
        | some v₂ =>
          simp only [he₁, he₂] at hr
          have h1eq := expr_asVar?_eq he₁
          have h2eq := expr_asVar?_eq he₂
          subst h1eq; subst h2eq
          cases hs₁ : splitHeadJoinVar v₁ with
          | none => simp only [hs₁] at hr; subst hr; rfl
          | some s₁ =>
            cases s₁ with
            | inl ca =>
              cases hs₂ : splitHeadJoinVar v₂ with
              | none => simp only [hs₁, hs₂] at hr; subst hr; rfl
              | some s₂ =>
                cases s₂ with
                | inl _ => simp only [hs₁, hs₂] at hr; subst hr; rfl
                | inr cb =>
                  simp only [hs₁, hs₂] at hr
                  subst hr
                  have hv₁ := splitHeadJoinVar_eq_inl hs₁
                  have hv₂ := splitHeadJoinVar_eq_inr hs₂
                  subst hv₁; subst hv₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact evalE_eq_head_key_eq M ρ ht ca cb x y₁ y₂ h₁ h₂
            | inr cb =>
              cases hs₂ : splitHeadJoinVar v₂ with
              | none => simp only [hs₁, hs₂] at hr; subst hr; rfl
              | some s₂ =>
                cases s₂ with
                | inl ca =>
                  simp only [hs₁, hs₂] at hr
                  subst hr
                  have hv₁ := splitHeadJoinVar_eq_inr hs₁
                  have hv₂ := splitHeadJoinVar_eq_inl hs₂
                  subst hv₁; subst hv₂
                  rw [evalE_eq_comm_sym M ρ ht] at h₁ h₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact evalE_eq_head_key_eq M ρ ht ca cb x y₁ y₂ h₁ h₂
                | inr _ => simp only [hs₁, hs₂] at hr; subst hr; rfl
  | var _ | lit _ | call _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _ | isNull _ | notDistinct _ _
  | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
    simp only [extractEquiRightColsAux]; rfl

/-! ## `LEFT JOIN` cardinality collapse under at-most-one match per left row -/

/-- If `row` has at most one `true` entry and `row.length = rs.length`, then the
left-join output rows for `x` against `(rs, row)` project via `rowTakeLeft` to
the singleton `{x}`. -/
private theorem leftRow_takeLeft_eq_singleton {a b : Schema D} (x : Row D a) :
    ∀ (rs : List (Row D b)) (row : List Bool),
      row.length = rs.length →
      row.count true ≤ 1 →
      ((rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)).map rowTakeLeft +
        (if row.any id then 0 else ({Row.append x (Row.nulls b)} : Bag D (a ++ b)).map rowTakeLeft) =
      {x}
  | [], [], _, _ => by
    simp only [List.zip_nil_left, List.filterMap_nil, Multiset.coe_nil, Multiset.map_zero,
      List.any_nil, Bool.false_eq_true, ↓reduceIte, zero_add, Multiset.map_singleton,
      rowTakeLeft_append]
  | y :: rs, false :: row, hlen, hcnt => by
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
      List.any_cons, id_eq, Bool.false_or]
    have hcnt' : row.count true ≤ 1 := by
      simp only [List.count_cons] at hcnt
      exact hcnt
    exact leftRow_takeLeft_eq_singleton x rs row (Nat.succ.inj hlen) hcnt'
  | y :: rs, true :: row, hlen, hcnt => by
    have hzero : row.count true = 0 := by
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      omega
    have hnoTrue : ∀ m ∈ row, m = false := fun m hm => by
      cases m with
      | false => rfl
      | true =>
        have hpos : 0 < row.count true := List.count_pos_iff.mpr hm
        omega
    have hfmNil : (rs.zip row).filterMap (fun (y, m) => if m then some (Row.append x y) else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ym hym
      have hm := hnoTrue ym.2 (List.of_mem_zip hym).2
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, hfmNil,
      List.any_cons, id_eq, Bool.true_or, add_zero]
    change ({Row.append x y} : Bag D (a ++ b)).map rowTakeLeft = {x}
    rw [Multiset.map_singleton, rowTakeLeft_append]

/-- If every row of `grid` has length `rs.length` and at most one `true` entry,
then `outerJoinRows false ls rs grid` projects via `rowTakeLeft` to `ls`. -/
private theorem outerJoinRows_false_map_takeLeft {a b : Schema D} (rs : List (Row D b)) :
    ∀ (ls : List (Row D a)) (grid : List (List Bool)),
      grid.length = ls.length →
      (∀ row ∈ grid, row.length = rs.length ∧ row.count true ≤ 1) →
      (outerJoinRows false ls rs grid : Bag D (a ++ b)).map rowTakeLeft = (ls : Bag D a)
  | [], [], _, _ => by
    simp only [outerJoinRows, List.zip_nil_left, List.flatMap_nil, List.filterMap_nil,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, Multiset.coe_nil, Multiset.map_zero]
  | x :: ls, row :: grid, hlen, hrows => by
    have ih := outerJoinRows_false_map_takeLeft rs ls grid (Nat.succ.inj hlen)
      fun r hr => hrows r (List.mem_cons_of_mem _ hr)
    have hrow := hrows row List.mem_cons_self
    have hsingle := leftRow_takeLeft_eq_singleton x rs row hrow.1 hrow.2
    simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.zip_cons_cons, List.flatMap_cons, List.filterMap_cons] at ih ⊢
    simp only [← Multiset.coe_add, Multiset.map_add] at ih ⊢
    cases hany : row.any id with
    | true =>
      simp only [hany, ↓reduceIte, add_zero] at hsingle
      simp only [↓reduceIte]
      rw [add_assoc, ih, hsingle]
      rfl
    | false =>
      simp only [hany, Bool.false_eq_true, ↓reduceIte] at hsingle
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcons : ((Row.append x (Row.nulls b) ::
          (ls.zip grid).filterMap fun (x, row) =>
            if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)).map rowTakeLeft) =
          ({Row.append x (Row.nulls b)} : Bag D (a ++ b)).map rowTakeLeft +
          ((ls.zip grid).filterMap fun (x, row) =>
            if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)).map rowTakeLeft := rfl
      rw [hcons]
      have hrw :
          (((rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)).map rowTakeLeft +
            ((ls.zip grid).flatMap fun (x, row) =>
              (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)).map rowTakeLeft) +
          (({Row.append x (Row.nulls b)} : Bag D (a ++ b)).map rowTakeLeft +
            ((ls.zip grid).filterMap fun (x, row) =>
              if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)).map rowTakeLeft) =
          ((((rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)).map rowTakeLeft +
            ({Row.append x (Row.nulls b)} : Bag D (a ++ b)).map rowTakeLeft) +
          (((ls.zip grid).flatMap fun (x, row) =>
              (rs.zip row).filterMap fun (y, m) => if m then some (Row.append x y) else none : Bag D (a ++ b)).map rowTakeLeft +
            ((ls.zip grid).filterMap fun (x, row) =>
              if row.any id then none else some (Row.append x (Row.nulls b)) : Bag D (a ++ b)).map rowTakeLeft)) := by
        ac_rfl
      rw [hrw]
      erw [hsingle, ih]
      rfl

/-- If `.ok row ∈ evalListMap rs (fun y => (p y).map (· == some true))`, then
`row.length = rs.length` and whenever `row` has two `true` entries at distinct
positions, the corresponding elements of `rs` both satisfy `.ok (some true) ∈ p y`. -/
private theorem evalListMap_row_count_le_one {α β : Type} {f : α → β}
    {p : α → Outcomes (Option Bool)}
    (huniq : ∀ y₁ y₂, .ok (some true) ∈ p y₁ → .ok (some true) ∈ p y₂ → f y₁ = f y₂) :
    ∀ {rs : List α} {row : List Bool},
      (rs.map f).Nodup →
      .ok row ∈ evalListMap rs (fun y => (p y).map (· == some true)) →
      row.length = rs.length ∧ row.count true ≤ 1
  | [], row, _, h => by
    cases Outcomes.ok_mem_pure.mp h
    exact ⟨rfl, Nat.zero_le 1⟩
  | y :: rs, row, hnd, h => by
    obtain ⟨m, rest, hm, hrest, hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := evalListMap_row_count_le_one huniq hnd.2 hrest
    refine ⟨by simp only [List.length_cons, ih.1], ?_⟩
    cases m with
    | false =>
      simp only [List.count_cons]
      exact ih.2
    | true =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
      have hy : .ok (some true) ∈ p y := by
        obtain ⟨v, hv, hvm⟩ := hm
        cases v with
        | error _ => cases hvm
        | ok ov =>
          simp only [Except.map, Except.ok.injEq] at hvm
          have hvm' : ov = some true := beq_iff_eq.mp hvm.symm
          subst hvm'
          exact hv
      have hzero : rest.count true = 0 := by
        by_contra hne
        have hpos : 0 < rest.count true := Nat.pos_of_ne_zero hne
        have hmemT : true ∈ rest := List.count_pos_iff.mp hpos
        have hex : ∃ y' ∈ rs, .ok (some true) ∈ p y' := by
          clear hnd ih hy hne hpos h hm hc
          induction rs generalizing rest with
          | nil => cases Outcomes.ok_mem_pure.mp hrest; cases hmemT
          | cons y' rs' ih' =>
            obtain ⟨m', r', hm', hr', hc'⟩ := Outcomes.ok_mem_both.mp hrest
            cases Outcomes.ok_mem_pure.mp hc'
            rcases List.mem_cons.mp hmemT with rfl | hmem'
            · obtain ⟨v', hv', hv'm⟩ := hm'
              cases v' with
              | error _ => cases hv'm
              | ok ov' =>
                simp only [Except.map, Except.ok.injEq] at hv'm
                have hv'm' : ov' = some true := beq_iff_eq.mp hv'm.symm
                subst hv'm'
                exact ⟨y', List.mem_cons_self, hv'⟩
            · obtain ⟨y'', hy'', hp''⟩ := ih' r' hr' hmem'
              exact ⟨y'', List.mem_cons_of_mem _ hy'', hp''⟩
        obtain ⟨y', hy', hpy'⟩ := hex
        have hfy : f y' = f y := huniq y' y hpy' hy
        exact hnd.1 (List.mem_map.mpr ⟨y', hy', hfy⟩)
      omega

private theorem evalPairMatrix_rows_spec {a b : Schema D} {β : Type} {f : Row D b → β}
    {pc : Row D a → Row D b → Outcomes (Option Bool)}
    (huniq : ∀ x y₁ y₂, .ok (some true) ∈ pc x y₁ → .ok (some true) ∈ pc x y₂ → f y₁ = f y₂) :
    ∀ {ls : List (Row D a)} {rs : List (Row D b)} {grid : List (List Bool)},
      (rs.map f).Nodup →
      .ok grid ∈ evalPairMatrix ls rs pc →
      grid.length = ls.length ∧ ∀ row ∈ grid, row.length = rs.length ∧ row.count true ≤ 1
  | [], _, grid, _, h => by
    cases Outcomes.ok_mem_pure.mp h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | x :: ls, rs, grid, hnd, h => by
    obtain ⟨row, rest, hrow, hrest, hc⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp hc
    have h1 := evalListMap_row_count_le_one (huniq x) hnd hrow
    have ih := evalPairMatrix_rows_spec huniq hnd hrest
    refine ⟨by simp only [List.length_cons, ih.1], fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact h1
    · exact ih.2 r hr'

private theorem evalOuterJoin_false_bind_map_left [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b ts : Schema D}
    (bl : Bag D a) (br : Bag D b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (es' : Exprs D (.row a :: Γ) ts)
    (hnd : (br.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup) :
    let oj := evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
    Outcomes.Rel .refinesRemoveErr
      (oj.bind fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl)))
      (evalBagMap bl fun x => evalEs M (.row x ρ) es') ∧
    ((∀ x y, .error () ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf) →
      (oj.bind fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) =
      evalBagMap bl fun x => evalEs M (.row x ρ) es') := by
  dsimp only
  refine Quotient.inductionOn₂ bl br (fun ls rs hnd => ?_) hnd
  have hndList : (rs.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup := by
    change (Multiset.map (fun y => Row.key (y.select (extractEquiRightCols c).2)) (rs : Bag D b)).Nodup at hnd
    simpa only [Multiset.map_coe, Multiset.coe_nodup] using hnd
  have hoj_ne : (evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
      fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf).Nonempty := by
    rw [evalOuterJoin_ofList]
    have hpm : (evalPairMatrix ls rs fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf).Nonempty := by
      have hne_row : ∀ x, (evalListMap rs fun y =>
          ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (· == some true)).Nonempty := by
        intro x
        clear hnd hndList
        induction rs with
        | nil => exact ⟨.ok [], rfl⟩
        | cons y ys ih =>
          obtain ⟨r1, hr1⟩ := evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c
          obtain ⟨r2, hr2⟩ := ih
          cases r1 with
          | error u => cases u; exact ⟨.error (), .error (), ⟨.error (), hr1, rfl⟩, r2, hr2, rfl⟩
          | ok v =>
            cases r2 with
            | error u => cases u; exact ⟨.error (), .ok (v == some true), ⟨.ok v, hr1, rfl⟩, .error (), hr2, rfl⟩
            | ok bs => exact ⟨.ok ((v == some true) :: bs), .ok (v == some true), ⟨.ok v, hr1, rfl⟩, .ok bs, hr2, rfl⟩
      induction ls with
      | nil => exact ⟨.ok [], rfl⟩
      | cons x xs ih =>
        obtain ⟨r1, hr1⟩ := hne_row x
        obtain ⟨r2, hr2⟩ := ih
        cases r1 with
        | error u => cases u; exact ⟨.error (), .error (), hr1, r2, hr2, rfl⟩
        | ok row =>
          cases r2 with
          | error u => cases u; exact ⟨.error (), .ok row, hr1, .error (), hr2, rfl⟩
          | ok g => exact ⟨.ok (row :: g), .ok row, hr1, .ok g, hr2, rfl⟩
    obtain ⟨g, hg⟩ := hpm
    exact ⟨g.map _, g, hg, rfl⟩
  have hmap_eq : ∀ j,
      .ok j ∈ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) →
      evalBagMap j (fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) =
        evalBagMap (ls : Bag D a) (fun x => evalEs M (.row x ρ) es') := by
    intro j hj
    rw [evalOuterJoin_ofList] at hj
    obtain ⟨g, hg, hgj⟩ := hj
    cases g with
    | error _ => cases hgj
    | ok grid =>
      simp only [Except.map, Except.ok.injEq] at hgj
      subst hgj
      have hspec := evalPairMatrix_rows_spec
        (fun x y₁ y₂ h₁ h₂ => extractEquiRightCols_spec M ρ x y₁ y₂ c h₁ h₂) hndList hg
      have htl := outerJoinRows_false_map_takeLeft rs ls grid hspec.1 hspec.2
      rw [evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
        ← evalBagMap_map _ rowTakeLeft (fun x => evalEs M (.row x ρ) es'), htl]
  constructor
  · intro hnoerr r hr
    have hoj_noerr : .error () ∉ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) := fun herr =>
      hnoerr (Or.inl ⟨rfl, herr⟩)
    obtain ⟨o, ho⟩ := hoj_ne
    cases o with
    | error u => cases u; exact absurd ho hoj_noerr
    | ok j =>
      refine Or.inr ⟨j, ho, ?_⟩
      dsimp only
      rw [hmap_eq j ho]
      exact hr
  · intro hce
    have hoj_noerr : .error () ∉ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) :=
      error_not_mem_evalOuterJoin false _ _ hce
    ext r
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨j, hj, hr⟩)
      · exact absurd herr hoj_noerr
      · dsimp only at hr; rw [hmap_eq j hj] at hr; exact hr
    · intro hr
      obtain ⟨o, ho⟩ := hoj_ne
      cases o with
      | error u => cases u; exact absurd ho hoj_noerr
      | ok j =>
        refine Or.inr ⟨j, ho, ?_⟩
        dsimp only
        rw [hmap_eq j ho]
        exact hr

/-! ## `LEFT JOIN` elimination laws -/

/-- Eliminating a `LEFT OUTER JOIN` under a projection reading only left columns
when the join condition equates a unique key of `r` to left columns is
unconditionally `RefinesRemoveErr`. -/
theorem left_join_elim_unique [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (es' : Exprs D (.row a :: Γ) ts)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2) :
    RefinesRemoveErr C
      (.project (.join .left l r c) (es'.rename (Ren.mapHead Col.inl)))
      (.project l es') := by
  intro M hM ρ hnoerr out hout
  simp only [eval] at hnoerr hout ⊢
  rw [Outcomes.bind_both] at hnoerr ⊢
  have hl_noerr : .error () ∉ eval M ρ l := fun herr =>
    hnoerr (Outcomes.error_mem_both_left (eval_nonempty M ρ r) herr)
  have hr_noerr : .error () ∉ eval M ρ r := fun herr =>
    hnoerr (Outcomes.error_mem_both_right (eval_nonempty M ρ l) herr)
  rcases hout with ⟨rfl, herr⟩ | ⟨bl, hbl, hout⟩
  · exact absurd herr hl_noerr
  · obtain ⟨or_, hor⟩ := eval_nonempty M ρ r
    cases or_ with
    | error u => cases u; exact absurd hor hr_noerr
    | ok br =>
      have hnd := huniq M hM ρ br hor
      have hpair_noerr : .error () ∉ (evalOuterJoin false bl br fun x y =>
          (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
          (fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) :=
        fun herr => hnoerr ⟨.ok bl, hbl, .ok br, hor, herr⟩
      have hrel := (evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd).1 hpair_noerr
      exact ⟨.ok bl, hbl, .ok br, hor, hrel hout⟩

/-- When `r` and `c` are `ErrorFree`, `left_join_elim_unique` upgrades to `Equiv`. -/
theorem left_join_elim_unique_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (es' : Exprs D (.row a :: Γ) ts)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2)
    (hr_ef : Plan.ErrorFree C r) (hc_ef : Expr.ErrorFree C c) :
    Equiv C
      (.project (.join .left l r c) (es'.rename (Ren.mapHead Col.inl)))
      (.project l es') := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  rw [Outcomes.bind_both]
  have hce : ∀ x y, .error () ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
    intro x y herr
    rcases herr with ⟨v, hv, hve⟩
    cases v with
    | error u => cases u; exact hc_ef M hM (.row (Row.append x y) ρ) hv
    | ok _ => cases hve
  ext out
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨bl, hbl, hout⟩)
    · exact Outcomes.error_mem_both_left (eval_nonempty M ρ r) herr
    · obtain ⟨or_, hor⟩ := eval_nonempty M ρ r
      cases or_ with
      | error u => cases u; exact absurd hor (hr_ef M hM ρ)
      | ok br =>
        have hnd := huniq M hM ρ br hor
        refine ⟨.ok bl, hbl, .ok br, hor, ?_⟩
        dsimp only
        rw [(evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd).2 hce]
        exact hout
  · rintro ⟨ol, hol, or_, hor, hout⟩
    cases ol with
    | error u =>
      cases u
      simp only at hout
      subst hout
      exact Or.inl ⟨rfl, hol⟩
    | ok bl =>
      cases or_ with
      | error u => cases u; exact absurd hor (hr_ef M hM ρ)
      | ok br =>
        have hnd := huniq M hM ρ br hor
        dsimp only at hout
        rw [(evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd).2 hce] at hout
        exact Or.inr ⟨bl, hol, hout⟩

/-- Soundness of `leftJoinElimUnique`. -/
theorem leftJoinElimUnique_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : leftJoinElimUnique C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | project p' es =>
    cases p' with
    | join k l r c =>
      cases k with
      | left =>
        simp only [leftJoinElimUnique] at h
        cases hren : es.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren] at h; cases h
        | some es' =>
          simp only [hren] at h
          cases hu : r.uniqueKeys C (extractEquiRightCols c).2 with
          | false => simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hes : es'.rename (Ren.mapHead Col.inl) = es :=
              Exprs.rename_renameOpt pren_dropRight_rightInv es hren
            rw [← hes]
            have huniq := Plan.uniqueKeys_sound hu
            cases href : r.errorFree with
            | true =>
              cases hcef : c.errorFree with
              | true =>
                simp only [Bool.and_true, ↓reduceIte]
                exact left_join_elim_unique_equiv l r c es' huniq
                  (Plan.errorFree_sound href) (Expr.errorFree_sound hcef)
              | false =>
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact left_join_elim_unique l r c es' huniq
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact left_join_elim_unique l r c es' huniq
      | inner | full | semi | anti | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-! ## Foreign-key inner join elimination -/

/-- `Expr.boolLit? = some true` means the expression evaluates to `Outcomes.pure (some true)`
under `map truthOf`. -/
private theorem evalE_boolLit?_true [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {e : Expr D Γ D.boolTy} (h : e.boolLit? = some true) :
    (evalE M ρ e).map truthOf = Outcomes.pure (some true) := by
  cases e with
  | lit v =>
    cases v with
    | none => cases h
    | some b =>
      simp only [Expr.boolLit?, Option.some.injEq] at h
      simp only [evalE, Outcomes.map_pure, truthOf, Option.map_some, h]
  | _ => cases h

/-- If `isEquiPair ca cb e = true` and `x.get ca ≠ none`, then under `Row.append x y`,
`e` evaluates deterministically (and error-free) to `b : Option Bool` with
`b = some true ↔ (x.get ca).map (D.gkey t) = (y.get cb).map (D.gkey t)`. -/
private theorem isEquiPair_spec [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} {t : D.Ty}
    (ca : Col a t) (cb : Col b t) (e : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (he : isEquiPair ca cb e = true) (x : Row D a) (hx : x.get ca ≠ none) (y : Row D b) :
    ∃ v : Option Bool,
      (evalE M (.row (Row.append x y) ρ) e).map truthOf = Outcomes.pure v ∧
      (v = some true ↔ (x.get ca).map (D.gkey t) = (y.get cb).map (D.gkey t)) := by
  cases e with
  | eq e₁ e₂ =>
    rename_i t'
    simp only [isEquiPair] at he
    split at he
    · rename_i ht'
      subst ht'
      cases he₁ : e₁.asHeadCol? with
      | none => simp only [he₁] at he; cases he
      | some c₁ =>
        cases he₂ : e₂.asHeadCol? with
        | none => simp only [he₁, he₂] at he; cases he
        | some c₂ =>
          simp only [he₁, he₂, Bool.and_eq_true, Bool.or_eq_true] at he
          have h1eq := expr_asHeadCol?_eq he₁
          have h2eq := expr_asHeadCol?_eq he₂
          subst h1eq; subst h2eq
          have hpair : (c₁ = Col.inl ca ∧ c₂ = Col.inr cb) ∨ (c₁ = Col.inr cb ∧ c₂ = Col.inl ca) := by
            rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Col.eq_of_sameAs c₁ _ h1, Col.eq_of_sameAs c₂ _ h2⟩
            · exact Or.inr ⟨Col.eq_of_sameAs c₁ _ h1, Col.eq_of_sameAs c₂ _ h2⟩
          have hcomm : (evalE M (.row (Row.append x y) ρ) (.eq (.var (.here c₁)) (.var (.here c₂)))).map truthOf =
              (evalE M (.row (Row.append x y) ρ) (.eq (.var (.here (Col.inl ca))) (.var (.here (Col.inr cb))))).map truthOf := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact evalE_eq_comm_sym M ρ he.1 _ _ _
          rw [hcomm]
          simp only [evalE, Valuation.lookup, Row.get_append_inl, Row.get_append_inr,
            Outcomes.both_pure_left, Outcomes.bind_pure]
          cases hxv : x.get ca with
          | none => exact absurd hxv hx
          | some vx =>
            cases hyv : y.get cb with
            | none =>
              dsimp only
              rw [Outcomes.map_pure]
              refine ⟨none, rfl, ?_⟩
              simp only [Option.map_some, Option.map_none, reduceCtorEq]
            | some vy =>
              dsimp only
              rw [LawfulDialect.eqIsKeyEq_spec t' he.1 vx vy]
              simp only [Except.map, Outcomes.ofExcept]
              change ∃ v, Outcomes.map truthOf (Outcomes.pure (ofTruth (some (decide (D.gkey t' vx = D.gkey t' vy))))) = Outcomes.pure v ∧ _
              rw [Outcomes.map_pure, truthOf_ofTruth]
              refine ⟨some (decide (D.gkey t' vx = D.gkey t' vy)), rfl, ?_⟩
              simp only [Option.some.injEq, decide_eq_true_eq, Option.map_some]
    · cases he
  | _ => cases he

/-- If `matchesExactFKCond chCols paCols c = true` and `Row.allNotNull (x.select chCols) = true`,
then under `Row.append x y`, `c` evaluates deterministically (and error-free) to `v : Option Bool`
with `v = some true ↔ Row.key (x.select chCols) = Row.key (y.select paCols)`. -/
private theorem matchesExactFKCond_spec [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} :
    {ks : Schema D} → (chCols : Cols a ks) → (paCols : Cols b ks) →
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) →
    matchesExactFKCond chCols paCols c = true →
    (x : Row D a) → Row.allNotNull (x.select chCols) = true → (y : Row D b) →
    ∃ v : Option Bool,
      (evalE M (.row (Row.append x y) ρ) c).map truthOf = Outcomes.pure v ∧
      (v = some true ↔ Row.key (x.select chCols) = Row.key (y.select paCols))
  | [], .nil, .nil, c, hc, x, _, y => by
    simp only [matchesExactFKCond, beq_iff_eq] at hc
    exact ⟨some true, evalE_boolLit?_true M (.row (Row.append x y) ρ) hc, by simp [Row.select, Row.key]⟩
  | _, .cons ca .nil, .cons cb .nil, c, hc, x, hnn, y => by
    have hx : x.get ca ≠ none := by
      simp only [Row.select, Row.allNotNull, Bool.and_true] at hnn
      cases h : x.get ca with
      | none => rw [h] at hnn; cases hnn
      | some _ => simp
    cases c with
    | and e₁ e₂ =>
      simp only [matchesExactFKCond, isEquiPair, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨v₁, hv₁, hiff₁⟩ := isEquiPair_spec M ρ ca cb e₁ hc.1 x hx y
      have hv₂ := evalE_boolLit?_true M (.row (Row.append x y) ρ) hc.2
      rw [evalE_and_map_truthOf, hv₁, hv₂, Outcomes.both_pure_left, Outcomes.bind_pure]
      refine ⟨kleeneAnd v₁ (some true), rfl, ?_⟩
      simp only [Row.select, Row.key, HList.cons.injEq, and_true, ← hiff₁]
      cases v₁ with
      | none => simp [kleeneAnd]
      | some b₁ => cases b₁ <;> simp [kleeneAnd]
    | eq e₁ e₂ =>
      simp only [matchesExactFKCond, Bool.or_false] at hc
      obtain ⟨v, hv, hiff⟩ := isEquiPair_spec M ρ ca cb (.eq e₁ e₂) hc x hx y
      refine ⟨v, hv, ?_⟩
      simp only [Row.select, Row.key, HList.cons.injEq, and_true]
      exact hiff
    | var _ | lit _ | call _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _ | isNull _ | notDistinct _ _
    | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
      simp only [matchesExactFKCond, isEquiPair, Bool.or_self, Bool.false_eq_true] at hc
  | _, .cons ca (.cons ca' cas'), .cons cb (.cons cb' cbs'), .and e₁ e₂, hc, x, hnn, y => by
    simp only [matchesExactFKCond, Bool.and_eq_true] at hc
    simp only [Row.select, Row.allNotNull, Bool.and_eq_true] at hnn
    have hx : x.get ca ≠ none := by
      cases h : x.get ca with
      | none => rw [h] at hnn; cases hnn.1
      | some _ => simp
    obtain ⟨v₁, hv₁, hiff₁⟩ := isEquiPair_spec M ρ ca cb e₁ hc.1 x hx y
    obtain ⟨v₂, hv₂, hiff₂⟩ := matchesExactFKCond_spec M ρ (.cons ca' cas') (.cons cb' cbs') e₂ hc.2 x
      (by simp only [Row.select, Row.allNotNull, Bool.and_eq_true]; exact hnn.2) y
    rw [evalE_and_map_truthOf, hv₁, hv₂, Outcomes.both_pure_left, Outcomes.bind_pure]
    refine ⟨kleeneAnd v₁ v₂, rfl, ?_⟩
    simp only [Row.select, Row.key, HList.cons.injEq] at hiff₂ ⊢
    rw [← hiff₁, ← hiff₂]
    cases v₁ with
    | none =>
      cases v₂ with
      | none => simp [kleeneAnd]
      | some b₂ => cases b₂ <;> simp [kleeneAnd]
    | some b₁ =>
      cases b₁ with
      | false =>
        cases v₂ with
        | none => simp [kleeneAnd]
        | some b₂ => cases b₂ <;> simp [kleeneAnd]
      | true =>
        cases v₂ with
        | none => simp [kleeneAnd]
        | some b₂ => cases b₂ <;> simp [kleeneAnd]
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .var _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .lit _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .call _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .or _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .not _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .ite _ _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .coalesce _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .isNull _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .eq _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .notDistinct _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .scalar _ _, hc, _, _, _ => by cases hc
  | _, .cons _ (.cons _ _), .cons _ (.cons _ _), .quant _ _ _, hc, _, _, _ => by cases hc

/-- For a single `x` matching a unique element `y₀` in `br`, filtering `br.map (Row.append x ·)`
by a deterministic predicate satisfied iff `y` has `y₀`'s key yields `Outcomes.pure {Row.append x y₀}`. -/
private theorem evalBagFilter_row_unique_match {a b : Schema D} {β : Type}
    (x : Row D a) (br : Bag D b) (f : Row D b → β) (k : β)
    (pc : Row D (a ++ b) → Outcomes (Option Bool))
    (hnd : (br.map f).Nodup)
    (hex : ∃ y₀ ∈ br, f y₀ = k)
    (hdet : ∀ y ∈ br, ∃ v : Option Bool, pc (Row.append x y) = Outcomes.pure v ∧ (v = some true ↔ f y = k)) :
    ∃ y₀ ∈ br, evalBagFilter (br.map (Row.append x ·)) pc = Outcomes.pure {Row.append x y₀} := by
  obtain ⟨y₀, hy₀, hfy₀⟩ := hex
  refine ⟨y₀, hy₀, ?_⟩
  obtain ⟨br', hbr⟩ := Multiset.exists_cons_of_mem hy₀
  rw [hbr] at hnd hdet ⊢
  rw [Multiset.map_cons, Multiset.nodup_cons] at hnd
  rw [Multiset.map_cons]
  have hadd : (Row.append x y₀ ::ₘ br'.map (Row.append x ·)) =
      {Row.append x y₀} + br'.map (Row.append x ·) := rfl
  rw [hadd]
  have hne_all : ∀ xy, (pc xy).Nonempty → True := fun _ _ => trivial
  -- Evaluate directly via `evalBagFilter_ofList` on `y₀ :: br'.toList`.
  have h0 : ∃ v₀, pc (Row.append x y₀) = Outcomes.pure v₀ ∧ v₀ = some true := by
    obtain ⟨v₀, hv₀, hiff⟩ := hdet y₀ (Multiset.mem_cons_self y₀ br')
    exact ⟨v₀, hv₀, hiff.mpr hfy₀⟩
  obtain ⟨v₀, hv₀, rfl⟩ := h0
  have hrest : ∀ y ∈ br', ∃ v, pc (Row.append x y) = Outcomes.pure v ∧ v ≠ some true := by
    intro y hy
    obtain ⟨v, hv, hiff⟩ := hdet y (Multiset.mem_cons_of_mem hy)
    refine ⟨v, hv, fun htrue => ?_⟩
    have hf := hiff.mp htrue
    rw [← hfy₀] at hf
    exact hnd.1 (Multiset.mem_map.mpr ⟨y, hy, hf⟩)
  -- Prove by induction on `br'` that `evalBagFilter (br'.map (Row.append x ·)) pc = Outcomes.pure 0`.
  have hbr'_zero : evalBagFilter (br'.map (Row.append x ·)) pc = Outcomes.pure 0 := by
    clear hnd hfy₀ hy₀ hbr hadd hne_all hv₀ hdet
    induction br' using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero]
      rw [← Multiset.coe_nil, evalBagFilter_ofList]
      simp only [evalListFilter, Outcomes.map_pure]
    | @cons y s ih =>
      obtain ⟨v, hv, hne⟩ := hrest y (Multiset.mem_cons_self y s)
      have ih' := ih fun z hz => hrest z (Multiset.mem_cons_of_mem hz)
      refine Quotient.inductionOn s (fun ys => ?_) ih'
      intro ih''
      change evalBagFilter (((Row.append x y) :: ys.map (Row.append x ·) : List _) : Multiset _) pc = Outcomes.pure 0
      rw [evalBagFilter_ofList]
      simp only [evalListFilter, hv, Outcomes.both_pure_left]
      have hsub : (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList = Outcomes.pure 0 := by
        rw [← evalBagFilter_ofList]; exact ih''
      have hlist : evalListFilter (ys.map (Row.append x ·)) pc = Outcomes.pure [] := by
        ext r
        simp only [Outcomes.pure, Set.mem_singleton_iff]
        constructor
        · intro hr
          have hmem : r.map Multiset.ofList ∈ Outcomes.pure (0 : Bag D (a ++ b)) :=
            hsub ▸ ⟨r, hr, rfl⟩
          cases r with
          | error _ => cases hmem
          | ok l =>
            simp only [Except.map, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hmem
            have : l = [] := by simpa using hmem
            subst this; rfl
        · rintro rfl
          have hmem : (.ok 0 : Except Unit (Bag D (a ++ b))) ∈
              (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList := by
            rw [hsub]; rfl
          obtain ⟨r', hr', hr'eq⟩ := hmem
          cases r' with
          | error _ => cases hr'eq
          | ok l =>
            simp only [Except.map, Except.ok.injEq] at hr'eq
            have : l = [] := by simpa using hr'eq.symm
            subst this; exact hr'
      rw [hlist, Outcomes.bind_pure]
      simp only [hne, ↓reduceIte, Outcomes.map_pure]
      rfl
  refine Quotient.inductionOn br' (fun ys => ?_) hbr'_zero
  intro hys
  change evalBagFilter (((Row.append x y₀) :: ys.map (Row.append x ·) : List _) : Multiset _) pc = _
  rw [evalBagFilter_ofList]
  simp only [evalListFilter, hv₀, Outcomes.both_pure_left, ↓reduceIte]
  have hsub : (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList = Outcomes.pure 0 := by
    rw [← evalBagFilter_ofList]; exact hys
  have hlist : evalListFilter (ys.map (Row.append x ·)) pc = Outcomes.pure [] := by
    ext r
    simp only [Outcomes.pure, Set.mem_singleton_iff]
    constructor
    · intro hr
      have hmem : r.map Multiset.ofList ∈ Outcomes.pure (0 : Bag D (a ++ b)) :=
        hsub ▸ ⟨r, hr, rfl⟩
      cases r with
      | error _ => cases hmem
      | ok l =>
        simp only [Except.map, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hmem
        have : l = [] := by simpa using hmem
        subst this; rfl
    · rintro rfl
      have hmem : (.ok 0 : Except Unit (Bag D (a ++ b))) ∈
          (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList := by
        rw [hsub]; rfl
      obtain ⟨r', hr', hr'eq⟩ := hmem
      cases r' with
      | error _ => cases hr'eq
      | ok l =>
        simp only [Except.map, Except.ok.injEq] at hr'eq
        have : l = [] := by simpa using hr'eq.symm
        subst this; exact hr'
  rw [hlist, Outcomes.bind_pure, Outcomes.map_pure]
  rfl

/-- If `Cols.allP (Constraint.tableColNotNull C t) cols = true` and `M ⊨ C`, then
every row of `t` has `Row.allNotNull (r.select cols) = true`. -/
private theorem allNotNull_of_tableColNotNull [LawfulDialect D] {C : List (Constraint D)}
    {t : Table D} {M : Model D} (hM : M ⊨ C) {r : Row D t.schema}
    (hr : r ∈ (M.db.rows t : Bag D t.schema)) :
    {ks : Schema D} → (cols : Cols t.schema ks) →
    cols.allP (Constraint.tableColNotNull C t) = true →
    Row.allNotNull (r.select cols) = true
  | _, .nil, _ => rfl
  | _, .cons c cs, h => by
    simp only [Cols.allP, Bool.and_eq_true] at h
    have hrc : r.get c ≠ none := tableColNotNull_sound hM t c h.1 r hr
    simp only [Row.select, Row.allNotNull, Bool.and_eq_true]
    exact ⟨Option.isSome_iff_ne_none.mpr hrc, allNotNull_of_tableColNotNull hM hr cs h.2⟩

/-- Every row produced by a plan `p` with `p.subsetOfScan = some ⟨t, hsch⟩`
belongs to the base table `t`. -/
theorem Plan.subsetOfScan_mem {Γ : Ctx D} :
    {s : Schema D} → {p : Plan D Γ s} →
    {t : Table D} → {hsch : t.schema = s} → p.subsetOfScan = some ⟨t, hsch⟩ →
    ∀ (M : Model D) (ρ : Valuation D Γ) (b : Bag D s),
      .ok b ∈ eval M ρ p → ∀ x ∈ b, x ∈ (hsch ▸ (M.db.rows t : Bag D t.schema))
  | _, .scan t', t, hsch, h => by
    simp only [Plan.subsetOfScan, Option.some.injEq, Subtype.mk.injEq] at h
    subst h
    intro M ρ b hb x hx
    simp only [eval, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hb
    subst hb
    exact hx
  | _, .filter p' e, t, hsch, h => by
    intro M ρ b hb x hx
    simp only [Plan.subsetOfScan] at h
    simp only [eval, Outcomes.bind, Set.mem_ofPred_eq] at hb
    rcases hb with ⟨hbad, _⟩ | ⟨b', hb', hflt⟩
    · cases hbad
    · have hmem : x ∈ b' := by
        obtain ⟨xs, rfl, hxs⟩ := hflt
        obtain ⟨ys, hys, hyeq⟩ := Outcomes.ok_mem_map.mp hxs
        have hsub : ∀ z ∈ ys, z ∈ xs := by
          clear hxs hyeq hx hb' h
          induction xs generalizing ys with
          | nil =>
            simp only [evalListFilter, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hys
            subst hys; intro _ hz; cases hz
          | cons a as iha =>
            simp only [evalListFilter] at hys
            obtain ⟨ra, _, rb, hrb, hr⟩ := hys
            cases ra with
            | error u => cases u; cases hr
            | ok va =>
              cases rb with
              | error u => cases u; cases hr
              | ok ys' =>
                simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hr
                subst hr
                intro z hz
                split at hz
                · rcases List.mem_cons.mp hz with rfl | hrest
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem a (iha ys' hrb z hrest)
                · exact List.mem_cons_of_mem a (iha ys' hrb z hz)
        rw [hyeq] at hx
        exact Multiset.mem_coe.mpr (hsub x (Multiset.mem_coe.mp hx))
      exact Plan.subsetOfScan_mem h M ρ b' hb' x hmem
  | _, .distinct p', t, hsch, h => by
    intro M ρ b hb x hx
    simp only [Plan.subsetOfScan] at h
    simp only [eval, Outcomes.bind, Set.mem_ofPred_eq] at hb
    rcases hb with ⟨hbad, _⟩ | ⟨b', hb', hd⟩
    · cases hbad
    · obtain ⟨out, hout, houteq⟩ := hd
      cases houteq
      exact Plan.subsetOfScan_mem h M ρ b' hb' x (hout.1 x hx)
  | _, .values _, _, _, h | _, .project _ _, _, _, h | _, .join _ _ _ _, _, _, h
  | _, .setOp _ _ _ _, _, _, h | _, .limit _ _ _ _, _, _, h | _, .aggregate _ _ _, _, _, h
  | _, .window _ _, _, _, h | _, .depJoin _ _ _ _, _, _, h | _, .letRel _ _, _, _, h
  | _, .letRec _ _ _ _, _, _, h | _, .relRef _, _, _, h | _, .opaquePlan _ _, _, _, h =>
    nomatch h

/-- Eliminating an inner join `l ⋈[c] parent` under a projection reading only
left columns when `l` produces a subset of `child`, `C` has a `NOT NULL` foreign
key from `child` to a unique key of `parent`, and `c` is the exact equi-join on
those columns is `Equiv`. -/
theorem inner_join_elim_fk [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} (child parent : Table D) (l : Plan D Γ child.schema) {ks : Schema D}
    (chCols : Cols child.schema ks) (paCols : Cols parent.schema ks)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy)
    (es' : Exprs D (.row child.schema :: Γ) ts)
    (hl_sub : ∀ M ρ b, .ok b ∈ eval M ρ l → ∀ x ∈ b, x ∈ (M.db.rows child : Bag D child.schema))
    (hfk : ∀ M, M ⊨ C → ∀ x ∈ (M.db.rows child : Bag D child.schema),
      Row.allNotNull (x.select chCols) = true →
      ∃ y ∈ (M.db.rows parent : Bag D parent.schema),
        Row.key (x.select chCols) = Row.key (y.select paCols))
    (huniq : Plan.UniqueKeys C (Plan.scan (Γ := Γ) parent) paCols)
    (hnn : ∀ M, M ⊨ C → ∀ x ∈ (M.db.rows child : Bag D child.schema),
      Row.allNotNull (x.select chCols) = true)
    (hcond : matchesExactFKCond chCols paCols c = true) :
    Equiv C
      (.project (.join .inner l (.scan parent) c) (es'.rename (Ren.mapHead Col.inl)))
      (.project l es') := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval, Outcomes.both_pure_right, Outcomes.bind_assoc]
  refine Outcomes.bind_congr_mem fun bl hbl => ?_
  let br : Bag D parent.schema := (M.db.rows parent : Bag D parent.schema)
  let pc : Row D (child.schema ++ parent.schema) → Outcomes (Option Bool) :=
    fun xy => (evalE M (.row xy ρ) c).map truthOf
  have hnd : (br.map fun y => Row.key (y.select paCols)).Nodup :=
    huniq M hM ρ br rfl
  have hrow_match : ∀ x ∈ bl,
      ∃ y₀ ∈ br, evalBagFilter (br.map (Row.append x ·)) pc = Outcomes.pure {Row.append x y₀} := by
    intro x hx
    have hx_ch : x ∈ (M.db.rows child : Bag D child.schema) := hl_sub M ρ bl hbl x hx
    have hxnn := hnn M hM x hx_ch
    obtain ⟨y, hy, hky⟩ := hfk M hM x hx_ch hxnn
    exact evalBagFilter_row_unique_match x br (fun y => Row.key (y.select paCols))
      (Row.key (x.select chCols)) pc hnd ⟨y, hy, hky.symm⟩
      (fun y _ => by
        obtain ⟨v, hv, hiff⟩ := matchesExactFKCond_spec M ρ chCols paCols c hcond x hxnn y
        exact ⟨v, hv, hiff.trans eq_comm⟩)
  have hjoin_pure_gen : ∀ (b : Bag D child.schema),
      (∀ x ∈ b, ∃ y₀ ∈ br, evalBagFilter (br.map (Row.append x ·)) pc = Outcomes.pure {Row.append x y₀}) →
      ∃ out : Bag D (child.schema ++ parent.schema),
        evalBagFilter ((b.product br).map fun xy => Row.append xy.1 xy.2) pc = Outcomes.pure out ∧
        out.map rowTakeLeft = b := by
    have hne : ∀ xy, (pc xy).Nonempty := fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c
    intro b
    induction b using Multiset.induction_on with
    | empty =>
      intro _
      refine ⟨0, ?_, by simp⟩
      have hz : ((0 : Bag D child.schema).product br) = 0 := Multiset.zero_product br
      rw [hz, Multiset.map_zero]
      rw [← Multiset.coe_nil, evalBagFilter_ofList]
      simp only [evalListFilter, Outcomes.map_pure]
    | @cons x bl' ih =>
      intro hrm
      obtain ⟨y₀, _, hy₀⟩ := hrm x (Multiset.mem_cons_self x bl')
      obtain ⟨out', hout', htl'⟩ := ih fun z hz => hrm z (Multiset.mem_cons_of_mem hz)
      have hprod : (((x ::ₘ bl').product br).map fun xy => Row.append xy.1 xy.2) =
          br.map (Row.append x ·) + ((bl'.product br).map fun xy => Row.append xy.1 xy.2) := by
        change ((x ::ₘ bl') ×ˢ br).map (fun xy => Row.append xy.1 xy.2) = _
        rw [Multiset.cons_product, Multiset.map_add, Multiset.map_map]
        rfl
      rw [hprod, evalBagFilter_add _ _ hne, hy₀, hout', Outcomes.both_pure_left, Outcomes.bind_pure]
      refine ⟨{Row.append x y₀} + out', rfl, ?_⟩
      rw [Multiset.map_add, Multiset.map_singleton, rowTakeLeft_append, htl']
      rfl
  obtain ⟨out, hout, htl⟩ := hjoin_pure_gen bl hrow_match
  change evalBagMap bl (fun x => evalEs M (.row x ρ) es') =
    (evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) pc).bind
      (fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl)))
  rw [hout, Outcomes.bind_pure]
  rw [evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
    ← evalBagMap_map out rowTakeLeft (fun x => evalEs M (.row x ρ) es'), htl]

/-- Soundness of `innerJoinElimFK`. -/
theorem innerJoinElimFK_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : innerJoinElimFK C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | project p' es =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        cases r with
        | scan parent =>
          simp only [innerJoinElimFK] at h
          cases hsub : l.subsetOfScan with
          | none => simp only [hsub] at h; cases h
          | some ch =>
            rcases ch with ⟨child, hsch⟩
            subst hsch
            simp only [hsub] at h
            cases hren : es.renameOpt (PRen.mapHead Col.dropRight) with
            | none => simp only [hren] at h; cases h
            | some es' =>
              simp only [hren] at h
              cases hfk : hasEliminableFK C child parent c with
              | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                simp only [hfk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hes : es'.rename (Ren.mapHead Col.inl) = es :=
                  Exprs.rename_renameOpt pren_dropRight_rightInv es hren
                rw [← hes]
                unfold hasEliminableFK at hfk
                obtain ⟨cn, hcn_mem, hcn⟩ := List.any_eq_true.mp hfk
                cases cn with
                | foreignKey ch pa chCols paCols =>
                  dsimp only at hcn
                  split at hcn
                  · rename_i hch
                    subst hch
                    split at hcn
                    · rename_i hpa
                      subst hpa
                      simp only [Bool.and_eq_true] at hcn
                      exact inner_join_elim_fk ch pa l chCols paCols c es'
                        (Plan.subsetOfScan_mem hsub)
                        (fun M hM => hM _ hcn_mem)
                        (Plan.uniqueKeys_sound (p := Plan.scan (Γ := Γ) pa) hcn.1.1)
                        (fun M hM x hx => allNotNull_of_tableColNotNull hM hx chCols hcn.1.2)
                        hcn.2
                    · cases hcn
                  · cases hcn
                | notNull _ _ => cases hcn
                | unique _ _ _ => cases hcn
                | primaryKey _ _ => cases hcn
        | _ => cases h
      | left | full | semi | anti | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-! ## `LEFT JOIN` → `INNER JOIN` strength reduction via `NOT NULL` FK -/

/-- If `y ∈ rs` and `p x y = Outcomes.pure (some true)`, then any outcome list
`ms` of `evalListMap rs (fun y => (p x y).map (y, ·))` contains `(y, some true)`. -/
private theorem mem_evalListMap_pair_of_pure {a b : Schema D}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {x : Row D a} {y : Row D b}
    (hy_true : p x y = Outcomes.pure (some true)) :
    ∀ {rs : List (Row D b)} {ms : List (Row D b × Option Bool)},
      y ∈ rs →
      .ok ms ∈ evalListMap rs (fun r => (p x r).map (r, ·)) →
      (y, some true) ∈ ms
  | [], _, hy, _ => nomatch hy
  | r :: rs, ms, hy, hms => by
    simp only [evalListMap] at hms
    obtain ⟨ra, hra, rb, hrb, hr⟩ := hms
    cases ra with
    | error u => cases u; cases hr
    | ok pr =>
      cases rb with
      | error u => cases u; cases hr
      | ok ms' =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hr
        subst hr
        rcases List.mem_cons.mp hy with rfl | hrest
        · rw [hy_true, Outcomes.map_pure] at hra
          have heq := Outcomes.ok_mem_pure.mp hra
          subst heq
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem pr (mem_evalListMap_pair_of_pure hy_true hrest hrb)

/-- When every row `x ∈ bl` matches at least one row `y ∈ br` under `p`
(`p x y = Outcomes.pure (some true)`), `evalPerLeftRow .left` equals
`evalPerLeftRow .inner`. -/
private theorem evalPerLeftRow_left_eq_inner_of_all_match {a b : Schema D}
    (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool))
    (hmatch : ∀ x ∈ bl, ∃ y ∈ br, p x y = Outcomes.pure (some true)) :
    evalPerLeftRow .left bl (fun _ => Outcomes.pure br) p =
      evalPerLeftRow .inner bl (fun _ => Outcomes.pure br) p := by
  simp only [evalPerLeftRow_eq]
  congr 1
  refine evalBagMap_congr fun x hx => ?_
  obtain ⟨y, hy, hy_true⟩ := hmatch x hx
  simp only [perLeftRow, Outcomes.bind_pure]
  ext r
  simp only [overLists, Set.mem_ofPred_eq]
  have hrow : ∀ (rs : List (Row D b)), (rs : Bag D b) = br →
      (evalListMap rs fun r => (p x r).map (r, ·)).bind
          (fun ms => Outcomes.ofExcept ((DepKind.joinRows .left x ms).map Multiset.ofList)) =
        (evalListMap rs fun r => (p x r).map (r, ·)).bind
          (fun ms => Outcomes.ofExcept ((DepKind.joinRows .inner x ms).map Multiset.ofList)) := by
    intro rs hrs
    refine Outcomes.bind_congr_mem fun ms hms => ?_
    have hyrs : y ∈ rs := Multiset.mem_coe.mp (hrs.symm ▸ hy)
    have hmem : (y, some true) ∈ ms := mem_evalListMap_pair_of_pure hy_true hyrs hms
    have hflt_mem : (y, some true) ∈ ms.filter (·.2 == some true) :=
      List.mem_filter.mpr ⟨hmem, rfl⟩
    simp only [DepKind.joinRows]
    cases hflt : ms.filter (·.2 == some true) with
    | nil => rw [hflt] at hflt_mem; cases hflt_mem
    | cons _ _ => rfl
  constructor
  · rintro ⟨rs, hrs, h⟩
    rw [hrow rs hrs] at h
    exact ⟨rs, hrs, h⟩
  · rintro ⟨rs, hrs, h⟩
    rw [← hrow rs hrs] at h
    exact ⟨rs, hrs, h⟩

/-- Strength-reducing `l ⟕[c] parent` to `l ⋈[c] parent` when `l` produces a
subset of `child`, `C` has a `NOT NULL` foreign key from `child` to `parent`,
and `c` is the exact equi-join on those columns is `Equiv`. -/
theorem left_join_to_inner_fk [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (child parent : Table D) (l : Plan D Γ child.schema) {ks : Schema D}
    (chCols : Cols child.schema ks) (paCols : Cols parent.schema ks)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy)
    (hl_sub : ∀ M ρ b, .ok b ∈ eval M ρ l → ∀ x ∈ b, x ∈ (M.db.rows child : Bag D child.schema))
    (hfk : ∀ M, M ⊨ C → ∀ x ∈ (M.db.rows child : Bag D child.schema),
      Row.allNotNull (x.select chCols) = true →
      ∃ y ∈ (M.db.rows parent : Bag D parent.schema),
        Row.key (x.select chCols) = Row.key (y.select paCols))
    (hnn : ∀ M, M ⊨ C → ∀ x ∈ (M.db.rows child : Bag D child.schema),
      Row.allNotNull (x.select chCols) = true)
    (hcond : matchesExactFKCond chCols paCols c = true) :
    Equiv C (.join .left l (.scan parent) c) (.join .inner l (.scan parent) c) := by
  intro M hM ρ
  show eval M ρ (.join .inner l (.scan parent) c) = eval M ρ (.join .left l (.scan parent) c)
  simp only [eval, Outcomes.both_pure_right]
  refine Outcomes.bind_congr_mem fun bl hbl => ?_
  rw [evalOuterJoin_false_eq, evalBagFilter_product_eq bl _ fun _ =>
    evalE_map_truthOf_nonempty M _ c]
  refine (evalPerLeftRow_left_eq_inner_of_all_match bl _ _ fun x hx => ?_).symm
  have hx_ch : x ∈ (M.db.rows child : Bag D child.schema) := hl_sub M ρ bl hbl x hx
  have hxnn := hnn M hM x hx_ch
  obtain ⟨y, hy, hky⟩ := hfk M hM x hx_ch hxnn
  refine ⟨y, hy, ?_⟩
  obtain ⟨v, hv, hiff⟩ := matchesExactFKCond_spec M ρ chCols paCols c hcond x hxnn y
  rw [hv, hiff.mpr hky]

/-- Soundness of `leftJoinToInnerFK`. -/
theorem leftJoinToInnerFK_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : leftJoinToInnerFK C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | left =>
      cases r with
      | scan parent =>
        simp only [leftJoinToInnerFK] at h
        cases hsub : l.subsetOfScan with
        | none => simp only [hsub] at h; cases h
        | some ch =>
          rcases ch with ⟨child, hsch⟩
          subst hsch
          simp only [hsub] at h
          cases hfk : hasMatchingFK C child parent c with
          | false => simp only [hfk, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hfk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold hasMatchingFK at hfk
            obtain ⟨cn, hcn_mem, hcn⟩ := List.any_eq_true.mp hfk
            cases cn with
            | foreignKey ch pa chCols paCols =>
              dsimp only at hcn
              split at hcn
              · rename_i hch
                subst hch
                split at hcn
                · rename_i hpa
                  subst hpa
                  simp only [Bool.and_eq_true] at hcn
                  exact left_join_to_inner_fk ch pa l chCols paCols c
                    (Plan.subsetOfScan_mem hsub)
                    (fun M hM => hM _ hcn_mem)
                    (fun M hM x hx => allNotNull_of_tableColNotNull hM hx chCols hcn.1)
                    hcn.2
                · cases hcn
              · cases hcn
            | notNull _ _ => cases hcn
            | unique _ _ _ => cases hcn
            | primaryKey _ _ => cases hcn
      | _ => cases h
    | inner | full | semi | anti | antiNA | mark | mark2 | single => cases h
  | _ => cases h

/-! ## `INNER JOIN` with unique right key → `SEMI` join, and `LEFT JOIN ... IS NULL` → `ANTI` join -/

/-- Mapping `f` over a bag of lists of bags commutes with `evalBagMap` and `Multiset.join`. -/
private theorem evalBagMap_map_join {α β γ : Type} (b : Multiset α)
    (F : α → Outcomes (Multiset β)) (g : β → γ) :
    ((evalBagMap b F).map Multiset.join).map (Multiset.map g) =
      (evalBagMap b fun x => (F x).map (Multiset.map g)).map Multiset.join := by
  refine Quotient.inductionOn b fun xs => ?_
  change ((evalBagMap (xs : Multiset α) F).map Multiset.join).map (Multiset.map g) =
    (evalBagMap (xs : Multiset α) fun x => (F x).map (Multiset.map g)).map Multiset.join
  rw [evalBagMap_ofList, evalBagMap_ofList, Outcomes.map_map, Outcomes.map_map, Outcomes.map_map]
  have hlm : ∀ (ys : List α),
      (evalListMap ys fun x => (F x).map (Multiset.map g)) =
        (evalListMap ys F).map (List.map (Multiset.map g)) := by
    intro ys
    induction ys with
    | nil => simp only [evalListMap, Outcomes.map_pure, List.map_nil]
    | cons y ys ih =>
      simp only [evalListMap, ih, Outcomes.both_map_left, Outcomes.both_map_right,
        Outcomes.map_both, Outcomes.map_pure, List.map_cons]
  rw [hlm xs, Outcomes.map_map]
  congr 1; funext bs
  simp only [Function.comp_apply, Multiset.map_join, Multiset.map_coe]

/-- When `ms` is produced by `evalListMap rs (fun y => (p x y).map (y, ·))`,
every `(y, v) ∈ ms` satisfies `y ∈ rs` and `.ok v ∈ p x y`, and `ms.map Prod.fst = rs`. -/
private theorem evalListMap_pair_spec {a b : Schema D}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {x : Row D a} :
    ∀ {rs : List (Row D b)} {ms : List (Row D b × Option Bool)},
      .ok ms ∈ evalListMap rs (fun y => (p x y).map (y, ·)) →
      ms.map Prod.fst = rs ∧ ∀ m ∈ ms, .ok m.2 ∈ p x m.1
  | [], _, hms => by
    simp only [evalListMap, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hms
    subst hms
    exact ⟨rfl, fun _ h => nomatch h⟩
  | r :: rs, ms, hms => by
    simp only [evalListMap] at hms
    obtain ⟨ra, hra, rb, hrb, hr⟩ := hms
    cases ra with
    | error u => cases u; cases hr
    | ok pr =>
      cases rb with
      | error u => cases u; cases hr
      | ok ms' =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hr
        subst hr
        obtain ⟨v, hv, hpr⟩ := Outcomes.ok_mem_map.mp hra
        subst hpr
        obtain ⟨hmap, hmem⟩ := evalListMap_pair_spec hrb
        refine ⟨congrArg (r :: ·) hmap, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hv
        · exact hmem m hrest

/-- Converting an inner join under a left-only projection into a semi-join when
the join condition equates a unique key of `r` to left columns is unconditionally
`Equiv`: `π[es](l ⋈[c] r) ≡ π[es'](l ⋉[c] r)`. -/
theorem inner_join_unique_to_semi [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (es' : Exprs D (.row a :: Γ) ts)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2) :
    Equiv C
      (.project (.join .inner l r c) (es'.rename (Ren.mapHead Col.inl)))
      (.project (.join .semi l r c) es') := by
  intro M hM ρ
  show eval M ρ (.project (.join .semi l r c) es') =
    eval M ρ (.project (.join .inner l r c) (es'.rename (Ren.mapHead Col.inl)))
  simp only [eval, Outcomes.bind_both]
  refine Outcomes.both_congr_mem fun bl br _ hbr => ?_
  rw [evalBagFilter_product_eq bl br fun _ => evalE_map_truthOf_nonempty M _ c]
  have hproj : ∀ (o : Outcomes (Bag D (a ++ b))),
      o.bind (fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) =
      (o.map (Multiset.map rowTakeLeft)).bind fun j => evalBagMap j fun x => evalEs M (.row x ρ) es' := by
    intro o
    rw [Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun j _ => ?_
    rw [evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
      ← evalBagMap_map j rowTakeLeft (fun x => evalEs M (.row x ρ) es')]
  rw [hproj]
  congr 1
  symm
  simp only [evalPerLeftRow_eq]
  rw [evalBagMap_map_join]
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  simp only [perLeftRow, Outcomes.bind_pure]
  have hnd : (br.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup :=
    huniq M hM ρ br hbr
  ext res
  have hrow : ∀ (rs : List (Row D b)), (rs : Bag D b) = br →
      ((evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .inner x ms).map Multiset.ofList)).map
          (Multiset.map rowTakeLeft) =
        (evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .semi x ms).map Multiset.ofList) := by
    intro rs hrs
    rw [Outcomes.map_bind]
    refine Outcomes.bind_congr_mem fun ms hms => ?_
    obtain ⟨hmap, hmem⟩ :=
      evalListMap_pair_spec (p := fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) hms
    have hndRs : (rs.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup := by
      rw [← Multiset.coe_nodup, ← Multiset.map_coe, hrs]
      exact hnd
    have hlen : (ms.filter (·.2 == some true)).length ≤ 1 := by
      have hndFlt : ((ms.filter (·.2 == some true)).map
          fun m => Row.key (m.1.select (extractEquiRightCols c).2)).Nodup := by
        have hsub := List.filter_sublist (p := fun m : Row D b × Option Bool => m.2 == some true) (l := ms)
        have hndMs : (ms.map fun m => Row.key (m.1.select (extractEquiRightCols c).2)).Nodup := by
          have : (ms.map fun m => Row.key (m.1.select (extractEquiRightCols c).2)) =
              rs.map fun y => Row.key (y.select (extractEquiRightCols c).2) := by
            rw [← hmap, List.map_map]; rfl
          rw [this]; exact hndRs
        exact hndMs.sublist (hsub.map _)
      cases hflt : ms.filter (·.2 == some true) with
      | nil => simp
      | cons m₁ rest =>
        cases rest with
        | nil => simp
        | cons m₂ rest' =>
          exfalso
          rw [hflt, List.map_cons, List.map_cons, List.nodup_cons] at hndFlt
          have hm₁ : m₁ ∈ ms.filter (·.2 == some true) := hflt ▸ List.mem_cons_self
          have hm₂ : m₂ ∈ ms.filter (·.2 == some true) := hflt ▸ List.mem_cons_of_mem _ List.mem_cons_self
          have ⟨hm₁_ms, hm₁_t⟩ := List.mem_filter.mp hm₁
          have ⟨hm₂_ms, hm₂_t⟩ := List.mem_filter.mp hm₂
          have h1 := hmem m₁ hm₁_ms
          have h2 := hmem m₂ hm₂_ms
          simp only [beq_iff_eq] at hm₁_t hm₂_t
          rw [hm₁_t] at h1; rw [hm₂_t] at h2
          have hkeq := extractEquiRightCols_spec M ρ x m₁.1 m₂.1 c h1 h2
          exact hndFlt.1 (hkeq ▸ List.mem_cons_self)
    have hany : (ms.any fun m => m.2 == some true) = !(ms.filter (·.2 == some true)).isEmpty := by
      cases hb : ms.any fun m => m.2 == some true with
      | true =>
        obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hb
        have hmem_flt : m ∈ ms.filter (·.2 == some true) := List.mem_filter.mpr ⟨hm, hmt⟩
        cases hf : ms.filter (·.2 == some true) with
        | nil => rw [hf] at hmem_flt; cases hmem_flt
        | cons _ _ => rfl
      | false =>
        cases hf : ms.filter (·.2 == some true) with
        | nil => rfl
        | cons m _ =>
          have hmem_flt : m ∈ ms.filter (·.2 == some true) := hf ▸ List.mem_cons_self
          obtain ⟨hm, hmt⟩ := List.mem_filter.mp hmem_flt
          have : (ms.any fun m => m.2 == some true) = true := List.any_eq_true.mpr ⟨m, hm, hmt⟩
          rw [hb] at this; cases this
    simp only [DepKind.joinRows, hany]
    cases hflt : ms.filter (·.2 == some true) with
    | nil =>
      simp only [List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Except.map, Outcomes.ofExcept]
      change (Outcomes.pure (0 : Bag D (a ++ b))).map (Multiset.map rowTakeLeft) = Outcomes.pure (0 : Bag D a)
      rw [Outcomes.map_pure, Multiset.map_zero]
    | cons m₁ rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
          Except.map, Outcomes.ofExcept]
        change (Outcomes.pure ({Row.append x m₁.1} : Bag D (a ++ b))).map (Multiset.map rowTakeLeft) =
          Outcomes.pure ({x} : Bag D a)
        rw [Outcomes.map_pure, Multiset.map_singleton, rowTakeLeft_append]
      | cons m₂ rest' =>
        rw [hflt] at hlen; simp at hlen
  constructor
  · rintro ⟨w, ⟨rs, hrs, hw⟩, rfl⟩
    have h' : w.map (Multiset.map rowTakeLeft) ∈
        ((evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .inner x ms).map Multiset.ofList)).map
          (Multiset.map rowTakeLeft) := ⟨w, hw, rfl⟩
    rw [hrow rs hrs] at h'
    exact ⟨rs, hrs, h'⟩
  · rintro ⟨rs, hrs, hr⟩
    dsimp only at hr
    rw [← hrow rs hrs] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    exact ⟨w, ⟨rs, hrs, hw⟩, rfl⟩

/-- Soundness of `innerJoinUniqueToSemi`. -/
theorem innerJoinUniqueToSemi_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : innerJoinUniqueToSemi C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | project p' es =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [innerJoinUniqueToSemi] at h
        cases hren : es.renameOpt (PRen.mapHead Col.dropRight) with
        | none => simp only [hren] at h; cases h
        | some es' =>
          simp only [hren] at h
          split at h
          · rename_i huniq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hes : es'.rename (Ren.mapHead Col.inl) = es :=
              Exprs.rename_renameOpt pren_dropRight_rightInv es hren
            rw [← hes]
            exact inner_join_unique_to_semi l r c es' (Plan.uniqueKeys_sound huniq)
          · cases h
      | left | full | semi | anti | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-- Filtering a bag `j` by `Col.inr rb IS NULL` is pure and keeps exactly rows
with `(xy.get (Col.inr rb)).isNone`. -/
private theorem evalBagFilter_isNull_inr [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} {t : D.Ty} (rb : Col b t) (j : Bag D (a ++ b)) :
    evalBagFilter j (fun xy =>
        (evalE M (.row xy ρ) (.isNull (.var (.here (Col.inr (a := a) rb))))).map truthOf) =
      Outcomes.pure (j.filter fun xy => (xy.get (Col.inr rb)).isNone) := by
  refine Quotient.inductionOn j fun xs => ?_
  change evalBagFilter (xs : Bag D (a ++ b)) _ =
    Outcomes.pure ((xs : Bag D (a ++ b)).filter fun xy => (xy.get (Col.inr rb)).isNone)
  rw [evalBagFilter_ofList]
  have hl : ∀ ys : List (Row D (a ++ b)),
      evalListFilter ys (fun xy =>
          (evalE M (.row xy ρ) (.isNull (.var (.here (Col.inr (a := a) rb))))).map truthOf) =
        Outcomes.pure (ys.filter fun xy => (xy.get (Col.inr rb)).isNone) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [evalListFilter, ih]
      simp only [evalE, Valuation.lookup, Outcomes.bind_pure, Outcomes.map_pure,
        truthOf_ofBool, Outcomes.both_pure_left, List.filter_cons]
      cases (y.get (Col.inr rb)).isNone <;> rfl
  rw [hl xs, Outcomes.map_pure]
  rfl

/-- Converting `π[es](σ[r_col IS NULL](l ⟕[c] r))` to `π[es'](l ▷[c] r)` when
`es` reads only left columns and `r_col` is `NOT NULL` on `r` is unconditionally
`Equiv`. -/
theorem left_join_null_to_anti [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} {t : D.Ty} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (rb : Col b t) (es' : Exprs D (.row a :: Γ) ts)
    (hnn : Plan.NotNull C r rb) :
    Equiv C
      (.project (.filter (.join .left l r c) (.isNull (.var (.here (Col.inr rb)))))
        (es'.rename (Ren.mapHead Col.inl)))
      (.project (.join .anti l r c) es') := by
  intro M hM ρ
  show eval M ρ (.project (.join .anti l r c) es') =
    eval M ρ (.project (.filter (.join .left l r c) (.isNull (.var (.here (Col.inr rb)))))
      (es'.rename (Ren.mapHead Col.inl)))
  simp only [eval, Outcomes.bind_assoc, Outcomes.bind_both]
  refine Outcomes.both_congr_mem fun bl br _ hbr => ?_
  rw [evalOuterJoin_false_eq]
  have hflt_proj : ∀ (o : Outcomes (Bag D (a ++ b))),
      o.bind (fun j =>
        (evalBagFilter j (fun xy =>
          (evalE M (.row xy ρ) (.isNull (.var (.here (Col.inr rb))))).map truthOf)).bind
          fun j' => evalBagMap j' fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) =
      (o.map fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft).bind
        fun j => evalBagMap j fun x => evalEs M (.row x ρ) es' := by
    intro o
    rw [Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun j _ => ?_
    rw [evalBagFilter_isNull_inr, Outcomes.bind_pure,
      evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
      ← evalBagMap_map _ rowTakeLeft (fun x => evalEs M (.row x ρ) es')]
  rw [hflt_proj]
  congr 1
  symm
  simp only [evalPerLeftRow_eq]
  have hmap_join : ∀ (F : Row D a → Outcomes (Bag D (a ++ b))),
      ((evalBagMap bl F).map Multiset.join).map
          (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) =
        (evalBagMap bl fun x => (F x).map fun j =>
          (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft).map Multiset.join := by
    intro F
    refine Quotient.inductionOn bl fun xs => ?_
    change ((evalBagMap (xs : Bag D a) F).map Multiset.join).map _ =
      (evalBagMap (xs : Bag D a) _).map Multiset.join
    rw [evalBagMap_ofList, evalBagMap_ofList, Outcomes.map_map, Outcomes.map_map, Outcomes.map_map]
    have hlm : ∀ (ys : List (Row D a)),
        (evalListMap ys fun x => (F x).map fun j =>
            (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) =
          (evalListMap ys F).map (List.map fun j =>
            (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) := by
      intro ys
      induction ys with
      | nil => simp only [evalListMap, Outcomes.map_pure, List.map_nil]
      | cons y ys ih =>
        simp only [evalListMap, ih, Outcomes.both_map_left, Outcomes.both_map_right,
          Outcomes.map_both, Outcomes.map_pure, List.map_cons]
    rw [hlm xs, Outcomes.map_map]
    congr 1; funext bs
    simp only [Function.comp_apply, Multiset.filter_join, Multiset.map_join, Multiset.map_coe,
      List.map_map]
    rfl
  rw [hmap_join]
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  simp only [perLeftRow, Outcomes.bind_pure]
  ext res
  have hrow : ∀ (rs : List (Row D b)), (rs : Bag D b) = br →
      ((evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .left x ms).map Multiset.ofList)).map
          (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) =
        (evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .anti x ms).map Multiset.ofList) := by
    intro rs hrs
    rw [Outcomes.map_bind]
    refine Outcomes.bind_congr_mem fun ms hms => ?_
    obtain ⟨hmap, _⟩ :=
      evalListMap_pair_spec (p := fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) hms
    have hany : (ms.any fun m => m.2 == some true) = !(ms.filter (·.2 == some true)).isEmpty := by
      cases hb : ms.any fun m => m.2 == some true with
      | true =>
        obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hb
        have hmem_flt : m ∈ ms.filter (·.2 == some true) := List.mem_filter.mpr ⟨hm, hmt⟩
        cases hf : ms.filter (·.2 == some true) with
        | nil => rw [hf] at hmem_flt; cases hmem_flt
        | cons _ _ => rfl
      | false =>
        cases hf : ms.filter (·.2 == some true) with
        | nil => rfl
        | cons m _ =>
          have hmem_flt : m ∈ ms.filter (·.2 == some true) := hf ▸ List.mem_cons_self
          obtain ⟨hm, hmt⟩ := List.mem_filter.mp hmem_flt
          have : (ms.any fun m => m.2 == some true) = true := List.any_eq_true.mpr ⟨m, hm, hmt⟩
          rw [hb] at this; cases this
    simp only [DepKind.joinRows, hany]
    cases hflt : ms.filter (·.2 == some true) with
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Except.map, Outcomes.ofExcept]
      change (Outcomes.pure ({Row.append x (Row.nulls b)} : Bag D (a ++ b))).map
          (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) =
        Outcomes.pure ({x} : Bag D a)
      have hnull : ((Row.append x (Row.nulls b)).get (Col.inr rb)).isNone = true := by
        rw [Row.get_append_inr, Row.get_nulls]; rfl
      simp only [Outcomes.map_pure, Multiset.filter_singleton, hnull, ↓reduceIte,
        Multiset.map_singleton, rowTakeLeft_append]
    | cons m₁ rest =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, Except.map, Outcomes.ofExcept]
      have hzero : (((m₁ :: rest).map fun m => Row.append x m.1 : Bag D (a ++ b)).filter
          fun xy => (xy.get (Col.inr rb)).isNone) = 0 := by
        refine Multiset.eq_zero_iff_forall_notMem.mpr fun xy hxy => ?_
        obtain ⟨hxy_mem, hxy_null⟩ := Multiset.mem_filter.mp hxy
        have hxy' : xy ∈ (m₁ :: rest).map fun m => Row.append x m.1 := Multiset.mem_coe.mp hxy_mem
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hxy'
        have hm_ms : m ∈ ms := (List.mem_filter.mp (hflt ▸ hm)).1
        have hm_rs : m.1 ∈ rs := hmap ▸ List.mem_map_of_mem hm_ms
        have hm_br : m.1 ∈ br := hrs ▸ Multiset.mem_coe.mpr hm_rs
        have hne := hnn M hM ρ br hbr m.1 hm_br
        rw [Row.get_append_inr] at hxy_null
        cases hget : m.1.get rb with
        | none => exact absurd hget hne
        | some _ => rw [hget] at hxy_null; cases hxy_null
      change (Outcomes.pure ((m₁ :: rest).map fun m => Row.append x m.1 : Bag D (a ++ b))).map
          (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) =
        Outcomes.pure (0 : Bag D a)
      rw [Outcomes.map_pure, hzero, Multiset.map_zero]
  constructor
  · rintro ⟨w, ⟨rs, hrs, hw⟩, rfl⟩
    have h' : w.map (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) ∈
        ((evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          fun ms => Outcomes.ofExcept ((DepKind.joinRows .left x ms).map Multiset.ofList)).map
          (fun j => (j.filter fun xy => (xy.get (Col.inr rb)).isNone).map rowTakeLeft) :=
      ⟨w, hw, rfl⟩
    rw [hrow rs hrs] at h'
    exact ⟨rs, hrs, h'⟩
  · rintro ⟨rs, hrs, hr⟩
    dsimp only at hr
    rw [← hrow rs hrs] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    exact ⟨w, ⟨rs, hrs, hw⟩, rfl⟩

/-- Soundness of `leftJoinNullToAnti`. -/
theorem leftJoinNullToAnti_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : leftJoinNullToAnti C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | project p' es =>
    cases p' with
    | filter p'' e =>
      cases p'' with
      | join k l r c =>
        cases k with
        | left =>
          cases e with
          | isNull e₀ =>
            simp only [leftJoinNullToAnti] at h
            cases hcol0 : e₀.asHeadCol? with
            | none => simp only [hcol0] at h; cases h
            | some col =>
              simp only [hcol0] at h
              cases hsp : col.split with
              | inl _ => simp only [hsp] at h; cases h
              | inr rb =>
                simp only [hsp] at h
                split at h
                · rename_i hnn
                  cases hren : es.renameOpt (PRen.mapHead Col.dropRight) with
                  | none => simp only [hren] at h; cases h
                  | some es' =>
                    simp only [hren, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have he₀ : e₀ = .var (.here col) := expr_asHeadCol?_eq hcol0
                    have hcol : col = Col.inr rb := by
                      have hsplit_inr : ∀ {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t)
                          (rb : Col b t), c.split = .inr rb → c = Col.inr rb := by
                        intro a
                        induction a with
                        | nil => intro b t c rb h; cases h; rfl
                        | cons _ _ ih =>
                          intro b t c rb h
                          cases c with
                          | here => cases h
                          | there c' =>
                            simp only [Col.split] at h
                            cases h' : c'.split with
                            | inl _ => rw [h'] at h; cases h
                            | inr rb' =>
                              rw [h'] at h; cases h
                              exact congrArg Col.there (ih c' rb h')
                      exact hsplit_inr col rb hsp
                    have hes : es'.rename (Ren.mapHead Col.inl) = es :=
                      Exprs.rename_renameOpt pren_dropRight_rightInv es hren
                    rw [he₀, hcol, ← hes]
                    exact left_join_null_to_anti l r c rb es' (Plan.notNullWith_sound hnn)
                · cases h
          | _ => cases h
        | inner | full | semi | anti | antiNA | mark | mark2 | single => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `inner_join_unique_to_semi`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let C : List (Constraint D) := [.primaryKey r (.cons .here .nil)]
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    let es' : Exprs D (.row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    Equiv C
      (.project (.join .inner (.scan l) (.scan r) c) (es'.rename (Ren.mapHead Col.inl)))
      (.project (.join .semi (.scan l) (.scan r) c) es') := by
  intro l r C c es'
  refine inner_join_unique_to_semi (.scan l) (.scan r) c es' ?_
  intro M hM ρ b hb
  cases hb
  have hcols : extractEquiRightCols c = ⟨[t], .cons .here .nil⟩ := by
    simp only [c, extractEquiRightCols, extractEquiRightColsAux, splitHeadJoinVar, Expr.asVar?,
      heq, ↓reduceIte, Col.inl, Col.inr]
    rfl
  have hpk := hM _ List.mem_cons_self
  rw [hcols]
  exact hpk.2

/-- Concrete non-vacuity example for `left_join_null_to_anti`. -/
example [LawfulDialect D] {t : D.Ty} :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let C : List (Constraint D) := [.notNull r .here]
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    let es' : Exprs D (.row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    Equiv C
      (.project (.filter (.join .left (.scan l) (.scan r) c)
        (.isNull (.var (.here (Col.inr (a := [t]) .here)))))
        (es'.rename (Ren.mapHead Col.inl)))
      (.project (.join .anti (.scan l) (.scan r) c) es') := by
  intro l r C c es'
  refine left_join_null_to_anti (.scan l) (.scan r) c .here es' ?_
  intro M hM ρ b hb
  cases hb
  exact hM _ List.mem_cons_self

end Sqlemma
