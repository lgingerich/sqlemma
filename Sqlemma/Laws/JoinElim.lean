module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.NullSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Laws.Distinct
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
        | err => cases hvm
        | diverge => cases hvm
        | ok ov =>
          simp only [Outcome.map, Outcome.ok.injEq] at hvm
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
              | err => cases hv'm
              | diverge => cases hv'm
              | ok ov' =>
                simp only [Outcome.map, Outcome.ok.injEq] at hv'm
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
    (hnd : (br.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup)
    (hcd : ∀ x y, .diverge ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf) :
    let oj := evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
    Outcomes.Rel .refinesRemoveErr
      (oj.bind fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl)))
      (evalBagMap bl fun x => evalEs M (.row x ρ) es') ∧
    ((∀ x y, .err ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf) →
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
        exact evalListMap_nonempty (fun y => by
          obtain ⟨r1, hr1⟩ := evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c
          exact ⟨r1.map (· == some true), r1, hr1, rfl⟩) rs
      exact evalListMap_nonempty hne_row ls
    obtain ⟨g, hg⟩ := hpm
    exact ⟨g.map _, g, hg, rfl⟩
  have hoj_nodiv : .diverge ∉ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
      (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) :=
    diverge_not_mem_evalOuterJoin false _ _ hcd
  have hmap_eq : ∀ j,
      .ok j ∈ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) →
      evalBagMap j (fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) =
        evalBagMap (ls : Bag D a) (fun x => evalEs M (.row x ρ) es') := by
    intro j hj
    rw [evalOuterJoin_ofList] at hj
    obtain ⟨g, hg, hgj⟩ := hj
    cases g with
    | err => cases hgj
    | diverge => cases hgj
    | ok grid =>
      simp only [Outcome.map, Outcome.ok.injEq] at hgj
      subst hgj
      have hspec := evalPairMatrix_rows_spec
        (fun x y₁ y₂ h₁ h₂ => extractEquiRightCols_spec M ρ x y₁ y₂ c h₁ h₂) hndList hg
      have htl := outerJoinRows_false_map_takeLeft rs ls grid hspec.1 hspec.2
      rw [evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
        ← evalBagMap_map _ rowTakeLeft (fun x => evalEs M (.row x ρ) es'), htl]
  constructor
  · intro hnoerr r hr
    have hoj_noerr : .err ∉ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) := fun herr =>
      hnoerr (Or.inl ⟨rfl, herr⟩)
    obtain ⟨o, ho⟩ := hoj_ne
    cases o with
    | err => exact absurd ho hoj_noerr
    | diverge => exact absurd ho hoj_nodiv
    | ok j =>
      refine Or.inr (Or.inr ⟨j, ho, ?_⟩)
      dsimp only
      rw [hmap_eq j ho]
      exact hr
  · intro hce
    have hoj_noerr : .err ∉ evalOuterJoin false (ls : Bag D a) (rs : Bag D b)
        (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) :=
      error_not_mem_evalOuterJoin false _ _ hce
    ext r
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨j, hj, hr⟩)
      · exact absurd herr hoj_noerr
      · exact absurd hdiv hoj_nodiv
      · dsimp only at hr; rw [hmap_eq j hj] at hr; exact hr
    · intro hr
      obtain ⟨o, ho⟩ := hoj_ne
      cases o with
      | err => exact absurd ho hoj_noerr
      | diverge => exact absurd ho hoj_nodiv
      | ok j =>
        refine Or.inr (Or.inr ⟨j, ho, ?_⟩)
        dsimp only
        rw [hmap_eq j ho]
        exact hr

/-! ## `LEFT JOIN` elimination laws -/

/-- Eliminating a `LEFT OUTER JOIN` under a projection reading only left columns
when the join condition equates a unique key of `r` to left columns and both `r`
and `c` terminate is `RefinesRemoveErr`. -/
theorem left_join_elim_unique [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (es' : Exprs D (.row a :: Γ) ts)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2)
    (hr_term : Plan.Terminates C r) (hc_term : Expr.Terminates C c) :
    RefinesRemoveErr C
      (.project (.join .left l r c) (es'.rename (Ren.mapHead Col.inl)))
      (.project l es') := by
  intro M hM ρ hnoerr out hout
  simp only [eval] at hnoerr hout ⊢
  rw [Outcomes.bind_both] at hnoerr ⊢
  have hl_noerr : .err ∉ eval M ρ l := fun herr =>
    hnoerr (Outcomes.error_mem_both_left (eval_nonempty M ρ r) herr)
  have hr_noerr : .err ∉ eval M ρ r := fun herr =>
    hnoerr (Outcomes.error_mem_both_right (eval_nonempty M ρ l) herr)
  have hcd : ∀ x y, .diverge ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf :=
    fun x y => Outcomes.diverge_not_mem_map (hc_term M hM (.row (Row.append x y) ρ))
  obtain ⟨or_, hor⟩ := eval_nonempty M ρ r
  cases or_ with
  | err => exact absurd hor hr_noerr
  | diverge => exact absurd hor (hr_term M hM ρ)
  | ok br =>
    rcases hout with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bl, hbl, hout⟩
    · exact absurd herr hl_noerr
    · exact ⟨.diverge, hdiv, .ok br, hor, rfl⟩
    · have hnd := huniq M hM ρ br hor
      have hpair_noerr : .err ∉ (evalOuterJoin false bl br fun x y =>
          (evalE M (.row (Row.append x y) ρ) c).map truthOf).bind
          (fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl))) :=
        fun herr => hnoerr ⟨.ok bl, hbl, .ok br, hor, herr⟩
      have hrel := (evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd hcd).1 hpair_noerr
      exact ⟨.ok bl, hbl, .ok br, hor, hrel hout⟩

/-- When `r` and `c` are `ErrorFree` and terminate, `left_join_elim_unique`
upgrades to `Equiv`. -/
theorem left_join_elim_unique_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ts : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) (es' : Exprs D (.row a :: Γ) ts)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2)
    (hr_ef : Plan.ErrorFree C r) (hc_ef : Expr.ErrorFree C c)
    (hr_term : Plan.Terminates C r) (hc_term : Expr.Terminates C c) :
    Equiv C
      (.project (.join .left l r c) (es'.rename (Ren.mapHead Col.inl)))
      (.project l es') := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  rw [Outcomes.bind_both]
  have hce : ∀ x y, .err ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf :=
    fun x y => Outcomes.error_not_mem_map (hc_ef M hM (.row (Row.append x y) ρ))
  have hcd : ∀ x y, .diverge ∉ (evalE M (.row (Row.append x y) ρ) c).map truthOf :=
    fun x y => Outcomes.diverge_not_mem_map (hc_term M hM (.row (Row.append x y) ρ))
  ext out
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨bl, hbl, hout⟩)
    · exact Outcomes.error_mem_both_left (eval_nonempty M ρ r) herr
    · obtain ⟨or_, hor⟩ := eval_nonempty M ρ r
      cases or_ with
      | err => exact absurd hor (hr_ef M hM ρ)
      | diverge => exact absurd hor (hr_term M hM ρ)
      | ok br => exact ⟨.diverge, hdiv, .ok br, hor, rfl⟩
    · obtain ⟨or_, hor⟩ := eval_nonempty M ρ r
      cases or_ with
      | err => exact absurd hor (hr_ef M hM ρ)
      | diverge => exact absurd hor (hr_term M hM ρ)
      | ok br =>
        have hnd := huniq M hM ρ br hor
        refine ⟨.ok bl, hbl, .ok br, hor, ?_⟩
        dsimp only
        rw [(evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd hcd).2 hce]
        exact hout
  · rintro ⟨ol, hol, or_, hor, hout⟩
    cases or_ with
    | err => exact absurd hor (hr_ef M hM ρ)
    | diverge => exact absurd hor (hr_term M hM ρ)
    | ok br =>
      cases ol with
      | err =>
        simp only at hout; subst hout; exact Or.inl ⟨rfl, hol⟩
      | diverge =>
        simp only at hout; subst hout; exact Or.inr (Or.inl ⟨rfl, hol⟩)
      | ok bl =>
        have hnd := huniq M hM ρ br hor
        dsimp only at hout
        rw [(evalOuterJoin_false_bind_map_left M ρ bl br c es' hnd hcd).2 hce] at hout
        exact Or.inr (Or.inr ⟨bl, hol, hout⟩)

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
            simp only [hu, ↓reduceIte] at h
            have hes : es'.rename (Ren.mapHead Col.inl) = es :=
              Exprs.rename_renameOpt pren_dropRight_rightInv es hren
            have huniq := Plan.uniqueKeys_sound hu
            split at h
            · rename_i hef
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true] at hef
              rw [← hes]
              exact left_join_elim_unique_equiv l r c es' huniq
                (Plan.errorFree_sound hef.1) (Expr.errorFree_sound hef.2)
                (Plan.terminates_sound (r.errorFree_terminates hef.1))
                (Expr.terminates_sound (c.errorFree_terminates hef.2))
            · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
              simp only [Bool.and_eq_true] at ht
              rw [← hes]
              exact left_join_elim_unique l r c es' huniq
                (Plan.terminates_sound ht.1) (Expr.terminates_sound ht.2)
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
          | err => cases hmem
          | diverge => cases hmem
          | ok l =>
            simp only [Outcome.map, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hmem
            have : l = [] := by simpa using hmem
            subst this; rfl
        · rintro rfl
          have hmem : (.ok 0 : Outcome (Bag D (a ++ b))) ∈
              (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList := by
            rw [hsub]; rfl
          obtain ⟨r', hr', hr'eq⟩ := hmem
          cases r' with
          | err => cases hr'eq
          | diverge => cases hr'eq
          | ok l =>
            simp only [Outcome.map, Outcome.ok.injEq] at hr'eq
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
      | err => cases hmem
      | diverge => cases hmem
      | ok l =>
        simp only [Outcome.map, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hmem
        have : l = [] := by simpa using hmem
        subst this; rfl
    · rintro rfl
      have hmem : (.ok 0 : Outcome (Bag D (a ++ b))) ∈
          (evalListFilter (ys.map (Row.append x ·)) pc).map Multiset.ofList := by
        rw [hsub]; rfl
      obtain ⟨r', hr', hr'eq⟩ := hmem
      cases r' with
      | err => cases hr'eq
      | diverge => cases hr'eq
      | ok l =>
        simp only [Outcome.map, Outcome.ok.injEq] at hr'eq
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
    simp only [eval, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hb
    subst hb
    exact hx
  | _, .filter p' e, t, hsch, h => by
    intro M ρ b hb x hx
    simp only [Plan.subsetOfScan] at h
    simp only [eval, Outcomes.bind, Set.mem_ofPred_eq] at hb
    rcases hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨b', hb', hflt⟩
    · cases hbad
    · cases hbad
    · have hmem : x ∈ b' := by
        obtain ⟨xs, rfl, hxs⟩ := hflt
        obtain ⟨ys, hys, hyeq⟩ := Outcomes.ok_mem_map.mp hxs
        have hsub : ∀ z ∈ ys, z ∈ xs := by
          clear hxs hyeq hx hb' h
          induction xs generalizing ys with
          | nil =>
            simp only [evalListFilter, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hys
            subst hys; intro _ hz; cases hz
          | cons a as iha =>
            simp only [evalListFilter] at hys
            obtain ⟨ra, _, rb, hrb, hr⟩ := hys
            cases ra with
            | err => cases rb <;> cases hr
            | diverge => cases rb <;> cases hr
            | ok va =>
              cases rb with
              | err => cases hr
              | diverge => cases hr
              | ok ys' =>
                simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr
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
    rcases hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨b', hb', hd⟩
    · cases hbad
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
                unfold hasEliminableFK hasMatchingFK at hfk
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
    | err => cases rb <;> cases hr
    | diverge => cases rb <;> cases hr
    | ok pr =>
      cases rb with
      | err => cases hr
      | diverge => cases hr
      | ok ms' =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr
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
          cases hfk : hasMatchingFK false C child parent c with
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
                    (fun M hM x hx => allNotNull_of_tableColNotNull hM hx chCols hcn.1.2)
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
    simp only [evalListMap, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hms
    subst hms
    exact ⟨rfl, fun _ h => nomatch h⟩
  | r :: rs, ms, hms => by
    simp only [evalListMap] at hms
    obtain ⟨ra, hra, rb, hrb, hr⟩ := hms
    cases ra with
    | err => cases rb <;> cases hr
    | diverge => cases rb <;> cases hr
    | ok pr =>
      cases rb with
      | err => cases hr
      | diverge => cases hr
      | ok ms' =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr
        subst hr
        obtain ⟨v, hv, hpr⟩ := Outcomes.ok_mem_map.mp hra
        subst hpr
        obtain ⟨hmap, hmem⟩ := evalListMap_pair_spec hrb
        refine ⟨congrArg (r :: ·) hmap, fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hv
        · exact hmem m hrest

/-- Projecting `l ⋈[c] r` onto its left columns via `Multiset.map rowTakeLeft`
equals `l ⋉[c] r` whenever `c` equates a unique key of `r` (under `C`, at
`eqIsKeyEq` types) to left columns. -/
private theorem eval_inner_join_unique_map_left [LawfulDialect D] {C : List (Constraint D)}
    {Γ : Ctx D} {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2)
    (M : Model D) (hM : M ⊨ C) (ρ : Valuation D Γ) :
    (eval M ρ (.join .inner l r c)).map (Multiset.map rowTakeLeft) =
      eval M ρ (.join .semi l r c) := by
  simp only [eval, Outcomes.map_both]
  refine Outcomes.both_congr_mem fun bl br _ hbr => ?_
  rw [evalBagFilter_product_eq bl br fun _ => evalE_map_truthOf_nonempty M _ c]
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
  change (eval M ρ (.join .semi l r c)).bind
      (fun j => evalBagMap j fun x => evalEs M (.row x ρ) es') =
    (eval M ρ (.join .inner l r c)).bind
      (fun j => evalBagMap j fun xy => evalEs M (.row xy ρ) (es'.rename (Ren.mapHead Col.inl)))
  rw [← eval_inner_join_unique_map_left l r c huniq M hM ρ, Outcomes.bind_map]
  refine Outcomes.bind_congr_mem fun j _ => ?_
  rw [evalBagMap_congr (fun xy _ => evalEs_rename_inl M ρ es' xy),
    ← evalBagMap_map j rowTakeLeft (fun x => evalEs M (.row x ρ) es')]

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

/-! ## Semi/anti-join simplification and aggregate-over-unique-inner-join -/

/-- `evalListMap` on a deterministic function `fun y => {f y}` is `{.ok (rs.map ...)}`
when every element maps to `.ok`. -/
private theorem evalListMap_singleton_eq {α β : Type} (f : α → Outcome β) :
    (rs : List α) →
    (∀ y ∈ rs, ∃ v, f y = .ok v) →
    ∃ ms : List (α × β),
      ms.map Prod.fst = rs ∧
      (∀ m ∈ ms, f m.1 = .ok m.2) ∧
      evalListMap rs (fun y => ({f y} : Outcomes β).map (y, ·)) = Outcomes.pure ms
  | [], _ => ⟨[], rfl, (fun _ h => by cases h), rfl⟩
  | y :: rs, hok => by
    obtain ⟨v, hv⟩ := hok y List.mem_cons_self
    obtain ⟨ms, hmap, hms, heval⟩ := evalListMap_singleton_eq f rs fun z hz => hok z (List.mem_cons_of_mem _ hz)
    refine ⟨(y, v) :: ms, by simp only [List.map_cons, hmap], ?_, ?_⟩
    · intro m hm
      cases List.mem_cons.mp hm with
      | inl heq => subst heq; exact hv
      | inr hmem => exact hms m hmem
    · simp only [evalListMap, hv, heval]
      have h1 : (({Outcome.ok v} : Outcomes β).map (y, ·)) = Outcomes.pure (y, v) := by
        ext r; simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.ok v, rfl, rfl⟩
      rw [h1, Outcomes.both_pure_left, Outcomes.bind_pure]

/-- `evalListMap` on a deterministic function `fun y => {f y}` equals `{.err}`
whenever some element in `rs` maps to `.err`. -/
private theorem evalListMap_singleton_error {α β : Type} (f : α → Outcome β) :
    (rs : List α) →
    (∃ y ∈ rs, f y = .err) →
    evalListMap rs (fun y => ({f y} : Outcomes β).map (y, ·)) = {.err}
  | [], ⟨_, h, _⟩ => by cases h
  | y :: rs, ⟨z, hz, hfz⟩ => by
    simp only [evalListMap]
    cases hfy : f y with
    | err =>
      have h1 : (({Outcome.err} : Outcomes β).map (y, ·)) = {.err} := by
        ext r; simp only [Outcomes.map, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.err, rfl, rfl⟩
      have hne : (evalListMap rs (fun y => ({f y} : Outcomes β).map (y, ·))).Nonempty := by
        clear hfy hfz hz z h1
        induction rs with
        | nil => exact ⟨.ok [], rfl⟩
        | cons a as ih =>
          simp only [evalListMap]
          refine Outcomes.both_nonempty ?_ ih (fun _ _ => ⟨.ok _, rfl⟩)
          exact ⟨(f a).map (a, ·), f a, rfl, rfl⟩
      rw [h1]
      ext r
      simp only [Outcomes.both, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b, _, hr⟩
        rw [ha] at hr
        cases b <;> exact hr
      · rintro rfl
        obtain ⟨b, hb⟩ := hne
        refine ⟨.err, rfl, b, hb, ?_⟩
        cases b <;> rfl
    | diverge =>
      have hz' : z ∈ rs := by
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; rw [hfy] at hfz; cases hfz
        | inr hmem => exact hmem
      have ih := evalListMap_singleton_error f rs ⟨z, hz', hfz⟩
      have h1 : (({Outcome.diverge} : Outcomes β).map (y, ·)) = {.diverge} := by
        ext r; simp only [Outcomes.map, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.diverge, rfl, rfl⟩
      rw [h1, ih]
      ext r
      simp only [Outcomes.both, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b, hb, hr⟩; rw [ha, hb] at hr; exact hr
      · rintro rfl; exact ⟨.diverge, rfl, .err, rfl, rfl⟩
    | ok v =>
      have hz' : z ∈ rs := by
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; rw [hfy] at hfz; cases hfz
        | inr hmem => exact hmem
      have ih := evalListMap_singleton_error f rs ⟨z, hz', hfz⟩
      have h1 : (({Outcome.ok v} : Outcomes β).map (y, ·)) = Outcomes.pure (y, v) := by
        ext r; simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.ok v, rfl, rfl⟩
      rw [h1, ih, Outcomes.both_pure_left]
      ext r
      simp only [Outcomes.bind, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨_, h, _⟩)
        · rfl
        · cases h
        · cases h
      · rintro rfl; exact .inl ⟨rfl, trivial⟩

/-- `perLeftRow` for `.semi` or `.anti` on a deterministic terminating predicate
`p x y = {f y}` depends only on whether any element of `br` errors and whether
any element of `br` matches `some true`. -/
private theorem perLeftRow_semi_anti_det {a b : Schema D} (k : DepKind)
    (hk : k = .semi ∨ k = .anti) (x : Row D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) (f : Row D b → Outcome (Option Bool))
    (hf : ∀ y, p x y = {f y}) (hnd : ∀ y, f y ≠ .diverge) :
    perLeftRow k (fun _ => Outcomes.pure br) p x =
      if ∃ y ∈ br, f y = .err then {.err}
      else if ∃ y ∈ br, f y = .ok (some true) then
        match k with
        | .semi => Outcomes.pure ({x} : Bag D a)
        | .anti => Outcomes.pure (0 : Bag D a)
        | .inner => Outcomes.pure (0 : Bag D (a ++ b))
        | .left => Outcomes.pure (0 : Bag D (a ++ b))
        | .antiNA => Outcomes.pure (0 : Bag D a)
        | .mark => Outcomes.pure (0 : Bag D (a ++ [D.boolTy]))
        | .mark2 => Outcomes.pure (0 : Bag D (a ++ [D.boolTy]))
        | .single => Outcomes.pure (0 : Bag D (a ++ b))
      else
        match k with
        | .semi => Outcomes.pure (0 : Bag D a)
        | .anti => Outcomes.pure ({x} : Bag D a)
        | .inner => Outcomes.pure (0 : Bag D (a ++ b))
        | .left => Outcomes.pure (0 : Bag D (a ++ b))
        | .antiNA => Outcomes.pure (0 : Bag D a)
        | .mark => Outcomes.pure (0 : Bag D (a ++ [D.boolTy]))
        | .mark2 => Outcomes.pure (0 : Bag D (a ++ [D.boolTy]))
        | .single => Outcomes.pure (0 : Bag D (a ++ b)) := by
  have hfn : (fun y => (p x y).map (y, ·)) = (fun y => ({f y} : Outcomes (Option Bool)).map (y, ·)) := by
    funext y; rw [hf y]
  simp only [perLeftRow, Outcomes.bind_pure]
  split_ifs with herr hhit
  · ext r
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨rs, hrs, hr⟩
      dsimp only at hr
      rw [hfn] at hr
      obtain ⟨y, hy, hfy⟩ := herr
      have hyrs : y ∈ rs := Multiset.mem_coe.mp (by rw [hrs]; exact hy)
      rw [evalListMap_singleton_error f rs ⟨y, hyrs, hfy⟩] at hr
      simp only [Outcomes.bind, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hr
      rcases hr with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
      · rfl
      · cases h
      · cases h
    · rintro rfl
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      have hrs' : (rs : Bag D b) = br := hrs
      refine ⟨rs, hrs', ?_⟩
      dsimp only
      rw [hfn]
      obtain ⟨y, hy, hfy⟩ := herr
      have hyrs : y ∈ rs := Multiset.mem_coe.mp (by rw [hrs']; exact hy)
      rw [evalListMap_singleton_error f rs ⟨y, hyrs, hfy⟩]
      exact .inl ⟨rfl, rfl⟩
  · have hok : ∀ y ∈ br, ∃ v, f y = .ok v := by
      intro y hy
      cases hfy : f y with
      | err => exact absurd ⟨y, hy, hfy⟩ herr
      | diverge => exact absurd hfy (hnd y)
      | ok v => exact ⟨v, rfl⟩
    ext r
    constructor
    · rintro ⟨rs, hrs, hr⟩
      dsimp only at hr
      rw [hfn] at hr
      obtain ⟨ms, hmap, hms, heval⟩ :=
        evalListMap_singleton_eq f rs fun y hy => hok y (hrs ▸ Multiset.mem_coe.mpr hy)
      rw [heval, Outcomes.bind_pure] at hr
      have hany : (ms.any fun m => m.2 == some true) = true := by
        obtain ⟨y, hy, hfy⟩ := hhit
        have hyrs : y ∈ rs := Multiset.mem_coe.mp (by rw [hrs]; exact hy)
        rw [← hmap] at hyrs
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hyrs
        have hmt : m.2 = some true := Outcome.ok.inj ((hms m hm).symm.trans hfy)
        exact List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hmt⟩
      rcases hk with rfl | rfl <;>
        simpa only [DepKind.joinRows, hany, ↓reduceIte, pure, Except.pure, Except.map,
          Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Multiset.coe_singleton,
          Multiset.coe_nil] using hr
    · intro hr
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      have hrs' : (rs : Bag D b) = br := hrs
      refine ⟨rs, hrs', ?_⟩
      dsimp only
      rw [hfn]
      obtain ⟨ms, hmap, hms, heval⟩ :=
        evalListMap_singleton_eq f rs fun y hy => hok y (hrs' ▸ Multiset.mem_coe.mpr hy)
      rw [heval, Outcomes.bind_pure]
      have hany : (ms.any fun m => m.2 == some true) = true := by
        obtain ⟨y, hy, hfy⟩ := hhit
        have hyrs : y ∈ rs := Multiset.mem_coe.mp (by rw [hrs']; exact hy)
        rw [← hmap] at hyrs
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hyrs
        have hmt : m.2 = some true := Outcome.ok.inj ((hms m hm).symm.trans hfy)
        exact List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr hmt⟩
      rcases hk with rfl | rfl <;>
        simpa only [DepKind.joinRows, hany, ↓reduceIte, pure, Except.pure, Except.map,
          Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Multiset.coe_singleton,
          Multiset.coe_nil] using hr
  · have hok : ∀ y ∈ br, ∃ v, f y = .ok v := by
      intro y hy
      cases hfy : f y with
      | err => exact absurd ⟨y, hy, hfy⟩ herr
      | diverge => exact absurd hfy (hnd y)
      | ok v => exact ⟨v, rfl⟩
    ext r
    constructor
    · rintro ⟨rs, hrs, hr⟩
      dsimp only at hr
      rw [hfn] at hr
      obtain ⟨ms, hmap, hms, heval⟩ :=
        evalListMap_singleton_eq f rs fun y hy => hok y (hrs ▸ Multiset.mem_coe.mpr hy)
      rw [heval, Outcomes.bind_pure] at hr
      have hany : (ms.any fun m => m.2 == some true) = false := by
        cases hb : ms.any fun m => m.2 == some true with
        | false => rfl
        | true =>
          obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hb
          have hfm := hms m hm
          rw [beq_iff_eq.mp hmt] at hfm
          have hmrs : m.1 ∈ rs := hmap ▸ List.mem_map_of_mem hm
          exact absurd ⟨m.1, hrs ▸ Multiset.mem_coe.mpr hmrs, hfm⟩ hhit
      rcases hk with rfl | rfl <;>
        simpa only [DepKind.joinRows, hany, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.map, Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Multiset.coe_singleton,
          Multiset.coe_nil] using hr
    · intro hr
      obtain ⟨rs, hrs⟩ := Quotient.exists_rep br
      have hrs' : (rs : Bag D b) = br := hrs
      refine ⟨rs, hrs', ?_⟩
      dsimp only
      rw [hfn]
      obtain ⟨ms, hmap, hms, heval⟩ :=
        evalListMap_singleton_eq f rs fun y hy => hok y (hrs' ▸ Multiset.mem_coe.mpr hy)
      rw [heval, Outcomes.bind_pure]
      have hany : (ms.any fun m => m.2 == some true) = false := by
        cases hb : ms.any fun m => m.2 == some true with
        | false => rfl
        | true =>
          obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hb
          have hfm := hms m hm
          rw [beq_iff_eq.mp hmt] at hfm
          have hmrs : m.1 ∈ rs := hmap ▸ List.mem_map_of_mem hm
          exact absurd ⟨m.1, hrs' ▸ Multiset.mem_coe.mpr hmrs, hfm⟩ hhit
      rcases hk with rfl | rfl <;>
        simpa only [DepKind.joinRows, hany, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.map, Outcomes.ofExcept, Outcome.ofExcept, Outcomes.pure, Multiset.coe_singleton,
          Multiset.coe_nil] using hr

/-- Collapse a right `Outcomes.bind` inside `Outcomes.both` when each `f b` is
nonempty, error-free, and non-diverging. -/
private theorem both_bind_right_eq {α β γ δ : Type} {rx : Outcomes α} {ry : Outcomes β}
    {f : β → Outcomes γ} {g : α → γ → Outcomes δ}
    (hf : ∀ b, (f b).Nonempty)
    (herr : ∀ b, .err ∉ f b)
    (hdiv : ∀ b, .diverge ∉ f b) :
    Outcomes.both rx (ry.bind f) g =
      Outcomes.both rx ry fun a b => (f b).bind fun b' => g a b' := by
  ext r
  constructor
  · rintro ⟨ra, hra, rb', hrb', hr⟩
    rcases hrb' with ⟨rfl, hyerr⟩ | ⟨rfl, hydiv⟩ | ⟨b, hb, hb'⟩
    · exact ⟨ra, hra, .err, hyerr, by cases ra <;> exact hr⟩
    · exact ⟨ra, hra, .diverge, hydiv, by cases ra <;> exact hr⟩
    · refine ⟨ra, hra, .ok b, hb, ?_⟩
      cases ra with
      | err => cases rb' <;> exact hr
      | diverge =>
        cases rb' with
        | err => exact absurd hb' (herr b)
        | diverge => exact absurd hb' (hdiv b)
        | ok _ => exact hr
      | ok a =>
        cases rb' with
        | err => exact absurd hb' (herr b)
        | diverge => exact absurd hb' (hdiv b)
        | ok b' => exact Or.inr (Or.inr ⟨b', hb', hr⟩)
  · rintro ⟨ra, hra, rb, hrb, hr⟩
    cases rb with
    | err => exact ⟨ra, hra, .err, Or.inl ⟨rfl, hrb⟩, by cases ra <;> exact hr⟩
    | diverge => exact ⟨ra, hra, .diverge, Or.inr (Or.inl ⟨rfl, hrb⟩), by cases ra <;> exact hr⟩
    | ok b =>
      cases ra with
      | err =>
        obtain ⟨rb', hrb'⟩ := hf b
        cases rb' with
        | err => exact absurd hrb' (herr b)
        | diverge => exact absurd hrb' (hdiv b)
        | ok b' => exact ⟨.err, hra, .ok b', Or.inr (Or.inr ⟨b, hrb, hrb'⟩), hr⟩
      | diverge =>
        obtain ⟨rb', hrb'⟩ := hf b
        cases rb' with
        | err => exact absurd hrb' (herr b)
        | diverge => exact absurd hrb' (hdiv b)
        | ok b' => exact ⟨.diverge, hra, .ok b', Or.inr (Or.inr ⟨b, hrb, hrb'⟩), hr⟩
      | ok a =>
        rcases hr with ⟨rfl, hferr⟩ | ⟨rfl, hfdiv⟩ | ⟨b', hb', hr'⟩
        · exact absurd hferr (herr b)
        · exact absurd hfdiv (hdiv b)
        · exact ⟨.ok a, hra, .ok b', Or.inr (Or.inr ⟨b, hrb, hb'⟩), hr'⟩

/-- Key-equal right rows yield key-equal appended rows. -/
private theorem row_key_append_right {a b : Schema D} (x : Row D a) {y₁ y₂ : Row D b}
    (hk : Row.key y₁ = Row.key y₂) :
    Row.key (Row.append x y₁) = Row.key (Row.append x y₂) := by
  induction a with
  | nil => cases x; exact hk
  | cons _ _ ih =>
    cases x with
    | cons v xs =>
      simp only [Row.append]
      exact congrArg (HList.cons _) (ih xs)

/-- Shared `evalPerLeftRow` core for `semi_drop_distinct` and `anti_drop_distinct`. -/
private theorem eval_semi_anti_drop_distinct [LawfulDialect D] {Γ : Ctx D}
    {a b : Schema D} (dk : DepKind) (hdk : dk = .semi ∨ dk = .anti)
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hkeys : c.respectsKeys = true) (hdet : c.deterministic = true)
    (hbool : D.keyIsId D.boolTy = true) (M : Model D) (ρ : Valuation D Γ) :
    Outcomes.both (eval M ρ l) (eval M ρ r)
      (fun bl br => evalPerLeftRow dk bl (fun _ => Outcomes.pure br)
        fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) =
    Outcomes.both (eval M ρ l) (eval M ρ (.distinct r))
      (fun bl br => evalPerLeftRow dk bl (fun _ => Outcomes.pure br)
        fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) := by
  have hdist : eval M ρ (.distinct r) = (eval M ρ r).bind distinctOutcomes := rfl
  have hdist_ne : ∀ br : Bag D b, (distinctOutcomes br).Nonempty := fun br => by
    obtain ⟨br', hrep⟩ := exists_isDistinctRep br; exact ⟨.ok br', br', hrep, rfl⟩
  rw [hdist, both_bind_right_eq hdist_ne error_not_mem_distinctOutcomes diverge_not_mem_distinctOutcomes]
  refine Outcomes.both_congr_mem fun bl br _ _ => ?_
  have hconst : ∀ br', IsDistinctRep br br' →
      evalPerLeftRow dk bl (fun _ => Outcomes.pure br')
          (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) =
        evalPerLeftRow dk bl (fun _ => Outcomes.pure br)
          (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) := by
    intro br' hrep
    simp only [evalPerLeftRow_eq]
    congr 1
    refine evalBagMap_congr fun x _ => ?_
    obtain ⟨f, hf⟩ := exists_det_of_nonempty_subsingleton
      (fun y => evalE_map_truthOf_nonempty M (.row (Row.append x y) ρ) c)
      (fun y r₁ h₁ r₂ h₂ => by
        rcases h₁ with ⟨w₁, hw₁, rfl⟩
        rcases h₂ with ⟨w₂, hw₂, rfl⟩
        rw [evalE_subsingleton_of_deterministic M (.row (Row.append x y) ρ) c hdet hw₁ hw₂])
    have hnd_f : ∀ y, f y ≠ .diverge := fun y hd => by
      have hterm := Expr.terminates_sound (C := ([] : List (Constraint D)))
        (c.deterministic_terminates hdet) M (fun _ h => nomatch h) (.row (Row.append x y) ρ)
      exact Outcomes.diverge_not_mem_map hterm (by rw [hf y, hd]; rfl)
    have hf_key : ∀ y₁ y₂, Row.key y₁ = Row.key y₂ → f y₁ = f y₂ := by
      intro y₁ y₂ hky
      have hρ : Valuation.KeyEq (.row (Row.append x y₁) ρ) (.row (Row.append x y₂) ρ) :=
        .row (row_key_append_right x hky) (Valuation.KeyEq.refl ρ)
      have hag := evalE_respectsKeys M hρ c hkeys
      obtain ⟨r₁, hr₁⟩ := evalE_nonempty M (.row (Row.append x y₁) ρ) c
      have h1 : f y₁ = r₁.map truthOf := by
        have hmem : r₁.map truthOf ∈ (evalE M (.row (Row.append x y₁) ρ) c).map truthOf :=
          ⟨r₁, hr₁, rfl⟩
        rw [hf y₁, Set.mem_singleton_iff] at hmem
        exact hmem.symm
      cases r₁ with
      | err =>
        have hr₂ : .err ∈ evalE M (.row (Row.append x y₂) ρ) c := hag.1 hr₁
        have h2 : f y₂ = .err := by
          have hmem : (.err : Outcome (Option Bool)) ∈
              (evalE M (.row (Row.append x y₂) ρ) c).map truthOf := ⟨.err, hr₂, rfl⟩
          rw [hf y₂, Set.mem_singleton_iff] at hmem
          exact hmem.symm
        rw [h1, h2]; rfl
      | diverge => exact absurd h1 (hnd_f y₁)
      | ok v₁ =>
        obtain ⟨v₂, hr₂, hvkey⟩ := hag.2.2 v₁ hr₁
        have hveq : v₁ = v₂ := by
          cases v₁ with
          | none =>
            cases v₂ with
            | none => rfl
            | some _ => cases hvkey
          | some b₁ =>
            cases v₂ with
            | none => cases hvkey
            | some b₂ =>
              simp only [Option.map_some, Option.some.injEq] at hvkey
              exact congrArg some (LawfulDialect.keyIsId_spec D.boolTy hbool b₁ b₂ hvkey)
        have h2 : f y₂ = .ok (truthOf v₂) := by
          have hmem : (.ok (truthOf v₂) : Outcome (Option Bool)) ∈
              (evalE M (.row (Row.append x y₂) ρ) c).map truthOf := ⟨.ok v₂, hr₂, rfl⟩
          rw [hf y₂, Set.mem_singleton_iff] at hmem
          exact hmem.symm
        rw [h1, h2, hveq]; rfl
    rw [perLeftRow_semi_anti_det dk hdk x br' _ f hf hnd_f,
      perLeftRow_semi_anti_det dk hdk x br _ f hf hnd_f]
    have herr_iff : (∃ y ∈ br', f y = .err) ↔ (∃ y ∈ br, f y = .err) := by
      constructor
      · rintro ⟨y, hy, hfy⟩; exact ⟨y, hrep.1 y hy, hfy⟩
      · rintro ⟨y, hy, hfy⟩
        obtain ⟨y', hy', hky⟩ := Multiset.mem_map.mp (hrep.2.2 y hy)
        exact ⟨y', hy', (hf_key y' y hky).trans hfy⟩
    have hhit_iff : (∃ y ∈ br', f y = .ok (some true)) ↔ (∃ y ∈ br, f y = .ok (some true)) := by
      constructor
      · rintro ⟨y, hy, hfy⟩; exact ⟨y, hrep.1 y hy, hfy⟩
      · rintro ⟨y, hy, hfy⟩
        obtain ⟨y', hy', hky⟩ := Multiset.mem_map.mp (hrep.2.2 y hy)
        exact ⟨y', hy', (hf_key y' y hky).trans hfy⟩
    simp only [herr_iff, hhit_iff]
  symm
  rw [Outcomes.bind_congr_mem (fun br' hbr' => by
    obtain ⟨_, hrep, h1⟩ := hbr'; cases h1; exact hconst br' hrep)]
  exact Outcomes.bind_const (hdist_ne br) (error_not_mem_distinctOutcomes br)
    (diverge_not_mem_distinctOutcomes br)

/-- Dropping `DISTINCT` on the right of a `SEMI` join is `Equiv` when the join
condition respects keys, is deterministic, and Boolean keys are injective. -/
theorem semi_drop_distinct [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hkeys : c.respectsKeys = true) (hdet : c.deterministic = true)
    (hbool : D.keyIsId D.boolTy = true) :
    Equiv C (.join .semi l (.distinct r) c) (.join .semi l r c) :=
  fun M _ ρ => eval_semi_anti_drop_distinct .semi (.inl rfl) l r c hkeys hdet hbool M ρ

/-- Dropping `DISTINCT` on the right of an `ANTI` join is `Equiv` when the join
condition respects keys, is deterministic, and Boolean keys are injective. -/
theorem anti_drop_distinct [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hkeys : c.respectsKeys = true) (hdet : c.deterministic = true)
    (hbool : D.keyIsId D.boolTy = true) :
    Equiv C (.join .anti l (.distinct r) c) (.join .anti l r c) :=
  fun M _ ρ => eval_semi_anti_drop_distinct .anti (.inr rfl) l r c hkeys hdet hbool M ρ

/-- Soundness of `semiAntiDropDistinct`. -/
theorem semiAntiDropDistinct_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : semiAntiDropDistinct p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r' c =>
    cases r' with
    | distinct r =>
      cases k with
      | semi =>
        simp only [semiAntiDropDistinct] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact semi_drop_distinct l r c hcond.1.1 hcond.1.2 hcond.2
        · cases h
      | anti =>
        simp only [semiAntiDropDistinct] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact anti_drop_distinct l r c hcond.1.1 hcond.1.2 hcond.2
        · cases h
      | inner | left | full | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-- If `evalEs` produces a pure row `ys`, then each component `es.get c` evaluates
purely to `ys.get c`. -/
theorem evalE_get_of_evalEs_pure [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (ys : Row D ts) →
    evalEs M ρ es = Outcomes.pure ys → {t : D.Ty} → (c : Col ts t) →
    evalE M ρ (es.get c) = Outcomes.pure (ys.get c)
  | [], .nil, _, _, _, c => by cases c
  | _ :: _, .cons e es, .cons v vs, h, _, c => by
    simp only [evalEs] at h
    have he_ok : ∀ r ∈ evalE M ρ e, r = .ok v := by
      intro r hr
      obtain ⟨r', hr'⟩ := evalEs_nonempty M ρ es
      have hmem : ∀ z, (match r, r' with
          | .ok a, .ok b => z ∈ Outcomes.pure (HList.cons a b)
          | .err, _ | _, .err => z = .err
          | .diverge, _ | _, .diverge => z = .diverge) → z ∈ Outcomes.pure (HList.cons v vs) := by
        intro z hz; rw [← h]; exact ⟨r, hr, r', hr', by cases r <;> cases r' <;> exact hz⟩
      cases r with
      | err =>
        have := hmem .err (by cases r' <;> rfl)
        simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
      | diverge =>
        cases r' with
        | err =>
          have := hmem .err rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
        | diverge =>
          have := hmem .diverge rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
        | ok _ =>
          have := hmem .diverge rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
      | ok a =>
        cases r' with
        | err =>
          have := hmem .err rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
        | diverge =>
          have := hmem .diverge rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
        | ok b =>
          have := hmem (.ok (HList.cons a b)) rfl
          simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq, HList.cons.injEq] at this
          exact congrArg Outcome.ok this.1
    have hes_ok : ∀ r' ∈ evalEs M ρ es, r' = .ok vs := by
      intro r' hr'
      obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
      have hr_eq := he_ok r hr
      subst hr_eq
      have hmem : ∀ z, (match (Outcome.ok v : Outcome _), r' with
          | .ok a, .ok b => z ∈ Outcomes.pure (HList.cons a b)
          | .err, _ | _, .err => z = .err
          | .diverge, _ | _, .diverge => z = .diverge) → z ∈ Outcomes.pure (HList.cons v vs) := by
        intro z hz; rw [← h]; exact ⟨.ok v, hr, r', hr', by cases r' <;> exact hz⟩
      cases r' with
      | err =>
        have := hmem .err rfl
        simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
      | diverge =>
        have := hmem .diverge rfl
        simp only [Outcomes.pure, Set.mem_singleton_iff] at this; cases this
      | ok b =>
        have := hmem (.ok (HList.cons v b)) rfl
        simp only [Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq, HList.cons.injEq] at this
        exact congrArg Outcome.ok this.2
    have he_eq : evalE M ρ e = Outcomes.pure v := by
      ext r; simp only [Outcomes.pure, Set.mem_singleton_iff]
      refine ⟨he_ok r, fun hr => ?_⟩
      obtain ⟨r₀, hr₀⟩ := evalE_nonempty M ρ e
      rw [hr, ← he_ok r₀ hr₀]; exact hr₀
    have hes_eq : evalEs M ρ es = Outcomes.pure vs := by
      ext r'; simp only [Outcomes.pure, Set.mem_singleton_iff]
      refine ⟨hes_ok r', fun hr' => ?_⟩
      obtain ⟨r₀, hr₀⟩ := evalEs_nonempty M ρ es
      rw [hr', ← hes_ok r₀ hr₀]; exact hr₀
    cases c with
    | here => exact he_eq
    | there c' => exact evalE_get_of_evalEs_pure M ρ es vs hes_eq c'

/-- `Ren.mapHead Col.inr` maps the right row `y` into `Row.append x y`. -/
private theorem renAgrees_inr {Γ : Ctx D} {a b : Schema D} (ρ : Valuation D Γ)
    (x : Row D a) (y : Row D b) :
    RenAgrees (Ren.mapHead (Col.inr (a := a) (b := b))) (.row y ρ) (.row (Row.append x y) ρ) :=
  ⟨fun {t} v => by
    cases v with
    | here c => simp only [Ren.mapHead, Valuation.lookup, Row.get_append_inr]
    | there v' => rfl,
   fun r => by cases r; rfl⟩

/-- `Sub.ofRightExprs es` agrees with evaluating `es` on the right row `y`. -/
private theorem subAgrees_ofRightExprs [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    {a b b' : Schema D} (ρ : Valuation D Γ) (x : Row D a) (y : Row D b)
    (es : Exprs D (.row b :: Γ) b') (y' : Row D b')
    (hes : evalEs M (.row y ρ) es = Outcomes.pure y') :
    SubAgrees M (Sub.ofRightExprs es) (.row (Row.append x y') ρ) (.row (Row.append x y) ρ) := by
  refine ⟨?_, fun r => ?_⟩
  · intro t v
    cases v with
    | there v' => rfl
    | here col =>
      simp only [Sub.ofRightExprs, Valuation.lookup]
      cases hsp : col.split with
      | inl ca =>
        have hcol : col = Col.inl ca := by
          have hsplit_inl : ∀ {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t)
              (ca : Col a t), c.split = .inl ca → c = Col.inl ca := by
            intro a
            induction a with
            | nil => intro b t c ca h; cases h
            | cons _ _ ih =>
              intro b t c ca h
              cases c with
              | here => cases h; rfl
              | there c' =>
                simp only [Col.split] at h
                cases h' : c'.split with
                | inl ca' => rw [h'] at h; cases h; exact congrArg Col.there (ih c' ca' h')
                | inr _ => rw [h'] at h; cases h
          exact hsplit_inl col ca hsp
        subst hcol
        simp only [evalE, Valuation.lookup, Row.get_append_inl]
      | inr cb' =>
        have hcol : col = Col.inr cb' := by
          have hsplit_inr : ∀ {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t)
              (cb : Col b t), c.split = .inr cb → c = Col.inr cb := by
            intro a
            induction a with
            | nil => intro b t c cb h; cases h; rfl
            | cons _ _ ih =>
              intro b t c cb h
              cases c with
              | here => cases h
              | there c' =>
                simp only [Col.split] at h
                cases h' : c'.split with
                | inl _ => rw [h'] at h; cases h
                | inr cb'' => rw [h'] at h; cases h; exact congrArg Col.there (ih c' cb h')
          exact hsplit_inr col cb' hsp
        subst hcol
        rw [Row.get_append_inr, evalE_rename M (renAgrees_inr ρ x y) (es.get cb')]
        exact evalE_get_of_evalEs_pure M (.row y ρ) es y' hes cb'
  · cases r with
    | there r' => rfl

/-- Lift a permutation of a mapped list back to a permutation of the original list. -/
theorem list_map_perm_lift {α β : Type} (f : α → β) :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.map f).Perm l₂ →
    ∃ l₁' : List α, l₁'.Perm l₁ ∧ l₁'.map f = l₂
  | l₁, [], hp => by
    have : l₁ = [] := List.map_eq_nil_iff.mp (List.Perm.nil_eq hp.symm).symm
    exact ⟨[], this ▸ List.Perm.refl [], rfl⟩
  | l₁, b₀ :: l₂, hp => by
    obtain ⟨a₀, ha₀, hfa₀⟩ := List.mem_map.mp (hp.symm.subset List.mem_cons_self)
    have hp_a₀ : (a₀ :: l₁.erase a₀).Perm l₁ := (List.perm_cons_erase ha₀).symm
    have hp_rest : ((l₁.erase a₀).map f).Perm l₂ := by
      have h1 : (b₀ :: (l₁.erase a₀).map f).Perm (b₀ :: l₂) := by
        rw [← hfa₀]
        exact (hp_a₀.map f).trans (hfa₀.symm ▸ hp)
      exact (List.perm_cons b₀).mp h1
    obtain ⟨l₁', hp', hmap'⟩ := list_map_perm_lift f (l₁.erase a₀) l₂ hp_rest
    exact ⟨a₀ :: l₁', (hp'.cons a₀).trans hp_a₀, by simp only [List.map_cons, hfa₀, hmap']⟩

/-- Shared per-left-row core for `semi_pull_project_right` and `anti_pull_project_right`. -/
private theorem eval_pull_project_right_core [LawfulDialect D] {Γ : Ctx D}
    {a b b' : Schema D} (outFn : Row D a → Bool → Bag D a)
    (l : Plan D Γ a) (r : Plan D Γ b) (es : Exprs D (.row b :: Γ) b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true)
    (M : Model D) (ρ : Valuation D Γ) :
    Outcomes.both (eval M ρ l) (eval M ρ r)
      (fun bl br =>
        (evalBagMap bl fun x =>
          overLists br fun rs =>
            (evalListMap rs fun y =>
              ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofRightExprs es))).map truthOf).map (y, ·)).bind
              fun ms => Outcomes.pure (outFn x (ms.any fun m => m.2 == some true))).map Multiset.join) =
    Outcomes.both (eval M ρ l) (eval M ρ (.project r es))
      (fun bl br =>
        (evalBagMap bl fun x =>
          overLists br fun rs =>
            (evalListMap rs fun y =>
              ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
              fun ms => Outcomes.pure (outFn x (ms.any fun m => m.2 == some true))).map Multiset.join) := by
  have hproj : eval M ρ (.project r es) =
      (eval M ρ r).bind (fun br => evalBagMap br fun y => evalEs M (.row y ρ) es) := rfl
  have hdet_es : ∀ y : Row D b, ∃ y' : Row D b', evalEs M (.row y ρ) es = Outcomes.pure y' := by
    intro y
    obtain ⟨res, hres⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
      (evalEs_nonempty M (.row y ρ) es) (evalEs_subsingleton_of_deterministic M (.row y ρ) es hdet)
    cases res with
    | err =>
      have : .err ∈ evalEs M (.row y ρ) es := hres ▸ rfl
      exact absurd this (evalEs_errorFree M (.row y ρ) es hef)
    | diverge =>
      have : .diverge ∈ evalEs M (.row y ρ) es := hres ▸ rfl
      exact absurd this (Exprs.terminates_sound (C := ([] : List (Constraint D)))
        (es.errorFree_terminates hef) M (fun _ h => nomatch h) (.row y ρ))
    | ok y' => exact ⟨y', hres⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hdet_es
  have hmap_es : ∀ br : Bag D b, evalBagMap br (fun y => evalEs M (.row y ρ) es) = Outcomes.pure (br.map f) := by
    intro br
    refine Quotient.inductionOn br fun rs => ?_
    change evalBagMap (rs : Bag D b) _ = Outcomes.pure ((rs : Bag D b).map f)
    rw [evalBagMap_ofList]
    have hlm : ∀ ys : List (Row D b),
        evalListMap ys (fun y => evalEs M (.row y ρ) es) = Outcomes.pure (ys.map f) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [evalListMap, hf y, ih, Outcomes.both_pure_left, Outcomes.bind_pure, List.map_cons]
    rw [hlm rs, Outcomes.map_pure]; rfl
  rw [hproj, both_bind_right_eq
    (fun br => by rw [hmap_es br]; exact ⟨_, rfl⟩)
    (fun br => by rw [hmap_es br]; exact Outcomes.error_not_mem_pure _)
    (fun br => by rw [hmap_es br]; exact Outcomes.diverge_not_mem_pure _)]
  refine Outcomes.both_congr_mem fun bl br _ _ => ?_
  rw [hmap_es br, Outcomes.bind_pure]
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  have heq_p : ∀ y : Row D b,
      (evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofRightExprs es))).map truthOf =
        (evalE M (.row (Row.append x (f y)) ρ) c).map truthOf := by
    intro y
    rw [evalE_subst M (subAgrees_ofRightExprs M ρ x y es (f y) (hf y)) c]
  have hlist_map : ∀ (rs : List (Row D b)),
      (evalListMap rs fun y =>
          ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofRightExprs es))).map truthOf).map (y, ·)).bind
          (fun ms => Outcomes.pure (outFn x (ms.any fun m => m.2 == some true))) =
        (evalListMap (rs.map f) fun y' =>
            ((evalE M (.row (Row.append x y') ρ) c).map truthOf).map (y', ·)).bind
          (fun ms => Outcomes.pure (outFn x (ms.any fun m => m.2 == some true))) := by
    intro rs
    have hmap_ms : ∀ (ys : List (Row D b)),
        evalListMap (ys.map f) (fun y' =>
            ((evalE M (.row (Row.append x y') ρ) c).map truthOf).map (y', ·)) =
          (evalListMap ys fun y =>
              ((evalE M (.row (Row.append x y) ρ) (c.subst (Sub.ofRightExprs es))).map truthOf).map (y, ·)).map
            (List.map fun (y, v) => (f y, v)) := by
      intro ys
      induction ys with
      | nil => simp only [List.map_nil, evalListMap, Outcomes.map_pure]
      | cons y ys ih =>
        simp only [List.map_cons, evalListMap, ih, heq_p y, Outcomes.both_map_right,
          Outcomes.map_both, Outcomes.map_pure]
        have hpair : (((evalE M (.row (Row.append x (f y)) ρ) c).map truthOf).map (f y, ·)) =
            (((evalE M (.row (Row.append x (f y)) ρ) c).map truthOf).map (y, ·)).map
              (fun (y, v) => (f y, v)) := by
          simp only [Outcomes.map_map]; rfl
        rw [hpair, Outcomes.both_map_left]
    rw [hmap_ms rs, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun ms _ => ?_
    have hany : ((ms.map fun (y, v) => (f y, v)).any fun m => m.2 == some true) =
        (ms.any fun m => m.2 == some true) := by
      simp only [List.any_map]; rfl
    rw [hany]
  ext res
  simp only [overLists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rs, hrs, hres⟩
    refine ⟨rs.map f, ?_, ?_⟩
    · rw [← hrs]; rfl
    · exact (hlist_map rs) ▸ hres
  · rintro ⟨rs', hrs', hres⟩
    obtain ⟨rs₀, hrs₀⟩ := Quotient.exists_rep br
    have hperm : (rs₀.map f).Perm rs' := by
      rw [← Multiset.coe_eq_coe]
      have hrs₀' : (rs₀ : Bag D b) = br := hrs₀
      have h1 : ((rs₀.map f : List (Row D b')) : Bag D b') = (rs₀ : Bag D b).map f := rfl
      rw [h1, hrs₀', hrs']
    obtain ⟨rs, hprs, rfl⟩ := list_map_perm_lift f rs₀ rs' hperm
    exact ⟨rs, (Multiset.coe_eq_coe.mpr hprs).trans hrs₀, (hlist_map rs).symm ▸ hres⟩

/-- Pulling a right-side projection into a `SEMI` join condition is `Equiv` when
`es` is statically error-free and deterministic. -/
theorem semi_pull_project_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (es : Exprs D (.row b :: Γ) b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true) :
    Equiv C
      (.join .semi l (.project r es) c)
      (.join (b := b) .semi l r (c.subst (Sub.ofRightExprs es))) := by
  intro M _ ρ
  show eval M ρ (.join (b := b) .semi l r (c.subst (Sub.ofRightExprs es))) =
    eval M ρ (.join .semi l (.project r es) c)
  have h := eval_pull_project_right_core (fun x hit => if hit then ({x} : Bag D a) else 0)
    l r es c hef hdet M ρ
  have hj : ∀ (x : Row D a) (hit : Bool),
      Outcomes.ofExcept (Except.map Multiset.ofList (pure (if hit then [x] else []) : Except Unit (List (Row D a)))) =
        Outcomes.pure (if hit then ({x} : Bag D a) else 0) := fun _ hit => by cases hit <;> rfl
  simp only [eval, evalPerLeftRow_eq]
  unfold perLeftRow
  simpa only [eval, Outcomes.bind_pure, DepKind.joinRows, hj] using h

/-- Pulling a right-side projection into an `ANTI` join condition is `Equiv` when
`es` is statically error-free and deterministic. -/
theorem anti_pull_project_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b b' : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (es : Exprs D (.row b :: Γ) b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy)
    (hef : es.errorFree = true) (hdet : es.deterministic = true) :
    Equiv C
      (.join .anti l (.project r es) c)
      (.join (b := b) .anti l r (c.subst (Sub.ofRightExprs es))) := by
  intro M _ ρ
  show eval M ρ (.join (b := b) .anti l r (c.subst (Sub.ofRightExprs es))) =
    eval M ρ (.join .anti l (.project r es) c)
  have h := eval_pull_project_right_core (fun x hit => if hit then (0 : Bag D a) else {x})
    l r es c hef hdet M ρ
  have hj : ∀ (x : Row D a) (hit : Bool),
      Outcomes.ofExcept (Except.map Multiset.ofList (pure (if hit then [] else [x]) : Except Unit (List (Row D a)))) =
        Outcomes.pure (if hit then (0 : Bag D a) else {x}) := fun _ hit => by cases hit <;> rfl
  simp only [eval, evalPerLeftRow_eq]
  unfold perLeftRow
  simpa only [eval, Outcomes.bind_pure, DepKind.joinRows, hj] using h

/-- Soundness of `semiAntiPullProjectRight`. -/
theorem semiAntiPullProjectRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : semiAntiPullProjectRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r' c =>
    cases k with
    | semi =>
      cases r' with
      | project r es =>
        simp only [semiAntiPullProjectRight] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact semi_pull_project_right l r es c hcond.1 hcond.2
        · cases h
      | _ => cases h
    | anti =>
      cases r' with
      | project r es =>
        simp only [semiAntiPullProjectRight] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact anti_pull_project_right l r es c hcond.1 hcond.2
        · cases h
      | _ => cases h
    | inner | left | full | antiNA | mark | mark2 | single => cases h
  | _ => cases h

/-- Shared `evalPerLeftRow` core for `semi_pull_filter_right` and `anti_pull_filter_right`. -/
private theorem eval_semi_anti_pull_filter_right [LawfulDialect D] {Γ : Ctx D}
    {a b : Schema D} (dk : DepKind) (hdk : dk = .semi ∨ dk = .anti)
    (l : Plan D Γ a) (r : Plan D Γ b) (p : Expr D (.row b :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcef : c.errorFree = true) (hpef : p.errorFree = true) (hpdet : p.deterministic = true)
    (M : Model D) (ρ : Valuation D Γ) :
    Outcomes.both (eval M ρ l) (eval M ρ r)
      (fun bl br => evalPerLeftRow dk bl (fun _ => Outcomes.pure br)
        fun x y => (evalE M (.row (Row.append x y) ρ) (.and c (p.rename (Ren.mapHead Col.inr)))).map truthOf) =
    Outcomes.both (eval M ρ l) (eval M ρ (.filter r p))
      (fun bl br => evalPerLeftRow dk bl (fun _ => Outcomes.pure br)
        fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) := by
  have hflt_r : eval M ρ (.filter r p) =
      (eval M ρ r).bind (fun br => evalBagFilter br fun y => (evalE M (.row y ρ) p).map truthOf) := rfl
  have hdet_p : ∀ y : Row D b, ∃ v : Option (D.Val D.boolTy), evalE M (.row y ρ) p = Outcomes.pure v := by
    intro y
    obtain ⟨res, hres⟩ := outcomes_eq_singleton_of_nonempty_subsingleton
      (evalE_nonempty M (.row y ρ) p) (evalE_subsingleton_of_deterministic M (.row y ρ) p hpdet)
    cases res with
    | err =>
      have : .err ∈ evalE M (.row y ρ) p := hres ▸ rfl
      exact absurd this (evalE_errorFree M (.row y ρ) p hpef)
    | diverge =>
      have : .diverge ∈ evalE M (.row y ρ) p := hres ▸ rfl
      exact absurd this (Expr.terminates_sound (C := ([] : List (Constraint D)))
        (p.errorFree_terminates hpef) M (fun _ h => nomatch h) (.row y ρ))
    | ok v => exact ⟨v, hres⟩
  obtain ⟨fp, hfp⟩ := Classical.axiomOfChoice hdet_p
  have hflt : ∀ br : Bag D b, evalBagFilter br (fun y => (evalE M (.row y ρ) p).map truthOf) =
      Outcomes.pure (br.filter fun y => truthOf (fp y) == some true) := by
    intro br
    refine Quotient.inductionOn br fun rs => ?_
    change evalBagFilter (rs : Bag D b) _ = Outcomes.pure ((rs : Bag D b).filter _)
    rw [evalBagFilter_ofList]
    have hlf : ∀ ys : List (Row D b),
        evalListFilter ys (fun y => (evalE M (.row y ρ) p).map truthOf) =
          Outcomes.pure (ys.filter fun y => truthOf (fp y) == some true) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [evalListFilter, hfp y, Outcomes.map_pure, ih, Outcomes.both_pure_left,
          Outcomes.bind_pure, List.filter_cons]
        cases truthOf (fp y) with
        | none => simp
        | some b => cases b <;> simp
    rw [hlf rs, Outcomes.map_pure]; rfl
  rw [hflt_r, both_bind_right_eq
    (fun br => by rw [hflt br]; exact ⟨_, rfl⟩)
    (fun br => by rw [hflt br]; exact Outcomes.error_not_mem_pure _)
    (fun br => by rw [hflt br]; exact Outcomes.diverge_not_mem_pure _)]
  refine Outcomes.both_congr_mem fun bl br _ _ => ?_
  rw [hflt br, Outcomes.bind_pure]
  simp only [evalPerLeftRow_eq]
  congr 1
  refine evalBagMap_congr fun x _ => ?_
  have hren_p : ∀ y : Row D b,
      evalE M (.row (Row.append x y) ρ) (p.rename (Ren.mapHead Col.inr)) = Outcomes.pure (fp y) := by
    intro y
    rw [evalE_rename M (renAgrees_inr ρ x y) p, hfp y]
  have hand_eq : ∀ y : Row D b,
      (evalE M (.row (Row.append x y) ρ) (.and c (p.rename (Ren.mapHead Col.inr)))).map truthOf =
        ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map
          (fun t => kleeneAnd t (truthOf (fp y))) := by
    intro y
    simp only [evalE, hren_p y, Outcomes.both_pure_right, Outcomes.map_bind, Outcomes.map_pure,
      Outcomes.map_map, truthOf_ofTruth]
    rw [Outcomes.bind_pure_comp]
    rfl
  ext res
  simp only [perLeftRow, Outcomes.bind_pure, overLists]
  have hc_term : ∀ y : Row D b, .diverge ∉ evalE M (.row (Row.append x y) ρ) c := fun y =>
    Expr.terminates_sound (C := ([] : List (Constraint D))) (c.errorFree_terminates hcef)
      M (fun _ h => nomatch h) (.row (Row.append x y) ρ)
  have hlist_flt : ∀ (rs : List (Row D b)),
      (evalListMap rs fun y =>
          ((evalE M (.row (Row.append x y) ρ) (.and c (p.rename (Ren.mapHead Col.inr)))).map truthOf).map
            (y, ·)).bind
          (fun ms => Outcomes.ofExcept ((DepKind.joinRows dk x ms).map Multiset.ofList)) =
        (evalListMap (rs.filter fun y => truthOf (fp y) == some true) fun y =>
            ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)).bind
          (fun ms => Outcomes.ofExcept ((DepKind.joinRows dk x ms).map Multiset.ofList)) := by
    intro rs
    have heval_nonempty_c : ∀ y : Row D b,
        ∃ v : Option Bool, .ok v ∈ (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
      intro y
      obtain ⟨r₀, hr₀⟩ := evalE_nonempty M (.row (Row.append x y) ρ) c
      cases r₀ with
      | err => exact absurd hr₀ (evalE_errorFree M (.row (Row.append x y) ρ) c hcef)
      | diverge => exact absurd hr₀ (hc_term y)
      | ok v => exact ⟨truthOf v, .ok v, hr₀, rfl⟩
    have hok_list : ∀ (ys : List (Row D b)),
        ∀ r ∈ evalListMap ys (fun y =>
            ((evalE M (.row (Row.append x y) ρ) (.and c (p.rename (Ren.mapHead Col.inr)))).map truthOf).map
              (y, ·)),
          ∃ ms, r = .ok ms := by
      intro ys
      induction ys with
      | nil => intro r hr; exact ⟨[], hr⟩
      | cons y ys ih =>
        intro r hr
        simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq] at hr
        obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := hr
        obtain ⟨ms, rfl⟩ := ih r₂ hr₂
        rw [hand_eq y] at hr₁
        obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hr₁
        cases w' with
        | err => exact absurd hw' (Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c hcef))
        | diverge => exact absurd hw' (Outcomes.diverge_not_mem_map (hc_term y))
        | ok t => exact ⟨(y, kleeneAnd t (truthOf (fp y))) :: ms, hr_eq⟩
    have hok_flt : ∀ (ys : List (Row D b)),
        ∀ r ∈ evalListMap ys (fun y =>
            ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)),
          ∃ ms, r = .ok ms := by
      intro ys
      induction ys with
      | nil => intro r hr; exact ⟨[], hr⟩
      | cons y ys ih =>
        intro r hr
        simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq] at hr
        obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := hr
        obtain ⟨ms, rfl⟩ := ih r₂ hr₂
        obtain ⟨w, hw, rfl⟩ := hr₁
        cases w with
        | err => exact absurd hw (Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c hcef))
        | diverge => exact absurd hw (Outcomes.diverge_not_mem_map (hc_term y))
        | ok t => exact ⟨(y, t) :: ms, hr_eq⟩
    have hbool_eq : ∀ (ys : List (Row D b)) (hit : Bool),
        (∃ ms, .ok ms ∈ evalListMap ys (fun y =>
            ((evalE M (.row (Row.append x y) ρ) (.and c (p.rename (Ren.mapHead Col.inr)))).map truthOf).map
              (y, ·)) ∧
            (ms.any fun m => m.2 == some true) = hit) ↔
          (∃ ms, .ok ms ∈ evalListMap (ys.filter fun y => truthOf (fp y) == some true) (fun y =>
              ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (y, ·)) ∧
              (ms.any fun m => m.2 == some true) = hit) := by
      intro ys
      induction ys with
      | nil =>
        intro hit
        simp only [List.filter_nil, evalListMap, Outcomes.pure, Set.mem_singleton_iff,
          Outcome.ok.injEq, exists_eq_left, List.any_nil]
      | cons y ys ih =>
        intro hit
        simp only [List.filter_cons]
        cases hpy : truthOf (fp y) == some true with
        | false =>
          have hka_false : ∀ t : Option Bool, (kleeneAnd t (truthOf (fp y)) == some true) = false := by
            intro t
            cases ht : truthOf (fp y) with
            | none => cases t with | none => rfl | some b => cases b <;> rfl
            | some b₀ =>
              cases b₀ with
              | false => cases t with | none => rfl | some b => cases b <;> rfl
              | true => rw [ht] at hpy; cases hpy
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← ih hit]
          constructor
          · rintro ⟨ms, hms, hhit⟩
            simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq] at hms
            obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := hms
            obtain ⟨ms₂, rfl⟩ := hok_list ys r₂ hr₂
            rw [hand_eq y] at hr₁
            obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hr₁
            cases w' with
            | err => simp only [Outcome.map] at hr_eq; cases hr_eq
            | diverge => simp only [Outcome.map] at hr_eq; cases hr_eq
            | ok t =>
              simp only [Outcome.map, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr_eq
              subst hr_eq
              simp only [List.any_cons, hka_false t, Bool.false_or] at hhit
              exact ⟨ms₂, hr₂, hhit⟩
          · rintro ⟨ms₂, hms₂, hhit⟩
            obtain ⟨t, ht⟩ := heval_nonempty_c y
            refine ⟨(y, kleeneAnd t (truthOf (fp y))) :: ms₂, ?_, ?_⟩
            · simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq]
              refine ⟨.ok (y, kleeneAnd t (truthOf (fp y))), ?_, .ok ms₂, hms₂, rfl⟩
              rw [hand_eq y]
              exact ⟨.ok (kleeneAnd t (truthOf (fp y))), ⟨.ok t, ht, rfl⟩, rfl⟩
            · simp only [List.any_cons, hka_false t, Bool.false_or, hhit]
        | true =>
          have hpy' : truthOf (fp y) = some true := beq_iff_eq.mp hpy
          simp only [↓reduceIte]
          have hka_true : ∀ t : Option Bool, kleeneAnd t (truthOf (fp y)) = t := by
            intro t; rw [hpy']
            cases t with
            | none => rfl
            | some b => cases b <;> rfl
          constructor
          · rintro ⟨ms, hms, hhit⟩
            simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq] at hms
            obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := hms
            obtain ⟨ms₂, rfl⟩ := hok_list ys r₂ hr₂
            rw [hand_eq y] at hr₁
            obtain ⟨w, ⟨w', hw', rfl⟩, rfl⟩ := hr₁
            cases w' with
            | err => simp only [Outcome.map] at hr_eq; cases hr_eq
            | diverge => simp only [Outcome.map] at hr_eq; cases hr_eq
            | ok t =>
              simp only [Outcome.map, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr_eq
              subst hr_eq
              rw [hka_true t] at hhit
              obtain ⟨ms₂', hms₂', hhit₂'⟩ := (ih (ms₂.any fun m => m.2 == some true)).mp ⟨ms₂, hr₂, rfl⟩
              refine ⟨(y, t) :: ms₂', ?_, ?_⟩
              · simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq]
                exact ⟨.ok (y, t), ⟨.ok t, hw', rfl⟩, .ok ms₂', hms₂', rfl⟩
              · simpa only [List.any_cons, hhit₂'] using hhit
          · rintro ⟨ms, hms, hhit⟩
            simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq] at hms
            obtain ⟨r₁, hr₁, r₂, hr₂, hr_eq⟩ := hms
            obtain ⟨ms₂, rfl⟩ := hok_flt (ys.filter fun y => truthOf (fp y) == some true) r₂ hr₂
            obtain ⟨w', hw', rfl⟩ := hr₁
            cases w' with
            | err => simp only [Outcome.map] at hr_eq; cases hr_eq
            | diverge => simp only [Outcome.map] at hr_eq; cases hr_eq
            | ok t =>
              simp only [Outcome.map, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq] at hr_eq
              subst hr_eq
              obtain ⟨ms₂', hms₂', hhit₂'⟩ := (ih (ms₂.any fun m => m.2 == some true)).mpr ⟨ms₂, hr₂, rfl⟩
              refine ⟨(y, kleeneAnd t (truthOf (fp y))) :: ms₂', ?_, ?_⟩
              · simp only [evalListMap, Outcomes.both, Set.mem_ofPred_eq]
                refine ⟨.ok (y, kleeneAnd t (truthOf (fp y))), ?_, .ok ms₂', hms₂', rfl⟩
                rw [hand_eq y]
                exact ⟨.ok (kleeneAnd t (truthOf (fp y))), ⟨.ok t, hw', rfl⟩, rfl⟩
              · simpa only [List.any_cons, hka_true t, hhit₂'] using hhit
    ext z
    simp only [Outcomes.bind, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨ms, hr, hz⟩)
      · obtain ⟨ms, hms⟩ := hok_list rs .err herr; cases hms
      · obtain ⟨ms, hms⟩ := hok_list rs .diverge hdiv; cases hms
      · obtain ⟨ms', hms', hhit'⟩ := (hbool_eq rs (ms.any fun m => m.2 == some true)).mp ⟨ms, hr, rfl⟩
        refine .inr (.inr ⟨ms', hms', ?_⟩)
        rcases hdk with rfl | rfl <;> simpa only [DepKind.joinRows, hhit'] using hz
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨ms', hr, hz⟩)
      · obtain ⟨ms', hms'⟩ := hok_flt (rs.filter fun y => truthOf (fp y) == some true) .err herr
        cases hms'
      · obtain ⟨ms', hms'⟩ := hok_flt (rs.filter fun y => truthOf (fp y) == some true) .diverge hdiv
        cases hms'
      · obtain ⟨ms, hms, hhit⟩ := (hbool_eq rs (ms'.any fun m => m.2 == some true)).mpr ⟨ms', hr, rfl⟩
        refine .inr (.inr ⟨ms, hms, ?_⟩)
        rcases hdk with rfl | rfl <;> simpa only [DepKind.joinRows, hhit] using hz
  constructor
  · rintro ⟨rs, hrs, hres⟩
    refine ⟨rs.filter fun y => truthOf (fp y) == some true, ?_, ?_⟩
    · rw [← hrs]; rfl
    · exact (hlist_flt rs) ▸ hres
  · rintro ⟨rs', hrs', hres⟩
    have hex : ∃ rs : List (Row D b), (rs : Bag D b) = br ∧
        rs.filter (fun y => truthOf (fp y) == some true) = rs' := by
      obtain ⟨rs₀, hrs₀⟩ := Quotient.exists_rep br
      let rest := rs₀.filter fun y => !(truthOf (fp y) == some true)
      refine ⟨rs' ++ rest, ?_, ?_⟩
      · change (rs' : Bag D b) + (rest : Bag D b) = br
        rw [hrs', ← hrs₀]
        change (Multiset.filter (fun y => truthOf (fp y) == some true) (rs₀ : Bag D b)) +
          (Multiset.filter (fun y => !(truthOf (fp y) == some true)) (rs₀ : Bag D b)) = (rs₀ : Bag D b)
        exact Multiset.filter_add_not _ _
      · rw [List.filter_append]
        have h1 : rs'.filter (fun y => truthOf (fp y) == some true) = rs' := by
          refine List.filter_eq_self.mpr fun y hy => ?_
          have hym : y ∈ br.filter fun y => truthOf (fp y) == some true :=
            hrs' ▸ Multiset.mem_coe.mpr hy
          exact (Multiset.mem_filter.mp hym).2
        have h2 : rest.filter (fun y => truthOf (fp y) == some true) = [] := by
          refine List.filter_eq_nil_iff.mpr fun y hy => ?_
          have hny := (List.mem_filter.mp hy).2
          cases htf : truthOf (fp y) == some true with
          | true => rw [htf] at hny; cases hny
          | false => exact Bool.false_ne_true
        rw [h1, h2, List.append_nil]
    obtain ⟨rs, hrs, rfl⟩ := hex
    exact ⟨rs, hrs, (hlist_flt rs).symm ▸ hres⟩

/-- Pulling a right-side filter into a `SEMI` join condition is `Equiv` when `c`
and `p` are statically error-free and `p` is deterministic. -/
theorem semi_pull_filter_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (p : Expr D (.row b :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcef : c.errorFree = true) (hpef : p.errorFree = true) (hpdet : p.deterministic = true) :
    Equiv C
      (.join .semi l (.filter r p) c)
      (.join .semi l r (.and c (p.rename (Ren.mapHead Col.inr)))) :=
  fun M _ ρ => eval_semi_anti_pull_filter_right .semi (.inl rfl) l r p c hcef hpef hpdet M ρ

/-- Pulling a right-side filter into an `ANTI` join condition is `Equiv` when `c`
and `p` are statically error-free and `p` is deterministic. -/
theorem anti_pull_filter_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (p : Expr D (.row b :: Γ) D.boolTy)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hcef : c.errorFree = true) (hpef : p.errorFree = true) (hpdet : p.deterministic = true) :
    Equiv C
      (.join .anti l (.filter r p) c)
      (.join .anti l r (.and c (p.rename (Ren.mapHead Col.inr)))) :=
  fun M _ ρ => eval_semi_anti_pull_filter_right .anti (.inr rfl) l r p c hcef hpef hpdet M ρ

/-- Soundness of `semiAntiPullFilterRight`. -/
theorem semiAntiPullFilterRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : semiAntiPullFilterRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r' c =>
    cases r' with
    | filter r pr =>
      cases k with
      | semi =>
        simp only [semiAntiPullFilterRight] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact semi_pull_filter_right l r pr c hcond.1.1 hcond.1.2 hcond.2
        · cases h
      | anti =>
        simp only [semiAntiPullFilterRight] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact anti_pull_filter_right l r pr c hcond.1.1 hcond.1.2 hcond.2
        · cases h
      | inner | left | full | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-- Reading a left-injected column `Col.inl c'` from `xy` equals reading `c'` from
`rowTakeLeft xy`. -/
private theorem row_get_inl_eq_takeLeft : ∀ {a b : Schema D} {t : D.Ty}
    (c' : Col a t) (xy : Row D (a ++ b)),
    xy.get (Col.inl c') = (rowTakeLeft xy).get c'
  | [], _, _, c', _ => by cases c'
  | _ :: _, _, _, .here, .cons _ _ => rfl
  | _ :: _, _, _, .there c'', .cons _ rest => row_get_inl_eq_takeLeft c'' rest

/-- If `Col.dropRight c = some c'`, then `c = Col.inl c'`. -/
private theorem col_eq_inl_of_dropRight : ∀ {a b : Schema D} {t : D.Ty}
    {c : Col (a ++ b) t} {c' : Col a t}, Col.dropRight c = some c' →
    c = Col.inl c'
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, _, .here, _, h => by cases h; rfl
  | _ :: _, _, _, .there c₀, c', h => by
    simp only [Col.dropRight, Col.split] at h
    cases hsp : c₀.split with
    | inl ca =>
      rw [hsp] at h; cases h
      have hc₀ : Col.dropRight c₀ = some ca := by simp only [Col.dropRight, hsp]
      exact congrArg Col.there (col_eq_inl_of_dropRight hc₀)
    | inr _ => rw [hsp] at h; cases h

/-- Selecting `cs` from `xy` equals selecting `cs'` from `rowTakeLeft xy` when
`Cols.dropRightOpt cs = some cs'`. -/
private theorem row_select_dropRightOpt {a b : Schema D} :
    {ks : Schema D} → {cs : Cols (a ++ b) ks} → {cs' : Cols a ks} →
    Cols.dropRightOpt cs = some cs' → ∀ (xy : Row D (a ++ b)),
    xy.select cs = (rowTakeLeft xy).select cs'
  | [], .nil, .nil, _, _ => rfl
  | _ :: _, .cons c cs, cs', h, xy => by
    simp only [Cols.dropRightOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨c', hc', cs₀', hcs₀', rfl⟩ := h
    have hc : c = Col.inl c' := col_eq_inl_of_dropRight hc'
    subst hc
    simp only [Row.select, row_get_inl_eq_takeLeft c' xy, row_select_dropRightOpt hcs₀' xy]

/-- Comparing two rows with `SortKey.dropRightListOpt` agrees with comparing
their left projections. -/
private theorem cmpRows_dropRightListOpt {a b : Schema D} :
    {ks : List (SortKey (a ++ b))} → {ks' : List (SortKey a)} →
    SortKey.dropRightListOpt ks = some ks' → ∀ (x y : Row D (a ++ b)),
    cmpRows ks x y = cmpRows ks' (rowTakeLeft x) (rowTakeLeft y)
  | [], ks', h, _, _ => by cases h; rfl
  | k :: ks, ks', h, x, y => by
    simp only [SortKey.dropRightListOpt, SortKey.dropRightOpt, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨k', ⟨c', hc', rfl⟩, ks₀', hks₀', rfl⟩ := h
    have hc : k.col = Col.inl c' := col_eq_inl_of_dropRight hc'
    simp only [cmpRows, hc, row_get_inl_eq_takeLeft c' x, row_get_inl_eq_takeLeft c' y,
      cmpRows_dropRightListOpt hks₀' x y, SortKey.cmpVal]
    cases (rowTakeLeft x).get c' <;> cases (rowTakeLeft y).get c' <;> rfl

/-- `aggFilterBag` commutes with `Multiset.map rowTakeLeft` when the filter
column drops right. -/
private theorem aggFilterBag_dropRight {a b : Schema D}
    {f : Option (Col (a ++ b) D.boolTy)} {f' : Option (Col a D.boolTy)}
    (hf : (match f with | none => some none | some c => (Col.dropRight c).map some) = some f')
    (grp : Bag D (a ++ b)) :
    (aggFilterBag f grp).map rowTakeLeft = aggFilterBag f' (grp.map rowTakeLeft) := by
  cases f with
  | none => cases hf; rfl
  | some c =>
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨c', hc', rfl⟩ := hf
    have hc : c = Col.inl c' := col_eq_inl_of_dropRight hc'
    subst hc
    simp only [aggFilterBag, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun xy _ => ?_
    simp only [Function.comp_apply, row_get_inl_eq_takeLeft c' xy]

/-- Mapping a bag through `f : Row D s → Row D s'` preserves `evalAggCall`
whenever `f` commutes with `aggFilterBag`, `argCols`, and `cmpRows`. -/
theorem evalAggCall_map (env : D.Env) {s s' args : Schema D} {r : D.Ty}
    (f : Row D s → Row D s') (op : D.AggOp args r) (dist : Bool)
    (argCols : Cols s args) (argCols' : Cols s' args)
    (flt : Option (Col s D.boolTy)) (flt' : Option (Col s' D.boolTy))
    (ord : List (SortKey s)) (ord' : List (SortKey s'))
    (b : Bag D s)
    (hfg : (aggFilterBag flt b).map f = aggFilterBag flt' (b.map f))
    (hsel : ∀ row : Row D s, row.select argCols = (f row).select argCols')
    (hcmp : ∀ x y : Row D s, cmpRows ord x y = cmpRows ord' (f x) (f y)) :
    evalAggCall env ⟨args, op, argCols, dist, flt, ord⟩ b =
      evalAggCall env ⟨args, op, argCols', dist, flt', ord'⟩ (b.map f) := by
  have harglists :
      aggArgLists ⟨args, op, argCols, dist, flt, ord⟩ (aggFilterBag flt b) =
      aggArgLists ⟨args, op, argCols', dist, flt', ord'⟩ (aggFilterBag flt' (b.map f)) := by
    rw [← hfg]
    set fg := aggFilterBag flt b
    have hmap_sel : fg.map (·.select argCols) = (fg.map f).map (·.select argCols') := by
      rw [Multiset.map_map]; congr 1; funext row; exact hsel row
    ext xs
    cases dist
    · simp only [aggArgLists, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, hl_eq, hl_pw, rfl⟩
        refine ⟨l.map f, ?_, ?_, ?_⟩
        · rw [← hl_eq]; rfl
        · exact List.pairwise_map.mpr (hl_pw.imp fun hxy => by simpa only [← hcmp] using hxy)
        · rw [List.map_map]; exact List.map_congr_left fun row _ => hsel row
      · rintro ⟨l', hl'_eq, hl'_pw, rfl⟩
        obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep fg
        have hperm : (l₀.map f).Perm l' := by
          rw [← Multiset.coe_eq_coe]
          have hl₀' : (l₀ : Bag D s) = fg := hl₀
          have h1 : ((l₀.map f : List (Row D s')) : Bag D s') = (l₀ : Bag D s).map f := rfl
          rw [h1, hl₀', hl'_eq]
        obtain ⟨l, hpl, hl_map⟩ := list_map_perm_lift f l₀ l' hperm
        refine ⟨l, (Multiset.coe_eq_coe.mpr hpl).trans hl₀, ?_, ?_⟩
        · rw [← hl_map, List.pairwise_map] at hl'_pw
          exact hl'_pw.imp fun hxy => by simpa only [hcmp] using hxy
        · rw [← hl_map, List.map_map]; exact List.map_congr_left fun row _ => (hsel row).symm
    · simp only [aggArgLists, ↓reduceIte, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, hl_mem, hl_pw, hl_rep, rfl⟩
        refine ⟨l.map f, ?_, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
          exact Multiset.mem_map_of_mem f (hl_mem row hrow)
        · exact List.pairwise_map.mpr (hl_pw.imp fun hxy => by simpa only [← hcmp] using hxy)
        · rw [← hmap_sel]
          have : (l.map f).map (·.select argCols') = l.map (·.select argCols) := by
            rw [List.map_map]; exact List.map_congr_left fun row _ => (hsel row).symm
          rwa [this]
        · rw [List.map_map]; exact List.map_congr_left fun row _ => hsel row
      · rintro ⟨l', hl'_mem, hl'_pw, hl'_rep, rfl⟩
        have hlft : ∀ (ys : List (Row D s')), (∀ y ∈ ys, y ∈ fg.map f) →
            ∃ l : List (Row D s), (∀ row ∈ l, row ∈ fg) ∧ l.map f = ys := by
          intro ys hys
          induction ys with
          | nil => exact ⟨[], (fun _ h => by cases h), rfl⟩
          | cons y ys ih =>
            obtain ⟨row, hrow, rfl⟩ := Multiset.mem_map.mp (hys y List.mem_cons_self)
            obtain ⟨l, hl, hmap⟩ := ih fun z hz => hys z (List.mem_cons_of_mem _ hz)
            refine ⟨row :: l, fun w hw => ?_, by simp only [List.map_cons, hmap]⟩
            cases List.mem_cons.mp hw with
            | inl heq => subst heq; exact hrow
            | inr hmem => exact hl w hmem
        obtain ⟨l, hl_mem, hl_map⟩ := hlft l' hl'_mem
        refine ⟨l, hl_mem, ?_, ?_, ?_⟩
        · rw [← hl_map, List.pairwise_map] at hl'_pw
          exact hl'_pw.imp fun hxy => by simpa only [hcmp] using hxy
        · rw [hmap_sel]
          have : l.map (·.select argCols) = l'.map (·.select argCols') := by
            rw [← hl_map, List.map_map]; exact List.map_congr_left fun row _ => hsel row
          rwa [this]
        · rw [← hl_map, List.map_map]; exact List.map_congr_left fun row _ => (hsel row).symm
  simp only [evalAggCall, harglists]

/-- `evalAggCall` on `grp` equals `evalAggCall` of `call'` on `grp.map rowTakeLeft`
when `AggCall.dropRightOpt call = some call'`. -/
private theorem evalAggCall_dropRightOpt (env : D.Env) {a b : Schema D} {r : D.Ty}
    {call : AggCall D (a ++ b) r} {call' : AggCall D a r}
    (hcall : AggCall.dropRightOpt call = some call') (grp : Bag D (a ++ b)) :
    evalAggCall env call grp = evalAggCall env call' (grp.map rowTakeLeft) := by
  simp only [AggCall.dropRightOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcall
  obtain ⟨argCols', hargs, flt', hflt, ord', hord, rfl⟩ := hcall
  exact evalAggCall_map env rowTakeLeft call.op call.distinct call.argCols argCols'
    call.filter flt' call.order ord' grp (aggFilterBag_dropRight hflt grp)
    (row_select_dropRightOpt hargs) (cmpRows_dropRightListOpt hord)

/-- `evalAggCalls` on `grp` equals `evalAggCalls` of `aggs'` on `grp.map rowTakeLeft`. -/
private theorem evalAggCalls_dropRightOpt (env : D.Env) {a b : Schema D} :
    {rs : Schema D} → {aggs : AggCalls D (a ++ b) rs} → {aggs' : AggCalls D a rs} →
    AggCalls.dropRightOpt aggs = some aggs' → ∀ (grp : Bag D (a ++ b)),
    evalAggCalls env aggs grp = evalAggCalls env aggs' (grp.map rowTakeLeft)
  | [], .nil, .nil, _, _ => rfl
  | _ :: _, .cons call calls, aggs', h, grp => by
    simp only [AggCalls.dropRightOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨call', hcall, calls', hcalls, rfl⟩ := h
    simp only [evalAggCalls, evalAggCall_dropRightOpt env hcall grp,
      evalAggCalls_dropRightOpt env hcalls grp]

/-- Converting an inner join directly beneath an `aggregate` into a semi-join
when all grouping keys and aggregate calls read only left columns and `c` equates
a unique key of `r` to left columns is unconditionally `Equiv`. -/
theorem agg_inner_join_unique_to_semi [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b ks as : Schema D} (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (grp : Group (a ++ b) ks) (grp' : Group a ks)
    (aggs : AggCalls D (a ++ b) as) (aggs' : AggCalls D a as)
    (hgrp : Group.dropRightOpt grp = some grp')
    (haggs : AggCalls.dropRightOpt aggs = some aggs')
    (huniq : Plan.UniqueKeys C r (extractEquiRightCols c).2) :
    Equiv C
      (.aggregate (.join .inner l r c) grp aggs)
      (.aggregate (.join .semi l r c) grp' aggs') := by
  intro M hM ρ
  show eval M ρ (.aggregate (.join .semi l r c) grp' aggs') =
    eval M ρ (.aggregate (.join .inner l r c) grp aggs)
  cases grp with
  | scalar =>
    cases hgrp
    change (eval M ρ (.join .semi l r c)).bind
        (fun j => Outcomes.map (fun av => ({av} : Bag D as)) (evalAggCalls M.env aggs' j)) =
      (eval M ρ (.join .inner l r c)).bind
        (fun j => Outcomes.map (fun av => ({av} : Bag D as)) (evalAggCalls M.env aggs j))
    rw [← eval_inner_join_unique_map_left l r c huniq M hM ρ, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun j _ => ?_
    rw [evalAggCalls_dropRightOpt M.env haggs j]
  | keys cols =>
    simp only [Group.dropRightOpt, Option.map_eq_some_iff] at hgrp
    obtain ⟨cols', hcols, rfl⟩ := hgrp
    have hagg : ∀ {s : Schema D} (p : Plan D Γ s) (cs : Cols s ks) (as' : AggCalls D s as),
        eval M ρ (.aggregate p (.keys cs) as') = (eval M ρ p).bind (evalGroupKeys M.env cs as') :=
      fun _ _ _ => by simp only [eval]
    rw [hagg, hagg, ← eval_inner_join_unique_map_left l r c huniq M hM ρ, Outcomes.bind_map]
    refine Outcomes.bind_congr_mem fun j _ => ?_
    simp only [evalGroupKeys]
    have hsel : ∀ xy : Row D (a ++ b), xy.select cols = (rowTakeLeft xy).select cols' :=
      row_select_dropRightOpt hcols
    have hmap : (j.map rowTakeLeft).map (·.select cols') = j.map (·.select cols) := by
      rw [Multiset.map_map]; congr 1; funext xy; exact (hsel xy).symm
    rw [hmap]
    refine Outcomes.bind_congr_mem fun reps _ => ?_
    refine evalBagMap_congr fun kv _ => ?_
    congr 1
    have hflt : (j.filter fun xy => Row.key (xy.select cols) == Row.key kv).map rowTakeLeft =
        (j.map rowTakeLeft).filter fun x => Row.key (x.select cols') == Row.key kv := by
      rw [Multiset.filter_map]; congr 1
      refine Multiset.filter_congr fun xy _ => by simp only [Function.comp_apply, hsel xy]
    rw [← hflt, evalAggCalls_dropRightOpt M.env haggs]

/-- Soundness of `aggInnerJoinUniqueToSemi`. -/
theorem aggInnerJoinUniqueToSemi_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : aggInnerJoinUniqueToSemi C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | aggregate p' grp aggs =>
    cases p' with
    | join k l r c =>
      cases k with
      | inner =>
        simp only [aggInnerJoinUniqueToSemi] at h
        cases hgrp : Group.dropRightOpt grp with
        | none => simp only [hgrp] at h; cases h
        | some grp' =>
          cases haggs : AggCalls.dropRightOpt aggs with
          | none => simp only [hgrp, haggs] at h; cases h
          | some aggs' =>
            simp only [hgrp, haggs] at h
            split at h
            · rename_i huniq
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact agg_inner_join_unique_to_semi l r c grp grp' aggs aggs' hgrp haggs
                (Plan.uniqueKeys_sound huniq)
            · cases h
      | left | full | semi | anti | antiNA | mark | mark2 | single => cases h
    | _ => cases h
  | _ => cases h

/-- Concrete non-vacuity example for `semi_drop_distinct`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true)
    (hbool : D.keyIsId D.boolTy = true) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv [] (.join .semi (.scan l) (.distinct (.scan r)) c) (.join .semi (.scan l) (.scan r) c) := by
  intro l r c
  exact semi_drop_distinct (.scan l) (.scan r) c
    (by simp [c, Expr.respectsKeys, heq]) (by simp [c, Expr.deterministic]) hbool

/-- Concrete non-vacuity example for `semi_pull_project_right`. -/
example [LawfulDialect D] {t : D.Ty} :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let es : Exprs D (.row [t] :: []) [t] := .cons (.var (.here .here)) .nil
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.join .semi (.scan l) (.project (.scan r) es) c)
      (.join .semi (.scan l) (.scan r) (c.subst (Sub.ofRightExprs es))) := by
  intro l r es c
  exact semi_pull_project_right (.scan l) (.scan r) es c
    (by simp [es, Exprs.errorFree, Expr.errorFree])
    (by simp [es, Exprs.deterministic, Expr.deterministic])

/-- Concrete non-vacuity example for `semi_pull_filter_right`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let pr : Expr D (.row [t] :: []) D.boolTy := .isNull (.var (.here .here))
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.join .semi (.scan l) (.filter (.scan r) pr) c)
      (.join .semi (.scan l) (.scan r) (.and c (pr.rename (Ren.mapHead Col.inr)))) := by
  intro l r pr c
  exact semi_pull_filter_right (.scan l) (.scan r) pr c
    (by simp [c, Expr.errorFree, heq]) (by simp [pr, Expr.errorFree]) (by simp [pr, Expr.deterministic])

/-- Concrete non-vacuity example for `agg_inner_join_unique_to_semi`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let C : List (Constraint D) := [.primaryKey r (.cons .here .nil)]
    let c : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv C
      (.aggregate (.join .inner (.scan l) (.scan r) c)
        (.keys (.cons (Col.inl (b := [t]) .here) .nil)) .nil)
      (.aggregate (.join .semi (.scan l) (.scan r) c)
        (.keys (.cons .here .nil)) .nil) := by
  intro l r C c
  refine agg_inner_join_unique_to_semi (.scan l) (.scan r) c
    (.keys (.cons (Col.inl (b := [t]) .here) .nil)) (.keys (.cons .here .nil))
    .nil .nil rfl rfl ?_
  intro M hM ρ b hb
  cases hb
  have hcols : extractEquiRightCols c = ⟨[t], .cons .here .nil⟩ := by
    simp only [c, extractEquiRightCols, extractEquiRightColsAux, splitHeadJoinVar, Expr.asVar?,
      heq, ↓reduceIte, Col.inl, Col.inr]
    rfl
  have hpk := hM _ List.mem_cons_self
  rw [hcols]
  exact hpk.2

/-! ## Pulling `SEMI` and `ANTI` joins out of inner joins -/

/-- `evalPerLeftRow` for `.semi` with a pure predicate is `Outcomes.pure` of a bag filter. -/
private theorem evalPerLeftRow_semi_pure {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Option Bool) :
    evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) (fun x y => Outcomes.pure (p x y)) =
      Outcomes.pure (bl.filter fun x => ∃ y ∈ br, p x y = some true) := by
  refine Quotient.inductionOn br fun rs => ?_
  change evalPerLeftRow .semi bl (fun _ => Outcomes.pure (rs : Bag D b))
      (fun x y => Outcomes.pure (p x y)) =
    Outcomes.pure (bl.filter fun x => ∃ y ∈ (rs : Bag D b), p x y = some true)
  have hper : ∀ x : Row D a,
      perLeftRow .semi (fun _ => Outcomes.pure (rs : Bag D b))
        (fun x y => Outcomes.pure (p x y)) x =
      Outcomes.pure (if ∃ y ∈ (rs : Bag D b), p x y = some true then {x} else 0) := by
    intro x
    rw [perLeftRow_pure_eq .semi rs (fun x y => Outcomes.pure (p x y)) x
      (fun ms => if ms.any (·.2 == some true) then {x} else 0) (fun ms => by
        simp only [DepKind.joinRows, Except.map, pure, Except.pure]
        split <;> rfl)]
    rw [evalListMap_pure, Outcomes.map_pure]
    congr 1
    have hany : (rs.zip (rs.map (p x))).any (·.2 == some true) = true ↔
        ∃ y ∈ (rs : Bag D b), p x y = some true := by
      simp only [List.any_eq_true, beq_iff_eq, Multiset.mem_coe]
      constructor
      · rintro ⟨⟨y, t⟩, hmem, rfl⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_zip, List.length_map, min_self] at hi
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at heq
        exact ⟨y, heq.1 ▸ List.getElem_mem hi, heq.1 ▸ heq.2⟩
      · rintro ⟨y, hy, hpy⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        refine ⟨(rs[i], p x rs[i]), ?_, hpy⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp only [List.length_zip, List.length_map, min_self]; exact hi,
          by simp only [List.getElem_zip, List.getElem_map]⟩
    by_cases h : ∃ y ∈ (rs : Bag D b), p x y = some true
    · simp only [h, ↓reduceIte, hany.mpr h]
    · have hf : (rs.zip (rs.map (p x))).any (·.2 == some true) = false :=
        Bool.eq_false_iff.mpr fun ht => h (hany.mp ht)
      simp only [h, hf, Bool.false_eq_true, ↓reduceIte]
  have hper_eq : evalPerLeftRow .semi bl (fun _ => Outcomes.pure (rs : Bag D b))
      (fun x y => Outcomes.pure (p x y)) =
      (evalBagMap bl fun x => Outcomes.pure
        (if ∃ y ∈ (rs : Bag D b), p x y = some true then {x} else 0)).map Multiset.join := by
    rw [evalPerLeftRow]
    congr 2; funext x; exact hper x
  rw [hper_eq, evalBagMap_pure, Outcomes.map_pure]
  congr 1
  rw [Multiset.filter_eq_bind, Multiset.bind]

/-- `evalPerLeftRow` for `.anti` with a pure predicate is `Outcomes.pure` of a bag filter. -/
private theorem evalPerLeftRow_anti_pure {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Option Bool) :
    evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) (fun x y => Outcomes.pure (p x y)) =
      Outcomes.pure (bl.filter fun x => ∀ y ∈ br, p x y ≠ some true) := by
  refine Quotient.inductionOn br fun rs => ?_
  change evalPerLeftRow .anti bl (fun _ => Outcomes.pure (rs : Bag D b))
      (fun x y => Outcomes.pure (p x y)) =
    Outcomes.pure (bl.filter fun x => ∀ y ∈ (rs : Bag D b), p x y ≠ some true)
  have hper : ∀ x : Row D a,
      perLeftRow .anti (fun _ => Outcomes.pure (rs : Bag D b))
        (fun x y => Outcomes.pure (p x y)) x =
      Outcomes.pure (if ∀ y ∈ (rs : Bag D b), p x y ≠ some true then {x} else 0) := by
    intro x
    rw [perLeftRow_pure_eq .anti rs (fun x y => Outcomes.pure (p x y)) x
      (fun ms => if ms.any (·.2 == some true) then 0 else {x}) (fun ms => by
        simp only [DepKind.joinRows, Except.map, pure, Except.pure]
        split <;> rfl)]
    rw [evalListMap_pure, Outcomes.map_pure]
    congr 1
    have hany : (rs.zip (rs.map (p x))).any (·.2 == some true) = true ↔
        ∃ y ∈ (rs : Bag D b), p x y = some true := by
      simp only [List.any_eq_true, beq_iff_eq, Multiset.mem_coe]
      constructor
      · rintro ⟨⟨y, t⟩, hmem, rfl⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_zip, List.length_map, min_self] at hi
        simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at heq
        exact ⟨y, heq.1 ▸ List.getElem_mem hi, heq.1 ▸ heq.2⟩
      · rintro ⟨y, hy, hpy⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        refine ⟨(rs[i], p x rs[i]), ?_, hpy⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp only [List.length_zip, List.length_map, min_self]; exact hi,
          by simp only [List.getElem_zip, List.getElem_map]⟩
    by_cases h : ∀ y ∈ (rs : Bag D b), p x y ≠ some true
    · have hf : (rs.zip (rs.map (p x))).any (·.2 == some true) = false :=
        Bool.eq_false_iff.mpr fun ht => by
          obtain ⟨y, hy, hpy⟩ := hany.mp ht
          exact h y hy hpy
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · contradiction
    · push Not at h
      have ht : (rs.zip (rs.map (p x))).any (·.2 == some true) = true := hany.mpr h
      have h' : ¬ ∀ y ∈ (rs : Bag D b), p x y ≠ some true := fun hall => by
        obtain ⟨y, hy, hpy⟩ := h
        exact hall y hy hpy
      simp only [h', ht, ↓reduceIte]
  have hper_eq : evalPerLeftRow .anti bl (fun _ => Outcomes.pure (rs : Bag D b))
      (fun x y => Outcomes.pure (p x y)) =
      (evalBagMap bl fun x => Outcomes.pure
        (if ∀ y ∈ (rs : Bag D b), p x y ≠ some true then {x} else 0)).map Multiset.join := by
    rw [evalPerLeftRow]
    congr 2; funext x; exact hper x
  rw [hper_eq, evalBagMap_pure, Outcomes.map_pure]
  congr 1
  rw [Multiset.filter_eq_bind, Multiset.bind]

/-- Pure `Outcomes.both` reassociation swapping the outer two operands. -/
private theorem both_pure_reassoc {α β γ δ ε ζ : Type}
    (ox : Outcomes α) (oy : Outcomes β) (oz : Outcomes γ)
    (f₁ : α → β → δ) (g₁ : δ → γ → ζ) (f₂ : α → γ → ε) (g₂ : ε → β → ζ)
    (heq : ∀ a b c, g₁ (f₁ a b) c = g₂ (f₂ a c) b) :
    Outcomes.both (Outcomes.both ox oy fun a b => Outcomes.pure (f₁ a b)) oz
      (fun d c => Outcomes.pure (g₁ d c)) =
    Outcomes.both (Outcomes.both ox oz fun a c => Outcomes.pure (f₂ a c)) oy
      (fun e b => Outcomes.pure (g₂ e b)) := by
  ext r
  constructor
  · rintro ⟨rxy, ⟨rx, hrx, ry, hry, h1⟩, rz, hrz, h2⟩
    cases rx with
    | err =>
      cases ry <;> cases rz <;> simp only at h1 h2 <;> subst h1 <;>
        exact ⟨.err, ⟨.err, hrx, _, hrz, rfl⟩, _, hry, h2⟩
    | diverge =>
      cases ry with
      | err => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hrz, rfl⟩, .err, hry, h2⟩
      | diverge => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hrz, rfl⟩, .diverge, hry, h2⟩
      | ok b => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hrz, rfl⟩, .ok b, hry, h2⟩
    | ok a =>
      cases ry with
      | err =>
        simp only at h1; subst h1
        cases rz with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hrz, rfl⟩, .err, hry, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, .err, hry, h2⟩
        | ok c => simp only at h2; exact ⟨.ok (f₂ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, .err, hry, h2⟩
      | diverge =>
        simp only at h1; subst h1
        cases rz with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hrz, rfl⟩, .diverge, hry, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, .diverge, hry, h2⟩
        | ok c => simp only at h2; exact ⟨.ok (f₂ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, .diverge, hry, h2⟩
      | ok b =>
        simp only at h1; subst h1
        cases rz with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hrz, rfl⟩, .ok b, hry, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hrz, rfl⟩, .ok b, hry, h2⟩
        | ok c =>
          simp only at h2
          refine ⟨.ok (f₂ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, .ok b, hry, ?_⟩
          simp only [← heq a b c]; exact h2
  · rintro ⟨rxz, ⟨rx, hrx, rz, hrz, h1⟩, ry, hry, h2⟩
    cases rx with
    | err =>
      cases rz <;> cases ry <;> simp only at h1 h2 <;> subst h1 <;>
        exact ⟨.err, ⟨.err, hrx, _, hry, rfl⟩, _, hrz, h2⟩
    | diverge =>
      cases rz with
      | err => cases ry <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hry, rfl⟩, .err, hrz, h2⟩
      | diverge => cases ry <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hry, rfl⟩, .diverge, hrz, h2⟩
      | ok c => cases ry <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨_, ⟨.diverge, hrx, _, hry, rfl⟩, .ok c, hrz, h2⟩
    | ok a =>
      cases rz with
      | err =>
        simp only at h1; subst h1
        cases ry with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hry, rfl⟩, .err, hrz, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hry, rfl⟩, .err, hrz, h2⟩
        | ok b => simp only at h2; exact ⟨.ok (f₁ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .err, hrz, h2⟩
      | diverge =>
        simp only at h1; subst h1
        cases ry with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hry, rfl⟩, .diverge, hrz, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hry, rfl⟩, .diverge, hrz, h2⟩
        | ok b => simp only at h2; exact ⟨.ok (f₁ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .diverge, hrz, h2⟩
      | ok c =>
        simp only at h1; subst h1
        cases ry with
        | err => simp only at h2; exact ⟨.err, ⟨.ok a, hrx, .err, hry, rfl⟩, .ok c, hrz, h2⟩
        | diverge => simp only at h2; exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hry, rfl⟩, .ok c, hrz, h2⟩
        | ok b =>
          simp only at h2
          refine ⟨.ok (f₁ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .ok c, hrz, ?_⟩
          simp only [heq a b c]; exact h2

/-- Pure `Outcomes.both` associativity `ox × (oy × oz) = (ox × oy) × oz`. -/
private theorem both_pure_assoc_rl {α β γ δ ε ζ : Type}
    (ox : Outcomes α) (oy : Outcomes β) (oz : Outcomes γ)
    (f₁ : β → γ → δ) (g₁ : α → δ → ζ) (f₂ : α → β → ε) (g₂ : ε → γ → ζ)
    (heq : ∀ a b c, g₁ a (f₁ b c) = g₂ (f₂ a b) c) :
    Outcomes.both ox (Outcomes.both oy oz fun b c => Outcomes.pure (f₁ b c))
      (fun a d => Outcomes.pure (g₁ a d)) =
    Outcomes.both (Outcomes.both ox oy fun a b => Outcomes.pure (f₂ a b)) oz
      (fun e c => Outcomes.pure (g₂ e c)) := by
  ext r
  constructor
  · rintro ⟨rx, hrx, ryz, ⟨ry, hry, rz, hrz, h1⟩, h2⟩
    cases rx with
    | err =>
      cases ry <;> cases rz <;> simp only at h1 h2 <;> subst h1 <;>
        exact ⟨.err, ⟨.err, hrx, _, hry, rfl⟩, _, hrz, h2⟩
    | diverge =>
      cases ry <;> cases rz <;> simp only at h1 h2 <;> subst h1 <;>
        exact ⟨_, ⟨.diverge, hrx, _, hry, rfl⟩, _, hrz, h2⟩
    | ok a =>
      cases ry with
      | err =>
        cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.err, ⟨.ok a, hrx, .err, hry, rfl⟩, _, hrz, h2⟩
      | diverge =>
        cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.diverge, ⟨.ok a, hrx, .diverge, hry, rfl⟩, _, hrz, h2⟩
      | ok b =>
        cases rz with
        | err => simp only at h1; subst h1; simp only at h2
                 exact ⟨.ok (f₂ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .err, hrz, h2⟩
        | diverge => simp only at h1; subst h1; simp only at h2
                     exact ⟨.ok (f₂ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .diverge, hrz, h2⟩
        | ok c =>
          simp only at h1; subst h1; simp only at h2
          refine ⟨.ok (f₂ a b), ⟨.ok a, hrx, .ok b, hry, rfl⟩, .ok c, hrz, ?_⟩
          simp only [← heq a b c]; exact h2
  · rintro ⟨rxy, ⟨rx, hrx, ry, hry, h1⟩, rz, hrz, h2⟩
    cases rx with
    | err =>
      cases ry with
      | err => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.err, hrx, _, ⟨.err, hry, _, hrz, rfl⟩, h2⟩
      | diverge => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.err, hrx, _, ⟨.diverge, hry, _, hrz, rfl⟩, h2⟩
      | ok b => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.err, hrx, _, ⟨.ok b, hry, _, hrz, rfl⟩, h2⟩
    | diverge =>
      cases ry with
      | err => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.diverge, hrx, _, ⟨.err, hry, _, hrz, rfl⟩, h2⟩
      | diverge => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.diverge, hrx, _, ⟨.diverge, hry, _, hrz, rfl⟩, h2⟩
      | ok b => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.diverge, hrx, _, ⟨.ok b, hry, _, hrz, rfl⟩, h2⟩
    | ok a =>
      cases ry with
      | err => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.ok a, hrx, _, ⟨.err, hry, _, hrz, rfl⟩, h2⟩
      | diverge => cases rz <;> simp only at h1 h2 <;> subst h1 <;>
          exact ⟨.ok a, hrx, _, ⟨.diverge, hry, _, hrz, rfl⟩, h2⟩
      | ok b =>
        simp only at h1; subst h1
        cases rz with
        | err => simp only at h2; exact ⟨.ok a, hrx, .err, ⟨.ok b, hry, .err, hrz, rfl⟩, h2⟩
        | diverge => simp only at h2; exact ⟨.ok a, hrx, .diverge, ⟨.ok b, hry, .diverge, hrz, rfl⟩, h2⟩
        | ok c =>
          simp only at h2
          refine ⟨.ok a, hrx, .ok (f₁ b c), ⟨.ok b, hry, .ok c, hrz, rfl⟩, ?_⟩
          simp only [heq a b c]; exact h2

/-- Pure bag filter over `Outcomes.pure`. -/
private theorem evalBagFilter_pure {α : Type} (b : Multiset α) (p : α → Option Bool) :
    evalBagFilter b (fun x => Outcomes.pure (p x)) =
      Outcomes.pure (b.filter fun x => p x = some true) := by
  rw [evalBagFilter_eq_join]
  simp only [Outcomes.map_pure]
  rw [evalBagMap_pure, Outcomes.map_pure]
  congr 1
  rw [Multiset.filter_eq_bind, Multiset.bind]

/-- Pure `Row.get` on `Col.liftLeftAssoc`. -/
private theorem row_get_liftLeftAssoc {a b d : Schema D} {t : D.Ty}
    (x : Row D a) (y : Row D b) (z : Row D d) (col : Col (a ++ d) t) :
    (Row.append (Row.append x y) z).get (Col.liftLeftAssoc (a := a) (b := b) (d := d) col) =
      (Row.append x z).get col := by
  induction a with
  | nil =>
    cases x
    simp only [Col.liftLeftAssoc, Col.split, Row.append, HList.append, Row.get_append_inr]
  | cons u us ih =>
    cases x with
    | cons v vs =>
      cases col with
      | here => rfl
      | there col' =>
        have hrec := ih vs col'
        simp only [Col.liftLeftAssoc] at hrec ⊢
        cases hsp : col'.split with
        | inl ca =>
          simp only [Col.split, hsp, Col.inl, Row.append, HList.append, Row.get] at hrec ⊢
          exact hrec
        | inr cd =>
          simp only [Col.split, hsp, Col.inr, Row.append, HList.append, Row.get] at hrec ⊢
          exact hrec

/-- Pure `Row.get` on `Col.inrAssoc`. -/
private theorem row_get_inrAssoc {a b d : Schema D} {t : D.Ty}
    (x : Row D a) (y : Row D b) (z : Row D d) (col : Col (b ++ d) t) :
    (Row.append (Row.append x y) z).get (Col.inrAssoc (a := a) (b := b) (c := d) col) =
      (Row.append y z).get col := by
  induction b with
  | nil =>
    cases y
    simp only [Col.inrAssoc, Col.split, Row.append, HList.append, Row.get_append_inr]
  | cons u us ih =>
    cases y with
    | cons v vs =>
      cases col with
      | here =>
        simp only [Col.inrAssoc, Col.split, Row.get_append_inl, Row.get_append_inr,
          Row.append, HList.append, Row.get]
      | there col' =>
        have hrec := ih vs col'
        simp only [Col.inrAssoc] at hrec ⊢
        cases hsp : col'.split with
        | inl cb =>
          simp only [Col.split, hsp, Row.get_append_inl, Row.get_append_inr, Row.get] at hrec ⊢
          exact hrec
        | inr cd =>
          simp only [Col.split, hsp, Row.get_append_inr] at hrec ⊢
          exact hrec

/-- Extracting a pure truth function from an error-free, deterministic,
terminating Boolean expression. -/
private theorem exists_pure_truthOf [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (M : Model D) (hM : M ⊨ C) (ρ : Valuation D Γ)
    (e : Expr D (.row s :: Γ) D.boolTy)
    (hef : Expr.ErrorFree C e) (hdet : Expr.Deterministic C e)
    (hterm : Expr.Terminates C e) :
    ∃ f : Row D s → Option Bool, ∀ x,
      (evalE M (.row x ρ) e).map truthOf = Outcomes.pure (f x) := by
  have h1 : ∀ x, ∃ v : Option Bool,
      (evalE M (.row x ρ) e).map truthOf = Outcomes.pure v := by
    intro x
    obtain ⟨o, ho⟩ := evalE_nonempty M (.row x ρ) e
    cases o with
    | err => exact absurd ho (hef M hM (.row x ρ))
    | diverge => exact absurd ho (hterm M hM (.row x ρ))
    | ok v =>
      refine ⟨truthOf v, ?_⟩
      ext r
      constructor
      · rintro ⟨o', ho', rfl⟩
        have heq := hdet M hM (.row x ρ) ho' ho
        subst heq; rfl
      · rintro rfl
        exact ⟨.ok v, ho, rfl⟩
  exact ⟨fun x => (h1 x).choose, fun x => (h1 x).choose_spec⟩

/-- Bag identity for pulling a left-side filter out of an inner join. -/
private theorem filter_left_inner_bags {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (P : Row D a → Prop) [DecidablePred P]
    (Q : Row D (a ++ b) → Prop) [DecidablePred Q]
    (P' : Row D (a ++ b) → Prop) [DecidablePred P']
    (hP : ∀ x y, P' (Row.append x y) ↔ P x) :
    (((bl.filter P).product br).map fun xy => Row.append xy.1 xy.2).filter Q =
      (((bl.product br).map fun xy => Row.append xy.1 xy.2).filter Q).filter P' := by
  rw [product_map_eq_bind, product_map_eq_bind, Multiset.filter_eq_bind, Multiset.filter_eq_bind,
    Multiset.filter_eq_bind, Multiset.filter_eq_bind]
  simp only [Multiset.bind_assoc, Multiset.bind_map]
  congr 1; funext x
  by_cases hpx : P x
  · simp only [hpx, ↓reduceIte, Multiset.singleton_bind]
    congr 1; funext y
    by_cases hq : Q (Row.append x y)
    · have hpx' : P' (Row.append x y) := (hP x y).mpr hpx
      simp only [hq, hpx', ↓reduceIte, Multiset.singleton_bind]
    · simp only [hq, ↓reduceIte, Multiset.zero_bind]
  · simp only [hpx, ↓reduceIte, Multiset.zero_bind]
    symm
    have hz : ∀ y : Row D b,
        ((if Q (Row.append x y) then ({Row.append x y} : Bag D (a ++ b)) else 0).bind fun xy =>
          if P' xy then {xy} else 0) = 0 := by
      intro y
      by_cases hq : Q (Row.append x y)
      · have hpx' : ¬ P' (Row.append x y) := fun h => hpx ((hP x y).mp h)
        simp only [hq, hpx', ↓reduceIte, Multiset.singleton_bind]
      · simp only [hq, ↓reduceIte, Multiset.zero_bind]
    simp only [hz, Multiset.bind_zero]

/-- Bag identity for pulling a right-side filter out of an inner join. -/
private theorem filter_right_inner_bags {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (P : Row D b → Prop) [DecidablePred P]
    (Q : Row D (a ++ b) → Prop) [DecidablePred Q]
    (P' : Row D (a ++ b) → Prop) [DecidablePred P']
    (hP : ∀ x y, P' (Row.append x y) ↔ P y) :
    ((bl.product (br.filter P)).map fun xy => Row.append xy.1 xy.2).filter Q =
      (((bl.product br).map fun xy => Row.append xy.1 xy.2).filter Q).filter P' := by
  rw [product_map_eq_bind, product_map_eq_bind, Multiset.filter_eq_bind, Multiset.filter_eq_bind,
    Multiset.filter_eq_bind, Multiset.filter_eq_bind]
  simp only [Multiset.bind_assoc, Multiset.bind_map]
  congr 1; funext x
  congr 1; funext y
  by_cases hpy : P y
  · simp only [hpy, ↓reduceIte, Multiset.singleton_bind]
    by_cases hq : Q (Row.append x y)
    · have hpy' : P' (Row.append x y) := (hP x y).mpr hpy
      simp only [hq, hpy', ↓reduceIte, Multiset.singleton_bind]
    · simp only [hq, ↓reduceIte, Multiset.zero_bind]
  · simp only [hpy, ↓reduceIte, Multiset.zero_bind]
    symm
    by_cases hq : Q (Row.append x y)
    · have hpy' : ¬ P' (Row.append x y) := fun h => hpy ((hP x y).mp h)
      simp only [hq, hpy', ↓reduceIte, Multiset.singleton_bind]
    · simp only [hq, ↓reduceIte, Multiset.zero_bind]

/-- Pulling a `SEMI` join out of the left input of an inner join is `Equiv`
when both conditions are semantically error-free, deterministic, and terminating. -/
theorem semi_pull_join_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b d : Schema D} (l : Plan D Γ a) (s : Plan D Γ d) (r : Plan D Γ b)
    (c₁ : Expr D (.row (a ++ d) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc₁_ef : Expr.ErrorFree C c₁) (hc₂_ef : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner (.join .semi l s c₁) r c₂)
      (.join .semi (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))) := by
  intro M hM ρ
  obtain ⟨f₁, hf₁⟩ := exists_pure_truthOf M hM ρ c₁ hc₁_ef hc₁_det hc₁_term
  obtain ⟨f₂, hf₂⟩ := exists_pure_truthOf M hM ρ c₂ hc₂_ef hc₂_det hc₂_term
  have hf₁' : ∀ (xy : Row D (a ++ b)) (z : Row D d),
      (evalE M (.row (Row.append xy z) ρ)
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))).map truthOf =
      Outcomes.pure (f₁ (Row.append (Row.split xy).1 z)) := by
    intro xy z
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    have hren := evalE_rename M (RenAgrees.mapHead
      (Col.liftLeftAssoc (a := a) (b := b) (d := d)) ρ
      (fun col => row_get_liftLeftAssoc (Row.split xy).1 (Row.split xy).2 z col)) c₁
    rw [hren, hf₁]
  change Outcomes.Rel .equiv
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ s) fun bl bs =>
        evalPerLeftRow .semi bl (fun _ => Outcomes.pure bs) fun x z =>
          (evalE M (.row (Row.append x z) ρ) c₁).map truthOf)
      (eval M ρ r)
      fun bls br => evalBagFilter ((bls.product br).map fun xy => Row.append xy.1 xy.2)
        fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
          fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
      (eval M ρ s)
      fun blr bs => evalPerLeftRow .semi blr (fun _ => Outcomes.pure bs) fun xy z =>
        (evalE M (.row (Row.append xy z) ρ)
          (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))).map truthOf)
  simp only [Outcomes.Rel, hf₁, hf₂, hf₁', evalPerLeftRow_semi_pure, evalBagFilter_pure]
  exact (both_pure_reassoc (eval M ρ l) (eval M ρ s) (eval M ρ r) _ _ _ _ fun bl bs br =>
    filter_left_inner_bags bl br
      (fun x => ∃ z ∈ bs, f₁ (Row.append x z) = some true)
      (fun xy => f₂ xy = some true)
      (fun xy => ∃ z ∈ bs, f₁ (Row.append (Row.split xy).1 z) = some true)
      (fun x y => by simp only [Row.split_append])).symm

/-- Pulling an `ANTI` join out of the left input of an inner join is `Equiv`
when both conditions are semantically error-free, deterministic, and terminating. -/
theorem anti_pull_join_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b d : Schema D} (l : Plan D Γ a) (s : Plan D Γ d) (r : Plan D Γ b)
    (c₁ : Expr D (.row (a ++ d) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc₁_ef : Expr.ErrorFree C c₁) (hc₂_ef : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner (.join .anti l s c₁) r c₂)
      (.join .anti (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))) := by
  intro M hM ρ
  obtain ⟨f₁, hf₁⟩ := exists_pure_truthOf M hM ρ c₁ hc₁_ef hc₁_det hc₁_term
  obtain ⟨f₂, hf₂⟩ := exists_pure_truthOf M hM ρ c₂ hc₂_ef hc₂_det hc₂_term
  have hf₁' : ∀ (xy : Row D (a ++ b)) (z : Row D d),
      (evalE M (.row (Row.append xy z) ρ)
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))).map truthOf =
      Outcomes.pure (f₁ (Row.append (Row.split xy).1 z)) := by
    intro xy z
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    have hren := evalE_rename M (RenAgrees.mapHead
      (Col.liftLeftAssoc (a := a) (b := b) (d := d)) ρ
      (fun col => row_get_liftLeftAssoc (Row.split xy).1 (Row.split xy).2 z col)) c₁
    rw [hren, hf₁]
  change Outcomes.Rel .equiv
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ s) fun bl bs =>
        evalPerLeftRow .anti bl (fun _ => Outcomes.pure bs) fun x z =>
          (evalE M (.row (Row.append x z) ρ) c₁).map truthOf)
      (eval M ρ r)
      fun bls br => evalBagFilter ((bls.product br).map fun xy => Row.append xy.1 xy.2)
        fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
          fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
      (eval M ρ s)
      fun blr bs => evalPerLeftRow .anti blr (fun _ => Outcomes.pure bs) fun xy z =>
        (evalE M (.row (Row.append xy z) ρ)
          (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d))))).map truthOf)
  simp only [Outcomes.Rel, hf₁, hf₂, hf₁', evalPerLeftRow_anti_pure, evalBagFilter_pure]
  exact (both_pure_reassoc (eval M ρ l) (eval M ρ s) (eval M ρ r) _ _ _ _ fun bl bs br =>
    filter_left_inner_bags bl br
      (fun x => ∀ z ∈ bs, f₁ (Row.append x z) ≠ some true)
      (fun xy => f₂ xy = some true)
      (fun xy => ∀ z ∈ bs, f₁ (Row.append (Row.split xy).1 z) ≠ some true)
      (fun x y => by simp only [Row.split_append])).symm

/-- Pulling a `SEMI` join out of the right input of an inner join is `Equiv`
when both conditions are semantically error-free, deterministic, and terminating. -/
theorem semi_pull_join_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b d : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (s : Plan D Γ d)
    (c₁ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc₁_ef : Expr.ErrorFree C c₁) (hc₂_ef : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner l (.join .semi r s c₁) c₂)
      (.join .semi (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))) := by
  intro M hM ρ
  obtain ⟨f₁, hf₁⟩ := exists_pure_truthOf M hM ρ c₁ hc₁_ef hc₁_det hc₁_term
  obtain ⟨f₂, hf₂⟩ := exists_pure_truthOf M hM ρ c₂ hc₂_ef hc₂_det hc₂_term
  have hf₁' : ∀ (xy : Row D (a ++ b)) (z : Row D d),
      (evalE M (.row (Row.append xy z) ρ)
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))).map truthOf =
      Outcomes.pure (f₁ (Row.append (Row.split xy).2 z)) := by
    intro xy z
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    have hren := evalE_rename M (RenAgrees.mapHead
      (Col.inrAssoc (a := a) (b := b) (c := d)) ρ
      (fun col => row_get_inrAssoc (Row.split xy).1 (Row.split xy).2 z col)) c₁
    rw [hren, hf₁]
  change Outcomes.Rel .equiv
    (Outcomes.both (eval M ρ l)
      (Outcomes.both (eval M ρ r) (eval M ρ s) fun br bs =>
        evalPerLeftRow .semi br (fun _ => Outcomes.pure bs) fun y z =>
          (evalE M (.row (Row.append y z) ρ) c₁).map truthOf)
      fun bl brs => evalBagFilter ((bl.product brs).map fun xy => Row.append xy.1 xy.2)
        fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
          fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
      (eval M ρ s)
      fun blr bs => evalPerLeftRow .semi blr (fun _ => Outcomes.pure bs) fun xy z =>
        (evalE M (.row (Row.append xy z) ρ)
          (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))).map truthOf)
  simp only [Outcomes.Rel, hf₁, hf₂, hf₁', evalPerLeftRow_semi_pure, evalBagFilter_pure]
  exact (both_pure_assoc_rl (eval M ρ l) (eval M ρ r) (eval M ρ s) _ _ _ _ fun bl br bs =>
    filter_right_inner_bags bl br
      (fun y => ∃ z ∈ bs, f₁ (Row.append y z) = some true)
      (fun xy => f₂ xy = some true)
      (fun xy => ∃ z ∈ bs, f₁ (Row.append (Row.split xy).2 z) = some true)
      (fun x y => by simp only [Row.split_append])).symm

/-- Pulling an `ANTI` join out of the right input of an inner join is `Equiv`
when both conditions are semantically error-free, deterministic, and terminating. -/
theorem anti_pull_join_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {a b d : Schema D} (l : Plan D Γ a) (r : Plan D Γ b) (s : Plan D Γ d)
    (c₁ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (hc₁_ef : Expr.ErrorFree C c₁) (hc₂_ef : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner l (.join .anti r s c₁) c₂)
      (.join .anti (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))) := by
  intro M hM ρ
  obtain ⟨f₁, hf₁⟩ := exists_pure_truthOf M hM ρ c₁ hc₁_ef hc₁_det hc₁_term
  obtain ⟨f₂, hf₂⟩ := exists_pure_truthOf M hM ρ c₂ hc₂_ef hc₂_det hc₂_term
  have hf₁' : ∀ (xy : Row D (a ++ b)) (z : Row D d),
      (evalE M (.row (Row.append xy z) ρ)
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))).map truthOf =
      Outcomes.pure (f₁ (Row.append (Row.split xy).2 z)) := by
    intro xy z
    have hsp : Row.append (Row.split xy).1 (Row.split xy).2 = xy := Row.append_split xy
    conv_lhs => rw [← hsp]
    have hren := evalE_rename M (RenAgrees.mapHead
      (Col.inrAssoc (a := a) (b := b) (c := d)) ρ
      (fun col => row_get_inrAssoc (Row.split xy).1 (Row.split xy).2 z col)) c₁
    rw [hren, hf₁]
  change Outcomes.Rel .equiv
    (Outcomes.both (eval M ρ l)
      (Outcomes.both (eval M ρ r) (eval M ρ s) fun br bs =>
        evalPerLeftRow .anti br (fun _ => Outcomes.pure bs) fun y z =>
          (evalE M (.row (Row.append y z) ρ) c₁).map truthOf)
      fun bl brs => evalBagFilter ((bl.product brs).map fun xy => Row.append xy.1 xy.2)
        fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
    (Outcomes.both
      (Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
          fun xy => (evalE M (.row xy ρ) c₂).map truthOf)
      (eval M ρ s)
      fun blr bs => evalPerLeftRow .anti blr (fun _ => Outcomes.pure bs) fun xy z =>
        (evalE M (.row (Row.append xy z) ρ)
          (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d))))).map truthOf)
  simp only [Outcomes.Rel, hf₁, hf₂, hf₁', evalPerLeftRow_anti_pure, evalBagFilter_pure]
  exact (both_pure_assoc_rl (eval M ρ l) (eval M ρ r) (eval M ρ s) _ _ _ _ fun bl br bs =>
    filter_right_inner_bags bl br
      (fun y => ∀ z ∈ bs, f₁ (Row.append y z) ≠ some true)
      (fun xy => f₂ xy = some true)
      (fun xy => ∀ z ∈ bs, f₁ (Row.append (Row.split xy).2 z) ≠ some true)
      (fun x y => by simp only [Row.split_append])).symm

/-- Soundness of `semiAntiPullJoinLeft`. -/
theorem semiAntiPullJoinLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : semiAntiPullJoinLeft p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c₂ =>
    cases k with
    | inner =>
      cases l with
      | join k₁ l₀ s₀ c₁ =>
        cases k₁ with
        | semi =>
          simp only [semiAntiPullJoinLeft] at h
          obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true] at hcond
          exact semi_pull_join_left l₀ s₀ r c₁ c₂
            (Expr.errorFree_sound hcond.1.1.1) (Expr.errorFree_sound hcond.1.1.2)
            (Expr.deterministic_sound hcond.1.2) (Expr.deterministic_sound hcond.2)
            (Expr.terminates_sound (c₁.errorFree_terminates hcond.1.1.1))
            (Expr.terminates_sound (c₂.errorFree_terminates hcond.1.1.2))
        | anti =>
          simp only [semiAntiPullJoinLeft] at h
          obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true] at hcond
          exact anti_pull_join_left l₀ s₀ r c₁ c₂
            (Expr.errorFree_sound hcond.1.1.1) (Expr.errorFree_sound hcond.1.1.2)
            (Expr.deterministic_sound hcond.1.2) (Expr.deterministic_sound hcond.2)
            (Expr.terminates_sound (c₁.errorFree_terminates hcond.1.1.1))
            (Expr.terminates_sound (c₂.errorFree_terminates hcond.1.1.2))
        | _ => simp only [semiAntiPullJoinLeft, reduceCtorEq] at h
      | _ => simp only [semiAntiPullJoinLeft, reduceCtorEq] at h
    | _ => simp only [semiAntiPullJoinLeft, reduceCtorEq] at h
  | _ => simp only [semiAntiPullJoinLeft, reduceCtorEq] at h

/-- Soundness of `semiAntiPullJoinRight`. -/
theorem semiAntiPullJoinRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : semiAntiPullJoinRight p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | join k l r c₂ =>
    cases k with
    | inner =>
      cases r with
      | join k₁ r₀ s₀ c₁ =>
        cases k₁ with
        | semi =>
          simp only [semiAntiPullJoinRight] at h
          obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true] at hcond
          exact semi_pull_join_right l r₀ s₀ c₁ c₂
            (Expr.errorFree_sound hcond.1.1.1) (Expr.errorFree_sound hcond.1.1.2)
            (Expr.deterministic_sound hcond.1.2) (Expr.deterministic_sound hcond.2)
            (Expr.terminates_sound (c₁.errorFree_terminates hcond.1.1.1))
            (Expr.terminates_sound (c₂.errorFree_terminates hcond.1.1.2))
        | anti =>
          simp only [semiAntiPullJoinRight] at h
          obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true] at hcond
          exact anti_pull_join_right l r₀ s₀ c₁ c₂
            (Expr.errorFree_sound hcond.1.1.1) (Expr.errorFree_sound hcond.1.1.2)
            (Expr.deterministic_sound hcond.1.2) (Expr.deterministic_sound hcond.2)
            (Expr.terminates_sound (c₁.errorFree_terminates hcond.1.1.1))
            (Expr.terminates_sound (c₂.errorFree_terminates hcond.1.1.2))
        | _ => simp only [semiAntiPullJoinRight, reduceCtorEq] at h
      | _ => simp only [semiAntiPullJoinRight, reduceCtorEq] at h
    | _ => simp only [semiAntiPullJoinRight, reduceCtorEq] at h
  | _ => simp only [semiAntiPullJoinRight, reduceCtorEq] at h

/-- Concrete non-vacuity example for `semi_pull_join_left`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true) :
    let l : Table D := ⟨"l", [t]⟩
    let s : Table D := ⟨"s", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let c₁ : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    let c₂ : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.join .inner (.join .semi (.scan l) (.scan s) c₁) (.scan r) c₂)
      (.join .semi (.join .inner (.scan l) (.scan r) c₂) (.scan s)
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := [t]) (b := [t]) (d := [t]))))) := by
  intro l s r c₁ c₂
  exact semi_pull_join_left (.scan l) (.scan s) (.scan r) c₁ c₂
    (Expr.errorFree_sound (by simp [c₁, Expr.errorFree, heq]))
    (Expr.errorFree_sound (by simp [c₂, Expr.errorFree, heq]))
    (Expr.deterministic_sound (by simp [c₁, Expr.deterministic]))
    (Expr.deterministic_sound (by simp [c₂, Expr.deterministic]))
    (Expr.terminates_sound (by simp [c₁, Expr.terminates]))
    (Expr.terminates_sound (by simp [c₂, Expr.terminates]))

/-- Concrete non-vacuity example for `semi_pull_join_right`. -/
example [LawfulDialect D] {t : D.Ty} (heq : D.eqIsKeyEq t = true) :
    let l : Table D := ⟨"l", [t]⟩
    let r : Table D := ⟨"r", [t]⟩
    let s : Table D := ⟨"s", [t]⟩
    let c₁ : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    let c₂ : Expr D (.row ([t] ++ [t]) :: []) D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    Equiv []
      (.join .inner (.scan l) (.join .semi (.scan r) (.scan s) c₁) c₂)
      (.join .semi (.join .inner (.scan l) (.scan r) c₂) (.scan s)
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := [t]) (b := [t]) (c := [t]))))) := by
  intro l r s c₁ c₂
  exact semi_pull_join_right (.scan l) (.scan r) (.scan s) c₁ c₂
    (Expr.errorFree_sound (by simp [c₁, Expr.errorFree, heq]))
    (Expr.errorFree_sound (by simp [c₂, Expr.errorFree, heq]))
    (Expr.deterministic_sound (by simp [c₁, Expr.deterministic]))
    (Expr.deterministic_sound (by simp [c₂, Expr.deterministic]))
    (Expr.terminates_sound (by simp [c₁, Expr.terminates]))
    (Expr.terminates_sound (by simp [c₂, Expr.terminates]))

end Sqlemma
