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

/-- Extract the left half `a` of a row over `a ++ b`. -/
private def rowTakeLeft : {a b : Schema D} → Row D (a ++ b) → Row D a
  | [], _, _ => .nil
  | _ :: _, _, .cons x xs => .cons x (rowTakeLeft xs)

private theorem rowTakeLeft_append : {a b : Schema D} → (x : Row D a) → (y : Row D b) →
    rowTakeLeft (Row.append x y) = x
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons _ xs, y => congrArg (HList.cons _) (rowTakeLeft_append xs y)

/-- Extract the right half `b` of a row over `a ++ b`. -/
private def rowTakeRight : {a b : Schema D} → Row D (a ++ b) → Row D b
  | [], _, y => y
  | _ :: _, _, .cons _ xs => rowTakeRight xs

private theorem rowTakeRight_append : {a b : Schema D} → (x : Row D a) → (y : Row D b) →
    rowTakeRight (Row.append x y) = y
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons _ xs, y => rowTakeRight_append xs y

private theorem row_append_takeLeft_takeRight : {a b : Schema D} → (r : Row D (a ++ b)) →
    Row.append (rowTakeLeft r) (rowTakeRight r) = r
  | [], _, _ => rfl
  | _ :: _, _, .cons _ xs => congrArg (HList.cons _) (row_append_takeLeft_takeRight xs)

private theorem row_append_inj {a b : Schema D} {x₁ x₂ : Row D a} {y₁ y₂ : Row D b}
    (h : Row.append x₁ y₁ = Row.append x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by rw [← rowTakeLeft_append x₁ y₁, h, rowTakeLeft_append],
   by rw [← rowTakeRight_append x₁ y₁, h, rowTakeRight_append]⟩

private theorem row_select_append {s ks₁ ks₂ : Schema D} (r : Row D s)
    (cs₁ : Cols s ks₁) (cs₂ : Cols s ks₂) :
    r.select (cs₁.append cs₂) = Row.append (r.select cs₁) (r.select cs₂) := by
  induction cs₁ with
  | nil => rfl
  | cons c cs₁ ih => simp only [Cols.append, Row.select, Row.append, HList.append, ih]

private theorem row_key_append {s₁ s₂ : Schema D} (r₁ : Row D s₁) (r₂ : Row D s₂) :
    Row.key (Row.append r₁ r₂) = HList.append (Row.key r₁) (Row.key r₂) := by
  induction r₁ with
  | nil => rfl
  | cons x xs ih => simp only [Row.append, Row.key, HList.append, ih]

private theorem evalE_eq_head_key_eq_core [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} {t : D.Ty} (ht : D.eqIsKeyEq t = true)
    (ca : Col a t) (cb : Col b t) (x : Row D a) (y : Row D b)
    (h : .ok (some true) ∈
      (evalE M (.row (Row.append x y) ρ) (.eq (.var (.here (Col.inl ca))) (.var (.here (Col.inr cb))))).map truthOf) :
    (x.get ca).map (D.gkey t) = (y.get cb).map (D.gkey t) := by
  simp only [evalE, Valuation.lookup, Row.get_append_inl, Row.get_append_inr,
    Outcomes.both_pure_left, Outcomes.bind_pure] at h
  cases hx : x.get ca with
  | none =>
    rw [hx] at h; dsimp only at h; rw [Outcomes.map_pure] at h; cases Outcomes.ok_mem_pure.mp h
  | some vx =>
    rw [hx] at h
    cases hy : y.get cb with
    | none =>
      rw [hy] at h; dsimp only at h; rw [Outcomes.map_pure] at h; cases Outcomes.ok_mem_pure.mp h
    | some vy =>
      rw [hy] at h; dsimp only at h
      rw [LawfulDialect.eqIsKeyEq_spec t ht vx vy] at h
      simp only [Except.map, Outcomes.ofExcept] at h
      change _ ∈ Outcomes.map truthOf (Outcomes.pure _) at h
      rw [Outcomes.map_pure, truthOf_ofTruth] at h
      have hk := Outcomes.ok_mem_pure.mp h
      simp only [Option.some.injEq] at hk
      simp only [Option.map_some, of_decide_eq_true hk.symm]

private theorem evalE_eq_comm_sym_local [LawfulDialect D] (M : Model D) {Γ : Ctx D}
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

private theorem kleeneAnd_eq_some_true_local {a b : Option Bool} (h : some true = kleeneAnd a b) :
    a = some true ∧ b = some true := by
  cases a with
  | none => cases b with | none => cases h | some bb => cases bb <;> cases h
  | some ba =>
    cases ba with
    | false => cases b with | none => cases h | some bb => cases bb <;> cases h
    | true => cases b with | none => cases h | some bb => cases bb with | false => cases h | true => exact ⟨rfl, rfl⟩

private theorem evalE_and_map_truthOf_local [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (a b : Expr D Γ D.boolTy) :
    (evalE M ρ (.and a b)).map truthOf =
      Outcomes.both ((evalE M ρ a).map truthOf) ((evalE M ρ b).map truthOf)
        fun x y => Outcomes.pure (kleeneAnd x y) := by
  simp only [evalE, Outcomes.map_both, Outcomes.map_pure, truthOf_ofTruth,
    Outcomes.both_map_left, Outcomes.both_map_right]

private theorem expr_asVar?_eq_local {Γ : Ctx D} {t : D.Ty} {e : Expr D Γ t} {v : Var Γ t}
    (h : e.asVar? = some v) : e = .var v := by
  cases e with
  | var v' => simp only [Expr.asVar?, Option.some.injEq] at h; subst h; rfl
  | _ => cases h

private theorem splitHeadJoinVar_eq_inl_local {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    {v : Var (.row (a ++ b) :: Γ) t} {ca : Col a t}
    (h : splitHeadJoinVar v = some (.inl ca)) : v = .here (Col.inl ca) := by
  cases v with
  | here c =>
    simp only [splitHeadJoinVar, Option.some.injEq] at h
    exact congrArg Var.here (Col.eq_inl_of_split c h).symm
  | there _ => cases h

private theorem splitHeadJoinVar_eq_inr_local {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    {v : Var (.row (a ++ b) :: Γ) t} {cb : Col b t}
    (h : splitHeadJoinVar v = some (.inr cb)) : v = .here (Col.inr cb) := by
  cases v with
  | here c =>
    simp only [splitHeadJoinVar, Option.some.injEq] at h
    exact congrArg Var.here (Col.eq_inr_of_split c h).symm
  | there _ => cases h

/-- If a join condition `c` evaluates to `TRUE` on both `(x, y₁)` and `(x, y₂)`,
then `y₁` and `y₂` agree on every right column collected by `extractEquiRightCols c`. -/
theorem extractEquiRightCols_spec [LawfulDialect D] (M : Model D) {Γ : Ctx D}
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
    rw [evalE_and_map_truthOf_local] at h₁ h₂
    obtain ⟨v₁a, v₁b, hv₁a, hv₁b, hka₁⟩ := Outcomes.ok_mem_both.mp h₁
    obtain ⟨v₂a, v₂b, hv₂a, hv₂b, hka₂⟩ := Outcomes.ok_mem_both.mp h₂
    have h₁t := kleeneAnd_eq_some_true_local (Outcomes.ok_mem_pure.mp hka₁)
    have h₂t := kleeneAnd_eq_some_true_local (Outcomes.ok_mem_pure.mp hka₂)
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
    | false => simp only [ht, Bool.false_eq_true, ↓reduceIte] at hr; subst hr; rfl
    | true =>
      simp only [ht, ↓reduceIte] at hr
      cases he₁ : e₁.asVar? with
      | none => simp only [he₁] at hr; subst hr; rfl
      | some v₁ =>
        cases he₂ : e₂.asVar? with
        | none => simp only [he₁, he₂] at hr; subst hr; rfl
        | some v₂ =>
          simp only [he₁, he₂] at hr
          have h1eq := expr_asVar?_eq_local he₁
          have h2eq := expr_asVar?_eq_local he₂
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
                  simp only [hs₁, hs₂] at hr; subst hr
                  have hv₁ := splitHeadJoinVar_eq_inl_local hs₁
                  have hv₂ := splitHeadJoinVar_eq_inr_local hs₂
                  subst hv₁; subst hv₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact (evalE_eq_head_key_eq_core M ρ ht ca cb x y₁ h₁).symm.trans
                    (evalE_eq_head_key_eq_core M ρ ht ca cb x y₂ h₂)
            | inr cb =>
              cases hs₂ : splitHeadJoinVar v₂ with
              | none => simp only [hs₁, hs₂] at hr; subst hr; rfl
              | some s₂ =>
                cases s₂ with
                | inl ca =>
                  simp only [hs₁, hs₂] at hr; subst hr
                  have hv₁ := splitHeadJoinVar_eq_inr_local hs₁
                  have hv₂ := splitHeadJoinVar_eq_inl_local hs₂
                  subst hv₁; subst hv₂
                  rw [evalE_eq_comm_sym_local M ρ ht] at h₁ h₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact (evalE_eq_head_key_eq_core M ρ ht ca cb x y₁ h₁).symm.trans
                    (evalE_eq_head_key_eq_core M ρ ht ca cb x y₂ h₂)
                | inr _ => simp only [hs₁, hs₂] at hr; subst hr; rfl
  | var _ | lit _ | call _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _ | isNull _ | notDistinct _ _
  | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
    simp only [extractEquiRightColsAux]; rfl

/-- Symmetric to `extractEquiRightCols_spec`: if a join condition `c` evaluates
to `TRUE` on both `(x₁, y)` and `(x₂, y)`, then `x₁` and `x₂` agree on every
left column collected by `extractEquiLeftCols c`. -/
theorem extractEquiLeftCols_spec [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (x₁ x₂ : Row D a) (y : Row D b) :
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) →
    .ok (some true) ∈ (evalE M (.row (Row.append x₁ y) ρ) c).map truthOf →
    .ok (some true) ∈ (evalE M (.row (Row.append x₂ y) ρ) c).map truthOf →
    Row.key (x₁.select (extractEquiLeftCols c).2) =
      Row.key (x₂.select (extractEquiLeftCols c).2) := by
  intro c h₁ h₂
  unfold extractEquiLeftCols
  cases c with
  | and c₁ c₂ =>
    rw [evalE_and_map_truthOf_local] at h₁ h₂
    obtain ⟨v₁a, v₁b, hv₁a, hv₁b, hka₁⟩ := Outcomes.ok_mem_both.mp h₁
    obtain ⟨v₂a, v₂b, hv₂a, hv₂b, hka₂⟩ := Outcomes.ok_mem_both.mp h₂
    have h₁t := kleeneAnd_eq_some_true_local (Outcomes.ok_mem_pure.mp hka₁)
    have h₂t := kleeneAnd_eq_some_true_local (Outcomes.ok_mem_pure.mp hka₂)
    rw [h₁t.1] at hv₁a; rw [h₁t.2] at hv₁b
    rw [h₂t.1] at hv₂a; rw [h₂t.2] at hv₂b
    have ih₁ := extractEquiLeftCols_spec M ρ x₁ x₂ y c₁ hv₁a hv₂a
    have ih₂ := extractEquiLeftCols_spec M ρ x₁ x₂ y c₂ hv₁b hv₂b
    unfold extractEquiLeftCols at ih₁ ih₂
    simp only [extractEquiRightColsAux, row_select_append, row_key_append, ih₁, ih₂]
  | eq e₁ e₂ =>
    rename_i t
    generalize hr : extractEquiRightColsAux (fun v => (splitHeadJoinVar v).map swapSum) (e₁.eq e₂) = res
    simp only [extractEquiRightColsAux] at hr
    cases ht : D.eqIsKeyEq t with
    | false => simp only [ht, Bool.false_eq_true, ↓reduceIte] at hr; subst hr; rfl
    | true =>
      simp only [ht, ↓reduceIte] at hr
      cases he₁ : e₁.asVar? with
      | none => simp only [he₁] at hr; subst hr; rfl
      | some v₁ =>
        cases he₂ : e₂.asVar? with
        | none => simp only [he₁, he₂] at hr; subst hr; rfl
        | some v₂ =>
          simp only [he₁, he₂] at hr
          have h1eq := expr_asVar?_eq_local he₁
          have h2eq := expr_asVar?_eq_local he₂
          subst h1eq; subst h2eq
          cases hs₁ : splitHeadJoinVar v₁ with
          | none => simp only [hs₁, Option.map_none] at hr; subst hr; rfl
          | some s₁ =>
            cases s₁ with
            | inl ca =>
              cases hs₂ : splitHeadJoinVar v₂ with
              | none => simp only [hs₁, hs₂, Option.map_some, Option.map_none, swapSum] at hr; subst hr; rfl
              | some s₂ =>
                cases s₂ with
                | inl _ => simp only [hs₁, hs₂, Option.map_some, swapSum] at hr; subst hr; rfl
                | inr cb =>
                  simp only [hs₁, hs₂, Option.map_some, swapSum] at hr; subst hr
                  have hv₁ := splitHeadJoinVar_eq_inl_local hs₁
                  have hv₂ := splitHeadJoinVar_eq_inr_local hs₂
                  subst hv₁; subst hv₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact (evalE_eq_head_key_eq_core M ρ ht ca cb x₁ y h₁).trans
                    (evalE_eq_head_key_eq_core M ρ ht ca cb x₂ y h₂).symm
            | inr cb =>
              cases hs₂ : splitHeadJoinVar v₂ with
              | none => simp only [hs₁, hs₂, Option.map_some, Option.map_none, swapSum] at hr; subst hr; rfl
              | some s₂ =>
                cases s₂ with
                | inl ca =>
                  simp only [hs₁, hs₂, Option.map_some, swapSum] at hr; subst hr
                  have hv₁ := splitHeadJoinVar_eq_inr_local hs₁
                  have hv₂ := splitHeadJoinVar_eq_inl_local hs₂
                  subst hv₁; subst hv₂
                  rw [evalE_eq_comm_sym_local M ρ ht] at h₁ h₂
                  simp only [Row.select, Row.key, HList.cons.injEq, and_true]
                  exact (evalE_eq_head_key_eq_core M ρ ht ca cb x₁ y h₁).trans
                    (evalE_eq_head_key_eq_core M ρ ht ca cb x₂ y h₂).symm
                | inr _ => simp only [hs₁, hs₂, Option.map_some, swapSum] at hr; subst hr; rfl
  | var _ | lit _ | call _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _ | isNull _ | notDistinct _ _
  | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
    simp only [extractEquiRightColsAux]; rfl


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

/-- If `b.map rowTakeLeft = bl` and `bl` is `Nodup` on `cols.filterLeft`, then
`b` is `Nodup` on `cols`. -/
private theorem nodup_select_of_map_rowTakeLeft {a b' ks : Schema D} (cols : Cols (a ++ b') ks)
    {b : Bag D (a ++ b')} {bl : Bag D a} (hmap : b.map rowTakeLeft = bl)
    (hl : (bl.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup) :
    (b.map fun r => Row.key (r.select cols)).Nodup := by
  have hfl : (b.map fun r => Row.key ((rowTakeLeft r).select cols.filterLeft.2)).Nodup := by
    rw [show (b.map fun r => Row.key ((rowTakeLeft r).select cols.filterLeft.2)) =
        (b.map rowTakeLeft).map fun x => Row.key (x.select cols.filterLeft.2) by
      rw [Multiset.map_map]; rfl, hmap]
    exact hl
  refine multiset_nodup_map_of_imp hfl fun r₁ _ r₂ _ hkey => ?_
  rw [← row_append_takeLeft_takeRight r₁, ← row_append_takeLeft_takeRight r₂] at hkey
  exact Row.key_select_filterLeft cols hkey

/-- If every `k.joinRows x ms = .ok out` maps via `proj` to `[x]`, then every
`perLeftRow` outcome maps via `proj` to `{x}`. -/
private theorem map_proj_of_ok_mem_perLeftRow_oneRow {a b : Schema D}
    (k : DepKind) (proj : Row D (k.toJoin.out D a b) → Row D a)
    (hone : ∀ (x : Row D a) (ms : List (Row D b × Option Bool)) (out : List (Row D (k.toJoin.out D a b))),
      k.joinRows x ms = .ok out → out.map proj = [x])
    {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {x : Row D a} {bag : Bag D (k.toJoin.out D a b)}
    (h : .ok bag ∈ perLeftRow k right p x) :
    bag.map proj = {x} := by
  simp only [perLeftRow] at h
  obtain ⟨br, _, ys, _, hbind⟩ := Outcomes.ok_mem_bind.mp h
  obtain ⟨ms, _, hok⟩ := Outcomes.ok_mem_bind.mp hbind
  cases hres : k.joinRows x ms with
  | error e => rw [hres] at hok; cases hok
  | ok out =>
    rw [hres] at hok
    have hbag : bag = (out : Bag D _) := Outcomes.ok_mem_pure.mp hok
    rw [hbag, Multiset.map_coe, hone x ms out hres]
    rfl

private theorem map_proj_of_ok_mem_evalPerLeftRow_oneRow {a b : Schema D}
    (k : DepKind) (proj : Row D (k.toJoin.out D a b) → Row D a)
    (hone : ∀ (x : Row D a) (ms : List (Row D b × Option Bool)) (out : List (Row D (k.toJoin.out D a b))),
      k.joinRows x ms = .ok out → out.map proj = [x])
    {bl : Bag D a} {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {out : Bag D (k.toJoin.out D a b)}
    (h : .ok out ∈ evalPerLeftRow k bl right p) :
    out.map proj = bl := by
  rw [evalPerLeftRow_eq] at h
  obtain ⟨bs, hbs, rfl⟩ := Outcomes.ok_mem_map.mp h
  induction bl using Quotient.inductionOn generalizing bs with
  | _ xs =>
    change .ok bs ∈ evalBagMap (xs : Bag D a) _ at hbs
    rw [evalBagMap_ofList] at hbs
    obtain ⟨l, hl, rfl⟩ := Outcomes.ok_mem_map.mp hbs
    have hlist : ∀ {xs : List (Row D a)} {l : List (Bag D (k.toJoin.out D a b))},
        .ok l ∈ evalListMap xs (perLeftRow k right p) →
        ((l : Multiset _).join).map proj = (xs : Bag D a) := by
      intro xs
      induction xs with
      | nil =>
        intro l hl; cases Outcomes.ok_mem_pure.mp hl; rfl
      | cons x rest ih =>
        intro l hl
        obtain ⟨b₁, bs₁, hb₁, hbs₁, hcons⟩ := Outcomes.ok_mem_both.mp hl
        cases Outcomes.ok_mem_pure.mp hcons
        have h1 := map_proj_of_ok_mem_perLeftRow_oneRow k proj hone hb₁
        change ((b₁ ::ₘ (bs₁ : Multiset _)).join).map proj = x ::ₘ (rest : Bag D a)
        rw [Multiset.join_cons, Multiset.map_add, h1, ih hbs₁]
        rfl
    exact hlist hl

private theorem nodup_evalPerLeftRow_mark {a b ks : Schema D} (cols : Cols (a ++ [D.boolTy]) ks)
    {bl : Bag D a} {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {out : Bag D (a ++ [D.boolTy])}
    (h : .ok out ∈ evalPerLeftRow .mark bl right p)
    (hl : (bl.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup :=
  nodup_select_of_map_rowTakeLeft cols
    (map_proj_of_ok_mem_evalPerLeftRow_oneRow .mark rowTakeLeft
      (fun x ms _ hok => by
        cases Except.ok.inj hok
        simp only [List.map_cons, List.map_nil, rowTakeLeft_append]) h) hl

private theorem nodup_evalPerLeftRow_mark2 {a b ks : Schema D} (cols : Cols (a ++ [D.boolTy]) ks)
    {bl : Bag D a} {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {out : Bag D (a ++ [D.boolTy])}
    (h : .ok out ∈ evalPerLeftRow .mark2 bl right p)
    (hl : (bl.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup :=
  nodup_select_of_map_rowTakeLeft cols
    (map_proj_of_ok_mem_evalPerLeftRow_oneRow .mark2 rowTakeLeft
      (fun x ms _ hok => by
        cases Except.ok.inj hok
        simp only [List.map_cons, List.map_nil, rowTakeLeft_append]) h) hl

private theorem nodup_evalPerLeftRow_single {a b ks : Schema D} (cols : Cols (a ++ b) ks)
    {bl : Bag D a} {right : Row D a → Outcomes (Bag D b)}
    {p : Row D a → Row D b → Outcomes (Option Bool)} {out : Bag D (a ++ b)}
    (h : .ok out ∈ evalPerLeftRow .single bl right p)
    (hl : (bl.map fun x => Row.key (x.select cols.filterLeft.2)).Nodup) :
    (out.map fun r => Row.key (r.select cols)).Nodup :=
  nodup_select_of_map_rowTakeLeft cols
    (map_proj_of_ok_mem_evalPerLeftRow_oneRow .single rowTakeLeft
      (fun x ms out hok => by
        simp only [DepKind.joinRows] at hok
        generalize ms.filter (·.2 == some true) = matched at hok
        cases matched with
        | nil =>
          cases Except.ok.inj hok
          simp only [List.map_cons, List.map_nil, rowTakeLeft_append]
        | cons m rest =>
          cases rest with
          | nil =>
            cases Except.ok.inj hok
            simp only [List.map_cons, List.map_nil, rowTakeLeft_append]
          | cons _ _ => cases hok) h) hl

/-- If a `LEFT JOIN` matches at most one right row per left row, its output maps
via `rowTakeLeft` to `ls`, so left-key uniqueness carries over to `cols`. -/
private theorem map_rowTakeLeft_outerJoinRows_left {a b : Schema D}
    {rs : List (Row D b)} :
    ∀ {ls : List (Row D a)} {grid : List (List Bool)},
      grid.length = ls.length →
      (∀ row ∈ grid, row.length = rs.length ∧ row.count true ≤ 1) →
      ((outerJoinRows false ls rs grid : Bag D (a ++ b)).map rowTakeLeft) = (ls : Bag D a)
  | [], [], _, _ => by
    simp only [outerJoinRows, Bool.false_eq_true, ↓reduceIte, List.zip_nil_left,
      List.flatMap_nil, List.filterMap_nil, List.append_nil, Multiset.coe_nil, Multiset.map_zero]
  | x :: xs, row :: grid, hlen, hrows => by
    have hlen' : grid.length = xs.length := Nat.succ.inj hlen
    have hrow := hrows row (List.mem_cons_self ..)
    have ih := map_rowTakeLeft_outerJoinRows_left hlen' (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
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
      rw [hout_x, hout_xs]; ac_rfl
    have hcnt : ∀ (rs' : List (Row D b)) (r' : List Bool),
        r'.length = rs'.length →
        ((rs'.zip r').filterMap fun (y, m) => if m then some (Row.append x y) else none).map rowTakeLeft =
          List.replicate (r'.count true) x := by
      intro rs'
      induction rs' with
      | nil =>
        intro r' hl'
        cases r' with
        | nil => rfl
        | cons _ _ => cases hl'
      | cons y ys ihy =>
        intro r' hl'
        cases r' with
        | nil => cases hl'
        | cons m ms =>
          simp only [List.zip_cons_cons, List.filterMap_cons, List.count_cons, beq_iff_eq]
          cases m with
          | true =>
            simp only [↓reduceIte, List.map_cons, rowTakeLeft_append, List.replicate_succ]
            rw [ihy ms (Nat.succ.inj hl')]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ihy ms (Nat.succ.inj hl')
    have hxSingle : ((xMatches : Bag D (a ++ b)) +
        (if row.any id then 0 else {Row.append x (Row.nulls b)})).map rowTakeLeft = {x} := by
      have hxm : (xMatches : Bag D (a ++ b)).map rowTakeLeft = (List.replicate (row.count true) x : Bag D a) := by
        rw [Multiset.map_coe, hcnt rs row hrow.1]
      rw [Multiset.map_add, hxm]
      cases hany : row.any id with
      | true =>
        have hpos : 0 < row.count true := by
          obtain ⟨m, hm, hmt⟩ := List.any_eq_true.mp hany
          simp only [id_eq] at hmt; subst hmt
          exact List.count_pos_iff.mpr hm
        have heq1 : row.count true = 1 := by have := hrow.2; omega
        rw [heq1]
        simp only [↓reduceIte, Multiset.map_zero, add_zero, List.replicate_one]; rfl
      | false =>
        have heq0 : row.count true = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have : row.any id = true := List.any_eq_true.mpr ⟨true, hmem, rfl⟩
          rw [this] at hany; cases hany
        rw [heq0]
        simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_zero, Multiset.coe_nil, zero_add,
          Multiset.map_singleton, rowTakeLeft_append]
    rw [hsplit, Multiset.map_add, hxSingle, ih]
    rfl

private theorem grid_row_len_and_count_le_one [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    {rs : List (Row D b)}
    (hr : ((rs : Bag D b).map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup)
    {x : Row D a} {row : List Bool}
    (hrow : .ok row ∈ evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (· == some true)) :
    row.length = rs.length ∧ row.count true ≤ 1 := by
  have hlen : row.length = rs.length := length_of_ok_mem_evalListMap hrow
  refine ⟨hlen, ?_⟩
  have hndRs : (rs.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup :=
    Multiset.coe_nodup.mp hr
  have haux : ∀ {rs' : List (Row D b)} {row' : List Bool},
      (rs'.map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup →
      .ok row' ∈ evalListMap rs' (fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (· == some true)) →
      row'.count true ≤ 1 := by
    intro rs'
    induction rs' with
    | nil =>
      intro row' _ h'; cases Outcomes.ok_mem_pure.mp h'; exact Nat.zero_le _
    | cons y ys ih =>
      intro row' hnd' h'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      obtain ⟨m, ms, hm, hms, hcons⟩ := Outcomes.ok_mem_both.mp h'
      cases Outcomes.ok_mem_pure.mp hcons
      cases m with
      | false =>
        simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hnd'.2 hms
      | true =>
        have htrue : .ok (some true) ∈ (evalE M (.row (Row.append x y) ρ) c).map truthOf := by
          obtain ⟨v, hv, hveq⟩ := Outcomes.ok_mem_map.mp hm
          have hvs : v = some true := beq_iff_eq.mp hveq.symm
          rwa [hvs] at hv
        have hzero : ms.count true = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          have hfind : ∀ {ys' : List (Row D b)} {ms' : List Bool},
              .ok ms' ∈ evalListMap ys' (fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (· == some true)) →
              true ∈ ms' →
              ∃ y' ∈ ys', .ok (some true) ∈ (evalE M (.row (Row.append x y') ρ) c).map truthOf := by
            intro ys'
            induction ys' with
            | nil => intro ms' hms' htm; cases Outcomes.ok_mem_pure.mp hms'; cases htm
            | cons z zs ihz =>
              intro ms' hms' htm
              obtain ⟨m', ms'', hm', hms'', hcons'⟩ := Outcomes.ok_mem_both.mp hms'
              cases Outcomes.ok_mem_pure.mp hcons'
              rcases List.mem_cons.mp htm with rfl | hrest
              · obtain ⟨v', hv', hveq'⟩ := Outcomes.ok_mem_map.mp hm'
                have hvs' : v' = some true := beq_iff_eq.mp hveq'.symm
                exact ⟨z, List.mem_cons_self .., hvs' ▸ hv'⟩
              · obtain ⟨y', hy', hty'⟩ := ihz hms'' hrest
                exact ⟨y', List.mem_cons_of_mem _ hy', hty'⟩
          obtain ⟨y', hy', hty'⟩ := hfind hms hmem
          have hk := extractEquiRightCols_spec M ρ x y y' c htrue hty'
          exact hnd'.1 (List.mem_map.mpr ⟨y', hy', hk.symm⟩)
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hzero]
        omega
  exact haux hndRs hrow

private theorem grid_all_rows_len_and_count [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {a b : Schema D} (c : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    {rs : List (Row D b)}
    (hr : ((rs : Bag D b).map fun y => Row.key (y.select (extractEquiRightCols c).2)).Nodup) :
    ∀ {ls : List (Row D a)} {grid : List (List Bool)},
      .ok grid ∈ evalListMap ls (fun x =>
        evalListMap rs fun y => ((evalE M (.row (Row.append x y) ρ) c).map truthOf).map (· == some true)) →
      ∀ row ∈ grid, row.length = rs.length ∧ row.count true ≤ 1
  | [], grid, hgrid => by cases Outcomes.ok_mem_pure.mp hgrid; intro _ hm; cases hm
  | x :: xs, grid, hgrid => by
    obtain ⟨row, rest, hrow, hrest, hcons⟩ := Outcomes.ok_mem_both.mp hgrid
    cases Outcomes.ok_mem_pure.mp hcons
    intro r hr_mem
    rcases List.mem_cons.mp hr_mem with rfl | hmem
    · exact grid_row_len_and_count_le_one M ρ c hr hrow
    · exact grid_all_rows_len_and_count M ρ c hr hrest r hmem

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
  | _, _, .join .inner l r c, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, hflt⟩ := Outcomes.ok_mem_both.mp hb
    rcases h with ⟨hl, hr | hreq⟩ | ⟨hr, hleq⟩
    · have hprod := nodup_product_append cols
        (Plan.uniqueKeys_sound hl M hM ρ bl hbl)
        (Plan.uniqueKeys_sound hr M hM ρ br hbr)
      exact Multiset.nodup_of_le (Multiset.map_le_map (le_of_ok_mem_evalBagFilter hflt)) hprod
    · have hblNd := Plan.uniqueKeys_sound hl M hM ρ bl hbl
      have hbrNd := Plan.uniqueKeys_sound hreq M hM ρ br hbr
      have hprodNd : ((bl ×ˢ br).map fun p => Row.append p.1 p.2).Nodup :=
        Multiset.Nodup.map (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq => by
          obtain ⟨rfl, rfl⟩ := row_append_inj heq; rfl)
          (Multiset.Nodup.product (Multiset.Nodup.of_map _ hblNd) (Multiset.Nodup.of_map _ hbrNd))
      have hbNd : (b.map id).Nodup := by
        rw [Multiset.map_id]
        exact Multiset.nodup_of_le (le_of_ok_mem_evalBagFilter hflt) hprodNd
      refine multiset_nodup_map_of_imp hbNd fun r₁ hr₁ r₂ hr₂ hkey => ?_
      obtain ⟨hm₁, hc₁⟩ := mem_of_ok_mem_evalBagFilter hflt r₁ hr₁
      obtain ⟨hm₂, hc₂⟩ := mem_of_ok_mem_evalBagFilter hflt r₂ hr₂
      obtain ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩ := Multiset.mem_map.mp hm₁
      obtain ⟨⟨x₂, y₂⟩, hxy₂, rfl⟩ := Multiset.mem_map.mp hm₂
      obtain ⟨hx₁, hy₁⟩ := Multiset.mem_product.mp hxy₁
      obtain ⟨hx₂, hy₂⟩ := Multiset.mem_product.mp hxy₂
      have hxEq : x₁ = x₂ := eq_of_nodup_map hblNd hx₁ hx₂ (Row.key_select_filterLeft cols hkey)
      subst hxEq
      have hyEq : y₁ = y₂ := eq_of_nodup_map hbrNd hy₁ hy₂ (extractEquiRightCols_spec M ρ x₁ y₁ y₂ c hc₁ hc₂)
      subst hyEq
      rfl
    · have hbrNd := Plan.uniqueKeys_sound hr M hM ρ br hbr
      have hblNd := Plan.uniqueKeys_sound hleq M hM ρ bl hbl
      have hprodNd : ((bl ×ˢ br).map fun p => Row.append p.1 p.2).Nodup :=
        Multiset.Nodup.map (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq => by
          obtain ⟨rfl, rfl⟩ := row_append_inj heq; rfl)
          (Multiset.Nodup.product (Multiset.Nodup.of_map _ hblNd) (Multiset.Nodup.of_map _ hbrNd))
      have hbNd : (b.map id).Nodup := by
        rw [Multiset.map_id]
        exact Multiset.nodup_of_le (le_of_ok_mem_evalBagFilter hflt) hprodNd
      refine multiset_nodup_map_of_imp hbNd fun r₁ hr₁ r₂ hr₂ hkey => ?_
      obtain ⟨hm₁, hc₁⟩ := mem_of_ok_mem_evalBagFilter hflt r₁ hr₁
      obtain ⟨hm₂, hc₂⟩ := mem_of_ok_mem_evalBagFilter hflt r₂ hr₂
      obtain ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩ := Multiset.mem_map.mp hm₁
      obtain ⟨⟨x₂, y₂⟩, hxy₂, rfl⟩ := Multiset.mem_map.mp hm₂
      obtain ⟨hx₁, hy₁⟩ := Multiset.mem_product.mp hxy₁
      obtain ⟨hx₂, hy₂⟩ := Multiset.mem_product.mp hxy₂
      have hyEq : y₁ = y₂ := eq_of_nodup_map hbrNd hy₁ hy₂ (Row.key_select_filterRight cols hkey)
      subst hyEq
      have hxEq : x₁ = x₂ := eq_of_nodup_map hblNd hx₁ hx₂ (extractEquiLeftCols_spec M ρ x₁ x₂ y₁ c hc₁ hc₂)
      subst hxEq
      rfl
  | _, _, .join .left l r c, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨bl, br, hbl, hbr, ls, rs, hls, hrs, hmap⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨grid, hgrid, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    have hlen := length_of_ok_mem_evalListMap hgrid
    have hl := Plan.uniqueKeys_sound h.1 M hM ρ bl hbl
    rcases h.2 with hr | hreq
    · have hr' := Plan.uniqueKeys_sound hr M hM ρ br hbr
      rw [← hls] at hl
      rw [← hrs] at hr'
      exact nodup_outerJoinRows_left cols hr' hlen hl
    · have hreq' := Plan.uniqueKeys_sound hreq M hM ρ br hbr
      rw [← hrs] at hreq'
      have hrows := grid_all_rows_len_and_count M ρ c hreq' hgrid
      have htl := map_rowTakeLeft_outerJoinRows_left hlen hrows
      rw [hls] at htl
      exact nodup_select_of_map_rowTakeLeft cols htl hl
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
  | _, _, .join .mark l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact nodup_evalPerLeftRow_mark cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .join .mark2 l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact nodup_evalPerLeftRow_mark2 cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .join .single l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    exact nodup_evalPerLeftRow_single cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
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
  | _, _, .depJoin .mark l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact nodup_evalPerLeftRow_mark cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .mark2 l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact nodup_evalPerLeftRow_mark2 cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .single l _ _, cols, h => fun M hM ρ b hb => by
    simp only [Plan.uniqueKeys] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact nodup_evalPerLeftRow_single cols hb (Plan.uniqueKeys_sound h M hM ρ bl hbl)
  | _, _, .depJoin .inner _ _ _, _, h | _, _, .depJoin .left _ _ _, _, h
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

/-- Soundness of `Plan.funcDepColCore`. -/
private theorem Plan.funcDepColCore_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} :
    {s ls : Schema D} → {t : D.Ty} → {p : Plan D Γ s} → {lhs : Cols s ls} → {col : Col s t} →
    p.funcDepColCore C lhs col = true →
    ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
      ∀ r₁ ∈ b, ∀ r₂ ∈ b,
        Row.key (r₁.select lhs) = Row.key (r₂.select lhs) →
        (r₁.get col).map (D.gkey t) = (r₂.get col).map (D.gkey t)
  | _, _, _, .scan _, _, _, h | _, _, _, .values _, _, _, h
  | _, _, _, .setOp .union _ _ _, _, _, h | _, _, _, .join .full _ _ _, _, _, h
  | _, _, _, .aggregate _ _ _, _, _, h | _, _, _, .join .mark _ _ _, _, _, h
  | _, _, _, .join .mark2 _ _ _, _, _, h | _, _, _, .join .single _ _ _, _, _, h
  | _, _, _, .depJoin .inner _ _ _, _, _, h | _, _, _, .depJoin .left _ _ _, _, _, h
  | _, _, _, .depJoin .mark _ _ _, _, _, h | _, _, _, .depJoin .mark2 _ _ _, _, _, h
  | _, _, _, .depJoin .single _ _ _, _, _, h | _, _, _, .relRef _, _, _, h
  | _, _, _, .opaquePlan _ _, _, _, h => by cases h
  | _, _, _, .join .semi l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_semi hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .join .anti l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_anti hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .join .antiNA l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, _, hbl, _, hjoin⟩ := Outcomes.ok_mem_both.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_antiNA hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .semi l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_semi hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .anti l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_anti hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .depJoin .antiNA l _ _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, hbl, hjoin⟩ := Outcomes.ok_mem_bind.mp hb
    have hle := le_of_ok_mem_evalPerLeftRow_antiNA hjoin
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .letRel _ body, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨_, _, xs, _, hbody'⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.funcDepColCore_sound h M hM (.rel xs ρ) b hbody' r₁ hr₁ r₂ hr₂ hkey
  | _, _, _, .letRec _ _ _ body, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨_, _, xs, _, hbody'⟩ := Outcomes.ok_mem_bind.mp hb
    exact Plan.funcDepColCore_sound h M hM (.rel xs ρ) b hbody' r₁ hr₁ r₂ hr₂ hkey
  | _, _, _, .filter p' _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨b₀, hb₀, hflt⟩ := Outcomes.ok_mem_bind.mp hb
    have hle := le_of_ok_mem_evalBagFilter hflt
    exact Plan.funcDepColCore_sound h M hM ρ b₀ hb₀
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .distinct p', _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    exact Plan.funcDepColCore_sound h M hM ρ b₀ hb₀ r₁ (hrep.1 r₁ hr₁) r₂ (hrep.1 r₂ hr₂) hkey
  | _, _, _, .limit p' _ fetch offset, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨b₀, hb₀, xs, hxs, _, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    have hle : (sliceRows offset fetch xs : Bag D _) ≤ b₀ := hxs ▸ sliceRows_le offset fetch xs
    exact Plan.funcDepColCore_sound h M hM ρ b₀ hb₀
      r₁ (Multiset.mem_of_le hle hr₁) r₂ (Multiset.mem_of_le hle hr₂) hkey
  | _, _, _, .setOp .except _ l _, _, _, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, _, hbl, _, out, hrep, hout⟩ := Outcomes.ok_mem_both.mp hb
    cases hout
    exact Plan.funcDepColCore_sound h M hM ρ bl hbl
      r₁ (Multiset.mem_of_le hrep.1 hr₁) r₂ (Multiset.mem_of_le hrep.1 hr₂) hkey
  | _, _, _, .setOp .intersect all l r, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore, Bool.or_eq_true] at h
    rcases h with hl | hr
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
      have hcol := Plan.funcDepColCore_sound hl M hM ρ bl hbl x₁ hx₁ x₂ hx₂ hsel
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
      have hcol := Plan.funcDepColCore_sound hr M hM ρ br hbr x₁ hx₁ x₂ hx₂ hsel
      rw [← Row.get_map_gkey_eq hkx₁ col, hcol, Row.get_map_gkey_eq hkx₂ col]
  | _, _, _, .project p' es, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨b₀, hb₀, hmap⟩ := Outcomes.ok_mem_bind.mp hb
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
      rw [hget] at h
      cases v with
      | here orig =>
        cases hext : Exprs.extractCols es lhs with
        | none => rw [hext] at h; cases h
        | some origLhs =>
          simp only [hext, Bool.or_eq_true] at h
          have hs₁ := select_of_extractCols M ρ hrow₁ lhs hext
          have hs₂ := select_of_extractCols M ρ hrow₂ lhs hext
          rw [hs₁, hs₂] at hkey
          have hev₁ := evalEs_get M (.row x₁ ρ) es col hrow₁
          have hev₂ := evalEs_get M (.row x₂ ρ) es col hrow₂
          rw [hget] at hev₁ hev₂
          have h1 : r₁.get col = x₁.get orig := Outcomes.ok_mem_pure.mp hev₁
          have h2 : r₂.get col = x₂.get orig := Outcomes.ok_mem_pure.mp hev₂
          rw [h1, h2]
          rcases h with hcont | hrec
          · exact Row.get_map_gkey_eq_of_contains hcont hkey
          · exact Plan.funcDepColCore_sound hrec M hM ρ b₀ hb₀ x₁ hx₁ x₂ hx₂ hkey
      | there _ => cases h
    | call _ _ | and _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _
      | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
      rw [hget] at h; cases h
  | _, _, _, .join .inner l r _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, br, hbl, hbr, hflt⟩ := Outcomes.ok_mem_both.mp hb
    have hm₁ := (mem_of_ok_mem_evalBagFilter hflt r₁ hr₁).1
    have hm₂ := (mem_of_ok_mem_evalBagFilter hflt r₂ hr₂).1
    obtain ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩ := Multiset.mem_map.mp hm₁
    obtain ⟨⟨x₂, y₂⟩, hxy₂, rfl⟩ := Multiset.mem_map.mp hm₂
    obtain ⟨hx₁, hy₁⟩ := Multiset.mem_product.mp hxy₁
    obtain ⟨hx₂, hy₂⟩ := Multiset.mem_product.mp hxy₂
    cases hs : col.split with
    | inl ca =>
      simp only [hs, Bool.or_eq_true] at h
      rw [← Col.eq_inl_of_split col hs, Row.get_append_inl, Row.get_append_inl]
      rcases h with huniq | hrec
      · have heq := eq_of_nodup_map (Plan.uniqueKeys_sound huniq M hM ρ bl hbl) hx₁ hx₂
          (Row.key_select_filterLeft lhs hkey)
        rw [heq]
      · exact Plan.funcDepColCore_sound hrec M hM ρ bl hbl x₁ hx₁ x₂ hx₂
          (Row.key_select_filterLeft lhs hkey)
    | inr cb =>
      simp only [hs, Bool.or_eq_true] at h
      rw [← Col.eq_inr_of_split col hs, Row.get_append_inr, Row.get_append_inr]
      rcases h with huniq | hrec
      · have heq := eq_of_nodup_map (Plan.uniqueKeys_sound huniq M hM ρ br hbr) hy₁ hy₂
          (Row.key_select_filterRight lhs hkey)
        rw [heq]
      · exact Plan.funcDepColCore_sound hrec M hM ρ br hbr y₁ hy₁ y₂ hy₂
          (Row.key_select_filterRight lhs hkey)
  | _, _, _, .join .left l _ _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    obtain ⟨bl, _, hbl, _, ls, _, hls, _, hmap⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨_, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    cases hs : col.split with
    | inr _ => rw [hs] at h; cases h
    | inl ca =>
      simp only [hs, Bool.or_eq_true] at h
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
      rcases h with huniq | hrec
      · have heq := eq_of_nodup_map (Plan.uniqueKeys_sound huniq M hM ρ bl hbl) hx₁bl hx₂bl
          (Row.key_select_filterLeft lhs hkey)
        rw [heq]
      · exact Plan.funcDepColCore_sound hrec M hM ρ bl hbl x₁ hx₁bl x₂ hx₂bl
          (Row.key_select_filterLeft lhs hkey)
  | _, _, _, .window p' _, lhs, col, h => fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
    simp only [Plan.funcDepColCore] at h
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hrest⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨xs, hxs, hmap⟩ := hrest
    obtain ⟨wrows, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    cases hs : col.split with
    | inr _ => rw [hs] at h; cases h
    | inl ca =>
      rw [hs] at h
      have hm₁ : r₁ ∈ List.zipWith Row.append xs wrows := Multiset.mem_coe.mp hr₁
      have hm₂ : r₂ ∈ List.zipWith Row.append xs wrows := Multiset.mem_coe.mp hr₂
      rw [List.mem_iff_getElem] at hm₁ hm₂
      obtain ⟨i₁, hi₁, hreq₁⟩ := hm₁
      obtain ⟨i₂, hi₂, hreq₂⟩ := hm₂
      simp only [List.length_zipWith, List.getElem_zipWith] at hi₁ hreq₁ hi₂ hreq₂
      rw [← hreq₁, ← hreq₂] at hkey ⊢
      rw [← Col.eq_inl_of_split col hs, Row.get_append_inl, Row.get_append_inl]
      exact Plan.funcDepColCore_sound h M hM ρ b₀ hb₀
        xs[i₁] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem (Nat.lt_of_lt_of_le hi₁ (Nat.min_le_left _ _))))
        xs[i₂] (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem (Nat.lt_of_lt_of_le hi₂ (Nat.min_le_left _ _))))
        (Row.key_select_filterLeft lhs hkey)

/-- Soundness of `Plan.funcDepCol`: if `p.funcDepCol C lhs col = true`, then any two rows
of `p` agreeing on `lhs` by grouping-key equality agree on `col` by grouping-key equality. -/
theorem Plan.funcDepCol_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ls : Schema D} {t : D.Ty} {p : Plan D Γ s} {lhs : Cols s ls} {col : Col s t}
    (h : p.funcDepCol C lhs col = true) :
    ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
      ∀ r₁ ∈ b, ∀ r₂ ∈ b,
        Row.key (r₁.select lhs) = Row.key (r₂.select lhs) →
        (r₁.get col).map (D.gkey t) = (r₂.get col).map (D.gkey t) := fun M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey => by
  simp only [Plan.funcDepCol, Bool.or_eq_true] at h
  rcases h with hbase | hcore
  · exact funcDepCol_of_contains_or_unique (Bool.or_eq_true _ _ |>.mpr hbase) M hM ρ b hb hr₁ hr₂ hkey
  · exact Plan.funcDepColCore_sound hcore M hM ρ b hb r₁ hr₁ r₂ hr₂ hkey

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
