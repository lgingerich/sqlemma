module

public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Static
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.OuterJoin
public import Sqlemma.Core.Truth

/-!
# Soundness of `notNull` and `nullRejects`

The `NULL` analyses of `Analyses/Static.lean` imply the semantic properties of
`Analyses/Property.lean` (`SPEC.md` §7):

* `evalE_notNull`, for a single valuation with known non-`NULL` variables, and
  `Expr.notNull_sound`, for `Expr.NotNull`;
* `Expr.nullRejects_sound`, for `Expr.NullRejects`;
* `Plan.notNull_sound`, for `Plan.NotNull`.

Both expression analyses read `Expr.truthSet`, an abstract interpretation of the
truth values an expression may take; its soundness (`evalE_truthSet`) is proved
once here and serves both.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Truth sets

`Expr.truthSet` is sound when every truth value an expression can take is one
its truth set admits (`TruthSet.Has`). The statement has to make sense at every
type, because `ite`, `coalesce`, `var`, `lit` and `call` are not Boolean in
general, while a truth value exists at `D.boolTy` only. So it is stated for an
arbitrary reading `τ` of the values of every type as Booleans that is
`D.toBool` at `D.boolTy`: at a Boolean expression this is its truth value, and
at any other it only separates `NULL` from non-`NULL`, which is all a truth set
claims there. -/

/-- Truth set `a` admits the truth value `v`. -/
private def TruthSet.Has (a : TruthSet) : Option Bool → Prop
  | none => a.mayNull = true
  | some true => a.mayTrue = true
  | some false => a.mayFalse = true

private theorem TruthSet.has_any (v : Option Bool) : TruthSet.any.Has v := by
  rcases v with _ | _ | _ <;> rfl

private theorem TruthSet.has_notNull (b : Bool) : TruthSet.notNull.Has (some b) := by
  cases b <;> rfl

private theorem TruthSet.eq_none_of_has {a : TruthSet} {v : Option Bool} (ha : a.Has v)
    (hn : a.mayNotNull = false) : v = none := by
  rcases v with _ | _ | _ <;> simp_all [TruthSet.Has, TruthSet.mayNotNull]

private theorem TruthSet.has_not {a : TruthSet} {x : Option Bool} (ha : a.Has x) :
    a.not.Has (x.map (!·)) := by
  rcases x with _ | _ | _ <;> simpa [TruthSet.Has, TruthSet.not] using ha

private theorem TruthSet.has_and {a b : TruthSet} {x y : Option Bool} (ha : a.Has x)
    (hb : b.Has y) : (a.and b).Has (kleeneAnd x y) := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    simp_all [TruthSet.Has, TruthSet.and, kleeneAnd]

private theorem TruthSet.has_or {a b : TruthSet} {x y : Option Bool} (ha : a.Has x)
    (hb : b.Has y) : (a.or b).Has (kleeneOr x y) := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    simp_all [TruthSet.Has, TruthSet.or, kleeneOr]

private theorem TruthSet.has_ite_then {c a b : TruthSet} {v : Option Bool}
    (hc : c.Has (some true)) (ha : a.Has v) : (TruthSet.ite c a b).Has v := by
  rcases v with _ | _ | _ <;> simp_all [TruthSet.Has, TruthSet.ite]

private theorem TruthSet.has_ite_else {c a b : TruthSet} {w v : Option Bool} (hc : c.Has w)
    (hw : w ≠ some true) (hb : b.Has v) : (TruthSet.ite c a b).Has v := by
  rcases w with _ | _ | _ <;> rcases v with _ | _ | _ <;> simp_all [TruthSet.Has, TruthSet.ite]

private theorem TruthSet.has_coalesce_some {a b : TruthSet} {u : Bool} (ha : a.Has (some u)) :
    (a.coalesce b).Has (some u) := by
  cases u <;> simp_all [TruthSet.Has, TruthSet.coalesce]

private theorem TruthSet.has_coalesce_none {a b : TruthSet} {v : Option Bool} (ha : a.Has none)
    (hb : b.Has v) : (a.coalesce b).Has v := by
  rcases v with _ | _ | _ <;> simp_all [TruthSet.Has, TruthSet.coalesce]

private theorem TruthSet.has_isNull {a : TruthSet} {v : Option Bool} (ha : a.Has v) :
    a.isNull.Has (some v.isNone) := by
  rcases v with _ | _ | _ <;> simp_all [TruthSet.Has, TruthSet.isNull, TruthSet.mayNotNull]

private theorem TruthSet.has_eq_null {total : Bool} {a b : TruthSet}
    (h : a.Has none ∨ b.Has none) : (TruthSet.eq total a b).Has none := by
  rcases h with h | h <;> simp_all [TruthSet.Has, TruthSet.eq]

private theorem TruthSet.has_eq_some {total : Bool} {a b : TruthSet} {u w : Bool}
    {z : Option Bool} (ha : a.Has (some u)) (hb : b.Has (some w))
    (hz : total = true → z ≠ none) : (TruthSet.eq total a b).Has z := by
  cases u <;> cases w <;> rcases z with _ | _ | _ <;> cases total <;>
    simp_all [TruthSet.Has, TruthSet.eq, TruthSet.mayNotNull]

/-- A reading of the values of every type as Booleans that is `D.toBool` at
`D.boolTy`. The cast is confined to this witness: no statement mentions it. -/
private theorem exists_truthReading (D : Dialect) :
    ∃ τ : (u : D.Ty) → D.Val u → Bool,
      ∀ x : Option (D.Val D.boolTy), x.map (τ D.boolTy) = truthOf x :=
  ⟨fun u v => if h : u = D.boolTy then D.toBool (h ▸ v) else false, fun x => by
    cases x with
    | none => rfl
    | some v => simp only [Option.map_some, truthOf, ↓reduceDIte]⟩

mutual

/-- Every value an expression can take is admitted by its truth set, given a
valuation whose variables are admitted by what is `known` about them. -/
private theorem evalE_truthSet [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ : Valuation D Γ}
    {known : {t : D.Ty} → Var Γ t → TruthSet} {τ : (u : D.Ty) → D.Val u → Bool}
    (hτ : ∀ x : Option (D.Val D.boolTy), x.map (τ D.boolTy) = truthOf x)
    (hρ : ∀ {t : D.Ty} (v : Var Γ t), (known v).Has ((ρ.lookup v).map (τ t))) :
    {t : D.Ty} → (e : Expr D Γ t) → (x : Option (D.Val t)) → .ok x ∈ evalE M ρ e →
      (e.truthSet known).Has (x.map (τ t))
  | _, .var v, x, hx => by
    cases Outcomes.ok_mem_pure.mp hx
    exact hρ v
  | _, .lit c, x, hx => by
    cases Outcomes.ok_mem_pure.mp hx
    cases c with
    | none => rfl
    | some _ => exact TruthSet.has_notNull _
  | _, .call f es, x, hx => by
    obtain ⟨xs, hxs, hfx⟩ := Outcomes.ok_mem_bind.mp hx
    simp only [Expr.truthSet]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hnull := evalEs_anyNull M hτ hρ es xs hxs h.2
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff,
        LawfulDialect.opStrict_spec f h.1 M.env xs hnull, Outcome.ofExcept, Outcome.ok.injEq] at hfx
      subst hfx
      rfl
    · exact TruthSet.has_any _
  | _, .and a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := Outcomes.ok_mem_both.mp hx
    cases Outcomes.ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    rw [hτ] at iha ihb ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_and iha ihb
  | _, .or a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := Outcomes.ok_mem_both.mp hx
    cases Outcomes.ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    rw [hτ] at iha ihb ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_or iha ihb
  | _, .not a, x, hx => by
    obtain ⟨xa, ha, hx⟩ := Outcomes.ok_mem_bind.mp hx
    cases Outcomes.ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    rw [hτ] at iha ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_not iha
  | _, .ite c a b, x, hx => by
    obtain ⟨xc, hc, hx⟩ := Outcomes.ok_mem_bind.mp hx
    have ihc := evalE_truthSet M hτ hρ c xc hc
    rw [hτ] at ihc
    by_cases hxc : truthOf xc = some true
    · simp only [hxc, ↓reduceIte] at hx
      exact TruthSet.has_ite_then (hxc ▸ ihc) (evalE_truthSet M hτ hρ a x hx)
    · simp only [hxc, ↓reduceIte] at hx
      exact TruthSet.has_ite_else ihc hxc (evalE_truthSet M hτ hρ b x hx)
  | _, .coalesce a b, x, hx => by
    obtain ⟨xa, ha, hx⟩ := Outcomes.ok_mem_bind.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    cases xa with
    | some v =>
      cases Outcomes.ok_mem_pure.mp hx
      exact TruthSet.has_coalesce_some iha
    | none => exact TruthSet.has_coalesce_none iha (evalE_truthSet M hτ hρ b x hx)
  | _, .isNull a, x, hx => by
    obtain ⟨xa, ha, hx⟩ := Outcomes.ok_mem_bind.mp hx
    cases Outcomes.ok_mem_pure.mp hx
    have iha := TruthSet.has_isNull (evalE_truthSet M hτ hρ a xa ha)
    rw [Option.isNone_map] at iha
    rw [hτ]
    exact (truthOf_ofTruth (D := D) (some xa.isNone)).symm ▸ iha
  | _, .eq (t := t) a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := Outcomes.ok_mem_both.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    cases xa with
    | none =>
      cases Outcomes.ok_mem_pure.mp hx
      exact TruthSet.has_eq_null (Or.inl iha)
    | some va =>
      cases xb with
      | none =>
        cases Outcomes.ok_mem_pure.mp hx
        exact TruthSet.has_eq_null (Or.inr ihb)
      | some vb =>
        simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at hx
        cases hz : D.evalEq t va vb with
        | error _ => rw [hz] at hx; cases hx
        | ok z =>
          rw [hz] at hx
          simp only [Except.map, Outcome.ofExcept, Outcome.ok.injEq] at hx
          cases hx
          rw [hτ, truthOf_ofTruth]
          refine TruthSet.has_eq_some iha ihb fun htotal hnone => ?_
          rw [LawfulDialect.eqIsKeyEq_spec t htotal va vb, hnone] at hz
          cases hz
  | _, .notDistinct a b, x, hx => by
    obtain ⟨xa, xb, _, _, hx⟩ := Outcomes.ok_mem_both.mp hx
    cases Outcomes.ok_mem_pure.mp hx
    exact TruthSet.has_notNull _
  | _, .scalar _ _, _, _ => TruthSet.has_any _
  | _, .quant _ _ _, _, _ => TruthSet.has_any _
  | _, .opaqueOp op es, x, hx => by
    obtain ⟨xs, hxs, hfx⟩ := Outcomes.ok_mem_bind.mp hx
    simp only [Expr.truthSet]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hnull := evalEs_anyNull M hτ hρ es xs hxs h.2
      rw [M.interpOp_strict op xs h.1 hnull] at hfx
      cases Outcomes.ok_mem_pure.mp hfx
      rfl
    · exact TruthSet.has_any _

/-- If `es.anyNull` holds, every row `es` can evaluate to has a `NULL`. -/
private theorem evalEs_anyNull [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ : Valuation D Γ}
    {known : {t : D.Ty} → Var Γ t → TruthSet} {τ : (u : D.Ty) → D.Val u → Bool}
    (hτ : ∀ x : Option (D.Val D.boolTy), x.map (τ D.boolTy) = truthOf x)
    (hρ : ∀ {t : D.Ty} (v : Var Γ t), (known v).Has ((ρ.lookup v).map (τ t))) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (xs : Row D ts) → .ok xs ∈ evalEs M ρ es →
      es.anyNull known = true → Row.hasNull xs = true
  | _, .nil, _, _, h => by cases h
  | _, .cons e es, xs, hxs, h => by
    obtain ⟨x, xs', hx, hxs', hc⟩ := Outcomes.ok_mem_both.mp hxs
    cases Outcomes.ok_mem_pure.mp hc
    simp only [Exprs.anyNull, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases x with
    | none => rfl
    | some _ =>
      rcases h with h | h
      · cases TruthSet.eq_none_of_has (evalE_truthSet M hτ hρ e _ hx) h
      · exact evalEs_anyNull M hτ hρ es xs' hxs' h

end

/-! ## Soundness of `notNull` and `nullRejects` on expressions -/

/-- Under a valuation whose `nonNull` variables are not `NULL`, a statically
non-`NULL` expression never evaluates to `NULL`. -/
theorem evalE_notNull [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ : Valuation D Γ}
    {nonNull : {t : D.Ty} → Var Γ t → Bool}
    (hρ : ∀ {t : D.Ty} (v : Var Γ t), nonNull v = true → ρ.lookup v ≠ none)
    {t : D.Ty} {e : Expr D Γ t} (h : e.notNull nonNull = true) : .ok none ∉ evalE M ρ e := by
  obtain ⟨τ, hτ⟩ := exists_truthReading D
  intro hmem
  have hnull : (e.truthSet fun v => if nonNull v then .notNull else .any).mayNull = true :=
    evalE_truthSet M hτ (fun v => by
      split
      · rename_i hv
        cases hlook : ρ.lookup v with
        | none => exact absurd hlook (hρ v hv)
        | some _ => exact TruthSet.has_notNull _
      · exact TruthSet.has_any _) e none hmem
  simp only [Expr.notNull, hnull, Bool.not_true, Bool.false_eq_true] at h

/-- Soundness of `Expr.notNull`: an expression statically shown non-`NULL` with
no variable assumptions satisfies `Expr.NotNull C e` under any constraints `C`
(`SPEC.md` §7).

This is the check the M1 rules use, so they never see a column as non-`NULL`.
The upgrade path is a plan-level rule that feeds the input's `Plan.notNullCols`
to `Expr.notNull` and uses `evalE_isNull_eq_false` per valuation. -/
theorem Expr.notNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e : Expr D Γ t} (h : e.notNull (fun _ => false) = true) : Expr.NotNull C e :=
  fun M _ _ => evalE_notNull M (fun _ hv => absurd hv Bool.false_ne_true) h

/-- If `e.nullRejects i = true`, then `e` is not `TRUE` on a row whose column
`i` is `NULL`. -/
theorem evalE_nullRejects [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} {t : D.Ty} {e : Expr D (.row s :: Γ) D.boolTy} {i : Col s t}
    (h : e.nullRejects i = true) {r : Row D s} (hr : r.get i = none)
    {x : Option (D.Val D.boolTy)} (hx : .ok x ∈ evalE M (.row r ρ) e) : truthOf x ≠ some true := by
  obtain ⟨τ, hτ⟩ := exists_truthReading D
  intro htrue
  have hhas := evalE_truthSet M hτ (known := TruthSet.whenNull i) (fun v => by
    cases v with
    | here c =>
      simp only [TruthSet.whenNull, Valuation.lookup]
      split
      · rename_i hs
        rw [Row.get_eq_none_of_sameAs r c i hs hr]
        rfl
      · exact TruthSet.has_any _
    | there _ => exact TruthSet.has_any _) e x hx
  rw [hτ, htrue] at hhas
  have hmay : (e.truthSet (TruthSet.whenNull i)).mayTrue = true := hhas
  simp only [Expr.nullRejects, hmay, Bool.not_true, Bool.false_eq_true] at h

/-- Soundness of `Expr.nullRejects`: a predicate that statically rejects a
`NULL` in column `i` satisfies `Expr.NullRejects C e i` under any constraints
`C` (`SPEC.md` §7). -/
theorem Expr.nullRejects_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {t : D.Ty} {e : Expr D (.row s :: Γ) D.boolTy} {i : Col s t}
    (h : e.nullRejects i = true) : Expr.NullRejects C e i :=
  fun M _ ρ _ hr _ hx => evalE_nullRejects M ρ h hr hx

/-! ## Soundness of `notNull` on plans -/

/-- A column is in `ColSet.ofFn s f` exactly when `f` holds of it. -/
theorem ColSet.contains_ofFn : (s : Schema D) → (f : {t : D.Ty} → Col s t → Bool) →
    {t : D.Ty} → (i : Col s t) → (ColSet.ofFn s f).contains i = f i
  | _ :: _, _, _, .here => rfl
  | _ :: s, f, _, .there c => contains_ofFn s (fun c => f (.there c)) c

/-- A row an expression list evaluates to holds, at each column, a value of the
expression at that column. -/
theorem evalEs_get (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → {t : D.Ty} → (es : Exprs D Γ ts) → (i : Col ts t) → {xs : Row D ts} →
      .ok xs ∈ evalEs M ρ es → .ok (xs.get i) ∈ evalE M ρ (es.get i)
  | _, _, .cons _ _, .here, _, h => by
    obtain ⟨x, xs', hx, _, h⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp h
    exact hx
  | _, _, .cons _ es, .there c, _, h => by
    obtain ⟨x, xs', _, hxs', h⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp h
    exact evalEs_get M ρ es c hxs'

/-- If every column selected by `cols` in row `r` is non-`NULL` and `cols` contains `i`,
then `r.get i ≠ none`. -/
private theorem Row.get_ne_none_of_allNotNull_contains {s : Schema D} (r : Row D s) :
    {ks : Schema D} → (cols : Cols s ks) → {t : D.Ty} → (i : Col s t) →
    Row.allNotNull (r.select cols) = true → cols.contains i = true → r.get i ≠ none
  | _, .nil, _, _, _, hc => by cases hc
  | _, .cons c cs, _, i, hall, hc => by
    simp only [Row.select, Row.allNotNull, Bool.and_eq_true] at hall
    simp only [Cols.contains, Bool.or_eq_true] at hc
    rcases hc with hsame | hrest
    · intro hnull
      have hty := Col.ty_eq_of_sameAs c i hsame
      subst hty
      have heq := Col.eq_of_sameAs c i hsame
      subst heq
      rw [hnull] at hall
      cases hall.1
    · exact Row.get_ne_none_of_allNotNull_contains r cs i hall.2 hrest

/-- Soundness of `Constraint.tableColNotNull`: under `M ⊨ C`, any column marked
non-`NULL` by `C` is non-`NULL` in every row of table `t`. -/
theorem tableColNotNull_sound {C : List (Constraint D)} {M : Model D} (hM : M ⊨ C)
    (t : Table D) {ty : D.Ty} (i : Col t.schema ty)
    (h : Constraint.tableColNotNull C t i = true) :
    ∀ r ∈ (M.db.rows t : Bag D t.schema), r.get i ≠ none := by
  intro r hr
  simp only [Constraint.tableColNotNull, List.any_eq_true] at h
  obtain ⟨c, hc, hmatch⟩ := h
  have hholds := hM c hc
  cases c with
  | notNull t' col =>
    simp only at hmatch
    split at hmatch
    · rename_i heq
      subst heq
      have hty := Col.ty_eq_of_sameAs col i hmatch
      subst hty
      have hcol := Col.eq_of_sameAs col i hmatch
      subst hcol
      exact hholds r hr
    · cases hmatch
  | primaryKey t' cols =>
    simp only at hmatch
    split at hmatch
    · rename_i heq
      subst heq
      exact Row.get_ne_none_of_allNotNull_contains r cols i (hholds.1 r hr) hmatch
    · cases hmatch
  | unique _ _ _ => cases hmatch
  | foreignKey _ _ _ _ => cases hmatch

private theorem Row.get_ne_none_of_key_eq : {s : Schema D} → {x y : Row D s} →
    Row.key x = Row.key y → ∀ {t : D.Ty} (i : Col s t), x.get i ≠ none → y.get i ≠ none
  | _ :: _, .cons vx _, .cons vy _, h, _, .here, hx => by
    have hval := (HList.cons.inj h).1
    intro hnull
    change vy = none at hnull
    rw [hnull] at hval
    cases vx with
    | none => exact hx rfl
    | some _ => cases hval
  | _ :: _, .cons _ xs, .cons _ ys, h, _, .there i, hx =>
    Row.get_ne_none_of_key_eq (HList.cons.inj h).2 i hx

/-- A row `x ++ y` is non-`NULL` at a column that is non-`NULL` in its part. -/
private theorem Row.get_append_ne_none {a b : Schema D} {x : Row D a} {y : Row D b} {t : D.Ty}
    (i : Col (a ++ b) t) (hl : ∀ ca, i.split = .inl ca → x.get ca ≠ none)
    (hr : ∀ cb, i.split = .inr cb → y.get cb ≠ none) : (Row.append x y).get i ≠ none := by
  cases hs : i.split with
  | inl ca => rw [← Col.eq_inl_of_split i hs, Row.get_append_inl]; exact hl ca hs
  | inr cb => rw [← Col.eq_inr_of_split i hs, Row.get_append_inr]; exact hr cb hs

/-- Every row `joinRows` outputs for a left row `x` is non-`NULL` at the columns of
`k.notNullCols nl`, when `x` is at the columns of `nl`. -/
private theorem DepKind.joinRows_notNullCols {a b : Schema D} (nl : ColSet a) (k : DepKind)
    {x : Row D a} (hx : ∀ (t : D.Ty) (c : Col a t), nl.contains c = true → x.get c ≠ none)
    {ms : List (Row D b × Option Bool)} {out : List (Row D (k.toJoin.out D a b))}
    (hj : k.joinRows x ms = .ok out) {r : Row D (k.toJoin.out D a b)} (hr : r ∈ out)
    (t : D.Ty) (i : Col (k.toJoin.out D a b) t) (h : (k.notNullCols (b := b) nl).contains i = true) :
    r.get i ≠ none := by
  -- An output row that extends `x` by `y`: non-`NULL` at the left columns of `nl`,
  -- and at the right columns where `hy` says so.
  have hext : ∀ {b' : Schema D} (y : Row D b') (nr : {t : D.Ty} → Col b' t → Bool),
      (∀ {u : D.Ty} (cb : Col b' u), nr cb = true → y.get cb ≠ none) → ∀ (i : Col (a ++ b') t),
      (ColSet.ofFn (a ++ b') fun i => match i.split with
        | .inl ca => nl.contains ca
        | .inr cb => nr cb).contains i = true →
      (Row.append x y).get i ≠ none := by
    intro b' y nr hy i hi
    rw [ColSet.contains_ofFn] at hi
    refine Row.get_append_ne_none i (fun ca hs => ?_) (fun cb hs => ?_)
    · rw [hs] at hi
      exact hx _ ca hi
    · rw [hs] at hi
      exact hy cb hi
  cases k with
  | inner =>
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ((Except.ok.inj hj).symm ▸ hr)
    exact hext m.1 (fun _ => false) (fun _ hc => nomatch hc) i h
  | left =>
    simp only [DepKind.joinRows] at hj
    split at hj
    · cases List.mem_singleton.mp ((Except.ok.inj hj).symm ▸ hr)
      exact hext _ (fun _ => false) (fun _ hc => nomatch hc) i h
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp ((Except.ok.inj hj).symm ▸ hr)
      exact hext m.1 (fun _ => false) (fun _ hc => nomatch hc) i h
  | single =>
    simp only [DepKind.joinRows] at hj
    split at hj
    · cases List.mem_singleton.mp ((Except.ok.inj hj).symm ▸ hr)
      exact hext _ (fun _ => false) (fun _ hc => nomatch hc) i h
    · cases List.mem_singleton.mp ((Except.ok.inj hj).symm ▸ hr)
      exact hext _ (fun _ => false) (fun _ hc => nomatch hc) i h
    · cases hj
  | mark =>
    cases List.mem_singleton.mp ((Except.ok.inj hj).symm ▸ hr)
    simp only [DepKind.notNullCols, ColSet.contains_ofFn] at h
    refine Row.get_append_ne_none i (fun ca hs => ?_) (fun cb hs => ?_)
    · rw [hs] at h
      exact hx _ ca h
    · rw [hs] at h
      cases h
  | mark2 =>
    cases List.mem_singleton.mp ((Except.ok.inj hj).symm ▸ hr)
    refine Row.get_append_ne_none i (fun ca hs => ?_) (fun cb _ => ?_)
    · simp only [DepKind.notNullCols, ColSet.contains_ofFn, hs] at h
      exact hx _ ca h
    · cases cb with
      | here => exact Option.some_ne_none _
      | there c => nomatch c
  | semi | anti | antiNA =>
    simp only [DepKind.joinRows] at hj
    have hout := (Except.ok.inj hj).symm
    split at hout <;> subst hout
    all_goals first
      | (cases List.mem_singleton.mp hr; exact hx t i h)
      | exact absurd hr List.not_mem_nil

mutual

/-- No row a plan returns is `NULL` at a column of `p.notNullColsWith C` under `M ⊨ C`. -/
theorem eval_notNullColsWith [LawfulDialect D] (C : List (Constraint D)) (M : Model D)
    (hM : M ⊨ C) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → (b : Bag D s) → .ok b ∈ eval M ρ p →
      ∀ r ∈ b, ∀ (t : D.Ty) (i : Col s t), (p.notNullColsWith C).contains i = true → r.get i ≠ none
  | _, .scan tbl, b, hb, r, hr, _, i, h => by
    cases Outcomes.ok_mem_pure.mp hb
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    exact tableColNotNull_sound hM tbl i h r hr
  | _, .values rs, b, hb, r, hr, t, i, h => evalRows_notNullCols M ρ rs b hb r hr t i h
  | _, .filter p e, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, hb⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨hr₀, htrue⟩ := mem_of_ok_mem_evalBagFilter hb r hr
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact eval_notNullColsWith C M hM ρ p b₀ hb₀ r hr₀ t i h
    · obtain ⟨x, hx, hxt⟩ := Outcomes.ok_mem_map.mp htrue
      exact fun hnull => evalE_nullRejects M ρ h hnull hx hxt.symm
  | _, .project p es, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, hb⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨r₀, hr₀, hrow⟩ := exists_of_ok_mem_evalBagMap hb r hr
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    intro hnull
    have hget := evalEs_get M (.row r₀ ρ) es i hrow
    rw [hnull] at hget
    refine evalE_notNull M (fun v hv => ?_) h hget
    cases v with
    | here c => exact eval_notNullColsWith C M hM ρ p b₀ hb₀ r₀ hr₀ _ c hv
    | there _ => cases hv
  | _, .distinct p, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := Outcomes.ok_mem_bind.mp hb
    cases hout
    exact eval_notNullColsWith C M hM ρ p b₀ hb₀ r (hrep.1 r hr) t i h
  | _, .join .inner l r' c, b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, hbr, hb⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨hmem, htrue⟩ := mem_of_ok_mem_evalBagFilter hb r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp hmem
    obtain ⟨hx, hy⟩ := Multiset.mem_product.mp hxy
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hs : i.split with
      | inl ca =>
        rw [hs] at h
        rw [← Col.eq_inl_of_split i hs, Row.get_append_inl]
        exact eval_notNullColsWith C M hM ρ l bl hbl x hx t ca h
      | inr cb =>
        rw [hs] at h
        rw [← Col.eq_inr_of_split i hs, Row.get_append_inr]
        exact eval_notNullColsWith C M hM ρ r' br hbr y hy t cb h
    · obtain ⟨v, hv, hvt⟩ := Outcomes.ok_mem_map.mp htrue
      exact fun hnull => evalE_nullRejects M ρ h hnull hv hvt.symm
  | _, .join .left l _ _, b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨ls, rs, hls, _, hmap⟩ := hb
    obtain ⟨grid, _, hgrid⟩ := Outcomes.ok_mem_map.mp hmap
    subst hgrid
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    cases hs : i.split with
    | inr cb => rw [hs] at h; cases h
    | inl ca =>
      rw [hs] at h
      obtain ⟨x, hx, hrow⟩ := mem_outerJoinRows_left (Multiset.mem_coe.mp hr)
      have hxbl : x ∈ bl := hls ▸ Multiset.mem_coe.mpr hx
      rw [← Col.eq_inl_of_split i hs]
      rcases hrow with ⟨y, _, rfl⟩ | rfl
      · rw [Row.get_append_inl]
        exact eval_notNullColsWith C M hM ρ l bl hbl x hxbl t ca h
      · rw [Row.get_append_inl]
        exact eval_notNullColsWith C M hM ρ l bl hbl x hxbl t ca h
  | _, .join .full _ _ _, _, _, _, _, _, _, h => by
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.false_eq_true] at h
  | _, .join .semi l _ _, b, hb, r, hr, t, i, h | _, .join .anti l _ _, b, hb, r, hr, t, i, h
  | _, .join .antiNA l _ _, b, hb, r, hr, t, i, h | _, .join .mark l _ _, b, hb, r, hr, t, i, h
  | _, .join .mark2 l _ _, b, hb, r, hr, t, i, h
  | _, .join .single l _ _, b, hb, r, hr, t, i, h => by
    simp only [Plan.notNullColsWith] at h
    obtain ⟨bl, _, hbl, _, hb⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨x, hx, _, _, hj, hrout⟩ := mem_of_ok_mem_evalPerLeftRow hb hr
    exact DepKind.joinRows_notNullCols _ _ (eval_notNullColsWith C M hM ρ l bl hbl x hx) hj hrout
      t i h
  | _, .depJoin k l _ _, b, hb, r, hr, t, i, h => by
    simp only [Plan.notNullColsWith] at h
    obtain ⟨bl, hbl, hb⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨x, hx, _, _, hj, hrout⟩ := mem_of_ok_mem_evalPerLeftRow hb hr
    exact DepKind.joinRows_notNullCols _ k (eval_notNullColsWith C M hM ρ l bl hbl x hx) hj hrout
      t i h
  | _, .letRel _ body, b, hb, r, hr, t, i, h => by
    simp only [Plan.notNullColsWith] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact eval_notNullColsWith C M hM (.rel xs ρ) body b hb r hr t i h
  | _, .letRec _ _ _ body, b, hb, r, hr, t, i, h => by
    simp only [Plan.notNullColsWith] at h
    obtain ⟨_, _, xs, _, hb⟩ := Outcomes.ok_mem_bind.mp hb
    exact eval_notNullColsWith C M hM (.rel xs ρ) body b hb r hr t i h
  | _, .relRef _, _, _, _, _, _, _, h => by
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.false_eq_true] at h
  | _, .setOp .union all l r', b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, hbr, hb⟩ := Outcomes.ok_mem_both.mp hb
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.and_eq_true] at h
    have hmem : r ∈ bl + br := by
      cases all with
      | true =>
        cases Outcomes.ok_mem_pure.mp hb
        exact hr
      | false =>
        obtain ⟨out, hrep, hout⟩ := hb
        cases hout
        exact hrep.1 r hr
    rcases Multiset.mem_add.mp hmem with hm | hm
    · exact eval_notNullColsWith C M hM ρ l bl hbl r hm t i h.1
    · exact eval_notNullColsWith C M hM ρ r' br hbr r hm t i h.2
  | _, .setOp .intersect all l r', b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, hbr, hmem⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨out, hrep, hout⟩ := hmem
    cases hout
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn, Bool.or_eq_true] at h
    have hcnt : 0 < (b.map Row.key).count (Row.key r) :=
      Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
    have hspec := hrep.2 (Row.key r)
    rw [hspec] at hcnt
    have hboth : 0 < (bl.map Row.key).count (Row.key r) ∧ 0 < (br.map Row.key).count (Row.key r) := by
      cases all with
      | true =>
        simp only [↓reduceIte] at hcnt
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
        split at hcnt
        · rename_i hpos; exact hpos
        · omega
    rcases h with hl | hr'
    · obtain ⟨x, hx, hkx⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hboth.1)
      exact Row.get_ne_none_of_key_eq hkx i (eval_notNullColsWith C M hM ρ l bl hbl x hx t i hl)
    · obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hboth.2)
      exact Row.get_ne_none_of_key_eq hky i (eval_notNullColsWith C M hM ρ r' br hbr y hy t i hr')
  | _, .setOp .except _ l _, b, hb, r, hr, t, i, h => by
    obtain ⟨bl, _, hbl, _, hmem⟩ := Outcomes.ok_mem_both.mp hb
    obtain ⟨out, hrep, hout⟩ := hmem
    cases hout
    exact eval_notNullColsWith C M hM ρ l bl hbl r (Multiset.mem_of_le hrep.1 hr) t i h
  | _, .limit p _ fetch offset, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, hmem⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨xs, hxs, _, hout⟩ := hmem
    cases hout
    have hrxs : r ∈ xs := by
      have hmem : r ∈ sliceRows offset fetch xs := Multiset.mem_coe.mp hr
      cases fetch with
      | none => exact List.mem_of_mem_drop hmem
      | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
    exact eval_notNullColsWith C M hM ρ p b₀ hb₀ r (hxs ▸ Multiset.mem_coe.mpr hrxs) t i h
  | _, .aggregate _ .scalar _, _, _, _, _, _, _, h => by
    simp only [Plan.notNullColsWith, List.nil_append] at h
    rw [ColSet.contains_ofFn] at h
    cases h
  | _, .window p _, b, hb, r, hr, t, i, h => by
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hwin⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨xs, hxs, hmap⟩ := hwin
    obtain ⟨wrows, _, hout⟩ := Outcomes.ok_mem_map.mp hmap
    subst hout
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    cases hs : i.split with
    | inr _ => rw [hs] at h; cases h
    | inl cs =>
      rw [hs] at h
      have hmem : r ∈ List.zipWith Row.append xs wrows := Multiset.mem_coe.mp hr
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx, hr_eq⟩ := hmem
      simp only [List.length_zipWith, List.getElem_zipWith] at hidx hr_eq
      rw [← hr_eq, ← Col.eq_inl_of_split i hs, Row.get_append_inl]
      exact eval_notNullColsWith C M hM ρ p b₀ hb₀ xs[idx]
        (hxs ▸ Multiset.mem_coe.mpr (List.getElem_mem (Nat.lt_of_lt_of_le hidx (Nat.min_le_left _ _))))
        t cs h
  | _, .aggregate p (.keys cols) aggs, b, hb, r, hr, t, i, h => by
    simp only [eval] at hb
    obtain ⟨b₀, hb₀, hgk⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨reps, hreps, hmap⟩ := Outcomes.ok_mem_bind.mp hgk
    obtain ⟨out, hrep, hout⟩ := hreps
    cases hout
    obtain ⟨kv, hkv, hrow⟩ := exists_of_ok_mem_evalBagMap hmap r hr
    obtain ⟨av, _, hav⟩ := Outcomes.ok_mem_map.mp hrow
    subst hav
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    cases hs : i.split with
    | inr _ => rw [hs] at h; cases h
    | inl ck =>
      rw [hs] at h
      obtain ⟨r₀, hr₀, hr₀sel⟩ := Multiset.mem_map.mp (hrep.1 kv hkv)
      rw [← Col.eq_inl_of_split i hs, Row.get_append_inl, ← hr₀sel, Row.get_select]
      exact eval_notNullColsWith C M hM ρ p b₀ hb₀ r₀ hr₀ t (Cols.get cols ck) h
  | _, .opaquePlan _ _, _, _, _, _, _, _, h => by
    simp only [Plan.notNullColsWith, ColSet.contains_ofFn] at h
    cases h

/-- No row of a `values` plan is `NULL` at a column of `rs.notNullCols`. -/
theorem evalRows_notNullCols [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → (b : Bag D s) → .ok b ∈ evalRows M ρ rs →
      ∀ r ∈ b, ∀ (t : D.Ty) (i : Col s t), rs.notNullCols.contains i = true → r.get i ≠ none
  | _, .nil, b, hb, r, hr, _, _, _ => by
    cases Outcomes.ok_mem_pure.mp hb
    cases hr
  | _, .cons es rs, b, hb, r, hr, t, i, h => by
    obtain ⟨x, b', hx, hb', hb⟩ := Outcomes.ok_mem_both.mp hb
    cases Outcomes.ok_mem_pure.mp hb
    simp only [Rows.notNullCols, ColSet.contains_ofFn, Bool.and_eq_true] at h
    rcases Multiset.mem_cons.mp hr with rfl | hr'
    · intro hnull
      have hget := evalEs_get M ρ es i hx
      rw [hnull] at hget
      exact evalE_notNull M (fun _ hv => by cases hv) h.1 hget
    · exact evalRows_notNullCols M ρ rs b' hb' r hr' t i h.2

end

/-- Soundness of `Plan.notNullWith`: a column that is statically non-`NULL` under
constraints `C` satisfies `Plan.NotNull C p i` (`SPEC.md` §7). -/
theorem Plan.notNullWith_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {t : D.Ty} {p : Plan D Γ s} {i : Col s t} (h : p.notNullWith C i = true) :
    Plan.NotNull C p i :=
  fun M hM ρ b hb r hr => eval_notNullColsWith C M hM ρ p b hb r hr t i h

/-- Soundness of `Plan.notNull`: a column that is statically non-`NULL` without
constraints satisfies `Plan.NotNull C p i` under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.notNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {t : D.Ty} {p : Plan D Γ s} {i : Col s t} (h : p.notNull i = true) :
    Plan.NotNull C p i :=
  fun M _ ρ b hb r hr =>
    eval_notNullColsWith [] M (fun _ hc => by cases hc) ρ p b hb r hr t i h

/-! ## Non-vacuity examples -/

/-- Concrete example: `COALESCE(x, c)` with a non-`NULL` literal `c` is never
`NULL`, whatever is known about `x`. -/
example [LawfulDialect D] (M : Model D) (u : D.Ty) (c : D.Val u) (r : Row D [u]) :
    .ok none ∉ evalE M (.row r .nil) (.coalesce (.var (.here .here)) (.lit (some c))) :=
  evalE_notNull M (nonNull := fun _ => false) (fun _ hv => by cases hv) rfl

/-- Concrete example: `x IS NOT NULL` rejects a `NULL` `x`. -/
example [LawfulDialect D] (u : D.Ty) (s : Schema D) :
    Expr.NullRejects (D := D) (Γ := []) []
      (.not (.isNull (.var (.here .here))) : Expr D [.row (u :: s)] D.boolTy) .here :=
  Expr.nullRejects_sound rfl

/-- Concrete example: the column that a filter tests with `IS NOT NULL` is never
`NULL` in its result, although the base table gives no such guarantee. -/
example [LawfulDialect D] (u : D.Ty) :
    Plan.NotNull (D := D) (Γ := []) []
      (.filter (.scan ⟨"t", [u]⟩) (.not (.isNull (.var (.here .here))))) .here :=
  Plan.notNull_sound rfl

end Sqlemma
