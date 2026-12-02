module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.Lawful

/-!
# Soundness of static analyses

The semantic property behind each computable analysis of `Analyses/Static.lean`
(`SPEC.md` §7), and the theorem that the analysis implies it under `eval`:

* `errorFree`: the properties `Expr.ErrorFree`, `Exprs.ErrorFree` and
  `Plan.ErrorFree`, by `Expr.errorFree_sound`, `Exprs.errorFree_sound` and
  `Plan.errorFree_sound`.
* `notNull`: `Plan.NotNull`, by `Plan.notNull_sound`.
* `nullRejects`: `Expr.NullRejects`, by `Expr.nullRejects_sound`.
* `respectsKeys`: `Expr.RespectsKeys` and `Exprs.RespectsKeys`, by
  `Expr.respectsKeys_sound` and `Exprs.respectsKeys_sound`.

Laws take the property as their hypothesis and rules check the analysis, so a
law does not depend on how its side condition is established.

Also here: `Expr.Deterministic` with the determinism of Core expressions, and
`Expr.notNull_sound` for the expression analysis `Plan.notNull` is built on.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Semantic properties -/

/-- Semantic error-freedom of a scalar expression under constraints `C`: for
every model `M ⊨ C` and valuation `ρ`, `e` never produces `.error ()`
(`SPEC.md` §7). -/
def Expr.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .error () ∉ evalE M ρ e

/-- Semantic error-freedom of an expression list under constraints `C`. -/
def Exprs.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .error () ∉ evalEs M ρ es

/-- Semantic error-freedom of a plan under constraints `C`: for every model
`M ⊨ C` and valuation `ρ`, no evaluation of `p` yields `.error ()`
(`SPEC.md` §7). -/
def Plan.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .error () ∉ eval M ρ p

/-- Semantic determinism of a scalar expression under constraints `C`: for every
model `M ⊨ C` and valuation `ρ`, `evalE M ρ e` has at most one outcome (hence
exactly one, by `evalE_nonempty`). All Core (M1) expressions are deterministic;
M3 adds `scalar .anyRow`, which is not. -/
def Expr.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (evalE M ρ e).Subsingleton

/-- Semantic determinism of an expression list under constraints `C`. -/
def Exprs.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (evalEs M ρ es).Subsingleton

/-- Column `i` of plan `p` is never `NULL` under constraints `C`: for every
model `M ⊨ C` and valuation `ρ`, every row of every bag `p` can return has a
non-`NULL` value at `i` (`SPEC.md` §7). An evaluation that fails returns no bag
and is not constrained. -/
def Plan.NotNull (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (p : Plan D Γ s) (i : Col s t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
    ∀ r ∈ b, r.get i ≠ none

/-- Predicate `e` over the current row rejects a `NULL` in column `i` under
constraints `C`: for every model `M ⊨ C`, outer valuation `ρ` and row `r` whose
column `i` is `NULL`, no evaluation of `e` on `r` is `TRUE` (`SPEC.md` §7). It
may be `FALSE`, `NULL` or an error, all of which a filter or a join drops or
fails on. -/
def Expr.NullRejects (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (e : Expr D (.row s :: Γ) D.boolTy) (i : Col s t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (r : Row D s), r.get i = none →
    ∀ (x : Option (D.Val D.boolTy)), .ok x ∈ evalE M (.row r ρ) e → truthOf x ≠ some true

/-- Two valuations of a context are key-equal (`SPEC.md` §5.1): their row
frames hold rows with the same grouping keys, and their relation frames hold the
same rows. -/
inductive Valuation.KeyEq : {Γ : Ctx D} → Valuation D Γ → Valuation D Γ → Prop where
  | nil : KeyEq .nil .nil
  | row {s : Schema D} {Γ : Ctx D} {r r' : Row D s} {ρ ρ' : Valuation D Γ} :
      Row.key r = Row.key r' → KeyEq ρ ρ' → KeyEq (.row r ρ) (.row r' ρ')
  | rel {s : Schema D} {Γ : Ctx D} (b : List (Row D s)) {ρ ρ' : Valuation D Γ} :
      KeyEq ρ ρ' → KeyEq (.rel b ρ) (.rel b ρ')

/-- Outcome set `o'` matches `o` up to `R`: if `o` can fail then so can `o'`,
and for every value `o` can return, `o'` can return an `R`-related one. -/
def Outcomes.AgreeUpTo {α : Type} (R : α → α → Prop) (o o' : Outcomes α) : Prop :=
  (.error () ∈ o → .error () ∈ o') ∧ ∀ a, .ok a ∈ o → ∃ a', .ok a' ∈ o' ∧ R a a'

/-- Expression `e` respects key equality under constraints `C` (`SPEC.md` §5.1,
§7): for every model `M ⊨ C` and key-equal valuations `ρ` and `ρ'`, whatever
`e` does on `ρ` it can do on `ρ'` up to grouping equality: fail, or return a
value with the same grouping key (`NULL` for `NULL`). Key equality of
valuations is symmetric, so the same holds from `ρ'` to `ρ`. -/
def Expr.RespectsKeys (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ ρ' : Valuation D Γ), ρ.KeyEq ρ' →
    Outcomes.AgreeUpTo (fun x y => x.map (D.gkey t) = y.map (D.gkey t))
      (evalE M ρ e) (evalE M ρ' e)

/-- Expression list `es` respects key equality under constraints `C`: on
key-equal valuations it fails alike, or returns rows with the same grouping
keys. -/
def Exprs.RespectsKeys (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ ρ' : Valuation D Γ), ρ.KeyEq ρ' →
    Outcomes.AgreeUpTo (fun xs ys => Row.key xs = Row.key ys) (evalEs M ρ es) (evalEs M ρ' es)

/-! ## Outcome helpers -/

/-- `truthOf (ofTruth v) = v` for any lawful dialect. -/
theorem truthOf_ofTruth [LawfulDialect D] (v : Option Bool) :
    truthOf (D := D) (ofTruth v) = v := by
  cases v with
  | none => rfl
  | some b => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool]

private theorem error_not_mem_pure {α : Type} (a : α) :
    .error () ∉ Outcomes.pure a := by
  intro h
  simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h

private theorem error_not_mem_map {α β : Type} {f : α → β} {ox : Outcomes α}
    (hox : .error () ∉ ox) : .error () ∉ ox.map f := by
  rintro ⟨r, hr, he⟩
  cases r with
  | error u => cases u; exact hox hr
  | ok _ => cases he

private theorem error_not_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : .error () ∉ ox) (hf : ∀ a, .ok a ∈ ox → .error () ∉ f a) :
    .error () ∉ ox.bind f := by
  rintro (⟨_, herr⟩ | ⟨a, ha, herr⟩)
  · exact hox herr
  · exact hf a ha herr

private theorem error_not_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : .error () ∉ ox) (hoy : .error () ∉ oy)
    (hg : ∀ a b, .ok a ∈ ox → .ok b ∈ oy → .error () ∉ g a b) :
    .error () ∉ Outcomes.both ox oy g := by
  rintro ⟨rx, hrx, ry, hry, hm⟩
  cases rx with
  | error u => cases u; exact hox hrx
  | ok a =>
    cases ry with
    | error u => cases u; exact hoy hry
    | ok b => exact hg a b hrx hry hm

private theorem ok_mem_pure {α : Type} {a b : α} : .ok b ∈ Outcomes.pure a ↔ b = a := by
  simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq]

private theorem ok_mem_map {α β : Type} {f : α → β} {ox : Outcomes α} {b : β} :
    .ok b ∈ ox.map f ↔ ∃ a, .ok a ∈ ox ∧ b = f a := by
  constructor
  · rintro ⟨r, hr, h⟩
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, hr, Except.ok.inj h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.ok a, ha, rfl⟩

private theorem ok_mem_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β} {b : β} :
    .ok b ∈ ox.bind f ↔ ∃ a, .ok a ∈ ox ∧ .ok b ∈ f a := by
  constructor
  · rintro (⟨h, _⟩ | h)
    · cases h
    · exact h
  · exact fun h => Or.inr h

private theorem ok_mem_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} {c : γ} :
    .ok c ∈ Outcomes.both ox oy g ↔ ∃ a b, .ok a ∈ ox ∧ .ok b ∈ oy ∧ .ok c ∈ g a b := by
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error _ => cases ry <;> cases hm
    | ok a =>
      cases ry with
      | error _ => cases hm
      | ok b => exact ⟨a, b, hrx, hry, hm⟩
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨.ok a, ha, .ok b, hb, hc⟩

private theorem subsingleton_bind {α β : Type} {ox : Outcomes α} {f : α → Outcomes β}
    (hox : ox.Subsingleton) (hf : ∀ a, (f a).Subsingleton) :
    (ox.bind f).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rfl, he₁⟩ | ⟨a₁, ha₁, h₁⟩
  · rcases hr₂ with ⟨rfl, _⟩ | ⟨a₂, ha₂, _⟩
    · rfl
    · exact absurd (hox he₁ ha₂) (by simp only [reduceCtorEq, not_false_eq_true])
  · rcases hr₂ with ⟨rfl, he₂⟩ | ⟨a₂, ha₂, h₂⟩
    · exact absurd (hox ha₁ he₂) (by simp only [reduceCtorEq, not_false_eq_true])
    · have ha : a₁ = a₂ := Except.ok.inj (hox ha₁ ha₂)
      subst ha
      exact hf a₁ h₁ h₂

private theorem subsingleton_both {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ}
    (hox : ox.Subsingleton) (hoy : oy.Subsingleton)
    (hg : ∀ a b, (g a b).Subsingleton) :
    (Outcomes.both ox oy g).Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  rcases hr₁ with ⟨rx₁, hrx₁, ry₁, hry₁, hm₁⟩
  rcases hr₂ with ⟨rx₂, hrx₂, ry₂, hry₂, hm₂⟩
  have hx := hox hrx₁ hrx₂
  have hy := hoy hry₁ hry₂
  subst hx; subst hy
  cases rx₁ with
  | error _ => exact hm₁.trans hm₂.symm
  | ok a =>
    cases ry₁ with
    | error _ => exact hm₁.trans hm₂.symm
    | ok b => exact hg a b hm₁ hm₂

/-! ## Rows of a filtered or mapped bag -/

/-- Every element that `evalListFilter` keeps comes from the input, and the
predicate can be `TRUE` on it. -/
theorem mem_of_ok_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)} :
    ∀ (xs : List α) {ys : List α}, .ok ys ∈ evalListFilter xs p →
      ∀ y ∈ ys, y ∈ xs ∧ .ok (some true) ∈ p y
  | [], ys, h, y, hy => by
    cases ok_mem_pure.mp h
    cases hy
  | x :: xs, ys, h, y, hy => by
    obtain ⟨v, zs, hv, hzs, h⟩ := ok_mem_both.mp h
    have ih := mem_of_ok_mem_evalListFilter xs hzs
    by_cases hvt : v = some true
    · subst hvt
      simp only [↓reduceIte] at h
      cases ok_mem_pure.mp h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨List.mem_cons_self, hv⟩
      · exact ⟨List.mem_cons_of_mem _ (ih y hy').1, (ih y hy').2⟩
    · simp only [hvt, ↓reduceIte] at h
      cases ok_mem_pure.mp h
      exact ⟨List.mem_cons_of_mem _ (ih y hy).1, (ih y hy).2⟩

/-- Every element that `evalBagFilter` keeps comes from the input, and the
predicate can be `TRUE` on it. -/
theorem mem_of_ok_mem_evalBagFilter {α : Type} {b b' : Multiset α}
    {p : α → Outcomes (Option Bool)} (h : .ok b' ∈ evalBagFilter b p) :
    ∀ y ∈ b', y ∈ b ∧ .ok (some true) ∈ p y := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := ok_mem_map.mp h
  intro y hy
  have hmem := mem_of_ok_mem_evalListFilter xs hys y (Multiset.mem_coe.mp hy)
  exact ⟨Multiset.mem_coe.mpr hmem.1, hmem.2⟩

private theorem exists_of_ok_mem_evalListMap {α β : Type} {f : α → Outcomes β} :
    ∀ (xs : List α) {ys : List β}, .ok ys ∈ evalListMap xs f → ∀ y ∈ ys, ∃ x ∈ xs, .ok y ∈ f x
  | [], ys, h, y, hy => by
    cases ok_mem_pure.mp h
    cases hy
  | x :: xs, ys, h, y, hy => by
    obtain ⟨z, zs, hz, hzs, h⟩ := ok_mem_both.mp h
    cases ok_mem_pure.mp h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', hy''⟩ := exists_of_ok_mem_evalListMap xs hzs y hy'
      exact ⟨x', List.mem_cons_of_mem _ hx', hy''⟩

/-- Every element that `evalBagMap` returns is an outcome of the function on
some element of the input. -/
theorem exists_of_ok_mem_evalBagMap {α β : Type} {b : Multiset α} {b' : Multiset β}
    {f : α → Outcomes β} (h : .ok b' ∈ evalBagMap b f) : ∀ y ∈ b', ∃ x ∈ b, .ok y ∈ f x := by
  obtain ⟨xs, rfl, h⟩ := h
  obtain ⟨ys, hys, rfl⟩ := ok_mem_map.mp h
  intro y hy
  obtain ⟨x, hx, hxy⟩ := exists_of_ok_mem_evalListMap xs hys y (Multiset.mem_coe.mp hy)
  exact ⟨x, Multiset.mem_coe.mpr hx, hxy⟩

private theorem error_not_mem_evalListFilter {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, .error () ∉ p x) : ∀ xs : List α, .error () ∉ evalListFilter xs p
  | [] => error_not_mem_pure _
  | x :: xs =>
    error_not_mem_both (hp x) (error_not_mem_evalListFilter hp xs)
      (fun _ _ _ _ => error_not_mem_pure _)

private theorem error_not_mem_evalBagFilter {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, .error () ∉ p x) :
    .error () ∉ evalBagFilter b p := by
  rintro ⟨xs, _, h⟩
  exact error_not_mem_map (error_not_mem_evalListFilter hp xs) h

private theorem error_not_mem_evalListMap {α β : Type} {f : α → Outcomes β}
    (hf : ∀ x, .error () ∉ f x) : ∀ xs : List α, .error () ∉ evalListMap xs f
  | [] => error_not_mem_pure _
  | x :: xs =>
    error_not_mem_both (hf x) (error_not_mem_evalListMap hf xs)
      (fun _ _ _ _ => error_not_mem_pure _)

private theorem error_not_mem_evalBagMap {α β : Type} {b : Multiset α} {f : α → Outcomes β}
    (hf : ∀ x, .error () ∉ f x) : .error () ∉ evalBagMap b f := by
  rintro ⟨xs, _, h⟩
  exact error_not_mem_map (error_not_mem_evalListMap hf xs) h

private theorem error_not_mem_distinctOutcomes {s : Schema D} (b : Bag D s) :
    .error () ∉ distinctOutcomes b := by
  rintro ⟨_, _, h⟩
  cases h

/-! ## Soundness of `errorFree` -/

mutual

/-- If `e.errorFree = true`, then `evalE M ρ e` never contains `.error ()`. -/
theorem evalE_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.errorFree = true → .error () ∉ evalE M ρ e
  | _, .var _, _ => error_not_mem_pure _
  | _, .lit _, _ => error_not_mem_pure _
  | _, .call f es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs _ herr => by
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
      exact LawfulDialect.opErrorFree_spec f h.1 M.env xs herr.symm
  | _, .and a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => error_not_mem_pure _)
  | _, .or a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => error_not_mem_pure _)
  | _, .not a, h =>
    error_not_mem_bind (evalE_errorFree M ρ a h) (fun _ _ => error_not_mem_pure _)
  | _, .ite c a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine error_not_mem_bind (evalE_errorFree M ρ c h.1.1) fun x _ => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine error_not_mem_bind (evalE_errorFree M ρ a h.1) fun x _ => ?_
    cases x with
    | some _ => exact error_not_mem_pure _
    | none => exact evalE_errorFree M ρ b h.2
  | _, .isNull a, h =>
    error_not_mem_bind (evalE_errorFree M ρ a h) (fun _ _ => error_not_mem_pure _)
  | _, .eq (t := t) a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine error_not_mem_both (evalE_errorFree M ρ a h.1.2) (evalE_errorFree M ρ b h.2)
      fun x y _ _ => ?_
    cases x with
    | none => exact error_not_mem_pure _
    | some vx =>
      cases y with
      | none => exact error_not_mem_pure _
      | some vy =>
        simp only [LawfulDialect.eqIsKeyEq_spec t h.1.1 vx vy, Except.map, Outcomes.ofExcept,
          Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
  | _, .notDistinct a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => error_not_mem_pure _)

/-- If `es.errorFree = true`, then `evalEs M ρ es` never contains `.error ()`. -/
theorem evalEs_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.errorFree = true → .error () ∉ evalEs M ρ es
  | _, .nil, _ => error_not_mem_pure _
  | _, .cons e es, h => by
    simp only [Exprs.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (evalE_errorFree M ρ e h.1) (evalEs_errorFree M ρ es h.2)
      (fun _ _ _ _ => error_not_mem_pure _)

end

mutual

/-- If `p.errorFree = true`, then `eval M ρ p` never contains `.error ()`. -/
theorem eval_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.errorFree = true → .error () ∉ eval M ρ p
  | _, .scan _, _ => error_not_mem_pure _
  | _, .values rs, h => evalRows_errorFree M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagFilter fun r => error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2)
  | _, .project p es, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagMap fun r => evalEs_errorFree M (.row r ρ) es h.2
  | _, .distinct p, h =>
    error_not_mem_bind (eval_errorFree M ρ p h) fun b _ => error_not_mem_distinctOutcomes b
  | _, .join .inner l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (eval_errorFree M ρ l h.1.1) (eval_errorFree M ρ r h.1.2)
      fun _ _ _ _ => error_not_mem_evalBagFilter fun xy =>
        error_not_mem_map (evalE_errorFree M (.row xy ρ) c h.2)
  | _, .setOp .union all l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    refine error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun bl br _ _ => ?_
    cases all with
    | true => exact error_not_mem_pure _
    | false => exact error_not_mem_distinctOutcomes _

/-- If `rs.errorFree = true`, then `evalRows M ρ rs` never contains `.error ()`. -/
theorem evalRows_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.errorFree = true → .error () ∉ evalRows M ρ rs
  | _, .nil, _ => error_not_mem_pure _
  | _, .cons es rs, h => by
    simp only [Rows.errorFree, Bool.and_eq_true] at h
    exact error_not_mem_both (evalEs_errorFree M ρ es h.1) (evalRows_errorFree M ρ rs h.2)
      (fun _ _ _ _ => error_not_mem_pure _)

end

/-- Soundness of `Expr.errorFree`: statically error-free expressions satisfy
`Expr.ErrorFree C e` under any constraints `C` (`SPEC.md` §7). -/
theorem Expr.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e : Expr D Γ t} (h : e.errorFree = true) : Expr.ErrorFree C e :=
  fun M _ ρ => evalE_errorFree M ρ e h

/-- Soundness of `Exprs.errorFree`: statically error-free expression lists
satisfy `Exprs.ErrorFree C es`. -/
theorem Exprs.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.errorFree = true) : Exprs.ErrorFree C es :=
  fun M _ ρ => evalEs_errorFree M ρ es h

/-- Soundness of `Plan.errorFree`: no evaluation of a statically error-free plan
yields `.error ()`, under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.errorFree = true) : Plan.ErrorFree C p :=
  fun M _ ρ => eval_errorFree M ρ p h

/-! ## Determinism of Core expressions -/

mutual

/-- Every Core (M1) scalar expression has at most one outcome under `evalE`. -/
theorem evalE_subsingleton (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → (evalE M ρ e).Subsingleton
  | _, .var _ => Set.subsingleton_singleton
  | _, .lit _ => Set.subsingleton_singleton
  | _, .call _ es =>
    subsingleton_bind (evalEs_subsingleton M ρ es) (fun _ => Set.subsingleton_singleton)
  | _, .and a b =>
    subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)
  | _, .or a b =>
    subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)
  | _, .not a =>
    subsingleton_bind (evalE_subsingleton M ρ a) (fun _ => Set.subsingleton_singleton)
  | _, .ite c a b =>
    subsingleton_bind (evalE_subsingleton M ρ c) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact evalE_subsingleton M ρ a
      · simp only [hx, ↓reduceIte]; exact evalE_subsingleton M ρ b
  | _, .coalesce a b =>
    subsingleton_bind (evalE_subsingleton M ρ a) fun x => by
      cases x with
      | some _ => exact Set.subsingleton_singleton
      | none => exact evalE_subsingleton M ρ b
  | _, .isNull a =>
    subsingleton_bind (evalE_subsingleton M ρ a) (fun _ => Set.subsingleton_singleton)
  | _, .eq a b =>
    subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b) fun x y => by
      cases x <;> cases y <;> exact Set.subsingleton_singleton
  | _, .notDistinct a b =>
    subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)

/-- Every Core (M1) expression list has at most one outcome under `evalEs`. -/
theorem evalEs_subsingleton (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (evalEs M ρ es).Subsingleton
  | _, .nil => Set.subsingleton_singleton
  | _, .cons e es =>
    subsingleton_both (evalE_subsingleton M ρ e) (evalEs_subsingleton M ρ es)
      (fun _ _ => Set.subsingleton_singleton)

end

/-- Every Core (M1) expression is semantically deterministic under any constraints `C`. -/
theorem Expr.deterministic_core (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Expr.Deterministic C e :=
  fun M _ ρ => evalE_subsingleton M ρ e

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
    cases ok_mem_pure.mp hx
    exact hρ v
  | _, .lit c, x, hx => by
    cases ok_mem_pure.mp hx
    cases c with
    | none => rfl
    | some _ => exact TruthSet.has_notNull _
  | _, .call f es, x, hx => by
    obtain ⟨xs, hxs, hfx⟩ := ok_mem_bind.mp hx
    simp only [Expr.truthSet]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hnull := evalEs_anyNull M hτ hρ es xs hxs h.2
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff,
        LawfulDialect.opStrict_spec f h.1 M.env xs hnull, Except.ok.injEq] at hfx
      subst hfx
      rfl
    · exact TruthSet.has_any _
  | _, .and a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := ok_mem_both.mp hx
    cases ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    rw [hτ] at iha ihb ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_and iha ihb
  | _, .or a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := ok_mem_both.mp hx
    cases ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    rw [hτ] at iha ihb ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_or iha ihb
  | _, .not a, x, hx => by
    obtain ⟨xa, ha, hx⟩ := ok_mem_bind.mp hx
    cases ok_mem_pure.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    rw [hτ] at iha ⊢
    rw [truthOf_ofTruth]
    exact TruthSet.has_not iha
  | _, .ite c a b, x, hx => by
    obtain ⟨xc, hc, hx⟩ := ok_mem_bind.mp hx
    have ihc := evalE_truthSet M hτ hρ c xc hc
    rw [hτ] at ihc
    by_cases hxc : truthOf xc = some true
    · simp only [hxc, ↓reduceIte] at hx
      exact TruthSet.has_ite_then (hxc ▸ ihc) (evalE_truthSet M hτ hρ a x hx)
    · simp only [hxc, ↓reduceIte] at hx
      exact TruthSet.has_ite_else ihc hxc (evalE_truthSet M hτ hρ b x hx)
  | _, .coalesce a b, x, hx => by
    obtain ⟨xa, ha, hx⟩ := ok_mem_bind.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    cases xa with
    | some v =>
      cases ok_mem_pure.mp hx
      exact TruthSet.has_coalesce_some iha
    | none => exact TruthSet.has_coalesce_none iha (evalE_truthSet M hτ hρ b x hx)
  | _, .isNull a, x, hx => by
    obtain ⟨xa, ha, hx⟩ := ok_mem_bind.mp hx
    cases ok_mem_pure.mp hx
    have iha := TruthSet.has_isNull (evalE_truthSet M hτ hρ a xa ha)
    rw [Option.isNone_map] at iha
    rw [hτ]
    exact (truthOf_ofTruth (D := D) (some xa.isNone)).symm ▸ iha
  | _, .eq (t := t) a b, x, hx => by
    obtain ⟨xa, xb, ha, hb, hx⟩ := ok_mem_both.mp hx
    have iha := evalE_truthSet M hτ hρ a xa ha
    have ihb := evalE_truthSet M hτ hρ b xb hb
    cases xa with
    | none =>
      cases ok_mem_pure.mp hx
      exact TruthSet.has_eq_null (Or.inl iha)
    | some va =>
      cases xb with
      | none =>
        cases ok_mem_pure.mp hx
        exact TruthSet.has_eq_null (Or.inr ihb)
      | some vb =>
        simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at hx
        cases hz : D.evalEq t va vb with
        | error _ => rw [hz] at hx; cases hx
        | ok z =>
          rw [hz] at hx
          cases hx
          rw [hτ, truthOf_ofTruth]
          refine TruthSet.has_eq_some iha ihb fun htotal hnone => ?_
          rw [LawfulDialect.eqIsKeyEq_spec t htotal va vb, hnone] at hz
          cases hz
  | _, .notDistinct a b, x, hx => by
    obtain ⟨xa, xb, _, _, hx⟩ := ok_mem_both.mp hx
    cases ok_mem_pure.mp hx
    exact TruthSet.has_notNull _

/-- If `es.anyNull` holds, every row `es` can evaluate to has a `NULL`. -/
private theorem evalEs_anyNull [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ : Valuation D Γ}
    {known : {t : D.Ty} → Var Γ t → TruthSet} {τ : (u : D.Ty) → D.Val u → Bool}
    (hτ : ∀ x : Option (D.Val D.boolTy), x.map (τ D.boolTy) = truthOf x)
    (hρ : ∀ {t : D.Ty} (v : Var Γ t), (known v).Has ((ρ.lookup v).map (τ t))) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (xs : Row D ts) → .ok xs ∈ evalEs M ρ es →
      es.anyNull known = true → Row.hasNull xs = true
  | _, .nil, _, _, h => by cases h
  | _, .cons e es, xs, hxs, h => by
    obtain ⟨x, xs', hx, hxs', hc⟩ := ok_mem_both.mp hxs
    cases ok_mem_pure.mp hc
    simp only [Exprs.anyNull, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases x with
    | none => rfl
    | some _ =>
      rcases h with h | h
      · cases TruthSet.eq_none_of_has (evalE_truthSet M hτ hρ e _ hx) h
      · exact evalEs_anyNull M hτ hρ es xs' hxs' h

end

/-- Soundness of `Expr.notNull`: under a valuation whose `nonNull` variables are
not `NULL`, a statically non-`NULL` expression never evaluates to `NULL`. -/
theorem Expr.notNull_sound [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ : Valuation D Γ}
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

/-! ## Soundness of `notNull` -/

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
    obtain ⟨x, xs', hx, _, h⟩ := ok_mem_both.mp h
    cases ok_mem_pure.mp h
    exact hx
  | _, _, .cons _ es, .there c, _, h => by
    obtain ⟨x, xs', _, hxs', h⟩ := ok_mem_both.mp h
    cases ok_mem_pure.mp h
    exact evalEs_get M ρ es c hxs'

mutual

/-- No row a plan returns is `NULL` at a column of `p.notNullCols`. -/
theorem eval_notNullCols [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → (b : Bag D s) → .ok b ∈ eval M ρ p →
      ∀ r ∈ b, ∀ (t : D.Ty) (i : Col s t), p.notNullCols.contains i = true → r.get i ≠ none
  | _, .scan _, _, _, _, _, _, i, h => by
    simp only [Plan.notNullCols, ColSet.contains_ofFn, Bool.false_eq_true] at h
  | _, .values rs, b, hb, r, hr, t, i, h => evalRows_notNullCols M ρ rs b hb r hr t i h
  | _, .filter p e, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, hb⟩ := ok_mem_bind.mp hb
    obtain ⟨hr₀, htrue⟩ := mem_of_ok_mem_evalBagFilter hb r hr
    simp only [Plan.notNullCols, ColSet.contains_ofFn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact eval_notNullCols M ρ p b₀ hb₀ r hr₀ t i h
    · obtain ⟨x, hx, hxt⟩ := ok_mem_map.mp htrue
      exact fun hnull => evalE_nullRejects M ρ h hnull hx hxt.symm
  | _, .project p es, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, hb⟩ := ok_mem_bind.mp hb
    obtain ⟨r₀, hr₀, hrow⟩ := exists_of_ok_mem_evalBagMap hb r hr
    simp only [Plan.notNullCols, ColSet.contains_ofFn] at h
    intro hnull
    have hget := evalEs_get M (.row r₀ ρ) es i hrow
    rw [hnull] at hget
    refine Expr.notNull_sound M (fun v hv => ?_) h hget
    cases v with
    | here c => exact eval_notNullCols M ρ p b₀ hb₀ r₀ hr₀ _ c hv
    | there _ => cases hv
  | _, .distinct p, b, hb, r, hr, t, i, h => by
    obtain ⟨b₀, hb₀, out, hrep, hout⟩ := ok_mem_bind.mp hb
    cases hout
    exact eval_notNullCols M ρ p b₀ hb₀ r (hrep.1 r hr) t i h
  | _, .join .inner l r' c, b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, hbr, hb⟩ := ok_mem_both.mp hb
    obtain ⟨hmem, htrue⟩ := mem_of_ok_mem_evalBagFilter hb r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp hmem
    obtain ⟨hx, hy⟩ := Multiset.mem_product.mp hxy
    simp only [Plan.notNullCols, ColSet.contains_ofFn, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hs : i.split with
      | inl ca =>
        rw [hs] at h
        rw [← Col.eq_inl_of_split i hs, Row.get_append_inl]
        exact eval_notNullCols M ρ l bl hbl x hx t ca h
      | inr cb =>
        rw [hs] at h
        rw [← Col.eq_inr_of_split i hs, Row.get_append_inr]
        exact eval_notNullCols M ρ r' br hbr y hy t cb h
    · obtain ⟨v, hv, hvt⟩ := ok_mem_map.mp htrue
      exact fun hnull => evalE_nullRejects M ρ h hnull hv hvt.symm
  | _, .setOp .union all l r', b, hb, r, hr, t, i, h => by
    obtain ⟨bl, br, hbl, hbr, hb⟩ := ok_mem_both.mp hb
    simp only [Plan.notNullCols, ColSet.contains_ofFn, Bool.and_eq_true] at h
    have hmem : r ∈ bl + br := by
      cases all with
      | true =>
        cases ok_mem_pure.mp hb
        exact hr
      | false =>
        obtain ⟨out, hrep, hout⟩ := hb
        cases hout
        exact hrep.1 r hr
    rcases Multiset.mem_add.mp hmem with hm | hm
    · exact eval_notNullCols M ρ l bl hbl r hm t i h.1
    · exact eval_notNullCols M ρ r' br hbr r hm t i h.2

/-- No row of a `values` plan is `NULL` at a column of `rs.notNullCols`. -/
theorem evalRows_notNullCols [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → (b : Bag D s) → .ok b ∈ evalRows M ρ rs →
      ∀ r ∈ b, ∀ (t : D.Ty) (i : Col s t), rs.notNullCols.contains i = true → r.get i ≠ none
  | _, .nil, b, hb, r, hr, _, _, _ => by
    cases ok_mem_pure.mp hb
    cases hr
  | _, .cons es rs, b, hb, r, hr, t, i, h => by
    obtain ⟨x, b', hx, hb', hb⟩ := ok_mem_both.mp hb
    cases ok_mem_pure.mp hb
    simp only [Rows.notNullCols, ColSet.contains_ofFn, Bool.and_eq_true] at h
    rcases Multiset.mem_cons.mp hr with rfl | hr'
    · intro hnull
      have hget := evalEs_get M ρ es i hx
      rw [hnull] at hget
      exact Expr.notNull_sound M (fun _ hv => by cases hv) h.1 hget
    · exact evalRows_notNullCols M ρ rs b' hb' r hr' t i h.2

end

/-- Soundness of `Plan.notNull`: a column that is statically non-`NULL`
satisfies `Plan.NotNull C p i` under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.notNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {t : D.Ty} {p : Plan D Γ s} {i : Col s t} (h : p.notNull i = true) :
    Plan.NotNull C p i :=
  fun M _ ρ b hb r hr => eval_notNullCols M ρ p b hb r hr t i h

/-! ## Soundness of `respectsKeys` -/

/-- Rows with the same grouping keys hold values with the same grouping key at
every column. -/
theorem Row.get_map_gkey_eq : {s : Schema D} → {t : D.Ty} → {r r' : Row D s} →
    Row.key r = Row.key r' → (c : Col s t) →
    (r.get c).map (D.gkey t) = (r'.get c).map (D.gkey t)
  | _ :: _, _, .cons _ _, .cons _ _, h, .here => by
    simp only [Row.key, HList.cons.injEq] at h
    exact h.1
  | _ :: _, _, .cons _ _, .cons _ _, h, .there c => by
    simp only [Row.key, HList.cons.injEq] at h
    exact get_map_gkey_eq h.2 c

/-- Key-equal valuations give every variable values with the same grouping key. -/
theorem Valuation.KeyEq.lookup {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.KeyEq ρ')
    {t : D.Ty} (v : Var Γ t) :
    (ρ.lookup v).map (D.gkey t) = (ρ'.lookup v).map (D.gkey t) := by
  induction h with
  | nil => cases v
  | row hk _ ih =>
    cases v with
    | here c => exact Row.get_map_gkey_eq hk c
    | there w => exact ih w
  | rel _ _ ih =>
    cases v with
    | there w => exact ih w

/-- At a type whose grouping key is injective, values with the same grouping key
are the same value. -/
private theorem eq_of_map_gkey_eq [LawfulDialect D] {t : D.Ty} (ht : D.keyIsId t = true)
    {x y : Option (D.Val t)} (h : x.map (D.gkey t) = y.map (D.gkey t)) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => cases h
  | some vx => cases y with
    | none => cases h
    | some vy =>
      exact congrArg some (LawfulDialect.keyIsId_spec t ht vx vy (Option.some.inj h))

/-- Over a schema whose grouping keys are all injective, rows with the same
grouping keys are the same row. -/
private theorem Row.eq_of_key_eq [LawfulDialect D] : {s : Schema D} →
    s.all D.keyIsId = true → {x y : Row D s} → Row.key x = Row.key y → x = y
  | [], _, .nil, .nil, _ => rfl
  | _ :: _, hs, .cons _ _, .cons _ _, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [Row.key, HList.cons.injEq] at h
    rw [eq_of_map_gkey_eq hs.1 h.1, Row.eq_of_key_eq hs.2 h.2]

private theorem agree_refl {α κ : Type} (key : α → κ) (o : Outcomes α) :
    Outcomes.AgreeUpTo (fun a a' => key a = key a') o o :=
  ⟨id, fun a ha => ⟨a, ha, rfl⟩⟩

private theorem agree_pure {α : Type} {R : α → α → Prop} {a a' : α} (h : R a a') :
    Outcomes.AgreeUpTo R (Outcomes.pure a) (Outcomes.pure a') :=
  ⟨fun herr => absurd herr (error_not_mem_pure a), fun b hb =>
    ⟨a', rfl, by cases ok_mem_pure.mp hb; exact h⟩⟩

private theorem agree_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {o o' : Outcomes α} {f f' : α → Outcomes β} (ho : Outcomes.AgreeUpTo R o o')
    (hf : ∀ a a', R a a' → Outcomes.AgreeUpTo S (f a) (f' a')) :
    Outcomes.AgreeUpTo S (o.bind f) (o'.bind f') := by
  constructor
  · rintro (⟨_, herr⟩ | ⟨a, ha, herr⟩)
    · exact Or.inl ⟨rfl, ho.1 herr⟩
    · obtain ⟨a', ha', hR⟩ := ho.2 a ha
      exact Or.inr ⟨a', ha', (hf a a' hR).1 herr⟩
  · intro b hb
    obtain ⟨a, ha, hb⟩ := ok_mem_bind.mp hb
    obtain ⟨a', ha', hR⟩ := ho.2 a ha
    obtain ⟨b', hb', hS⟩ := (hf a a' hR).2 b hb
    exact ⟨b', ok_mem_bind.mpr ⟨a', ha', hb'⟩, hS⟩

/-- An outcome set that matches a nonempty one is nonempty, with an error for
an error and a related value for a value. -/
private theorem agree_exists {α : Type} {R : α → α → Prop} {o o' : Outcomes α}
    (ho : Outcomes.AgreeUpTo R o o') {r : Except Unit α} (hr : r ∈ o) :
    ∃ r' ∈ o', match r, r' with
      | .ok a, .ok a' => R a a'
      | .error _, .error _ => True
      | _, _ => False := by
  cases r with
  | error u => cases u; exact ⟨.error (), ho.1 hr, trivial⟩
  | ok a =>
    obtain ⟨a', ha', hR⟩ := ho.2 a hr
    exact ⟨.ok a', ha', hR⟩

private theorem agree_both {α β γ : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    {S : γ → γ → Prop} {ox ox' : Outcomes α} {oy oy' : Outcomes β}
    {g g' : α → β → Outcomes γ} (hx : Outcomes.AgreeUpTo R₁ ox ox')
    (hy : Outcomes.AgreeUpTo R₂ oy oy')
    (hg : ∀ a a' b b', R₁ a a' → R₂ b b' → Outcomes.AgreeUpTo S (g a b) (g' a' b')) :
    Outcomes.AgreeUpTo S (Outcomes.both ox oy g) (Outcomes.both ox' oy' g') := by
  constructor
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    obtain ⟨rx', hrx', hRx⟩ := agree_exists hx hrx
    obtain ⟨ry', hry', hRy⟩ := agree_exists hy hry
    refine ⟨rx', hrx', ry', hry', ?_⟩
    cases rx <;> cases rx' <;> cases ry <;> cases ry' <;>
      first | exact absurd hRx id | exact absurd hRy id | rfl | exact (hg _ _ _ _ hRx hRy).1 hm
  · intro c hc
    obtain ⟨a, b, ha, hb, hc⟩ := ok_mem_both.mp hc
    obtain ⟨a', ha', hRa⟩ := hx.2 a ha
    obtain ⟨b', hb', hRb⟩ := hy.2 b hb
    obtain ⟨c', hc', hS⟩ := (hg a a' b b' hRa hRb).2 c hc
    exact ⟨c', ok_mem_both.mpr ⟨a', b', ha', hb', hc'⟩, hS⟩

mutual

/-- If `e.respectsKeys = true`, then on key-equal valuations `e` fails alike or
returns values with the same grouping key. -/
theorem evalE_respectsKeys [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ}
    (hρ : ρ.KeyEq ρ') : {t : D.Ty} → (e : Expr D Γ t) → e.respectsKeys = true →
      Outcomes.AgreeUpTo (fun x y => x.map (D.gkey t) = y.map (D.gkey t))
        (evalE M ρ e) (evalE M ρ' e)
  | _, .var v, _ => agree_pure (hρ.lookup v)
  | _, .lit _, _ => agree_pure rfl
  | _, .call f es, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalEs_respectsKeys M hρ es h.2) fun xs xs' hk => ?_
    rw [Row.eq_of_key_eq h.1 hk]
    exact agree_refl _ _
  | _, .and a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rw [eq_of_map_gkey_eq h.1.1 hx, eq_of_map_gkey_eq h.1.1 hy]
    exact agree_refl _ _
  | _, .or a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rw [eq_of_map_gkey_eq h.1.1 hx, eq_of_map_gkey_eq h.1.1 hy]
    exact agree_refl _ _
  | _, .not a, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ a h.2) fun x x' hx => ?_
    rw [eq_of_map_gkey_eq h.1 hx]
    exact agree_refl _ _
  | _, .ite c a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ c h.1.1.2) fun x x' hx => ?_
    rw [eq_of_map_gkey_eq h.1.1.1 hx]
    by_cases hc : truthOf x' = some true
    · simp only [hc, ↓reduceIte]
      exact evalE_respectsKeys M hρ a h.1.2
    · simp only [hc, ↓reduceIte]
      exact evalE_respectsKeys M hρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ a h.1) fun x x' hx => ?_
    cases x with
    | none => cases x' with
      | none => exact evalE_respectsKeys M hρ b h.2
      | some _ => cases hx
    | some _ => cases x' with
      | none => cases hx
      | some _ => exact agree_pure hx
  | _, .isNull a, h => by
    refine agree_bind (evalE_respectsKeys M hρ a h) fun x x' hx => ?_
    have hnone : x.isNone = x'.isNone := by
      cases x <;> cases x' <;> first | rfl | cases hx
    rw [hnone]
    exact agree_refl _ _
  | _, .eq (t := t) a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true, Bool.or_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rcases h.1.1 with ht | ht
    · -- Operands that differ in nullness contradict `hx` or `hy`; `NULL` operands give `NULL` on
      -- both sides; and on four values `=` is a function of their keys.
      cases x <;> cases x' <;> cases y <;> cases y' <;>
        first
          | exact agree_refl _ _
          | (simp only [LawfulDialect.eqIsKeyEq_spec t ht, Option.some.inj hx, Option.some.inj hy]
             exact agree_refl _ _)
          | cases hx
          | cases hy
    · rw [eq_of_map_gkey_eq ht hx, eq_of_map_gkey_eq ht hy]
      exact agree_refl _ _
  | _, .notDistinct (t := t) a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    have hkey : Row.keyEqVal t x y = Row.keyEqVal t x' y' := by
      rw [Bool.eq_iff_iff, Row.keyEqVal_iff_map_gkey, Row.keyEqVal_iff_map_gkey, hx, hy]
    rw [hkey]
    exact agree_refl _ _

/-- If `es.respectsKeys = true`, then on key-equal valuations `es` fails alike
or returns rows with the same grouping keys. -/
theorem evalEs_respectsKeys [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ}
    (hρ : ρ.KeyEq ρ') : {ts : Schema D} → (es : Exprs D Γ ts) → es.respectsKeys = true →
      Outcomes.AgreeUpTo (fun xs ys => Row.key xs = Row.key ys) (evalEs M ρ es) (evalEs M ρ' es)
  | _, .nil, _ => agree_pure rfl
  | _, .cons e es, h => by
    simp only [Exprs.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ e h.1) (evalEs_respectsKeys M hρ es h.2)
      fun x x' xs xs' hx hxs => agree_pure ?_
    simp only [Row.key, hx, hxs]

end

/-- Soundness of `Expr.respectsKeys`: an expression that statically respects
keys satisfies `Expr.RespectsKeys C e` under any constraints `C`
(`SPEC.md` §7). -/
theorem Expr.respectsKeys_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e : Expr D Γ t} (h : e.respectsKeys = true) : Expr.RespectsKeys C e :=
  fun M _ _ _ hρ => evalE_respectsKeys M hρ e h

/-- Soundness of `Exprs.respectsKeys`: an expression list that statically
respects keys satisfies `Exprs.RespectsKeys C es`. -/
theorem Exprs.respectsKeys_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.respectsKeys = true) : Exprs.RespectsKeys C es :=
  fun M _ _ _ hρ => evalEs_respectsKeys M hρ es h

/-! ## Non-vacuity examples -/

/-- Concrete example: a column equality at an `eqIsKeyEq` type is error-free. -/
example [LawfulDialect D] (t : D.Ty) (ht : D.eqIsKeyEq t = true) (s : Schema D) :
    Expr.ErrorFree (D := D) []
      (.eq (.var (.here .here)) (.lit none) : Expr D [.row (t :: s)] D.boolTy) :=
  Expr.errorFree_sound (by simp only [Expr.errorFree, ht, Bool.and_self])

/-- Concrete example: every Core expression is deterministic. -/
example (s : Schema D) :
    Expr.Deterministic (D := D) [] (.lit (some (D.ofBool true)) : Expr D [.row s] D.boolTy) :=
  Expr.deterministic_core [] _

/-- Concrete example: a `DISTINCT` over a filter with an `IS NULL` predicate on a
base table cannot fail. -/
example [LawfulDialect D] (u : D.Ty) :
    Plan.ErrorFree (D := D) (Γ := []) []
      (.distinct (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))) :=
  Plan.errorFree_sound rfl

/-- Concrete example: `COALESCE(x, c)` with a non-`NULL` literal `c` is never
`NULL`, whatever is known about `x`. -/
example [LawfulDialect D] (M : Model D) (u : D.Ty) (c : D.Val u) (r : Row D [u]) :
    .ok none ∉ evalE M (.row r .nil) (.coalesce (.var (.here .here)) (.lit (some c))) :=
  Expr.notNull_sound M (nonNull := fun _ => false) (fun _ hv => by cases hv) rfl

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

/-- Concrete example: `x IS NOT DISTINCT FROM NULL` respects key equality in
every dialect, with no flag consulted. -/
example [LawfulDialect D] (u : D.Ty) (s : Schema D) :
    Expr.RespectsKeys (D := D) (Γ := [.row (u :: s)]) []
      (.notDistinct (.var (.here .here)) (.lit none)) :=
  Expr.respectsKeys_sound rfl

/-- Concrete example: a list of a column and a literal respects key equality. -/
example [LawfulDialect D] (u : D.Ty) (s : Schema D) :
    Exprs.RespectsKeys (D := D) (Γ := [.row (u :: s)]) []
      (.cons (.var (.here .here)) (.cons (.lit (none : Option (D.Val u))) .nil)) :=
  Exprs.respectsKeys_sound rfl

end Sqlemma
