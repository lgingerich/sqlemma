module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.Lawful

/-!
# Soundness of static analyses

Semantic properties corresponding to the computable analyses of
`Analyses/Static.lean` (`SPEC.md` §7), together with soundness theorems proving
that each computable analysis implies its semantic property under `eval`.

Currently provides `Expr.ErrorFree`, `Exprs.ErrorFree`, `Expr.Deterministic`,
`Exprs.Deterministic`, soundness of `Expr.errorFree`, and determinism of Core
expressions. Plan-level analyses arrive in M1 Step 5.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Semantic expression properties -/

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

/-! ## Outcome helpers -/

private theorem error_not_mem_pure {α : Type} (a : α) :
    .error () ∉ Outcomes.pure a := by
  intro h
  simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h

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

/-! ## Soundness of `Expr.errorFree` -/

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

end Sqlemma
