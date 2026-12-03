module

public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Static
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.Lawful
public import Sqlemma.Core.OuterJoin

/-!
# Soundness of `errorFree`, and determinism of Core expressions

The `errorFree` analysis of `Analyses/Static.lean` implies the semantic
properties of `Analyses/Property.lean` (`SPEC.md` §7): `Expr.errorFree_sound`,
`Exprs.errorFree_sound`, `Plan.errorFree_sound`, and `Exprs.errorFreeExcept_sound`
for the check projection pruning uses.

Also here: every Core expression and expression list is deterministic
(`Expr.deterministic_core`, `Exprs.deterministic_core`). That has no analysis
until the M2 `deterministic` analysis on plans; its proof is the same induction
as the one for errors, with `Outcomes.subsingleton_bind` and
`Outcomes.subsingleton_both` in place of `Outcomes.error_not_mem_bind` and
`Outcomes.error_not_mem_both`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Soundness of `errorFree` -/

mutual

/-- If `e.errorFree = true`, then `evalE M ρ e` never contains `.error ()`. -/
theorem evalE_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.errorFree = true → .error () ∉ evalE M ρ e
  | _, .var _, _ => Outcomes.error_not_mem_pure _
  | _, .lit _, _ => Outcomes.error_not_mem_pure _
  | _, .call f es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs _ herr => by
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
      exact LawfulDialect.opErrorFree_spec f h.1 M.env xs herr.symm
  | _, .and a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .or a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .not a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .ite c a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ c h.1.1) fun x _ => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h.1) fun x _ => ?_
    cases x with
    | some _ => exact Outcomes.error_not_mem_pure _
    | none => exact evalE_errorFree M ρ b h.2
  | _, .isNull a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .eq (t := t) a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1.2) (evalE_errorFree M ρ b h.2)
      fun x y _ _ => ?_
    cases x with
    | none => exact Outcomes.error_not_mem_pure _
    | some vx =>
      cases y with
      | none => exact Outcomes.error_not_mem_pure _
      | some vy =>
        simp only [LawfulDialect.eqIsKeyEq_spec t h.1.1 vx vy, Except.map, Outcomes.ofExcept,
          Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
  | _, .notDistinct a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- If `es.errorFree = true`, then `evalEs M ρ es` never contains `.error ()`. -/
theorem evalEs_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.errorFree = true → .error () ∉ evalEs M ρ es
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons e es, h => by
    simp only [Exprs.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ e h.1) (evalEs_errorFree M ρ es h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

end

private theorem evalAggCall_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) (h : c.errorFree = true) :
    .error () ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, heq⟩
  exact LawfulDialect.aggErrorFree_spec c.op h env xs heq.symm

private theorem evalAggCalls_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    aggs.errorFree = true → .error () ∉ evalAggCalls env aggs grp
  | _, .nil, _, _ => Outcomes.error_not_mem_pure _
  | _, .cons c cs, grp, h => by
    simp only [AggCalls.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both
      (evalAggCall_errorFree env c grp h.1)
      (evalAggCalls_errorFree env cs grp h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

mutual

/-- If `p.errorFree = true`, then `eval M ρ p` never contains `.error ()`. -/
theorem eval_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.errorFree = true → .error () ∉ eval M ρ p
  | _, .scan _, _ => Outcomes.error_not_mem_pure _
  | _, .values rs, h => evalRows_errorFree M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagFilter fun r =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2)
  | _, .project p es, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagMap fun r => evalEs_errorFree M (.row r ρ) es h.2
  | _, .distinct p, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun b _ =>
      error_not_mem_distinctOutcomes b
  | _, .join .inner l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1) (eval_errorFree M ρ r h.1.2)
      fun _ _ _ _ => error_not_mem_evalBagFilter fun xy =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row xy ρ) c h.2)
  | _, .join .left l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin false bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .full l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin true bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .setOp .union all l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun bl br _ _ => ?_
    cases all with
    | true => exact Outcomes.error_not_mem_pure _
    | false => exact error_not_mem_distinctOutcomes _
  | _, .setOp .intersect _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .setOp .except _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .limit p _ _ _, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun _ _ ⟨_, _, _, heq⟩ => by cases heq
  | _, .aggregate p .scalar aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs b h.2)
  | _, .aggregate p (.keys cols) aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    simp only [eval]
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_bind (error_not_mem_distinctOutcomes _) fun reps _ =>
        error_not_mem_evalBagMap fun kv =>
          Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs _ h.2)

/-- If `rs.errorFree = true`, then `evalRows M ρ rs` never contains `.error ()`. -/
theorem evalRows_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.errorFree = true → .error () ∉ evalRows M ρ rs
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons es rs, h => by
    simp only [Rows.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalEs_errorFree M ρ es h.1)
      (evalRows_errorFree M ρ rs h.2) (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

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

/-- Soundness of `AggCalls.errorFree`: an aggregate call list that is
statically error-free satisfies `AggCalls.ErrorFree` (`SPEC.md` §7). -/
theorem AggCalls.errorFree_sound [LawfulDialect D] {s as : Schema D}
    {aggs : AggCalls D s as} (h : aggs.errorFree = true) : AggCalls.ErrorFree aggs :=
  fun env grp => evalAggCalls_errorFree env aggs grp h

/-- Soundness of `Plan.errorFree`: no evaluation of a statically error-free plan
yields `.error ()`, under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.errorFree = true) : Plan.ErrorFree C p :=
  fun M _ ρ => eval_errorFree M ρ p h

/-- `Exprs.errorFreeExcept` reads true only if every expression at a column `keep`
rejects is statically error-free. -/
private theorem Exprs.errorFree_get_of_errorFreeExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.errorFreeExcept keep = true → {t : D.Ty} → (c : Col ts t) → keep c = false →
    (es.get c).errorFree = true
  | _, .cons e _, _, h, _, .here, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true,
      false_or] at h
    exact h.1
  | _, .cons _ es, _, h, _, .there c, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true] at h
    exact Exprs.errorFree_get_of_errorFreeExcept es h.2 c hc

/-- Soundness of `Exprs.errorFreeExcept`: every expression at a column `keep`
rejects cannot fail. -/
theorem Exprs.errorFreeExcept_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} {keep : {t : D.Ty} → Col ts t → Bool}
    (h : es.errorFreeExcept keep = true) {t : D.Ty} (c : Col ts t) (hc : keep c = false) :
    Expr.ErrorFree C (es.get c) :=
  Expr.errorFree_sound (Exprs.errorFree_get_of_errorFreeExcept es h c hc)

/-! ## Determinism of Core expressions -/

mutual

/-- Every Core (M1) scalar expression has at most one outcome under `evalE`. -/
theorem evalE_subsingleton (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → (evalE M ρ e).Subsingleton
  | _, .var _ => Set.subsingleton_singleton
  | _, .lit _ => Set.subsingleton_singleton
  | _, .call _ es =>
    Outcomes.subsingleton_bind (evalEs_subsingleton M ρ es) (fun _ => Set.subsingleton_singleton)
  | _, .and a b =>
    Outcomes.subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)
  | _, .or a b =>
    Outcomes.subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)
  | _, .not a =>
    Outcomes.subsingleton_bind (evalE_subsingleton M ρ a) (fun _ => Set.subsingleton_singleton)
  | _, .ite c a b =>
    Outcomes.subsingleton_bind (evalE_subsingleton M ρ c) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact evalE_subsingleton M ρ a
      · simp only [hx, ↓reduceIte]; exact evalE_subsingleton M ρ b
  | _, .coalesce a b =>
    Outcomes.subsingleton_bind (evalE_subsingleton M ρ a) fun x => by
      cases x with
      | some _ => exact Set.subsingleton_singleton
      | none => exact evalE_subsingleton M ρ b
  | _, .isNull a =>
    Outcomes.subsingleton_bind (evalE_subsingleton M ρ a) (fun _ => Set.subsingleton_singleton)
  | _, .eq a b =>
    Outcomes.subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b) fun x y => by
      cases x <;> cases y <;> exact Set.subsingleton_singleton
  | _, .notDistinct a b =>
    Outcomes.subsingleton_both (evalE_subsingleton M ρ a) (evalE_subsingleton M ρ b)
      (fun _ _ => Set.subsingleton_singleton)

/-- Every Core (M1) expression list has at most one outcome under `evalEs`. -/
theorem evalEs_subsingleton (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → (evalEs M ρ es).Subsingleton
  | _, .nil => Set.subsingleton_singleton
  | _, .cons e es =>
    Outcomes.subsingleton_both (evalE_subsingleton M ρ e) (evalEs_subsingleton M ρ es)
      (fun _ _ => Set.subsingleton_singleton)

end

/-- Every Core (M1) expression is semantically deterministic under any constraints `C`. -/
theorem Expr.deterministic_core (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Expr.Deterministic C e :=
  fun M _ ρ => evalE_subsingleton M ρ e

/-- Every Core (M1) expression list is semantically deterministic under any constraints `C`. -/
theorem Exprs.deterministic_core (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Exprs.Deterministic C es :=
  fun M _ ρ => evalEs_subsingleton M ρ es

/-! ## Non-vacuity examples

The example of a column equality, which is error-free only at a type with
`eqIsKeyEq`, is in `Dialects/PostgresLawful.lean`, where a concrete dialect
discharges the flag. -/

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

end Sqlemma
