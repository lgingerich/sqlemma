module

public import Sqlemma.Laws.Eval
public import Sqlemma.Laws.Rule
public import Sqlemma.Rewrite.Boolean

/-!
# Boolean, `CASE` and `COALESCE` laws and rule soundness

The Boolean laws of M1 step 6 (`SPEC.md` §6.5, §12): commutativity,
associativity and idempotence of `and` and `or`; De Morgan; double negation;
units and zeros; `ite` on a literal and with equal branches; `coalesce` with
`NULL`, with itself, reassociated and with a non-`NULL` first operand; and
`isNull` of a non-`NULL` expression. Then the soundness of each rule of
`Rewrite/Boolean.lean`.

Each law is stated at the strongest relation that holds. Laws whose rewrite
drops an operand that the original evaluates (the zeros, `ite_self`,
`isNull_notNull`) are `Equiv` when that operand cannot fail and
`RefinesRemoveErr` otherwise, and are stated twice.

No law here uses the determinism of Core expressions: each is proved from the
`Outcomes` algebra, with `evalE_nonempty` for the `RefinesRemoveErr` forms, so it
survives the non-deterministic expressions of M3 unchanged.

The laws live in namespace `Sqlemma.Expr` (`Expr.and_comm`, ...), so that they
do not shadow the root lemmas of the same names.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Per-valuation lemmas -/

/-- For one model and valuation: if `a` can neither be `NULL`, fail, nor diverge,
then `a IS NULL` evaluates exactly as the literal `FALSE`. The core of
`Expr.isNull_notNull`, stated per valuation so that a plan-level rule can
supply what it knows about the current row. -/
theorem evalE_isNull_eq_false [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    {a : Expr D Γ t} (hnull : .ok none ∉ evalE M ρ a) (herr : .err ∉ evalE M ρ a)
    (hdiv : .diverge ∉ evalE M ρ a) :
    evalE M ρ (.isNull a) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE]
  ext r
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨x, hx, hr⟩)
    · exact absurd h herr
    · exact absurd h hdiv
    · cases x with
      | none => exact absurd hx hnull
      | some _ => exact hr
  · intro hr
    obtain ⟨r₀, hr₀⟩ := evalE_nonempty M ρ a
    cases r₀ with
    | err => exact absurd hr₀ herr
    | diverge => exact absurd hr₀ hdiv
    | ok x =>
      cases x with
      | none => exact absurd hr₀ hnull
      | some v => exact Or.inr (Or.inr ⟨some v, hr₀, hr⟩)

private theorem evalE_and_false [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .err ∉ evalE M ρ a) (hd : .diverge ∉ evalE M ρ a) :
    evalE M ρ (.and a (.lit (some (D.ofBool false)))) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneAnd_false]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h hd

private theorem evalE_false_and [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .err ∉ evalE M ρ a) (hd : .diverge ∉ evalE M ρ a) :
    evalE M ρ (.and (.lit (some (D.ofBool false))) a) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE, Outcomes.both_pure_left, truthOf_ofBool, kleeneAnd_comm (some false),
    kleeneAnd_false]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h hd

private theorem evalE_or_true [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .err ∉ evalE M ρ a) (hd : .diverge ∉ evalE M ρ a) :
    evalE M ρ (.or a (.lit (some (D.ofBool true)))) = evalE M ρ (.lit (some (D.ofBool true))) := by
  simp only [evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneOr_true]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h hd

private theorem evalE_true_or [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .err ∉ evalE M ρ a) (hd : .diverge ∉ evalE M ρ a) :
    evalE M ρ (.or (.lit (some (D.ofBool true))) a) = evalE M ρ (.lit (some (D.ofBool true))) := by
  simp only [evalE, Outcomes.both_pure_left, truthOf_ofBool, kleeneOr_comm (some true),
    kleeneOr_true]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h hd

private theorem evalE_ite_self [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    {c : Expr D Γ D.boolTy} (a : Expr D Γ t) (h : .err ∉ evalE M ρ c)
    (hd : .diverge ∉ evalE M ρ c) :
    evalE M ρ (.ite c a a) = evalE M ρ a := by
  simp only [evalE, ite_self]
  exact Outcomes.bind_const (evalE_nonempty M ρ c) h hd

/-! ## Laws -/

namespace Expr

/-- `a AND b` and `b AND a` are equivalent: both operands are evaluated either way. -/
theorem and_comm {C : List (Constraint D)} {Γ : Ctx D} (a b : Expr D Γ D.boolTy) :
    Equiv C (.and a b) (.and b a) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  rw [Outcomes.both_comm]
  simp only [kleeneAnd_comm]

/-- `a OR b` and `b OR a` are equivalent. -/
theorem or_comm {C : List (Constraint D)} {Γ : Ctx D} (a b : Expr D Γ D.boolTy) :
    Equiv C (.or a b) (.or b a) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  rw [Outcomes.both_comm]
  simp only [kleeneOr_comm]

/-- `(a AND b) AND c` and `a AND (b AND c)` are equivalent. -/
theorem and_assoc [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a b c : Expr D Γ D.boolTy) :
    Equiv C (.and (.and a b) c) (.and a (.and b c)) := by
  intro M _ ρ
  simp only [evalE]
  refine Outcomes.Rel.both_assoc (evalE_nonempty M ρ a) (evalE_nonempty M ρ b)
    (evalE_nonempty M ρ c) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
    (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
    fun _ _ _ => ?_
  simp only [Outcomes.Rel, Outcomes.bind_pure, truthOf_ofTruth, kleeneAnd_assoc]

/-- `(a OR b) OR c` and `a OR (b OR c)` are equivalent. -/
theorem or_assoc [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a b c : Expr D Γ D.boolTy) :
    Equiv C (.or (.or a b) c) (.or a (.or b c)) := by
  intro M _ ρ
  simp only [evalE]
  refine Outcomes.Rel.both_assoc (evalE_nonempty M ρ a) (evalE_nonempty M ρ b)
    (evalE_nonempty M ρ c) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
    (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.error_not_mem_pure _)
    (fun _ _ _ _ _ => Outcomes.diverge_not_mem_pure _)
    fun _ _ _ => ?_
  simp only [Outcomes.Rel, Outcomes.bind_pure, truthOf_ofTruth, kleeneOr_assoc]

/-- `a AND (b AND c)` and `b AND (a AND c)` are equivalent. -/
theorem and_swap [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a b c : Expr D Γ D.boolTy) :
    Equiv C (.and a (.and b c)) (.and b (.and a c)) :=
  fun M hM ρ =>
    ((and_assoc (C := C) a b c M hM ρ).symm.trans
      (and_congr (and_comm (C := C) a b) (Expr.Rel.refl .equiv C c) M hM ρ)).trans
      (and_assoc (C := C) b a c M hM ρ)

/-- `a OR (b OR c)` and `b OR (a OR c)` are equivalent. -/
theorem or_swap [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a b c : Expr D Γ D.boolTy) :
    Equiv C (.or a (.or b c)) (.or b (.or a c)) :=
  fun M hM ρ =>
    ((or_assoc (C := C) a b c M hM ρ).symm.trans
      (or_congr (or_comm (C := C) a b) (Expr.Rel.refl .equiv C c) M hM ρ)).trans
      (or_assoc (C := C) b a c M hM ρ)

/-- `a = b` and `b = a` are equivalent whenever `=` coincides with grouping-key
equality at type `t` (`D.eqIsKeyEq t = true`). -/
theorem eq_comm [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (ht : D.eqIsKeyEq t = true) (a b : Expr D Γ t) :
    Equiv C (.eq a b) (.eq b a) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  rw [Outcomes.both_comm]
  congr 1; funext x y
  cases x with
  | none => cases y <;> rfl
  | some vx =>
    cases y with
    | none => rfl
    | some vy =>
      dsimp only
      rw [LawfulDialect.eqIsKeyEq_spec t ht vy vx, LawfulDialect.eqIsKeyEq_spec t ht vx vy]
      have h : (@decide (D.gkey t vy = D.gkey t vx) (D.keyDecEq t _ _)) =
          (@decide (D.gkey t vx = D.gkey t vy) (D.keyDecEq t _ _)) :=
        decide_eq_decide.mpr _root_.eq_comm
      rw [h]

/-- `a IS NOT DISTINCT FROM b` and `b IS NOT DISTINCT FROM a` are unconditionally
equivalent. -/
theorem notDistinct_comm {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a b : Expr D Γ t) :
    Equiv C (.notDistinct a b) (.notDistinct b a) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  rw [Outcomes.both_comm]
  congr 1; funext x y
  cases x with
  | none => cases y <;> rfl
  | some vx =>
    cases y with
    | none => rfl
    | some vy =>
      simp only [Row.keyEqVal]
      have h : (@decide (D.gkey t vy = D.gkey t vx) (D.keyDecEq t _ _)) =
          (@decide (D.gkey t vx = D.gkey t vy) (D.keyDecEq t _ _)) :=
        decide_eq_decide.mpr _root_.eq_comm
      rw [h]

/-- `a AND a` and `a` are equivalent. This holds for any outcome set of `a`,
since the two evaluations of `a` may differ and Kleene `AND` returns one of
them. -/
theorem and_self [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.and a a) a := by
  intro M _ ρ
  refine (Outcomes.both_self _ (fun x y => ofTruth (kleeneAnd (truthOf x) (truthOf y)))
    (fun x y => ?_) (fun x => ?_)).symm
  · rcases kleeneAnd_eq_or_eq (truthOf x) (truthOf y) with h | h <;>
      simp only [h, ofTruth_truthOf, true_or, or_true]
  · simp only [kleeneAnd_self, ofTruth_truthOf]

/-- `a OR a` and `a` are equivalent, for any outcome set of `a`. -/
theorem or_self [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.or a a) a := by
  intro M _ ρ
  refine (Outcomes.both_self _ (fun x y => ofTruth (kleeneOr (truthOf x) (truthOf y)))
    (fun x y => ?_) (fun x => ?_)).symm
  · rcases kleeneOr_eq_or_eq (truthOf x) (truthOf y) with h | h <;>
      simp only [h, ofTruth_truthOf, true_or, or_true]
  · simp only [kleeneOr_self, ofTruth_truthOf]

/-- De Morgan: `NOT (a AND b)` and `NOT a OR NOT b` are equivalent. -/
theorem not_and [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a b : Expr D Γ D.boolTy) :
    Equiv C (.not (.and a b)) (.or (.not a) (.not b)) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_pure_comp, Outcomes.map_both, Outcomes.map_pure,
    Outcomes.both_map_left, Outcomes.both_map_right, truthOf_ofTruth, not_kleeneAnd]

/-- De Morgan: `NOT (a OR b)` and `NOT a AND NOT b` are equivalent. -/
theorem not_or [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a b : Expr D Γ D.boolTy) :
    Equiv C (.not (.or a b)) (.and (.not a) (.not b)) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_pure_comp, Outcomes.map_both, Outcomes.map_pure,
    Outcomes.both_map_left, Outcomes.both_map_right, truthOf_ofTruth, not_kleeneOr]

/-- `NOT NOT a` and `a` are equivalent. -/
theorem not_not [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.not (.not a)) a := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_assoc, Outcomes.bind_pure]
  refine (Outcomes.bind_eq_self fun x _ => ?_).symm
  cases x with
  | none => rfl
  | some v =>
    simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool, Bool.not_not,
      LawfulDialect.ofBool_toBool]

/-- `a AND TRUE` and `a` are equivalent. -/
theorem and_true [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.and a (.lit (some (D.ofBool true)))) a := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneAnd_true,
    ofTruth_truthOf]
  exact (Outcomes.bind_eq_self fun _ _ => rfl).symm

/-- `TRUE AND a` and `a` are equivalent. -/
theorem true_and [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.and (.lit (some (D.ofBool true))) a) a :=
  Expr.Rel.trans (and_comm _ _) (and_true a)

/-- `a OR FALSE` and `a` are equivalent. -/
theorem or_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.or a (.lit (some (D.ofBool false)))) a := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneOr_false,
    ofTruth_truthOf]
  exact (Outcomes.bind_eq_self fun _ _ => rfl).symm

/-- `FALSE OR a` and `a` are equivalent. -/
theorem false_or [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    Equiv C (.or (.lit (some (D.ofBool false))) a) a :=
  Expr.Rel.trans (or_comm _ _) (or_false a)

/-- `a AND FALSE` and `FALSE` are equivalent when `a` cannot fail or diverge. -/
theorem and_false_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) (ht : Terminates C a) :
    Equiv C (.and a (.lit (some (D.ofBool false)))) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_and_false M ρ (ha M hM ρ) (ht M hM ρ)).symm

/-- `a AND FALSE → FALSE` is an error-removing refinement when `a` terminates:
`a` is no longer evaluated, so its SQL runtime error goes. -/
theorem and_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy)
    (ht : Terminates C a) :
    RefinesRemoveErr C (.and a (.lit (some (D.ofBool false)))) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err (fun h => (evalE_and_false M ρ h (ht M hM ρ)).symm)
    (Outcomes.error_mem_both_left ⟨_, rfl⟩) (Or.inl rfl)

/-- `FALSE AND a` and `FALSE` are equivalent when `a` cannot fail or diverge. -/
theorem false_and_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) (ht : Terminates C a) :
    Equiv C (.and (.lit (some (D.ofBool false))) a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_false_and M ρ (ha M hM ρ) (ht M hM ρ)).symm

/-- `FALSE AND a → FALSE` is an error-removing refinement when `a` terminates. -/
theorem false_and [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy)
    (ht : Terminates C a) :
    RefinesRemoveErr C (.and (.lit (some (D.ofBool false))) a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err (fun h => (evalE_false_and M ρ h (ht M hM ρ)).symm)
    (Outcomes.error_mem_both_right ⟨_, rfl⟩) (Or.inl rfl)

/-- `a OR TRUE` and `TRUE` are equivalent when `a` cannot fail or diverge. -/
theorem or_true_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) (ht : Terminates C a) :
    Equiv C (.or a (.lit (some (D.ofBool true)))) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => (evalE_or_true M ρ (ha M hM ρ) (ht M hM ρ)).symm

/-- `a OR TRUE → TRUE` is an error-removing refinement when `a` terminates. -/
theorem or_true [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy)
    (ht : Terminates C a) :
    RefinesRemoveErr C (.or a (.lit (some (D.ofBool true)))) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err (fun h => (evalE_or_true M ρ h (ht M hM ρ)).symm)
    (Outcomes.error_mem_both_left ⟨_, rfl⟩) (Or.inl rfl)

/-- `TRUE OR a` and `TRUE` are equivalent when `a` cannot fail or diverge. -/
theorem true_or_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) (ht : Terminates C a) :
    Equiv C (.or (.lit (some (D.ofBool true))) a) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => (evalE_true_or M ρ (ha M hM ρ) (ht M hM ρ)).symm

/-- `TRUE OR a → TRUE` is an error-removing refinement when `a` terminates. -/
theorem true_or [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy)
    (ht : Terminates C a) :
    RefinesRemoveErr C (.or (.lit (some (D.ofBool true))) a) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err (fun h => (evalE_true_or M ρ h (ht M hM ρ)).symm)
    (Outcomes.error_mem_both_right ⟨_, rfl⟩) (Or.inl rfl)

/-- `CASE WHEN v THEN a ELSE b END` on a literal condition `v` is equivalent to
`a` if `v` is `TRUE`, and to `b` if it is `FALSE` or `NULL`. -/
theorem ite_lit {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (v : Option (D.Val D.boolTy)) (a b : Expr D Γ t) :
    Equiv C (.ite (.lit v) a b) (if truthOf v = some true then a else b) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_pure]
  split <;> rfl

/-- `CASE WHEN c THEN a ELSE a END` and `a` are equivalent when `c` cannot fail or diverge. -/
theorem ite_self_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (c : Expr D Γ D.boolTy) (a : Expr D Γ t) (hc : ErrorFree C c) (ht : Terminates C c) :
    Equiv C (.ite c a a) a :=
  fun M hM ρ => (evalE_ite_self M ρ a (hc M hM ρ) (ht M hM ρ)).symm

/-- `CASE WHEN c THEN a ELSE a END → a` is an error-removing refinement when `c`
terminates: `c` is no longer evaluated. -/
theorem ite_self [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (c : Expr D Γ D.boolTy) (a : Expr D Γ t) (ht : Terminates C c) :
    RefinesRemoveErr C (.ite c a a) a :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err (fun h => (evalE_ite_self M ρ a h (ht M hM ρ)).symm)
    (fun h => Or.inl ⟨rfl, h⟩) (Or.inl rfl)

/-- `COALESCE(NULL, b)` and `b` are equivalent. -/
theorem coalesce_null_left {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} (b : Expr D Γ t) :
    Equiv C (.coalesce (.lit none) b) b := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_pure]

/-- `COALESCE(a, NULL)` and `a` are equivalent. -/
theorem coalesce_null_right {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} (a : Expr D Γ t) :
    Equiv C (.coalesce a (.lit none)) a := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  refine (Outcomes.bind_eq_self fun x _ => ?_).symm
  cases x <;> rfl

/-- `COALESCE(a, a)` and `a` are equivalent, for any outcome set of `a`. -/
theorem coalesce_self {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} (a : Expr D Γ t) :
    Equiv C (.coalesce a a) a := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE]
  ext r
  constructor
  · intro hr
    cases r with
    | err => exact Or.inl ⟨rfl, hr⟩
    | diverge => exact Or.inr (Or.inl ⟨rfl, hr⟩)
    | ok x =>
      cases x with
      | none => exact Or.inr (Or.inr ⟨none, hr, hr⟩)
      | some v => exact Or.inr (Or.inr ⟨some v, hr, rfl⟩)
  · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨x, hx, hr⟩)
    · exact herr
    · exact hdiv
    · cases x with
      | none => exact hr
      | some v =>
        change r = .ok (some v) at hr
        rw [hr]; exact hx

/-- `COALESCE(COALESCE(a, b), c)` and `COALESCE(a, COALESCE(b, c))` are
equivalent. -/
theorem coalesce_assoc {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} (a b c : Expr D Γ t) :
    Equiv C (.coalesce (.coalesce a b) c) (.coalesce a (.coalesce b c)) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_assoc]
  congr 1
  funext x
  cases x with
  | none => rfl
  | some v => rw [Outcomes.bind_pure]

/-- `COALESCE(a, b)` and `a` are equivalent when `a` is never `NULL`: `b` is then
never evaluated, so it may fail. -/
theorem coalesce_notNull {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a b : Expr D Γ t) (ha : NotNull C a) :
    Equiv C (.coalesce a b) a := by
  intro M hM ρ
  simp only [Outcomes.Rel, evalE]
  refine (Outcomes.bind_eq_self fun x hx => ?_).symm
  cases x with
  | none => exact absurd hx (ha M hM ρ)
  | some _ => rfl

/-- `a IS NULL` and `FALSE` are equivalent when `a` is never `NULL`, cannot fail,
and terminates. -/
theorem isNull_notNull_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a : Expr D Γ t) (ha : NotNull C a) (he : ErrorFree C a) (ht : Terminates C a) :
    Equiv C (.isNull a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_isNull_eq_false M ρ (ha M hM ρ) (he M hM ρ) (ht M hM ρ)).symm

/-- `a IS NULL → FALSE` is an error-removing refinement when `a` is never `NULL`
and terminates: `a` is no longer evaluated. -/
theorem isNull_notNull [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a : Expr D Γ t) (ha : NotNull C a) (ht : Terminates C a) :
    RefinesRemoveErr C (.isNull a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => Outcomes.Rel.of_eq_of_err
    (fun h => (evalE_isNull_eq_false M ρ (ha M hM ρ) h (ht M hM ρ)).symm)
    (fun h => Or.inl ⟨rfl, h⟩) (Or.inl rfl)

end Expr

/-! ## Rule soundness -/

/-- Soundness of `andComm`. -/
theorem andComm_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    {g : Guarantee} (h : andComm e = some (e', g)) : Expr.Rel g C e e' := by
  unfold andComm at h
  split at h
  · cases h; exact Expr.and_comm _ _
  · cases h

/-- Soundness of `orComm`. -/
theorem orComm_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    {g : Guarantee} (h : orComm e = some (e', g)) : Expr.Rel g C e e' := by
  unfold orComm at h
  split at h
  · cases h; exact Expr.or_comm _ _
  · cases h

/-- Soundness of `andAssoc`. -/
theorem andAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : andAssoc e = some (e', g)) : Expr.Rel g C e e' := by
  unfold andAssoc at h
  split at h
  · cases h; exact Expr.and_assoc _ _ _
  · cases h

/-- Soundness of `orAssoc`. -/
theorem orAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : orAssoc e = some (e', g)) : Expr.Rel g C e e' := by
  unfold orAssoc at h
  split at h
  · cases h; exact Expr.or_assoc _ _ _
  · cases h

/-- Soundness of `andSwap`. -/
theorem andSwap_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : andSwap e = some (e', g)) : Expr.Rel g C e e' := by
  unfold andSwap at h
  split at h
  · cases h; exact Expr.and_swap _ _ _
  · cases h

/-- Soundness of `orSwap`. -/
theorem orSwap_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : orSwap e = some (e', g)) : Expr.Rel g C e e' := by
  unfold orSwap at h
  split at h
  · cases h; exact Expr.or_swap _ _ _
  · cases h

/-- Soundness of `eqComm`. -/
theorem eqComm_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : eqComm e = some (e', g)) : Expr.Rel g C e e' := by
  unfold eqComm at h
  split at h
  · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact Expr.eq_comm ht _ _
  · cases h

/-- Soundness of `notDistinctComm`. -/
theorem notDistinctComm_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : notDistinctComm e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold notDistinctComm at h
  split at h
  · cases h; exact Expr.notDistinct_comm _ _
  · cases h

/-- Soundness of `notAnd`. -/
theorem notAnd_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : notAnd e = some (e', g)) : Expr.Rel g C e e' := by
  unfold notAnd at h
  split at h
  · cases h; exact Expr.not_and _ _
  · cases h

/-- Soundness of `notOr`. -/
theorem notOr_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : notOr e = some (e', g)) : Expr.Rel g C e e' := by
  unfold notOr at h
  split at h
  · cases h; exact Expr.not_or _ _
  · cases h

/-- Soundness of `notNot`. -/
theorem notNot_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : notNot e = some (e', g)) : Expr.Rel g C e e' := by
  unfold notNot at h
  split at h
  · cases h; exact Expr.not_not _
  · cases h

/-- Soundness of `andTrue`. -/
theorem andTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : andTrue e = some (e', g)) : Expr.Rel g C e e' := by
  unfold andTrue at h
  split at h
  · split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.and_true _
    · obtain ⟨ha, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      obtain rfl := Expr.eq_lit_of_boolLit? ha; exact Expr.true_and _
  · cases h

/-- Soundness of `orFalse`. -/
theorem orFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : orFalse e = some (e', g)) : Expr.Rel g C e e' := by
  unfold orFalse at h
  split at h
  · split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.or_false _
    · obtain ⟨ha, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      obtain rfl := Expr.eq_lit_of_boolLit? ha; exact Expr.false_or _
  · cases h

/-- Soundness of `andFalse`. -/
theorem andFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : andFalse e = some (e', g)) : Expr.Rel g C e e' := by
  unfold andFalse at h
  split at h
  · rename_i a b
    split at h
    · rename_i hb
      obtain rfl := Expr.eq_lit_of_boolLit? hb
      split at h
      · rename_i ha; cases h
        exact Expr.and_false_equiv a (Expr.errorFree_sound ha)
          (Expr.terminates_sound (a.errorFree_terminates ha))
      · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact Expr.and_false a (Expr.terminates_sound ht)
    · split at h
      · rename_i ha
        obtain rfl := Expr.eq_lit_of_boolLit? ha
        split at h
        · rename_i hb; cases h
          exact Expr.false_and_equiv b (Expr.errorFree_sound hb)
            (Expr.terminates_sound (b.errorFree_terminates hb))
        · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          exact Expr.false_and b (Expr.terminates_sound ht)
      · cases h
  · cases h

/-- Soundness of `orTrue`. -/
theorem orTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : orTrue e = some (e', g)) : Expr.Rel g C e e' := by
  unfold orTrue at h
  split at h
  · rename_i a b
    split at h
    · rename_i hb
      obtain rfl := Expr.eq_lit_of_boolLit? hb
      split at h
      · rename_i ha; cases h
        exact Expr.or_true_equiv a (Expr.errorFree_sound ha)
          (Expr.terminates_sound (a.errorFree_terminates ha))
      · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact Expr.or_true a (Expr.terminates_sound ht)
    · split at h
      · rename_i ha
        obtain rfl := Expr.eq_lit_of_boolLit? ha
        split at h
        · rename_i hb; cases h
          exact Expr.true_or_equiv b (Expr.errorFree_sound hb)
            (Expr.terminates_sound (b.errorFree_terminates hb))
        · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          exact Expr.true_or b (Expr.terminates_sound ht)
      · cases h
  · cases h

/-- Soundness of `iteLit`. -/
theorem iteLit_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    {g : Guarantee} (h : iteLit e = some (e', g)) : Expr.Rel g C e e' := by
  unfold iteLit at h
  split at h
  · cases h; exact Expr.ite_lit _ _ _
  · cases h

/-- Soundness of `coalesceNull`. -/
theorem coalesceNull_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    {g : Guarantee} (h : coalesceNull e = some (e', g)) : Expr.Rel g C e e' := by
  unfold coalesceNull at h
  split at h
  · split at h
    · cases h; obtain rfl := Expr.eq_lit_none_of_isNullLit ‹_›; exact Expr.coalesce_null_left _
    · obtain ⟨hb, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      obtain rfl := Expr.eq_lit_none_of_isNullLit hb; exact Expr.coalesce_null_right _
  · cases h

/-- Soundness of `coalesceAssoc`. -/
theorem coalesceAssoc_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    {g : Guarantee} (h : coalesceAssoc e = some (e', g)) : Expr.Rel g C e e' := by
  unfold coalesceAssoc at h
  split at h
  · cases h; exact Expr.coalesce_assoc _ _ _
  · cases h

/-- Soundness of `coalesceNotNull`. -/
theorem coalesceNotNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : coalesceNotNull e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold coalesceNotNull at h
  split at h
  · obtain ⟨ha, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact Expr.coalesce_notNull _ _ (Expr.notNull_sound ha)
  · cases h

/-- Soundness of `isNullNotNull`. -/
theorem isNullNotNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : isNullNotNull e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold isNullNotNull at h
  split at h
  · rename_i a
    split at h
    · rename_i ha
      split at h
      · rename_i he; cases h
        exact Expr.isNull_notNull_equiv a (Expr.notNull_sound ha) (Expr.errorFree_sound he)
          (Expr.terminates_sound (a.errorFree_terminates he))
      · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact Expr.isNull_notNull a (Expr.notNull_sound ha) (Expr.terminates_sound ht)
    · cases h
  · cases h

/-- Soundness of `andSelf`. -/
theorem andSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : andSelf e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold andSelf at h
  split at h
  · obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨rfl, _⟩ := hcond
    exact Expr.and_self _
  · cases h

/-- Soundness of `orSelf`. -/
theorem orSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : orSelf e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold orSelf at h
  split at h
  · obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨rfl, _⟩ := hcond
    exact Expr.or_self _
  · cases h

/-- Soundness of `iteSelf`. -/
theorem iteSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : iteSelf e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold iteSelf at h
  split at h
  · rename_i c a b
    split at h
    · rename_i hab; subst hab
      split at h
      · rename_i hc; cases h
        exact Expr.ite_self_equiv c _ (Expr.errorFree_sound hc)
          (Expr.terminates_sound (c.errorFree_terminates hc))
      · obtain ⟨ht, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        exact Expr.ite_self c _ (Expr.terminates_sound ht)
    · cases h
  · cases h

/-- Soundness of `coalesceSelf`. -/
theorem coalesceSelf_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} {g : Guarantee} (h : coalesceSelf e = some (e', g)) :
    Expr.Rel g C e e' := by
  unfold coalesceSelf at h
  split at h
  · obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨rfl, _⟩ := hcond
    exact Expr.coalesce_self _
  · cases h

/-! ## Non-vacuity examples

Each law applied to concrete expressions over one Boolean column `x`, with its
side conditions discharged by the static analyses. -/

section Examples

variable [LawfulDialect D]

/-- The column of a one-column Boolean row, for the examples. -/
private abbrev x : Expr D [.row [D.boolTy]] D.boolTy := .var (.here .here)

/-- The literal `b`, for the examples. -/
private abbrev lit (b : Bool) : Expr D [.row [D.boolTy]] D.boolTy := .lit (some (D.ofBool b))

/-- No constraints, at the dialect of the examples. -/
private abbrev C₀ : List (Constraint D) := []

example : Expr.Equiv (C₀ (D := D)) (.and x (lit false)) (.and (lit false) x) :=
  Expr.and_comm _ _
example : Expr.Equiv (C₀ (D := D)) (.or x (.lit none)) (.or (.lit none) x) :=
  Expr.or_comm _ _
example : Expr.Equiv (C₀ (D := D)) (.and (.and x (.not x)) (.isNull x))
    (.and x (.and (.not x) (.isNull x))) :=
  Expr.and_assoc _ _ _
example : Expr.Equiv (C₀ (D := D)) (.or (.or x (.not x)) (.isNull x))
    (.or x (.or (.not x) (.isNull x))) :=
  Expr.or_assoc _ _ _
example : Expr.Equiv (C₀ (D := D)) (.and x (.and (.not x) (.isNull x)))
    (.and (.not x) (.and x (.isNull x))) :=
  Expr.and_swap _ _ _
example : Expr.Equiv (C₀ (D := D)) (.or x (.or (.not x) (.isNull x)))
    (.or (.not x) (.or x (.isNull x))) :=
  Expr.or_swap _ _ _
example (ht : D.eqIsKeyEq D.boolTy = true) :
    Expr.Equiv (C₀ (D := D)) (.eq x (lit true)) (.eq (lit true) x) :=
  Expr.eq_comm ht _ _
example : Expr.Equiv (C₀ (D := D)) (.notDistinct x (lit true)) (.notDistinct (lit true) x) :=
  Expr.notDistinct_comm _ _
example : Expr.Equiv (C₀ (D := D)) (.and x x) x := Expr.and_self _
example : Expr.Equiv (C₀ (D := D)) (.or x x) x := Expr.or_self _
example : Expr.Equiv (C₀ (D := D)) (.not (.and x (.isNull x)))
    (.or (.not x) (.not (.isNull x))) :=
  Expr.not_and _ _
example : Expr.Equiv (C₀ (D := D)) (.not (.or x (.isNull x)))
    (.and (.not x) (.not (.isNull x))) :=
  Expr.not_or _ _
example : Expr.Equiv (C₀ (D := D)) (.not (.not x)) x := Expr.not_not _
example : Expr.Equiv (C₀ (D := D)) (.and x (lit true)) x := Expr.and_true _
example : Expr.Equiv (C₀ (D := D)) (.and (lit true) x) x := Expr.true_and _
example : Expr.Equiv (C₀ (D := D)) (.or x (lit false)) x := Expr.or_false _
example : Expr.Equiv (C₀ (D := D)) (.or (lit false) x) x := Expr.false_or _
example : Expr.Equiv (C₀ (D := D)) (.and x (lit false)) (lit false) :=
  Expr.and_false_equiv _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.and x (lit false)) (lit false) :=
  Expr.and_false _ (Expr.terminates_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.and (lit false) x) (lit false) :=
  Expr.false_and_equiv _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.and (lit false) x) (lit false) :=
  Expr.false_and _ (Expr.terminates_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.or x (lit true)) (lit true) :=
  Expr.or_true_equiv _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.or x (lit true)) (lit true) :=
  Expr.or_true _ (Expr.terminates_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.or (lit true) x) (lit true) :=
  Expr.true_or_equiv _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.or (lit true) x) (lit true) :=
  Expr.true_or _ (Expr.terminates_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.ite (.lit none) x (.not x)) (.not x) :=
  Expr.ite_lit none _ _
example : Expr.Equiv (C₀ (D := D)) (.ite x (.not x) (.not x)) (.not x) :=
  Expr.ite_self_equiv _ _ (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.ite x (.not x) (.not x)) (.not x) :=
  Expr.ite_self _ _ (Expr.terminates_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.lit none) x) x := Expr.coalesce_null_left _
example : Expr.Equiv (C₀ (D := D)) (.coalesce x (.lit none)) x := Expr.coalesce_null_right _
example : Expr.Equiv (C₀ (D := D)) (.coalesce x x) x := Expr.coalesce_self _
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.coalesce x (.not x)) (lit true))
    (.coalesce x (.coalesce (.not x) (lit true))) :=
  Expr.coalesce_assoc _ _ _
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.isNull x) x) (.isNull x) :=
  Expr.coalesce_notNull _ _ (Expr.notNull_sound rfl)
example : Expr.Equiv (C₀ (D := D)) (.isNull (.isNull x)) (lit false) :=
  Expr.isNull_notNull_equiv _ (Expr.notNull_sound rfl) (Expr.errorFree_sound rfl)
    (Expr.terminates_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.isNull (.isNull x)) (lit false) :=
  Expr.isNull_notNull _ (Expr.notNull_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: the lift of `andTrue` fires inside a filter predicate on a
base table, and `Plan.rewriteExpr_sound` relates the result at `Equiv`. -/
example (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.filter (.scan t) (.and a (.lit (some (D.ofBool true))))) (.filter (.scan t) a) :=
  Plan.rewriteExpr_sound (r := andTrue) (fun _ _ _ h => andTrue_sound h)
    (by simp only [Plan.rewriteExpr, Expr.rewriteFirst, andTrue, Expr.boolLit?,
      LawfulDialect.toBool_ofBool, ↓reduceIte, Option.orElse, Option.map])

/-- Concrete example: the lift of `notNot` fires below the root, inside the second
conjunct of a filter predicate on a base table (neither the conjunction nor its
first conjunct, a literal, matches), and `Plan.rewriteExpr_sound` relates the
result at `Equiv`. -/
example (t : Table D) (b : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.filter (.scan t) (.and (.lit (some (D.ofBool true))) (.not (.not b))))
      (.filter (.scan t) (.and (.lit (some (D.ofBool true))) b)) :=
  Plan.rewriteExpr_sound (r := notNot) (fun _ _ _ h => notNot_sound h) rfl

end Examples

private theorem evalEs_of_asLits (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → {es : Exprs D Γ ts} → {xs : Row D ts} →
      es.asLits = some xs → evalEs M ρ es = Outcomes.pure xs
  | _, .nil, _, h => by cases h; rfl
  | _, .cons (.lit v) es, xs, h => by
    simp only [Exprs.asLits, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp only [evalEs, evalE, evalEs_of_asLits M ρ hys, Outcomes.both_pure_left, Outcomes.bind_pure]
  | _, .cons (.var _) _, _, h | _, .cons (.call _ _) _, _, h
  | _, .cons (.and _ _) _, _, h | _, .cons (.or _ _) _, _, h
  | _, .cons (.not _) _, _, h | _, .cons (.ite _ _ _) _, _, h
  | _, .cons (.coalesce _ _) _, _, h | _, .cons (.isNull _) _, _, h
  | _, .cons (.eq _ _) _, _, h | _, .cons (.notDistinct _ _) _, _, h
  | _, .cons (.scalar _ _) _, _, h | _, .cons (.quant _ _ _) _, _, h
  | _, .cons (.opaqueOp _ _) _, _, h =>
    nomatch h

/-- Soundness of `constFold`. -/
theorem constFold_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : constFold e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | call f es =>
    simp only [constFold] at h
    cases hl : es.asLits with
    | none => simp only [hl] at h; cases h
    | some xs =>
      simp only [hl, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v, hfold, rfl, rfl⟩ := h
      intro M _ ρ
      show evalE M ρ (.lit v) = evalE M ρ (.call f es)
      simp only [evalE, evalEs_of_asLits M ρ hl, Outcomes.bind_pure,
        LawfulDialect.constFoldOp_spec f xs v hfold M.env, Outcomes.ofExcept]
      rfl
  | _ => cases h

/-- A dialect inequality operator (`D.isNotEqOp f = true`) is equivalent to
`NOT (a = b)`. -/
theorem ne_to_not_eq [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (f : D.Op [t, t] D.boolTy) (hf : D.isNotEqOp f = true) (a b : Expr D Γ t) :
    Expr.Equiv C (.call f (.cons a (.cons b .nil))) (.not (.eq a b)) := by
  intro M _ ρ
  show evalE M ρ (.not (.eq a b)) = evalE M ρ (.call f (.cons a (.cons b .nil)))
  simp only [evalE, evalEs, Outcomes.both_pure_right]
  have h2 :
      (evalE M ρ a).both ((evalE M ρ b).bind fun y => Outcomes.pure (HList.cons y Row.nil))
        (fun x xs => Outcomes.pure (HList.cons x xs)) =
      (evalE M ρ a).both (evalE M ρ b) (fun x y => Outcomes.pure (HList.cons x (HList.cons y Row.nil))) := by
    ext r
    constructor
    · rintro ⟨ra, hra, rb, hrb, hr⟩
      rcases hrb with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨y, hy, hrb⟩
      · exact ⟨ra, hra, .err, herr, by cases ra <;> exact hr⟩
      · exact ⟨ra, hra, .diverge, hdiv, by cases ra <;> exact hr⟩
      · cases hrb
        exact ⟨ra, hra, .ok y, hy, by cases ra <;> exact hr⟩
    · rintro ⟨ra, hra, rb, hrb, hr⟩
      cases rb with
      | err => exact ⟨ra, hra, .err, Or.inl ⟨rfl, hrb⟩, by cases ra <;> exact hr⟩
      | diverge => exact ⟨ra, hra, .diverge, Or.inr (Or.inl ⟨rfl, hrb⟩), by cases ra <;> exact hr⟩
      | ok y =>
        exact ⟨ra, hra, .ok (HList.cons y Row.nil), Or.inr (Or.inr ⟨y, hrb, rfl⟩),
          by cases ra <;> exact hr⟩
  rw [h2, Outcomes.bind_both, Outcomes.bind_both]
  congr 1; funext x y
  simp only [Outcomes.bind_pure, LawfulDialect.isNotEqOp_spec f hf M.env x y]
  cases x with
  | none =>
    simp only [Outcomes.bind_pure, Outcomes.ofExcept, Outcome.ofExcept, truthOf, ofTruth, Option.map_none]
    rfl
  | some vx =>
    cases y with
    | none =>
      simp only [Outcomes.bind_pure, Outcomes.ofExcept, Outcome.ofExcept, truthOf, ofTruth, Option.map_none]
      rfl
    | some vy =>
      cases hq : D.evalEq t vx vy with
      | error u =>
        cases u
        simp only [hq, Except.map, Outcomes.ofExcept, Outcome.ofExcept]
        ext z
        simp only [Outcomes.bind, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨_, h, _⟩)
          · rfl
          · cases h
          · cases h
        · intro hz; exact Or.inl ⟨hz, trivial⟩
      | ok r =>
        simp only [hq, Except.map, Outcomes.ofExcept, Outcome.ofExcept]
        change (Outcomes.pure (ofTruth r)).bind _ = Outcomes.pure (ofTruth (r.map (! ·)))
        rw [Outcomes.bind_pure]
        congr 1
        cases r with
        | none => rfl
        | some bv => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool]

/-- Soundness of `neToNotEq`. -/
theorem neToNotEq_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : neToNotEq e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | call f es =>
    cases es with
    | nil => cases h
    | cons a rest =>
      cases rest with
      | nil => cases h
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [neToNotEq, neToNotEqCall] at h
          split at h
          · rename_i h₁; subst h₁
            split at h
            · rename_i h₂; subst h₂
              split at h
              · rename_i hf
                cases h
                exact ne_to_not_eq f hf a b
              · cases h
            · cases h
          · cases h
        | cons _ _ => cases h
  | _ => cases h

/-! ## `CASE` / `COALESCE` / `NULLIF` algebraic laws -/

/-- Binding the singleton error outcome yields the singleton error outcome. -/
private theorem bind_err_singleton {α β : Type} (f : α → Outcomes β) :
    ({Outcome.err} : Outcomes α).bind f = {Outcome.err} := by
  ext r; constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨_, h, _⟩)
    · rfl
    · cases h
    · cases h
  · intro hr; exact Or.inl ⟨hr, rfl⟩

/-- Binding the singleton divergence outcome yields the singleton divergence outcome. -/
private theorem bind_diverge_singleton {α β : Type} (f : α → Outcomes β) :
    ({Outcome.diverge} : Outcomes α).bind f = {Outcome.diverge} := by
  ext r; constructor
  · rintro (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h, _⟩)
    · cases h
    · rfl
    · cases h
  · intro hr; exact Or.inr (Or.inl ⟨hr, rfl⟩)

/-- For a deterministic expression `e`, `evalE M ρ e` is a singleton `{o}`. -/
private theorem evalE_eq_singleton_of_det [LawfulDialect D] {C : List (Constraint D)}
    {Γ : Ctx D} {t : D.Ty} (M : Model D) (hM : M ⊨ C) (ρ : Valuation D Γ)
    {e : Expr D Γ t} (hdet : Expr.Deterministic C e) :
    ∃ o, evalE M ρ e = {o} := by
  obtain ⟨o, ho⟩ := evalE_nonempty M ρ e
  refine ⟨o, ?_⟩
  ext r
  constructor
  · intro hr; exact hdet M hM ρ hr ho
  · intro hr; rw [Set.mem_singleton_iff] at hr; exact hr ▸ ho

/-- `CASE WHEN x IS NULL THEN y ELSE x END` is equivalent to `COALESCE(x, y)`
when `x` is semantically deterministic. -/
theorem ite_isNull_to_coalesce [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (x y : Expr D Γ t) (hx : Expr.Deterministic C x) :
    Expr.Equiv C (.ite (.isNull x) y x) (.coalesce x y) := by
  intro M hM ρ
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hx
  simp only [Outcomes.Rel, evalE, ho]
  cases o with
  | err => simp only [bind_err_singleton]
  | diverge => simp only [bind_diverge_singleton]
  | ok v =>
    symm
    change ((Outcomes.pure v).bind fun a => Outcomes.pure (ofTruth (some a.isNone))).bind
        (fun b => if truthOf b = some true then evalE M ρ y else {Outcome.ok v}) =
      (Outcomes.pure v).bind (fun a => match a with | some w => Outcomes.pure (some w) | none => evalE M ρ y)
    simp only [Outcomes.bind_pure]
    cases v with
    | none =>
      simp only [Option.isNone_none, truthOf, ofTruth, Option.map_some,
        LawfulDialect.toBool_ofBool, ↓reduceIte]
    | some w =>
      simp only [Option.isNone_some, truthOf, ofTruth, Option.map_some,
        LawfulDialect.toBool_ofBool, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- `CASE WHEN NOT (x IS NULL) THEN x ELSE y END` is equivalent to `COALESCE(x, y)`
when `x` is semantically deterministic. -/
theorem ite_not_isNull_to_coalesce [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (x y : Expr D Γ t) (hx : Expr.Deterministic C x) :
    Expr.Equiv C (.ite (.not (.isNull x)) x y) (.coalesce x y) := by
  intro M hM ρ
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hx
  simp only [Outcomes.Rel, evalE, ho]
  cases o with
  | err => simp only [bind_err_singleton]
  | diverge => simp only [bind_diverge_singleton]
  | ok v =>
    symm
    change (((Outcomes.pure v).bind fun a => Outcomes.pure (ofTruth (some a.isNone))).bind
        fun b => Outcomes.pure (ofTruth (Option.map (! ·) (truthOf b)))).bind
        (fun b => if truthOf b = some true then {Outcome.ok v} else evalE M ρ y) =
      (Outcomes.pure v).bind (fun a => match a with | some w => Outcomes.pure (some w) | none => evalE M ρ y)
    simp only [Outcomes.bind_pure]
    cases v with
    | none =>
      simp only [Option.isNone_none, truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool,
        Bool.not_true, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    | some w =>
      simp only [Option.isNone_some, truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool,
        Bool.not_false, ↓reduceIte]
      rfl

/-- Soundness of `iteIsNullToCoalesce`. -/
theorem iteIsNullToCoalesce_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : iteIsNullToCoalesce e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | ite c y z =>
    cases c with
    | isNull x =>
      simp only [iteIsNullToCoalesce] at h
      split at h
      · rename_i hty; subst hty
        obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hxz, hdet⟩ := hcond
        subst hxz
        exact ite_isNull_to_coalesce x y (Expr.deterministic_sound hdet)
      · cases h
    | not c' =>
      cases c' with
      | isNull x =>
        simp only [iteIsNullToCoalesce] at h
        split at h
        · rename_i hty; subst hty
          obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hxy, hdet⟩ := hcond
          subst hxy
          exact ite_not_isNull_to_coalesce x z (Expr.deterministic_sound hdet)
        · cases h
      | _ => simp only [iteIsNullToCoalesce, reduceCtorEq] at h
    | _ => simp only [iteIsNullToCoalesce, reduceCtorEq] at h
  | _ => simp only [iteIsNullToCoalesce, reduceCtorEq] at h

/-- `CASE WHEN x = x THEN NULL ELSE x END` (`NULLIF(x, x)`) evaluates to `NULL`
when `D.eqIsKeyEq t = true` and `x` is deterministic and terminating:
`RefinesRemoveErr` in general, and `Equiv` when `x` is also error-free. -/
theorem ite_nullIf_self [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (ht : D.eqIsKeyEq t = true) (x : Expr D Γ t) (hx : Expr.Deterministic C x)
    (hterm : Expr.Terminates C x) :
    Expr.RefinesRemoveErr C (.ite (.eq x x) (.lit none) x) (.lit none) := by
  intro M hM ρ hne r hr
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hx
  have hnd : o ≠ .diverge := fun h => by subst h; exact hterm M hM ρ (by rw [ho]; rfl)
  simp only [evalE, ho] at hne ⊢
  cases o with
  | err =>
    exfalso; apply hne
    exact Or.inl ⟨rfl, .err, rfl, .err, rfl, rfl⟩
  | diverge => exact absurd rfl hnd
  | ok v =>
    change r ∈ Outcomes.pure (none : Option (D.Val t)) at hr
    rw [Outcomes.pure, Set.mem_singleton_iff] at hr
    subst hr
    change Outcome.ok none ∈ (Outcomes.both (Outcomes.pure v) (Outcomes.pure v) fun a b =>
        match a, b with
        | some vx, some vy => Outcomes.ofExcept ((D.evalEq t vx vy).map ofTruth)
        | _, _ => Outcomes.pure none).bind
      (fun b => if truthOf b = some true then Outcomes.pure none else Outcomes.pure v)
    rw [Outcomes.both_pure_left, Outcomes.bind_pure]
    cases v with
    | none =>
      rw [Outcomes.bind_pure]
      simp only [truthOf, Option.map_none, reduceCtorEq, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff]
    | some w =>
      simp only [LawfulDialect.eqIsKeyEq_spec t ht w w, Except.map, Outcomes.ofExcept, Outcome.ofExcept]
      change Outcome.ok none ∈ (Outcomes.pure (ofTruth (some true))).bind _
      rw [Outcomes.bind_pure]
      simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool, ↓reduceIte,
        Outcomes.pure, Set.mem_singleton_iff]

/-- `CASE WHEN x = x THEN NULL ELSE x END` is equivalent to `NULL` when
`D.eqIsKeyEq t = true` and `x` is deterministic, error-free, and terminating. -/
theorem ite_nullIf_self_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (ht : D.eqIsKeyEq t = true) (x : Expr D Γ t)
    (hx : Expr.Deterministic C x) (hef : Expr.ErrorFree C x) (hterm : Expr.Terminates C x) :
    Expr.Equiv C (.ite (.eq x x) (.lit none) x) (.lit none) := by
  intro M hM ρ
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hx
  have hne : o ≠ .err := fun h => by
    subst h; exact hef M hM ρ (by rw [ho]; rfl)
  have hnd : o ≠ .diverge := fun h => by
    subst h; exact hterm M hM ρ (by rw [ho]; rfl)
  cases o with
  | err => exact absurd rfl hne
  | diverge => exact absurd rfl hnd
  | ok v =>
    simp only [Outcomes.Rel, evalE, ho]
    symm
    change (Outcomes.both (Outcomes.pure v) (Outcomes.pure v) fun a b =>
        match a, b with
        | some vx, some vy => Outcomes.ofExcept ((D.evalEq t vx vy).map ofTruth)
        | _, _ => Outcomes.pure none).bind
      (fun b => if truthOf b = some true then Outcomes.pure none else Outcomes.pure v) =
      Outcomes.pure none
    rw [Outcomes.both_pure_left, Outcomes.bind_pure]
    cases v with
    | none =>
      rw [Outcomes.bind_pure]
      simp only [truthOf, Option.map_none, reduceCtorEq, ↓reduceIte]
    | some w =>
      simp only [LawfulDialect.eqIsKeyEq_spec t ht w w, Except.map, Outcomes.ofExcept, Outcome.ofExcept]
      change (Outcomes.pure (ofTruth (some true))).bind _ = Outcomes.pure none
      rw [Outcomes.bind_pure]
      simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool, ↓reduceIte]

/-- Soundness of `iteNullIfSelf`. -/
theorem iteNullIfSelf_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : iteNullIfSelf e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | ite c y z =>
    cases c with
    | eq x₁ x₂ =>
      simp only [iteNullIfSelf] at h
      split at h
      · rename_i hty; subst hty
        obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨ht, hnull⟩, hx₁⟩, hx₂⟩, hdet⟩ := hcond
        have hy : y = .lit none := by
          cases y with
          | lit v => cases v with | none => rfl | some _ => cases hnull
          | _ => cases hnull
        subst hy; subst hx₁; subst hx₂
        have hterm : Expr.Terminates C x₂ := Expr.terminates_sound (x₂.deterministic_terminates hdet)
        by_cases hef : x₂.errorFree = true
        · simp only [hef]
          exact ite_nullIf_self_equiv ht x₂ (Expr.deterministic_sound hdet) (Expr.errorFree_sound hef)
            hterm
        · simp only [hef]
          exact ite_nullIf_self ht x₂ (Expr.deterministic_sound hdet) hterm
      · cases h
    | _ => simp only [iteNullIfSelf, reduceCtorEq] at h
  | _ => simp only [iteNullIfSelf, reduceCtorEq] at h

/-- `CASE WHEN c THEN (CASE WHEN c THEN a ELSE b END) ELSE d END` is equivalent
to `CASE WHEN c THEN a ELSE d END` when `c` is deterministic. -/
theorem ite_nested_then_same_cond [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (c : Expr D Γ D.boolTy) (a b d : Expr D Γ t) (hc : Expr.Deterministic C c) :
    Expr.Equiv C (.ite c (.ite c a b) d) (.ite c a d) := by
  intro M hM ρ
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hc
  simp only [Outcomes.Rel, evalE, ho]
  cases o with
  | err => simp only [bind_err_singleton]
  | diverge => simp only [bind_diverge_singleton]
  | ok v =>
    symm
    change (Outcomes.pure v).bind (fun x =>
        if truthOf x = some true then
          (Outcomes.pure v).bind (fun y => if truthOf y = some true then evalE M ρ a else evalE M ρ b)
        else evalE M ρ d) =
      (Outcomes.pure v).bind (fun x => if truthOf x = some true then evalE M ρ a else evalE M ρ d)
    simp only [Outcomes.bind_pure]
    by_cases hv : truthOf v = some true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]

/-- `CASE WHEN c THEN a ELSE (CASE WHEN c THEN b ELSE d END) END` is equivalent
to `CASE WHEN c THEN a ELSE d END` when `c` is deterministic. -/
theorem ite_nested_else_same_cond [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (c : Expr D Γ D.boolTy) (a b d : Expr D Γ t) (hc : Expr.Deterministic C c) :
    Expr.Equiv C (.ite c a (.ite c b d)) (.ite c a d) := by
  intro M hM ρ
  obtain ⟨o, ho⟩ := evalE_eq_singleton_of_det M hM ρ hc
  simp only [Outcomes.Rel, evalE, ho]
  cases o with
  | err => simp only [bind_err_singleton]
  | diverge => simp only [bind_diverge_singleton]
  | ok v =>
    symm
    change (Outcomes.pure v).bind (fun x =>
        if truthOf x = some true then evalE M ρ a
        else (Outcomes.pure v).bind (fun y => if truthOf y = some true then evalE M ρ b else evalE M ρ d)) =
      (Outcomes.pure v).bind (fun x => if truthOf x = some true then evalE M ρ a else evalE M ρ d)
    simp only [Outcomes.bind_pure]
    by_cases hv : truthOf v = some true
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]

/-- Soundness of `iteNestedSameCond`. -/
theorem iteNestedSameCond_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : iteNestedSameCond e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | ite c a d =>
    cases a with
    | ite c' a' b' =>
      simp only [iteNestedSameCond] at h
      obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨heq, hdet⟩ := hcond
      subst heq
      exact ite_nested_then_same_cond c a' b' d (Expr.deterministic_sound hdet)
    | var _ | lit _ | call _ _ | and _ _ | or _ _ | not _ | coalesce _ _
    | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
      cases d with
      | ite c' b' d' =>
        simp only [iteNestedSameCond] at h
        obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨heq, hdet⟩ := hcond
        subst heq
        exact ite_nested_else_same_cond c _ b' d' (Expr.deterministic_sound hdet)
      | _ => simp only [iteNestedSameCond, reduceCtorEq] at h
  | _ => simp only [iteNestedSameCond, reduceCtorEq] at h

/-- `CASE WHEN NOT c THEN a ELSE b END` is equivalent to
`CASE WHEN c THEN b ELSE a END` when `c` is never `NULL`. -/
theorem ite_not_cond [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} (c : Expr D Γ D.boolTy) (a b : Expr D Γ t) (hc : Expr.NotNull C c) :
    Expr.Equiv C (.ite (.not c) a b) (.ite c b a) := by
  intro M hM ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_assoc]
  refine Outcomes.bind_congr_mem fun v hv => ?_
  rw [Outcomes.bind_pure]
  cases v with
  | none => exact absurd hv (hc M hM ρ)
  | some bv =>
    cases htb : D.toBool bv <;>
      simp only [truthOf, ofTruth, Option.map_some, htb, LawfulDialect.toBool_ofBool,
        Bool.not_true, Bool.not_false, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]

/-- Soundness of `iteNotCond`. -/
theorem iteNotCond_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e₁ e₂ : Expr D Γ t} {g : Guarantee}
    (h : iteNotCond e₁ = some (e₂, g)) :
    Expr.Rel g C e₁ e₂ := by
  cases e₁ with
  | ite c a b =>
    cases c with
    | not c' =>
      simp only [iteNotCond] at h
      obtain ⟨hnn, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
      exact ite_not_cond c' a b (Expr.notNull_sound hnn)
    | _ => simp only [iteNotCond, reduceCtorEq] at h
  | _ => simp only [iteNotCond, reduceCtorEq] at h

/-- Concrete non-vacuity examples for `ite_isNull_to_coalesce`, `ite_nullIf_self_equiv`,
`ite_nested_then_same_cond`, and `ite_not_cond`. -/
example [LawfulDialect D] {t : D.Ty} (v : D.Val t) :
    Expr.Equiv (Γ := []) []
      (.ite (.isNull (.lit (some v))) (.lit none) (.lit (some v)))
      (.coalesce (.lit (some v)) (.lit none)) :=
  ite_isNull_to_coalesce (.lit (some v)) (.lit none) (Expr.deterministic_sound rfl)

example [LawfulDialect D] {t : D.Ty} (ht : D.eqIsKeyEq t = true) (v : D.Val t) :
    Expr.Equiv (Γ := []) []
      (.ite (.eq (.lit (some v)) (.lit (some v))) (.lit none) (.lit (some v)))
      (.lit none) :=
  ite_nullIf_self_equiv ht (.lit (some v)) (Expr.deterministic_sound rfl)
    (Expr.errorFree_sound rfl) (Expr.terminates_sound rfl)

example [LawfulDialect D] {t : D.Ty} (v w : D.Val t) :
    Expr.Equiv (Γ := []) []
      (.ite (.lit (some (D.ofBool true)))
        (.ite (.lit (some (D.ofBool true))) (.lit (some v)) (.lit (some w)))
        (.lit (some w)))
      (.ite (.lit (some (D.ofBool true))) (.lit (some v)) (.lit (some w))) :=
  ite_nested_then_same_cond (.lit (some (D.ofBool true))) (.lit (some v)) (.lit (some w))
    (.lit (some w)) (Expr.deterministic_sound rfl)

example [LawfulDialect D] {t : D.Ty} (v w : D.Val t) :
    Expr.Equiv (Γ := []) []
      (.ite (.not (.lit (some (D.ofBool true)))) (.lit (some v)) (.lit (some w)))
      (.ite (.lit (some (D.ofBool true))) (.lit (some w)) (.lit (some v))) :=
  ite_not_cond (.lit (some (D.ofBool true))) (.lit (some v)) (.lit (some w))
    (fun _ _ _ h => by cases Outcomes.ok_mem_pure.mp h)

end Sqlemma
