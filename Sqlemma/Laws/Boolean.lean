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
`isNull_of_notNull`) are `Equiv` when that operand cannot fail and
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

/-! ## Kleene logic -/

/-- Kleene `AND` is commutative. -/
theorem kleeneAnd_comm (p q : Option Bool) : kleeneAnd p q = kleeneAnd q p := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` is commutative. -/
theorem kleeneOr_comm (p q : Option Bool) : kleeneOr p q = kleeneOr q p := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `AND` is associative. -/
theorem kleeneAnd_assoc (p q r : Option Bool) :
    kleeneAnd (kleeneAnd p q) r = kleeneAnd p (kleeneAnd q r) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    decide

/-- Kleene `OR` is associative. -/
theorem kleeneOr_assoc (p q r : Option Bool) :
    kleeneOr (kleeneOr p q) r = kleeneOr p (kleeneOr q r) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    decide

/-- Kleene `AND` returns one of its operands. -/
theorem kleeneAnd_eq_or_eq (p q : Option Bool) : kleeneAnd p q = p ∨ kleeneAnd p q = q := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` returns one of its operands. -/
theorem kleeneOr_eq_or_eq (p q : Option Bool) : kleeneOr p q = p ∨ kleeneOr p q = q := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `AND` is idempotent. -/
theorem kleeneAnd_self (p : Option Bool) : kleeneAnd p p = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` is idempotent. -/
theorem kleeneOr_self (p : Option Bool) : kleeneOr p p = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `TRUE` is a unit of Kleene `AND`, on the right. -/
theorem kleeneAnd_true (p : Option Bool) : kleeneAnd p (some true) = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `FALSE` is a unit of Kleene `OR`, on the right. -/
theorem kleeneOr_false (p : Option Bool) : kleeneOr p (some false) = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `FALSE` is a zero of Kleene `AND`, on the right. -/
theorem kleeneAnd_false (p : Option Bool) : kleeneAnd p (some false) = some false := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `TRUE` is a zero of Kleene `OR`, on the right. -/
theorem kleeneOr_true (p : Option Bool) : kleeneOr p (some true) = some true := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- De Morgan for Kleene `AND`. -/
theorem not_kleeneAnd (p q : Option Bool) :
    (kleeneAnd p q).map (!·) = kleeneOr (p.map (!·)) (q.map (!·)) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- De Morgan for Kleene `OR`. -/
theorem not_kleeneOr (p q : Option Bool) :
    (kleeneOr p q).map (!·) = kleeneAnd (p.map (!·)) (q.map (!·)) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- `ofTruth (truthOf x) = x` for any lawful dialect. -/
theorem ofTruth_truthOf [LawfulDialect D] (x : Option (D.Val D.boolTy)) :
    ofTruth (truthOf x) = x := by
  cases x with
  | none => rfl
  | some v => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.ofBool_toBool]

/-- The truth value of the literal `D.ofBool b` is `b`. -/
theorem truthOf_ofBool [LawfulDialect D] (b : Bool) : truthOf (some (D.ofBool b)) = some b := by
  simp only [truthOf, Option.map_some, LawfulDialect.toBool_ofBool]

/-! ## Recognising literals -/

/-- A Boolean literal recognised by `Expr.boolLit?` is `.lit (some (D.ofBool b))`. -/
theorem Expr.eq_lit_of_boolLit? [LawfulDialect D] {Γ : Ctx D} {e : Expr D Γ D.boolTy} {b : Bool}
    (h : e.boolLit? = some b) : e = .lit (some (D.ofBool b)) := by
  cases e with
  | lit c =>
    cases c with
    | none => cases h
    | some v =>
      simp only [Expr.boolLit?, Option.some.injEq] at h
      rw [← h, LawfulDialect.ofBool_toBool]
  | _ => cases h

/-- An expression recognised by `Expr.isNullLit` is the `NULL` literal. -/
theorem Expr.eq_lit_none_of_isNullLit {Γ : Ctx D} {t : D.Ty} {e : Expr D Γ t}
    (h : e.isNullLit = true) : e = .lit none := by
  cases e with
  | lit c =>
    cases c with
    | none => rfl
    | some _ => cases h
  | _ => cases h

/-! ## Non-`NULL` expressions -/

/-- Expression `e` is never `NULL` under constraints `C`: for every model
`M ⊨ C` and valuation `ρ`, no evaluation of `e` returns `NULL`. An evaluation
may still fail. -/
def Expr.NotNull (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty} (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .ok none ∉ evalE M ρ e

/-- Soundness of `Expr.notNull` with no variable known to be non-`NULL`: an
expression it accepts is `Expr.NotNull` under any constraints.

This is the check the M1 rules use, so they never see a column as non-`NULL`.
The upgrade path is a plan-level rule that feeds the input's `Plan.notNullCols`
to `Expr.notNull` and uses `evalE_isNull_eq_false` per valuation. -/
theorem Expr.NotNull.of_notNull [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e : Expr D Γ t} (h : e.notNull (fun _ => false) = true) : Expr.NotNull C e :=
  fun M _ _ => Expr.notNull_sound M (fun _ hv => absurd hv Bool.false_ne_true) h

/-! ## Per-valuation lemmas -/

/-- If an error in `oa` makes `o₁` fail, and `o₁ = o₂` whenever `oa` cannot fail,
then `o₂` is an error-removing refinement of `o₁`. -/
private theorem rel_removeErr_of_eq {α β : Type} {o₁ o₂ : Outcomes α} {oa : Outcomes β}
    (hmono : .error () ∈ oa → .error () ∈ o₁) (heq : .error () ∉ oa → o₁ = o₂) :
    Outcomes.Rel .refinesRemoveErr o₁ o₂ := by
  intro hne
  rw [heq fun h => hne (hmono h)]

/-- For one model and valuation: if `a` can neither be `NULL` nor fail, then
`a IS NULL` evaluates exactly as the literal `FALSE`. The core of
`Expr.isNull_of_notNull`, stated per valuation so that a plan-level rule can
supply what it knows about the current row. -/
theorem evalE_isNull_eq_false (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    {a : Expr D Γ t} (hnull : .ok none ∉ evalE M ρ a) (herr : .error () ∉ evalE M ρ a) :
    evalE M ρ (.isNull a) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE]
  ext r
  constructor
  · rintro (⟨rfl, h⟩ | ⟨x, hx, hr⟩)
    · exact absurd h herr
    · cases x with
      | none => exact absurd hx hnull
      | some _ => exact hr
  · intro hr
    obtain ⟨r₀, hr₀⟩ := evalE_nonempty M ρ a
    cases r₀ with
    | error u => cases u; exact absurd hr₀ herr
    | ok x =>
      cases x with
      | none => exact absurd hr₀ hnull
      | some v => exact Or.inr ⟨some v, hr₀, hr⟩

private theorem evalE_and_false [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .error () ∉ evalE M ρ a) :
    evalE M ρ (.and a (.lit (some (D.ofBool false)))) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneAnd_false]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h

private theorem evalE_false_and [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .error () ∉ evalE M ρ a) :
    evalE M ρ (.and (.lit (some (D.ofBool false))) a) = evalE M ρ (.lit (some (D.ofBool false))) := by
  simp only [evalE, Outcomes.both_pure_left, truthOf_ofBool, kleeneAnd_comm (some false),
    kleeneAnd_false]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h

private theorem evalE_or_true [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .error () ∉ evalE M ρ a) :
    evalE M ρ (.or a (.lit (some (D.ofBool true)))) = evalE M ρ (.lit (some (D.ofBool true))) := by
  simp only [evalE, Outcomes.both_pure_right, truthOf_ofBool, kleeneOr_true]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h

private theorem evalE_true_or [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {a : Expr D Γ D.boolTy} (h : .error () ∉ evalE M ρ a) :
    evalE M ρ (.or (.lit (some (D.ofBool true))) a) = evalE M ρ (.lit (some (D.ofBool true))) := by
  simp only [evalE, Outcomes.both_pure_left, truthOf_ofBool, kleeneOr_comm (some true),
    kleeneOr_true]
  exact Outcomes.bind_const (evalE_nonempty M ρ a) h

private theorem evalE_ite_self (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    {c : Expr D Γ D.boolTy} (a : Expr D Γ t) (h : .error () ∉ evalE M ρ c) :
    evalE M ρ (.ite c a a) = evalE M ρ a := by
  simp only [evalE, ite_self]
  exact Outcomes.bind_const (evalE_nonempty M ρ c) h

/-- An error of the left operand of a strict binary combination is an error of
the combination. -/
private theorem error_mem_both_left {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hoy : oy.Nonempty) (h : .error () ∈ ox) :
    .error () ∈ Outcomes.both ox oy g := by
  obtain ⟨ry, hry⟩ := hoy
  exact ⟨.error (), h, ry, hry, by cases ry <;> rfl⟩

/-- An error of the right operand of a strict binary combination is an error of
the combination. -/
private theorem error_mem_both_right {α β γ : Type} {ox : Outcomes α} {oy : Outcomes β}
    {g : α → β → Outcomes γ} (hox : ox.Nonempty) (h : .error () ∈ oy) :
    .error () ∈ Outcomes.both ox oy g := by
  obtain ⟨rx, hrx⟩ := hox
  exact ⟨rx, hrx, .error (), h, by cases rx <;> rfl⟩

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
    (evalE_nonempty M ρ c) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun _ _ _ => ?_
  simp only [Outcomes.Rel, Outcomes.bind_pure, truthOf_ofTruth, kleeneAnd_assoc]

/-- `(a OR b) OR c` and `a OR (b OR c)` are equivalent. -/
theorem or_assoc [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a b c : Expr D Γ D.boolTy) :
    Equiv C (.or (.or a b) c) (.or a (.or b c)) := by
  intro M _ ρ
  simp only [evalE]
  refine Outcomes.Rel.both_assoc (evalE_nonempty M ρ a) (evalE_nonempty M ρ b)
    (evalE_nonempty M ρ c) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun _ _ _ => ?_
  simp only [Outcomes.Rel, Outcomes.bind_pure, truthOf_ofTruth, kleeneOr_assoc]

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

/-- `a AND FALSE` and `FALSE` are equivalent when `a` cannot fail. -/
theorem and_false_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) :
    Equiv C (.and a (.lit (some (D.ofBool false)))) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_and_false M ρ (ha M hM ρ)).symm

/-- `a AND FALSE → FALSE` is an error-removing refinement: `a` is no longer
evaluated, so its error goes. -/
theorem and_false [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    RefinesRemoveErr C (.and a (.lit (some (D.ofBool false)))) (.lit (some (D.ofBool false))) :=
  fun M _ ρ => rel_removeErr_of_eq (error_mem_both_left ⟨_, rfl⟩) (evalE_and_false M ρ)

/-- `FALSE AND a` and `FALSE` are equivalent when `a` cannot fail. -/
theorem false_and_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) :
    Equiv C (.and (.lit (some (D.ofBool false))) a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_false_and M ρ (ha M hM ρ)).symm

/-- `FALSE AND a → FALSE` is an error-removing refinement. -/
theorem false_and [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    RefinesRemoveErr C (.and (.lit (some (D.ofBool false))) a) (.lit (some (D.ofBool false))) :=
  fun M _ ρ => rel_removeErr_of_eq (error_mem_both_right ⟨_, rfl⟩) (evalE_false_and M ρ)

/-- `a OR TRUE` and `TRUE` are equivalent when `a` cannot fail. -/
theorem or_true_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) :
    Equiv C (.or a (.lit (some (D.ofBool true)))) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => (evalE_or_true M ρ (ha M hM ρ)).symm

/-- `a OR TRUE → TRUE` is an error-removing refinement. -/
theorem or_true [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    RefinesRemoveErr C (.or a (.lit (some (D.ofBool true)))) (.lit (some (D.ofBool true))) :=
  fun M _ ρ => rel_removeErr_of_eq (error_mem_both_left ⟨_, rfl⟩) (evalE_or_true M ρ)

/-- `TRUE OR a` and `TRUE` are equivalent when `a` cannot fail. -/
theorem true_or_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    (a : Expr D Γ D.boolTy) (ha : ErrorFree C a) :
    Equiv C (.or (.lit (some (D.ofBool true))) a) (.lit (some (D.ofBool true))) :=
  fun M hM ρ => (evalE_true_or M ρ (ha M hM ρ)).symm

/-- `TRUE OR a → TRUE` is an error-removing refinement. -/
theorem true_or [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} (a : Expr D Γ D.boolTy) :
    RefinesRemoveErr C (.or (.lit (some (D.ofBool true))) a) (.lit (some (D.ofBool true))) :=
  fun M _ ρ => rel_removeErr_of_eq (error_mem_both_right ⟨_, rfl⟩) (evalE_true_or M ρ)

/-- `CASE WHEN v THEN a ELSE b END` on a literal condition `v` is equivalent to
`a` if `v` is `TRUE`, and to `b` if it is `FALSE` or `NULL`. -/
theorem ite_lit {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (v : Option (D.Val D.boolTy)) (a b : Expr D Γ t) :
    Equiv C (.ite (.lit v) a b) (if truthOf v = some true then a else b) := by
  intro M _ ρ
  simp only [Outcomes.Rel, evalE, Outcomes.bind_pure]
  split <;> rfl

/-- `CASE WHEN c THEN a ELSE a END` and `a` are equivalent when `c` cannot fail. -/
theorem ite_self_equiv {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (c : Expr D Γ D.boolTy) (a : Expr D Γ t) (hc : ErrorFree C c) :
    Equiv C (.ite c a a) a :=
  fun M hM ρ => (evalE_ite_self M ρ a (hc M hM ρ)).symm

/-- `CASE WHEN c THEN a ELSE a END → a` is an error-removing refinement: `c` is
no longer evaluated. -/
theorem ite_self {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (c : Expr D Γ D.boolTy) (a : Expr D Γ t) :
    RefinesRemoveErr C (.ite c a a) a :=
  fun M _ ρ => rel_removeErr_of_eq (fun h => Or.inl ⟨rfl, h⟩) (evalE_ite_self M ρ a)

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
    | error u => cases u; exact Or.inl ⟨rfl, hr⟩
    | ok x =>
      cases x with
      | none => exact Or.inr ⟨none, hr, hr⟩
      | some v => exact Or.inr ⟨some v, hr, rfl⟩
  · rintro (⟨rfl, herr⟩ | ⟨x, hx, hr⟩)
    · exact herr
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
theorem coalesce_of_notNull {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a b : Expr D Γ t) (ha : NotNull C a) :
    Equiv C (.coalesce a b) a := by
  intro M hM ρ
  simp only [Outcomes.Rel, evalE]
  refine (Outcomes.bind_eq_self fun x hx => ?_).symm
  cases x with
  | none => exact absurd hx (ha M hM ρ)
  | some _ => rfl

/-- `a IS NULL` and `FALSE` are equivalent when `a` is never `NULL` and cannot
fail. -/
theorem isNull_of_notNull_equiv {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a : Expr D Γ t) (ha : NotNull C a) (he : ErrorFree C a) :
    Equiv C (.isNull a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => (evalE_isNull_eq_false M ρ (ha M hM ρ) (he M hM ρ)).symm

/-- `a IS NULL → FALSE` is an error-removing refinement when `a` is never
`NULL`: `a` is no longer evaluated. -/
theorem isNull_of_notNull {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (a : Expr D Γ t) (ha : NotNull C a) :
    RefinesRemoveErr C (.isNull a) (.lit (some (D.ofBool false))) :=
  fun M hM ρ => rel_removeErr_of_eq (fun h => Or.inl ⟨rfl, h⟩)
    (evalE_isNull_eq_false M ρ (ha M hM ρ))

end Expr

/-! ## Rule soundness -/

/-- Soundness of `andComm` at `Equiv`. -/
theorem andComm_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    (h : andComm e = some e') : Expr.Equiv C e e' := by
  cases e with
  | and a b => cases h; exact Expr.and_comm a b
  | _ => nomatch h

/-- Soundness of `orComm` at `Equiv`. -/
theorem orComm_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    (h : orComm e = some e') : Expr.Equiv C e e' := by
  cases e with
  | or a b => cases h; exact Expr.or_comm a b
  | _ => nomatch h

/-- Soundness of `andAssoc` at `Equiv`. -/
theorem andAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : andAssoc e = some e') : Expr.Equiv C e e' := by
  cases e with
  | and x c =>
    cases x with
    | and a b => cases h; exact Expr.and_assoc a b c
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `orAssoc` at `Equiv`. -/
theorem orAssoc_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : orAssoc e = some e') : Expr.Equiv C e e' := by
  cases e with
  | or x c =>
    cases x with
    | or a b => cases h; exact Expr.or_assoc a b c
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `notAnd` at `Equiv`. -/
theorem notAnd_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : notAnd e = some e') : Expr.Equiv C e e' := by
  cases e with
  | not x =>
    cases x with
    | and a b => cases h; exact Expr.not_and a b
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `notOr` at `Equiv`. -/
theorem notOr_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : notOr e = some e') : Expr.Equiv C e e' := by
  cases e with
  | not x =>
    cases x with
    | or a b => cases h; exact Expr.not_or a b
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `notNot` at `Equiv`. -/
theorem notNot_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : notNot e = some e') : Expr.Equiv C e e' := by
  cases e with
  | not x =>
    cases x with
    | not _ => cases h; exact Expr.not_not _
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `andTrue` at `Equiv`. -/
theorem andTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : andTrue e = some e') : Expr.Equiv C e e' := by
  cases e with
  | and a b =>
    simp only [andTrue] at h
    split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.and_true _
    · split at h
      · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.true_and _
      · cases h
  | _ => nomatch h

/-- Soundness of `orFalse` at `Equiv`. -/
theorem orFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : orFalse e = some e') : Expr.Equiv C e e' := by
  cases e with
  | or a b =>
    simp only [orFalse] at h
    split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.or_false _
    · split at h
      · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.false_or _
      · cases h
  | _ => nomatch h

/-- Soundness of `andFalse` at `RefinesRemoveErr`. -/
theorem andFalse_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : andFalse e = some e') : Expr.RefinesRemoveErr C e e' := by
  cases e with
  | and a b =>
    simp only [andFalse] at h
    split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.and_false _
    · split at h
      · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.false_and _
      · cases h
  | _ => nomatch h

/-- Soundness of `andFalseEquiv` at `Equiv`. -/
theorem andFalseEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : andFalseEquiv e = some e') : Expr.Equiv C e e' := by
  cases e with
  | and a b =>
    simp only [andFalseEquiv] at h
    split at h
    · rename_i hb; cases h; obtain rfl := Expr.eq_lit_of_boolLit? hb.1
      exact Expr.and_false_equiv _ (Expr.errorFree_sound hb.2)
    · split at h
      · rename_i ha; cases h; obtain rfl := Expr.eq_lit_of_boolLit? ha.1
        exact Expr.false_and_equiv _ (Expr.errorFree_sound ha.2)
      · cases h
  | _ => nomatch h

/-- Soundness of `orTrue` at `RefinesRemoveErr`. -/
theorem orTrue_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : orTrue e = some e') : Expr.RefinesRemoveErr C e e' := by
  cases e with
  | or a b =>
    simp only [orTrue] at h
    split at h
    · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.or_true _
    · split at h
      · cases h; obtain rfl := Expr.eq_lit_of_boolLit? ‹_›; exact Expr.true_or _
      · cases h
  | _ => nomatch h

/-- Soundness of `orTrueEquiv` at `Equiv`. -/
theorem orTrueEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : orTrueEquiv e = some e') : Expr.Equiv C e e' := by
  cases e with
  | or a b =>
    simp only [orTrueEquiv] at h
    split at h
    · rename_i hb; cases h; obtain rfl := Expr.eq_lit_of_boolLit? hb.1
      exact Expr.or_true_equiv _ (Expr.errorFree_sound hb.2)
    · split at h
      · rename_i ha; cases h; obtain rfl := Expr.eq_lit_of_boolLit? ha.1
        exact Expr.true_or_equiv _ (Expr.errorFree_sound ha.2)
      · cases h
  | _ => nomatch h

/-- Soundness of `iteLit` at `Equiv`. -/
theorem iteLit_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    (h : iteLit e = some e') : Expr.Equiv C e e' := by
  cases e with
  | ite c a b =>
    cases c with
    | lit v => cases h; exact Expr.ite_lit v a b
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `coalesceNull` at `Equiv`. -/
theorem coalesceNull_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    (h : coalesceNull e = some e') : Expr.Equiv C e e' := by
  cases e with
  | coalesce a b =>
    simp only [coalesceNull] at h
    split at h
    · cases h; obtain rfl := Expr.eq_lit_none_of_isNullLit ‹_›; exact Expr.coalesce_null_left _
    · split at h
      · cases h; obtain rfl := Expr.eq_lit_none_of_isNullLit ‹_›; exact Expr.coalesce_null_right _
      · cases h
  | _ => nomatch h

/-- Soundness of `coalesceAssoc` at `Equiv`. -/
theorem coalesceAssoc_sound {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t}
    (h : coalesceAssoc e = some e') : Expr.Equiv C e e' := by
  cases e with
  | coalesce x c =>
    cases x with
    | coalesce a b => cases h; exact Expr.coalesce_assoc a b c
    | _ => nomatch h
  | _ => nomatch h

/-- Soundness of `coalesceNotNull` at `Equiv`. -/
theorem coalesceNotNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : coalesceNotNull e = some e') : Expr.Equiv C e e' := by
  cases e with
  | coalesce a b =>
    simp only [coalesceNotNull] at h
    split at h
    · cases h; exact Expr.coalesce_of_notNull _ b (Expr.NotNull.of_notNull ‹_›)
    · cases h
  | _ => nomatch h

/-- Soundness of `isNullNotNull` at `RefinesRemoveErr`. -/
theorem isNullNotNull_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e e' : Expr D Γ t} (h : isNullNotNull e = some e') : Expr.RefinesRemoveErr C e e' := by
  cases e with
  | isNull a =>
    simp only [isNullNotNull] at h
    split at h
    · cases h; exact Expr.isNull_of_notNull a (Expr.NotNull.of_notNull ‹_›)
    · cases h
  | _ => nomatch h

/-- Soundness of `isNullNotNullEquiv` at `Equiv`. -/
theorem isNullNotNullEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e e' : Expr D Γ t} (h : isNullNotNullEquiv e = some e') : Expr.Equiv C e e' := by
  cases e with
  | isNull a =>
    simp only [isNullNotNullEquiv] at h
    split at h
    · rename_i ha; cases h
      exact Expr.isNull_of_notNull_equiv a (Expr.NotNull.of_notNull ha.1)
        (Expr.errorFree_sound ha.2)
    · cases h
  | _ => nomatch h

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
  Expr.and_false_equiv _ (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.and x (lit false)) (lit false) :=
  Expr.and_false _
example : Expr.Equiv (C₀ (D := D)) (.and (lit false) x) (lit false) :=
  Expr.false_and_equiv _ (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.and (lit false) x) (lit false) :=
  Expr.false_and _
example : Expr.Equiv (C₀ (D := D)) (.or x (lit true)) (lit true) :=
  Expr.or_true_equiv _ (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.or x (lit true)) (lit true) :=
  Expr.or_true _
example : Expr.Equiv (C₀ (D := D)) (.or (lit true) x) (lit true) :=
  Expr.true_or_equiv _ (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.or (lit true) x) (lit true) :=
  Expr.true_or _
example : Expr.Equiv (C₀ (D := D)) (.ite (.lit none) x (.not x)) (.not x) :=
  Expr.ite_lit none _ _
example : Expr.Equiv (C₀ (D := D)) (.ite x (.not x) (.not x)) (.not x) :=
  Expr.ite_self_equiv _ _ (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.ite x (.not x) (.not x)) (.not x) :=
  Expr.ite_self _ _
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.lit none) x) x := Expr.coalesce_null_left _
example : Expr.Equiv (C₀ (D := D)) (.coalesce x (.lit none)) x := Expr.coalesce_null_right _
example : Expr.Equiv (C₀ (D := D)) (.coalesce x x) x := Expr.coalesce_self _
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.coalesce x (.not x)) (lit true))
    (.coalesce x (.coalesce (.not x) (lit true))) :=
  Expr.coalesce_assoc _ _ _
example : Expr.Equiv (C₀ (D := D)) (.coalesce (.isNull x) x) (.isNull x) :=
  Expr.coalesce_of_notNull _ _ (Expr.NotNull.of_notNull rfl)
example : Expr.Equiv (C₀ (D := D)) (.isNull (.isNull x)) (lit false) :=
  Expr.isNull_of_notNull_equiv _ (Expr.NotNull.of_notNull rfl) (Expr.errorFree_sound rfl)
example : Expr.RefinesRemoveErr (C₀ (D := D)) (.isNull (.isNull x)) (lit false) :=
  Expr.isNull_of_notNull _ (Expr.NotNull.of_notNull rfl)

/-- Concrete example: the lift of `andTrue` fires inside a filter predicate on a
base table, and `Plan.rewriteExpr_sound` relates the result at `Equiv`. -/
example (t : Table D) (a : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.filter (.scan t) (.and a (.lit (some (D.ofBool true))))) (.filter (.scan t) a) :=
  Plan.rewriteExpr_sound (r := andTrue) (fun _ _ h => andTrue_sound h)
    (by simp only [Plan.rewriteExpr, Expr.rewriteFirst, andTrue, Expr.boolLit?,
      LawfulDialect.toBool_ofBool, ↓reduceIte, Option.orElse, Option.map])

/-- Concrete example: the lift of `notNot` fires below the root, inside the second
conjunct of a filter predicate on a base table (neither the conjunction nor its
first conjunct, a literal, matches), and `Plan.rewriteExpr_sound` relates the
result at `Equiv`. -/
example (t : Table D) (b : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.filter (.scan t) (.and (.lit (some (D.ofBool true))) (.not (.not b))))
      (.filter (.scan t) (.and (.lit (some (D.ofBool true))) b)) :=
  Plan.rewriteExpr_sound (r := notNot) (fun _ _ h => notNot_sound h) rfl

end Examples

end Sqlemma
