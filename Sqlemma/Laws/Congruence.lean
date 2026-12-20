module

public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.JoinRows

/-!
# Congruence and relation properties

Proves that each of the three semantic relations of `SPEC.md` §6.5 — `Equiv`,
`Refines` and `RefinesRemoveErr` — is reflexive, transitive, nested
(`Equiv → Refines → RefinesRemoveErr`, by `of_equiv` and `to_removeErr`), and a
congruence for every Core constructor of `Expr`, `Exprs`, `Plan`, `Rows` and
`Query`. The same properties of the underlying `Outcomes.Rel` are in
`Core/OutcomesRel.lean` and, through the bag combinators, `Core/Bag.lean` and
`Core/BagFilter.lean`.

All proofs are stated polymorphically over `g : Guarantee`, so a single theorem
covers all three relations at once.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Preorder and hierarchy for plan, expression and query relations -/

namespace Rel

/-- `Rel g C` is reflexive on plans. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Rel g C p p :=
  fun M _ ρ => Outcomes.Rel.refl g (eval M ρ p)

/-- `Rel g C` is transitive on plans. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q r : Plan D Γ s} (h₁ : Rel g C p q) (h₂ : Rel g C q r) : Rel g C p r :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Plan equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Equiv C p q) : Equiv C q p :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Equiv` implies every guarantee `g` on plans. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Equiv C p q) : Rel g C p q :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `RefinesRemoveErr` on plans. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : Rel g C p q) : RefinesRemoveErr C p q :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Rel

namespace Expr.Rel

/-- `Expr.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Expr.Rel g C e e :=
  fun M _ ρ => Outcomes.Rel.refl g (evalE M ρ e)

/-- `Expr.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ e₃ : Expr D Γ t} (h₁ : Expr.Rel g C e₁ e₂) (h₂ : Expr.Rel g C e₂ e₃) :
    Expr.Rel g C e₁ e₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Scalar expression equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Equiv C e₁ e₂) : Expr.Equiv C e₂ e₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Expr.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Equiv C e₁ e₂) : Expr.Rel g C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Expr.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e₁ e₂ : Expr D Γ t} (h : Expr.Rel g C e₁ e₂) : Expr.RefinesRemoveErr C e₁ e₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Expr.Rel

namespace Exprs.Rel

/-- `Exprs.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Exprs.Rel g C es es :=
  fun M _ ρ => Outcomes.Rel.refl g (evalEs M ρ es)

/-- `Exprs.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ es₃ : Exprs D Γ ts} (h₁ : Exprs.Rel g C es₁ es₂) (h₂ : Exprs.Rel g C es₂ es₃) :
    Exprs.Rel g C es₁ es₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Expression list equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Equiv C es₁ es₂) : Exprs.Equiv C es₂ es₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Exprs.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Equiv C es₁ es₂) : Exprs.Rel g C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Exprs.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ts : Schema D}
    {es₁ es₂ : Exprs D Γ ts} (h : Exprs.Rel g C es₁ es₂) : Exprs.RefinesRemoveErr C es₁ es₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Exprs.Rel

namespace Rows.Rel

/-- `Rows.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs : Rows D Γ s) : Rows.Rel g C rs rs :=
  fun M _ ρ => Outcomes.Rel.refl g (evalRows M ρ rs)

/-- `Rows.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ rs₃ : Rows D Γ s} (h₁ : Rows.Rel g C rs₁ rs₂) (h₂ : Rows.Rel g C rs₂ rs₃) :
    Rows.Rel g C rs₁ rs₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Row list equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Equiv C rs₁ rs₂) : Rows.Equiv C rs₂ rs₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Rows.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Equiv C rs₁ rs₂) : Rows.Rel g C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Rows.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Rel g C rs₁ rs₂) : Rows.RefinesRemoveErr C rs₁ rs₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Rows.Rel

namespace Plans.Rel

/-- `Plans.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {ss : List (Schema D)}
    (ps : Plans D Γ ss) : Plans.Rel g C ps ps :=
  fun M _ ρ => Outcomes.Rel.refl g (evalPlans M ρ ps)

/-- `Plans.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ss : List (Schema D)}
    {ps₁ ps₂ ps₃ : Plans D Γ ss} (h₁ : Plans.Rel g C ps₁ ps₂) (h₂ : Plans.Rel g C ps₂ ps₃) :
    Plans.Rel g C ps₁ ps₃ :=
  fun M hM ρ => Outcomes.Rel.trans (h₁ M hM ρ) (h₂ M hM ρ)

/-- Plan list equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {Γ : Ctx D} {ss : List (Schema D)}
    {ps₁ ps₂ : Plans D Γ ss} (h : Plans.Equiv C ps₁ ps₂) : Plans.Equiv C ps₂ ps₁ :=
  fun M hM ρ => Outcomes.Rel.symm (h M hM ρ)

/-- `Plans.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {Γ : Ctx D} {ss : List (Schema D)}
    {ps₁ ps₂ : Plans D Γ ss} (h : Plans.Equiv C ps₁ ps₂) : Plans.Rel g C ps₁ ps₂ :=
  fun M hM ρ => Outcomes.Rel.of_equiv g (h M hM ρ)

/-- Every guarantee `g` implies `Plans.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {ss : List (Schema D)}
    {ps₁ ps₂ : Plans D Γ ss} (h : Plans.Rel g C ps₁ ps₂) : Plans.RefinesRemoveErr C ps₁ ps₂ :=
  fun M hM ρ => Outcomes.Rel.to_removeErr (h M hM ρ)

end Plans.Rel

namespace Query.Rel

/-- `Query.Rel g C` is reflexive. -/
theorem refl (g : Guarantee) (C : List (Constraint D)) {params out : Schema D}
    (q : Query D params out) : Query.Rel g C q q :=
  fun M _ args => Outcomes.Rel.refl g (evalQ M q args)

/-- `Query.Rel g C` is transitive. -/
theorem trans {g : Guarantee} {C : List (Constraint D)} {params out : Schema D}
    {q₁ q₂ q₃ : Query D params out} (h₁ : Query.Rel g C q₁ q₂) (h₂ : Query.Rel g C q₂ q₃) :
    Query.Rel g C q₁ q₃ :=
  fun M hM args => Outcomes.Rel.trans (h₁ M hM args) (h₂ M hM args)

/-- Query equivalence is symmetric. -/
theorem symm {C : List (Constraint D)} {params out : Schema D}
    {q₁ q₂ : Query D params out} (h : Query.Equiv C q₁ q₂) : Query.Equiv C q₂ q₁ :=
  fun M hM args => Outcomes.Rel.symm (h M hM args)

/-- `Query.Equiv` implies every guarantee `g`. -/
theorem of_equiv (g : Guarantee) {C : List (Constraint D)} {params out : Schema D}
    {q₁ q₂ : Query D params out} (h : Query.Equiv C q₁ q₂) : Query.Rel g C q₁ q₂ :=
  fun M hM args => Outcomes.Rel.of_equiv g (h M hM args)

/-- Every guarantee `g` implies `Query.RefinesRemoveErr`. -/
theorem to_removeErr {g : Guarantee} {C : List (Constraint D)} {params out : Schema D}
    {q₁ q₂ : Query D params out} (h : Query.Rel g C q₁ q₂) : Query.RefinesRemoveErr C q₁ q₂ :=
  fun M hM args => Outcomes.Rel.to_removeErr (h M hM args)

end Query.Rel

/-! ## Congruence for every Core `Expr` constructor -/

/-- Congruence of `Expr.call` in its argument list. -/
theorem call_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {t : D.Ty} (f : D.Op ts t) {es₁ es₂ : Exprs D Γ ts}
    (h : Exprs.Rel g C es₁ es₂) :
    Expr.Rel g C (.call f es₁) (.call f es₂) :=
  fun M hM ρ => Outcomes.Rel.bind (h M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.and` in both operands. -/
theorem and_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ b₁ b₂ : Expr D Γ D.boolTy}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.and a₁ b₁) (.and a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.or` in both operands. -/
theorem or_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ b₁ b₂ : Expr D Γ D.boolTy}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.or a₁ b₁) (.or a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.not` in its operand. -/
theorem not_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a₁ a₂ : Expr D Γ D.boolTy} (ha : Expr.Rel g C a₁ a₂) :
    Expr.Rel g C (.not a₁) (.not a₂) :=
  fun M hM ρ => Outcomes.Rel.bind (ha M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.ite` in its condition and both branches. -/
theorem ite_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {c₁ c₂ : Expr D Γ D.boolTy} {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (hc : Expr.Rel g C c₁ c₂) (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.ite c₁ a₁ b₁) (.ite c₂ a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hc M hM ρ) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact ha M hM ρ
      · simp only [hx, ↓reduceIte]; exact hb M hM ρ

/-- Congruence of `Expr.coalesce` in both arguments. -/
theorem coalesce_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.coalesce a₁ b₁) (.coalesce a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (ha M hM ρ) fun x => by
      cases x with
      | some _ => exact Outcomes.Rel.refl g _
      | none => exact hb M hM ρ

/-- Congruence of `Expr.isNull` in its operand. -/
theorem isNull_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ : Expr D Γ t} (ha : Expr.Rel g C a₁ a₂) :
    Expr.Rel g C (.isNull a₁) (.isNull a₂) :=
  fun M hM ρ => Outcomes.Rel.bind (ha M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.eq` in both operands. -/
theorem eq_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.eq a₁ b₁) (.eq a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.notDistinct` in both operands. -/
theorem notDistinct_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {a₁ a₂ b₁ b₂ : Expr D Γ t}
    (ha : Expr.Rel g C a₁ a₂) (hb : Expr.Rel g C b₁ b₂) :
    Expr.Rel g C (.notDistinct a₁ b₁) (.notDistinct a₂ b₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (ha M hM ρ) (hb M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.scalar` in its subquery. -/
theorem scalar_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    (m : ScalarMode) {q₁ q₂ : Plan D Γ [t]} (hq : Rel g C q₁ q₂) :
    Expr.Rel g C (.scalar m q₁) (.scalar m q₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hq M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Expr.quant` in its subquery and its predicate. -/
theorem quant_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    (k : Quant) {q₁ q₂ : Plan D Γ s} {e₁ e₂ : Expr D (.row s :: Γ) D.boolTy}
    (hq : Rel g C q₁ q₂) (he : Expr.Rel g C e₁ e₂) :
    Expr.Rel g C (.quant k q₁ e₁) (.quant k q₂ e₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hq M hM ρ) fun b =>
    Outcomes.Rel.map ofTruth
      (Outcomes.Rel.evalQuant k b fun r => Outcomes.Rel.map truthOf (he M hM (.row r ρ)))

/-- Congruence of `Expr.opaqueOp` in its argument list. -/
theorem opaqueExpr_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) {es₁ es₂ : Exprs D Γ ts}
    (h : Exprs.Rel g C es₁ es₂) :
    Expr.Rel g C (.opaqueOp op es₁) (.opaqueOp op es₂) :=
  fun M hM ρ => Outcomes.Rel.bind (h M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-! ## Congruence for `Exprs` and `Rows` -/

/-- Congruence of `Exprs.cons` in its head expression and tail list. -/
theorem exprs_cons_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {ts : Schema D} {e₁ e₂ : Expr D Γ t} {es₁ es₂ : Exprs D Γ ts}
    (he : Expr.Rel g C e₁ e₂) (hes : Exprs.Rel g C es₁ es₂) :
    Exprs.Rel g C (.cons e₁ es₁) (.cons e₂ es₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (he M hM ρ) (hes M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Rows.cons` in its head row and tail rows. -/
theorem rows_cons_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {es₁ es₂ : Exprs D Γ s} {rs₁ rs₂ : Rows D Γ s}
    (hes : Exprs.Rel g C es₁ es₂) (hrs : Rows.Rel g C rs₁ rs₂) :
    Rows.Rel g C (.cons es₁ rs₁) (.cons es₂ rs₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (hes M hM ρ) (hrs M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plans.cons` in its head plan and tail plan list. -/
theorem evalPlans_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {ss : List (Schema D)} {p₁ p₂ : Plan D Γ s} {ps₁ ps₂ : Plans D Γ ss}
    (hp : Rel g C p₁ p₂) (hps : Plans.Rel g C ps₁ ps₂) :
    Plans.Rel g C (.cons p₁ ps₁) (.cons p₂ ps₂) :=
  fun M hM ρ =>
    Outcomes.Rel.both (hp M hM ρ) (hps M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.opaquePlan` in its input plan list. -/
theorem opaquePlan_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {ins : List (Schema D)} {out : Schema D} (op : OpaquePlan D ins out)
    {ps₁ ps₂ : Plans D Γ ins} (h : Plans.Rel g C ps₁ ps₂) :
    Rel g C (.opaquePlan op ps₁) (.opaquePlan op ps₂) :=
  fun M hM ρ => Outcomes.Rel.bind (h M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-! ## Congruence for every Core `Plan` constructor and `Query` -/

/-- Congruence of `Plan.values` in its row list. -/
theorem values_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {rs₁ rs₂ : Rows D Γ s} (h : Rows.Rel g C rs₁ rs₂) :
    Rel g C (.values rs₁) (.values rs₂) :=
  h

/-- Congruence of `Plan.filter` in its input plan and predicate. -/
theorem filter_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p₁ p₂ : Plan D Γ s} {e₁ e₂ : Expr D (.row s :: Γ) D.boolTy}
    (hp : Rel g C p₁ p₂) (he : Expr.Rel g C e₁ e₂) :
    Rel g C (.filter p₁ e₁) (.filter p₂ e₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hp M hM ρ) fun b =>
      Outcomes.Rel.evalBagFilter b (fun r => Outcomes.Rel.map truthOf (he M hM (.row r ρ)))

/-- Congruence of `Plan.project` in its input plan and projection expressions. -/
theorem project_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s s' : Schema D}
    {p₁ p₂ : Plan D Γ s} {es₁ es₂ : Exprs D (.row s :: Γ) s'}
    (hp : Rel g C p₁ p₂) (hes : Exprs.Rel g C es₁ es₂) :
    Rel g C (.project p₁ es₁) (.project p₂ es₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind (hp M hM ρ) fun b =>
      Outcomes.Rel.evalBagMap b (fun r => hes M hM (.row r ρ))

/-- Congruence of `Plan.distinct` in its input plan. -/
theorem distinct_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p₁ p₂ : Plan D Γ s} (hp : Rel g C p₁ p₂) :
    Rel g C (.distinct p₁) (.distinct p₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.join` in both input plans and its join condition. -/
theorem join_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (k : JoinKind) {l₁ l₂ : Plan D Γ a} {r₁ r₂ : Plan D Γ b}
    {c₁ c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy}
    (hl : Rel g C l₁ l₂) (hr : Rel g C r₁ r₂) (hc : Expr.Rel g C c₁ c₂) :
    Rel g C (.join k l₁ r₁ c₁) (.join k l₂ r₂ c₂) := by
  cases k with
  | inner =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) fun bl br =>
      Outcomes.Rel.evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2)
        (fun xy => Outcomes.Rel.map truthOf (hc M hM (.row xy ρ)))
  | left =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) fun bl br =>
      Outcomes.Rel.evalOuterJoin false bl br
        (fun x y => Outcomes.Rel.map truthOf (hc M hM (.row (Row.append x y) ρ)))
  | full =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) fun bl br =>
      Outcomes.Rel.evalOuterJoin true bl br
        (fun x y => Outcomes.Rel.map truthOf (hc M hM (.row (Row.append x y) ρ)))
  | semi | anti | antiNA | mark | mark2 | single =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) fun bl _ =>
      Outcomes.Rel.evalPerLeftRow _ bl (fun _ => Outcomes.Rel.refl g _)
        (fun x y => Outcomes.Rel.map truthOf (hc M hM (.row (Row.append x y) ρ)))

/-- Congruence of `Plan.depJoin` in its left plan, its right plan and its join
condition. -/
theorem depJoin_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a b : Schema D} (k : DepKind) {l₁ l₂ : Plan D Γ a} {r₁ r₂ : Plan D (.row a :: Γ) b}
    {c₁ c₂ : Expr D (.row (a ++ b) :: Γ) D.boolTy}
    (hl : Rel g C l₁ l₂) (hr : Rel g C r₁ r₂) (hc : Expr.Rel g C c₁ c₂) :
    Rel g C (.depJoin k l₁ r₁ c₁) (.depJoin k l₂ r₂ c₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hl M hM ρ) fun bl =>
    Outcomes.Rel.evalPerLeftRow k bl (fun x => hr M hM (.row x ρ))
      (fun x y => Outcomes.Rel.map truthOf (hc M hM (.row (Row.append x y) ρ)))

/-- Congruence of `Plan.letRel` in its bound plan and its body. -/
theorem letRel_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a s : Schema D} {b₁ b₂ : Plan D Γ a} {body₁ body₂ : Plan D (.rel a :: Γ) s}
    (hb : Rel g C b₁ b₂) (hbody : Rel g C body₁ body₂) :
    Rel g C (.letRel b₁ body₁) (.letRel b₂ body₂) :=
  fun M hM ρ => Outcomes.Rel.bind (hb M hM ρ) fun bb =>
    Outcomes.Rel.overLists bb fun xs => hbody M hM (.rel xs ρ)

private theorem evalRecSteps_mono (all : Bool) {s : Schema D}
    {step₁ step₂ : Bag D s → Outcomes (Bag D s)}
    (hstep : ∀ w, step₂ w ⊆ step₁ w) :
    ∀ (n : Nat) (acc work : Bag D s),
      evalRecSteps all step₂ n acc work ⊆ evalRecSteps all step₁ n acc work
  | 0, _, _ => Set.Subset.rfl
  | n + 1, acc, work => by
    simp only [evalRecSteps]
    split
    · exact Set.Subset.rfl
    · refine Outcomes.Rel.bind (g := .refines) (hstep work) fun next => ?_
      cases all with
      | true => exact evalRecSteps_mono true hstep n (acc + next) next
      | false =>
        exact Outcomes.Rel.bind (g := .refines) Set.Subset.rfl fun fresh =>
          evalRecSteps_mono false hstep n (acc + fresh) fresh

private theorem diverges_mono (all : Bool) {s : Schema D}
    {step₁ step₂ : Bag D s → Outcomes (Bag D s)}
    (hstep : ∀ w, step₂ w ⊆ step₁ w) {acc₀ work₀ : Bag D s}
    (hd : Diverges all step₂ acc₀ work₀) : Diverges all step₁ acc₀ work₀ := by
  obtain ⟨acc, work, hacc, hwork, htr⟩ := hd
  refine ⟨acc, work, hacc, hwork, fun n => ?_⟩
  obtain ⟨hw, next, hnext, hrest⟩ := htr n
  exact ⟨hw, next, hstep (work n) hnext, hrest⟩

/-- Monotonicity of `evalRec` under `Outcomes.Rel g`. -/
theorem evalRec_rel {g : Guarantee} (all : Bool) {s : Schema D}
    {base₁ base₂ : Outcomes (Bag D s)} {step₁ step₂ : Bag D s → Outcomes (Bag D s)}
    (hbase : Outcomes.Rel g base₁ base₂)
    (hstep : ∀ w, Outcomes.Rel g (step₁ w) (step₂ w)) :
    Outcomes.Rel g (evalRec all base₁ step₁) (evalRec all base₂ step₂) := by
  cases g with
  | equiv =>
    have hs : step₂ = step₁ := funext hstep
    rw [hbase, hs]
    rfl
  | refines =>
    refine Outcomes.Rel.bind (g := .refines) hbase fun b₀ =>
      Outcomes.Rel.bind (g := .refines) Set.Subset.rfl fun r₀ => ?_
    rintro x (⟨n, hn⟩ | ⟨rfl, hd⟩)
    · exact Or.inl ⟨n, evalRecSteps_mono all hstep n r₀ r₀ hn⟩
    · exact Or.inr ⟨rfl, diverges_mono all hstep hd⟩
  | refinesRemoveErr =>
    intro hnoerr
    have hbase_noerr : .err ∉ base₁ := fun herr =>
      hnoerr (Or.inl ⟨rfl, herr⟩)
    have hbase_sub : base₂ ⊆ base₁ := hbase hbase_noerr
    have hsteps_sub : ∀ (n : Nat) (acc work : Bag D s),
        (∀ m, .err ∉ evalRecSteps all step₁ m acc work) →
        evalRecSteps all step₂ n acc work ⊆ evalRecSteps all step₁ n acc work := by
      intro n
      induction n with
      | zero => intro _ _ _; exact Set.Subset.rfl
      | succ n ih =>
        intro acc work hne_err x hx
        by_cases hw : work = 0
        · simpa only [evalRecSteps, hw, ↓reduceIte] using hx
        · simp only [evalRecSteps, hw, ↓reduceIte] at hx ⊢
          have hstep_noerr : .err ∉ step₁ work := fun herr =>
            hne_err 1 (by simp only [evalRecSteps, hw, ↓reduceIte]; exact Or.inl ⟨rfl, herr⟩)
          have hstep_sub : step₂ work ⊆ step₁ work := hstep work hstep_noerr
          rcases hx with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨next, hnext, hx⟩
          · exact Or.inl ⟨rfl, hstep_sub herr⟩
          · exact Or.inr (Or.inl ⟨rfl, hstep_sub hdiv⟩)
          · have hnext₁ : .ok next ∈ step₁ work := hstep_sub hnext
            refine Or.inr (Or.inr ⟨next, hnext₁, ?_⟩)
            cases all with
            | true =>
              simp only [↓reduceIte] at hx ⊢
              refine ih (acc + next) next (fun m herr => ?_) hx
              exact hne_err (m + 1) (by
                simp only [evalRecSteps, hw, ↓reduceIte]
                exact Or.inr (Or.inr ⟨next, hnext₁, herr⟩))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
              rcases hx with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨fresh, hfresh, hx⟩
              · exact Or.inl ⟨rfl, herr⟩
              · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
              · refine Or.inr (Or.inr ⟨fresh, hfresh, ih (acc + fresh) fresh (fun m herr => ?_) hx⟩)
                exact hne_err (m + 1) (by
                  simp only [evalRecSteps, hw, ↓reduceIte]
                  exact Or.inr (Or.inr ⟨next, hnext₁, Or.inr (Or.inr ⟨fresh, hfresh, herr⟩)⟩))
    intro x hx
    rcases hx with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨b₀, hb₀, hx⟩
    · exact Or.inl ⟨rfl, hbase_sub herr⟩
    · exact Or.inr (Or.inl ⟨rfl, hbase_sub hdiv⟩)
    · have hb₀₁ : .ok b₀ ∈ base₁ := hbase_sub hb₀
      refine Or.inr (Or.inr ⟨b₀, hb₀₁, ?_⟩)
      rcases hx with ⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨r₀, hr₀, hx⟩
      · exact Or.inl ⟨rfl, herr⟩
      · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
      · refine Or.inr (Or.inr ⟨r₀, hr₀, ?_⟩)
        have hr₀_noerr : ∀ m, .err ∉ evalRecSteps all step₁ m r₀ r₀ := fun m herr =>
          hnoerr (Or.inr (Or.inr ⟨b₀, hb₀₁, Or.inr (Or.inr ⟨r₀, hr₀, Or.inl ⟨m, herr⟩⟩)⟩))
        rcases hx with ⟨n, hn⟩ | ⟨rfl, hd⟩
        · exact Or.inl ⟨n, hsteps_sub n r₀ r₀ hr₀_noerr hn⟩
        · obtain ⟨acc, work, hacc0, hwork0, htr⟩ := hd
          have hinv : ∀ k, (∀ m, .err ∉ evalRecSteps all step₁ m (acc k) (work k)) := by
            intro k
            induction k with
            | zero => simpa only [hacc0, hwork0] using hr₀_noerr
            | succ k ih =>
              obtain ⟨hwk, next, hnext, hrest⟩ := htr k
              have hstep_noerr : .err ∉ step₁ (work k) := fun herr =>
                ih 1 (by simp only [evalRecSteps, hwk, ↓reduceIte]; exact Or.inl ⟨rfl, herr⟩)
              have hnext₁ : .ok next ∈ step₁ (work k) := hstep (work k) hstep_noerr hnext
              intro m herr
              cases all with
              | true =>
                simp only [↓reduceIte] at hrest
                rw [hrest.1, hrest.2] at herr
                exact ih (m + 1) (by
                  simp only [evalRecSteps, hwk, ↓reduceIte]
                  exact Or.inr (Or.inr ⟨next, hnext₁, herr⟩))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hrest
                obtain ⟨fresh, hfresh, hacc', hwork'⟩ := hrest
                rw [hacc', hwork'] at herr
                exact ih (m + 1) (by
                  simp only [evalRecSteps, hwk, ↓reduceIte]
                  exact Or.inr (Or.inr ⟨next, hnext₁,
                    Or.inr (Or.inr ⟨fresh, ⟨fresh, hfresh, rfl⟩, herr⟩)⟩))
          refine Or.inr ⟨rfl, acc, work, hacc0, hwork0, fun n => ?_⟩
          obtain ⟨hwn, next, hnext, hrest⟩ := htr n
          have hstep_noerr : .err ∉ step₁ (work n) := fun herr =>
            hinv n 1 (by simp only [evalRecSteps, hwn, ↓reduceIte]; exact Or.inl ⟨rfl, herr⟩)
          exact ⟨hwn, next, hstep (work n) hstep_noerr hnext, hrest⟩

/-- Congruence of `Plan.letRec` in its base plan, recursive step plan, and body. -/
theorem letRec_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {a s : Schema D} (all : Bool) {base₁ base₂ : Plan D Γ a}
    {step₁ step₂ : Plan D (.rel a :: Γ) a} {body₁ body₂ : Plan D (.rel a :: Γ) s}
    (hbase : Rel g C base₁ base₂) (hstep : Rel g C step₁ step₂) (hbody : Rel g C body₁ body₂) :
    Rel g C (.letRec all base₁ step₁ body₁) (.letRec all base₂ step₂ body₂) :=
  fun M hM ρ =>
    Outcomes.Rel.bind
      (evalRec_rel all (hbase M hM ρ) fun w =>
        Outcomes.Rel.overLists w fun xs => hstep M hM (.rel xs ρ))
      fun res => Outcomes.Rel.overLists res fun xs => hbody M hM (.rel xs ρ)

/-- Congruence of `Plan.setOp` in both input plans. -/
theorem setOp_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} (op : SetOp) (all : Bool) {l₁ l₂ r₁ r₂ : Plan D Γ s}
    (hl : Rel g C l₁ l₂) (hr : Rel g C r₁ r₂) :
    Rel g C (.setOp op all l₁ r₁) (.setOp op all l₂ r₂) := by
  cases op with
  | union =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)
  | intersect =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)
  | except =>
    intro M hM ρ
    exact Outcomes.Rel.both (hl M hM ρ) (hr M hM ρ) (fun _ _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.limit` in its input plan. -/
theorem limit_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p₁ p₂ : Plan D Γ s} (keys : List (SortKey s)) (fetch : Option Nat) (offset : Nat)
    (hp : Rel g C p₁ p₂) :
    Rel g C (.limit p₁ keys fetch offset) (.limit p₂ keys fetch offset) :=
  fun M hM ρ => Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.window` in its input plan. -/
theorem window_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D} {s ws : Schema D}
    {p₁ p₂ : Plan D Γ s} (calls : WinCalls D s ws) (hp : Rel g C p₁ p₂) :
    Rel g C (.window p₁ calls) (.window p₂ calls) :=
  fun M hM ρ => Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Plan.aggregate` in its input plan. -/
theorem aggregate_congr {g : Guarantee} {C : List (Constraint D)} {Γ : Ctx D}
    {s ks as : Schema D} {p₁ p₂ : Plan D Γ s} (grp : Group s ks) (aggs : AggCalls D s as)
    (hp : Rel g C p₁ p₂) :
    Rel g C (.aggregate p₁ grp aggs) (.aggregate p₂ grp aggs) := by
  intro M hM ρ
  cases grp with
  | scalar =>
    simp only [eval]
    exact Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)
  | keys cols =>
    simp only [eval]
    exact Outcomes.Rel.bind (hp M hM ρ) (fun _ => Outcomes.Rel.refl g _)

/-- Congruence of `Query` in its underlying plan. -/
theorem query_congr {g : Guarantee} {C : List (Constraint D)} {params full out : Schema D}
    {p₁ p₂ : Plan D [.row params] full} (order : List (SortKey full)) (fetch : Option Nat)
    (offset : Nat) (output : Cols full out) (hp : Rel g C p₁ p₂) :
    Query.Rel g C ⟨full, p₁, order, fetch, offset, output⟩
      ⟨full, p₂, order, fetch, offset, output⟩ :=
  fun M hM args => Outcomes.Rel.bind (hp M hM (.row args .nil)) (fun _ => Outcomes.Rel.refl g _)

/-! ## Non-vacuity examples -/

/-- Concrete example: congruence lifts a filter-predicate rewrite through
`distinct` and `filter` at any guarantee `g`. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) (g : Guarantee) :
    Rel g [] (.distinct (.filter (.scan t) (.and e (.lit (some (D.ofBool true))))))
      (.distinct (.filter (.scan t) (.and e (.lit (some (D.ofBool true)))))) :=
  distinct_congr (filter_congr (Rel.refl g [] (.scan t))
    (and_congr (Expr.Rel.refl g [] e) (Expr.Rel.refl g [] _)))

/-- Concrete example: congruence lifts a plan rewrite into a top-level `Query`. -/
example (t : Table D) (output : Cols t.schema t.schema) :
    Query.Equiv (params := []) []
      ⟨t.schema, .scan t, [], none, 0, output⟩
      ⟨t.schema, .scan t, [], none, 0, output⟩ :=
  query_congr [] none 0 output (Rel.refl .equiv [] (.scan t))

/-- Concrete example: congruence lifts a plan rewrite into a parameterized top-level
`Query` with non-empty parameter schema `[t₁, t₂]`. -/
example (t₁ t₂ : D.Ty) (t : Table D) (output : Cols t.schema t.schema) :
    Query.Equiv (params := [t₁, t₂]) []
      ⟨t.schema, .filter (.scan t) (.eq (.var (.there (.here .here))) (.var (.there (.here .here)))),
        [], none, 0, output⟩
      ⟨t.schema, .filter (.scan t) (.eq (.var (.there (.here .here))) (.var (.there (.here .here)))),
        [], none, 0, output⟩ :=
  query_congr [] none 0 output (Rel.refl .equiv [] _)

/-- Concrete example: congruence lifts rewrites of a bound plan, a dependent
join's sides and its condition through `letRel` and `depJoin`, here the plan
`WITH v AS (t) SELECT * FROM v WHERE EXISTS (SELECT * FROM v)` in its dependent
join form. -/
example (t : Table D) (g : Guarantee) :
    Rel (Γ := []) g []
      (.letRel (.scan t) (.depJoin .semi (.relRef .here) (.relRef (.there .here))
        (.lit (some (D.ofBool true)))))
      (.letRel (.scan t) (.depJoin .semi (.relRef .here) (.relRef (.there .here))
        (.lit (some (D.ofBool true))))) :=
  letRel_congr (Rel.refl g [] _)
    (depJoin_congr .semi (Rel.refl g [] _) (Rel.refl g [] _) (Expr.Rel.refl g [] _))

end Sqlemma
