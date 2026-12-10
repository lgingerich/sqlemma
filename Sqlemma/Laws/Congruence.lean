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
