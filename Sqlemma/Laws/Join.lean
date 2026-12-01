module

public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Join

/-!
# Join laws and rule soundness

Proves inner join commutation (`join_comm`) and inner join association in both
directions (`join_assoc_right_equiv`, `join_assoc_right`,
`join_assoc_left_equiv`, `join_assoc_left`), together with the soundness of
`joinComm`, `joinAssocRight`, `joinAssocRightEquiv`, `joinAssocLeft` and
`joinAssocLeftEquiv` (`SPEC.md` §6.5, §8.1, §12).

No theorem statement contains a schema cast or `HEq`; column layout is restored
by `Plan.project` with `Exprs.ofCols`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Bag helpers for products and joins -/

private theorem eval_join_inner (M : Model D) {Γ : Ctx D} {a b : Schema D}
    (ρ : Valuation D Γ) (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    eval M ρ (.join .inner l r c) =
      Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c).map truthOf :=
  rfl

private theorem outcomes_map_map {α β γ : Type} (ox : Outcomes α) (f : α → β) (g : β → γ) :
    (ox.map f).map g = ox.map (g ∘ f) := by
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    cases x <;> rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.map f, ⟨x, hx, rfl⟩, ?_⟩
    cases x <;> rfl

private theorem product_map_eq_bind {α β γ : Type} (bl : Multiset α) (br : Multiset β)
    (f : α → β → γ) :
    (bl.product br).map (fun xy => f xy.1 xy.2) =
      bl.bind fun x => br.map fun y => f x y := by
  simp only [Multiset.product, Multiset.map_bind, Multiset.map_map, Function.comp_def]

private theorem bind_map_comm {α β γ : Type} (bl : Multiset α) (br : Multiset β)
    (f : α → β → γ) :
    (br.bind fun y => bl.map fun x => f x y) =
      (bl.bind fun x => br.map fun y => f x y) := by
  induction bl using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.bind_zero, Multiset.zero_bind]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, ← ih]
    clear ih
    induction br using Multiset.induction_on with
    | empty =>
      simp only [Multiset.zero_bind, Multiset.map_zero, add_zero]
    | cons b t ih' =>
      simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons,
        ih', add_left_comm]

private theorem product_swap_map {α β γ : Type} (bl : Multiset α) (br : Multiset β)
    (f : α → β → γ) :
    (br.product bl).map (fun yx => f yx.2 yx.1) =
      (bl.product br).map (fun xy => f xy.1 xy.2) := by
  rw [product_map_eq_bind (f := fun y x => f x y), product_map_eq_bind, bind_map_comm]

private theorem filter_bind_singleton {α : Type} (b : Multiset α) (P : α → Prop)
    [DecidablePred P] :
    b.filter P = b.bind fun x => if P x then {x} else 0 := by
  induction b using Multiset.induction_on with
  | empty =>
    simp only [Multiset.filter_zero, Multiset.zero_bind]
  | cons a s ih =>
    by_cases ha : P a <;>
      simp only [Multiset.filter_cons, Multiset.cons_bind, ih, ha, ↓reduceIte,
        Multiset.singleton_add, zero_add]

private theorem bind_map_eq {α β γ : Type} (b : Multiset α) (f : α → β) (g : β → Multiset γ) :
    (b.map f).bind g = b.bind fun x => g (f x) := by
  induction b using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.zero_bind]
  | cons a s ih => simp only [Multiset.map_cons, Multiset.cons_bind, ih]

private theorem filter_product_append {a b : Schema D}
    (bl : Bag D a) (br : Bag D b) (P : Row D (a ++ b) → Prop) [DecidablePred P] :
    ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter P =
      bl.bind fun x => br.bind fun y => if P (Row.append x y) then {Row.append x y} else 0 := by
  rw [product_map_eq_bind, filter_bind_singleton, Multiset.bind_assoc]
  congr 1; funext x
  rw [bind_map_eq]

private theorem evalE_map_truthOf_nonempty (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    ((evalE M ρ e).map truthOf).Nonempty := by
  obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
  exact ⟨r.map truthOf, r, hr, rfl⟩

private theorem evalE_map_truthOf_subsingleton (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {e : Expr D Γ D.boolTy} (hsub : (evalE M ρ e).Subsingleton) :
    ((evalE M ρ e).map truthOf).Subsingleton := by
  rintro r₁ ⟨x₁, hx₁, rfl⟩ r₂ ⟨x₂, hx₂, rfl⟩
  rw [hsub hx₁ hx₂]

private theorem det_ne_error {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
    {c : Expr D (.row s :: Γ) D.boolTy} {f : Row D s → Except Unit (Option Bool)}
    (hf : ∀ r, (evalE M (.row r ρ) c).map truthOf = {f r})
    (herr : ∀ r, .error () ∉ evalE M (.row r ρ) c) (r : Row D s) :
    f r ≠ .error () := by
  intro he
  have hmem : .error () ∈ (evalE M (.row r ρ) c).map truthOf := by rw [hf r, he]; rfl
  rcases hmem with ⟨x, hx, hxe⟩
  cases x with
  | error u => cases u; exact herr r hx
  | ok _ => cases hxe

/-- Pure bag identity for right-associating two filtered inner joins and
restoring the `(a ++ b) ++ d` column layout with `Cols.assocRight`. -/
private theorem assoc_right_bags {a b d : Schema D}
    (bp : Bag D a) (bq : Bag D b) (br : Bag D d)
    (P₁ : Row D (a ++ b) → Prop) [DecidablePred P₁]
    (P₂ : Row D (b ++ d) → Prop) [DecidablePred P₂]
    (P₁' : Row D (a ++ (b ++ d)) → Prop) [DecidablePred P₁']
    (P₂' : Row D ((a ++ b) ++ d) → Prop) [DecidablePred P₂']
    (h₁ : ∀ (x : Row D a) (y : Row D b) (z : Row D d),
      P₁' (Row.append x (Row.append y z)) ↔ P₁ (Row.append x y))
    (h₂ : ∀ (x : Row D a) (y : Row D b) (z : Row D d),
      P₂' (Row.append (Row.append x y) z) ↔ P₂ (Row.append y z)) :
    ((((((bp.product bq).map fun xy => Row.append xy.1 xy.2).filter P₁).product br).map
        fun xyz => Row.append xyz.1 xyz.2).filter P₂') =
    ((((bp.product
        (((bq.product br).map fun yz => Row.append yz.1 yz.2).filter P₂)).map
        fun xyz => Row.append xyz.1 xyz.2).filter P₁').map
        fun r => r.select (Cols.assocRight a b d)) := by
  rw [filter_product_append, filter_product_append, filter_product_append, filter_product_append]
  rw [Multiset.bind_assoc, Multiset.map_bind]
  congr 1; funext x
  rw [Multiset.bind_assoc, Multiset.bind_assoc, Multiset.map_bind]
  congr 1; funext y
  rw [Multiset.bind_assoc, Multiset.map_bind]
  by_cases hp₁ : P₁ (Row.append x y)
  · simp only [hp₁, ↓reduceIte, Multiset.singleton_bind]
    congr 1; funext z
    by_cases hp₂ : P₂ (Row.append y z)
    · have hp₂' : P₂' (Row.append (Row.append x y) z) := (h₂ x y z).mpr hp₂
      have hp₁' : P₁' (Row.append x (Row.append y z)) := (h₁ x y z).mpr hp₁
      simp only [hp₂, hp₂', hp₁', ↓reduceIte, Multiset.singleton_bind, Multiset.map_singleton,
        Row.select_assocRight]
    · have hp₂' : ¬ P₂' (Row.append (Row.append x y) z) := fun h => hp₂ ((h₂ x y z).mp h)
      simp only [hp₂, hp₂', ↓reduceIte, Multiset.zero_bind, Multiset.map_zero]
  · simp only [hp₁, ↓reduceIte, Multiset.zero_bind]
    symm
    have hzero : ∀ z : Row D d,
        (((if P₂ (Row.append y z) then ({Row.append y z} : Bag D (b ++ d)) else 0).bind fun yz =>
          if P₁' (Row.append x yz) then ({Row.append x yz} : Bag D (a ++ (b ++ d))) else 0).map
            fun r => r.select (Cols.assocRight a b d)) = 0 := by
      intro z
      by_cases hp₂ : P₂ (Row.append y z)
      · have hp₁' : ¬ P₁' (Row.append x (Row.append y z)) := fun h => hp₁ ((h₁ x y z).mp h)
        simp only [hp₂, hp₁', ↓reduceIte, Multiset.singleton_bind, Multiset.map_zero]
      · simp only [hp₂, ↓reduceIte, Multiset.zero_bind, Multiset.map_zero]
    simp only [hzero, Multiset.bind_zero]

/-- Pure bag identity for left-associating two filtered inner joins and
restoring the `a ++ (b ++ d)` column layout with `Cols.assocLeft`. -/
private theorem assoc_left_bags {a b d : Schema D}
    (bp : Bag D a) (bq : Bag D b) (br : Bag D d)
    (P₁ : Row D (a ++ b) → Prop) [DecidablePred P₁]
    (P₂ : Row D (b ++ d) → Prop) [DecidablePred P₂]
    (P₁' : Row D (a ++ (b ++ d)) → Prop) [DecidablePred P₁']
    (P₂' : Row D ((a ++ b) ++ d) → Prop) [DecidablePred P₂']
    (h₁ : ∀ (x : Row D a) (y : Row D b) (z : Row D d),
      P₁' (Row.append x (Row.append y z)) ↔ P₁ (Row.append x y))
    (h₂ : ∀ (x : Row D a) (y : Row D b) (z : Row D d),
      P₂' (Row.append (Row.append x y) z) ↔ P₂ (Row.append y z)) :
    ((((bp.product
        (((bq.product br).map fun yz => Row.append yz.1 yz.2).filter P₂)).map
        fun xyz => Row.append xyz.1 xyz.2).filter P₁')) =
    (((((((bp.product bq).map fun xy => Row.append xy.1 xy.2).filter P₁).product br).map
        fun xyz => Row.append xyz.1 xyz.2).filter P₂').map
        fun r => r.select (Cols.assocLeft a b d)) := by
  rw [filter_product_append, filter_product_append, filter_product_append, filter_product_append]
  rw [Multiset.bind_assoc, Multiset.map_bind]
  congr 1; funext x
  rw [Multiset.bind_assoc, Multiset.bind_assoc, Multiset.map_bind]
  congr 1; funext y
  rw [Multiset.bind_assoc, Multiset.map_bind]
  by_cases hp₁ : P₁ (Row.append x y)
  · simp only [hp₁, ↓reduceIte, Multiset.singleton_bind, Multiset.map_bind]
    congr 1; funext z
    by_cases hp₂ : P₂ (Row.append y z)
    · have hp₂' : P₂' (Row.append (Row.append x y) z) := (h₂ x y z).mpr hp₂
      have hp₁' : P₁' (Row.append x (Row.append y z)) := (h₁ x y z).mpr hp₁
      simp only [hp₂, hp₂', hp₁', ↓reduceIte, Multiset.singleton_bind, Multiset.map_singleton,
        Row.select_assocLeft]
    · have hp₂' : ¬ P₂' (Row.append (Row.append x y) z) := fun h => hp₂ ((h₂ x y z).mp h)
      simp only [hp₂, hp₂', ↓reduceIte, Multiset.zero_bind, Multiset.map_zero]
  · simp only [hp₁, ↓reduceIte, Multiset.zero_bind]
    have hzero : ∀ z : Row D d,
        ((if P₂ (Row.append y z) then ({Row.append y z} : Bag D (b ++ d)) else 0).bind fun yz =>
          if P₁' (Row.append x yz) then ({Row.append x yz} : Bag D (a ++ (b ++ d))) else 0) = 0 := by
      intro z
      by_cases hp₂ : P₂ (Row.append y z)
      · have hp₁' : ¬ P₁' (Row.append x (Row.append y z)) := fun h => hp₁ ((h₁ x y z).mp h)
        simp only [hp₂, hp₁', ↓reduceIte, Multiset.singleton_bind]
      · simp only [hp₂, ↓reduceIte, Multiset.zero_bind]
    simp only [hzero, Multiset.bind_zero]

/-! ## Inner join commutation -/

/-- Commuting an inner join and restoring the original column order with
`project` is unconditionally an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem join_comm {C : List (Constraint D)} {Γ : Ctx D} {a b : Schema D}
    (l : Plan D Γ a) (r : Plan D Γ b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Equiv C
      (.join .inner l r c)
      (.project
        (.join .inner r l (c.rename (Ren.mapHead Col.swap)))
        (Exprs.ofCols (Cols.swap a b))) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval_project_ofCols]
  rw [eval_join_inner, eval_join_inner, Outcomes.map_both]
  rw [Outcomes.both_comm (eval M ρ r) (eval M ρ l)]
  congr 1; funext bl br
  rw [evalBagFilter_map, outcomes_map_map]
  have hcomp : ((Multiset.map fun row : Row D (b ++ a) => row.select (Cols.swap a b)) ∘
        Multiset.map fun yx : Row D b × Row D a => Row.append yx.1 yx.2) =
      Multiset.map fun yx : Row D b × Row D a => Row.append yx.2 yx.1 := by
    funext s
    simp only [Function.comp_def, Multiset.map_map]
    congr 1; funext yx
    exact Row.select_swap yx.2 yx.1
  rw [hcomp]
  have hpred : (fun yx : Row D b × Row D a =>
        (evalE M (.row (Row.append yx.1 yx.2) ρ) (c.rename (Ren.mapHead Col.swap))).map truthOf) =
      (fun yx : Row D b × Row D a =>
        (evalE M (.row (Row.append yx.2 yx.1) ρ) c).map truthOf) := by
    funext yx
    rw [evalE_rename M (RenAgrees.mapHead Col.swap ρ (Row.get_append_swap yx.2 yx.1)) c]
  rw [hpred,
    ← evalBagFilter_map (br.product bl) (fun yx => Row.append yx.2 yx.1)
      (fun xy => (evalE M (.row xy ρ) c).map truthOf),
    product_swap_map]

/-! ## Inner join association -/

private theorem evalE_inlAssoc_row (M : Model D) {Γ : Ctx D} {a b d : Schema D}
    (ρ : Valuation D Γ) (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (xyz : Row D (a ++ (b ++ d))) :
    evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc)) =
      evalE M (.row (Row.append xyz.split.1 xyz.split.2.split.1) ρ) c₁ := by
  have hrow : Row.append xyz.split.1 (Row.append xyz.split.2.split.1 xyz.split.2.split.2) = xyz := by
    rw [Row.append_split, Row.append_split]
  conv_lhs => rw [← hrow]
  exact evalE_rename M
    (RenAgrees.mapHead Col.inlAssoc ρ
      (Row.get_append_inlAssoc xyz.split.1 xyz.split.2.split.1 xyz.split.2.split.2)) c₁

private theorem evalE_inrAssoc_row (M : Model D) {Γ : Ctx D} {a b d : Schema D}
    (ρ : Valuation D Γ) (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (xyz : Row D ((a ++ b) ++ d)) :
    evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc)) =
      evalE M (.row (Row.append xyz.split.1.split.2 xyz.split.2) ρ) c₂ := by
  have hrow : Row.append (Row.append xyz.split.1.split.1 xyz.split.1.split.2) xyz.split.2 = xyz := by
    rw [Row.append_split, Row.append_split]
  conv_lhs => rw [← hrow]
  exact evalE_rename M
    (RenAgrees.mapHead Col.inrAssoc ρ
      (Row.get_append_inrAssoc xyz.split.1.split.1 xyz.split.1.split.2 xyz.split.2)) c₂

/-- Bag-level step for right-associating two inner joins when both conditions
are deterministic and `c₂` is error-free. -/
private theorem join_assoc_right_bag_step {M : Model D} {Γ : Ctx D} {a b d : Schema D}
    {ρ : Valuation D Γ} (bp : Bag D a) (bq : Bag D b) (br : Bag D d)
    {c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy}
    {c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy}
    (hc₂_err : ∀ yz : Row D (b ++ d), .error () ∉ evalE M (.row yz ρ) c₂)
    (hc₁_det : ∀ xy : Row D (a ++ b), (evalE M (.row xy ρ) c₁).Subsingleton)
    (hc₂_det : ∀ yz : Row D (b ++ d), (evalE M (.row yz ρ) c₂).Subsingleton)
    {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨
      (g = .equiv ∧ ∀ xy : Row D (a ++ b), .error () ∉ evalE M (.row xy ρ) c₁)) :
    Outcomes.Rel g
      ((evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c₁).map truthOf).bind fun bpq =>
        evalBagFilter ((bpq.product br).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf)
      ((evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
          (evalE M (.row yz ρ) c₂).map truthOf).bind fun bqr =>
        (evalBagFilter ((bp.product bqr).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf).map
          (Multiset.map fun row => row.select (Cols.assocRight a b d))) := by
  obtain ⟨f₁, hf₁⟩ := exists_det_of_nonempty_subsingleton
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun xy => evalE_map_truthOf_subsingleton M (.row xy ρ) (hc₁_det xy))
  obtain ⟨f₂, hf₂⟩ := exists_det_of_nonempty_subsingleton
    (fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun yz => evalE_map_truthOf_subsingleton M (.row yz ρ) (hc₂_det yz))
  have hf₂_ok : ∀ yz, f₂ yz ≠ .error () := det_ne_error hf₂ hc₂_err
  let f₁' : Row D (a ++ (b ++ d)) → Except Unit (Option Bool) :=
    fun xyz => f₁ (Row.append xyz.split.1 xyz.split.2.split.1)
  let f₂' : Row D ((a ++ b) ++ d) → Except Unit (Option Bool) :=
    fun xyz => f₂ (Row.append xyz.split.1.split.2 xyz.split.2)
  have hf₁'_eq : ∀ xyz, (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf =
      {f₁' xyz} := fun xyz => by rw [evalE_inlAssoc_row, hf₁]
  have hf₂'_eq : ∀ xyz, (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf =
      {f₂' xyz} := fun xyz => by rw [evalE_inrAssoc_row, hf₂]
  rw [show (fun xy => (evalE M (.row xy ρ) c₁).map truthOf) = (fun xy => {f₁ xy}) from funext hf₁,
    show (fun yz => (evalE M (.row yz ρ) c₂).map truthOf) = (fun yz => {f₂ yz}) from funext hf₂,
    show (fun xyz => (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf) =
      (fun xyz => {f₁' xyz}) from funext hf₁'_eq,
    show (fun xyz => (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf) =
      (fun xyz => {f₂' xyz}) from funext hf₂'_eq]
  rw [evalBagFilter_singleton, evalBagFilter_singleton]
  have hno_err₂ : ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .error () :=
    fun ⟨yz, _, herr⟩ => hf₂_ok yz herr
  simp only [hno_err₂, ↓reduceIte, Outcomes.bind_pure]
  rw [evalBagFilter_singleton]
  have hbags := assoc_right_bags bp bq br
    (fun xy => isOkTrue (f₁ xy) = true) (fun yz => isOkTrue (f₂ yz) = true)
    (fun xyz => isOkTrue (f₁' xyz) = true) (fun xyz => isOkTrue (f₂' xyz) = true)
    (fun x y z => by simp only [f₁', Row.split_append])
    (fun x y z => by simp only [f₂', Row.split_append])
  have hno_err₂' : ∀ s : Multiset (Row D ((a ++ b) ++ d)), ¬ ∃ xyz ∈ s, f₂' xyz = .error () :=
    fun _ ⟨xyz, _, herr⟩ => hf₂_ok _ herr
  rcases hg with rfl | ⟨rfl, hc₁_err⟩
  · intro hne
    have hno_err₁ : ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2),
        f₁ xy = .error () := fun herr => hne (by simp only [herr, ↓reduceIte, Outcomes.bind_err]; rfl)
    have hno_err₁' : ¬ ∃ xyz ∈ (bp.product
          (((bq.product br).map fun yz => Row.append yz.1 yz.2).filter
            (fun yz => isOkTrue (f₂ yz) = true))).map (fun xyz => Row.append xyz.1 xyz.2),
        f₁' xyz = .error () := by
      rintro ⟨_, hmem, herr⟩
      obtain ⟨⟨x, yz⟩, hprod, rfl⟩ := Multiset.mem_map.mp hmem
      obtain ⟨hx, hyz⟩ := Multiset.mem_product.mp hprod
      obtain ⟨⟨⟨y, z⟩, hyz', rfl⟩, _⟩ := (Multiset.mem_filter.mp hyz).imp_left Multiset.mem_map.mp
      simp only [f₁', Row.split_append] at herr
      exact hno_err₁ ⟨Row.append x y,
        Multiset.mem_map.mpr ⟨(x, y), Multiset.mem_product.mpr ⟨hx, (Multiset.mem_product.mp hyz').1⟩, rfl⟩, herr⟩
    simp only [hno_err₁, hno_err₁', ↓reduceIte, Outcomes.bind_pure, Outcomes.map_pure]
    rw [evalBagFilter_singleton]
    simp only [hno_err₂', ↓reduceIte, hbags]
    exact Set.Subset.refl _
  · have hf₁_ok : ∀ xy, f₁ xy ≠ .error () := det_ne_error hf₁ hc₁_err
    have hno_err₁ : ∀ s : Multiset (Row D (a ++ b)), ¬ ∃ xy ∈ s, f₁ xy = .error () :=
      fun _ ⟨xy, _, herr⟩ => hf₁_ok xy herr
    have hno_err₁' : ∀ s : Multiset (Row D (a ++ (b ++ d))), ¬ ∃ xyz ∈ s, f₁' xyz = .error () :=
      fun _ ⟨xyz, _, herr⟩ => hf₁_ok _ herr
    simp only [Outcomes.Rel, hno_err₁, hno_err₁', ↓reduceIte, Outcomes.bind_pure, Outcomes.map_pure]
    rw [evalBagFilter_singleton]
    simp only [hno_err₂', ↓reduceIte, hbags]

/-- Bag-level step for left-associating two inner joins when both conditions
are deterministic and `c₁` is error-free. -/
private theorem join_assoc_left_bag_step {M : Model D} {Γ : Ctx D} {a b d : Schema D}
    {ρ : Valuation D Γ} (bp : Bag D a) (bq : Bag D b) (br : Bag D d)
    {c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy}
    {c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy}
    (hc₁_err : ∀ xy : Row D (a ++ b), .error () ∉ evalE M (.row xy ρ) c₁)
    (hc₁_det : ∀ xy : Row D (a ++ b), (evalE M (.row xy ρ) c₁).Subsingleton)
    (hc₂_det : ∀ yz : Row D (b ++ d), (evalE M (.row yz ρ) c₂).Subsingleton)
    {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨
      (g = .equiv ∧ ∀ yz : Row D (b ++ d), .error () ∉ evalE M (.row yz ρ) c₂)) :
    Outcomes.Rel g
      ((evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
          (evalE M (.row yz ρ) c₂).map truthOf).bind fun bqr =>
        evalBagFilter ((bp.product bqr).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf)
      ((evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c₁).map truthOf).bind fun bpq =>
        (evalBagFilter ((bpq.product br).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf).map
          (Multiset.map fun row => row.select (Cols.assocLeft a b d))) := by
  obtain ⟨f₁, hf₁⟩ := exists_det_of_nonempty_subsingleton
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun xy => evalE_map_truthOf_subsingleton M (.row xy ρ) (hc₁_det xy))
  obtain ⟨f₂, hf₂⟩ := exists_det_of_nonempty_subsingleton
    (fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun yz => evalE_map_truthOf_subsingleton M (.row yz ρ) (hc₂_det yz))
  have hf₁_ok : ∀ xy, f₁ xy ≠ .error () := det_ne_error hf₁ hc₁_err
  let f₁' : Row D (a ++ (b ++ d)) → Except Unit (Option Bool) :=
    fun xyz => f₁ (Row.append xyz.split.1 xyz.split.2.split.1)
  let f₂' : Row D ((a ++ b) ++ d) → Except Unit (Option Bool) :=
    fun xyz => f₂ (Row.append xyz.split.1.split.2 xyz.split.2)
  have hf₁'_eq : ∀ xyz, (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf =
      {f₁' xyz} := fun xyz => by rw [evalE_inlAssoc_row, hf₁]
  have hf₂'_eq : ∀ xyz, (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf =
      {f₂' xyz} := fun xyz => by rw [evalE_inrAssoc_row, hf₂]
  rw [show (fun xy => (evalE M (.row xy ρ) c₁).map truthOf) = (fun xy => {f₁ xy}) from funext hf₁,
    show (fun yz => (evalE M (.row yz ρ) c₂).map truthOf) = (fun yz => {f₂ yz}) from funext hf₂,
    show (fun xyz => (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf) =
      (fun xyz => {f₁' xyz}) from funext hf₁'_eq,
    show (fun xyz => (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf) =
      (fun xyz => {f₂' xyz}) from funext hf₂'_eq]
  rw [evalBagFilter_singleton, evalBagFilter_singleton]
  have hno_err₁ : ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2), f₁ xy = .error () :=
    fun ⟨xy, _, herr⟩ => hf₁_ok xy herr
  simp only [hno_err₁, ↓reduceIte, Outcomes.bind_pure]
  rw [evalBagFilter_singleton]
  have hbags := assoc_left_bags bp bq br
    (fun xy => isOkTrue (f₁ xy) = true) (fun yz => isOkTrue (f₂ yz) = true)
    (fun xyz => isOkTrue (f₁' xyz) = true) (fun xyz => isOkTrue (f₂' xyz) = true)
    (fun x y z => by simp only [f₁', Row.split_append])
    (fun x y z => by simp only [f₂', Row.split_append])
  have hno_err₁' : ∀ s : Multiset (Row D (a ++ (b ++ d))), ¬ ∃ xyz ∈ s, f₁' xyz = .error () :=
    fun _ ⟨xyz, _, herr⟩ => hf₁_ok _ herr
  rcases hg with rfl | ⟨rfl, hc₂_err⟩
  · intro hne
    have hno_err₂ : ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2),
        f₂ yz = .error () := fun herr => hne (by simp only [herr, ↓reduceIte, Outcomes.bind_err]; rfl)
    have hno_err₂' : ¬ ∃ xyz ∈ ((((bp.product bq).map fun xy => Row.append xy.1 xy.2).filter
          (fun xy => isOkTrue (f₁ xy) = true)).product br).map (fun xyz => Row.append xyz.1 xyz.2),
        f₂' xyz = .error () := by
      rintro ⟨_, hmem, herr⟩
      obtain ⟨⟨xy, z⟩, hprod, rfl⟩ := Multiset.mem_map.mp hmem
      obtain ⟨hxy, hz⟩ := Multiset.mem_product.mp hprod
      obtain ⟨⟨⟨x, y⟩, hxy', rfl⟩, _⟩ := (Multiset.mem_filter.mp hxy).imp_left Multiset.mem_map.mp
      simp only [f₂', Row.split_append] at herr
      exact hno_err₂ ⟨Row.append y z,
        Multiset.mem_map.mpr ⟨(y, z), Multiset.mem_product.mpr ⟨(Multiset.mem_product.mp hxy').2, hz⟩, rfl⟩, herr⟩
    simp only [hno_err₂, hno_err₂', ↓reduceIte, Outcomes.bind_pure, Outcomes.map_pure]
    rw [evalBagFilter_singleton]
    simp only [hno_err₁', ↓reduceIte, hbags]
    exact Set.Subset.refl _
  · have hf₂_ok : ∀ yz, f₂ yz ≠ .error () := det_ne_error hf₂ hc₂_err
    have hno_err₂ : ∀ s : Multiset (Row D (b ++ d)), ¬ ∃ yz ∈ s, f₂ yz = .error () :=
      fun _ ⟨yz, _, herr⟩ => hf₂_ok yz herr
    have hno_err₂' : ∀ s : Multiset (Row D ((a ++ b) ++ d)), ¬ ∃ xyz ∈ s, f₂' xyz = .error () :=
      fun _ ⟨xyz, _, herr⟩ => hf₂_ok _ herr
    simp only [Outcomes.Rel, hno_err₂, hno_err₂', ↓reduceIte, Outcomes.bind_pure, Outcomes.map_pure]
    rw [evalBagFilter_singleton]
    simp only [hno_err₁', ↓reduceIte, hbags]

/-- Right-associating `(p ⋈[c₁] q) ⋈[c₂] r` into `π[assocRight](p ⋈[c₁'] (q ⋈[c₂] r))`
is an equivalence (`Equiv`) when both join conditions are deterministic and
error-free (`SPEC.md` §6.5). -/
theorem join_assoc_right_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁) (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂) :
    Equiv C
      (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight a b d))) := by
  intro M hM ρ
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  exact Outcomes.Rel.both_assoc
    (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
    (fun bp bq => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun bq br => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun bp bq br =>
      join_assoc_right_bag_step bp bq br
        (fun yz => hc₂_err M hM (.row yz ρ))
        (fun xy => hc₁_det M hM (.row xy ρ))
        (fun yz => hc₂_det M hM (.row yz ρ))
        (Or.inr ⟨rfl, fun xy => hc₁_err M hM (.row xy ρ)⟩))

/-- Right-associating `(p ⋈[c₁] q) ⋈[c₂] r` into `π[assocRight](p ⋈[c₁'] (q ⋈[c₂] r))`
is an error-removing refinement (`RefinesRemoveErr`) when both join conditions
are deterministic and `c₂` (the condition moving inward) is error-free
(`SPEC.md` §6.5). -/
theorem join_assoc_right {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂) :
    RefinesRemoveErr C
      (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight a b d))) := by
  intro M hM ρ
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  exact Outcomes.Rel.both_assoc
    (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
    (fun bp bq => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun bq br => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun bp bq br =>
      join_assoc_right_bag_step bp bq br
        (fun yz => hc₂_err M hM (.row yz ρ))
        (fun xy => hc₁_det M hM (.row xy ρ))
        (fun yz => hc₂_det M hM (.row yz ρ))
        (Or.inl rfl))

/-- Left-associating `p ⋈[c₁] (q ⋈[c₂] r)` into `π[assocLeft]((p ⋈[c₁] q) ⋈[c₂'] r)`
is an equivalence (`Equiv`) when both join conditions are deterministic and
error-free (`SPEC.md` §6.5). -/
theorem join_assoc_left_equiv {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁) (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂) :
    Equiv C
      (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft a b d))) := by
  intro M hM ρ
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  exact Outcomes.Rel.both_assoc_left
    (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
    (fun bq br => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun bp bq => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun bp bq br =>
      join_assoc_left_bag_step bp bq br
        (fun xy => hc₁_err M hM (.row xy ρ))
        (fun xy => hc₁_det M hM (.row xy ρ))
        (fun yz => hc₂_det M hM (.row yz ρ))
        (Or.inr ⟨rfl, fun yz => hc₂_err M hM (.row yz ρ)⟩))

/-- Left-associating `p ⋈[c₁] (q ⋈[c₂] r)` into `π[assocLeft]((p ⋈[c₁] q) ⋈[c₂'] r)`
is an error-removing refinement (`RefinesRemoveErr`) when both join conditions
are deterministic and `c₁` (the condition moving inward) is error-free
(`SPEC.md` §6.5). -/
theorem join_assoc_left {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂) :
    RefinesRemoveErr C
      (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft a b d))) := by
  intro M hM ρ
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  exact Outcomes.Rel.both_assoc_left
    (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
    (fun bq br => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun bp bq => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun bp bq br =>
      join_assoc_left_bag_step bp bq br
        (fun xy => hc₁_err M hM (.row xy ρ))
        (fun xy => hc₁_det M hM (.row xy ρ))
        (fun yz => hc₂_det M hM (.row yz ρ))
        (Or.inl rfl))

/-! ## Rule soundness -/

/-- Soundness of `joinComm` at `Equiv`. -/
theorem joinComm_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : joinComm p = some q) :
    Equiv C p q := by
  cases p with
  | join k l r c =>
    cases k with
    | inner =>
      simp only [joinComm, Option.some.injEq] at h
      subst h
      exact join_comm l r c
  | _ => simp only [joinComm, reduceCtorEq] at h

/-- Soundness of `joinAssocRight` at `RefinesRemoveErr`. -/
theorem joinAssocRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : joinAssocRight p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | join k l r c₂ =>
    cases k with
    | inner =>
      cases l with
      | join k₁ p₀ q₀ c₁ =>
        cases k₁ with
        | inner =>
          simp only [joinAssocRight] at h
          cases hren : c₂.renameOpt (PRen.mapHead Col.dropLeftAssoc) with
          | none => simp only [hren, reduceCtorEq] at h
          | some c₂' =>
            simp only [hren] at h
            split at h
            · rename_i herr
              cases h
              have hc₂ : c₂'.rename (Ren.mapHead Col.inrAssoc) = c₂ :=
                Expr.rename_renameOpt
                  (PRen.mapHead_rightInv fun col col' hc => Col.inrAssoc_of_dropLeftAssoc col hc)
                  c₂ hren
              rw [← hc₂]
              exact join_assoc_right p₀ q₀ r c₁ c₂'
                (Expr.errorFree_sound herr)
                (Expr.deterministic_core C c₁)
                (Expr.deterministic_core C c₂')
            · cases h
      | _ => simp only [joinAssocRight, reduceCtorEq] at h
  | _ => simp only [joinAssocRight, reduceCtorEq] at h

/-- Soundness of `joinAssocRightEquiv` at `Equiv`. -/
theorem joinAssocRightEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : joinAssocRightEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | join k l r c₂ =>
    cases k with
    | inner =>
      cases l with
      | join k₁ p₀ q₀ c₁ =>
        cases k₁ with
        | inner =>
          simp only [joinAssocRightEquiv] at h
          cases hren : c₂.renameOpt (PRen.mapHead Col.dropLeftAssoc) with
          | none => simp only [hren, reduceCtorEq] at h
          | some c₂' =>
            simp only [hren] at h
            split at h
            · rename_i herr
              simp only [Bool.and_eq_true] at herr
              cases h
              have hc₂ : c₂'.rename (Ren.mapHead Col.inrAssoc) = c₂ :=
                Expr.rename_renameOpt
                  (PRen.mapHead_rightInv fun col col' hc => Col.inrAssoc_of_dropLeftAssoc col hc)
                  c₂ hren
              rw [← hc₂]
              exact join_assoc_right_equiv p₀ q₀ r c₁ c₂'
                (Expr.errorFree_sound herr.1)
                (Expr.errorFree_sound herr.2)
                (Expr.deterministic_core C c₁)
                (Expr.deterministic_core C c₂')
            · cases h
      | _ => simp only [joinAssocRightEquiv, reduceCtorEq] at h
  | _ => simp only [joinAssocRightEquiv, reduceCtorEq] at h

/-- Soundness of `joinAssocLeft` at `RefinesRemoveErr`. -/
theorem joinAssocLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : joinAssocLeft p = some q) :
    RefinesRemoveErr C p q := by
  cases p with
  | join k l r c₁ =>
    cases k with
    | inner =>
      cases r with
      | join k₂ q₀ r₀ c₂ =>
        cases k₂ with
        | inner =>
          simp only [joinAssocLeft] at h
          cases hren : c₁.renameOpt (PRen.mapHead Col.dropRightAssoc) with
          | none => simp only [hren, reduceCtorEq] at h
          | some c₁' =>
            simp only [hren] at h
            split at h
            · rename_i herr
              cases h
              have hc₁ : c₁'.rename (Ren.mapHead Col.inlAssoc) = c₁ :=
                Expr.rename_renameOpt
                  (PRen.mapHead_rightInv fun col col' hc => Col.inlAssoc_of_dropRightAssoc col hc)
                  c₁ hren
              rw [← hc₁]
              exact join_assoc_left l q₀ r₀ c₁' c₂
                (Expr.errorFree_sound herr)
                (Expr.deterministic_core C c₁')
                (Expr.deterministic_core C c₂)
            · cases h
      | _ => simp only [joinAssocLeft, reduceCtorEq] at h
  | _ => simp only [joinAssocLeft, reduceCtorEq] at h

/-- Soundness of `joinAssocLeftEquiv` at `Equiv`. -/
theorem joinAssocLeftEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} (h : joinAssocLeftEquiv p = some q) :
    Equiv C p q := by
  cases p with
  | join k l r c₁ =>
    cases k with
    | inner =>
      cases r with
      | join k₂ q₀ r₀ c₂ =>
        cases k₂ with
        | inner =>
          simp only [joinAssocLeftEquiv] at h
          cases hren : c₁.renameOpt (PRen.mapHead Col.dropRightAssoc) with
          | none => simp only [hren, reduceCtorEq] at h
          | some c₁' =>
            simp only [hren] at h
            split at h
            · rename_i herr
              simp only [Bool.and_eq_true] at herr
              cases h
              have hc₁ : c₁'.rename (Ren.mapHead Col.inlAssoc) = c₁ :=
                Expr.rename_renameOpt
                  (PRen.mapHead_rightInv fun col col' hc => Col.inlAssoc_of_dropRightAssoc col hc)
                  c₁ hren
              rw [← hc₁]
              exact join_assoc_left_equiv l q₀ r₀ c₁' c₂
                (Expr.errorFree_sound herr.1)
                (Expr.errorFree_sound herr.2)
                (Expr.deterministic_core C c₁')
                (Expr.deterministic_core C c₂)
            · cases h
      | _ => simp only [joinAssocLeftEquiv, reduceCtorEq] at h
  | _ => simp only [joinAssocLeftEquiv, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

/-- Concrete example: `join_comm` on two base tables. -/
example (t₁ t₂ : Table D) (c : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    Equiv []
      (.join .inner (.scan t₁) (.scan t₂) c)
      (.project
        (.join .inner (.scan t₂) (.scan t₁) (c.rename (Ren.mapHead Col.swap)))
        (Exprs.ofCols (Cols.swap t₁.schema t₂.schema))) :=
  join_comm (.scan t₁) (.scan t₂) c

/-- Concrete example: `join_assoc_right_equiv` on three base tables with literal conditions. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D) :
    Equiv []
      (.join .inner
        (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
        (.scan t₃)
        ((.lit (some (D.ofBool true)) : Expr D [.row (t₂.schema ++ t₃.schema)] D.boolTy).rename
          (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner (.scan t₁)
          (.join .inner (.scan t₂) (.scan t₃) (.lit (some (D.ofBool true))))
          ((.lit (some (D.ofBool true)) : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy).rename
            (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight t₁.schema t₂.schema t₃.schema))) :=
  join_assoc_right_equiv (.scan t₁) (.scan t₂) (.scan t₃)
    (.lit (some (D.ofBool true))) (.lit (some (D.ofBool true)))
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)
    (Expr.deterministic_core [] _) (Expr.deterministic_core [] _)

/-- Concrete example: `join_assoc_right` applies at `RefinesRemoveErr` with an arbitrary `c₁`. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c₁ : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.join .inner (.join .inner (.scan t₁) (.scan t₂) c₁) (.scan t₃)
        ((.lit (some (D.ofBool true)) : Expr D [.row (t₂.schema ++ t₃.schema)] D.boolTy).rename
          (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner (.scan t₁)
          (.join .inner (.scan t₂) (.scan t₃) (.lit (some (D.ofBool true))))
          (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight t₁.schema t₂.schema t₃.schema))) :=
  join_assoc_right (.scan t₁) (.scan t₂) (.scan t₃)
    c₁ (.lit (some (D.ofBool true)))
    (Expr.errorFree_sound rfl)
    (Expr.deterministic_core [] _) (Expr.deterministic_core [] _)

/-- Concrete example: `join_assoc_left_equiv` on three base tables with literal conditions. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D) :
    Equiv []
      (.join .inner (.scan t₁)
        (.join .inner (.scan t₂) (.scan t₃) (.lit (some (D.ofBool true))))
        ((.lit (some (D.ofBool true)) : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy).rename
          (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner
          (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
          (.scan t₃)
          ((.lit (some (D.ofBool true)) : Expr D [.row (t₂.schema ++ t₃.schema)] D.boolTy).rename
            (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft t₁.schema t₂.schema t₃.schema))) :=
  join_assoc_left_equiv (.scan t₁) (.scan t₂) (.scan t₃)
    (.lit (some (D.ofBool true))) (.lit (some (D.ofBool true)))
    (Expr.errorFree_sound rfl) (Expr.errorFree_sound rfl)
    (Expr.deterministic_core [] _) (Expr.deterministic_core [] _)

/-- Concrete example: `join_assoc_left` applies at `RefinesRemoveErr` with an arbitrary `c₂`. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c₂ : Expr D [.row (t₂.schema ++ t₃.schema)] D.boolTy) :
    RefinesRemoveErr []
      (.join .inner (.scan t₁) (.join .inner (.scan t₂) (.scan t₃) c₂)
        ((.lit (some (D.ofBool true)) : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy).rename
          (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner
          (.join .inner (.scan t₁) (.scan t₂) (.lit (some (D.ofBool true))))
          (.scan t₃)
          (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft t₁.schema t₂.schema t₃.schema))) :=
  join_assoc_left (.scan t₁) (.scan t₂) (.scan t₃)
    (.lit (some (D.ofBool true))) c₂
    (Expr.errorFree_sound rfl)
    (Expr.deterministic_core [] _) (Expr.deterministic_core [] _)

end Sqlemma
