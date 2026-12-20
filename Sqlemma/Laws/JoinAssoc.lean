module

public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Join

/-!
# Inner join association

Proves inner join association in both directions (`join_assoc_right_equiv`,
`join_assoc_right`, `join_assoc_left_equiv`, `join_assoc_left`) and the soundness
of `joinAssocRight` and `joinAssocLeft` (`SPEC.md` §6.5, §8.1, §12).

Both directions rest on one bag identity: where neither condition fails on the
pairs it is evaluated on, the left-nested join is the right-nested one with its
columns reassociated (`assoc_right_bags`, `join_assoc_bags_eq`). Left association
maps it back through `Cols.assocLeft`, which undoes `Cols.assocRight`. The
condition that moves inward is evaluated on more pairs, so it must not fail; the
one that moves outward is evaluated on fewer, which can remove an error.

No theorem statement contains a schema cast or `HEq`; column layout is restored
by `Plan.project` with `Exprs.ofCols`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Bags -/

/-- The appended pairs of two bags are the appends of their members. -/
private theorem mem_pairs {a b : Schema D} {bl : Bag D a} {br : Bag D b} {xy : Row D (a ++ b)} :
    xy ∈ (bl.product br).map (fun xy => Row.append xy.1 xy.2) ↔
      ∃ x ∈ bl, ∃ y ∈ br, Row.append x y = xy := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨hx, hy⟩ := Multiset.mem_product.mp hp
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Multiset.mem_map.mpr ⟨(x, y), Multiset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- Filtering the appended pairs of two bags, as a bind over each factor. -/
private theorem filter_product_append {a b : Schema D}
    (bl : Bag D a) (br : Bag D b) (P : Row D (a ++ b) → Prop) [DecidablePred P] :
    ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter P =
      bl.bind fun x => br.bind fun y => if P (Row.append x y) then {Row.append x y} else 0 := by
  rw [product_map_eq_bind, Multiset.filter_eq_bind, Multiset.bind_assoc]
  congr 1; funext x
  rw [Multiset.bind_map]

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

/-- Reassociating the columns of a bag to the left undoes reassociating them to the
right. -/
private theorem map_select_assocLeft_assocRight {a b d : Schema D} :
    ((Multiset.map fun row : Row D ((a ++ b) ++ d) => row.select (Cols.assocLeft a b d)) ∘
      Multiset.map fun row : Row D (a ++ (b ++ d)) => row.select (Cols.assocRight a b d)) = id := by
  have hrow : ∀ r : Row D (a ++ (b ++ d)),
      (r.select (Cols.assocRight a b d)).select (Cols.assocLeft a b d) = r := fun r => by
    obtain ⟨x, yz, rfl⟩ : ∃ x yz, Row.append x yz = r := ⟨_, _, Row.append_split r⟩
    obtain ⟨y, z, rfl⟩ : ∃ y z, Row.append y z = yz := ⟨_, _, Row.append_split yz⟩
    rw [Row.select_assocRight, Row.select_assocLeft]
  funext m
  simp only [Function.comp_apply, Multiset.map_map, hrow, Multiset.map_id', id]

/-! ## Conditions read on reassociated rows -/

/-- The outer condition of a right-nested join reads `c₁` on the first two parts of
the row. -/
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

/-- The outer condition of a left-nested join reads `c₂` on the last two parts of
the row. -/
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

/-- Both association orders on bags `bp`, `bq`, `br`, with the join conditions read
through deterministic `f₁` and `f₂`: where `c₁` cannot fail on the pairs of `bp`
and `bq`, nor `c₂` on those of `bq` and `br`, neither fails on the pairs of the
nested joins either, and the left-nested join is the right-nested one with its
columns reassociated. -/
private theorem join_assoc_bags_eq {M : Model D} {Γ : Ctx D} {a b d : Schema D}
    {ρ : Valuation D Γ} (bp : Bag D a) (bq : Bag D b) (br : Bag D d)
    {c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy} {c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy}
    {f₁ : Row D (a ++ b) → Outcome (Option Bool)}
    {f₂ : Row D (b ++ d) → Outcome (Option Bool)}
    (hf₁ : ∀ xy, (evalE M (.row xy ρ) c₁).map truthOf = {f₁ xy})
    (hf₂ : ∀ yz, (evalE M (.row yz ρ) c₂).map truthOf = {f₂ yz})
    (hno₁ : ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2), f₁ xy = .err)
    (hno₂ : ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .err)
    (hnd₁ : ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2), f₁ xy = .diverge)
    (hnd₂ : ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .diverge) :
    ((evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
        (evalE M (.row xy ρ) c₁).map truthOf).bind fun bpq =>
      evalBagFilter ((bpq.product br).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
        (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf) =
    ((evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
        (evalE M (.row yz ρ) c₂).map truthOf).bind fun bqr =>
      (evalBagFilter ((bp.product bqr).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
        (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf).map
        (Multiset.map fun row => row.select (Cols.assocRight a b d))) := by
  -- A pair of a nested join reads each condition on a pair of two input rows.
  have hno₂' : ¬ ∃ xyz ∈ ((((bp.product bq).map fun xy => Row.append xy.1 xy.2).filter
        fun xy => isOkTrue (f₁ xy) = true).product br).map (fun xyz => Row.append xyz.1 xyz.2),
      f₂ (Row.append xyz.split.1.split.2 xyz.split.2) = .err := by
    rintro ⟨_, hxyz, he⟩
    obtain ⟨_, hxy, z, hz, rfl⟩ := mem_pairs.mp hxyz
    obtain ⟨x, _, y, hy, rfl⟩ := mem_pairs.mp (Multiset.mem_filter.mp hxy).1
    rw [Row.split_append, Row.split_append] at he
    exact hno₂ ⟨_, mem_pairs.mpr ⟨y, hy, z, hz, rfl⟩, he⟩
  have hnd₂' : ¬ ∃ xyz ∈ ((((bp.product bq).map fun xy => Row.append xy.1 xy.2).filter
        fun xy => isOkTrue (f₁ xy) = true).product br).map (fun xyz => Row.append xyz.1 xyz.2),
      f₂ (Row.append xyz.split.1.split.2 xyz.split.2) = .diverge := by
    rintro ⟨_, hxyz, he⟩
    obtain ⟨_, hxy, z, hz, rfl⟩ := mem_pairs.mp hxyz
    obtain ⟨x, _, y, hy, rfl⟩ := mem_pairs.mp (Multiset.mem_filter.mp hxy).1
    rw [Row.split_append, Row.split_append] at he
    exact hnd₂ ⟨_, mem_pairs.mpr ⟨y, hy, z, hz, rfl⟩, he⟩
  have hno₁' : ¬ ∃ xyz ∈ (bp.product (((bq.product br).map fun yz => Row.append yz.1 yz.2).filter
        fun yz => isOkTrue (f₂ yz) = true)).map (fun xyz => Row.append xyz.1 xyz.2),
      f₁ (Row.append xyz.split.1 xyz.split.2.split.1) = .err := by
    rintro ⟨_, hxyz, he⟩
    obtain ⟨x, hx, _, hyz, rfl⟩ := mem_pairs.mp hxyz
    obtain ⟨y, hy, z, _, rfl⟩ := mem_pairs.mp (Multiset.mem_filter.mp hyz).1
    rw [Row.split_append, Row.split_append] at he
    exact hno₁ ⟨_, mem_pairs.mpr ⟨x, hx, y, hy, rfl⟩, he⟩
  have hnd₁' : ¬ ∃ xyz ∈ (bp.product (((bq.product br).map fun yz => Row.append yz.1 yz.2).filter
        fun yz => isOkTrue (f₂ yz) = true)).map (fun xyz => Row.append xyz.1 xyz.2),
      f₁ (Row.append xyz.split.1 xyz.split.2.split.1) = .diverge := by
    rintro ⟨_, hxyz, he⟩
    obtain ⟨x, hx, _, hyz, rfl⟩ := mem_pairs.mp hxyz
    obtain ⟨y, hy, z, _, rfl⟩ := mem_pairs.mp (Multiset.mem_filter.mp hyz).1
    rw [Row.split_append, Row.split_append] at he
    exact hnd₁ ⟨_, mem_pairs.mpr ⟨x, hx, y, hy, rfl⟩, he⟩
  simp only [evalE_inlAssoc_row, evalE_inrAssoc_row, hf₁, hf₂, evalBagFilter_singleton, hno₁,
    hno₂, hno₁', hno₂', hnd₁, hnd₂, hnd₁', hnd₂', ↓reduceIte, Outcomes.bind_pure, Outcomes.map_pure]
  exact congrArg Outcomes.pure (assoc_right_bags bp bq br _ _ _ _
    (fun x y z => by simp only [Row.split_append]) (fun x y z => by simp only [Row.split_append]))

/-! ## Laws -/

/-- Both sides of `join_assoc_right`, related by `g` when both conditions are
deterministic and terminating, `c₂` cannot fail, and either `g` removes errors
or `c₁` cannot fail either: on each three bags the sides agree unless `c₁` fails
on a pair of the inner join, which makes the original fail. -/
private theorem join_assoc_right_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {a b d : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy) (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₂ : ∀ yz, .err ∉ evalE M (.row yz ρ) c₂)
    (hc₁_det : ∀ xy, (evalE M (.row xy ρ) c₁).Subsingleton)
    (hc₂_det : ∀ yz, (evalE M (.row yz ρ) c₂).Subsingleton)
    (hc₁_term : ∀ xy, .diverge ∉ evalE M (.row xy ρ) c₁)
    (hc₂_term : ∀ yz, .diverge ∉ evalE M (.row yz ρ) c₂) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ xy, .err ∉ evalE M (.row xy ρ) c₁)) :
    Outcomes.Rel g
      (eval M ρ (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc))))
      (eval M ρ (.project
        (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight a b d)))) := by
  obtain ⟨f₁, hf₁⟩ := exists_det_of_nonempty_subsingleton
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun xy => evalE_map_truthOf_subsingleton M (.row xy ρ) (hc₁_det xy))
  obtain ⟨f₂, hf₂⟩ := exists_det_of_nonempty_subsingleton
    (fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun yz => evalE_map_truthOf_subsingleton M (.row yz ρ) (hc₂_det yz))
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  have hnd₁ : ∀ (bp : Bag D a) (bq : Bag D b), ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2), f₁ xy = .diverge :=
    fun _ _ ⟨xy, _, hd⟩ => det_ne_diverge hf₁ hc₁_term xy hd
  have hnd₂ : ∀ (bq : Bag D b) (br : Bag D d), ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .diverge :=
    fun _ _ ⟨yz, _, hd⟩ => det_ne_diverge hf₂ hc₂_term yz hd
  have hg₁_noerr : .diverge ∈ eval M ρ p → ∀ bq br, .ok bq ∈ eval M ρ q → .ok br ∈ eval M ρ r →
      .err ∉ evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
        (evalE M (.row yz ρ) c₂).map truthOf :=
    fun _ _ _ _ _ => error_not_mem_evalBagFilter fun yz => error_not_mem_map_truthOf (hc₂ yz)
  have hf₁_nodiv : .err ∈ eval M ρ r → ∀ bp bq, .ok bp ∈ eval M ρ p → .ok bq ∈ eval M ρ q →
      .diverge ∉ evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
        (evalE M (.row xy ρ) c₁).map truthOf :=
    fun _ _ _ _ _ => diverge_not_mem_evalBagFilter fun xy => diverge_not_mem_map_truthOf (hc₁_term xy)
  have hg₁_nodiv : .err ∈ eval M ρ p → ∀ bq br, .ok bq ∈ eval M ρ q → .ok br ∈ eval M ρ r →
      .diverge ∉ evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
        (evalE M (.row yz ρ) c₂).map truthOf :=
    fun _ _ _ _ _ => diverge_not_mem_evalBagFilter fun yz => diverge_not_mem_map_truthOf (hc₂_term yz)
  rcases hg with rfl | ⟨rfl, hc₁⟩
  · intro hnoerr
    have hf₁_noerr : .diverge ∈ eval M ρ r → ∀ bp bq, .ok bp ∈ eval M ρ p → .ok bq ∈ eval M ρ q →
        .err ∉ evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c₁).map truthOf :=
      fun hdr bp bq hbp hbq herr => hnoerr ⟨.err, ⟨.ok bp, hbp, .ok bq, hbq, herr⟩, .diverge, hdr, Or.inl rfl⟩
    exact Outcomes.Rel.both_assoc (g := .refinesRemoveErr)
      (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
      (fun _ _ => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
      (fun _ _ => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
      hf₁_noerr hf₁_nodiv hg₁_noerr hg₁_nodiv
      (fun bp bq br => Outcomes.Rel.of_eq_of_err
        (fun hno₁ => (join_assoc_bags_eq bp bq br hf₁ hf₂ hno₁
          (fun ⟨yz, _, he⟩ => det_ne_error hf₂ hc₂ yz he) (hnd₁ bp bq) (hnd₂ bq br)).symm)
        (fun ⟨_, hxy, he⟩ => Or.inl ⟨rfl, error_mem_evalBagFilter_of_mem
          (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁) hxy (by rw [hf₁, he]; rfl)⟩)
        (Or.inl rfl))
      hnoerr
  · have hf₁_noerr : .diverge ∈ eval M ρ r → ∀ bp bq, .ok bp ∈ eval M ρ p → .ok bq ∈ eval M ρ q →
        .err ∉ evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c₁).map truthOf :=
      fun _ _ _ _ _ => error_not_mem_evalBagFilter fun xy => error_not_mem_map_truthOf (hc₁ xy)
    exact Outcomes.Rel.both_assoc (g := .equiv)
      (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
      (fun _ _ => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
      (fun _ _ => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
      hf₁_noerr hf₁_nodiv hg₁_noerr hg₁_nodiv
      fun bp bq br => (join_assoc_bags_eq bp bq br hf₁ hf₂
        (fun ⟨xy, _, he⟩ => det_ne_error hf₁ hc₁ xy he)
        (fun ⟨yz, _, he⟩ => det_ne_error hf₂ hc₂ yz he) (hnd₁ bp bq) (hnd₂ bq br)).symm

/-- Both sides of `join_assoc_left`, related by `g` when both conditions are
deterministic and terminating, `c₁` cannot fail, and either `g` removes errors
or `c₂` cannot fail either: `join_assoc_bags_eq` read back through
`Cols.assocLeft`. -/
private theorem join_assoc_left_rel [LawfulDialect D] {M : Model D} {Γ : Ctx D} {a b d : Schema D}
    {ρ : Valuation D Γ} (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy) (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁ : ∀ xy, .err ∉ evalE M (.row xy ρ) c₁)
    (hc₁_det : ∀ xy, (evalE M (.row xy ρ) c₁).Subsingleton)
    (hc₂_det : ∀ yz, (evalE M (.row yz ρ) c₂).Subsingleton)
    (hc₁_term : ∀ xy, .diverge ∉ evalE M (.row xy ρ) c₁)
    (hc₂_term : ∀ yz, .diverge ∉ evalE M (.row yz ρ) c₂) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ yz, .err ∉ evalE M (.row yz ρ) c₂)) :
    Outcomes.Rel g
      (eval M ρ (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc))))
      (eval M ρ (.project
        (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft a b d)))) := by
  obtain ⟨f₁, hf₁⟩ := exists_det_of_nonempty_subsingleton
    (fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
    (fun xy => evalE_map_truthOf_subsingleton M (.row xy ρ) (hc₁_det xy))
  obtain ⟨f₂, hf₂⟩ := exists_det_of_nonempty_subsingleton
    (fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
    (fun yz => evalE_map_truthOf_subsingleton M (.row yz ρ) (hc₂_det yz))
  rw [eval_project_ofCols, eval_join_inner, eval_join_inner, eval_join_inner, eval_join_inner,
    Outcomes.map_both]
  have hnd₁ : ∀ (bp : Bag D a) (bq : Bag D b), ¬ ∃ xy ∈ (bp.product bq).map (fun xy => Row.append xy.1 xy.2), f₁ xy = .diverge :=
    fun _ _ ⟨xy, _, hd⟩ => det_ne_diverge hf₁ hc₁_term xy hd
  have hnd₂ : ∀ (bq : Bag D b) (br : Bag D d), ¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .diverge :=
    fun _ _ ⟨yz, _, hd⟩ => det_ne_diverge hf₂ hc₂_term yz hd
  have hf₁_noerr : .diverge ∈ eval M ρ r → ∀ bp bq, .ok bp ∈ eval M ρ p → .ok bq ∈ eval M ρ q →
      .err ∉ evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
        (evalE M (.row xy ρ) c₁).map truthOf :=
    fun _ _ _ _ _ => error_not_mem_evalBagFilter fun xy => error_not_mem_map_truthOf (hc₁ xy)
  have hbagEq : ∀ (bp : Bag D a) (bq : Bag D b) (br : Bag D d),
      (¬ ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .err) →
      ((evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c₁).map truthOf).bind fun bpq =>
        (evalBagFilter ((bpq.product br).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₂.rename (Ren.mapHead Col.inrAssoc))).map truthOf).map
          (Multiset.map fun row => row.select (Cols.assocLeft a b d))) =
      ((evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
          (evalE M (.row yz ρ) c₂).map truthOf).bind fun bqr =>
        evalBagFilter ((bp.product bqr).map fun xyz => Row.append xyz.1 xyz.2) fun xyz =>
          (evalE M (.row xyz ρ) (c₁.rename (Ren.mapHead Col.inlAssoc))).map truthOf) := fun bp bq br hno₂ => by
    have h := congrArg (Outcomes.map (Multiset.map fun row => row.select (Cols.assocLeft a b d)))
      (join_assoc_bags_eq bp bq br hf₁ hf₂ (fun ⟨xy, _, he⟩ => det_ne_error hf₁ hc₁ xy he) hno₂
        (hnd₁ bp bq) (hnd₂ bq br))
    simpa only [Outcomes.map_bind, Outcomes.map_map, map_select_assocLeft_assocRight,
      Outcomes.map_id] using h
  have hf₁_nodiv : .err ∈ eval M ρ r → ∀ bp bq, .ok bp ∈ eval M ρ p → .ok bq ∈ eval M ρ q →
      .diverge ∉ evalBagFilter ((bp.product bq).map fun xy => Row.append xy.1 xy.2) fun xy =>
        (evalE M (.row xy ρ) c₁).map truthOf :=
    fun _ _ _ _ _ => diverge_not_mem_evalBagFilter fun xy => diverge_not_mem_map_truthOf (hc₁_term xy)
  have hg₁_nodiv : .err ∈ eval M ρ p → ∀ bq br, .ok bq ∈ eval M ρ q → .ok br ∈ eval M ρ r →
      .diverge ∉ evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
        (evalE M (.row yz ρ) c₂).map truthOf :=
    fun _ _ _ _ _ => diverge_not_mem_evalBagFilter fun yz => diverge_not_mem_map_truthOf (hc₂_term yz)
  rcases hg with rfl | ⟨rfl, hc₂⟩
  · intro hnoerr
    have hg₁_noerr : .diverge ∈ eval M ρ p → ∀ bq br, .ok bq ∈ eval M ρ q → .ok br ∈ eval M ρ r →
        .err ∉ evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
          (evalE M (.row yz ρ) c₂).map truthOf :=
      fun hdp bq br hbq hbr herr => hnoerr ⟨.diverge, hdp, .err, ⟨.ok bq, hbq, .ok br, hbr, herr⟩, Or.inl rfl⟩
    exact Outcomes.Rel.both_assoc_left (g := .refinesRemoveErr)
      (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
      (fun _ _ => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
      (fun _ _ => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
      hg₁_noerr hg₁_nodiv hf₁_noerr hf₁_nodiv
      (fun bp bq br => Outcomes.Rel.of_eq_of_err
        (F := ∃ yz ∈ (bq.product br).map (fun yz => Row.append yz.1 yz.2), f₂ yz = .err)
        (hbagEq bp bq br)
        (fun ⟨_, hyz, he⟩ => Or.inl ⟨rfl, error_mem_evalBagFilter_of_mem
          (fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂) hyz (by rw [hf₂, he]; rfl)⟩)
        (Or.inl rfl))
      hnoerr
  · have hg₁_noerr : .diverge ∈ eval M ρ p → ∀ bq br, .ok bq ∈ eval M ρ q → .ok br ∈ eval M ρ r →
        .err ∉ evalBagFilter ((bq.product br).map fun yz => Row.append yz.1 yz.2) fun yz =>
          (evalE M (.row yz ρ) c₂).map truthOf :=
      fun _ _ _ _ _ => error_not_mem_evalBagFilter fun yz => error_not_mem_map_truthOf (hc₂ yz)
    exact Outcomes.Rel.both_assoc_left (g := .equiv)
      (eval_nonempty M ρ p) (eval_nonempty M ρ q) (eval_nonempty M ρ r)
      (fun _ _ => evalBagFilter_nonempty _ fun yz => evalE_map_truthOf_nonempty M (.row yz ρ) c₂)
      (fun _ _ => evalBagFilter_nonempty _ fun xy => evalE_map_truthOf_nonempty M (.row xy ρ) c₁)
      hg₁_noerr hg₁_nodiv hf₁_noerr hf₁_nodiv
      fun bp bq br => hbagEq bp bq br (fun ⟨yz, _, he⟩ => det_ne_error hf₂ hc₂ yz he)

/-- Right-associating `(p ⋈[c₁] q) ⋈[c₂] r` into `π[assocRight](p ⋈[c₁'] (q ⋈[c₂] r))`
is an equivalence (`Equiv`) when both join conditions are deterministic,
terminating, and error-free (`SPEC.md` §6.5). -/
theorem join_assoc_right_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁) (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight a b d))) :=
  fun M hM ρ => join_assoc_right_rel p q r c₁ c₂ (fun yz => hc₂_err M hM (.row yz ρ))
    (fun xy => hc₁_det M hM (.row xy ρ)) (fun yz => hc₂_det M hM (.row yz ρ))
    (fun xy => hc₁_term M hM (.row xy ρ)) (fun yz => hc₂_term M hM (.row yz ρ))
    (Or.inr ⟨rfl, fun xy => hc₁_err M hM (.row xy ρ)⟩)

/-- Right-associating `(p ⋈[c₁] q) ⋈[c₂] r` into `π[assocRight](p ⋈[c₁'] (q ⋈[c₂] r))`
is an error-removing refinement (`RefinesRemoveErr`) when both join conditions
are deterministic and terminating, and `c₂` (the condition moving inward) is
error-free (`SPEC.md` §6.5). -/
theorem join_assoc_right [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    RefinesRemoveErr C
      (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
      (.project
        (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
        (Exprs.ofCols (Cols.assocRight a b d))) :=
  fun M hM ρ => join_assoc_right_rel p q r c₁ c₂ (fun yz => hc₂_err M hM (.row yz ρ))
    (fun xy => hc₁_det M hM (.row xy ρ)) (fun yz => hc₂_det M hM (.row yz ρ))
    (fun xy => hc₁_term M hM (.row xy ρ)) (fun yz => hc₂_term M hM (.row yz ρ)) (Or.inl rfl)

/-- Left-associating `p ⋈[c₁] (q ⋈[c₂] r)` into `π[assocLeft]((p ⋈[c₁] q) ⋈[c₂'] r)`
is an equivalence (`Equiv`) when both join conditions are deterministic,
terminating, and error-free (`SPEC.md` §6.5). -/
theorem join_assoc_left_equiv [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁) (hc₂_err : Expr.ErrorFree C c₂)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    Equiv C
      (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft a b d))) :=
  fun M hM ρ => join_assoc_left_rel p q r c₁ c₂ (fun xy => hc₁_err M hM (.row xy ρ))
    (fun xy => hc₁_det M hM (.row xy ρ)) (fun yz => hc₂_det M hM (.row yz ρ))
    (fun xy => hc₁_term M hM (.row xy ρ)) (fun yz => hc₂_term M hM (.row yz ρ))
    (Or.inr ⟨rfl, fun yz => hc₂_err M hM (.row yz ρ)⟩)

/-- Left-associating `p ⋈[c₁] (q ⋈[c₂] r)` into `π[assocLeft]((p ⋈[c₁] q) ⋈[c₂'] r)`
is an error-removing refinement (`RefinesRemoveErr`) when both join conditions
are deterministic and terminating, and `c₁` (the condition moving inward) is
error-free (`SPEC.md` §6.5). -/
theorem join_assoc_left [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {a b d : Schema D}
    (p : Plan D Γ a) (q : Plan D Γ b) (r : Plan D Γ d)
    (c₁ : Expr D (.row (a ++ b) :: Γ) D.boolTy)
    (c₂ : Expr D (.row (b ++ d) :: Γ) D.boolTy)
    (hc₁_err : Expr.ErrorFree C c₁)
    (hc₁_det : Expr.Deterministic C c₁) (hc₂_det : Expr.Deterministic C c₂)
    (hc₁_term : Expr.Terminates C c₁) (hc₂_term : Expr.Terminates C c₂) :
    RefinesRemoveErr C
      (.join .inner p (.join .inner q r c₂) (c₁.rename (Ren.mapHead Col.inlAssoc)))
      (.project
        (.join .inner (.join .inner p q c₁) r (c₂.rename (Ren.mapHead Col.inrAssoc)))
        (Exprs.ofCols (Cols.assocLeft a b d))) :=
  fun M hM ρ => join_assoc_left_rel p q r c₁ c₂ (fun xy => hc₁_err M hM (.row xy ρ))
    (fun xy => hc₁_det M hM (.row xy ρ)) (fun yz => hc₂_det M hM (.row yz ρ))
    (fun xy => hc₁_term M hM (.row xy ρ)) (fun yz => hc₂_term M hM (.row yz ρ)) (Or.inl rfl)

/-! ## Rule soundness

These match a join nested in a join, whose schema index is a compound term
(`SPEC.md` §4.3), so `split` cannot case the rule's `match` and the proofs case
the plan by hand. -/

/-- Soundness of `joinAssocRight`. -/
theorem joinAssocRight_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : joinAssocRight p = some (q, g)) :
    Rel g C p q := by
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
            obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨herr, hd₁⟩, hd₂⟩ := hcond
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inrAssoc_of_dropLeftAssoc col hc) c₂ hren]
            by_cases hc₁ : c₁.errorFree = true
            · simp only [hc₁]
              exact join_assoc_right_equiv p₀ q₀ r c₁ c₂' (Expr.errorFree_sound hc₁)
                (Expr.errorFree_sound herr) (Expr.deterministic_sound hd₁)
                (Expr.deterministic_sound hd₂)
                (Expr.terminates_sound (c₁.deterministic_terminates hd₁))
                (Expr.terminates_sound (c₂'.deterministic_terminates hd₂))
            · simp only [hc₁]
              exact join_assoc_right p₀ q₀ r c₁ c₂' (Expr.errorFree_sound herr)
                (Expr.deterministic_sound hd₁) (Expr.deterministic_sound hd₂)
                (Expr.terminates_sound (c₁.deterministic_terminates hd₁))
                (Expr.terminates_sound (c₂'.deterministic_terminates hd₂))
        | _ => simp only [joinAssocRight, reduceCtorEq] at h
      | _ => simp only [joinAssocRight, reduceCtorEq] at h
    | _ => simp only [joinAssocRight, reduceCtorEq] at h
  | _ => simp only [joinAssocRight, reduceCtorEq] at h

/-- Soundness of `joinAssocLeft`. -/
theorem joinAssocLeft_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee} (h : joinAssocLeft p = some (q, g)) :
    Rel g C p q := by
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
            obtain ⟨hcond, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨herr, hd₁⟩, hd₂⟩ := hcond
            rw [← Expr.rename_renameOpt
              (PRen.mapHead_rightInv fun col _ hc => Col.inlAssoc_of_dropRightAssoc col hc) c₁ hren]
            by_cases hc₂ : c₂.errorFree = true
            · simp only [hc₂]
              exact join_assoc_left_equiv l q₀ r₀ c₁' c₂ (Expr.errorFree_sound herr)
                (Expr.errorFree_sound hc₂) (Expr.deterministic_sound hd₁)
                (Expr.deterministic_sound hd₂)
                (Expr.terminates_sound (c₁'.deterministic_terminates hd₁))
                (Expr.terminates_sound (c₂.deterministic_terminates hd₂))
            · simp only [hc₂]
              exact join_assoc_left l q₀ r₀ c₁' c₂ (Expr.errorFree_sound herr)
                (Expr.deterministic_sound hd₁) (Expr.deterministic_sound hd₂)
                (Expr.terminates_sound (c₁'.deterministic_terminates hd₁))
                (Expr.terminates_sound (c₂.deterministic_terminates hd₂))
        | _ => simp only [joinAssocLeft, reduceCtorEq] at h
      | _ => simp only [joinAssocLeft, reduceCtorEq] at h
    | _ => simp only [joinAssocLeft, reduceCtorEq] at h
  | _ => simp only [joinAssocLeft, reduceCtorEq] at h

/-! ## Non-vacuity examples -/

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
    (Expr.deterministic_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.terminates_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `join_assoc_right` applies at `RefinesRemoveErr` with any
`c₁` the analysis finds deterministic, which may fail. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c₁ : Expr D [.row (t₁.schema ++ t₂.schema)] D.boolTy) (hc₁ : c₁.deterministic = true) :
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
    (Expr.deterministic_sound hc₁) (Expr.deterministic_sound rfl)
    (Expr.terminates_sound (c₁.deterministic_terminates hc₁)) (Expr.terminates_sound rfl)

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
    (Expr.deterministic_sound rfl) (Expr.deterministic_sound rfl)
    (Expr.terminates_sound rfl) (Expr.terminates_sound rfl)

/-- Concrete example: `join_assoc_left` applies at `RefinesRemoveErr` with any
`c₂` the analysis finds deterministic, which may fail. -/
example [LawfulDialect D] (t₁ t₂ t₃ : Table D)
    (c₂ : Expr D [.row (t₂.schema ++ t₃.schema)] D.boolTy) (hc₂ : c₂.deterministic = true) :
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
    (Expr.deterministic_sound rfl) (Expr.deterministic_sound hc₂)
    (Expr.terminates_sound rfl) (Expr.terminates_sound (c₂.deterministic_terminates hc₂))

end Sqlemma
