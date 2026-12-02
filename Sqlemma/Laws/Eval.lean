module

public import Sqlemma.Analyses.Sound
public import Sqlemma.Core.Subst
public import Sqlemma.Laws.Congruence
public import Sqlemma.Laws.Outcomes

/-!
# Shared semantic lemmas for rewrite laws

Provides reusable semantic infrastructure for proving SQL rewrite laws in
`Laws/` (`SPEC.md` §6, §12). The `Outcomes` combinator algebra it builds on
lives in `Laws/Outcomes.lean`.

* Semantic renaming (`RenAgrees`, `evalE_rename`, `evalEs_rename`,
  `eval_rename`, `evalRows_rename`, and `evalE_renameOpt`), with one case per
  constructor.
* `evalEs_ofCols` and `eval_project_ofCols` for schema-restoring projections.
* `evalBagFilter` laws: mapping, sequential composition (filter split/merge),
  error propagation, and the deterministic singleton characterization.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Semantic renaming -/

/-- Valuation `v'` agrees with valuation `v` along renaming `ρ`: looking up
`ρ.var x` in `v'` returns the same value as looking up `x` in `v`. -/
structure RenAgrees {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (v : Valuation D Γ) (v' : Valuation D Γ') :
    Prop where
  var : ∀ {t : D.Ty} (x : Var Γ t), v'.lookup (ρ.var x) = v.lookup x

namespace RenAgrees

/-- Extending both valuations with the same row preserves agreement under `Ren.lift`. -/
theorem lift_row {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'} {v : Valuation D Γ} {v' : Valuation D Γ'}
    (h : RenAgrees ρ v v') {s : Schema D} (r : Row D s) :
    RenAgrees (ρ.lift (.row s)) (.row r v) (.row r v') where
  var x := by
    cases x with
    | here _ => rfl
    | there x => exact h.var x

/-- Mapping the head row frame with `Ren.mapHead f` agrees whenever `r'` reads
the same column values through `f` as `r`. -/
theorem mapHead {s s' : Schema D} {Γ : Ctx D} (f : {t : D.Ty} → Col s t → Col s' t)
    {r : Row D s} {r' : Row D s'} (v : Valuation D Γ)
    (h : ∀ {t : D.Ty} (c : Col s t), r'.get (f c) = r.get c) :
    RenAgrees (Ren.mapHead (Γ := Γ) f) (.row r v) (.row r' v) where
  var x := by
    cases x with
    | here c => exact h c
    | there _ => rfl

end RenAgrees

mutual

/-- Evaluating a renamed expression under an agreeing valuation gives the same
outcomes. Extends to a new constructor by adding one case. -/
theorem evalE_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M v' (e.rename ρ) = evalE M v e
  | _, .var x => by simp only [Expr.rename, evalE, h.var x]
  | _, .lit _ => rfl
  | _, .call _ es => by simp only [Expr.rename, evalE, evalEs_rename M h es]
  | _, .and a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .or a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .not a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .ite c a b => by
    simp only [Expr.rename, evalE, evalE_rename M h c, evalE_rename M h a, evalE_rename M h b]
  | _, .coalesce a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .isNull a => by simp only [Expr.rename, evalE, evalE_rename M h a]
  | _, .eq a b => by simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]
  | _, .notDistinct a b => by
    simp only [Expr.rename, evalE, evalE_rename M h a, evalE_rename M h b]

/-- Evaluating a renamed expression list under an agreeing valuation gives the
same outcomes. -/
theorem evalEs_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M v' (es.rename ρ) = evalEs M v es
  | _, .nil => rfl
  | _, .cons e es => by
    simp only [Exprs.rename, evalEs, evalE_rename M h e, evalEs_rename M h es]

/-- Evaluating a renamed plan under an agreeing valuation gives the same outcomes.
Extends to a new constructor by adding one case. -/
theorem eval_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (p : Plan D Γ s) → eval M v' (p.rename ρ) = eval M v p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_rename M h rs
  | _, .filter p e => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row r) e)
  | _, .project p es => by
    simp only [Plan.rename, eval, eval_rename M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_rename M (h.lift_row r) es
  | _, .distinct p => by simp only [Plan.rename, eval, eval_rename M h p]
  | _, .join .inner l r c => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]
    congr 1; funext bl br; congr 1; funext xy
    exact congrArg (Outcomes.map truthOf) (evalE_rename M (h.lift_row xy) c)
  | _, .setOp .union _ l r => by
    simp only [Plan.rename, eval, eval_rename M h l, eval_rename M h r]

/-- Evaluating renamed `VALUES` rows under an agreeing valuation gives the same
outcomes. -/
theorem evalRows_rename (M : Model D) {Γ Γ' : Ctx D} {ρ : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'} (h : RenAgrees ρ v v') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M v' (rs.rename ρ) = evalRows M v rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [Rows.rename, evalRows, evalEs_rename M h es, evalRows_rename M h rs]

end

/-- Evaluating a partially renamed expression agrees with the original expression
whenever the partial renaming's right inverse agrees on valuations. -/
theorem evalE_renameOpt (M : Model D) {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'}
    {v : Valuation D Γ} {v' : Valuation D Γ'}
    (hinv : ρ.RightInv ι) (hag : RenAgrees ι v v')
    {t : D.Ty} {e : Expr D Γ' t} {e' : Expr D Γ t} (h : e.renameOpt ρ = some e') :
    evalE M v e' = evalE M v' e := by
  rw [← Expr.rename_renameOpt hinv e h, evalE_rename M hag e']

/-! ## `Exprs.ofCols` and schema-restoring `project` -/

/-- Evaluating `Exprs.ofCols cs` on a row `r` deterministically returns `r.select cs`. -/
theorem evalEs_ofCols (M : Model D) {Γ : Ctx D} {s : Schema D} (r : Row D s) (ρ : Valuation D Γ) :
    {ts : Schema D} → (cs : Cols s ts) →
    evalEs M (.row r ρ) (Exprs.ofCols cs) = Outcomes.pure (r.select cs)
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Exprs.ofCols, evalEs, evalE, Valuation.lookup, evalEs_ofCols M r ρ cs]
    ext res
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.ok (r.get c), rfl, .ok (r.select cs), rfl, rfl⟩

private theorem evalListMap_pure {α β : Type} (f : α → β) :
    ∀ xs : List α, evalListMap xs (fun x => Outcomes.pure (f x)) = Outcomes.pure (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [evalListMap, evalListMap_pure f xs, List.map_cons]
    ext r
    simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨.ok (f x), rfl, .ok (xs.map f), rfl, rfl⟩

/-- `evalBagMap` with a pure deterministic function maps the bag directly. -/
theorem evalBagMap_pure {α β : Type} (b : Multiset α) (f : α → β) :
    evalBagMap b (fun x => Outcomes.pure (f x)) = Outcomes.pure (b.map f) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => Outcomes.pure (f x)) =
    Outcomes.pure ((xs : Multiset α).map f)
  rw [evalBagMap_ofList, evalListMap_pure, Outcomes.map_pure, Multiset.map_coe]

/-- A column-selecting `project` simply maps `Row.select cs` over the input
plan's outcomes. -/
theorem eval_project_ofCols (M : Model D) {Γ : Ctx D} {s ts : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) (cs : Cols s ts) :
    eval M ρ (.project p (Exprs.ofCols cs)) =
      (eval M ρ p).map (Multiset.map fun r => r.select cs) := by
  simp only [eval]
  have hfun : (fun b : Bag D s => evalBagMap b fun r => evalEs M (.row r ρ) (Exprs.ofCols cs)) =
      (fun b : Bag D s => Outcomes.pure (b.map fun r => r.select cs)) := by
    funext b
    simp only [evalEs_ofCols, evalBagMap_pure]
  rw [hfun]
  ext res
  constructor
  · rintro (⟨rfl, herr⟩ | ⟨b, hb, hr⟩)
    · exact ⟨.error (), herr, rfl⟩
    · simp only [Outcomes.pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨.ok b, hb, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | error u => cases u; exact Or.inl ⟨rfl, hx⟩
    | ok b => exact Or.inr ⟨b, hx, rfl⟩

/-! ## `evalBagFilter` algebra -/

private theorem evalListFilter_map {α β : Type} (f : α → β) (p : β → Outcomes (Option Bool)) :
    ∀ xs : List α,
      evalListFilter (xs.map f) p =
        (evalListFilter xs fun x => p (f x)).map (List.map f)
  | [] => by simp only [List.map_nil, evalListFilter, Outcomes.map_pure]
  | x :: xs => by
    simp only [List.map_cons, evalListFilter, evalListFilter_map f p xs, Outcomes.map_both,
      Outcomes.both_map_right]
    congr 1; funext v ys
    rw [Outcomes.map_pure]
    by_cases hv : v = some true <;> simp only [hv, ↓reduceIte, List.map_cons]

/-- Filtering a mapped bag equals mapping the filtered bag under the pulled-back
predicate. -/
theorem evalBagFilter_map {α β : Type} (b : Multiset α) (f : α → β)
    (p : β → Outcomes (Option Bool)) :
    evalBagFilter (b.map f) p =
      (evalBagFilter b fun x => p (f x)).map (Multiset.map f) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter ((xs : Multiset α).map f) p =
    (evalBagFilter (xs : Multiset α) fun x => p (f x)).map (Multiset.map f)
  rw [Multiset.map_coe, evalBagFilter_ofList, evalBagFilter_ofList, evalListFilter_map]
  ext r
  simp only [Outcomes.map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨ys.map Multiset.ofList, ⟨ys, hys, rfl⟩, ?_⟩
    cases ys <;> simp only [Except.map, Multiset.map_coe]
  · rintro ⟨_, ⟨ys, hys, rfl⟩, rfl⟩
    refine ⟨ys.map (List.map f), ⟨ys, hys, rfl⟩, ?_⟩
    cases ys <;> simp only [Except.map, Multiset.map_coe]

/-- `kleeneAnd` yields `some true` if and only if both operands are `some true`. -/
theorem kleeneAnd_eq_some_true_iff (a b : Option Bool) :
    kleeneAnd a b = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => cases b with
    | none => decide
    | some b => cases b <;> decide
  | some a => cases a <;> cases b with
    | none => decide
    | some b => cases b <;> decide

private theorem evalListFilter_nonempty' {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ xs : List α, (evalListFilter xs p).Nonempty
  | [] => ⟨.ok [], rfl⟩
  | x :: xs => by
    obtain ⟨rx, hrx⟩ := hp x
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty' hp xs
    cases rx with
    | error u => cases u; exact ⟨.error (), .error (), hrx, rxs, hrxs, rfl⟩
    | ok v =>
      cases rxs with
      | error u => cases u; exact ⟨.error (), .ok v, hrx, .error (), hrxs, rfl⟩
      | ok bs => exact ⟨.ok (if v = some true then x :: bs else bs), .ok v, hrx, .ok bs, hrxs, rfl⟩

/-- `evalBagFilter` is total whenever the row predicate is total. -/
theorem evalBagFilter_nonempty {α : Type} (b : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) : (evalBagFilter b p).Nonempty := by
  refine Quotient.inductionOn b fun xs => ?_
  change (evalBagFilter (xs : Multiset α) p).Nonempty
  rw [evalBagFilter_ofList]
  obtain ⟨r, hr⟩ := evalListFilter_nonempty' hp xs
  exact ⟨r.map Multiset.ofList, r, hr, rfl⟩

private theorem evalListFilter_congr {α : Type} {q₁ q₂ : α → Outcomes (Option Bool)} :
    ∀ (ys : List α), (∀ y ∈ ys, q₁ y = q₂ y) → evalListFilter ys q₁ = evalListFilter ys q₂
  | [], _ => rfl
  | y :: ys, hq => by
    simp only [evalListFilter]
    rw [hq y List.mem_cons_self,
      evalListFilter_congr ys (fun z hz => hq z (List.mem_cons_of_mem y hz))]

private theorem evalListFilter_and_cons_mp {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hne₂ : ∀ x, .error () ∉ p₂ x)
    (x : α) (xs : List α) {r : Except Unit (List α)}
    (hr : r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys)) :
    r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂ := by
  rcases hr with ⟨rv, ⟨r₁, hr₁, r₂, hr₂, hrv⟩, rys, hrys, hr⟩
  cases r₁ with
  | error u =>
    cases u; subst hrv
    obtain ⟨rxs, hrxs⟩ := evalListFilter_nonempty' hp₁ xs
    exact Or.inl ⟨hr, .error (), hr₁, rxs, hrxs, rfl⟩
  | ok v₁ =>
    cases r₂ with
    | error u => cases u; exact absurd hr₂ (hne₂ x)
    | ok v₂ =>
      simp only [Outcomes.pure, Set.mem_singleton_iff] at hrv; subst hrv
      rcases hrys with ⟨rfl, herr₁⟩ | ⟨ys₁, hys₁, hys₂⟩
      · exact Or.inl ⟨hr, .ok v₁, hr₁, .error (), herr₁, rfl⟩
      · refine Or.inr ⟨if v₁ = some true then x :: ys₁ else ys₁,
          ⟨.ok v₁, hr₁, .ok ys₁, hys₁, rfl⟩, ?_⟩
        by_cases hv₁ : v₁ = some true
        · simp only [hv₁, ↓reduceIte, evalListFilter]
          refine ⟨.ok v₂, hr₂, rys, hys₂, ?_⟩
          cases rys with
          | error u => cases u; exact hr
          | ok ys₂ =>
            simp only [Outcomes.pure, Set.mem_singleton_iff] at hr ⊢
            by_cases hv₂ : v₂ = some true
            · simp only [hv₁, hv₂, kleeneAnd, ↓reduceIte] at hr ⊢; exact hr
            · have hk' : kleeneAnd v₁ v₂ ≠ some true := fun h =>
                hv₂ ((kleeneAnd_eq_some_true_iff _ _).mp h).2
              simp only [hk', hv₂, ↓reduceIte] at hr ⊢; exact hr
        · have hk : kleeneAnd v₁ v₂ ≠ some true := fun h =>
            hv₁ ((kleeneAnd_eq_some_true_iff _ _).mp h).1
          simp only [hv₁, ↓reduceIte] at hr ⊢
          cases rys with
          | error u => cases u; rw [hr]; exact hys₂
          | ok ys₂ =>
            simp only [Outcomes.pure, Set.mem_singleton_iff, hk, ↓reduceIte] at hr
            rw [hr]; exact hys₂

private theorem evalListFilter_and_cons_mpr {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₂ : ∀ x, (p₂ x).Nonempty) (hne₂ : ∀ x, .error () ∉ p₂ x)
    (x : α) (xs : List α) {r : Except Unit (List α)}
    (hr : r ∈ (Outcomes.both (p₁ x) (evalListFilter xs p₁) fun v ys =>
        Outcomes.pure (if v = some true then x :: ys else ys)).bind
      fun ys => evalListFilter ys p₂) :
    r ∈ Outcomes.both (Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂))
      ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂)
      fun v ys => Outcomes.pure (if v = some true then x :: ys else ys) := by
  rcases hr with ⟨rfl, r₁, hr₁, rxs, hrxs, herr⟩ | ⟨ys, ⟨r₁, hr₁, rxs, hrxs, hys⟩, hr⟩
  · cases r₁ with
    | error u =>
      cases u
      obtain ⟨r₂, hr₂⟩ := hp₂ x
      obtain ⟨rys, hrys⟩ : ((evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂).Nonempty := by
        cases rxs with
        | error u' => cases u'; exact ⟨.error (), Or.inl ⟨rfl, hrxs⟩⟩
        | ok ys₁ =>
          obtain ⟨rys, hrys⟩ := evalListFilter_nonempty' hp₂ ys₁
          exact ⟨rys, Or.inr ⟨ys₁, hrxs, hrys⟩⟩
      exact ⟨.error (), ⟨.error (), hr₁, r₂, hr₂, rfl⟩, rys, hrys, rfl⟩
    | ok v₁ =>
      cases rxs with
      | error u =>
        cases u
        obtain ⟨r₂, hr₂⟩ := hp₂ x
        cases r₂ with
        | error u' => cases u'; exact absurd hr₂ (hne₂ x)
        | ok v₂ =>
          exact ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
            .error (), Or.inl ⟨rfl, hrxs⟩, rfl⟩
      | ok ys₁ => simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at herr
  · cases r₁ with
    | error _ => simp only [reduceCtorEq] at hys
    | ok v₁ =>
      cases rxs with
      | error _ => simp only [reduceCtorEq] at hys
      | ok ys₁ =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hys; subst hys
        by_cases hv₁ : v₁ = some true
        · simp only [hv₁, ↓reduceIte, evalListFilter] at hr
          rcases hr with ⟨r₂, hr₂, rys, hrys, hm⟩
          cases r₂ with
          | error u => cases u; exact absurd hr₂ (hne₂ x)
          | ok v₂ =>
            refine ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
              rys, Or.inr ⟨ys₁, hrxs, hrys⟩, ?_⟩
            cases rys with
            | error u => cases u; exact hm
            | ok ys₂ =>
              simp only [Outcomes.pure, Set.mem_singleton_iff] at hm ⊢
              by_cases hv₂ : v₂ = some true
              · simp only [hv₁, hv₂, kleeneAnd, ↓reduceIte] at hm ⊢; exact hm
              · have hk' : kleeneAnd v₁ v₂ ≠ some true := fun h =>
                  hv₂ ((kleeneAnd_eq_some_true_iff _ _).mp h).2
                simp only [hk', hv₂, ↓reduceIte] at hm ⊢; exact hm
        · simp only [hv₁, ↓reduceIte] at hr
          obtain ⟨r₂, hr₂⟩ := hp₂ x
          cases r₂ with
          | error u => cases u; exact absurd hr₂ (hne₂ x)
          | ok v₂ =>
            have hk : kleeneAnd v₁ v₂ ≠ some true := fun h =>
              hv₁ ((kleeneAnd_eq_some_true_iff _ _).mp h).1
            refine ⟨.ok (kleeneAnd v₁ v₂), ⟨.ok v₁, hr₁, .ok v₂, hr₂, rfl⟩,
              r, Or.inr ⟨ys₁, hrxs, hr⟩, ?_⟩
            cases r with
            | error u => cases u; rfl
            | ok ys₂ => simp only [hk, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff]

/-- `evalListFilter` of a Kleene conjunction equals two sequential filters when
the second predicate is total and never errors. -/
private theorem evalListFilter_and {α : Type} {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x, .error () ∉ p₂ x) :
    ∀ xs : List α,
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      (evalListFilter xs p₁).bind fun ys => evalListFilter ys p₂
  | [] => by simp only [evalListFilter, Outcomes.bind_pure]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_and hp₁ hp₂ hne₂ xs]
    ext r
    exact ⟨evalListFilter_and_cons_mp hp₁ hne₂ x xs, evalListFilter_and_cons_mpr hp₂ hne₂ x xs⟩

/-- Filtering a bag by a Kleene conjunction equals filtering sequentially when
the second predicate is total and error-free on every element. -/
theorem evalBagFilter_and {α : Type} (b : Multiset α)
    {p₁ p₂ : α → Outcomes (Option Bool)}
    (hp₁ : ∀ x, (p₁ x).Nonempty) (hp₂ : ∀ x, (p₂ x).Nonempty)
    (hne₂ : ∀ x ∈ b, .error () ∉ p₂ x) :
    evalBagFilter b (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
      Outcomes.pure (kleeneAnd v₁ v₂)) =
    (evalBagFilter b p₁).bind fun b' => evalBagFilter b' p₂ := by
  refine Quotient.inductionOn b (fun xs hne₂ => ?_) hne₂
  -- Restrict `p₂` outside `xs` to a dummy error-free predicate so `evalListFilter_and` applies.
  let p₂' : α → Outcomes (Option Bool) := fun x =>
    if x ∈ xs then p₂ x else Outcomes.pure none
  have hp₂' : ∀ x, (p₂' x).Nonempty := fun x => by
    dsimp only [p₂']; split
    · exact hp₂ x
    · exact ⟨.ok none, rfl⟩
  have hne₂' : ∀ x, .error () ∉ p₂' x := fun x => by
    dsimp only [p₂']; split
    · rename_i hx; exact hne₂ x (Multiset.mem_coe.mpr hx)
    · intro h; simp only [Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq] at h
  change evalBagFilter (xs : Multiset α) _ = (evalBagFilter (xs : Multiset α) p₁).bind _
  rw [evalBagFilter_ofList, evalBagFilter_ofList, Outcomes.bind_map]
  have h1 : evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂ x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) =
      evalListFilter xs (fun x => Outcomes.both (p₁ x) (p₂' x) fun v₁ v₂ =>
        Outcomes.pure (kleeneAnd v₁ v₂)) :=
    evalListFilter_congr xs fun y hy => by simp only [p₂', hy, ↓reduceIte]
  rw [h1, evalListFilter_and hp₁ hp₂' hne₂' xs, Outcomes.map_bind]
  ext r
  constructor <;> rintro (⟨rfl, herr⟩ | ⟨ys, hys, hr⟩)
  · exact Or.inl ⟨rfl, herr⟩
  · refine Or.inr ⟨ys, hys, ?_⟩
    dsimp only at hr ⊢
    rw [evalBagFilter_ofList]
    have h2 : evalListFilter ys p₂' = evalListFilter ys p₂ :=
      evalListFilter_congr ys fun z hz => by
        have hzx : z ∈ xs := (mem_of_ok_mem_evalListFilter xs hys z hz).1
        simp only [p₂', hzx, ↓reduceIte]
    rw [← h2]; exact hr
  · exact Or.inl ⟨rfl, herr⟩
  · refine Or.inr ⟨ys, hys, ?_⟩
    dsimp only at hr ⊢
    rw [evalBagFilter_ofList] at hr
    have h2 : evalListFilter ys p₂' = evalListFilter ys p₂ :=
      evalListFilter_congr ys fun z hz => by
        have hzx : z ∈ xs := (mem_of_ok_mem_evalListFilter xs hys z hz).1
        simp only [p₂', hzx, ↓reduceIte]
    rw [h2]; exact hr

/-- If a total predicate can error on some element of a list, `evalListFilter`
contains `.error ()`. -/
private theorem error_mem_evalListFilter_of_mem {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    ∀ {xs : List α} {x : α}, x ∈ xs → .error () ∈ p x → .error () ∈ evalListFilter xs p
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, herr => by
    simp only [evalListFilter]
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨rys, hrys⟩ := evalListFilter_nonempty' hp ys
      exact ⟨.error (), herr, rys, hrys, rfl⟩
    · obtain ⟨ry, hry⟩ := hp y
      have hrec := error_mem_evalListFilter_of_mem hp hx' herr
      cases ry with
      | error u => cases u; exact ⟨.error (), hry, .error (), hrec, rfl⟩
      | ok v => exact ⟨.ok v, hry, .error (), hrec, rfl⟩

/-- If a total predicate can error on some element of a bag, `evalBagFilter`
contains `.error ()`. -/
theorem error_mem_evalBagFilter_of_mem {α : Type} {b : Multiset α}
    {p : α → Outcomes (Option Bool)} (hp : ∀ x, (p x).Nonempty)
    {x : α} (hx : x ∈ b) (herr : .error () ∈ p x) :
    .error () ∈ evalBagFilter b p := by
  refine Quotient.inductionOn b (fun xs hx => ?_) hx
  change .error () ∈ evalBagFilter (xs : Multiset α) p
  rw [evalBagFilter_ofList]
  exact ⟨.error (), error_mem_evalListFilter_of_mem hp (Multiset.mem_coe.mp hx) herr, rfl⟩

/-- Filtering a concatenation filters both parts, evaluating the predicate on
every element of each, when the predicate is total. -/
private theorem evalListFilter_append {α : Type} {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) (ys : List α) :
    ∀ xs : List α, evalListFilter (xs ++ ys) p =
      Outcomes.both (evalListFilter xs p) (evalListFilter ys p) fun a b => Outcomes.pure (a ++ b)
  | [] => by
    simp only [List.nil_append, evalListFilter, Outcomes.both_pure_left]
    exact (Outcomes.bind_pure_self _).symm
  | x :: xs => by
    simp only [List.cons_append, evalListFilter, evalListFilter_append hp ys xs]
    refine (Outcomes.Rel.both_assoc_left (g := .equiv) (hp x) (evalListFilter_nonempty' hp xs)
      (evalListFilter_nonempty' hp ys) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)
      fun v a b => ?_).symm
    simp only [Outcomes.Rel, Outcomes.bind_pure]
    by_cases hv : v = some true <;> simp only [hv, ↓reduceIte, List.cons_append]

/-- Filtering the sum of two bags filters each, when the predicate is total
(`UNION ALL` under a filter). -/
theorem evalBagFilter_add {α : Type} (b₁ b₂ : Multiset α) {p : α → Outcomes (Option Bool)}
    (hp : ∀ x, (p x).Nonempty) :
    evalBagFilter (b₁ + b₂) p =
      Outcomes.both (evalBagFilter b₁ p) (evalBagFilter b₂ p) fun x y => Outcomes.pure (x + y) := by
  refine Quotient.inductionOn₂ b₁ b₂ fun xs ys => ?_
  change evalBagFilter ((xs : Multiset α) + (ys : Multiset α)) p =
    Outcomes.both (evalBagFilter (xs : Multiset α) p) (evalBagFilter (ys : Multiset α) p) _
  rw [Multiset.coe_add, evalBagFilter_ofList, evalBagFilter_ofList, evalBagFilter_ofList,
    evalListFilter_append hp, Outcomes.map_both, Outcomes.both_map_left, Outcomes.both_map_right]
  congr 1; funext a b
  rw [Outcomes.map_pure, Multiset.coe_add]

/-! ## Deterministic `evalBagFilter` characterization -/

/-- Whether a deterministic three-valued evaluation succeeded with `TRUE`. -/
def isOkTrue : Except Unit (Option Bool) → Bool
  | .ok (some true) => true
  | _ => false

/-- On a deterministic (singleton) predicate, `evalListFilter` either fails if
any element fails, or succeeds with `List.filter`. -/
private theorem evalListFilter_singleton {α : Type} (f : α → Except Unit (Option Bool)) :
    ∀ xs : List α,
      evalListFilter xs (fun x => {f x}) =
        if ∃ x ∈ xs, f x = .error () then Outcomes.err
        else Outcomes.pure (xs.filter fun x => isOkTrue (f x))
  | [] => by
    simp only [evalListFilter, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
      List.filter_nil]
  | x :: xs => by
    simp only [evalListFilter, evalListFilter_singleton f xs]
    cases hfx : f x with
    | error u =>
      cases u
      have hex : ∃ y ∈ x :: xs, f y = .error () := ⟨x, List.mem_cons_self, hfx⟩
      simp only [hex, ↓reduceIte]
      ext r
      simp only [Outcomes.both, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl, _, _, rfl⟩; rfl
      · rintro rfl
        split
        · exact ⟨.error (), rfl, .error (), rfl, rfl⟩
        · exact ⟨.error (), rfl, .ok (xs.filter fun y => isOkTrue (f y)), rfl, rfl⟩
    | ok v =>
      by_cases hxs : ∃ y ∈ xs, f y = .error ()
      · have hex : ∃ y ∈ x :: xs, f y = .error () := by
          obtain ⟨y, hy, hfy⟩ := hxs; exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
        simp only [hxs, hex, ↓reduceIte]
        ext r
        simp only [Outcomes.both, Outcomes.err, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl, _, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨.ok v, rfl, .error (), rfl, rfl⟩
      · have hno : ¬ ∃ y ∈ x :: xs, f y = .error () := by
          rintro ⟨y, hy, hfy⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · rw [hfx] at hfy; cases hfy
          · exact hxs ⟨y, hy', hfy⟩
        simp only [hxs, hno, ↓reduceIte, List.filter_cons, hfx]
        ext r
        simp only [Outcomes.both, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have hok : isOkTrue (.ok v) = true ↔ v = some true := by
          cases v with
          | none => decide
          | some b => cases b <;> decide
        have hbranch : (if v = some true then x :: xs.filter (fun y => isOkTrue (f y))
              else xs.filter (fun y => isOkTrue (f y))) =
            (if isOkTrue (.ok v) = true then x :: xs.filter (fun y => isOkTrue (f y))
              else xs.filter (fun y => isOkTrue (f y))) := by
          by_cases hv : v = some true
          · simp only [hv, isOkTrue, ↓reduceIte]
          · have hok' : isOkTrue (.ok v) = false := by
              cases h : isOkTrue (.ok v)
              · rfl
              · exact absurd (hok.mp h) hv
            simp only [hv, hok', ↓reduceIte, Bool.false_eq_true]
        constructor
        · rintro ⟨_, rfl, _, rfl, rfl⟩; exact congrArg Except.ok hbranch
        · rintro rfl
          exact ⟨.ok v, rfl, .ok (xs.filter fun y => isOkTrue (f y)), rfl,
            congrArg Except.ok hbranch.symm⟩

/-- On a deterministic (singleton) predicate, `evalBagFilter` either fails if
any element in the bag fails, or deterministically returns `b.filter`. -/
theorem evalBagFilter_singleton {α : Type} (b : Multiset α)
    (f : α → Except Unit (Option Bool)) :
    evalBagFilter b (fun x => {f x}) =
      if ∃ x ∈ b, f x = .error () then Outcomes.err
      else Outcomes.pure (b.filter fun x => isOkTrue (f x) = true) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagFilter (xs : Multiset α) (fun x => {f x}) =
    if ∃ x ∈ (xs : Multiset α), f x = .error () then Outcomes.err
    else Outcomes.pure ((xs : Multiset α).filter fun x => isOkTrue (f x) = true)
  rw [evalBagFilter_ofList, evalListFilter_singleton]
  have hiff : (∃ x ∈ xs, f x = .error ()) ↔ (∃ x ∈ (xs : Multiset α), f x = .error ()) := by
    simp only [Multiset.mem_coe]
  by_cases h : ∃ x ∈ xs, f x = .error ()
  · simp only [h, hiff.mp h, ↓reduceIte, Outcomes.map_err]
  · have h' : ¬ ∃ x ∈ (xs : Multiset α), f x = .error () := fun hx => h (hiff.mpr hx)
    simp only [h, h', ↓reduceIte, Outcomes.map_pure, Multiset.filter_coe, Bool.decide_eq_true]

/-- A total, subsingleton outcome set is a singleton `{r}`. -/
theorem outcomes_eq_singleton_of_nonempty_subsingleton {α : Type} {o : Outcomes α}
    (hne : o.Nonempty) (hsub : o.Subsingleton) :
    ∃ r : Except Unit α, o = {r} := by
  obtain ⟨r, hr⟩ := hne
  refine ⟨r, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hx => hsub hx hr, fun hx => hx ▸ hr⟩

/-- Extract a deterministic function `f` from a total, subsingleton family of
three-valued outcomes. -/
theorem exists_det_of_nonempty_subsingleton {α : Type} {p : α → Outcomes (Option Bool)}
    (hne : ∀ x, (p x).Nonempty) (hsub : ∀ x, (p x).Subsingleton) :
    ∃ f : α → Except Unit (Option Bool), ∀ x, p x = {f x} :=
  Classical.axiomOfChoice fun x =>
    outcomes_eq_singleton_of_nonempty_subsingleton (hne x) (hsub x)

/-- A filter whose predicate has the same single successful truth value on every
element keeps every element or none. -/
theorem evalBagFilter_const {α : Type} (b : Multiset α) (v : Option Bool) :
    evalBagFilter b (fun _ => Outcomes.pure v) =
      Outcomes.pure (if v = some true then b else 0) := by
  have h := evalBagFilter_singleton b fun _ => .ok v
  have hno : ¬ ∃ x ∈ b, (Except.ok v : Except Unit (Option Bool)) = .error () :=
    fun ⟨_, _, h⟩ => nomatch h
  simp only [hno, ↓reduceIte] at h
  refine h.trans ?_
  by_cases hv : v = some true
  · simp only [hv, isOkTrue, ↓reduceIte, Multiset.filter_true]
  · have hok : isOkTrue (.ok v) = false := by
      rcases v with _ | _ | _ <;> first | rfl | exact absurd rfl hv
    simp only [hok, hv, ↓reduceIte, Bool.false_eq_true, Multiset.filter_false]

/-! ## Truth values of a predicate over a row frame -/

/-- The truth values of a Boolean expression form a nonempty outcome set. -/
theorem evalE_map_truthOf_nonempty (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) (e : Expr D Γ D.boolTy) :
    ((evalE M ρ e).map truthOf).Nonempty := by
  obtain ⟨r, hr⟩ := evalE_nonempty M ρ e
  exact ⟨r.map truthOf, r, hr, rfl⟩

/-- The truth values of a deterministic Boolean expression have at most one outcome. -/
theorem evalE_map_truthOf_subsingleton (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) {e : Expr D Γ D.boolTy} (hsub : (evalE M ρ e).Subsingleton) :
    ((evalE M ρ e).map truthOf).Subsingleton := by
  rintro r₁ ⟨x₁, hx₁, rfl⟩ r₂ ⟨x₂, hx₂, rfl⟩
  rw [hsub hx₁ hx₂]

/-- A deterministic reading `f` of a predicate that cannot fail on some row never
fails there. -/
theorem det_ne_error {M : Model D} {Γ : Ctx D} {s : Schema D} {ρ : Valuation D Γ}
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

/-- Every Core predicate over a row frame reads as a deterministic function of the
row (`evalE_subsingleton`). -/
theorem exists_det_truthOf (M : Model D) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    (e : Expr D (.row s :: Γ) D.boolTy) :
    ∃ f : Row D s → Except Unit (Option Bool),
      ∀ r, (evalE M (.row r ρ) e).map truthOf = {f r} :=
  exists_det_of_nonempty_subsingleton (fun r => evalE_map_truthOf_nonempty M (.row r ρ) e)
    (fun r => evalE_map_truthOf_subsingleton M (.row r ρ) (evalE_subsingleton M (.row r ρ) e))

/-! ## Inner joins -/

/-- The meaning of an inner join (`eval`'s equation for it). -/
theorem eval_join_inner (M : Model D) {Γ : Ctx D} {a b : Schema D}
    (ρ : Valuation D Γ) (l : Plan D Γ a) (r : Plan D Γ b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    eval M ρ (.join .inner l r c) =
      Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
        evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) fun xy =>
          (evalE M (.row xy ρ) c).map truthOf :=
  rfl

/-- Filtering a product on its left component filters the left factor. -/
theorem filter_product_fst {α β : Type} (bl : Multiset α) (br : Multiset β) (P : α → Prop)
    [DecidablePred P] :
    (bl.product br).filter (fun xy => P xy.1) = (bl.filter P).product br := by
  change (bl ×ˢ br).filter (fun xy => P xy.1) = bl.filter P ×ˢ br
  induction bl using Multiset.induction_on with
  | empty => simp only [Multiset.zero_product, Multiset.filter_zero]
  | cons x s ih =>
    rw [Multiset.cons_product, Multiset.filter_add, ih, Multiset.filter_map]
    by_cases hx : P x
    · simp only [Function.comp_def, hx, Multiset.filter_true, Multiset.filter_cons_of_pos _ hx,
        Multiset.cons_product]
    · simp only [Function.comp_def, hx, Multiset.filter_false, Multiset.map_zero, zero_add,
        Multiset.filter_cons_of_neg _ hx]

/-- Filtering a product on its right component filters the right factor. -/
theorem filter_product_snd {α β : Type} (bl : Multiset α) (br : Multiset β) (P : β → Prop)
    [DecidablePred P] :
    (bl.product br).filter (fun xy => P xy.2) = bl.product (br.filter P) := by
  change (bl ×ˢ br).filter (fun xy => P xy.2) = bl ×ˢ br.filter P
  induction bl using Multiset.induction_on with
  | empty => simp only [Multiset.zero_product, Multiset.filter_zero]
  | cons x s ih =>
    rw [Multiset.cons_product, Multiset.filter_add, ih, Multiset.filter_map,
      Multiset.cons_product]
    rfl

/-- The pairs of a product whose left row passes `Q`, appended: the appended
pairs of the left input filtered by `Q`. -/
theorem map_append_product_filter_left {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (Q : Row D a → Prop) [DecidablePred Q] :
    ((bl.filter Q).product br).map (fun xy => Row.append xy.1 xy.2) =
      ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter fun xy => Q xy.split.1 := by
  rw [Multiset.filter_map, ← filter_product_fst]
  simp only [Function.comp_def, Row.split_append]

/-- The pairs of a product whose right row passes `Q`, appended: the appended
pairs of the right input filtered by `Q`. -/
theorem map_append_product_filter_right {a b : Schema D} (bl : Bag D a) (br : Bag D b)
    (Q : Row D b → Prop) [DecidablePred Q] :
    (bl.product (br.filter Q)).map (fun xy => Row.append xy.1 xy.2) =
      ((bl.product br).map fun xy => Row.append xy.1 xy.2).filter fun xy => Q xy.split.2 := by
  rw [Multiset.filter_map, ← filter_product_snd]
  simp only [Function.comp_def, Row.split_append]

/-! ## Stacked deterministic filters -/

/-- The truth values of a predicate that cannot fail do not include a failure. -/
theorem error_not_mem_map_truthOf {M : Model D} {Γ : Ctx D} {ρ : Valuation D Γ}
    {e : Expr D Γ D.boolTy} (he : .error () ∉ evalE M ρ e) :
    .error () ∉ (evalE M ρ e).map truthOf := by
  rintro ⟨x, hx, hxe⟩
  cases x with
  | error u => cases u; exact he hx
  | ok _ => cases hxe

/-- Binding after a filter whose deterministic reading never fails passes the
filtered bag on. -/
theorem evalBagFilter_bind_ne_error {α β : Type} (b : Multiset α)
    {f : α → Except Unit (Option Bool)} (hf : ∀ x, f x ≠ .error ()) (k : Multiset α → Outcomes β) :
    (evalBagFilter b fun x => {f x}).bind k = k (b.filter fun x => isOkTrue (f x) = true) := by
  have hno : ¬ ∃ x ∈ b, f x = .error () := fun ⟨x, _, h⟩ => hf x h
  simp only [evalBagFilter_singleton, hno, ↓reduceIte, Outcomes.bind_pure]

/-- Filtering a bag `b` by a deterministic `fc` and then by a deterministic `fe`
of each element's `side`, where `fe` never fails, is filtering by `fc` the bag
`b'` of the elements `fe` keeps, unless `fc` fails on an element of `b`. This is
a filter pushed below the side of a join it reads. -/
theorem evalBagFilter_bind_filter {α σ : Type} (b b' : Multiset α)
    (fc : α → Except Unit (Option Bool)) (fe : σ → Except Unit (Option Bool))
    (side : α → σ) (hfe : ∀ x, fe x ≠ .error ())
    (hb' : b' = b.filter fun x => isOkTrue (fe (side x)) = true)
    (hc : ¬ ∃ x ∈ b, fc x = .error ()) :
    ((evalBagFilter b fun x => {fc x}).bind fun b₁ => evalBagFilter b₁ fun x => {fe (side x)}) =
      evalBagFilter b' fun x => {fc x} := by
  subst hb'
  have hc' : ¬ ∃ x ∈ b.filter fun x => isOkTrue (fe (side x)) = true, fc x = .error () :=
    fun ⟨x, hx, herr⟩ => hc ⟨x, (Multiset.mem_filter.mp hx).1, herr⟩
  have he : ∀ b₁ : Multiset α, ¬ ∃ x ∈ b₁, fe (side x) = .error () :=
    fun _ ⟨x, _, herr⟩ => hfe _ herr
  simp only [evalBagFilter_singleton, hc, hc', he, ↓reduceIte, Outcomes.bind_pure,
    Multiset.filter_filter]
  exact congrArg Outcomes.pure (Multiset.filter_congr fun _ _ => and_comm)

/-- `evalBagFilter_bind_filter` as a relation: the two sides are related by `g`
when either `g` removes errors (an `fc` failure on `b` makes the left side fail)
or `fc` never fails. -/
theorem evalBagFilter_bind_filter_rel {α σ : Type} {g : Guarantee} (b b' : Multiset α)
    (fc : α → Except Unit (Option Bool)) (fe : σ → Except Unit (Option Bool))
    (side : α → σ) (hfe : ∀ x, fe x ≠ .error ())
    (hb' : b' = b.filter fun x => isOkTrue (fe (side x)) = true)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ ∀ x, fc x ≠ .error ())) :
    Outcomes.Rel g
      ((evalBagFilter b fun x => {fc x}).bind fun b₁ => evalBagFilter b₁ fun x => {fe (side x)})
      (evalBagFilter b' fun x => {fc x}) := by
  rcases hg with rfl | ⟨rfl, hc⟩
  · intro hne
    have hc : ¬ ∃ x ∈ b, fc x = .error () := fun h => hne (by
      simp only [evalBagFilter_singleton, h, ↓reduceIte, Outcomes.bind_err]; rfl)
    rw [evalBagFilter_bind_filter b b' fc fe side hfe hb' hc]
  · exact (evalBagFilter_bind_filter b b' fc fe side hfe hb' fun ⟨x, _, h⟩ => hc x h).symm

/-! ## Deterministic `evalBagMap` characterization -/

/-- On a deterministic (singleton) function, `evalListMap` either fails if the
function fails on an element, or maps the list by `k`, the function's value
where it succeeds. -/
private theorem evalListMap_singleton {α β : Type} (g : α → Except Unit β) (k : α → β)
    (hk : ∀ x, g x ≠ .error () → g x = .ok (k x)) :
    ∀ xs : List α, evalListMap xs (fun x => {g x}) =
      if ∃ x ∈ xs, g x = .error () then Outcomes.err else Outcomes.pure (xs.map k)
  | [] => by
    simp only [evalListMap, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.map_nil]
  | x :: xs => by
    have hrec := evalListMap_singleton g k hk xs
    have hne : (evalListMap xs fun x => {g x}).Nonempty := by
      rw [hrec]; split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    simp only [evalListMap]
    by_cases hx : g x = .error ()
    · have hex : ∃ y ∈ x :: xs, g y = .error () := ⟨x, List.mem_cons_self, hx⟩
      simp only [hex, ↓reduceIte, hx]
      exact Outcomes.both_err_left hne _
    · have hgx : ({g x} : Outcomes β) = Outcomes.pure (k x) := by rw [hk x hx]; rfl
      have hiff : (∃ y ∈ x :: xs, g y = .error ()) ↔ ∃ y ∈ xs, g y = .error () := by
        simp only [List.mem_cons, exists_eq_or_imp, hx, false_or]
      rw [hgx, Outcomes.both_pure_left, hrec, if_congr hiff rfl rfl]
      split
      · exact Outcomes.bind_err _
      · rw [Outcomes.bind_pure, List.map_cons]

/-- On a deterministic (singleton) function `g`, `evalBagMap` either fails if `g`
fails on an element of the bag, or maps the bag by `k`, the value of `g` where
it succeeds. -/
theorem evalBagMap_singleton {α β : Type} (b : Multiset α) (g : α → Except Unit β) (k : α → β)
    (hk : ∀ x, g x ≠ .error () → g x = .ok (k x)) :
    evalBagMap b (fun x => {g x}) =
      if ∃ x ∈ b, g x = .error () then Outcomes.err else Outcomes.pure (b.map k) := by
  refine Quotient.inductionOn b fun xs => ?_
  change evalBagMap (xs : Multiset α) (fun x => {g x}) =
    if ∃ x ∈ (xs : Multiset α), g x = .error () then Outcomes.err
    else Outcomes.pure ((xs : Multiset α).map k)
  rw [evalBagMap_ofList, evalListMap_singleton g k hk]
  simp only [Multiset.mem_coe, Multiset.map_coe]
  split
  · exact Outcomes.map_err _
  · exact Outcomes.map_pure _ _

/-! ## Key-equal valuations -/

/-- Every valuation is key-equal to itself. -/
theorem Valuation.KeyEq.refl : {Γ : Ctx D} → (ρ : Valuation D Γ) → ρ.KeyEq ρ
  | _, .nil => .nil
  | _, .row _ ρ => .row rfl (Valuation.KeyEq.refl ρ)
  | _, .rel b ρ => .rel b (Valuation.KeyEq.refl ρ)

/-! ## `DISTINCT` representatives -/

/-- Every bag has a `DISTINCT` representative: the one `exec` picks. -/
theorem exists_isDistinctRep {s : Schema D} (b : Bag D s) : ∃ out, IsDistinctRep b out := by
  have h := dedupKey_isDistinctRep b.toList
  rw [Multiset.coe_toList] at h
  exact ⟨_, h⟩

/-- Every member of a bag is in some `DISTINCT` representative of it: put it
first, and `exec`'s `distinct` keeps it. -/
theorem exists_isDistinctRep_mem {s : Schema D} {b : Bag D s} {x : Row D s} (hx : x ∈ b) :
    ∃ out, IsDistinctRep b out ∧ x ∈ out := by
  have hb : ((x :: (b.erase x).toList : List (Row D s)) : Bag D s) = b := by
    rw [← Multiset.cons_coe, Multiset.coe_toList, Multiset.cons_erase hx]
  have h := dedupKey_isDistinctRep (x :: (b.erase x).toList)
  rw [hb] at h
  refine ⟨_, h, ?_⟩
  simp only [dedupKey, dedupKeyFrom, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    Multiset.mem_coe, List.mem_cons, true_or]

/-- A `DISTINCT` representative `out'` of the rows of `b` satisfying `P` extends to
a representative of `b` whose rows satisfying `P` are exactly `out'`: add a
representative of the rows of `b` whose key class `out'` does not represent. -/
theorem exists_isDistinctRep_filter {s : Schema D} (b : Bag D s) (P : Row D s → Prop)
    [DecidablePred P] {out' : Bag D s} (h : IsDistinctRep (b.filter P) out') :
    ∃ out, IsDistinctRep b out ∧ out.filter P = out' := by
  obtain ⟨o₂, h₂⟩ := exists_isDistinctRep (b.filter fun x => Row.key x ∉ out'.map Row.key)
  have hmem' : ∀ r ∈ out', r ∈ b ∧ P r := fun r hr => Multiset.mem_filter.mp (h.1 r hr)
  have hmem₂ : ∀ r ∈ o₂, r ∈ b ∧ Row.key r ∉ out'.map Row.key :=
    fun r hr => Multiset.mem_filter.mp (h₂.1 r hr)
  refine ⟨out' + o₂, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
  · rcases Multiset.mem_add.mp hr with hr | hr
    · exact (hmem' r hr).1
    · exact (hmem₂ r hr).1
  · rw [Multiset.map_add, Multiset.nodup_add]
    refine ⟨h.2.1, h₂.2.1, Multiset.disjoint_right.mpr fun hk => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
    exact (hmem₂ y hy).2
  · rw [Multiset.map_add, Multiset.mem_add]
    by_cases hk : Row.key r ∈ out'.map Row.key
    · exact Or.inl hk
    · exact Or.inr (h₂.2.2 r (Multiset.mem_filter.mpr ⟨hr, hk⟩))
  · have h₁ : out'.filter P = out' := Multiset.filter_eq_self.mpr fun r hr => (hmem' r hr).2
    have h₀ : o₂.filter P = 0 := Multiset.filter_eq_nil.mpr fun r hr hP =>
      (hmem₂ r hr).2 (h.2.2 r (Multiset.mem_filter.mpr ⟨(hmem₂ r hr).1, hP⟩))
    rw [Multiset.filter_add, h₁, h₀, add_zero]

/-- The rows of a `DISTINCT` representative of `b` that satisfy `P` represent the
rows of `b` that satisfy `P`, when `P` holds alike on key-equal rows of `b`. -/
theorem IsDistinctRep.filter {s : Schema D} {b out : Bag D s} (h : IsDistinctRep b out)
    (P : Row D s → Prop) [DecidablePred P]
    (hP : ∀ x ∈ b, ∀ y ∈ b, Row.key x = Row.key y → (P x ↔ P y)) :
    IsDistinctRep (b.filter P) (out.filter P) := by
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨hro, hPr⟩ := Multiset.mem_filter.mp hr
    exact Multiset.mem_filter.mpr ⟨h.1 r hro, hPr⟩
  · exact Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le P out)) h.2.1
  · obtain ⟨hrb, hPr⟩ := Multiset.mem_filter.mp hr
    obtain ⟨y, hy, hky⟩ := Multiset.mem_map.mp (h.2.2 r hrb)
    have hPy : P y := (hP y (h.1 y hy) r hrb hky).mpr hPr
    exact Multiset.mem_map.mpr ⟨y, Multiset.mem_filter.mpr ⟨hy, hPy⟩, hky⟩

end Sqlemma
