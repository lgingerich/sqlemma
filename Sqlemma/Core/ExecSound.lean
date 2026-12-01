module

public import Sqlemma.Core.Exec
public import Sqlemma.Core.Lawful
public import Sqlemma.Core.Semantics

/-!
# Agreement and totality of `exec`

Proves that the computable evaluator `exec` (`Core/Exec.lean`) always produces
an outcome permitted by the trusted semantics `eval` (`Core/Semantics.lean`),
and derives totality (`Nonempty`) of `eval`, `evalE`, `evalEs`, `evalRows` and
`evalQ` as immediate corollaries (`SPEC.md` §6.1, §6.6, §12).

Also establishes permutation invariance of `evalListMap` and `evalListFilter`,
yielding the `Multiset.ofList` characterization of `evalBagMap` and
`evalBagFilter`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Row keys and `dedupKey` -/

/-- `Row.keyEqVal` agrees with equality of optional grouping keys. -/
theorem Row.keyEqVal_iff_map_gkey (t : D.Ty) (x y : Option (D.Val t)) :
    Row.keyEqVal t x y = true ↔ x.map (D.gkey t) = y.map (D.gkey t) := by
  cases x <;> cases y <;> simp only [Row.keyEqVal, Option.map, decide_eq_true_eq,
    Option.some.injEq, Bool.false_eq_true, reduceCtorEq]

/-- `Row.keyEq` agrees with equality of `Row.key`. -/
theorem Row.keyEq_iff_key_eq : {s : Schema D} → (x y : Row D s) →
    Row.keyEq x y = true ↔ Row.key x = Row.key y
  | [], .nil, .nil => by simp only [Row.keyEq, Row.key]
  | t :: _, .cons x xs, .cons y ys => by
    simp only [Row.keyEq, Row.key, Bool.and_eq_true, Row.keyEqVal_iff_map_gkey,
      Row.keyEq_iff_key_eq xs ys, HList.cons.injEq]

private theorem any_keyEq_iff_mem_map_key {s : Schema D} (seen : List (Row D s)) (r : Row D s) :
    seen.any (Row.keyEq · r) = true ↔ Row.key r ∈ seen.map Row.key := by
  simp only [List.any_eq_true, List.mem_map, Row.keyEq_iff_key_eq]

private theorem dedupKeyFrom_spec {s : Schema D} :
    ∀ (rows seen : List (Row D s)),
      (∀ r ∈ dedupKeyFrom seen rows, r ∈ rows) ∧
      (∀ r ∈ dedupKeyFrom seen rows, Row.key r ∉ seen.map Row.key) ∧
      ((dedupKeyFrom seen rows).map Row.key).Nodup ∧
      (∀ r ∈ rows, Row.key r ∈ seen.map Row.key ∨ Row.key r ∈ (dedupKeyFrom seen rows).map Row.key)
  | [], seen => by
    simp only [dedupKeyFrom, List.not_mem_nil, false_implies, implies_true, List.map_nil,
      List.nodup_nil, and_self]
  | r :: rs, seen => by
    simp only [dedupKeyFrom]
    split
    · rename_i hseen
      have hmem : Row.key r ∈ seen.map Row.key := (any_keyEq_iff_mem_map_key seen r).mp hseen
      obtain ⟨hsub, hdisj, hnodup, hcov⟩ := dedupKeyFrom_spec rs seen
      refine ⟨fun x hx => List.mem_cons_of_mem r (hsub x hx), hdisj, hnodup, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl hmem
      · exact hcov x hx'
    · rename_i hnotseen
      have hnotmem : Row.key r ∉ seen.map Row.key := by
        intro h
        exact hnotseen ((any_keyEq_iff_mem_map_key seen r).mpr h)
      obtain ⟨hsub, hdisj, hnodup, hcov⟩ := dedupKeyFrom_spec rs (r :: seen)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem r (hsub x hx')
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnotmem
        · intro hxs
          exact hdisj x hx' (List.mem_cons_of_mem (Row.key r) hxs)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnodup⟩
        intro hk
        rw [List.mem_map] at hk
        obtain ⟨x, hx, hkx⟩ := hk
        have hx' := hdisj x hx
        rw [List.map_cons] at hx'
        exact hx' (hkx ▸ List.mem_cons_self)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · rcases hcov x hx' with hseen' | hrest
          · rw [List.map_cons, List.mem_cons] at hseen'
            rcases hseen' with hkr | hseen''
            · exact Or.inr (by rw [List.map_cons, hkr]; exact List.mem_cons_self)
            · exact Or.inl hseen''
          · exact Or.inr (List.mem_cons_of_mem (Row.key r) hrest)

/-- `dedupKey` produces a valid `DISTINCT` representative of its input list. -/
theorem dedupKey_isDistinctRep {s : Schema D} (rows : List (Row D s)) :
    IsDistinctRep (rows : Bag D s) (dedupKey rows : Bag D s) := by
  obtain ⟨hsub, _, hnodup, hcov⟩ := dedupKeyFrom_spec rows []
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact Multiset.mem_coe.mpr (hsub r (Multiset.mem_coe.mp hr))
  · simpa only [dedupKey, Multiset.map_coe, Multiset.coe_nodup] using hnodup
  · intro r hr
    have h := hcov r (Multiset.mem_coe.mp hr)
    simp only [List.map_nil, List.not_mem_nil, false_or] at h
    simpa only [dedupKey, Multiset.map_coe, Multiset.mem_coe] using h

/-! ## Outcome combinators and bag-lifting permutation invariance -/

private theorem outcomes_map_both {α β γ δ : Type} (ox : Outcomes α) (oy : Outcomes β)
    (g : α → β → Outcomes γ) (f : γ → δ) :
    (Outcomes.both ox oy g).map f = Outcomes.both ox oy fun a b => (g a b).map f := by
  ext r
  constructor
  · rintro ⟨r₀, ⟨rx, hrx, ry, hry, hm⟩, rfl⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry
    · rw [hm]; rfl
    · rw [hm]; rfl
    · rw [hm]; rfl
    · exact ⟨r₀, hm, rfl⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    cases rx with
    | error u =>
      cases u; rw [hm]
      exact ⟨.error (), ⟨.error (), hrx, ry, hry, rfl⟩, rfl⟩
    | ok a =>
      cases ry with
      | error u =>
        cases u; rw [hm]
        exact ⟨.error (), ⟨.ok a, hrx, .error (), hry, rfl⟩, rfl⟩
      | ok b =>
        obtain ⟨r₀, hr₀, rfl⟩ := hm
        exact ⟨r₀, ⟨.ok a, hrx, .ok b, hry, hr₀⟩, rfl⟩

private theorem outcomes_both_map_right {α β β' γ : Type} (ox : Outcomes α) (oy : Outcomes β)
    (h : β → β') (g : α → β' → Outcomes γ) :
    Outcomes.both ox (oy.map h) g = Outcomes.both ox oy fun a b => g a (h b) := by
  ext r
  constructor
  · rintro ⟨rx, hrx, _, ⟨ry, hry, rfl⟩, hm⟩
    refine ⟨rx, hrx, ry, hry, ?_⟩
    cases rx <;> cases ry <;> exact hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    refine ⟨rx, hrx, ry.map h, ⟨ry, hry, rfl⟩, ?_⟩
    cases rx <;> cases ry <;> exact hm

private theorem outcomes_both_nested_swap {α β γ : Type} (ox : Outcomes α) (oy : Outcomes β)
    (oz : Outcomes γ) (g₁ : α → γ → γ) (g₂ : β → γ → γ)
    (hcomm : ∀ a b c, g₁ a (g₂ b c) = g₂ b (g₁ a c)) :
    Outcomes.both ox (Outcomes.both oy oz fun b c => Outcomes.pure (g₂ b c))
      (fun a c => Outcomes.pure (g₁ a c)) =
    Outcomes.both oy (Outcomes.both ox oz fun a c => Outcomes.pure (g₁ a c))
      (fun b c => Outcomes.pure (g₂ b c)) := by
  have hsub : ∀ {α β : Type} (ox : Outcomes α) (oy : Outcomes β)
      (g₁ : α → γ → γ) (g₂ : β → γ → γ)
      (_ : ∀ a b c, g₁ a (g₂ b c) = g₂ b (g₁ a c)),
      Outcomes.both ox (Outcomes.both oy oz fun b c => Outcomes.pure (g₂ b c))
        (fun a c => Outcomes.pure (g₁ a c)) ⊆
      Outcomes.both oy (Outcomes.both ox oz fun a c => Outcomes.pure (g₁ a c))
        (fun b c => Outcomes.pure (g₂ b c)) := by
    intro α β ox oy g₁ g₂ hc r hr
    rcases hr with ⟨rx, hrx, ryz, ⟨ry, hry, rz, hrz, h1⟩, h2⟩
    cases rx with
    | error u =>
      cases u
      refine ⟨ry, hry, .error (), ⟨.error (), hrx, rz, hrz, rfl⟩, ?_⟩
      cases ry <;> exact h2
    | ok a =>
      cases ry with
      | error u =>
        cases u
        rw [h1] at h2
        cases rz with
        | error u =>
          cases u
          exact ⟨.error (), hry, .error (), ⟨.ok a, hrx, .error (), hrz, rfl⟩, h2⟩
        | ok c =>
          exact ⟨.error (), hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, h2⟩
      | ok b =>
        cases rz with
        | error u =>
          cases u
          rw [h1] at h2
          exact ⟨.ok b, hry, .error (), ⟨.ok a, hrx, .error (), hrz, rfl⟩, h2⟩
        | ok c =>
          rw [h1] at h2
          refine ⟨.ok b, hry, .ok (g₁ a c), ⟨.ok a, hrx, .ok c, hrz, rfl⟩, ?_⟩
          simp only [Outcomes.pure, Set.mem_singleton_iff] at h2 ⊢
          rw [h2, hc a b c]
  exact Set.Subset.antisymm (hsub ox oy g₁ g₂ hcomm)
    (hsub oy ox g₂ g₁ fun b a c => (hcomm a b c).symm)

private theorem evalListMap_cons_bag {α β : Type} (x : α) (xs : List α) (f : α → Outcomes β) :
    (evalListMap (x :: xs) f).map Multiset.ofList =
      Outcomes.both (f x) ((evalListMap xs f).map Multiset.ofList)
        (fun y b => Outcomes.pure (y ::ₘ b)) := by
  simp only [evalListMap]
  rw [outcomes_map_both, outcomes_both_map_right]
  congr 1; funext y ys
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨.ok (y :: ys), rfl, rfl⟩

private theorem evalListMap_perm {α β : Type} {f : α → Outcomes β} {xs ys : List α}
    (h : xs.Perm ys) :
    (evalListMap xs f).map Multiset.ofList = (evalListMap ys f).map Multiset.ofList := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    rw [evalListMap_cons_bag, evalListMap_cons_bag, ih]
  | swap x y l =>
    rw [evalListMap_cons_bag, evalListMap_cons_bag, evalListMap_cons_bag, evalListMap_cons_bag]
    exact outcomes_both_nested_swap _ _ _ _ _ fun a b c => Multiset.cons_swap a b c
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a bag presented as a list, `evalBagMap` coincides with `evalListMap` read as a bag. -/
theorem evalBagMap_ofList {α β : Type} (xs : List α) (f : α → Outcomes β) :
    evalBagMap (xs : Multiset α) f = (evalListMap xs f).map Multiset.ofList := by
  ext r
  constructor
  · rintro ⟨ys, hys, hr⟩
    rw [evalListMap_perm (Multiset.coe_eq_coe.mp hys)] at hr
    exact hr
  · intro hr
    exact ⟨xs, rfl, hr⟩

private theorem evalListFilter_cons_bag {α : Type} (x : α) (xs : List α)
    (p : α → Outcomes (Option Bool)) :
    (evalListFilter (x :: xs) p).map Multiset.ofList =
      Outcomes.both (p x) ((evalListFilter xs p).map Multiset.ofList)
        (fun v b => Outcomes.pure (if v = some true then x ::ₘ b else b)) := by
  simp only [evalListFilter]
  rw [outcomes_map_both, outcomes_both_map_right]
  congr 1; funext v ys
  ext r
  simp only [Outcomes.map, Outcomes.pure, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Except.map]; rfl
    · simp only [hv, ↓reduceIte, Except.map]
  · rintro rfl
    refine ⟨.ok (if v = some true then x :: ys else ys), rfl, ?_⟩
    by_cases hv : v = some true
    · simp only [hv, ↓reduceIte, Except.map]; rfl
    · simp only [hv, ↓reduceIte, Except.map]

private theorem evalListFilter_perm {α : Type} {p : α → Outcomes (Option Bool)} {xs ys : List α}
    (h : xs.Perm ys) :
    (evalListFilter xs p).map Multiset.ofList = (evalListFilter ys p).map Multiset.ofList := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    rw [evalListFilter_cons_bag, evalListFilter_cons_bag, ih]
  | swap x y l =>
    rw [evalListFilter_cons_bag, evalListFilter_cons_bag, evalListFilter_cons_bag,
      evalListFilter_cons_bag]
    exact outcomes_both_nested_swap _ _ _ _ _ fun a b c => by
      by_cases ha : a = some true <;> by_cases hb : b = some true <;>
        simp only [ha, hb, ↓reduceIte, Multiset.cons_swap]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On a bag presented as a list, `evalBagFilter` coincides with `evalListFilter` read as a bag. -/
theorem evalBagFilter_ofList {α : Type} (xs : List α) (p : α → Outcomes (Option Bool)) :
    evalBagFilter (xs : Multiset α) p = (evalListFilter xs p).map Multiset.ofList := by
  ext r
  constructor
  · rintro ⟨ys, hys, hr⟩
    rw [evalListFilter_perm (Multiset.coe_eq_coe.mp hys)] at hr
    exact hr
  · intro hr
    exact ⟨xs, rfl, hr⟩

/-! ## Agreement between `exec` and `eval` -/

private theorem except_bind_mem_outcomes_bind {α β : Type} {x : Except Unit α} {ox : Outcomes α}
    {f : α → Except Unit β} {F : α → Outcomes β}
    (hx : x ∈ ox) (hf : ∀ a, f a ∈ F a) :
    (x >>= f) ∈ Outcomes.bind ox F := by
  cases x with
  | error u =>
    cases u
    exact Or.inl ⟨rfl, hx⟩
  | ok a =>
    exact Or.inr ⟨a, hx, hf a⟩

private theorem except_both_mem_outcomes_both {α β γ : Type}
    {rx : Except Unit α} {ox : Outcomes α} {ry : Except Unit β} {oy : Outcomes β}
    {g : α → β → Except Unit γ} {G : α → β → Outcomes γ}
    (hx : rx ∈ ox) (hy : ry ∈ oy) (hg : ∀ a b, g a b ∈ G a b) :
    (do let a ← rx; let b ← ry; g a b) ∈ Outcomes.both ox oy G := by
  cases rx with
  | error u =>
    cases u
    exact ⟨.error (), hx, ry, hy, rfl⟩
  | ok a =>
    cases ry with
    | error u =>
      cases u
      exact ⟨.ok a, hx, .error (), hy, rfl⟩
    | ok b =>
      exact ⟨.ok a, hx, .ok b, hy, hg a b⟩

private theorem list_mapM_mem_evalListMap {α β : Type} (f : α → Except Unit β)
    (F : α → Outcomes β) (hf : ∀ x, f x ∈ F x) :
    ∀ xs : List α, xs.mapM f ∈ evalListMap xs F
  | [] => rfl
  | x :: xs => by
    have hrec := list_mapM_mem_evalListMap f F hf xs
    rw [List.mapM_cons]
    have hfx := hf x
    cases h1 : f x with
    | error u =>
      cases u; rw [h1] at hfx
      exact ⟨.error (), hfx, xs.mapM f, hrec, rfl⟩
    | ok y =>
      rw [h1] at hfx
      cases h2 : xs.mapM f with
      | error u =>
        cases u; rw [h2] at hrec
        exact ⟨.ok y, hfx, .error (), hrec, rfl⟩
      | ok ys =>
        rw [h2] at hrec
        exact ⟨.ok y, hfx, .ok ys, hrec, rfl⟩

private theorem list_filterMapM_mem_evalListFilter {α : Type} (p : α → Except Unit (Option Bool))
    (P : α → Outcomes (Option Bool)) (hp : ∀ x, p x ∈ P x) :
    ∀ xs : List α,
      xs.filterMapM (fun x => do let v ← p x; pure (if v = some true then some x else none)) ∈
        evalListFilter xs P
  | [] => by
    rw [List.filterMapM_nil]
    rfl
  | x :: xs => by
    have hrec := list_filterMapM_mem_evalListFilter p P hp xs
    have hpx := hp x
    rw [List.filterMapM_cons]
    cases h1 : p x with
    | error u =>
      cases u; rw [h1] at hpx
      exact ⟨.error (), hpx, _, hrec, rfl⟩
    | ok v =>
      rw [h1] at hpx
      cases h2 : xs.filterMapM (fun a => do
          let w ← p a; pure (if w = some true then some a else none)) with
      | error u =>
        cases u; rw [h2] at hrec
        refine ⟨.ok v, hpx, .error (), hrec, ?_⟩
        cases v with
        | none => rfl
        | some b => cases b <;> rfl
      | ok ys =>
        rw [h2] at hrec
        refine ⟨.ok v, hpx, .ok ys, hrec, ?_⟩
        cases v with
        | none => rfl
        | some b => cases b <;> rfl

private theorem product_map_append {a b : Schema D} (ls : List (Row D a)) (rs : List (Row D b)) :
    (((ls : Bag D a).product (rs : Bag D b)).map fun xy => Row.append xy.1 xy.2) =
      ((ls.flatMap fun x => rs.map fun y => Row.append x y) : Bag D (a ++ b)) := by
  have hprod : ((ls : Bag D a).product (rs : Bag D b)) =
      ((ls.flatMap fun x => rs.map fun y => (x, y)) : Multiset (Row D a × Row D b)) := by
    change (ls : Bag D a) ×ˢ (rs : Bag D b) = _
    rw [Multiset.coe_product]
    rfl
  rw [hprod, Multiset.map_coe]
  clear hprod
  congr 1
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map, ih]
    rfl

mutual

/-- Every expression result computed by `execE` is in `evalE`. -/
theorem execE_mem_evalE (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → execE M.env M.db ρ e ∈ evalE M ρ e
  | _, .var _ => rfl
  | _, .lit _ => rfl
  | _, .call f es =>
    except_bind_mem_outcomes_bind (execEs_mem_evalEs M ρ es) (fun _ => rfl)
  | _, .and a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)
  | _, .or a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)
  | _, .not a =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) (fun _ => rfl)
  | _, .ite c a b =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ c) fun x => by
      by_cases hx : truthOf x = some true
      · simp only [hx, ↓reduceIte]; exact execE_mem_evalE M ρ a
      · simp only [hx, ↓reduceIte]; exact execE_mem_evalE M ρ b
  | _, .coalesce a b =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) fun x => by
      cases x with
      | some _ => rfl
      | none => exact execE_mem_evalE M ρ b
  | _, .isNull a =>
    except_bind_mem_outcomes_bind (execE_mem_evalE M ρ a) (fun _ => rfl)
  | _, .eq (t := t) a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b) fun x y => by
      cases x <;> cases y
      · rfl
      · rfl
      · rfl
      · rename_i vx vy
        simp only [Outcomes.ofExcept, Set.mem_singleton_iff]
        cases D.evalEq t vx vy <;> rfl
  | _, .notDistinct a b =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ a) (execE_mem_evalE M ρ b)
      (fun _ _ => rfl)

/-- Every row computed by `execEs` is in `evalEs`. -/
theorem execEs_mem_evalEs (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → execEs M.env M.db ρ es ∈ evalEs M ρ es
  | _, .nil => rfl
  | _, .cons e es =>
    except_both_mem_outcomes_both (execE_mem_evalE M ρ e) (execEs_mem_evalEs M ρ es)
      (fun _ _ => rfl)

/-- Every plan result computed by `exec`, read as a bag, is in `eval` (`SPEC.md` §6.6). -/
theorem exec_mem_eval (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) →
    (exec M.env M.db ρ p).map Multiset.ofList ∈ eval M ρ p
  | _, .scan _ => rfl
  | _, .values rs => execRows_mem_evalRows M ρ rs
  | _, .filter p e => by
    simp only [exec, eval]
    have hp := exec_mem_eval M ρ p
    cases hres : exec M.env M.db ρ p with
    | error u =>
      cases u
      rw [hres] at hp
      exact Or.inl ⟨rfl, hp⟩
    | ok rows =>
      rw [hres] at hp
      simp only [Except.map] at hp
      refine Or.inr ⟨(rows : Bag D _), hp, ?_⟩
      refine ⟨rows, rfl, ?_⟩
      refine ⟨_, list_filterMapM_mem_evalListFilter
        (fun r => (execE M.env M.db (.row r ρ) e).map truthOf)
        (fun r => (evalE M (.row r ρ) e).map truthOf)
        (fun r => ⟨execE M.env M.db (.row r ρ) e, execE_mem_evalE M (.row r ρ) e, rfl⟩)
        rows, ?_⟩
      congr 1
      apply congrArg (rows.filterMapM ·)
      funext r
      cases execE M.env M.db (.row r ρ) e <;> rfl
  | _, .project p es => by
    simp only [exec, eval]
    have hp := exec_mem_eval M ρ p
    cases hres : exec M.env M.db ρ p with
    | error u =>
      cases u
      rw [hres] at hp
      exact Or.inl ⟨rfl, hp⟩
    | ok rows =>
      rw [hres] at hp
      simp only [Except.map] at hp
      refine Or.inr ⟨(rows : Bag D _), hp, ?_⟩
      refine ⟨rows, rfl, ?_⟩
      exact ⟨_, list_mapM_mem_evalListMap
        (fun r => execEs M.env M.db (.row r ρ) es)
        (fun r => evalEs M (.row r ρ) es)
        (fun r => execEs_mem_evalEs M (.row r ρ) es)
        rows, rfl⟩
  | _, .distinct p => by
    simp only [exec, eval]
    have hp := exec_mem_eval M ρ p
    cases hres : exec M.env M.db ρ p with
    | error u =>
      cases u
      rw [hres] at hp
      exact Or.inl ⟨rfl, hp⟩
    | ok rows =>
      rw [hres] at hp
      simp only [Except.map] at hp
      exact Or.inr ⟨(rows : Bag D _), hp, (dedupKey rows : Bag D _), dedupKey_isDistinctRep rows,
        rfl⟩
  | _, .join .inner l r c => by
    simp only [exec, eval]
    have hl := exec_mem_eval M ρ l
    have hr := exec_mem_eval M ρ r
    cases hrl : exec M.env M.db ρ l with
    | error u =>
      cases u
      rw [hrl] at hl
      exact ⟨.error (), hl, _, hr, rfl⟩
    | ok ls =>
      rw [hrl] at hl
      simp only [Except.map] at hl
      cases hrr : exec M.env M.db ρ r with
      | error u =>
        cases u
        rw [hrr] at hr
        exact ⟨.ok (ls : Bag D _), hl, .error (), hr, rfl⟩
      | ok rs =>
        rw [hrr] at hr
        simp only [Except.map] at hr
        refine ⟨.ok (ls : Bag D _), hl, .ok (rs : Bag D _), hr, ?_⟩
        change _ ∈ evalBagFilter (((Multiset.ofList ls).product (Multiset.ofList rs)).map
            fun xy => Row.append xy.1 xy.2) _
        rw [product_map_append ls rs]
        refine ⟨ls.flatMap fun x => rs.map fun y => Row.append x y, rfl, ?_⟩
        refine ⟨_, list_filterMapM_mem_evalListFilter
          (fun xy => (execE M.env M.db (.row xy ρ) c).map truthOf)
          (fun xy => (evalE M (.row xy ρ) c).map truthOf)
          (fun xy => ⟨execE M.env M.db (.row xy ρ) c, execE_mem_evalE M (.row xy ρ) c, rfl⟩)
          (ls.flatMap fun x => rs.map fun y => Row.append x y), ?_⟩
        congr 1
        apply congrArg (List.filterMapM · _)
        funext xy
        cases execE M.env M.db (.row xy ρ) c <;> rfl
  | _, .setOp .union all l r => by
    simp only [exec, eval]
    have hl := exec_mem_eval M ρ l
    have hr := exec_mem_eval M ρ r
    cases hrl : exec M.env M.db ρ l with
    | error u =>
      cases u
      rw [hrl] at hl
      exact ⟨.error (), hl, _, hr, rfl⟩
    | ok ls =>
      rw [hrl] at hl
      simp only [Except.map] at hl
      cases hrr : exec M.env M.db ρ r with
      | error u =>
        cases u
        rw [hrr] at hr
        exact ⟨.ok (ls : Bag D _), hl, .error (), hr, rfl⟩
      | ok rs =>
        rw [hrr] at hr
        simp only [Except.map] at hr
        refine ⟨.ok (ls : Bag D _), hl, .ok (rs : Bag D _), hr, ?_⟩
        cases all with
        | true =>
          change Except.ok (Multiset.ofList (ls ++ rs)) ∈
            Outcomes.pure (Multiset.ofList ls + Multiset.ofList rs)
          rw [Outcomes.pure, Set.mem_singleton_iff, Multiset.coe_add]
        | false =>
          change Except.ok (Multiset.ofList (dedupKey (ls ++ rs))) ∈
            distinctOutcomes (Multiset.ofList ls + Multiset.ofList rs)
          refine ⟨Multiset.ofList (dedupKey (ls ++ rs)), ?_, rfl⟩
          rw [Multiset.coe_add]
          exact dedupKey_isDistinctRep (ls ++ rs)

/-- Every `VALUES` row bag computed by `execRows`, read as a bag, is in `evalRows`. -/
theorem execRows_mem_evalRows (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) →
    (execRows M.env M.db ρ rs).map Multiset.ofList ∈ evalRows M ρ rs
  | _, .nil => rfl
  | _, .cons es rs => by
    simp only [execRows, evalRows]
    have he := execEs_mem_evalEs M ρ es
    have hrs := execRows_mem_evalRows M ρ rs
    cases hre : execEs M.env M.db ρ es with
    | error u =>
      cases u
      rw [hre] at he
      exact ⟨.error (), he, _, hrs, rfl⟩
    | ok r =>
      rw [hre] at he
      cases hrrs : execRows M.env M.db ρ rs with
      | error u =>
        cases u
        rw [hrrs] at hrs
        exact ⟨.ok r, he, .error (), hrs, rfl⟩
      | ok rows =>
        rw [hrrs] at hrs
        simp only [Except.map] at hrs
        refine ⟨.ok r, he, .ok (rows : Bag D _), hrs, ?_⟩
        show Except.ok (Multiset.ofList (r :: rows)) ∈ Outcomes.pure (r ::ₘ Multiset.ofList rows)
        rfl

end

/-! ## Totality of `evalE`, `evalEs`, `eval`, `evalRows` -/

/-- `evalE` is total: it always has at least one outcome (`SPEC.md` §6.1). -/
theorem evalE_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {t : D.Ty}
    (e : Expr D Γ t) : (evalE M ρ e).Nonempty :=
  ⟨execE M.env M.db ρ e, execE_mem_evalE M ρ e⟩

/-- `evalEs` is total: it always has at least one outcome. -/
theorem evalEs_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {ts : Schema D}
    (es : Exprs D Γ ts) : (evalEs M ρ es).Nonempty :=
  ⟨execEs M.env M.db ρ es, execEs_mem_evalEs M ρ es⟩

/-- `eval` is total: it always has at least one outcome (`SPEC.md` §6.1). -/
theorem eval_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D}
    (p : Plan D Γ s) : (eval M ρ p).Nonempty :=
  ⟨(exec M.env M.db ρ p).map Multiset.ofList, exec_mem_eval M ρ p⟩

/-- `evalRows` is total: it always has at least one outcome. -/
theorem evalRows_nonempty (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) {s : Schema D}
    (rs : Rows D Γ s) : (evalRows M ρ rs).Nonempty :=
  ⟨(execRows M.env M.db ρ rs).map Multiset.ofList, execRows_mem_evalRows M ρ rs⟩

/-! ## Query ordering, agreement and totality -/

section QueryOrder

variable [LawfulDialect D]

/-- `SortKey.cmpVal` is oriented: swapping arguments swaps the ordering. -/
theorem SortKey.cmpVal_swap {s : Schema D} (k : SortKey s)
    (x y : Option (D.Val k.ty)) : (k.cmpVal x y).swap = k.cmpVal y x := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some _ => simp only [SortKey.cmpVal]; cases k.nullsFirst <;> rfl
  | some _ =>
    cases y with
    | none => simp only [SortKey.cmpVal]; cases k.nullsFirst <;> rfl
    | some _ =>
      simp only [SortKey.cmpVal]
      cases k.desc with
      | false => exact LawfulDialect.cmp_swap k.ty _ _
      | true => exact LawfulDialect.cmp_swap k.ty _ _

/-- `SortKey.cmpVal` is transitive on `≤ := (· ≠ .gt)`. -/
theorem SortKey.cmpVal_le_trans {s : Schema D} (k : SortKey s)
    (x y z : Option (D.Val k.ty)) (hxy : k.cmpVal x y ≠ .gt) (hyz : k.cmpVal y z ≠ .gt) :
    k.cmpVal x z ≠ .gt := by
  cases x with
  | none =>
    cases y with
    | none => exact hyz
    | some _ =>
      cases z with
      | none => intro h; cases h
      | some _ => exact hxy
  | some x =>
    cases y with
    | none =>
      cases z with
      | none => exact hxy
      | some _ =>
        simp only [SortKey.cmpVal] at hxy hyz
        cases hnf : k.nullsFirst <;> simp only [hnf, ↓reduceIte] at hxy hyz
        · exact absurd rfl hyz
        · exact absurd rfl hxy
    | some y =>
      cases z with
      | none => exact hyz
      | some z =>
        simp only [SortKey.cmpVal] at hxy hyz ⊢
        cases hd : k.desc <;> simp only [hd, ↓reduceIte] at hxy hyz ⊢
        · exact LawfulDialect.cmp_le_trans k.ty x y z hxy hyz
        · exact LawfulDialect.cmp_le_trans k.ty z y x hyz hxy

/-- Lexicographic composition (`Ordering.then`) of two oriented, `≤`-transitive
comparators is `≤`-transitive. -/
private theorem then_le_trans {α : Type} {c₁ c₂ : α → α → Ordering}
    (hswap₁ : ∀ x y, (c₁ x y).swap = c₁ y x)
    (htrans₁ : ∀ x y z, c₁ x y ≠ .gt → c₁ y z ≠ .gt → c₁ x z ≠ .gt)
    (htrans₂ : ∀ x y z, c₂ x y ≠ .gt → c₂ y z ≠ .gt → c₂ x z ≠ .gt)
    {x y z : α}
    (hxy : (c₁ x y).then (c₂ x y) ≠ .gt) (hyz : (c₁ y z).then (c₂ y z) ≠ .gt) :
    (c₁ x z).then (c₂ x z) ≠ .gt := by
  have h1le : c₁ x y ≠ .gt := fun h => hxy (by rw [h]; rfl)
  have h2le : c₁ y z ≠ .gt := fun h => hyz (by rw [h]; rfl)
  have h3le : c₁ x z ≠ .gt := htrans₁ x y z h1le h2le
  cases h1 : c₁ x y <;> cases h2 : c₁ y z
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hzy : c₁ z y = .gt := by rw [← hswap₁, h2]; rfl
      exact absurd hzy (htrans₁ z x y (by rw [hzx]; decide) h1le)
    · exact absurd h3 h3le
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hyx : c₁ y x = .gt := by rw [← hswap₁, h1]; rfl
      exact absurd hyx (htrans₁ y z x h2le (by rw [hzx]; decide))
    · exact absurd h3 h3le
  · exact absurd h2 h2le
  · cases h3 : c₁ x z
    · intro h; cases h
    · have hzx : c₁ z x = .eq := by rw [← hswap₁, h3]; rfl
      have hzy : c₁ z y = .gt := by rw [← hswap₁, h2]; rfl
      exact absurd hzy (htrans₁ z x y (by rw [hzx]; decide) h1le)
    · exact absurd h3 h3le
  · cases h3 : c₁ x z
    · intro h; cases h
    · rw [h1] at hxy; rw [h2] at hyz
      exact htrans₂ x y z hxy hyz
    · exact absurd h3 h3le
  · exact absurd h2 h2le
  · exact absurd h1 h1le
  · exact absurd h1 h1le
  · exact absurd h1 h1le

/-- `cmpRows` is oriented: swapping arguments swaps the ordering. -/
theorem cmpRows_swap {s : Schema D} : ∀ (keys : List (SortKey s)) (x y : Row D s),
    (cmpRows keys x y).swap = cmpRows keys y x
  | [], _, _ => rfl
  | k :: ks, x, y => by
    simp only [cmpRows, Ordering.swap_then, SortKey.cmpVal_swap, cmpRows_swap ks]

/-- `cmpRows` is transitive on `≤ := (· ≠ .gt)`. -/
theorem cmpRows_le_trans {s : Schema D} : ∀ (keys : List (SortKey s)) (x y z : Row D s),
    cmpRows keys x y ≠ .gt → cmpRows keys y z ≠ .gt → cmpRows keys x z ≠ .gt
  | [], _, _, _, _, _ => by intro h; cases h
  | k :: ks, _, _, _, hxy, hyz => by
    simp only [cmpRows] at hxy hyz ⊢
    exact then_le_trans
      (fun a b => k.cmpVal_swap (a.get k.col) (b.get k.col))
      (fun a b c => k.cmpVal_le_trans (a.get k.col) (b.get k.col) (c.get k.col))
      (cmpRows_le_trans ks)
      hxy hyz

/-- `cmpRows` is total on `≤ := (· ≠ .gt)`. -/
theorem cmpRows_le_total {s : Schema D} (keys : List (SortKey s)) (x y : Row D s) :
    ((cmpRows keys x y != .gt) || (cmpRows keys y x != .gt)) = true := by
  have hswap := cmpRows_swap keys x y
  cases h : cmpRows keys x y with
  | lt => rfl
  | eq => rfl
  | gt =>
    rw [h] at hswap
    rw [← hswap]
    rfl

/-- Every query result computed by `execQ` is in `evalQ` (`SPEC.md` §6.6). -/
theorem execQ_mem_evalQ (M : Model D) {out : Schema D} (q : Query D out) :
    execQ M.env M.db q ∈ evalQ M q := by
  simp only [execQ, evalQ]
  have hp := exec_mem_eval M .nil q.plan
  cases hres : exec M.env M.db .nil q.plan with
  | error u =>
    cases u
    rw [hres] at hp
    exact Or.inl ⟨rfl, hp⟩
  | ok rows =>
    rw [hres] at hp
    simp only [Except.map] at hp
    refine Or.inr ⟨(rows : Bag D q.full), hp, ?_⟩
    let le : Row D q.full → Row D q.full → Bool := fun x y => cmpRows q.order x y != .gt
    refine ⟨rows.mergeSort le, ?_, ?_, rfl⟩
    · exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm rows le)
    · have hpw : (rows.mergeSort le).Pairwise (fun x y => le x y = true) :=
        List.pairwise_mergeSort
          (le := le)
          (fun a b c hab hbc => by
            simp only [le, bne_iff_ne, ne_eq] at hab hbc ⊢
            exact cmpRows_le_trans q.order a b c hab hbc)
          (fun a b => cmpRows_le_total q.order a b)
          rows
      exact hpw.imp fun h => by
        simp only [le, bne_iff_ne, ne_eq] at h
        exact h

/-- `evalQ` is total for any lawful dialect: it always has at least one outcome. -/
theorem evalQ_nonempty (M : Model D) {out : Schema D} (q : Query D out) :
    (evalQ M q).Nonempty :=
  ⟨execQ M.env M.db q, execQ_mem_evalQ M q⟩

end QueryOrder

end Sqlemma
