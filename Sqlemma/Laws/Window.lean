module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.KeysSound
public import Sqlemma.Analyses.UniqueSound
public import Sqlemma.Core.Bag
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.JoinRows
public import Sqlemma.Laws.Eval
public import Sqlemma.Laws.Subst
public import Sqlemma.Rewrite.Window

/-!
# Rewrite laws for `Plan.window`

Semantic laws and soundness proofs for the `window` rules of
`Rewrite/Window.lean` (`SPEC.md` §12 M6.2):

* `window_nil` (`Equiv`): `ω[](p) ≈ π[id](p)` (and `windowNil_sound` for
  `ω[](p) → p`).
* `window_empty` (`Equiv`): `ω[calls](∅) ≈ ∅`.
* `project_drop_window` (`RefinesRemoveErr`) and `project_drop_window_equiv`
  (`Equiv` given `calls.ErrorFree`): dropping a window below a projection that
  reads only input columns.
* `filter_push_window` (`RefinesRemoveErr`) and `filter_push_window_equiv`
  (`Equiv` given `calls.ErrorFree`): pushing a key-respecting, deterministic
  filter on common `PARTITION BY` columns below a window node.
-/

@[expose] public section

namespace Sqlemma

open scoped Classical

variable {D : Dialect}

/-! ## Column selection and `PRen` helpers -/

private theorem cols_get_map {s s' : Schema D} (f : {t : D.Ty} → Col s t → Col s' t) :
    {ts : Schema D} → (cs : Cols s ts) → {t : D.Ty} → (i : Col ts t) →
    (cs.map f).get i = f (cs.get i)
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ cs, _, .there i => cols_get_map f cs i

private theorem cols_filterPred_spec :
    (s : Schema D) → (pred : {t : D.Ty} → Col s t → Bool) →
    ∀ {t : D.Ty} (i : Col (Cols.filterPred s pred).1 t),
      pred ((Cols.filterPred s pred).2.get i) = true
  | [], _ => fun i => nomatch i
  | u :: ts, pred => by
    let tail := Cols.filterPred ts fun c => pred (.there c)
    have haux : ∀ (b : Bool), pred .here = b →
        ∀ (res : Σ pks : Schema D, Cols (u :: ts) pks),
          res = (if b = true then ⟨u :: tail.1, .cons .here (tail.2.map Col.there)⟩
                 else ⟨tail.1, tail.2.map Col.there⟩) →
          ∀ {t : D.Ty} (i : Col res.1 t), pred (res.2.get i) = true := by
      intro b hb res hres
      cases b with
      | true =>
        simp only [↓reduceIte] at hres
        subst hres
        intro _ i
        cases i with
        | here => exact hb
        | there j =>
          simp only [Cols.get, cols_get_map]
          exact cols_filterPred_spec ts (fun c => pred (.there c)) j
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        subst hres
        intro _ i
        simp only [cols_get_map]
        exact cols_filterPred_spec ts (fun c => pred (.there c)) i
    exact haux (pred .here) rfl (Cols.filterPred (u :: ts) pred) rfl

private theorem cols_get_of_findCol {s : Schema D} :
    {pks : Schema D} → (cs : Cols s pks) → {t : D.Ty} → (c : Col s t) → {i : Col pks t} →
    cs.findCol c = some i → cs.get i = c
  | [], .nil, _, _, _, h => by cases h
  | _ :: _, .cons d ds, _, c, _, h => by
    simp only [Cols.findCol] at h
    split at h
    · rename_i hsame
      have htu := Col.ty_eq_of_sameAs d c hsame
      subst htu
      simp only [Option.some.injEq] at h
      subst h
      exact Col.eq_of_sameAs d c hsame
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact cols_get_of_findCol ds c hj

private theorem row_key_eq_of_cols_contains {s : Schema D} {r₁ r₂ : Row D s} :
    {ts : Schema D} → (cols : Cols s ts) →
    Row.key (r₁.select cols) = Row.key (r₂.select cols) →
    ∀ {t : D.Ty} (c : Col s t), cols.contains c = true →
      (r₁.get c).map (D.gkey t) = (r₂.get c).map (D.gkey t)
  | [], .nil, _, _, _, hc => by cases hc
  | _ :: _, .cons d ds, hkey, _, c, hc => by
    simp only [Row.select, Row.key, HList.cons.injEq] at hkey
    simp only [Cols.contains, Bool.or_eq_true] at hc
    rcases hc with hsame | hds
    · have htu := Col.ty_eq_of_sameAs d c hsame
      subst htu
      have hdc := Col.eq_of_sameAs d c hsame
      subst hdc
      exact hkey.1
    · exact row_key_eq_of_cols_contains ds hkey.2 c hds

private theorem row_key_select_of_subset {s ts : Schema D} {r₁ r₂ : Row D s}
    (cols : Cols s ts) (hkey : Row.key (r₁.select cols) = Row.key (r₂.select cols)) :
    {pks : Schema D} → (pcols : Cols s pks) →
    (∀ {t : D.Ty} (i : Col pks t), cols.contains (pcols.get i) = true) →
    Row.key (r₁.select pcols) = Row.key (r₂.select pcols)
  | [], .nil, _ => rfl
  | _ :: _, .cons c cs, hsub => by
    simp only [Row.select, Row.key, HList.cons.injEq]
    exact ⟨row_key_eq_of_cols_contains cols hkey c (hsub .here),
      row_key_select_of_subset cols hkey cs fun i => hsub (.there i)⟩

/-! ## `enumRows`, `attachWinCol`, and `evalWinCalls` helpers -/

private theorem enumRowsAux_map_snd {α : Type} (i : Nat) :
    ∀ xs : List α, (enumRowsAux i xs).map Prod.snd = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (enumRowsAux_map_snd (i + 1) xs)

private theorem enumRows_map_snd {α : Type} (xs : List α) :
    (enumRows xs).map Prod.snd = xs :=
  enumRowsAux_map_snd 0 xs

private theorem enumRows_length {α : Type} (xs : List α) :
    (enumRows xs).length = xs.length := by
  rw [← List.length_map (f := Prod.snd), enumRows_map_snd]

private theorem enumRowsAux_fst_ge {α : Type} :
    ∀ (i : Nat) (xs : List α) (p : Nat × α), p ∈ enumRowsAux i xs → i ≤ p.1
  | _, [], _, h => nomatch h
  | i, _ :: xs, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_refl i
    · exact Nat.le_of_succ_le (enumRowsAux_fst_ge (i + 1) xs p h')

private theorem enumRowsAux_map_fst_nodup {α : Type} :
    ∀ (i : Nat) (xs : List α), ((enumRowsAux i xs).map Prod.fst).Nodup
  | _, [] => List.nodup_nil
  | i, _ :: xs => by
    simp only [enumRowsAux, List.map_cons, List.nodup_cons]
    refine ⟨?_, enumRowsAux_map_fst_nodup (i + 1) xs⟩
    intro hmem
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
    have hge := enumRowsAux_fst_ge (i + 1) xs p hp
    omega

private theorem enumRows_map_fst_nodup {α : Type} (xs : List α) :
    ((enumRows xs).map Prod.fst).Nodup :=
  enumRowsAux_map_fst_nodup 0 xs

private theorem evalWinPart_nonempty [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    (evalWinPart env call part).Nonempty := by
  let le : Nat × Row D s → Nat × Row D s → Bool :=
    fun a b => cmpRows call.orderBy a.2 b.2 != .gt
  refine ⟨Outcome.ofExcept (evalWinPartition env call (part.mergeSort le)), part.mergeSort le, ?_, ?_, rfl⟩
  · exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm part le)
  · have hpw : (part.mergeSort le).Pairwise (fun a b => le a b = true) :=
      List.pairwise_mergeSort (le := le)
        (fun a b d hab hbd => by
          simp only [le, bne_iff_ne, ne_eq] at hab hbd ⊢
          exact cmpRows_le_trans call.orderBy a.2 b.2 d.2 hab hbd)
        (fun a b => cmpRows_le_total call.orderBy a.2 b.2)
        part
    exact hpw.imp fun h => by
      simp only [le, bne_iff_ne, ne_eq] at h
      exact h

private theorem diverge_not_mem_evalWinPart (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    .diverge ∉ evalWinPart env call part := by
  rintro ⟨sorted, _, _, h⟩
  cases h1 : evalWinPartition env call sorted <;>
    simp only [Outcome.ofExcept, h1, reduceCtorEq] at h

private theorem diverge_not_mem_evalWinCall (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) :
    .diverge ∉ evalWinCall env call indexed :=
  Outcomes.diverge_not_mem_map
    (diverge_not_mem_evalListMap (fun _ => diverge_not_mem_evalWinPart env call _) _)

private theorem diverge_not_mem_evalWinCalls (env : D.Env) {s : Schema D}
    (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) → .diverge ∉ evalWinCalls env indexed calls
  | _, .nil => Outcomes.diverge_not_mem_pure _
  | _, .cons c cs =>
    Outcomes.diverge_not_mem_both (diverge_not_mem_evalWinCall env c indexed)
      (diverge_not_mem_evalWinCalls env indexed cs) (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

private theorem evalWinCall_nonempty [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) :
    (evalWinCall env call indexed).Nonempty := by
  obtain ⟨r, hr⟩ := evalListMap_nonempty (fun k => evalWinPart_nonempty env call _)
    ((indexed.map fun (_, r) => Row.key (r.select call.partitionBy)).eraseDups)
  exact ⟨r.map fun parts => attachWinCol indexed parts.flatten, r, hr, rfl⟩

private theorem evalWinCalls_nonempty [LawfulDialect D] (env : D.Env) {s : Schema D}
    (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) → (evalWinCalls env indexed calls).Nonempty
  | _, .nil => ⟨.ok _, rfl⟩
  | _, .cons c cs =>
    Outcomes.both_nonempty (evalWinCall_nonempty env c indexed)
      (evalWinCalls_nonempty env indexed cs) (fun _ _ => ⟨_, rfl⟩)

private theorem length_of_ok_mem_evalWinCall {env : D.Env} {s : Schema D} {ret : D.Ty}
    {call : WinCall D s ret} {indexed : List (Nat × Row D s)} {col : List (Option (D.Val ret))}
    (h : .ok col ∈ evalWinCall env call indexed) :
    col.length = indexed.length := by
  obtain ⟨parts, _, rfl⟩ := Outcomes.ok_mem_map.mp h
  simp only [attachWinCol, List.length_map]

private theorem length_of_ok_mem_evalWinCalls {env : D.Env} {s : Schema D}
    {indexed : List (Nat × Row D s)} :
    {ws : Schema D} → {calls : WinCalls D s ws} → {wrows : List (Row D ws)} →
    .ok wrows ∈ evalWinCalls env indexed calls → wrows.length = indexed.length
  | _, .nil, _, h => by
    cases Outcomes.ok_mem_pure.mp h
    simp only [List.length_map]
  | _, .cons c cs, _, h => by
    obtain ⟨col, rest, hcol, hrest, heq⟩ := Outcomes.ok_mem_both.mp h
    cases Outcomes.ok_mem_pure.mp heq
    simp only [List.length_zipWith, length_of_ok_mem_evalWinCall hcol,
      length_of_ok_mem_evalWinCalls hrest, Nat.min_self]

private theorem zipWith_append_map_fst {a b : Schema D} :
    ∀ (xs : List (Row D a)) (ys : List (Row D b)),
      xs.length = ys.length →
      (List.zipWith Row.append xs ys).map (fun r => (Row.split r).1) = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, Row.split_append]
    exact congrArg (x :: ·) (zipWith_append_map_fst xs ys (Nat.succ.inj h))

private theorem zipWith_append_nil {s : Schema D} :
    ∀ (i : Nat) (xs : List (Row D s)),
      List.zipWith Row.append xs ((enumRowsAux i xs).map fun _ => .nil) =
        xs.map fun r => Row.append r .nil
  | _, [] => rfl
  | i, x :: xs => by
    simp only [enumRowsAux, List.map_cons, List.zipWith_cons_cons]
    exact congrArg (Row.append x .nil :: ·) (zipWith_append_nil (i + 1) xs)

/-! ## `window_nil` -/

private theorem row_append_nil_eq_cast :
    {s : Schema D} → (r : Row D s) → Row.append r .nil = (List.append_nil s).symm ▸ r
  | [], .nil => rfl
  | t :: ts, .cons x xs => by
    have ih := row_append_nil_eq_cast xs
    have hcons : ∀ {s₁ s₂ : Schema D} (h : s₁ = s₂) (v : Option (D.Val t)) (r : Row D s₁),
        (congrArg (t :: ·) h ▸ HList.cons v r : Row D (t :: s₂)) = HList.cons v (h ▸ r) := by
      intro s₁ s₂ h v r; subst h; rfl
    change HList.cons x (Row.append xs .nil) = _
    rw [ih, ← hcons (List.append_nil ts).symm x xs]

private theorem eval_cast {Γ : Ctx D} {s₁ s₂ : Schema D} (h : s₁ = s₂)
    (M : Model D) (ρ : Valuation D Γ) (p : Plan D Γ s₁) :
    eval M ρ (h ▸ p) = h ▸ eval M ρ p := by
  subst h; rfl

private theorem eval_window_nil_eq {M : Model D} {Γ : Ctx D} {s : Schema D}
    (ρ : Valuation D Γ) (p : Plan D Γ s) :
    eval M ρ (.window p .nil) =
      (eval M ρ p).bind fun b => Outcomes.pure (b.map fun r => Row.append r .nil) := by
  simp only [eval, evalWinCalls]
  congr 1; funext b
  have hfun : (fun xs : List (Row D s) =>
      (Outcomes.pure ((enumRows xs).map fun _ => .nil)).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ []))) =
      fun xs : List (Row D s) => Outcomes.pure ((xs : Bag D s).map fun r => Row.append r .nil) := by
    funext xs
    simp only [Outcomes.map_pure, enumRows, zipWith_append_nil, Multiset.map_coe]
  rw [hfun]
  exact overLists_eq b (fun b : Bag D s => Outcomes.pure (b.map fun r => Row.append r .nil))

/-- A window node with no window calls is equivalent to the identity projection
of its input. -/
theorem window_nil (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Equiv C (.window p .nil) (.project p (Cols.id s).toExprsNil) := by
  intro M _ ρ
  change eval M ρ (.project p (Cols.id s).toExprsNil) = eval M ρ (.window p .nil)
  rw [eval_window_nil_eq]
  simp only [eval]
  congr 1; funext b
  have hfun : (fun r : Row D s => evalEs M (.row r ρ) (Cols.id s).toExprsNil) =
      fun r => Outcomes.pure (Row.append r .nil) := by
    funext r
    rw [evalEs_toExprsNil, Row.select_id]
  rw [hfun, evalBagMap_pure]

/-- `windowNil` is sound. -/
theorem windowNil_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : windowNil p = some (q, g)) : Rel g C p q := by
  cases p with
  | window p₀ calls =>
    cases calls with
    | nil =>
      simp only [windowNil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro M _ ρ
      change eval M ρ ((List.append_nil _).symm ▸ p₀) = eval M ρ (.window p₀ .nil)
      rw [eval_window_nil_eq, eval_cast]
      have hmap : ∀ {s₁ s₂ : Schema D} (hs : s₁ = s₂) (o : Outcomes (Bag D s₁)),
          (hs ▸ o : Outcomes (Bag D s₂)) =
            o.bind fun b => Outcomes.pure (b.map fun r => hs ▸ r) := by
        intro s₁ s₂ hs o
        subst hs
        simp only [Multiset.map_id', Outcomes.bind_pure_self]
      rw [hmap (List.append_nil _).symm (eval M ρ p₀)]
      congr 1; funext b; congr 1
      exact Multiset.map_congr rfl fun r _ => (row_append_nil_eq_cast r).symm
    | cons _ _ => cases h
  | _ => cases h

/-! ## `window_empty` -/

private theorem evalWinCalls_nil_rows (env : D.Env) {s : Schema D} :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    evalWinCalls env [] calls = Outcomes.pure []
  | _, .nil => rfl
  | _, .cons c cs => by
    have hc : evalWinCall env c [] = Outcomes.pure [] := by
      simp only [evalWinCall, List.map_nil, List.eraseDups_nil, evalListMap, Outcomes.map_pure,
        attachWinCol]
    simp only [evalWinCalls, hc, evalWinCalls_nil_rows env cs, Outcomes.both_pure_right,
      Outcomes.bind_pure, List.zipWith_nil_left]

/-- A window node over an empty `VALUES` plan is equivalent to an empty
`VALUES` plan, regardless of the window calls. -/
theorem window_empty (C : List (Constraint D)) {Γ : Ctx D} {s ws : Schema D}
    (calls : WinCalls D s ws) :
    Equiv (Γ := Γ) C (.window (.values .nil) calls) (.values .nil) := by
  intro M _ ρ
  change eval M ρ (.values .nil) = eval M ρ (.window (.values .nil) calls)
  simp only [eval, evalRows, Outcomes.bind_pure]
  ext o
  simp only [overLists, Set.mem_ofPred_eq, Outcomes.pure, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    refine ⟨[], rfl, ?_⟩
    simp only [enumRows, enumRowsAux, evalWinCalls_nil_rows, Outcomes.map_pure,
      List.zipWith_nil_left]
    rfl
  · rintro ⟨xs, hxs, ho⟩
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a as =>
        have : a ∈ (0 : Bag D s) := hxs ▸ Multiset.mem_coe.mpr List.mem_cons_self
        exact absurd this (Multiset.notMem_zero a)
    subst hnil
    simp only [enumRows, enumRowsAux, evalWinCalls_nil_rows, Outcomes.map_pure,
      List.zipWith_nil_left] at ho
    exact Set.mem_singleton_iff.mp ho

/-- `windowEmpty` is sound (`window_empty`). -/
theorem windowEmpty_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} {g : Guarantee} (h : windowEmpty p = some (q, g)) : Rel g C p q := by
  cases p with
  | window p₀ calls =>
    cases p₀ with
    | values rs =>
      cases rs with
      | nil =>
        simp only [windowEmpty, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact window_empty C calls
      | cons _ _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## `project_drop_window` -/

private theorem evalEs_rename_inl (M : Model D) {Γ : Ctx D} {s ws s' : Schema D}
    (ρ : Valuation D Γ) (es : Exprs D (.row s :: Γ) s') (row : Row D (s ++ ws)) :
    evalEs M (.row row ρ) (es.rename (Ren.mapHead (Col.inl (a := s) (b := ws)))) =
      evalEs M (.row (Row.split row).1 ρ) es := by
  refine evalEs_rename M ?_ es
  exact {
    var := fun v => by
      cases v with
      | here c =>
        simp only [Ren.mapHead, Valuation.lookup]
        conv_lhs => rw [← Row.append_split row]
        exact Row.get_append_inl (Row.split row).1 (Row.split row).2 c
      | there _ => rfl
    rel := fun v => by cases v; rfl
  }

/-- Shared proof for `project_drop_window` and `project_drop_window_equiv`. -/
private theorem project_drop_window_rel [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ws s' : Schema D} {g : Guarantee} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (es : Exprs D (.row s :: Γ) s')
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ calls.ErrorFree)) :
    Rel g C (.project (.window p calls) (es.rename (Ren.mapHead Col.inl))) (.project p es) := by
  intro M _ ρ
  simp only [eval, Outcomes.bind_assoc]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  have hbag : ∀ (xs : List (Row D s)) (wrows : List (Row D ws)),
      (xs : Bag D s) = b → wrows.length = xs.length →
      evalBagMap (List.zipWith Row.append xs wrows : Bag D (s ++ ws))
        (fun row => evalEs M (.row row ρ) (es.rename (Ren.mapHead Col.inl))) =
      evalBagMap b (fun r => evalEs M (.row r ρ) es) := by
    intro xs wrows hxs hlen
    have hf : (fun row : Row D (s ++ ws) =>
        evalEs M (.row row ρ) (es.rename (Ren.mapHead Col.inl))) =
        fun row => evalEs M (.row (Row.split row).1 ρ) es :=
      funext (evalEs_rename_inl M ρ es)
    rw [hf, ← evalBagMap_map _ (fun row : Row D (s ++ ws) => (Row.split row).1)
      (fun r => evalEs M (.row r ρ) es),
      Multiset.map_coe, zipWith_append_map_fst xs wrows hlen.symm, hxs]
  have hbind : ∀ xs : List (Row D s), (xs : Bag D s) = b →
      ((evalWinCalls M.env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind
          (fun b' => evalBagMap b' fun row =>
            evalEs M (.row row ρ) (es.rename (Ren.mapHead Col.inl))) =
      (evalWinCalls M.env (enumRows xs) calls).bind fun _ =>
        evalBagMap b (fun r => evalEs M (.row r ρ) es) := by
    intro xs hxs
    rw [Outcomes.bind_map]
    ext o
    simp only [Outcomes.bind, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨wrows, hwrows, ho⟩)
      · exact Or.inl ⟨rfl, herr⟩
      · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
      · have hlen := length_of_ok_mem_evalWinCalls hwrows
        rw [enumRows_length] at hlen
        rw [hbag xs wrows hxs hlen] at ho
        exact Or.inr (Or.inr ⟨wrows, hwrows, ho⟩)
    · rintro (⟨rfl, herr⟩ | ⟨rfl, hdiv⟩ | ⟨wrows, hwrows, ho⟩)
      · exact Or.inl ⟨rfl, herr⟩
      · exact Or.inr (Or.inl ⟨rfl, hdiv⟩)
      · have hlen := length_of_ok_mem_evalWinCalls hwrows
        rw [enumRows_length] at hlen
        refine Or.inr (Or.inr ⟨wrows, hwrows, ?_⟩)
        rw [hbag xs wrows hxs hlen]
        exact ho
  have hlhs : (overLists b fun xs =>
      (evalWinCalls M.env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind
      (fun b' => evalBagMap b' fun row =>
        evalEs M (.row row ρ) (es.rename (Ren.mapHead Col.inl))) =
      (overLists b fun xs => evalWinCalls M.env (enumRows xs) calls).bind fun _ =>
        evalBagMap b (fun r => evalEs M (.row r ρ) es) := by
    rw [bind_overLists, bind_overLists]
    ext o
    simp only [overLists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨xs, hxs, ho⟩ => ⟨xs, hxs, hbind xs hxs ▸ ho⟩,
      fun ⟨xs, hxs, ho⟩ => ⟨xs, hxs, (hbind xs hxs).symm ▸ ho⟩⟩
  rw [hlhs]
  have hne : (overLists b fun xs => evalWinCalls M.env (enumRows xs) calls).Nonempty := by
    obtain ⟨r, hr⟩ := evalWinCalls_nonempty M.env (enumRows b.toList) calls
    exact ⟨r, b.toList, Multiset.coe_toList b, hr⟩
  have hnd : .diverge ∉ overLists b fun xs => evalWinCalls M.env (enumRows xs) calls :=
    diverge_not_mem_overLists fun xs => diverge_not_mem_evalWinCalls M.env (enumRows xs) calls
  refine Outcomes.Rel.of_eq_of_err
    (F := .err ∈ overLists b fun xs => evalWinCalls M.env (enumRows xs) calls) ?_ ?_ ?_
  · intro hnoerr
    exact (Outcomes.bind_const hne hnoerr hnd).symm
  · intro herr
    exact Or.inl ⟨rfl, herr⟩
  · rcases hg with rfl | ⟨rfl, hcalls⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, error_not_mem_overLists fun xs => hcalls M.env (enumRows xs)⟩

/-- Dropping a window node below a projection that reads only input columns
refines the original up to error removal (the window calls are no longer
evaluated). -/
theorem project_drop_window [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s ws s' : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (es : Exprs D (.row s :: Γ) s') :
    RefinesRemoveErr C (.project (.window p calls) (es.rename (Ren.mapHead Col.inl)))
      (.project p es) :=
  project_drop_window_rel p calls es (Or.inl rfl)

/-- Dropping a window node below a projection that reads only input columns is
equivalent to the original when the window calls cannot fail. -/
theorem project_drop_window_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s ws s' : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (es : Exprs D (.row s :: Γ) s') (hcalls : calls.ErrorFree) :
    Equiv C (.project (.window p calls) (es.rename (Ren.mapHead Col.inl)))
      (.project p es) :=
  project_drop_window_rel p calls es (Or.inr ⟨rfl, hcalls⟩)

/-- `projectDropWindow` is sound (`project_drop_window`, `project_drop_window_equiv`). -/
theorem projectDropWindow_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : projectDropWindow p = some (q, g)) : Rel g C p q := by
  cases p with
  | project inner es =>
    cases inner with
    | window p₀ calls =>
      simp only [projectDropWindow] at h
      split at h
      · rename_i es' hes'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hren : es'.rename (Ren.mapHead Col.inl) = es :=
          Exprs.rename_renameOpt
            (PRen.mapHead_rightInv fun c c' hc => Col.inl_of_dropRight c hc) es hes'
        rw [← hren]
        by_cases hef : calls.errorFree = true
        · simp only [hef, ↓reduceIte]
          exact project_drop_window_equiv C p₀ calls es' (WinCalls.errorFree_sound hef)
        · simp only [hef, Bool.false_eq_true, ↓reduceIte]
          exact project_drop_window C p₀ calls es'
      · cases h
    | _ => cases h
  | _ => cases h

/-! ## `filter_push_window` helpers -/

/-- Filter `ys` by keeping positions where the corresponding element of `xs`
satisfies `p`. -/
private def filterWith {α β : Type} (p : α → Bool) : List α → List β → List β
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => if p x then y :: filterWith p xs ys else filterWith p xs ys

private theorem zipWith_append_filter {a b : Schema D} (p : Row D a → Bool) :
    ∀ (xs : List (Row D a)) (ys : List (Row D b)),
      (List.zipWith Row.append xs ys).filter (fun row => p (Row.split row).1) =
        List.zipWith Row.append (xs.filter p) (filterWith p xs ys)
  | [], _ => rfl
  | _ :: _, [] => by
    simp only [List.zipWith_nil_right, List.filter_nil, filterWith]
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, List.filter_cons, Row.split_append, filterWith]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons,
      zipWith_append_filter p xs ys]

private theorem filterWith_zipWith {α β γ δ : Type} (p : α → Bool) (f : β → γ → δ) :
    ∀ (xs : List α) (ys : List β) (zs : List γ),
      filterWith p xs (List.zipWith f ys zs) =
        List.zipWith f (filterWith p xs ys) (filterWith p xs zs)
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp only [List.zipWith_nil_left, filterWith]
  | _ :: _, _ :: _, [] => by simp only [List.zipWith_nil_right, filterWith]
  | x :: xs, y :: ys, z :: zs => by
    simp only [List.zipWith_cons_cons, filterWith]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons,
      filterWith_zipWith p f xs ys zs]

private theorem filterWith_map_indexed {α β : Type} (p : α → Bool) (f : Nat × α → β) :
    ∀ (indexed : List (Nat × α)),
      filterWith p (indexed.map Prod.snd) (indexed.map f) =
        (indexed.filter fun x => p x.2).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, filterWith, List.filter_cons]
    cases p x.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
      filterWith_map_indexed p f xs]

private theorem filterWith_attachWinCol {s : Schema D} {ret : D.Ty}
    (p : Row D s → Bool) (xs : List (Row D s)) (vals : List (Nat × Option (D.Val ret))) :
    filterWith p xs (attachWinCol (enumRows xs) vals) =
      attachWinCol ((enumRows xs).filter fun x => p x.2) vals := by
  have h := filterWith_map_indexed p
    (fun (x : Nat × Row D s) => (vals.find? (·.1 == x.1)).elim none Prod.snd)
    (enumRows xs)
  rw [enumRows_map_snd] at h
  exact h

private theorem ok_mem_evalListMap_iff {α β : Type} {f : α → Outcomes β} :
    ∀ {xs : List α} {ys : List β},
      .ok ys ∈ evalListMap xs f ↔ List.Forall₂ (fun x y => .ok y ∈ f x) xs ys
  | [], ys => by
    simp only [evalListMap, Outcomes.pure, Set.mem_singleton_iff, Outcome.ok.injEq,
      List.forall₂_nil_left_iff]
  | x :: xs, ys => by
    simp only [evalListMap]
    constructor
    · intro h
      obtain ⟨y, ys', hy, hys', heq⟩ := Outcomes.ok_mem_both.mp h
      cases Outcomes.ok_mem_pure.mp heq
      exact List.Forall₂.cons hy (ok_mem_evalListMap_iff.mp hys')
    · intro h
      cases h with
      | cons hy hys' =>
        exact Outcomes.ok_mem_both.mpr ⟨_, _, hy, ok_mem_evalListMap_iff.mpr hys', rfl⟩

private theorem error_mem_evalListMap_iff {α β : Type} {f : α → Outcomes β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).Nonempty) →
      (.err ∈ evalListMap xs f ↔ ∃ x ∈ xs, .err ∈ f x)
  | [], _ => by
    simp only [evalListMap, Outcomes.pure, Set.mem_singleton_iff, reduceCtorEq, List.not_mem_nil,
      false_and, exists_false]
  | x :: xs, hne => by
    have hx_ne := hne x List.mem_cons_self
    have hxs_ne : (evalListMap xs f).Nonempty := by
      have : ∀ z ∈ xs, (f z).Nonempty := fun z hz => hne z (List.mem_cons_of_mem _ hz)
      clear hx_ne hne
      induction xs with
      | nil => exact ⟨.ok [], rfl⟩
      | cons a as ih =>
        exact Outcomes.both_nonempty (this a List.mem_cons_self)
          (ih fun z hz => this z (List.mem_cons_of_mem _ hz)) (fun _ _ => ⟨_, rfl⟩)
    simp only [evalListMap]
    constructor
    · intro herr
      obtain ⟨o₁, ho₁, o₂, ho₂, hm⟩ := herr
      cases o₁ with
      | err => exact ⟨x, List.mem_cons_self, ho₁⟩
      | diverge =>
        cases o₂ with
        | err =>
          obtain ⟨z, hz, hze⟩ := (error_mem_evalListMap_iff fun w hw =>
            hne w (List.mem_cons_of_mem _ hw)).mp ho₂
          exact ⟨z, List.mem_cons_of_mem _ hz, hze⟩
        | diverge => cases hm
        | ok _ => cases hm
      | ok _ =>
        cases o₂ with
        | err =>
          obtain ⟨z, hz, hze⟩ := (error_mem_evalListMap_iff fun w hw =>
            hne w (List.mem_cons_of_mem _ hw)).mp ho₂
          exact ⟨z, List.mem_cons_of_mem _ hz, hze⟩
        | diverge => cases hm
        | ok _ => cases hm
    · rintro ⟨z, hz, hze⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Outcomes.error_mem_both_left hxs_ne hze
      · have hxs_err := (error_mem_evalListMap_iff fun w hw =>
            hne w (List.mem_cons_of_mem _ hw)).mpr ⟨z, hz', hze⟩
        exact Outcomes.error_mem_both_right hx_ne hxs_err

/-! ## Index-relabeling equivariance for window evaluation -/

private theorem groupPeerRunsAux_map_fst {s : Schema D} (keys : List (SortKey s))
    (φ : Nat → Nat) :
    ∀ (cur : Row D s) (acc xs : List (Nat × Row D s)),
      groupPeerRunsAux keys cur (acc.map (Prod.map φ id)) (xs.map (Prod.map φ id)) =
        (groupPeerRunsAux keys cur acc xs).map (List.map (Prod.map φ id))
  | _, acc, [] => by simp only [List.map_nil, groupPeerRunsAux, List.map_reverse, List.map_cons]
  | cur, acc, x :: xs => by
    simp only [List.map_cons, groupPeerRunsAux, Prod.map_snd, id_eq]
    split
    · rw [← List.map_cons]
      exact groupPeerRunsAux_map_fst keys φ cur (x :: acc) xs
    · simp only [List.map_reverse, List.map_cons]
      have h1 : [Prod.map φ id x] = [x].map (Prod.map φ id) := rfl
      rw [h1, groupPeerRunsAux_map_fst keys φ x.2 [x] xs]

private theorem groupPeerRuns_map_fst {s : Schema D} (keys : List (SortKey s)) (φ : Nat → Nat) :
    ∀ (xs : List (Nat × Row D s)),
      groupPeerRuns keys (xs.map (Prod.map φ id)) =
        (groupPeerRuns keys xs).map (List.map (Prod.map φ id))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, groupPeerRuns, Prod.map_snd, id_eq]
    have h1 : [Prod.map φ id x] = [x].map (Prod.map φ id) := rfl
    rw [h1, groupPeerRunsAux_map_fst keys φ x.2 [x] xs]

private theorem evalWinFn_map_fst (env : D.Env) {s : Schema D} (frame : WinFrame)
    (part : List (Nat × Row D s)) (φ : Nat → Nat) (peerStart peerEnd groupIdx offset : Nat) :
    {ret : D.Ty} → (fn : WinFn D s ret) →
    evalWinFn env frame (part.map (Prod.map φ id)) peerStart peerEnd groupIdx offset fn =
      evalWinFn env frame part peerStart peerEnd groupIdx offset fn
  | _, .rowNumber => rfl
  | _, .rank => rfl
  | _, .denseRank => rfl
  | _, .agg op argCols flt => by
    simp only [evalWinFn, List.length_map, ← List.map_drop, ← List.map_take, List.map_map]
    rfl

private theorem evalWinPartition_evalRun_map_fst (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (φ : Nat → Nat)
    (peerStart peerEnd groupIdx : Nat) :
    ∀ (offset : Nat) (run : List (Nat × Row D s)),
      evalWinPartition.evalRun env call (part.map (Prod.map φ id)) peerStart peerEnd groupIdx
          offset (run.map (Prod.map φ id)) =
        (evalWinPartition.evalRun env call part peerStart peerEnd groupIdx offset run).map
          (List.map (Prod.map φ id))
  | _, [] => rfl
  | offset, (idx, r) :: rest => by
    simp only [List.map_cons, Prod.map_apply, id_eq, evalWinPartition.evalRun, bind, Except.bind,
      evalWinFn_map_fst, evalWinPartition_evalRun_map_fst env call part φ peerStart peerEnd
        groupIdx (offset + 1) rest]
    cases evalWinFn env call.frame part peerStart peerEnd groupIdx offset call.fn with
    | error u => rfl
    | ok v =>
      cases evalWinPartition.evalRun env call part peerStart peerEnd groupIdx (offset + 1) rest with
      | error u => rfl
      | ok tail => rfl

private theorem evalWinPartition_evalRuns_map_fst (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (φ : Nat → Nat) :
    ∀ (startIdx groupIdx : Nat) (runs : List (List (Nat × Row D s))),
      evalWinPartition.evalRuns env call (part.map (Prod.map φ id)) startIdx groupIdx
          (runs.map (List.map (Prod.map φ id))) =
        (evalWinPartition.evalRuns env call part startIdx groupIdx runs).map
          (List.map (Prod.map φ id))
  | _, _, [] => rfl
  | startIdx, groupIdx, run :: rest => by
    simp only [List.map_cons, List.length_map, evalWinPartition.evalRuns, bind, Except.bind,
      evalWinPartition_evalRun_map_fst, evalWinPartition_evalRuns_map_fst env call part φ
        (startIdx + run.length) (groupIdx + 1) rest]
    cases evalWinPartition.evalRun env call part startIdx (startIdx + run.length) groupIdx
        startIdx run with
    | error u => rfl
    | ok head =>
      cases evalWinPartition.evalRuns env call part (startIdx + run.length) (groupIdx + 1) rest with
      | error u => rfl
      | ok tail =>
        simp only [Except.map, pure, Except.pure, List.map_append]

private theorem evalWinPartition_map_fst (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (φ : Nat → Nat) :
    evalWinPartition env call (part.map (Prod.map φ id)) =
      (evalWinPartition env call part).map (List.map (Prod.map φ id)) := by
  simp only [evalWinPartition, groupPeerRuns_map_fst, evalWinPartition_evalRuns_map_fst]

private theorem evalWinPartition_evalRun_fst_mem (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (peerStart peerEnd groupIdx : Nat) :
    ∀ (offset : Nat) (run : List (Nat × Row D s)) (out : List (Nat × Option (D.Val ret))),
      evalWinPartition.evalRun env call part peerStart peerEnd groupIdx offset run = .ok out →
      out.map Prod.fst = run.map Prod.fst
  | _, [], _, h => by
    simp only [evalWinPartition.evalRun, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | offset, (idx, _) :: rest, out, h => by
    simp only [evalWinPartition.evalRun, bind, Except.bind] at h
    cases hv : evalWinFn env call.frame part peerStart peerEnd groupIdx offset call.fn with
    | error u => simp only [hv, reduceCtorEq] at h
    | ok v =>
      simp only [hv] at h
      cases ht : evalWinPartition.evalRun env call part peerStart peerEnd groupIdx
          (offset + 1) rest with
      | error u => simp only [ht, reduceCtorEq] at h
      | ok tail =>
        simp only [ht, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.map_cons]
        exact congrArg (idx :: ·) (evalWinPartition_evalRun_fst_mem env call part peerStart
          peerEnd groupIdx (offset + 1) rest tail ht)

private theorem evalWinPartition_evalRuns_fst_mem (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    ∀ (startIdx groupIdx : Nat) (runs : List (List (Nat × Row D s)))
      (out : List (Nat × Option (D.Val ret))),
      evalWinPartition.evalRuns env call part startIdx groupIdx runs = .ok out →
      out.map Prod.fst = runs.flatten.map Prod.fst
  | _, _, [], _, h => by
    simp only [evalWinPartition.evalRuns, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | startIdx, groupIdx, run :: rest, out, h => by
    simp only [evalWinPartition.evalRuns, bind, Except.bind] at h
    cases hh : evalWinPartition.evalRun env call part startIdx (startIdx + run.length)
        groupIdx startIdx run with
    | error u => simp only [hh, reduceCtorEq] at h
    | ok head =>
      simp only [hh] at h
      cases ht : evalWinPartition.evalRuns env call part (startIdx + run.length)
          (groupIdx + 1) rest with
      | error u => simp only [ht, reduceCtorEq] at h
      | ok tail =>
        simp only [ht, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.map_append, List.flatten_cons]
        rw [evalWinPartition_evalRun_fst_mem env call part startIdx (startIdx + run.length)
            groupIdx startIdx run head hh,
          evalWinPartition_evalRuns_fst_mem env call part (startIdx + run.length)
            (groupIdx + 1) rest tail ht]

private theorem groupPeerRunsAux_flatten {s : Schema D} (keys : List (SortKey s)) :
    ∀ (cur : Row D s) (acc xs : List (Nat × Row D s)),
      (groupPeerRunsAux keys cur acc xs).flatten = acc.reverse ++ xs
  | _, acc, [] => by simp only [groupPeerRunsAux, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  | cur, acc, x :: xs => by
    simp only [groupPeerRunsAux]
    split
    · rw [groupPeerRunsAux_flatten keys cur (x :: acc) xs, List.reverse_cons, List.append_assoc]
      rfl
    · simp only [List.flatten_cons, groupPeerRunsAux_flatten keys x.2 [x] xs, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]

private theorem groupPeerRuns_flatten {s : Schema D} (keys : List (SortKey s)) :
    ∀ (xs : List (Nat × Row D s)), (groupPeerRuns keys xs).flatten = xs
  | [] => rfl
  | x :: xs => by
    simp only [groupPeerRuns, groupPeerRunsAux_flatten, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append]

private theorem fst_mem_of_ok_mem_evalWinPart {env : D.Env} {s : Schema D} {ret : D.Ty}
    {call : WinCall D s ret} {part : List (Nat × Row D s)}
    {out : List (Nat × Option (D.Val ret))} (h : .ok out ∈ evalWinPart env call part) :
    ∀ p ∈ out, p.1 ∈ part.map Prod.fst := by
  obtain ⟨sorted, hperm, _, heq⟩ := h
  have hok : evalWinPartition env call sorted = .ok out := by
    cases hx : evalWinPartition env call sorted with
    | error _ => rw [hx] at heq; cases heq
    | ok v => rw [hx] at heq; simp only [Outcome.ofExcept, Outcome.ok.injEq] at heq; rw [heq]
  have hfst := evalWinPartition_evalRuns_fst_mem env call sorted 0 0 _ out hok
  rw [groupPeerRuns_flatten] at hfst
  intro p hp
  have hp1 : p.1 ∈ sorted.map Prod.fst := by
    rw [← hfst]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hmp : (sorted.map Prod.fst : Multiset Nat) = (part.map Prod.fst : Multiset Nat) := by
    rw [← Multiset.map_coe, ← Multiset.map_coe, hperm]
  exact Multiset.mem_coe.mp (hmp ▸ Multiset.mem_coe.mpr hp1)

private theorem evalWinPart_map_fst (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (φ : Nat → Nat) :
    evalWinPart env call (part.map (Prod.map φ id)) =
      (evalWinPart env call part).map (List.map (Prod.map φ id)) := by
  ext o
  constructor
  · rintro ⟨sorted, hperm, hpw, rfl⟩
    obtain ⟨orig, rfl, horig_perm⟩ :=
      (congrFun (congrFun (List.eq_map_comp_perm (Prod.map φ id)) sorted) part).mpr
        (Multiset.coe_eq_coe.mp hperm)
    refine ⟨Outcome.ofExcept (evalWinPartition env call orig),
      ⟨orig, Multiset.coe_eq_coe.mpr horig_perm, ?_, rfl⟩, ?_⟩
    · have hpw' : (orig.map (Prod.map φ id)).Pairwise (fun a b => cmpRows call.orderBy a.2 b.2 ≠ .gt) := hpw
      rw [List.pairwise_map] at hpw'
      exact hpw'
    · rw [evalWinPartition_map_fst]
      cases evalWinPartition env call orig <;> rfl
  · rintro ⟨o', ⟨orig, horig_perm, hpw, rfl⟩, rfl⟩
    refine ⟨orig.map (Prod.map φ id), ?_, ?_, ?_⟩
    · exact Multiset.coe_eq_coe.mpr ((Multiset.coe_eq_coe.mp horig_perm).map _)
    · rw [List.pairwise_map]
      exact hpw
    · rw [evalWinPartition_map_fst]
      cases evalWinPartition env call orig <;> rfl

private theorem find?_map_fst_of_inj {β : Type} (φ : Nat → Nat) (idx : Nat) :
    ∀ (vals : List (Nat × β)),
      (∀ p ∈ vals, (φ p.1 == φ idx) = (p.1 == idx)) →
      ((vals.map (Prod.map φ id)).find? (·.1 == φ idx)).elim none (fun p => some p.2) =
        (vals.find? (·.1 == idx)).elim none (fun p => some p.2)
  | [], _ => rfl
  | p :: ps, hinj => by
    simp only [List.map_cons, List.find?_cons, Prod.map_fst, hinj p List.mem_cons_self]
    cases p.1 == idx with
    | true => rfl
    | false =>
      exact find?_map_fst_of_inj φ idx ps fun q hq => hinj q (List.mem_cons_of_mem _ hq)

/-! ## Single-call and multi-call filter pushdown lemmas -/

private theorem filter_map_comm_of_key {α β : Type} (f : α → β) (p : α → Bool) (q : β → Bool)
    (xs : List α) (h : ∀ x, x ∈ xs → p x = q (f x)) :
    (xs.filter p).map f = (xs.map f).filter q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons]
    have ha := h a List.mem_cons_self
    rw [ha]
    cases q (f a) with
    | false => exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    | true =>
      exact congrArg (f a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Build the order-preserving index map from `enumRows (xs.filter keep)` to
`(enumRows xs).filter (fun x => keep x.2)`. -/
private theorem enumRows_filter_eq_map {α : Type} (keep : α → Bool) (xs : List α) :
    ∃ φ : Nat → Nat,
      (enumRows (xs.filter keep)).map (Prod.map φ id) =
        (enumRows xs).filter (fun x => keep x.2) ∧
      ∀ i j, i < (xs.filter keep).length → j < (xs.filter keep).length → φ i = φ j → i = j := by
  let kept := (enumRows xs).filter fun x => keep x.2
  have hmap_snd : kept.map Prod.snd = xs.filter keep := by
    have h1 := filter_map_comm_of_key Prod.snd (fun x : Nat × α => keep x.2) keep (enumRows xs)
      (fun _ _ => rfl)
    rw [enumRows_map_snd] at h1
    exact h1
  have hlen : kept.length = (xs.filter keep).length := by
    rw [← hmap_snd, List.length_map]
  let φ : Nat → Nat := fun i => (kept[i]?).elim 0 Prod.fst
  refine ⟨φ, ?_, ?_⟩
  · have haux : ∀ (n : Nat) (ys : List α) (hn : n + ys.length = kept.length),
        (∀ k (hk : k < ys.length), (kept[n + k]'(by omega)).2 = ys[k]) →
        (enumRowsAux n ys).map (Prod.map φ id) = kept.drop n := by
      intro n ys
      induction ys generalizing n with
      | nil =>
        intro hn _
        simp only [enumRowsAux, List.map_nil]
        symm
        rw [List.drop_eq_nil_iff]
        simp only [List.length_nil, Nat.add_zero] at hn
        omega
      | cons y ys ih =>
        intro hn hget
        have hlt : n < kept.length := by simp only [List.length_cons] at hn; omega
        rw [List.drop_eq_getElem_cons hlt]
        simp only [enumRowsAux, List.map_cons]
        congr 1
        · have hy := hget 0 (Nat.zero_lt_succ _)
          simp only [Nat.add_zero, List.getElem_cons_zero] at hy
          simp only [Prod.map_apply, id_eq, φ, List.getElem?_eq_getElem hlt, Option.elim_some]
          exact Prod.ext rfl hy.symm
        · refine ih (n + 1) (by simp only [List.length_cons] at hn; omega) fun k hk => ?_
          have hy := hget (k + 1) (Nat.succ_lt_succ hk)
          simp only [List.getElem_cons_succ] at hy
          simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hy
    have h0 := haux 0 (xs.filter keep) (by omega) fun k hk => by
      have hk' : k < kept.length := by omega
      have h1 : (kept.map Prod.snd)[k]'(by rw [List.length_map]; exact hk') = (xs.filter keep)[k]'hk := by
        congr 1
      simpa only [Nat.zero_add, List.getElem_map] using h1
    simpa only [enumRows, List.drop_zero, kept] using h0
  · intro i j hi hj hφ
    have hi' : i < kept.length := by omega
    have hj' : j < kept.length := by omega
    simp only [φ, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.elim_some] at hφ
    have hnodup : (kept.map Prod.fst).Nodup := by
      have hsub : kept.Sublist (enumRows xs) := List.filter_sublist
      exact (enumRows_map_fst_nodup xs).sublist (hsub.map Prod.fst)
    have h1 : (kept.map Prod.fst)[i]'(by rw [List.length_map]; exact hi') =
        (kept.map Prod.fst)[j]'(by rw [List.length_map]; exact hj') := by
      simpa only [List.getElem_map] using hφ
    exact (List.Nodup.getElem_inj_iff hnodup).mp h1

private theorem find?_flatten_append_disjoint {β : Type} (idx : Nat) :
    ∀ (a b : List (Nat × β)), (∀ p ∈ a, p.1 ≠ idx) →
      (a ++ b).find? (·.1 == idx) = b.find? (·.1 == idx)
  | [], _, _ => rfl
  | p :: ps, b, h => by
    simp only [List.cons_append, List.find?_cons]
    have hne : (p.1 == idx) = false := beq_false_of_ne (h p List.mem_cons_self)
    simp only [hne]
    exact find?_flatten_append_disjoint idx ps b fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem eraseDups_filter {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (xs : List α) :
    (xs.filter p).eraseDups = xs.eraseDups.filter p := by
  have hloop : ∀ (l acc : List α),
      List.eraseDupsBy.loop (· == ·) (l.filter p) (acc.filter p) =
        (List.eraseDupsBy.loop (· == ·) l acc).filter p := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp only [List.filter_nil, List.eraseDupsBy.loop, List.filter_reverse]
    | cons a as ih =>
      intro acc
      simp only [List.filter_cons, List.eraseDupsBy.loop]
      cases hpa : p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hmem : acc.any (fun x2 => a == x2) with
        | true => exact ih acc
        | false =>
          have h := ih (a :: acc)
          simpa only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte] using h
      | true =>
        simp only [↓reduceIte, List.eraseDupsBy.loop]
        have hany : (acc.filter p).any (fun x2 => a == x2) = acc.any (fun x2 => a == x2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
          constructor
          · rintro ⟨b, ⟨hb, _⟩, hba⟩; exact ⟨b, hb, hba⟩
          · rintro ⟨b, hb, hba⟩; exact ⟨b, ⟨hb, hba ▸ hpa⟩, hba⟩
        rw [hany]
        cases acc.any (fun x2 => a == x2) with
        | true => exact ih acc
        | false =>
          have h := ih (a :: acc)
          simpa only [List.filter_cons, hpa, ↓reduceIte] using h
  simpa only [List.eraseDups, List.eraseDupsBy, List.filter_nil] using hloop xs []

private theorem enumRowsAux_fst_lt {α : Type} :
    ∀ (i : Nat) (xs : List α) (p : Nat × α), p ∈ enumRowsAux i xs → p.1 < i + xs.length
  | _, [], _, h => nomatch h
  | i, _ :: xs, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [List.length_cons]; omega
    · have := enumRowsAux_fst_lt (i + 1) xs p h'
      simp only [List.length_cons]; omega

private theorem enumRows_fst_lt {α : Type} {xs : List α} {p : Nat × α} (h : p ∈ enumRows xs) :
    p.1 < xs.length := by
  simpa only [Nat.zero_add] using enumRowsAux_fst_lt 0 xs p h

private theorem eq_of_fst_eq_of_nodup {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | z :: zs, hnd, a, ha, b, hb, hab => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', hab.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', hab⟩) hnd.1
    · exact eq_of_fst_eq_of_nodup hnd.2 a ha' b hb' hab

private theorem exists_of_mem_forall₂_right {α β : Type} {R : α → β → Prop} :
    ∀ {ks : List α} {ps : List β}, List.Forall₂ R ks ps →
      ∀ p ∈ ps, ∃ k ∈ ks, R k p
  | _, _, .nil, _, hp => nomatch hp
  | _, _, .cons (a := k) hp hrest, p', hp' => by
    rcases List.mem_cons.mp hp' with rfl | hp''
    · exact ⟨k, List.mem_cons_self, hp⟩
    · obtain ⟨k', hk', hpk'⟩ := exists_of_mem_forall₂_right hrest p' hp''
      exact ⟨k', List.mem_cons_of_mem _ hk', hpk'⟩

private theorem attachWinCol_filter_eq (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (keep : Row D s → Bool) (xs : List (Row D s))
    (φ : Nat → Nat)
    (hφ_eq : (enumRows (xs.filter keep)).map (Prod.map φ id) =
      (enumRows xs).filter fun x => keep x.2)
    (hφ_inj : ∀ i j, i < (xs.filter keep).length → j < (xs.filter keep).length → φ i = φ j → i = j)
    (keepKey : RowKey D call.partSchema → Bool)
    (hpart_drop : ∀ k, keepKey k = false →
      ∀ x ∈ (enumRows xs).filter (fun x => Row.key (x.2.select call.partitionBy) == k),
        keep x.2 = false)
    {pkeys pkeysKeep : List (RowKey D call.partSchema)}
    {partsFull partsKeep : List (List (Nat × Option (D.Val ret)))}
    (hFull : List.Forall₂ (fun k p => .ok p ∈ evalWinPart env call
      ((enumRows xs).filter fun x => Row.key (x.2.select call.partitionBy) == k)) pkeys partsFull)
    (hKeep : List.Forall₂ (fun k p => .ok p ∈ evalWinPart env call
      ((enumRows (xs.filter keep)).filter fun x => Row.key (x.2.select call.partitionBy) == k))
      pkeysKeep partsKeep)
    (hmatch : filterWith keepKey pkeys partsFull = partsKeep.map (List.map (Prod.map φ id))) :
    filterWith keep xs (attachWinCol (enumRows xs) partsFull.flatten) =
      attachWinCol (enumRows (xs.filter keep)) partsKeep.flatten := by
  let indexed := enumRows xs
  let xsKeep := xs.filter keep
  let indexedKeep := enumRows xsKeep
  let keptIndexed := indexed.filter fun x => keep x.2
  let keyOf : Nat × Row D s → RowKey D call.partSchema :=
    fun (_, r) => Row.key (r.select call.partitionBy)
  let Ffull := fun k => evalWinPart env call (indexed.filter fun x => keyOf x == k)
  let Fkeep := fun k => evalWinPart env call (indexedKeep.filter fun x => keyOf x == k)
  rw [filterWith_attachWinCol]
  change attachWinCol keptIndexed partsFull.flatten = attachWinCol indexedKeep partsKeep.flatten
  dsimp only [keptIndexed, indexed, indexedKeep, xsKeep]
  rw [← hφ_eq]
  simp only [attachWinCol, List.map_map]
  refine List.map_congr_left fun ⟨idx, r⟩ hmem => ?_
  simp only [Function.comp_apply, Prod.map_fst]
  have hidx_in_kept : (φ idx, r) ∈ keptIndexed := by
    dsimp only [keptIndexed, indexed]
    rw [← hφ_eq]
    exact List.mem_map.mpr ⟨(idx, r), hmem, rfl⟩
  have hidx_keep : keep r = true := (List.mem_filter.mp hidx_in_kept).2
  have hidx_in_idx : (φ idx, r) ∈ indexed := (List.mem_filter.mp hidx_in_kept).1
  have hdrop_disj : ∀ k p, keepKey k = false → .ok p ∈ Ffull k → ∀ q ∈ p, q.1 ≠ φ idx := by
    intro k p hk hp q hq heq
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp (fst_mem_of_ok_mem_evalWinPart hp q hq)
    have hy_keep : keep y.2 = false := hpart_drop k hk y hy
    have hy_eq : y = (φ idx, r) :=
      eq_of_fst_eq_of_nodup (enumRows_map_fst_nodup xs) y (List.mem_filter.mp hy).1
        (φ idx, r) hidx_in_idx (hy1.trans heq)
    rw [hy_eq, hidx_keep] at hy_keep
    cases hy_keep
  have hfind_filter : ∀ {ks : List (RowKey D call.partSchema)}
      {ps : List (List (Nat × Option (D.Val ret)))},
      List.Forall₂ (fun k p => .ok p ∈ Ffull k) ks ps →
      ps.flatten.find? (·.1 == φ idx) = (filterWith keepKey ks ps).flatten.find? (·.1 == φ idx) := by
    intro ks ps hfa
    induction hfa with
    | nil => rfl
    | @cons k p ks' ps' hp _ ih =>
      simp only [List.flatten_cons, filterWith]
      cases hk : keepKey k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [find?_flatten_append_disjoint (φ idx) p ps'.flatten (hdrop_disj k p hk hp), ih]
      | true =>
        simp only [↓reduceIte, List.flatten_cons, List.find?_append, ih]
  rw [hfind_filter hFull, hmatch, ← List.map_flatten]
  have hidx_lt : idx < xsKeep.length := enumRows_fst_lt hmem
  have hinj_all : ∀ q ∈ partsKeep.flatten, (φ q.1 == φ idx) = (q.1 == idx) := by
    intro q hq
    obtain ⟨part, hpart_mem, hq_part⟩ := List.mem_flatten.mp hq
    obtain ⟨_, _, hpart_ok⟩ := exists_of_mem_forall₂_right hKeep part hpart_mem
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp (fst_mem_of_ok_mem_evalWinPart hpart_ok q hq_part)
    have hq_lt : q.1 < xsKeep.length := by
      rw [← hy1]
      exact enumRows_fst_lt (List.mem_filter.mp hy).1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨hφ_inj q.1 idx hq_lt hidx_lt, congrArg φ⟩
  have hfind := find?_map_fst_of_inj φ idx partsKeep.flatten hinj_all
  cases hf1 : (partsKeep.flatten.map (Prod.map φ id)).find? (·.1 == φ idx) <;>
    cases hf2 : partsKeep.flatten.find? (·.1 == idx) <;>
    simp only [hf1, hf2, Option.elim_none, Option.elim_some] at hfind ⊢
  · cases hfind
  · cases hfind
  · exact Option.some.inj hfind

private theorem forall₂_filterWith_fwd {κ α β : Type} (keepKey : κ → Bool) (f : α → β)
    {Ffull : κ → Outcomes β} {Fkeep : κ → Outcomes α}
    (hF_keep : ∀ k, keepKey k = true → Ffull k = (Fkeep k).map f) :
    ∀ {ks : List κ} {ps : List β},
      List.Forall₂ (fun k p => .ok p ∈ Ffull k) ks ps →
      ∃ psKeep, List.Forall₂ (fun k p => .ok p ∈ Fkeep k) (ks.filter keepKey) psKeep ∧
        filterWith keepKey ks ps = psKeep.map f
  | _, _, .nil => ⟨[], .nil, rfl⟩
  | _, _, .cons (a := k) hp hrest => by
    obtain ⟨psKeep, hKeep, hmatch⟩ := forall₂_filterWith_fwd keepKey f hF_keep hrest
    simp only [List.filter_cons, filterWith]
    cases hk : keepKey k with
    | false => exact ⟨psKeep, hKeep, hmatch⟩
    | true =>
      rw [hF_keep k hk] at hp
      obtain ⟨pKeep, hpKeep, rfl⟩ := Outcomes.ok_mem_map.mp hp
      exact ⟨pKeep :: psKeep, .cons hpKeep hKeep, by
        simp only [↓reduceIte, List.map_cons, hmatch]⟩

private theorem forall₂_filterWith_bwd {κ α β : Type} (keepKey : κ → Bool) (f : α → β)
    {Ffull : κ → Outcomes β} {Fkeep : κ → Outcomes α}
    (hF_keep : ∀ k, keepKey k = true → Ffull k = (Fkeep k).map f)
    (hne_full : ∀ k, (Ffull k).Nonempty)
    (hnd_full : ∀ k, .diverge ∉ Ffull k) :
    ∀ {ks : List κ} {psKeep : List α},
      (∀ k ∈ ks, .err ∉ Ffull k) →
      List.Forall₂ (fun k p => .ok p ∈ Fkeep k) (ks.filter keepKey) psKeep →
      ∃ psFull, List.Forall₂ (fun k p => .ok p ∈ Ffull k) ks psFull ∧
        filterWith keepKey ks psFull = psKeep.map f
  | [], _, _, hfa => by cases hfa; exact ⟨[], .nil, rfl⟩
  | k :: ks', psKeep, hne, hfa => by
    simp only [List.filter_cons] at hfa
    cases hk : keepKey k with
    | false =>
      simp only [hk] at hfa
      obtain ⟨psFull', hFull', hmatch'⟩ := forall₂_filterWith_bwd keepKey f hF_keep hne_full hnd_full
        (fun k' hk' => hne k' (List.mem_cons_of_mem _ hk')) hfa
      obtain ⟨okp, hokp⟩ := hne_full k
      cases okp with
      | err => exact absurd hokp (hne k List.mem_cons_self)
      | diverge => exact absurd hokp (hnd_full k)
      | ok p =>
        exact ⟨p :: psFull', .cons hokp hFull', by
          simp only [filterWith, hk, Bool.false_eq_true, ↓reduceIte, hmatch']⟩
    | true =>
      simp only [hk, ↓reduceIte] at hfa
      cases hfa with
      | @cons _ pKeep _ psKeep' hpKeep hfa' =>
        obtain ⟨psFull', hFull', hmatch'⟩ := forall₂_filterWith_bwd keepKey f hF_keep hne_full hnd_full
          (fun k' hk' => hne k' (List.mem_cons_of_mem _ hk')) hfa'
        have hpFull : .ok (f pKeep) ∈ Ffull k := by
          rw [hF_keep k hk]
          exact Outcomes.ok_mem_map.mpr ⟨pKeep, hpKeep, rfl⟩
        exact ⟨f pKeep :: psFull', .cons hpFull hFull', by
          simp only [filterWith, hk, ↓reduceIte, List.map_cons, hmatch']⟩

private theorem evalWinCall_filter_rel [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (keep : Row D s → Bool)
    (hconst : ∀ r₁ r₂ : Row D s,
      Row.key (r₁.select call.partitionBy) = Row.key (r₂.select call.partitionBy) →
      keep r₁ = keep r₂)
    (xs : List (Row D s)) :
    (∀ col, .ok col ∈ evalWinCall env call (enumRows xs) →
      .ok (filterWith keep xs col) ∈ evalWinCall env call (enumRows (xs.filter keep))) ∧
    (.err ∉ evalWinCall env call (enumRows xs) →
      ∀ colKeep, .ok colKeep ∈ evalWinCall env call (enumRows (xs.filter keep)) →
        ∃ col, .ok col ∈ evalWinCall env call (enumRows xs) ∧ filterWith keep xs col = colKeep) ∧
    (.err ∈ evalWinCall env call (enumRows (xs.filter keep)) →
      .err ∈ evalWinCall env call (enumRows xs)) := by
  let indexed := enumRows xs
  let xsKeep := xs.filter keep
  let indexedKeep := enumRows xsKeep
  let keptIndexed := indexed.filter fun x => keep x.2
  obtain ⟨φ, hφ_eq, hφ_inj⟩ := enumRows_filter_eq_map keep xs
  let keyOf : Nat × Row D s → RowKey D call.partSchema :=
    fun (_, r) => Row.key (r.select call.partitionBy)
  let pkeys := (indexed.map keyOf).eraseDups
  let pkeysKeep := (indexedKeep.map keyOf).eraseDups
  let keepKey : RowKey D call.partSchema → Bool :=
    fun k => decide (∃ r ∈ xs, Row.key (r.select call.partitionBy) = k ∧ keep r = true)
  have hkeepKey_eq : ∀ x ∈ indexed, keep x.2 = keepKey (keyOf x) := by
    intro ⟨idx, r⟩ hx
    have hrx : r ∈ xs := by
      rw [← enumRows_map_snd xs]
      exact List.mem_map.mpr ⟨(idx, r), hx, rfl⟩
    simp only [keepKey, keyOf]
    cases hkr : keep r with
    | true => exact (decide_eq_true ⟨r, hrx, rfl, hkr⟩).symm
    | false =>
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨r', _, heq, hkr'⟩
      rw [hconst r' r heq, hkr] at hkr'
      cases hkr'
  have hpkeysKeep_eq : pkeysKeep = pkeys.filter keepKey := by
    have h1 : indexedKeep.map keyOf = keptIndexed.map keyOf := by
      dsimp only [keptIndexed, indexed, indexedKeep, xsKeep]
      rw [← hφ_eq, List.map_map]
      rfl
    have h2 : keptIndexed.map keyOf = (indexed.map keyOf).filter keepKey :=
      filter_map_comm_of_key keyOf (fun x => keep x.2) keepKey indexed hkeepKey_eq
    simp only [pkeysKeep, pkeys, h1, h2, eraseDups_filter]
  have hpart_keep : ∀ k, keepKey k = true →
      indexed.filter (fun x => keyOf x == k) =
        (indexedKeep.filter (fun x => keyOf x == k)).map (Prod.map φ id) := by
    intro k hk
    have hfilt_eq : indexed.filter (fun x => keyOf x == k) =
        keptIndexed.filter (fun x => keyOf x == k) := by
      simp only [keptIndexed, List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      cases hkx : (keyOf x == k) with
      | false => simp only [Bool.false_and]
      | true =>
        have heq : keyOf x = k := eq_of_beq hkx
        rw [hkeepKey_eq x hx, heq, hk, Bool.and_true]
    rw [hfilt_eq]
    dsimp only [keptIndexed, indexed, indexedKeep, xsKeep]
    rw [← hφ_eq, List.filter_map]
    rfl
  have hpart_drop : ∀ k, keepKey k = false →
      ∀ x ∈ indexed.filter (fun x => keyOf x == k), keep x.2 = false := by
    intro k hk x hx
    obtain ⟨hx_in, hkx⟩ := List.mem_filter.mp hx
    rw [hkeepKey_eq x hx_in, eq_of_beq hkx, hk]
  let Ffull := fun k => evalWinPart env call (indexed.filter fun x => keyOf x == k)
  let Fkeep := fun k => evalWinPart env call (indexedKeep.filter fun x => keyOf x == k)
  have hF_keep : ∀ k, keepKey k = true → Ffull k = (Fkeep k).map (List.map (Prod.map φ id)) := by
    intro k hk
    simp only [Ffull, Fkeep, hpart_keep k hk, evalWinPart_map_fst]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Forward (ok)
    intro col hcol
    obtain ⟨partsFull, hpartsFull, rfl⟩ := Outcomes.ok_mem_map.mp hcol
    have hfa := ok_mem_evalListMap_iff.mp hpartsFull
    obtain ⟨partsKeep, hKeep, hmatch⟩ :=
      forall₂_filterWith_fwd keepKey (List.map (Prod.map φ id)) hF_keep hfa
    rw [← hpkeysKeep_eq] at hKeep
    refine Outcomes.ok_mem_map.mpr ⟨partsKeep, ok_mem_evalListMap_iff.mpr hKeep, ?_⟩
    exact attachWinCol_filter_eq env call keep xs φ hφ_eq hφ_inj keepKey hpart_drop hfa hKeep hmatch
  · -- (2) Backward (ok, assuming no error on full)
    intro hnoerr colKeep hcolKeep
    obtain ⟨partsKeep, hpartsKeep, rfl⟩ := Outcomes.ok_mem_map.mp hcolKeep
    have hKeep := ok_mem_evalListMap_iff.mp hpartsKeep
    have hnoerr_list : .err ∉ evalListMap pkeys Ffull := fun herr =>
      hnoerr ⟨.err, herr, rfl⟩
    have hnoerr_k : ∀ k ∈ pkeys, .err ∉ Ffull k := fun k hk herr =>
      hnoerr_list ((error_mem_evalListMap_iff (fun k' _ => evalWinPart_nonempty env call _)).mpr
        ⟨k, hk, herr⟩)
    change List.Forall₂ (fun k p => .ok p ∈ Fkeep k) pkeysKeep partsKeep at hKeep
    rw [hpkeysKeep_eq] at hKeep
    obtain ⟨partsFull, hFull, hmatch⟩ :=
      forall₂_filterWith_bwd keepKey (List.map (Prod.map φ id)) hF_keep
        (fun k => evalWinPart_nonempty env call _)
        (fun k => diverge_not_mem_evalWinPart env call _) hnoerr_k hKeep
    rw [← hpkeysKeep_eq] at hKeep
    refine ⟨attachWinCol indexed partsFull.flatten,
      Outcomes.ok_mem_map.mpr ⟨partsFull, ok_mem_evalListMap_iff.mpr hFull, rfl⟩, ?_⟩
    exact attachWinCol_filter_eq env call keep xs φ hφ_eq hφ_inj keepKey hpart_drop hFull hKeep hmatch
  · -- (3) Backward (error)
    intro herrKeep
    obtain ⟨r, hr, heq⟩ := herrKeep
    cases r with
    | ok _ => cases heq
    | diverge => cases heq
    | err =>
      have hne_keep : ∀ k ∈ pkeysKeep, (Fkeep k).Nonempty := fun _ _ =>
        evalWinPart_nonempty env call _
      obtain ⟨k, hk_mem, hk_err⟩ := (error_mem_evalListMap_iff hne_keep).mp hr
      rw [hpkeysKeep_eq] at hk_mem
      obtain ⟨hk_pkeys, hk_true⟩ := List.mem_filter.mp hk_mem
      have hk_full_err : .err ∈ Ffull k := by
        rw [hF_keep k hk_true]
        exact ⟨.err, hk_err, rfl⟩
      have hne_full : ∀ k' ∈ pkeys, (Ffull k').Nonempty := fun _ _ =>
        evalWinPart_nonempty env call _
      exact ⟨.err, (error_mem_evalListMap_iff hne_full).mpr ⟨k, hk_pkeys, hk_full_err⟩, rfl⟩

private theorem filterWith_enumRows_nil {s : Schema D} (keep : Row D s → Bool) (xs : List (Row D s)) :
    filterWith keep xs ((enumRows xs).map fun _ => (Row.nil : Row D [])) =
      (enumRows (xs.filter keep)).map fun _ => (Row.nil : Row D []) := by
  have hm := filterWith_map_indexed keep (fun _ => (Row.nil : Row D [])) (enumRows xs)
  rw [enumRows_map_snd] at hm
  rw [hm]
  have hlen : ((enumRows xs).filter fun x => keep x.2).length =
      (enumRows (xs.filter keep)).length := by
    have h1 : (((enumRows xs).filter fun x => keep x.2).map Prod.snd) = xs.filter keep := by
      have := filter_map_comm_of_key Prod.snd (fun x : Nat × Row D s => keep x.2) keep
        (enumRows xs) (fun _ _ => rfl)
      rw [enumRows_map_snd] at this
      exact this
    have h2 : ((enumRows (xs.filter keep)).map Prod.snd) = xs.filter keep :=
      enumRows_map_snd _
    rw [← List.length_map (f := Prod.snd), h1, ← List.length_map (f := Prod.snd), h2]
  simp only [List.map_const', hlen]

private theorem evalWinCalls_filter_rel [LawfulDialect D] (env : D.Env) {s : Schema D}
    (keep : Row D s → Bool) (xs : List (Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    (∀ {pks : Schema D} (pcols : Cols s pks),
      (∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true) →
      (∀ r₁ r₂ : Row D s, Row.key (r₁.select pcols) = Row.key (r₂.select pcols) →
        keep r₁ = keep r₂) →
      (∀ wrows, .ok wrows ∈ evalWinCalls env (enumRows xs) calls →
        .ok (filterWith keep xs wrows) ∈ evalWinCalls env (enumRows (xs.filter keep)) calls) ∧
      (.err ∉ evalWinCalls env (enumRows xs) calls →
        ∀ wrowsKeep, .ok wrowsKeep ∈ evalWinCalls env (enumRows (xs.filter keep)) calls →
          ∃ wrows, .ok wrows ∈ evalWinCalls env (enumRows xs) calls ∧
            filterWith keep xs wrows = wrowsKeep) ∧
      (.err ∈ evalWinCalls env (enumRows (xs.filter keep)) calls →
        .err ∈ evalWinCalls env (enumRows xs) calls))
  | _, .nil, _, _, _, _ => by
    refine ⟨?_, ?_, ?_⟩
    · intro wrows hw
      cases Outcomes.ok_mem_pure.mp hw
      rw [filterWith_enumRows_nil]
      exact Set.mem_singleton _
    · intro _ wrowsKeep hw
      cases Outcomes.ok_mem_pure.mp hw
      exact ⟨(enumRows xs).map fun _ => (Row.nil : Row D []), Set.mem_singleton _,
        filterWith_enumRows_nil keep xs⟩
    · intro herr
      exact absurd herr (Outcomes.error_not_mem_pure _)
  | _, .cons c cs, _, pcols, hp, hconst => by
    have hpc : ∀ {t : D.Ty} (i : Col _ t), c.partitionBy.contains (pcols.get i) = true :=
      fun i => (Bool.and_eq_true _ _ |>.mp (hp i)).1
    have hpcs : ∀ {t : D.Ty} (i : Col _ t), cs.allPartitionsContain (pcols.get i) = true :=
      fun i => (Bool.and_eq_true _ _ |>.mp (hp i)).2
    have hconst_c : ∀ r₁ r₂ : Row D s,
        Row.key (r₁.select c.partitionBy) = Row.key (r₂.select c.partitionBy) →
        keep r₁ = keep r₂ := fun r₁ r₂ hk =>
      hconst r₁ r₂ (row_key_select_of_subset c.partitionBy hk pcols hpc)
    obtain ⟨hc_fwd, hc_bwd, hc_err⟩ := evalWinCall_filter_rel env c keep hconst_c xs
    obtain ⟨hcs_fwd, hcs_bwd, hcs_err⟩ :=
      evalWinCalls_filter_rel env keep xs cs pcols hpcs hconst
    refine ⟨?_, ?_, ?_⟩
    · intro wrows hw
      obtain ⟨col, rest, hcol, hrest, heq⟩ := Outcomes.ok_mem_both.mp hw
      cases Outcomes.ok_mem_pure.mp heq
      rw [filterWith_zipWith]
      exact Outcomes.ok_mem_both.mpr ⟨_, _, hc_fwd col hcol, hcs_fwd rest hrest, rfl⟩
    · intro hnoerr wrowsKeep hw
      obtain ⟨colKeep, restKeep, hcolKeep, hrestKeep, heq⟩ := Outcomes.ok_mem_both.mp hw
      cases Outcomes.ok_mem_pure.mp heq
      have hnoerr_c : .err ∉ evalWinCall env c (enumRows xs) := fun herr =>
        hnoerr (Outcomes.error_mem_both_left (evalWinCalls_nonempty env (enumRows xs) cs) herr)
      have hnoerr_cs : .err ∉ evalWinCalls env (enumRows xs) cs := fun herr =>
        hnoerr (Outcomes.error_mem_both_right (evalWinCall_nonempty env c (enumRows xs)) herr)
      obtain ⟨col, hcol, hcol_eq⟩ := hc_bwd hnoerr_c colKeep hcolKeep
      obtain ⟨rest, hrest, hrest_eq⟩ := hcs_bwd hnoerr_cs restKeep hrestKeep
      refine ⟨List.zipWith HList.cons col rest,
        Outcomes.ok_mem_both.mpr ⟨col, rest, hcol, hrest, rfl⟩, ?_⟩
      rw [filterWith_zipWith, hcol_eq, hrest_eq]
    · intro herr
      obtain ⟨o₁, ho₁, o₂, ho₂, hm⟩ := herr
      cases o₁ with
      | err =>
        exact Outcomes.error_mem_both_left
          (evalWinCalls_nonempty env (enumRows xs) cs) (hc_err ho₁)
      | diverge =>
        exact absurd ho₁ (diverge_not_mem_evalWinCall env c (enumRows (xs.filter keep)))
      | ok _ =>
        cases o₂ with
        | err =>
          exact Outcomes.error_mem_both_right (evalWinCall_nonempty env c (enumRows xs))
            (hcs_err ho₂)
        | diverge => cases hm
        | ok _ => cases hm

/-! ## `filter_push_window` -/

private theorem evalE_rename_pcols (M : Model D) {Γ : Ctx D} {s pks : Schema D}
    (ρ : Valuation D Γ) (pcols : Cols s pks) (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (r : Row D s) :
    evalE M (.row r ρ) (ePart.rename (Ren.mapHead pcols.get)) =
      evalE M (.row (r.select pcols) ρ) ePart := by
  refine evalE_rename M ?_ ePart
  exact {
    var := fun v => by
      cases v with
      | here c =>
        simp only [Ren.mapHead, Valuation.lookup, Row.get_select]
      | there _ => rfl
    rel := fun v => by cases v; rfl
  }

private theorem evalE_rename_pcols_inl (M : Model D) {Γ : Ctx D} {s ws pks : Schema D}
    (ρ : Valuation D Γ) (pcols : Cols s pks) (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (row : Row D (s ++ ws)) :
    evalE M (.row row ρ)
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead (Col.inl (a := s) (b := ws)))) =
      evalE M (.row ((Row.split row).1.select pcols) ρ) ePart := by
  have h1 : evalE M (.row row ρ)
      ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead (Col.inl (a := s) (b := ws)))) =
      evalE M (.row (Row.split row).1 ρ) (ePart.rename (Ren.mapHead pcols.get)) := by
    refine evalE_rename M ?_ (ePart.rename (Ren.mapHead pcols.get))
    exact {
      var := fun v => by
        cases v with
        | here c =>
          simp only [Ren.mapHead, Valuation.lookup]
          conv_lhs => rw [← Row.append_split row]
          exact Row.get_append_inl (Row.split row).1 (Row.split row).2 c
        | there _ => rfl
      rel := fun v => by cases v; rfl
    }
  rw [h1, evalE_rename_pcols]

private theorem det_truth_respectsKeys [LawfulDialect D] {C : List (Constraint D)}
    {M : Model D} (hM : M ⊨ C) {Γ : Ctx D} {pks : Schema D} (ρ : Valuation D Γ)
    (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (hrk : ePart.RespectsKeys C) (hbool : D.keyIsId D.boolTy = true)
    (f : Row D pks → Outcome (Option Bool))
    (hf : ∀ kv, (evalE M (.row kv ρ) ePart).map truthOf = {f kv}) :
    ∀ kv₁ kv₂ : Row D pks, Row.key kv₁ = Row.key kv₂ → f kv₁ = f kv₂ := by
  intro kv₁ kv₂ hkey
  have hmem₁ : f kv₁ ∈ (evalE M (.row kv₁ ρ) ePart).map truthOf := by
    rw [hf kv₁]; rfl
  obtain ⟨r₁, hr₁, hfr₁⟩ := hmem₁
  have hkeq : (Valuation.row kv₁ ρ).KeyEq (Valuation.row kv₂ ρ) :=
    .row hkey (Valuation.KeyEq.refl ρ)
  have hag := hrk M hM (.row kv₁ ρ) (.row kv₂ ρ) hkeq
  cases r₁ with
  | err =>
    have herr₂ : .err ∈ evalE M (.row kv₂ ρ) ePart := hag.1 hr₁
    have hmem₂ : .err ∈ (evalE M (.row kv₂ ρ) ePart).map truthOf := ⟨.err, herr₂, rfl⟩
    rw [hf kv₂, Set.mem_singleton_iff] at hmem₂
    exact hfr₁.trans hmem₂
  | diverge =>
    have hdiv₂ : .diverge ∈ evalE M (.row kv₂ ρ) ePart := hag.2.1 hr₁
    have hmem₂ : .diverge ∈ (evalE M (.row kv₂ ρ) ePart).map truthOf := ⟨.diverge, hdiv₂, rfl⟩
    rw [hf kv₂, Set.mem_singleton_iff] at hmem₂
    exact hfr₁.trans hmem₂
  | ok x₁ =>
    obtain ⟨x₂, hx₂, hxk⟩ := hag.2.2 x₁ hr₁
    have hx_eq : x₁ = x₂ := by
      cases x₁ with
      | none =>
        cases x₂ with
        | none => rfl
        | some _ => cases hxk
      | some v₁ =>
        cases x₂ with
        | none => cases hxk
        | some v₂ =>
          simp only [Option.map_some, Option.some.injEq] at hxk
          exact congrArg some (LawfulDialect.keyIsId_spec D.boolTy hbool v₁ v₂ hxk)
    subst hx_eq
    have hmem₂ : .ok (truthOf x₁) ∈ (evalE M (.row kv₂ ρ) ePart).map truthOf :=
      ⟨.ok x₁, hx₂, rfl⟩
    rw [hf kv₂, Set.mem_singleton_iff] at hmem₂
    exact hfr₁.trans hmem₂

private theorem exists_zipWith_append_iff {s ws : Schema D} {xs : List (Row D s)}
    {wrows : List (Row D ws)} (hlen : wrows.length = xs.length) (P : Row D s → Prop) :
    (∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)), P (Row.split row).1) ↔
      ∃ r ∈ (xs : Bag D s), P r := by
  constructor
  · rintro ⟨row, hrow, hP⟩
    refine ⟨(Row.split row).1, ?_, hP⟩
    rw [← zipWith_append_map_fst xs wrows hlen.symm, ← Multiset.map_coe]
    exact Multiset.mem_map.mpr ⟨row, hrow, rfl⟩
  · rintro ⟨r, hr, hP⟩
    rw [← zipWith_append_map_fst xs wrows hlen.symm, ← Multiset.map_coe] at hr
    obtain ⟨row, hrow, rfl⟩ := Multiset.mem_map.mp hr
    exact ⟨row, hrow, hP⟩

private theorem filter_push_window_bag_err [LawfulDialect D] (env : D.Env) {s ws pks : Schema D}
    (calls : WinCalls D s ws) (pcols : Cols s pks)
    (f : Row D pks → Outcome (Option Bool)) (b : Bag D s)
    (herr : ∃ r ∈ b, f (r.select pcols) = .err)
    (hnd : ¬ ∃ r ∈ b, f (r.select pcols) = .diverge) :
    ((overLists b fun xs =>
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind fun b' =>
      evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)}) = Outcomes.err := by
  ext o
  simp only [Outcomes.err, Set.mem_singleton_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, xs, _, hdiv⟩ | ⟨b', ⟨xs, hxs, hb'⟩, ho⟩)
    · rfl
    · exact absurd hdiv (Outcomes.diverge_not_mem_map (diverge_not_mem_evalWinCalls env (enumRows xs) calls))
    · obtain ⟨wrows, hwrows, rfl⟩ := Outcomes.ok_mem_map.mp hb'
      have hlen := length_of_ok_mem_evalWinCalls hwrows
      rw [enumRows_length] at hlen
      have herr' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err)).mpr
        (hxs.symm ▸ herr)
      have hnd' : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
          f ((Row.split row).1.select pcols) = .diverge :=
        fun h => hnd (hxs ▸ (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge)).mp h)
      dsimp only at ho
      rw [evalBagFilter_singleton] at ho
      simp only [herr', hnd', ↓reduceIte, Outcomes.err, Set.mem_singleton_iff] at ho
      exact ho
  · rintro rfl
    obtain ⟨res, hres⟩ := evalWinCalls_nonempty env (enumRows b.toList) calls
    cases res with
    | err =>
      exact Or.inl ⟨rfl, b.toList, Multiset.coe_toList b, ⟨.err, hres, rfl⟩⟩
    | diverge =>
      exact absurd hres (diverge_not_mem_evalWinCalls env (enumRows b.toList) calls)
    | ok wrows =>
      refine Or.inr (Or.inr ⟨(List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
        ⟨b.toList, Multiset.coe_toList b, Outcomes.ok_mem_map.mpr ⟨wrows, hres, rfl⟩⟩, ?_⟩)
      have hlen := length_of_ok_mem_evalWinCalls hres
      rw [enumRows_length] at hlen
      have herr' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err)).mpr
        ((Multiset.coe_toList b).symm ▸ herr)
      have hnd' : ¬ ∃ row ∈ (List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
          f ((Row.split row).1.select pcols) = .diverge :=
        fun h => hnd ((Multiset.coe_toList b) ▸
          (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge)).mp h)
      dsimp only
      rw [evalBagFilter_singleton]
      simp only [herr', hnd', ↓reduceIte, Outcomes.err, Set.mem_singleton_iff]

private theorem filter_push_window_bag_div [LawfulDialect D] (env : D.Env) {s ws pks : Schema D}
    (calls : WinCalls D s ws) (pcols : Cols s pks)
    (f : Row D pks → Outcome (Option Bool)) (b : Bag D s)
    (hnoerr : ¬ ∃ r ∈ b, f (r.select pcols) = .err)
    (hdiv : ∃ r ∈ b, f (r.select pcols) = .diverge) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ calls.ErrorFree)) :
    Outcomes.Rel g
      ((overLists b fun xs =>
        (evalWinCalls env (enumRows xs) calls).map fun wrows =>
          (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind fun b' =>
        evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)})
      Outcomes.diverge := by
  have hflt : ∀ xs : List (Row D s), (xs : Bag D s) = b → ∀ wrows : List (Row D ws),
      wrows.length = xs.length →
      evalBagFilter (List.zipWith Row.append xs wrows : Bag D (s ++ ws))
        (fun row => {f ((Row.split row).1.select pcols)}) = Outcomes.diverge := by
    intro xs hxs wrows hlen
    rw [evalBagFilter_singleton]
    have h1 : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
        f ((Row.split row).1.select pcols) = .err := by
      rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err), hxs]
      exact hnoerr
    have h2 : ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
        f ((Row.split row).1.select pcols) = .diverge := by
      rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge), hxs]
      exact hdiv
    simp only [h1, h2, ↓reduceIte]
  rcases hg with rfl | ⟨rfl, hcalls⟩
  · intro hne o ho
    rw [Outcomes.diverge, Set.mem_singleton_iff] at ho; subst ho
    obtain ⟨res, hres⟩ := evalWinCalls_nonempty env (enumRows b.toList) calls
    cases res with
    | err => exact absurd (Or.inl ⟨rfl, b.toList, Multiset.coe_toList b, ⟨.err, hres, rfl⟩⟩) hne
    | diverge => exact absurd hres (diverge_not_mem_evalWinCalls env (enumRows b.toList) calls)
    | ok wrows =>
      refine Or.inr (Or.inr ⟨(List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
        ⟨b.toList, Multiset.coe_toList b, Outcomes.ok_mem_map.mpr ⟨wrows, hres, rfl⟩⟩, ?_⟩)
      have hlen := length_of_ok_mem_evalWinCalls hres
      rw [enumRows_length] at hlen
      dsimp only
      rw [hflt b.toList (Multiset.coe_toList b) wrows hlen]; rfl
  · change Outcomes.diverge = _
    ext o
    simp only [Outcomes.diverge, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      obtain ⟨res, hres⟩ := evalWinCalls_nonempty env (enumRows b.toList) calls
      cases res with
      | err => exact absurd hres (hcalls env (enumRows b.toList))
      | diverge => exact absurd hres (diverge_not_mem_evalWinCalls env (enumRows b.toList) calls)
      | ok wrows =>
        refine Or.inr (Or.inr ⟨(List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
          ⟨b.toList, Multiset.coe_toList b, Outcomes.ok_mem_map.mpr ⟨wrows, hres, rfl⟩⟩, ?_⟩)
        have hlen := length_of_ok_mem_evalWinCalls hres
        rw [enumRows_length] at hlen
        dsimp only
        rw [hflt b.toList (Multiset.coe_toList b) wrows hlen]; rfl
    · rintro (⟨rfl, xs, _, herr⟩ | ⟨rfl, _⟩ | ⟨b', ⟨xs, hxs, hb'⟩, ho⟩)
      · exact absurd herr (Outcomes.error_not_mem_map (hcalls env (enumRows xs)))
      · rfl
      · obtain ⟨wrows, hwrows, rfl⟩ := Outcomes.ok_mem_map.mp hb'
        have hlen := length_of_ok_mem_evalWinCalls hwrows
        rw [enumRows_length] at hlen
        dsimp only at ho
        rw [hflt xs hxs wrows hlen, Outcomes.diverge, Set.mem_singleton_iff] at ho
        exact ho

private theorem filter_push_window_bag_lhs_noerr (env : D.Env) {s ws pks : Schema D}
    (calls : WinCalls D s ws) (pcols : Cols s pks)
    (f : Row D pks → Outcome (Option Bool)) (b : Bag D s)
    (herr : ¬ ∃ r ∈ b, f (r.select pcols) = .err)
    (hdiv : ¬ ∃ r ∈ b, f (r.select pcols) = .diverge) :
    ((overLists b fun xs =>
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind fun b' =>
      evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)}) =
    overLists b fun xs =>
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        let keep : Row D s → Bool := fun r => isOkTrue (f (r.select pcols))
        (List.zipWith Row.append (xs.filter keep) (filterWith keep xs wrows) : Bag D (s ++ ws)) := by
  let keep : Row D s → Bool := fun r => isOkTrue (f (r.select pcols))
  rw [bind_overLists]
  ext o
  simp only [overLists, Set.mem_ofPred_eq]
  have hxs_eq : ∀ xs : List (Row D s), (xs : Bag D s) = b →
      ((evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind
          (fun b' => evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)}) =
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append (xs.filter keep) (filterWith keep xs wrows) : Bag D (s ++ ws)) := by
    intro xs hxs
    rw [Outcomes.bind_map]
    ext r
    constructor
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨wrows, hwrows, hr⟩)
      · exact ⟨.err, h1, rfl⟩
      · exact ⟨.diverge, h1, rfl⟩
      · have hlen := length_of_ok_mem_evalWinCalls hwrows
        rw [enumRows_length] at hlen
        have hno : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
            f ((Row.split row).1.select pcols) = .err := by
          rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err), hxs]
          exact herr
        have hnd : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
            f ((Row.split row).1.select pcols) = .diverge := by
          rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge), hxs]
          exact hdiv
        dsimp only at hr
        rw [evalBagFilter_singleton] at hr
        simp only [hno, hnd, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff] at hr
        subst hr
        refine Outcomes.ok_mem_map.mpr ⟨wrows, hwrows, ?_⟩
        change (Multiset.filter (fun row => keep (Row.split row).1 = true)
          (List.zipWith Row.append xs wrows : Bag D (s ++ ws))) = _
        rw [Multiset.filter_coe]
        exact congrArg Multiset.ofList (zipWith_append_filter keep xs wrows)
    · rintro ⟨res, hres, rfl⟩
      cases res with
      | err => exact Or.inl ⟨rfl, hres⟩
      | diverge => exact Or.inr (Or.inl ⟨rfl, hres⟩)
      | ok wrows =>
        have hlen := length_of_ok_mem_evalWinCalls hres
        rw [enumRows_length] at hlen
        have hno : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
            f ((Row.split row).1.select pcols) = .err := by
          rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err), hxs]
          exact herr
        have hnd : ¬ ∃ row ∈ (List.zipWith Row.append xs wrows : Bag D (s ++ ws)),
            f ((Row.split row).1.select pcols) = .diverge := by
          rw [exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge), hxs]
          exact hdiv
        refine Or.inr (Or.inr ⟨wrows, hres, ?_⟩)
        dsimp only
        rw [evalBagFilter_singleton]
        simp only [hno, hnd, ↓reduceIte, Outcomes.pure, Set.mem_singleton_iff, Outcome.map,
          Outcome.ok.injEq]
        change _ = (Multiset.filter (fun row => keep (Row.split row).1 = true)
          (List.zipWith Row.append xs wrows : Bag D (s ++ ws)))
        rw [Multiset.filter_coe]
        simp only [Bool.decide_eq_true]
        exact (congrArg Multiset.ofList (zipWith_append_filter keep xs wrows)).symm
  exact ⟨fun ⟨xs, hxs, ho⟩ => ⟨xs, hxs, hxs_eq xs hxs ▸ ho⟩,
    fun ⟨xs, hxs, ho⟩ => ⟨xs, hxs, (hxs_eq xs hxs).symm ▸ ho⟩⟩

private theorem filter_push_window_bag_subset [LawfulDialect D] (env : D.Env)
    {s ws pks : Schema D} (calls : WinCalls D s ws) (pcols : Cols s pks)
    (hp : ∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true)
    (keep : Row D s → Bool)
    (hconst : ∀ r₁ r₂ : Row D s,
      Row.key (r₁.select pcols) = Row.key (r₂.select pcols) → keep r₁ = keep r₂)
    (b : Bag D s)
    (hnoerr : .err ∉ (overLists b fun xs =>
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append (xs.filter keep) (filterWith keep xs wrows) : Bag D (s ++ ws)))) :
    (overLists (b.filter fun r => keep r = true) fun xsKeep =>
      (evalWinCalls env (enumRows xsKeep) calls).map fun wrows =>
        (List.zipWith Row.append xsKeep wrows : Bag D (s ++ ws))) ⊆
    (overLists b fun xs =>
      (evalWinCalls env (enumRows xs) calls).map fun wrows =>
        (List.zipWith Row.append (xs.filter keep) (filterWith keep xs wrows) : Bag D (s ++ ws))) := by
  let bDrop : Bag D s := b.filter fun r => keep r ≠ true
  intro o ho
  obtain ⟨xsKeep, hxsKeep, ho'⟩ := ho
  let xs := xsKeep ++ bDrop.toList
  have hxs : (xs : Bag D s) = b := by
    simp only [xs, ← Multiset.coe_add, hxsKeep, Multiset.coe_toList, bDrop,
      Multiset.filter_add_not]
  have hxs_filt : xs.filter keep = xsKeep := by
    simp only [xs, List.filter_append]
    have hK : xsKeep.filter keep = xsKeep := List.filter_eq_self.mpr fun r hr => by
      have : r ∈ b.filter (fun r => keep r = true) := hxsKeep ▸ Multiset.mem_coe.mpr hr
      exact (Multiset.mem_filter.mp this).2
    have hD : bDrop.toList.filter keep = [] := List.filter_eq_nil_iff.mpr fun r hr hkr => by
      have : r ∈ bDrop := Multiset.mem_toList.mp hr
      exact (Multiset.mem_filter.mp this).2 hkr
    rw [hK, hD, List.append_nil]
  obtain ⟨_, hbwd, herr_bwd⟩ := evalWinCalls_filter_rel env keep xs calls pcols hp hconst
  rw [hxs_filt] at hbwd herr_bwd
  have hnoerr_xs : .err ∉ evalWinCalls env (enumRows xs) calls := fun h =>
    hnoerr ⟨xs, hxs, ⟨.err, h, rfl⟩⟩
  obtain ⟨r, hr, rfl⟩ := ho'
  cases r with
  | err => exact absurd (herr_bwd hr) hnoerr_xs
  | diverge => exact absurd hr (diverge_not_mem_evalWinCalls env (enumRows xsKeep) calls)
  | ok wrowsKeep =>
    obtain ⟨wrows, hwrows, hfilt_w⟩ := hbwd hnoerr_xs wrowsKeep hr
    refine ⟨xs, hxs, Outcomes.ok_mem_map.mpr ⟨wrows, hwrows, ?_⟩⟩
    rw [hxs_filt, hfilt_w]

/-- Shared proof for `filter_push_window` and `filter_push_window_equiv` on a
fixed input bag `b`. -/
private theorem filter_push_window_bag [LawfulDialect D] (env : D.Env) {s ws pks : Schema D}
    (calls : WinCalls D s ws) (pcols : Cols s pks)
    (hp : ∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true)
    (f : Row D pks → Outcome (Option Bool))
    (hf_key : ∀ kv₁ kv₂ : Row D pks, Row.key kv₁ = Row.key kv₂ → f kv₁ = f kv₂)
    (b : Bag D s) {g : Guarantee}
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ calls.ErrorFree)) :
    Outcomes.Rel g
      ((overLists b fun xs =>
        (evalWinCalls env (enumRows xs) calls).map fun wrows =>
          (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind fun b' =>
        evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)})
      ((evalBagFilter b fun r => {f (r.select pcols)}).bind fun bKeep =>
        overLists bKeep fun xsKeep =>
          (evalWinCalls env (enumRows xsKeep) calls).map fun wrows =>
            (List.zipWith Row.append xsKeep wrows : Bag D (s ++ ws))) := by
  by_cases herr : ∃ r ∈ b, f (r.select pcols) = .err
  · by_cases hdiv : ∃ r ∈ b, f (r.select pcols) = .diverge
    · rw [evalBagFilter_singleton]
      simp only [herr, hdiv, ↓reduceIte]
      have hbindED : ({.err, .diverge} : Outcomes (Bag D s)).bind (fun bKeep =>
          overLists bKeep fun xsKeep =>
            (evalWinCalls env (enumRows xsKeep) calls).map fun wrows =>
              (List.zipWith Row.append xsKeep wrows : Bag D (s ++ ws))) = {.err, .diverge} := by
        ext o; constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, (h | h), _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · cases h
          · cases h
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      rw [hbindED]
      have herrL : .err ∈ (overLists b fun xs =>
          (evalWinCalls env (enumRows xs) calls).map fun wrows =>
            (List.zipWith Row.append xs wrows : Bag D (s ++ ws))).bind fun b' =>
          evalBagFilter b' fun row => {f ((Row.split row).1.select pcols)} := by
        obtain ⟨res, hres⟩ := evalWinCalls_nonempty env (enumRows b.toList) calls
        cases res with
        | err => exact Or.inl ⟨rfl, b.toList, Multiset.coe_toList b, ⟨.err, hres, rfl⟩⟩
        | diverge =>
          exact absurd hres (diverge_not_mem_evalWinCalls env (enumRows b.toList) calls)
        | ok wrows =>
          refine Or.inr (Or.inr ⟨(List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
            ⟨b.toList, Multiset.coe_toList b, Outcomes.ok_mem_map.mpr ⟨wrows, hres, rfl⟩⟩, ?_⟩)
          have hlen := length_of_ok_mem_evalWinCalls hres
          rw [enumRows_length] at hlen
          have herr' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err)).mpr
            ((Multiset.coe_toList b).symm ▸ herr)
          have hdiv' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge)).mpr
            ((Multiset.coe_toList b).symm ▸ hdiv)
          dsimp only; rw [evalBagFilter_singleton]; simp only [herr', hdiv', ↓reduceIte]
          exact Or.inl rfl
      rcases hg with rfl | ⟨rfl, hcalls⟩
      · exact fun hnoerr => absurd herrL hnoerr
      · change ({.err, .diverge} : Outcomes (Bag D (s ++ ws))) = _
        ext o; constructor
        · rintro (rfl | rfl)
          · exact herrL
          · obtain ⟨res, hres⟩ := evalWinCalls_nonempty env (enumRows b.toList) calls
            cases res with
            | err => exact absurd hres (hcalls env (enumRows b.toList))
            | diverge =>
              exact absurd hres (diverge_not_mem_evalWinCalls env (enumRows b.toList) calls)
            | ok wrows =>
              refine Or.inr (Or.inr ⟨(List.zipWith Row.append b.toList wrows : Bag D (s ++ ws)),
                ⟨b.toList, Multiset.coe_toList b, Outcomes.ok_mem_map.mpr ⟨wrows, hres, rfl⟩⟩, ?_⟩)
              have hlen := length_of_ok_mem_evalWinCalls hres
              rw [enumRows_length] at hlen
              have herr' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err)).mpr
                ((Multiset.coe_toList b).symm ▸ herr)
              have hdiv' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge)).mpr
                ((Multiset.coe_toList b).symm ▸ hdiv)
              dsimp only; rw [evalBagFilter_singleton]; simp only [herr', hdiv', ↓reduceIte]
              exact Or.inr rfl
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b', ⟨xs, hxs, hb'⟩, ho⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · obtain ⟨wrows, hwrows, rfl⟩ := Outcomes.ok_mem_map.mp hb'
            have hlen := length_of_ok_mem_evalWinCalls hwrows
            rw [enumRows_length] at hlen
            have herr' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .err)).mpr
              (hxs.symm ▸ herr)
            have hdiv' := (exists_zipWith_append_iff hlen (fun r => f (r.select pcols) = .diverge)).mpr
              (hxs.symm ▸ hdiv)
            dsimp only at ho; rw [evalBagFilter_singleton] at ho
            simp only [herr', hdiv', ↓reduceIte] at ho
            exact ho
    · rw [filter_push_window_bag_err env calls pcols f b herr hdiv, evalBagFilter_singleton]
      simp only [herr, hdiv, ↓reduceIte, Outcomes.bind_err]
      exact Outcomes.Rel.refl g _
  · by_cases hdiv : ∃ r ∈ b, f (r.select pcols) = .diverge
    · rw [evalBagFilter_singleton]
      simp only [herr, hdiv, ↓reduceIte, Outcomes.bind_diverge]
      exact filter_push_window_bag_div env calls pcols f b herr hdiv hg
    · let keep : Row D s → Bool := fun r => isOkTrue (f (r.select pcols))
      have hconst : ∀ r₁ r₂ : Row D s,
          Row.key (r₁.select pcols) = Row.key (r₂.select pcols) → keep r₁ = keep r₂ :=
        fun r₁ r₂ hk => congrArg isOkTrue (hf_key _ _ hk)
      rw [filter_push_window_bag_lhs_noerr env calls pcols f b herr hdiv, evalBagFilter_singleton]
      simp only [herr, hdiv, ↓reduceIte, Outcomes.bind_pure]
      rcases hg with rfl | ⟨rfl, hcalls⟩
      · exact fun hnoerr => filter_push_window_bag_subset env calls pcols hp keep hconst b hnoerr
      · apply Set.Subset.antisymm
        · exact filter_push_window_bag_subset env calls pcols hp keep hconst b
            (error_not_mem_overLists fun xs =>
              Outcomes.error_not_mem_map (hcalls env (enumRows xs)))
        · intro o ho
          obtain ⟨xs, hxs, r, hr, rfl⟩ := ho
          cases r with
          | err => exact absurd hr (hcalls env (enumRows xs))
          | diverge => exact absurd hr (diverge_not_mem_evalWinCalls env (enumRows xs) calls)
          | ok wrows =>
            have hxsKeep : (xs.filter keep : Bag D s) = b.filter fun r => keep r = true := by
              rw [← hxs, Multiset.filter_coe]
              simp only [Bool.decide_eq_true]
            obtain ⟨hfwd, _, _⟩ := evalWinCalls_filter_rel env keep xs calls pcols hp hconst
            exact ⟨xs.filter keep, hxsKeep,
              Outcomes.ok_mem_map.mpr ⟨filterWith keep xs wrows, hfwd wrows hr, rfl⟩⟩

/-- Shared proof for `filter_push_window` and `filter_push_window_equiv`. -/
private theorem filter_push_window_rel [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ws pks : Schema D} {g : Guarantee} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (pcols : Cols s pks) (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (hp : ∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true)
    (hrk : ePart.RespectsKeys C) (hbool : D.keyIsId D.boolTy = true)
    (hdet : ePart.Deterministic C)
    (hg : g = .refinesRemoveErr ∨ (g = .equiv ∧ calls.ErrorFree)) :
    Rel g C
      (.filter (.window p calls)
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl)))
      (.window (.filter p (ePart.rename (Ren.mapHead pcols.get))) calls) := by
  intro M hM ρ
  obtain ⟨f, hf⟩ := exists_det_truthOf M ρ ePart fun kv => hdet M hM (.row kv ρ)
  have hf_key := det_truth_respectsKeys hM ρ ePart hrk hbool f hf
  simp only [eval, Outcomes.bind_assoc]
  refine Outcomes.Rel.bind (Outcomes.Rel.refl g _) fun b => ?_
  have hL : (fun row : Row D (s ++ ws) =>
      (evalE M (.row row ρ)
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl))).map truthOf) =
      fun row => {f ((Row.split row).1.select pcols)} := by
    funext row
    rw [evalE_rename_pcols_inl, hf]
  have hR : (fun r : Row D s =>
      (evalE M (.row r ρ) (ePart.rename (Ren.mapHead pcols.get))).map truthOf) =
      fun r => {f (r.select pcols)} := by
    funext r
    rw [evalE_rename_pcols, hf]
  rw [hL, hR]
  exact filter_push_window_bag M.env calls pcols hp f hf_key b hg

/-- Pushing a filter on common `PARTITION BY` columns below a window node
refines the original up to error removal when the predicate respects grouping
keys, is deterministic, and Boolean keys are injective (dropped partitions no
longer evaluate the window calls). -/
theorem filter_push_window [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s ws pks : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (pcols : Cols s pks) (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (hp : ∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true)
    (hrk : ePart.RespectsKeys C) (hbool : D.keyIsId D.boolTy = true)
    (hdet : ePart.Deterministic C) :
    RefinesRemoveErr C
      (.filter (.window p calls)
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl)))
      (.window (.filter p (ePart.rename (Ren.mapHead pcols.get))) calls) :=
  filter_push_window_rel p calls pcols ePart hp hrk hbool hdet (Or.inl rfl)

/-- Pushing a filter on common `PARTITION BY` columns below a window node is
equivalent to the original when the window calls cannot fail, the predicate
respects grouping keys, is deterministic, and Boolean keys are injective. -/
theorem filter_push_window_equiv [LawfulDialect D] (C : List (Constraint D)) {Γ : Ctx D}
    {s ws pks : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws)
    (pcols : Cols s pks) (ePart : Expr D (.row pks :: Γ) D.boolTy)
    (hp : ∀ {t : D.Ty} (i : Col pks t), calls.allPartitionsContain (pcols.get i) = true)
    (hrk : ePart.RespectsKeys C) (hbool : D.keyIsId D.boolTy = true)
    (hdet : ePart.Deterministic C) (hcalls : calls.ErrorFree) :
    Equiv C
      (.filter (.window p calls)
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl)))
      (.window (.filter p (ePart.rename (Ren.mapHead pcols.get))) calls) :=
  filter_push_window_rel p calls pcols ePart hp hrk hbool hdet (Or.inr ⟨rfl, hcalls⟩)

/-- `filterPushWindow` is sound (`filter_push_window`, `filter_push_window_equiv`). -/
theorem filterPushWindow_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : filterPushWindow p = some (q, g)) : Rel g C p q := by
  cases p with
  | filter inner e =>
    cases inner with
    | window p₀ calls =>
      simp only [filterPushWindow] at h
      split at h
      · rename_i eIn heIn
        split at h
        · rename_i ePart hePart
          split at h
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hrk, hbool⟩, hdet⟩ := hcond
            let pcols := (Cols.filterPred _ fun c => calls.allPartitionsContain c).2
            have hren_in : ePart.rename (Ren.mapHead pcols.get) = eIn :=
              Expr.rename_renameOpt
                (PRen.mapHead_rightInv fun c c' hc => cols_get_of_findCol pcols c hc) eIn hePart
            have hren_out : eIn.rename (Ren.mapHead Col.inl) = e :=
              Expr.rename_renameOpt
                (PRen.mapHead_rightInv fun c c' hc => Col.inl_of_dropRight c hc) e heIn
            rw [← hren_out, ← hren_in]
            have hp : ∀ {t : D.Ty} (i : Col _ t), calls.allPartitionsContain (pcols.get i) = true :=
              fun i => cols_filterPred_spec _ (fun c => calls.allPartitionsContain c) i
            by_cases hef : calls.errorFree = true
            · simp only [hef, ↓reduceIte]
              exact filter_push_window_equiv C p₀ calls pcols ePart hp
                (Expr.respectsKeys_sound hrk) hbool (Expr.deterministic_sound hdet)
                (WinCalls.errorFree_sound hef)
            · simp only [hef, Bool.false_eq_true, ↓reduceIte]
              exact filter_push_window C p₀ calls pcols ePart hp
                (Expr.respectsKeys_sound hrk) hbool (Expr.deterministic_sound hdet)
          · cases h
        · cases h
      · cases h
    | _ => cases h
  | _ => cases h

/-! ## Non-vacuity examples -/

section Examples

/-- Concrete example: `window_nil` on a base table. -/
example (t : Table D) :
    Equiv (Γ := []) [] (.window (.scan t) .nil) (.project (.scan t) (Cols.id t.schema).toExprsNil) :=
  window_nil [] (.scan t)

/-- Concrete example: `window_empty` with `row_number() OVER ()`. -/
example (s : Schema D) :
    Equiv (Γ := []) []
      (.window (.values (.nil : Rows D [] s))
        (.cons ⟨.rowNumber, [], .nil, [], .rows .unboundedPreceding .currentRow⟩ .nil))
      (.values .nil) :=
  window_empty [] _

/-- Concrete example: `project_drop_window` projecting the input column past a
window call. -/
example [LawfulDialect D] (u : D.Ty) :
    let t : Table D := ⟨"t", [u]⟩
    let call : WinCall D [u] D.rankTy :=
      ⟨.rowNumber, [], .nil, [], .rows .unboundedPreceding .currentRow⟩
    let es : Exprs D [.row [u]] [u] := .cons (.var (.here .here)) .nil
    RefinesRemoveErr (Γ := []) []
      (.project (.window (.scan t) (.cons call .nil)) (es.rename (Ren.mapHead Col.inl)))
      (.project (.scan t) es) :=
  project_drop_window [] (.scan ⟨"t", [u]⟩) _ _

/-- Concrete example: `project_drop_window_equiv` with error-free `row_number()`. -/
example [LawfulDialect D] (u : D.Ty) :
    let t : Table D := ⟨"t", [u]⟩
    let call : WinCall D [u] D.rankTy :=
      ⟨.rowNumber, [], .nil, [], .rows .unboundedPreceding .currentRow⟩
    let es : Exprs D [.row [u]] [u] := .cons (.var (.here .here)) .nil
    Equiv (Γ := []) []
      (.project (.window (.scan t) (.cons call .nil)) (es.rename (Ren.mapHead Col.inl)))
      (.project (.scan t) es) :=
  project_drop_window_equiv [] (.scan ⟨"t", [u]⟩) _ _ (WinCalls.errorFree_sound rfl)

/-- Concrete example: `filter_push_window` pushing `col 0 IS NULL` past
`row_number() OVER (PARTITION BY col 0)`. -/
example [LawfulDialect D] (u : D.Ty) (hbool : D.keyIsId D.boolTy = true) :
    let t : Table D := ⟨"t", [u]⟩
    let pcols : Cols [u] [u] := .cons .here .nil
    let call : WinCall D [u] D.rankTy :=
      ⟨.rowNumber, [u], pcols, [], .rows .unboundedPreceding .currentRow⟩
    let ePart : Expr D [.row [u]] D.boolTy := .isNull (.var (.here .here))
    RefinesRemoveErr (Γ := []) []
      (.filter (.window (.scan t) (.cons call .nil))
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl)))
      (.window (.filter (.scan t) (ePart.rename (Ren.mapHead pcols.get))) (.cons call .nil)) :=
  filter_push_window [] (.scan ⟨"t", [u]⟩) _ _ _ (fun i => by cases i with | here => rfl | there j => cases j)
    (Expr.respectsKeys_sound rfl) hbool (Expr.deterministic_sound rfl)

/-- Concrete example: `filter_push_window_equiv` pushing `col 0 IS NULL` past
error-free `row_number() OVER (PARTITION BY col 0)`. -/
example [LawfulDialect D] (u : D.Ty) (hbool : D.keyIsId D.boolTy = true) :
    let t : Table D := ⟨"t", [u]⟩
    let pcols : Cols [u] [u] := .cons .here .nil
    let call : WinCall D [u] D.rankTy :=
      ⟨.rowNumber, [u], pcols, [], .rows .unboundedPreceding .currentRow⟩
    let ePart : Expr D [.row [u]] D.boolTy := .isNull (.var (.here .here))
    Equiv (Γ := []) []
      (.filter (.window (.scan t) (.cons call .nil))
        ((ePart.rename (Ren.mapHead pcols.get)).rename (Ren.mapHead Col.inl)))
      (.window (.filter (.scan t) (ePart.rename (Ren.mapHead pcols.get))) (.cons call .nil)) :=
  filter_push_window_equiv [] (.scan ⟨"t", [u]⟩) _ _ _ (fun i => by cases i with | here => rfl | there j => cases j)
    (Expr.respectsKeys_sound rfl) hbool (Expr.deterministic_sound rfl)
    (WinCalls.errorFree_sound rfl)

end Examples

/-! ## `window_unique_drop_order` and `window_unique_drop_partition` -/

/-- On a singleton partition `[x]`, `evalWinPart` depends only on `call.fn` and
`call.frame` (independent of `call.orderBy` and `call.partitionBy`). -/
private theorem evalWinPart_singleton (env : D.Env) {s : Schema D} {ret : D.Ty}
    (c₁ c₂ : WinCall D s ret) (hfn : c₁.fn = c₂.fn) (hframe : c₁.frame = c₂.frame)
    (x : Nat × Row D s) :
    evalWinPart env c₁ [x] = evalWinPart env c₂ [x] := by
  have hsorted : ∀ (l : List (Nat × Row D s)),
      (l : Multiset (Nat × Row D s)) = ([x] : Multiset (Nat × Row D s)) ↔ l = [x] := by
    intro l
    constructor
    · intro h
      have hlen : l.length = 1 := by
        simpa only [Multiset.coe_card, List.length_singleton] using congrArg Multiset.card h
      cases l with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons a tl =>
        cases tl with
        | nil =>
          have hmem : a ∈ ([x] : List (Nat × Row D s)) := by
            rw [← Multiset.mem_coe, ← h, Multiset.mem_coe]; exact List.mem_cons_self
          simp only [List.mem_singleton] at hmem
          subst hmem; rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
    · rintro rfl; rfl
  ext o
  simp only [evalWinPart, Set.mem_ofPred_eq, hsorted]
  constructor
  · rintro ⟨_, rfl, _, rfl⟩
    refine ⟨[x], rfl, List.pairwise_singleton _ _, ?_⟩
    simp only [evalWinPartition, groupPeerRuns, groupPeerRunsAux, List.reverse_singleton,
      evalWinPartition.evalRuns, evalWinPartition.evalRun, hfn, hframe]
  · rintro ⟨_, rfl, _, rfl⟩
    refine ⟨[x], rfl, List.pairwise_singleton _ _, ?_⟩
    simp only [evalWinPartition, groupPeerRuns, groupPeerRunsAux, List.reverse_singleton,
      evalWinPartition.evalRuns, evalWinPartition.evalRun, hfn, hframe]

private theorem list_filter_eq_singleton_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a : α}, a ∈ xs →
      xs.filter (fun x => f x == f a) = [a]
  | [], _, _, ha => nomatch ha
  | x :: xs, hnd, a, ha => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [List.filter_cons_of_pos (p := fun x => f x == f a) (beq_self_eq_true _)]
      simp only [List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy hfy
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, eq_of_beq hfy⟩)
    · have hne : (f x == f a) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hfx
        exact hnd.1 (List.mem_map.mpr ⟨a, hmem, hfx.symm⟩)
      rw [List.filter_cons_of_neg (p := fun x => f x == f a)
        (by simp only [hne, Bool.false_eq_true, not_false_eq_true])]
      exact list_filter_eq_singleton_of_nodup_map f hnd.2 hmem

private theorem eraseDupsBy_loop_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs acc : List α), xs.Nodup → (∀ x ∈ xs, x ∉ acc) →
      List.eraseDupsBy.loop (fun a b => a == b) xs acc = acc.reverse ++ xs
  | [], acc, _, _ => by simp only [List.eraseDupsBy.loop, List.append_nil]
  | x :: xs, acc, hnd, hdisj => by
    simp only [List.nodup_cons] at hnd
    have hnot : (acc.any fun b => x == b) = false := by
      simp only [List.any_eq_false]
      intro b hb heq
      exact hdisj x List.mem_cons_self (eq_of_beq heq ▸ hb)
    simp only [List.eraseDupsBy.loop, hnot]
    rw [eraseDupsBy_loop_of_nodup xs (x :: acc) hnd.2 fun y hy hmem => by
      rcases List.mem_cons.mp hmem with rfl | hacc
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hacc]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem list_eraseDupsBy_eq_self {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) : xs.eraseDups = xs := by
  simpa only [List.eraseDups, List.eraseDupsBy, List.reverse_nil, List.nil_append] using
    eraseDupsBy_loop_of_nodup xs [] hnd (fun _ _ h => nomatch h)

private theorem evalListMap_map {α β γ : Type} (f : α → β) (g : β → Outcomes γ) :
    ∀ xs : List α, evalListMap (xs.map f) g = evalListMap xs (fun x => g (f x))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, evalListMap, evalListMap_map f g xs]

private theorem evalListMap_congr_mem {α β : Type} {f g : α → Outcomes β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → evalListMap xs f = evalListMap xs g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [evalListMap, h x List.mem_cons_self,
      evalListMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- When `call.partitionBy` is a unique key on `b`, `evalWinCall` evaluates
each row of `indexed` as a singleton partition `[x]`. -/
private theorem evalWinCall_of_uniqueOn (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) {b : Bag D s} {indexed : List (Nat × Row D s)}
    (hidx : (indexed.map Prod.snd : Bag D s) = b)
    (huniq : (b.map fun r => Row.key (r.select call.partitionBy)).Nodup) :
    evalWinCall env call indexed =
      (evalListMap indexed fun x => evalWinPart env call [x]).map fun parts =>
        attachWinCol indexed parts.flatten := by
  have hnd : (indexed.map fun (_, r) => Row.key (r.select call.partitionBy)).Nodup := by
    have h1 : (b.map (fun r => Row.key (r.select call.partitionBy))).Nodup := huniq
    rw [← hidx, Multiset.map_coe, Multiset.coe_nodup, List.map_map] at h1
    exact h1
  simp only [evalWinCall]
  have herase : (indexed.map fun (_, r) => Row.key (r.select call.partitionBy)).eraseDups =
      indexed.map fun (_, r) => Row.key (r.select call.partitionBy) :=
    list_eraseDupsBy_eq_self hnd
  rw [herase, evalListMap_map]
  congr 1
  refine evalListMap_congr_mem fun x hx => ?_
  have hflt := list_filter_eq_singleton_of_nodup_map
    (fun (p : Nat × Row D s) => Row.key (p.2.select call.partitionBy)) hnd hx
  rw [hflt]

/-- If both `c₁.partitionBy` and `c₂.partitionBy` are unique keys on `b`, and
`c₁` and `c₂` have the same `fn` and `frame`, then they have identical
`evalWinCall` outcomes on any `indexed` presentation of `b`. -/
private theorem evalWinCall_eq_of_uniqueOn (env : D.Env) {s : Schema D} {ret : D.Ty}
    (c₁ c₂ : WinCall D s ret) {b : Bag D s} {indexed : List (Nat × Row D s)}
    (hidx : (indexed.map Prod.snd : Bag D s) = b)
    (huniq₁ : (b.map fun r => Row.key (r.select c₁.partitionBy)).Nodup)
    (huniq₂ : (b.map fun r => Row.key (r.select c₂.partitionBy)).Nodup)
    (hfn : c₁.fn = c₂.fn) (hframe : c₁.frame = c₂.frame) :
    evalWinCall env c₁ indexed = evalWinCall env c₂ indexed := by
  rw [evalWinCall_of_uniqueOn env c₁ hidx huniq₁,
      evalWinCall_of_uniqueOn env c₂ hidx huniq₂]
  congr 1
  exact evalListMap_congr_mem fun x _ => evalWinPart_singleton env c₁ c₂ hfn hframe x

private theorem evalWinCalls_dropUniqueOrder [LawfulDialect D] (env : D.Env)
    {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {M : Model D} (hM : M ⊨ C) {ρ : Valuation D Γ}
    (p : Plan D Γ s) {b : Bag D s} (hb : .ok b ∈ eval M ρ p)
    {indexed : List (Nat × Row D s)} (hidx : (indexed.map Prod.snd : Bag D s) = b) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    evalWinCalls env indexed calls = evalWinCalls env indexed (calls.dropUniqueOrder p C)
  | _, .nil => rfl
  | _, .cons c cs => by
    simp only [WinCalls.dropUniqueOrder, evalWinCalls,
      evalWinCalls_dropUniqueOrder env hM p hb hidx cs]
    cases hc : c.canDropOrder p C with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      simp only [WinCall.canDropOrder, Bool.and_eq_true] at hc
      have huniq : (b.map fun r => Row.key (r.select c.partitionBy)).Nodup :=
        Plan.uniqueKeys_sound hc.2 M hM ρ b hb
      rw [evalWinCall_eq_of_uniqueOn env c { c with orderBy := [] } hidx huniq huniq rfl rfl]

/-- Dropping `ORDER BY` on window calls whose `PARTITION BY` is a unique key of
`p` under `C` is unconditionally `Equiv`. -/
theorem window_unique_drop_order [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ws : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws) :
    Equiv C (.window p calls) (.window p (calls.dropUniqueOrder p C)) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  refine Outcomes.bind_congr_mem fun b hb => ?_
  ext o
  simp only [overLists, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨xs, hxs, ho⟩ <;> refine ⟨xs, hxs, ?_⟩
  · have hidx : ((enumRows xs).map Prod.snd : Bag D s) = b := by
      rw [enumRows_map_snd]; exact hxs
    rwa [← evalWinCalls_dropUniqueOrder M.env hM p hb hidx calls] at ho
  · have hidx : ((enumRows xs).map Prod.snd : Bag D s) = b := by
      rw [enumRows_map_snd]; exact hxs
    rwa [evalWinCalls_dropUniqueOrder M.env hM p hb hidx calls] at ho

/-- Soundness of `windowUniqueDropOrder`. -/
theorem windowUniqueDropOrder_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : windowUniqueDropOrder C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | window p' calls =>
    simp only [windowUniqueDropOrder] at h
    cases hd : calls.hasDroppableOrder p' C with
    | false => simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true =>
      simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact window_unique_drop_order p' calls
  | _ => cases h

private theorem evalWinCalls_shrinkUniquePartition [LawfulDialect D] (env : D.Env)
    {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {M : Model D} (hM : M ⊨ C) {ρ : Valuation D Γ}
    (p : Plan D Γ s) {b : Bag D s} (hb : .ok b ∈ eval M ρ p)
    {indexed : List (Nat × Row D s)} (hidx : (indexed.map Prod.snd : Bag D s) = b) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    evalWinCalls env indexed calls = evalWinCalls env indexed (calls.shrinkUniquePartition p C)
  | _, .nil => rfl
  | _, .cons c cs => by
    simp only [WinCalls.shrinkUniquePartition, WinCalls.shrinkUniquePartitionAux, evalWinCalls]
    rw [evalWinCalls_shrinkUniquePartition env hM p hb hidx cs]
    simp only [WinCalls.shrinkUniquePartition, WinCall.shrinkUniquePartitionStep]
    by_cases hu : p.uniqueKeys C c.partitionBy = true
    · simp only [hu, ↓reduceIte]
      by_cases hs : (p.uniqueKeys C (Cols.shrinkUniqueAux p C .nil c.partitionBy).2 &&
          (Cols.shrinkUniqueAux p C .nil c.partitionBy).1.length < c.partSchema.length) = true
      · simp only [hs, ↓reduceIte]
        simp only [Bool.and_eq_true] at hs
        have huniq₁ : (b.map fun r => Row.key (r.select c.partitionBy)).Nodup :=
          Plan.uniqueKeys_sound hu M hM ρ b hb
        have huniq₂ : (b.map fun r => Row.key (r.select
            (Cols.shrinkUniqueAux p C .nil c.partitionBy).2)).Nodup :=
          Plan.uniqueKeys_sound hs.1 M hM ρ b hb
        rw [evalWinCall_eq_of_uniqueOn env c
          { c with partSchema := (Cols.shrinkUniqueAux p C .nil c.partitionBy).1,
                   partitionBy := (Cols.shrinkUniqueAux p C .nil c.partitionBy).2 }
          hidx huniq₁ huniq₂ rfl rfl]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]

/-- Shrinking redundant `PARTITION BY` columns on window calls when a strictly
smaller subset is already a unique key of `p` under `C` is unconditionally
`Equiv`. -/
theorem window_unique_drop_partition [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s ws : Schema D} (p : Plan D Γ s) (calls : WinCalls D s ws) :
    Equiv C (.window p calls) (.window p (calls.shrinkUniquePartition p C)) := by
  intro M hM ρ
  simp only [Outcomes.Rel, eval]
  refine Outcomes.bind_congr_mem fun b hb => ?_
  ext o
  simp only [overLists, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨xs, hxs, ho⟩ <;> refine ⟨xs, hxs, ?_⟩
  · have hidx : ((enumRows xs).map Prod.snd : Bag D s) = b := by
      rw [enumRows_map_snd]; exact hxs
    rwa [← evalWinCalls_shrinkUniquePartition M.env hM p hb hidx calls] at ho
  · have hidx : ((enumRows xs).map Prod.snd : Bag D s) = b := by
      rw [enumRows_map_snd]; exact hxs
    rwa [evalWinCalls_shrinkUniquePartition M.env hM p hb hidx calls] at ho

/-- Soundness of `windowUniqueDropPartition`. -/
theorem windowUniqueDropPartition_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : windowUniqueDropPartition C p = some (q, g)) :
    Rel g C p q := by
  cases p with
  | window p' calls =>
    simp only [windowUniqueDropPartition] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact window_unique_drop_partition p' calls
    · cases h
  | _ => cases h

/-- Concrete non-vacuity example for `window_unique_drop_order`: on a table with
a `NULLS NOT DISTINCT` unique key on col 0, `ORDER BY col 1` inside
`OVER (PARTITION BY col 0 ORDER BY col 1)` drops cleanly to `orderBy := []`. -/
example [LawfulDialect D] (u : D.Ty) :
    let t : Table D := ⟨"t", [u, u]⟩
    let C : List (Constraint D) := [.unique t (.cons .here .nil) true]
    let call : WinCall D [u, u] D.rankTy :=
      ⟨.rowNumber, [u], .cons .here .nil, [⟨u, .there .here, true, false⟩],
        .rows .unboundedPreceding .currentRow⟩
    let dropped : WinCall D [u, u] D.rankTy :=
      ⟨.rowNumber, [u], .cons .here .nil, [],
        .rows .unboundedPreceding .currentRow⟩
    Equiv (Γ := []) C
      (.window (.scan t) (.cons call .nil))
      (.window (.scan t) (.cons dropped .nil)) := by
  intro t C call dropped
  have h := window_unique_drop_order (D := D) (C := C) (Plan.scan (Γ := []) t) (.cons call .nil)
  simpa [WinCalls.dropUniqueOrder, WinCall.canDropOrder, Plan.uniqueKeys,
    Constraint.tableHasUnique, Cols.subset, Cols.contains, Col.sameAs,
    dropped, call, t, C] using h

/-- Concrete non-vacuity example for `window_unique_drop_partition`: on a table
with a `NULLS NOT DISTINCT` unique key on col 0, `PARTITION BY col 0, col 1`
shrinks to `PARTITION BY col 0`. -/
example [LawfulDialect D] (u : D.Ty) :
    let t : Table D := ⟨"t", [u, u]⟩
    let C : List (Constraint D) := [.unique t (.cons .here .nil) true]
    let call : WinCall D [u, u] D.rankTy :=
      ⟨.rowNumber, [u, u], .cons .here (.cons (.there .here) .nil), [],
        .rows .unboundedPreceding .currentRow⟩
    let shrunk : WinCall D [u, u] D.rankTy :=
      ⟨.rowNumber, [u], .cons .here .nil, [],
        .rows .unboundedPreceding .currentRow⟩
    Equiv (Γ := []) C
      (.window (.scan t) (.cons call .nil))
      (.window (.scan t) (.cons shrunk .nil)) := by
  intro t C call shrunk
  have h := window_unique_drop_partition (D := D) (C := C) (Plan.scan (Γ := []) t) (.cons call .nil)
  have hEq : (WinCalls.cons call .nil).shrinkUniquePartition (Plan.scan (Γ := []) t) C =
      .cons shrunk .nil := by
    have huniq0 : (Plan.scan (Γ := []) t).uniqueKeys C (.cons .here .nil) = true := by
      simp [Plan.uniqueKeys, Constraint.tableHasUnique, Cols.subset, Cols.contains, Col.sameAs, t, C]
    have huniq1 : (Plan.scan (Γ := []) t).uniqueKeys C (.cons (.there .here) .nil) = false := by
      simp [Plan.uniqueKeys, Constraint.tableHasUnique, Cols.subset, Cols.contains, Col.sameAs, t, C]
    have huniq01 : (Plan.scan (Γ := []) t).uniqueKeys C (.cons .here (.cons (.there .here) .nil)) = true := by
      simp [Plan.uniqueKeys, Constraint.tableHasUnique, Cols.subset, Cols.contains, Col.sameAs, t, C]
    have hshrunk : Cols.shrinkUniqueAux (Plan.scan (Γ := []) t) C .nil call.partitionBy =
        ⟨[u], .cons .here .nil⟩ := by
      simp [Cols.shrinkUniqueAux, Cols.concat, huniq0, huniq1, call]
    simp only [WinCalls.shrinkUniquePartition, WinCalls.shrinkUniquePartitionAux,
      WinCall.shrinkUniquePartitionStep]
    rw [hshrunk]
    simp [huniq0, huniq01, call, shrunk]
  rw [hEq] at h
  exact h

end Sqlemma

