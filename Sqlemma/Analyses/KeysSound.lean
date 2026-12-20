module

public import Sqlemma.Analyses.ErrorFreeSound
public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Static
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.ExecSound
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.Outcomes

/-!
# Soundness of `respectsKeys` and `deterministic`

* `Expr.respectsKeys_sound`, `Exprs.respectsKeys_sound`: the `respectsKeys`
  analysis of `Analyses/Static.lean` implies `Expr.RespectsKeys` and
  `Exprs.RespectsKeys` (`Analyses/Property.lean`, `SPEC.md` §5.1, §7).
* `Expr.deterministic_sound`, `Exprs.deterministic_sound`,
  `Plan.deterministic_sound`: the `deterministic` analyses of
  `Analyses/Static.lean` imply `Expr.Deterministic`, `Exprs.Deterministic` and
  `Plan.Deterministic` (`Analyses/Property.lean`, `SPEC.md` §7), by one
  induction over expressions and plans.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Key-equal rows and valuations -/

/-- Rows with the same grouping keys hold values with the same grouping key at
every column. -/
theorem Row.get_map_gkey_eq : {s : Schema D} → {t : D.Ty} → {r r' : Row D s} →
    Row.key r = Row.key r' → (c : Col s t) →
    (r.get c).map (D.gkey t) = (r'.get c).map (D.gkey t)
  | _ :: _, _, .cons _ _, .cons _ _, h, .here => by
    simp only [Row.key, HList.cons.injEq] at h
    exact h.1
  | _ :: _, _, .cons _ _, .cons _ _, h, .there c => by
    simp only [Row.key, HList.cons.injEq] at h
    exact get_map_gkey_eq h.2 c

/-- Key-equal valuations give every variable values with the same grouping key. -/
theorem Valuation.KeyEq.lookup {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.KeyEq ρ')
    {t : D.Ty} (v : Var Γ t) :
    (ρ.lookup v).map (D.gkey t) = (ρ'.lookup v).map (D.gkey t) := by
  induction h with
  | nil => cases v
  | row hk _ ih =>
    cases v with
    | here c => exact Row.get_map_gkey_eq hk c
    | there w => exact ih w
  | rel _ _ ih =>
    cases v with
    | there w => exact ih w

/-- At a type whose grouping key is injective, values with the same grouping key
are the same value. -/
private theorem eq_of_map_gkey_eq [LawfulDialect D] {t : D.Ty} (ht : D.keyIsId t = true)
    {x y : Option (D.Val t)} (h : x.map (D.gkey t) = y.map (D.gkey t)) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => cases h
  | some vx => cases y with
    | none => cases h
    | some vy =>
      exact congrArg some (LawfulDialect.keyIsId_spec t ht vx vy (Option.some.inj h))

/-- Over a schema whose grouping keys are all injective, rows with the same
grouping keys are the same row. -/
theorem Row.eq_of_key_eq [LawfulDialect D] : {s : Schema D} →
    s.all D.keyIsId = true → {x y : Row D s} → Row.key x = Row.key y → x = y
  | [], _, .nil, .nil, _ => rfl
  | _ :: _, hs, .cons _ _, .cons _ _, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [Row.key, HList.cons.injEq] at h
    rw [eq_of_map_gkey_eq hs.1 h.1, Row.eq_of_key_eq hs.2 h.2]

/-! ## Agreement up to a relation through the combinators -/

private theorem agree_refl {α κ : Type} (key : α → κ) (o : Outcomes α) :
    Outcomes.AgreeUpTo (fun a a' => key a = key a') o o :=
  ⟨id, id, fun a ha => ⟨a, ha, rfl⟩⟩

private theorem agree_pure {α : Type} {R : α → α → Prop} {a a' : α} (h : R a a') :
    Outcomes.AgreeUpTo R (Outcomes.pure a) (Outcomes.pure a') :=
  ⟨fun herr => absurd herr (Outcomes.error_not_mem_pure a),
   fun hdiv => absurd hdiv (Outcomes.diverge_not_mem_pure a),
   fun b hb => ⟨a', rfl, by cases Outcomes.ok_mem_pure.mp hb; exact h⟩⟩

private theorem agree_bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {o o' : Outcomes α} {f f' : α → Outcomes β} (ho : Outcomes.AgreeUpTo R o o')
    (hf : ∀ a a', R a a' → Outcomes.AgreeUpTo S (f a) (f' a')) :
    Outcomes.AgreeUpTo S (o.bind f) (o'.bind f') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨_, herr⟩ | ⟨hdiv, _⟩ | ⟨a, ha, herr⟩)
    · exact Or.inl ⟨rfl, ho.1 herr⟩
    · cases hdiv
    · obtain ⟨a', ha', hR⟩ := ho.2.2 a ha
      exact Or.inr (Or.inr ⟨a', ha', (hf a a' hR).1 herr⟩)
  · rintro (⟨herr, _⟩ | ⟨_, hdiv⟩ | ⟨a, ha, hdiv⟩)
    · cases herr
    · exact Or.inr (Or.inl ⟨rfl, ho.2.1 hdiv⟩)
    · obtain ⟨a', ha', hR⟩ := ho.2.2 a ha
      exact Or.inr (Or.inr ⟨a', ha', (hf a a' hR).2.1 hdiv⟩)
  · intro b hb
    obtain ⟨a, ha, hb⟩ := Outcomes.ok_mem_bind.mp hb
    obtain ⟨a', ha', hR⟩ := ho.2.2 a ha
    obtain ⟨b', hb', hS⟩ := (hf a a' hR).2.2 b hb
    exact ⟨b', Outcomes.ok_mem_bind.mpr ⟨a', ha', hb'⟩, hS⟩

/-- An outcome set that matches a nonempty one is nonempty, with an error for
an error, divergence for divergence, and a related value for a value. -/
private theorem agree_exists {α : Type} {R : α → α → Prop} {o o' : Outcomes α}
    (ho : Outcomes.AgreeUpTo R o o') {r : Outcome α} (hr : r ∈ o) :
    ∃ r' ∈ o', match r, r' with
      | .ok a, .ok a' => R a a'
      | .err, .err => True
      | .diverge, .diverge => True
      | _, _ => False := by
  cases r with
  | err => exact ⟨.err, ho.1 hr, trivial⟩
  | diverge => exact ⟨.diverge, ho.2.1 hr, trivial⟩
  | ok a =>
    obtain ⟨a', ha', hR⟩ := ho.2.2 a hr
    exact ⟨.ok a', ha', hR⟩

private theorem agree_both {α β γ : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    {S : γ → γ → Prop} {ox ox' : Outcomes α} {oy oy' : Outcomes β}
    {g g' : α → β → Outcomes γ} (hx : Outcomes.AgreeUpTo R₁ ox ox')
    (hy : Outcomes.AgreeUpTo R₂ oy oy')
    (hg : ∀ a a' b b', R₁ a a' → R₂ b b' → Outcomes.AgreeUpTo S (g a b) (g' a' b')) :
    Outcomes.AgreeUpTo S (Outcomes.both ox oy g) (Outcomes.both ox' oy' g') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    obtain ⟨rx', hrx', hRx⟩ := agree_exists hx hrx
    obtain ⟨ry', hry', hRy⟩ := agree_exists hy hry
    refine ⟨rx', hrx', ry', hry', ?_⟩
    cases rx <;> cases rx' <;> cases ry <;> cases ry' <;>
      first | exact absurd hRx id | exact absurd hRy id | exact hm | exact (hg _ _ _ _ hRx hRy).1 hm
  · rintro ⟨rx, hrx, ry, hry, hm⟩
    obtain ⟨rx', hrx', hRx⟩ := agree_exists hx hrx
    obtain ⟨ry', hry', hRy⟩ := agree_exists hy hry
    refine ⟨rx', hrx', ry', hry', ?_⟩
    cases rx <;> cases rx' <;> cases ry <;> cases ry' <;>
      first | exact absurd hRx id | exact absurd hRy id | exact hm | exact (hg _ _ _ _ hRx hRy).2.1 hm
  · intro c hc
    obtain ⟨a, b, ha, hb, hc⟩ := Outcomes.ok_mem_both.mp hc
    obtain ⟨a', ha', hRa⟩ := hx.2.2 a ha
    obtain ⟨b', hb', hRb⟩ := hy.2.2 b hb
    obtain ⟨c', hc', hS⟩ := (hg a a' b b' hRa hRb).2.2 c hc
    exact ⟨c', Outcomes.ok_mem_both.mpr ⟨a', b', ha', hb', hc'⟩, hS⟩

/-! ## Soundness of `respectsKeys` -/

mutual

/-- If `e.respectsKeys = true`, then on key-equal valuations `e` fails alike or
returns values with the same grouping key. -/
theorem evalE_respectsKeys [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ}
    (hρ : ρ.KeyEq ρ') : {t : D.Ty} → (e : Expr D Γ t) → e.respectsKeys = true →
      Outcomes.AgreeUpTo (fun x y => x.map (D.gkey t) = y.map (D.gkey t))
        (evalE M ρ e) (evalE M ρ' e)
  | _, .var v, _ => agree_pure (hρ.lookup v)
  | _, .lit _, _ => agree_pure rfl
  | _, .call f es, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalEs_respectsKeys M hρ es h.2) fun xs xs' hk => ?_
    rw [Row.eq_of_key_eq h.1 hk]
    exact agree_refl _ _
  | _, .and a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rw [eq_of_map_gkey_eq h.1.1 hx, eq_of_map_gkey_eq h.1.1 hy]
    exact agree_refl _ _
  | _, .or a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rw [eq_of_map_gkey_eq h.1.1 hx, eq_of_map_gkey_eq h.1.1 hy]
    exact agree_refl _ _
  | _, .not a, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ a h.2) fun x x' hx => ?_
    rw [eq_of_map_gkey_eq h.1 hx]
    exact agree_refl _ _
  | _, .ite c a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ c h.1.1.2) fun x x' hx => ?_
    rw [eq_of_map_gkey_eq h.1.1.1 hx]
    by_cases hc : truthOf x' = some true
    · simp only [hc, ↓reduceIte]
      exact evalE_respectsKeys M hρ a h.1.2
    · simp only [hc, ↓reduceIte]
      exact evalE_respectsKeys M hρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalE_respectsKeys M hρ a h.1) fun x x' hx => ?_
    cases x with
    | none => cases x' with
      | none => exact evalE_respectsKeys M hρ b h.2
      | some _ => cases hx
    | some _ => cases x' with
      | none => cases hx
      | some _ => exact agree_pure hx
  | _, .isNull a, h => by
    refine agree_bind (evalE_respectsKeys M hρ a h) fun x x' hx => ?_
    have hnone : x.isNone = x'.isNone := by
      cases x <;> cases x' <;> first | rfl | cases hx
    rw [hnone]
    exact agree_refl _ _
  | _, .eq (t := t) a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true, Bool.or_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1.2) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    rcases h.1.1 with ht | ht
    · -- Operands that differ in nullness contradict `hx` or `hy`; `NULL` operands give `NULL` on
      -- both sides; and on four values `=` is a function of their keys.
      cases x <;> cases x' <;> cases y <;> cases y' <;>
        first
          | exact agree_refl _ _
          | (simp only [LawfulDialect.eqIsKeyEq_spec t ht, Option.some.inj hx, Option.some.inj hy]
             exact agree_refl _ _)
          | cases hx
          | cases hy
    · rw [eq_of_map_gkey_eq ht hx, eq_of_map_gkey_eq ht hy]
      exact agree_refl _ _
  | _, .notDistinct (t := t) a b, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ a h.1) (evalE_respectsKeys M hρ b h.2)
      fun x x' y y' hx hy => ?_
    have hkey : Row.keyEqVal t x y = Row.keyEqVal t x' y' := by
      rw [Bool.eq_iff_iff, Row.keyEqVal_iff_map_gkey, Row.keyEqVal_iff_map_gkey, hx, hy]
    rw [hkey]
    exact agree_refl _ _
  | _, .opaqueOp _ es, h => by
    simp only [Expr.respectsKeys, Bool.and_eq_true] at h
    refine agree_bind (evalEs_respectsKeys M hρ es h.2) fun xs xs' hk => ?_
    rw [Row.eq_of_key_eq h.1.2 hk]
    exact agree_refl _ _

/-- If `es.respectsKeys = true`, then on key-equal valuations `es` fails alike
or returns rows with the same grouping keys. -/
theorem evalEs_respectsKeys [LawfulDialect D] (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ}
    (hρ : ρ.KeyEq ρ') : {ts : Schema D} → (es : Exprs D Γ ts) → es.respectsKeys = true →
      Outcomes.AgreeUpTo (fun xs ys => Row.key xs = Row.key ys) (evalEs M ρ es) (evalEs M ρ' es)
  | _, .nil, _ => agree_pure rfl
  | _, .cons e es, h => by
    simp only [Exprs.respectsKeys, Bool.and_eq_true] at h
    refine agree_both (evalE_respectsKeys M hρ e h.1) (evalEs_respectsKeys M hρ es h.2)
      fun x x' xs xs' hx hxs => agree_pure ?_
    simp only [Row.key, hx, hxs]

end

/-- Soundness of `Expr.respectsKeys`: an expression that statically respects
keys satisfies `Expr.RespectsKeys C e` under any constraints `C`
(`SPEC.md` §7). -/
theorem Expr.respectsKeys_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e : Expr D Γ t} (h : e.respectsKeys = true) : Expr.RespectsKeys C e :=
  fun M _ _ _ hρ => evalE_respectsKeys M hρ e h

/-- Soundness of `Exprs.respectsKeys`: an expression list that statically
respects keys satisfies `Exprs.RespectsKeys C es`. -/
theorem Exprs.respectsKeys_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.respectsKeys = true) : Exprs.RespectsKeys C es :=
  fun M _ _ _ hρ => evalEs_respectsKeys M hρ es h

/-! ## Bag-equivalence of valuations (relation frames compared as bags) -/

/-- Two valuations have identical row frames and bag-equal relation frames. -/
inductive Valuation.BagEq : {Γ : Ctx D} → Valuation D Γ → Valuation D Γ → Prop where
  | nil : BagEq .nil .nil
  | row {Γ : Ctx D} {s : Schema D} (r : Row D s) {ρ ρ' : Valuation D Γ} :
      BagEq ρ ρ' → BagEq (.row r ρ) (.row r ρ')
  | rel {Γ : Ctx D} {s : Schema D} {xs xs' : List (Row D s)} {ρ ρ' : Valuation D Γ} :
      (xs : Bag D s) = (xs' : Bag D s) → BagEq ρ ρ' → BagEq (.rel xs ρ) (.rel xs' ρ')

theorem Valuation.BagEq.refl : {Γ : Ctx D} → (ρ : Valuation D Γ) → ρ.BagEq ρ
  | _, .nil => .nil
  | _, .row r ρ => .row r (refl ρ)
  | _, .rel _ ρ => .rel rfl (refl ρ)

theorem Valuation.BagEq.lookup {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ')
    {t : D.Ty} (v : Var Γ t) : ρ.lookup v = ρ'.lookup v := by
  induction h with
  | nil => cases v
  | row _ _ ih => cases v with | here _ => rfl | there w => exact ih w
  | rel _ _ ih => cases v with | there w => exact ih w

theorem Valuation.BagEq.lookupRel {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ')
    {s : Schema D} (v : RelVar Γ s) :
    (ρ.lookupRel v : Bag D s) = (ρ'.lookupRel v : Bag D s) := by
  induction h with
  | nil => cases v
  | row _ _ ih => cases v with | there w => exact ih w
  | rel hxs _ ih => cases v with | here => exact hxs | there w => exact ih w

mutual

/-- `evalE` reads relation bindings only as bags. -/
theorem evalE_bagEq (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ') :
    {t : D.Ty} → (e : Expr D Γ t) → evalE M ρ e = evalE M ρ' e
  | _, .var v => by simp only [evalE, h.lookup v]
  | _, .lit _ => rfl
  | _, .call f es => by simp only [evalE, evalEs_bagEq M h es]
  | _, .and a b => by simp only [evalE, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .or a b => by simp only [evalE, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .not a => by simp only [evalE, evalE_bagEq M h a]
  | _, .ite c a b => by
    simp only [evalE, evalE_bagEq M h c, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .coalesce a b => by simp only [evalE, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .isNull a => by simp only [evalE, evalE_bagEq M h a]
  | _, .eq a b => by simp only [evalE, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .notDistinct a b => by simp only [evalE, evalE_bagEq M h a, evalE_bagEq M h b]
  | _, .scalar mode q => by simp only [evalE, eval_bagEq M h q]
  | _, .quant k q e => by
    simp only [evalE, eval_bagEq M h q]
    congr 1; funext b
    exact congrArg (Outcomes.map ofTruth) (congrArg (evalQuant k b) (funext fun r =>
      congrArg (Outcomes.map truthOf) (evalE_bagEq M (.row r h) e)))
  | _, .opaqueOp op es => by simp only [evalE, evalEs_bagEq M h es]

/-- `evalEs` reads relation bindings only as bags. -/
theorem evalEs_bagEq (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ') :
    {ts : Schema D} → (es : Exprs D Γ ts) → evalEs M ρ es = evalEs M ρ' es
  | _, .nil => rfl
  | _, .cons e es => by simp only [evalEs, evalE_bagEq M h e, evalEs_bagEq M h es]

/-- `evalRows` reads relation bindings only as bags. -/
theorem evalRows_bagEq (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ') :
    {s : Schema D} → (rs : Rows D Γ s) → evalRows M ρ rs = evalRows M ρ' rs
  | _, .nil => rfl
  | _, .cons es rs => by simp only [evalRows, evalEs_bagEq M h es, evalRows_bagEq M h rs]

/-- `eval` reads relation bindings only as bags. -/
theorem eval_bagEq (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ') :
    {s : Schema D} → (p : Plan D Γ s) → eval M ρ p = eval M ρ' p
  | _, .scan _ => rfl
  | _, .values rs => evalRows_bagEq M h rs
  | _, .filter p e => by
    simp only [eval, eval_bagEq M h p]
    congr 1; funext b; congr 1; funext r
    exact congrArg (Outcomes.map truthOf) (evalE_bagEq M (.row r h) e)
  | _, .project p es => by
    simp only [eval, eval_bagEq M h p]
    congr 1; funext b; congr 1; funext r
    exact evalEs_bagEq M (.row r h) es
  | _, .distinct p => by simp only [eval, eval_bagEq M h p]
  | _, .join k l r c => by
    cases k with
    | inner =>
      simp only [eval, eval_bagEq M h l, eval_bagEq M h r]
      congr 1; funext bl; funext br; congr 1; funext xy
      exact congrArg (Outcomes.map truthOf) (evalE_bagEq M (.row xy h) c)
    | left | full | semi | anti | antiNA | mark | mark2 | single =>
      simp only [eval, eval_bagEq M h l, eval_bagEq M h r]
      congr 1; funext bl; funext br; congr 1; funext x; funext y
      exact congrArg (Outcomes.map truthOf) (evalE_bagEq M (.row (Row.append x y) h) c)
  | _, .depJoin k l r c => by
    simp only [eval, eval_bagEq M h l]
    congr 1; funext bl
    have hr : (fun x => eval M (.row x ρ) r) = (fun x => eval M (.row x ρ') r) :=
      funext fun x => eval_bagEq M (.row x h) r
    have hc : (fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf) =
        (fun x y => (evalE M (.row (Row.append x y) ρ') c).map truthOf) :=
      funext fun x => funext fun y =>
        congrArg (Outcomes.map truthOf) (evalE_bagEq M (.row (Row.append x y) h) c)
    rw [hr, hc]
  | _, .letRel b body => by
    simp only [eval, eval_bagEq M h b]
    congr 1; funext bb; congr 1; funext xs
    exact eval_bagEq M (.rel rfl h) body
  | _, .letRec all base step body => by
    simp only [eval, eval_bagEq M h base]
    have hstep : (fun w => overLists w fun xs => eval M (.rel xs ρ) step) =
        (fun w => overLists w fun xs => eval M (.rel xs ρ') step) := by
      funext w; congr 1; funext xs; exact eval_bagEq M (.rel rfl h) step
    have hbody : (fun res => overLists res fun xs => eval M (.rel xs ρ) body) =
        (fun res => overLists res fun xs => eval M (.rel xs ρ') body) := by
      funext res; congr 1; funext xs; exact eval_bagEq M (.rel rfl h) body
    rw [hstep, hbody]
  | _, .relRef v => by simp only [eval, h.lookupRel v]
  | _, .setOp op all l r => by
    cases op <;> simp only [eval, eval_bagEq M h l, eval_bagEq M h r]
  | _, .limit p _ _ _ => by simp only [eval, eval_bagEq M h p]
  | _, .aggregate p g _ => by
    cases g <;> simp only [eval, eval_bagEq M h p]
  | _, .window p _ => by simp only [eval, eval_bagEq M h p]
  | _, .opaquePlan _ ps => by simp only [eval, evalPlans_bagEq M h ps]

/-- `evalPlans` reads relation bindings only as bags. -/
theorem evalPlans_bagEq (M : Model D) {Γ : Ctx D} {ρ ρ' : Valuation D Γ} (h : ρ.BagEq ρ') :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → evalPlans M ρ ps = evalPlans M ρ' ps
  | _, .nil => rfl
  | _, .cons p ps => by simp only [evalPlans, eval_bagEq M h p, evalPlans_bagEq M h ps]

end

/-! ## Soundness of `Plan.deterministic` -/

/-- When every column type has injective grouping keys, `distinctOutcomes b`
has at most one outcome: any two representatives have the same set of keys,
hence the same bag of rows. -/
private theorem distinctOutcomes_subsingleton [LawfulDialect D] {s : Schema D}
    (hs : s.all D.keyIsId = true) (b : Bag D s) : (distinctOutcomes b).Subsingleton := by
  rintro _ ⟨out₁, h₁, rfl⟩ _ ⟨out₂, h₂, rfl⟩
  congr 1
  have hkeys : out₁.map Row.key = out₂.map Row.key := by
    refine Multiset.ext.mpr fun k => ?_
    have hmem : k ∈ out₁.map Row.key ↔ k ∈ out₂.map Row.key := by
      constructor <;> intro hk
      · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
        exact h₂.2.2 r (h₁.1 r hr)
      · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
        exact h₁.2.2 r (h₂.1 r hr)
    by_cases hk : k ∈ out₁.map Row.key
    · rw [Multiset.count_eq_one_of_mem h₁.2.1 hk,
        Multiset.count_eq_one_of_mem h₂.2.1 (hmem.mp hk)]
    · rw [Multiset.count_eq_zero.mpr hk, Multiset.count_eq_zero.mpr (mt hmem.mpr hk)]
  exact Multiset.map_injective (fun _ _ h => Row.eq_of_key_eq hs h) hkeys

private theorem subsingleton_map {α β : Type} {f : α → β} {o : Outcomes α}
    (ho : o.Subsingleton) : (o.map f).Subsingleton := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [ho hx hy]

private theorem evalListFilter_subsingleton {α : Type} {p : α → Outcomes (Option Bool)}
    (hsub : ∀ x, (p x).Subsingleton) (hnd : ∀ x, .diverge ∉ p x) :
    ∀ xs : List α, (evalListFilter xs p).Subsingleton
  | [] => Set.subsingleton_singleton
  | x :: xs =>
    Outcomes.subsingleton_both (hsub x) (evalListFilter_subsingleton hsub hnd xs)
      (fun _ => diverge_not_mem_evalListFilter hnd xs)
      (fun hd => absurd hd (hnd x))
      fun _ _ => Set.subsingleton_singleton

private theorem evalBagFilter_subsingleton {α : Type} (b : Multiset α)
    {p : α → Outcomes (Option Bool)} (hsub : ∀ x, (p x).Subsingleton)
    (hnd : ∀ x, .diverge ∉ p x) :
    (evalBagFilter b p).Subsingleton := by
  rw [← Multiset.coe_toList b, evalBagFilter_ofList]
  exact subsingleton_map (evalListFilter_subsingleton hsub hnd b.toList)

private theorem evalListMap_subsingleton {α β : Type} {f : α → Outcomes β}
    (hsub : ∀ x, (f x).Subsingleton) (hnd : ∀ x, .diverge ∉ f x) :
    ∀ xs : List α, (evalListMap xs f).Subsingleton
  | [] => Set.subsingleton_singleton
  | x :: xs =>
    Outcomes.subsingleton_both (hsub x) (evalListMap_subsingleton hsub hnd xs)
      (fun _ => diverge_not_mem_evalListMap hnd xs)
      (fun hd => absurd hd (hnd x))
      fun _ _ => Set.subsingleton_singleton

private theorem evalBagMap_subsingleton {α β : Type} (b : Multiset α)
    {f : α → Outcomes β} (hsub : ∀ x, (f x).Subsingleton) (hnd : ∀ x, .diverge ∉ f x) :
    (evalBagMap b f).Subsingleton := by
  rw [← Multiset.coe_toList b, evalBagMap_ofList]
  exact subsingleton_map (evalListMap_subsingleton hsub hnd b.toList)

/-- A per-left-row join whose right side and condition each have at most one
outcome and do not diverge has at most one outcome: its output reads each left
row's pairs only as a bag (`perLeftRow_eq_bag`). -/
private theorem evalPerLeftRow_subsingleton {a b : Schema D} (k : DepKind) (bl : Bag D a)
    {right : Row D a → Outcomes (Bag D b)} {p : Row D a → Row D b → Outcomes (Option Bool)}
    (hr : ∀ x, (right x).Subsingleton) (hrd : ∀ x, .diverge ∉ right x)
    (hp : ∀ x y, (p x y).Subsingleton) (hpd : ∀ x y, .diverge ∉ p x y) :
    (evalPerLeftRow k bl right p).Subsingleton := by
  rw [evalPerLeftRow_eq]
  refine subsingleton_map (evalBagMap_subsingleton bl (fun x => ?_) (fun x => ?_))
  · rw [perLeftRow_eq_bag]
    exact Outcomes.subsingleton_bind (hr x) fun br =>
      Outcomes.subsingleton_bind
        (evalBagMap_subsingleton br (fun y => subsingleton_map (hp x y))
          (fun y => Outcomes.diverge_not_mem_map (hpd x y)))
        fun mb => Quotient.inductionOn mb fun _ => Set.subsingleton_singleton
  · rw [perLeftRow_eq_bag]
    exact Outcomes.diverge_not_mem_bind (hrd x) fun br _ =>
      Outcomes.diverge_not_mem_bind
        (diverge_not_mem_evalBagMap fun y => Outcomes.diverge_not_mem_map (hpd x y))
        fun mb _ => Quotient.inductionOn mb fun _ => by
          cases k <;> simp only [DepKind.joinBag] <;>
            first | exact Outcomes.diverge_not_mem_pure _ | exact Outcomes.diverge_not_mem_ofExcept _

private theorem intersectOutcomes_subsingleton [LawfulDialect D] {s : Schema D}
    (hs : s.all D.keyIsId = true) (all : Bool) (bl br : Bag D s) :
    (intersectOutcomes all bl br).Subsingleton := by
  rintro _ ⟨out₁, h₁, rfl⟩ _ ⟨out₂, h₂, rfl⟩
  congr 1
  have hkeys : out₁.map Row.key = out₂.map Row.key := by
    refine Multiset.ext.mpr fun k => ?_
    rw [h₁.2 k, h₂.2 k]
  exact Multiset.map_injective (fun _ _ h => Row.eq_of_key_eq hs h) hkeys

private theorem exceptOutcomes_subsingleton [LawfulDialect D] {s : Schema D}
    (hs : s.all D.keyIsId = true) (all : Bool) (bl br : Bag D s) :
    (exceptOutcomes all bl br).Subsingleton := by
  rintro _ ⟨out₁, h₁, rfl⟩ _ ⟨out₂, h₂, rfl⟩
  congr 1
  have hkeys : out₁.map Row.key = out₂.map Row.key := by
    refine Multiset.ext.mpr fun k => ?_
    rw [h₁.2 k, h₂.2 k]
  exact Multiset.map_injective (fun _ _ h => Row.eq_of_key_eq hs h) hkeys

private theorem evalAggCall_subsingleton [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) (h : c.deterministic = true) :
    (evalAggCall env c grp).Subsingleton := by
  simp only [AggCall.deterministic, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rintro _ ⟨xs₁, hxs₁, rfl⟩ _ ⟨xs₂, hxs₂, rfl⟩
  simp only [aggArgLists] at hxs₁ hxs₂
  cases hd : c.distinct with
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxs₁ hxs₂
    obtain ⟨l₁, hl₁, _, rfl⟩ := hxs₁
    obtain ⟨l₂, hl₂, _, rfl⟩ := hxs₂
    have hperm : l₁.Perm l₂ := Multiset.coe_eq_coe.mp (hl₁.trans hl₂.symm)
    exact congrArg Outcome.ofExcept (LawfulDialect.aggPermInvariant_spec c.op h.1 env _ _ (hperm.map _))
  | true =>
    simp only [hd, ↓reduceIte, Set.mem_ofPred_eq] at hxs₁ hxs₂
    have hkey : c.args.all D.keyIsId = true := h.2.resolve_left (by rw [hd]; decide)
    obtain ⟨l₁, _, _, hrep₁, rfl⟩ := hxs₁
    obtain ⟨l₂, _, _, hrep₂, rfl⟩ := hxs₂
    have hsub := distinctOutcomes_subsingleton hkey ((aggFilterBag c.filter grp).map (·.select c.argCols))
    have heq := Outcome.ok.inj (hsub ⟨_, hrep₁, rfl⟩ ⟨_, hrep₂, rfl⟩)
    have hperm : (l₁.map (·.select c.argCols)).Perm (l₂.map (·.select c.argCols)) :=
      Multiset.coe_eq_coe.mp heq
    exact congrArg Outcome.ofExcept (LawfulDialect.aggPermInvariant_spec c.op h.1 env _ _ hperm)

private theorem evalAggCall_diverge_not_mem (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) : .diverge ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, heq⟩
  exact Outcomes.diverge_not_mem_ofExcept (D.evalAgg env c.op xs) heq

private theorem evalAggCalls_diverge_not_mem (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    .diverge ∉ evalAggCalls env aggs grp
  | _, .nil, _ => Outcomes.diverge_not_mem_pure _
  | _, .cons c cs, grp =>
    Outcomes.diverge_not_mem_both (evalAggCall_diverge_not_mem env c grp)
      (evalAggCalls_diverge_not_mem env cs grp) (fun _ _ _ _ => Outcomes.diverge_not_mem_pure _)

private theorem evalAggCalls_subsingleton [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    aggs.deterministic = true → (evalAggCalls env aggs grp).Subsingleton
  | _, .nil, _, _ => Set.subsingleton_singleton
  | _, .cons c cs, grp, h => by
    simp only [AggCalls.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (evalAggCall_subsingleton env c grp h.1)
      (evalAggCalls_subsingleton env cs grp h.2)
      (fun _ => evalAggCalls_diverge_not_mem env cs grp)
      (fun hd => absurd hd (evalAggCall_diverge_not_mem env c grp))
      (fun _ _ => Set.subsingleton_singleton)

/-- A scalar subquery in `errorOnMany` mode has one outcome on a bag: no row,
the value of the only row, or an error, whatever the order of the rows. -/
private theorem scalarOutcomes_errorOnMany_subsingleton {t : D.Ty} (b : Bag D [t]) :
    (scalarOutcomes .errorOnMany b).Subsingleton := by
  rintro _ ⟨xs₁, h₁, rfl⟩ _ ⟨xs₂, h₂, rfl⟩
  have hp : xs₁.Perm xs₂ := Multiset.coe_eq_coe.mp (h₁.trans h₂.symm)
  have hlen := hp.length_eq
  match xs₁, xs₂, hp, hlen with
  | [], [], _, _ => rfl
  | [.cons _ .nil], [.cons _ .nil], hp, _ => rw [List.singleton_perm_singleton.mp hp]
  | .cons _ .nil :: _ :: _, .cons _ .nil :: _ :: _, _, _ => rfl

/-- A quantifier over a predicate with at most one outcome on each row and no
divergence has at most one outcome: Kleene `OR` and `AND` do not depend on the
order of the rows. -/
private theorem evalQuant_subsingleton {α : Type} (k : Quant) (b : Multiset α)
    {p : α → Outcomes (Option Bool)} (hsub : ∀ x, (p x).Subsingleton)
    (hnd : ∀ x, .diverge ∉ p x) :
    (evalQuant k b p).Subsingleton := by
  rw [← Multiset.coe_toList b, evalQuant_ofList]
  exact subsingleton_map (evalListMap_subsingleton hsub hnd b.toList)

mutual

/-- If `e.deterministic = true`, then `evalE M ρ e` has at most one outcome. -/
theorem evalE_subsingleton_of_deterministic [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) : {t : D.Ty} → (e : Expr D Γ t) → e.deterministic = true →
      (evalE M ρ e).Subsingleton
  | _, .var _, _ => Set.subsingleton_singleton
  | _, .lit _, _ => Set.subsingleton_singleton
  | _, .call _ es, h =>
    Outcomes.subsingleton_bind (evalEs_subsingleton_of_deterministic M ρ es h)
      (fun _ => Set.subsingleton_singleton)
  | _, .and a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalE_subsingleton_of_deterministic M ρ a h.1)
      (evalE_subsingleton_of_deterministic M ρ b h.2)
      (fun _ => evalE_terminates M ρ b (b.deterministic_terminates h.2))
      (fun hd => absurd hd (evalE_terminates M ρ a (a.deterministic_terminates h.1)))
      (fun _ _ => Set.subsingleton_singleton)
  | _, .or a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalE_subsingleton_of_deterministic M ρ a h.1)
      (evalE_subsingleton_of_deterministic M ρ b h.2)
      (fun _ => evalE_terminates M ρ b (b.deterministic_terminates h.2))
      (fun hd => absurd hd (evalE_terminates M ρ a (a.deterministic_terminates h.1)))
      (fun _ _ => Set.subsingleton_singleton)
  | _, .not a, h =>
    Outcomes.subsingleton_bind (evalE_subsingleton_of_deterministic M ρ a h)
      (fun _ => Set.subsingleton_singleton)
  | _, .ite c a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    refine Outcomes.subsingleton_bind (evalE_subsingleton_of_deterministic M ρ c h.1.1) fun x => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_subsingleton_of_deterministic M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_subsingleton_of_deterministic M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    refine Outcomes.subsingleton_bind (evalE_subsingleton_of_deterministic M ρ a h.1) fun x => ?_
    cases x with
    | some _ => exact Set.subsingleton_singleton
    | none => exact evalE_subsingleton_of_deterministic M ρ b h.2
  | _, .isNull a, h =>
    Outcomes.subsingleton_bind (evalE_subsingleton_of_deterministic M ρ a h)
      (fun _ => Set.subsingleton_singleton)
  | _, .eq a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalE_subsingleton_of_deterministic M ρ a h.1)
      (evalE_subsingleton_of_deterministic M ρ b h.2)
      (fun _ => evalE_terminates M ρ b (b.deterministic_terminates h.2))
      (fun hd => absurd hd (evalE_terminates M ρ a (a.deterministic_terminates h.1)))
      fun x y => by cases x <;> cases y <;> exact Set.subsingleton_singleton
  | _, .notDistinct a b, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalE_subsingleton_of_deterministic M ρ a h.1)
      (evalE_subsingleton_of_deterministic M ρ b h.2)
      (fun _ => evalE_terminates M ρ b (b.deterministic_terminates h.2))
      (fun hd => absurd hd (evalE_terminates M ρ a (a.deterministic_terminates h.1)))
      (fun _ _ => Set.subsingleton_singleton)
  | _, .scalar .errorOnMany q, h =>
    Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ q h)
      scalarOutcomes_errorOnMany_subsingleton
  | _, .quant k q e, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ q h.1) fun b =>
      subsingleton_map (evalQuant_subsingleton k b
        (fun r => subsingleton_map (evalE_subsingleton_of_deterministic M (.row r ρ) e h.2))
        (fun r => Outcomes.diverge_not_mem_map (evalE_terminates M (.row r ρ) e (e.deterministic_terminates h.2))))
  | _, .opaqueOp op es, h => by
    simp only [Expr.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (evalEs_subsingleton_of_deterministic M ρ es h.2) fun xs => by
      obtain ⟨r, hr⟩ := M.interpOp_deterministic op xs h.1
      rw [hr]
      exact Set.subsingleton_singleton

/-- If `es.deterministic = true`, then `evalEs M ρ es` has at most one outcome. -/
theorem evalEs_subsingleton_of_deterministic [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) : {ts : Schema D} → (es : Exprs D Γ ts) → es.deterministic = true →
      (evalEs M ρ es).Subsingleton
  | _, .nil, _ => Set.subsingleton_singleton
  | _, .cons e es, h => by
    simp only [Exprs.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalE_subsingleton_of_deterministic M ρ e h.1)
      (evalEs_subsingleton_of_deterministic M ρ es h.2)
      (fun _ => evalEs_terminates M ρ es (es.deterministic_terminates h.2))
      (fun hd => absurd hd (evalE_terminates M ρ e (e.deterministic_terminates h.1)))
      (fun _ _ => Set.subsingleton_singleton)

/-- If `rs.deterministic = true`, then `evalRows M ρ rs` has at most one outcome. -/
theorem evalRows_subsingleton_of_deterministic [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) : {s : Schema D} → (rs : Rows D Γ s) → rs.deterministic = true →
      (evalRows M ρ rs).Subsingleton
  | _, .nil, _ => Set.subsingleton_singleton
  | _, .cons es rs, h => by
    simp only [Rows.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both (evalEs_subsingleton_of_deterministic M ρ es h.1)
      (evalRows_subsingleton_of_deterministic M ρ rs h.2)
      (fun _ => evalRows_terminates M ρ rs (rs.deterministic_terminates h.2))
      (fun hd => absurd hd (evalEs_terminates M ρ es (es.deterministic_terminates h.1)))
      fun _ _ => Set.subsingleton_singleton

/-- If `p.deterministic = true`, then `eval M ρ p` has at most one outcome. -/
theorem eval_subsingleton_of_deterministic [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) : {s : Schema D} → (p : Plan D Γ s) → p.deterministic = true →
      (eval M ρ p).Subsingleton
  | _, .scan _, _ => Set.subsingleton_singleton
  | _, .values rs, h => evalRows_subsingleton_of_deterministic M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.1) fun b =>
      evalBagFilter_subsingleton b
        (fun r => subsingleton_map (evalE_subsingleton_of_deterministic M (.row r ρ) e h.2))
        (fun r => Outcomes.diverge_not_mem_map (evalE_terminates M (.row r ρ) e (e.deterministic_terminates h.2)))
  | _, .project p es, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.1) fun b =>
      evalBagMap_subsingleton b
        (fun r => evalEs_subsingleton_of_deterministic M (.row r ρ) es h.2)
        (fun r => evalEs_terminates M (.row r ρ) es (es.deterministic_terminates h.2))
  | _, .distinct p, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.2)
      (distinctOutcomes_subsingleton h.1)
  | _, .join .inner l r c, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.1)
      (eval_subsingleton_of_deterministic M ρ r h.1.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.1.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.1)))
      fun _ _ => evalBagFilter_subsingleton _
        (fun xy => subsingleton_map (evalE_subsingleton_of_deterministic M (.row xy ρ) c h.2))
        (fun xy => Outcomes.diverge_not_mem_map (evalE_terminates M (.row xy ρ) c (c.deterministic_terminates h.2)))
  | _, .join .left l r c, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.1)
      (eval_subsingleton_of_deterministic M ρ r h.1.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.1.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.1)))
      fun bl br => evalOuterJoin_subsingleton false bl br
        (fun x y => subsingleton_map (evalE_subsingleton_of_deterministic M (.row (Row.append x y) ρ) c h.2))
        (fun x y => Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c (c.deterministic_terminates h.2)))
  | _, .join .full l r c, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.1)
      (eval_subsingleton_of_deterministic M ρ r h.1.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.1.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.1)))
      fun bl br => evalOuterJoin_subsingleton true bl br
        (fun x y => subsingleton_map (evalE_subsingleton_of_deterministic M (.row (Row.append x y) ρ) c h.2))
        (fun x y => Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c (c.deterministic_terminates h.2)))
  | _, .join .semi l r c, h | _, .join .anti l r c, h | _, .join .antiNA l r c, h
  | _, .join .mark l r c, h | _, .join .mark2 l r c, h | _, .join .single l r c, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.1)
      (eval_subsingleton_of_deterministic M ρ r h.1.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.1.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.1)))
      fun bl _ => evalPerLeftRow_subsingleton _ bl (fun _ => Set.subsingleton_singleton)
        (fun _ => Outcomes.diverge_not_mem_pure _)
        (fun x y => subsingleton_map (evalE_subsingleton_of_deterministic M (.row (Row.append x y) ρ) c h.2))
        (fun x y => Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c (c.deterministic_terminates h.2)))
  | _, .depJoin k l r c, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ l h.1.1) fun bl =>
      evalPerLeftRow_subsingleton k bl
        (fun x => eval_subsingleton_of_deterministic M (.row x ρ) r h.1.2)
        (fun x => eval_terminates M (.row x ρ) r (r.deterministic_terminates h.1.2))
        (fun x y => subsingleton_map (evalE_subsingleton_of_deterministic M (.row (Row.append x y) ρ) c h.2))
        (fun x y => Outcomes.diverge_not_mem_map (evalE_terminates M (.row (Row.append x y) ρ) c (c.deterministic_terminates h.2)))
  | _, .letRel b body, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    refine Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ b h.1) fun bb => ?_
    rintro o₁ ⟨xs₁, h₁, ho₁⟩ o₂ ⟨xs₂, h₂, ho₂⟩
    dsimp only at ho₁ ho₂
    rw [eval_bagEq M (.rel (h₁.trans h₂.symm) (.refl ρ)) body] at ho₁
    exact eval_subsingleton_of_deterministic M (.rel xs₂ ρ) body h.2 ho₁ ho₂
  | _, .letRec _ _ _ _, h => by cases h
  | _, .relRef _, _ => Set.subsingleton_singleton
  | _, .setOp .union all l r, h => by
    simp only [Plan.deterministic, Bool.and_eq_true, Bool.or_eq_true] at h
    refine Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.2)
      (eval_subsingleton_of_deterministic M ρ r h.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.2)))
      fun bl br => ?_
    cases all with
    | true => exact Set.subsingleton_singleton
    | false =>
      have hs := h.1.1.resolve_left (by decide)
      exact distinctOutcomes_subsingleton hs (bl + br)
  | _, .setOp .intersect all l r, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.2)
      (eval_subsingleton_of_deterministic M ρ r h.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.2)))
      fun bl br => intersectOutcomes_subsingleton h.1.1 all bl br
  | _, .setOp .except all l r, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ l h.1.2)
      (eval_subsingleton_of_deterministic M ρ r h.2)
      (fun _ => eval_terminates M ρ r (r.deterministic_terminates h.2))
      (fun hd => absurd hd (eval_terminates M ρ l (l.deterministic_terminates h.1.2)))
      fun bl br => exceptOutcomes_subsingleton h.1.1 all bl br
  | _, .limit p keys fetch offset, h => by
    simp only [Plan.deterministic, Bool.and_eq_true, Bool.or_eq_true] at h
    refine Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.2) fun b => ?_
    rintro _ ⟨xs₁, hxs₁, _, rfl⟩ _ ⟨xs₂, hxs₂, _, rfl⟩
    rcases h.1 with hf | ⟨ho, hf⟩
    · have hf0 : fetch = some 0 := by simpa only [beq_iff_eq] using hf
      subst hf0
      simp only [sliceRows, List.take_zero]
    · have ho0 : offset = 0 := by simpa only [beq_iff_eq] using ho
      have hfn : fetch = none := Option.isNone_iff_eq_none.mp hf
      subst ho0; subst hfn
      simp only [sliceRows, List.drop_zero, hxs₁, hxs₂]
  | _, .aggregate p .scalar aggs, h => by
    simp only [Plan.deterministic, Bool.and_eq_true, Bool.and_true] at h
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.1) fun b =>
      subsingleton_map (evalAggCalls_subsingleton M.env aggs b h.2)
  | _, .window _ _, h => by cases h
  | _, .aggregate p (.keys cols) aggs, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    simp only [eval]
    exact Outcomes.subsingleton_bind (eval_subsingleton_of_deterministic M ρ p h.1.1) fun b =>
      Outcomes.subsingleton_bind (distinctOutcomes_subsingleton h.2 _) fun reps =>
        evalBagMap_subsingleton reps
          (fun kv => subsingleton_map (evalAggCalls_subsingleton M.env aggs _ h.1.2))
          (fun kv => Outcomes.diverge_not_mem_map (evalAggCalls_diverge_not_mem M.env aggs _))
  | _, .opaquePlan op ps, h => by
    simp only [Plan.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_bind (evalPlans_subsingleton_of_deterministic M ρ ps h.2) fun bs => by
      obtain ⟨r, hr⟩ := M.interpPlan_deterministic op bs h.1
      rw [hr]
      exact Set.subsingleton_singleton

/-- If `ps.deterministic = true`, then `evalPlans M ρ ps` has at most one outcome. -/
theorem evalPlans_subsingleton_of_deterministic [LawfulDialect D] (M : Model D) {Γ : Ctx D}
    (ρ : Valuation D Γ) : {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.deterministic = true →
      (evalPlans M ρ ps).Subsingleton
  | _, .nil, _ => Set.subsingleton_singleton
  | _, .cons p ps, h => by
    simp only [Plans.deterministic, Bool.and_eq_true] at h
    exact Outcomes.subsingleton_both
      (eval_subsingleton_of_deterministic M ρ p h.1)
      (evalPlans_subsingleton_of_deterministic M ρ ps h.2)
      (fun _ => evalPlans_terminates M ρ ps (ps.deterministic_terminates h.2))
      (fun hd => absurd hd (eval_terminates M ρ p (p.deterministic_terminates h.1)))
      (fun _ _ => Set.subsingleton_singleton)

end

/-- Soundness of `Expr.deterministic`: a statically deterministic expression
satisfies `Expr.Deterministic C e` under any constraints `C` (`SPEC.md` §7). -/
theorem Expr.deterministic_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {t : D.Ty} {e : Expr D Γ t} (h : e.deterministic = true) : Expr.Deterministic C e :=
  fun M _ ρ => evalE_subsingleton_of_deterministic M ρ e h

/-- Soundness of `Exprs.deterministic`: a statically deterministic expression
list satisfies `Exprs.Deterministic C es` under any constraints `C`. -/
theorem Exprs.deterministic_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.deterministic = true) : Exprs.Deterministic C es :=
  fun M _ ρ => evalEs_subsingleton_of_deterministic M ρ es h

/-- Soundness of `Plan.deterministic`: a statically deterministic plan satisfies
`Plan.Deterministic C p` under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.deterministic_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.deterministic = true) : Plan.Deterministic C p :=
  fun M _ ρ => eval_subsingleton_of_deterministic M ρ p h

/-! ## Non-vacuity examples -/

/-- Concrete example: `x IS NOT DISTINCT FROM NULL` respects key equality in
every dialect, with no flag consulted. -/
example [LawfulDialect D] (u : D.Ty) (s : Schema D) :
    Expr.RespectsKeys (D := D) (Γ := [.row (u :: s)]) []
      (.notDistinct (.var (.here .here)) (.lit none)) :=
  Expr.respectsKeys_sound rfl

/-- Concrete example: a list of a column and a literal respects key equality. -/
example [LawfulDialect D] (u : D.Ty) (s : Schema D) :
    Exprs.RespectsKeys (D := D) (Γ := [.row (u :: s)]) []
      (.cons (.var (.here .here)) (.cons (.lit (none : Option (D.Val u))) .nil)) :=
  Exprs.respectsKeys_sound rfl

/-- Concrete example: a filtered base table is deterministic in every dialect. -/
example [LawfulDialect D] (u : D.Ty) :
    Plan.Deterministic (D := D) (Γ := []) []
      (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here)))) :=
  Plan.deterministic_sound rfl

/-- Concrete example: `EXISTS (SELECT * FROM t WHERE c IS NULL)` is deterministic
in every dialect. -/
example [LawfulDialect D] (u : D.Ty) :
    Expr.Deterministic (D := D) (Γ := []) []
      (.quant .any (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))
        (.lit (some (D.ofBool true)))) :=
  Expr.deterministic_sound rfl

end Sqlemma
