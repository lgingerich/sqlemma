module

public import Sqlemma.CatalogSound
public import Sqlemma.Normalize

/-!
# Soundness of `normalize` and `checkEquiv`

Proves:
* `normalize_sound`: for any constraints `C`, guarantee `level` and `fuel`,
  `(normalize C level fuel p).1` is related to `p` by `Rel level C` (`SPEC.md` §8.3).
* `normalizeRule_sound`: `normalizeRule C level fuel` is a sound `Rule D`.
* `checkEquiv_sound`: whenever `checkEquiv C fuel p q = .equal`, `Equiv C p q`
  holds (`SPEC.md` §8.3).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- If `g` is at or above `level`, then `Rel g C p q` implies `Rel level C p q`. -/
theorem Rel.of_atLeast {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {g level : Guarantee} {p q : Plan D Γ s}
    (hle : g.atLeast level = true) (h : Rel g C p q) :
    Rel level C p q := fun M hM ρ => by
  have hrel := h M hM ρ
  cases g <;> cases level
  · exact hrel
  · exact Outcomes.Rel.of_equiv _ hrel
  · exact Outcomes.Rel.of_equiv _ hrel
  · cases hle
  · exact hrel
  · exact Outcomes.Rel.to_removeErr hrel
  · cases hle
  · cases hle
  · exact hrel

/-- Every entry returned by `resolvePhaseRules table names` belongs to `table`. -/
theorem resolvePhaseRules_mem {table : List (CatalogEntry D)} {names : List String}
    {e : CatalogEntry D} (h : e ∈ resolvePhaseRules table names) : e ∈ table := by
  simp only [resolvePhaseRules, List.mem_filterMap] at h
  obtain ⟨_, _, hfind⟩ := h
  exact List.mem_of_find?_eq_some hfind

/-- `tryEntriesAtRoot` returns a plan related to its input at `level` whenever
every entry in `entries` belongs to `catalog C`. -/
theorem tryEntriesAtRoot_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee} :
    ∀ {entries : List (CatalogEntry D)},
      (∀ e ∈ entries, e ∈ catalog C) →
      ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
        tryEntriesAtRoot level entries p = some (q, t) → Rel level C p q
  | [], _, _, _, _, _, _, h => nomatch h
  | entry :: rest, hmem, _, _, p, q, t, h => by
    simp only [tryEntriesAtRoot] at h
    cases hrule : entry.rule p with
    | none =>
      rw [hrule] at h
      exact tryEntriesAtRoot_sound (fun e he => hmem e (List.mem_cons_of_mem _ he)) h
    | some res =>
      rw [hrule] at h
      dsimp only at h
      rcases res with ⟨q', g⟩
      by_cases hle : g.atLeast level = true
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact Rel.of_atLeast hle (catalog_sound entry (hmem entry List.mem_cons_self) hrule)
      · simp only [hle] at h
        exact tryEntriesAtRoot_sound (fun e he => hmem e (List.mem_cons_of_mem _ he)) h

/-- `tryRulesAtRoot` returns a plan related to its input at `level`. -/
theorem tryRulesAtRoot_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    (names : List String) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep}
    (h : tryRulesAtRoot C level names p = some (q, t)) : Rel level C p q :=
  tryEntriesAtRoot_sound (fun _ he => resolvePhaseRules_mem he) h

private theorem orElse_eq_some {α : Type} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ f () = some x := by
  cases o with
  | none => exact Or.inr h
  | some _ => exact Or.inl h

private theorem stepPhasePlans_sound {C : List (Constraint D)} {level : Guarantee} {Γ : Ctx D}
    {f : {s : Schema D} → Plan D Γ s → Option (Plan D Γ s × TraceStep)}
    (hf : ∀ {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
      f p = some (q, t) → Rel level C p q) :
    ∀ (idx : Nat) {ss : List (Schema D)} {ps ps' : Plans D Γ ss} {t : TraceStep},
      stepPhasePlans f idx ps = some (ps', t) → Plans.Rel level C ps ps'
  | _, _, .nil, _, _, h => by cases h
  | idx, _, .cons p ps, _, _, h => by
    simp only [stepPhasePlans] at h
    rcases orElse_eq_some h with hp | hps
    · obtain ⟨⟨p', _⟩, hp', heq⟩ := Option.map_eq_some_iff.mp hp
      cases heq
      exact evalPlans_congr (hf hp') (Plans.Rel.refl level C ps)
    · obtain ⟨⟨ps', _⟩, hps', heq⟩ := Option.map_eq_some_iff.mp hps
      cases heq
      exact evalPlans_congr (Rel.refl level C p) (stepPhasePlans_sound hf (idx + 1) hps')

/-- `stepEntries` returns a plan related to its input at `level` whenever every
entry in `entries` belongs to `catalog C`. -/
theorem stepEntries_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {entries : List (CatalogEntry D)} (hmem : ∀ e ∈ entries, e ∈ catalog C) :
    ∀ (depth : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
      stepEntries level entries depth p = some (q, t) → Rel level C p q
  | 0, _, _, _, _, _, h => nomatch h
  | depth + 1, _, _, p, q, t, h => by
    simp only [stepEntries] at h
    rcases orElse_eq_some h with hroot | hchild
    · exact tryEntriesAtRoot_sound hmem hroot
    · cases p with
      | scan _ | values _ | relRef _ => cases hchild
      | filter p' e =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact filter_congr (stepEntries_sound hmem depth hq') (Expr.Rel.refl level C e)
      | project p' es =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact project_congr (stepEntries_sound hmem depth hq') (Exprs.Rel.refl level C es)
      | distinct p' =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact distinct_congr (stepEntries_sound hmem depth hq')
      | limit p' ks f o =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact limit_congr ks f o (stepEntries_sound hmem depth hq')
      | aggregate p' grp aggs =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact aggregate_congr grp aggs (stepEntries_sound hmem depth hq')
      | window p' calls =>
        obtain ⟨⟨q', _⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact window_congr calls (stepEntries_sound hmem depth hq')
      | join k l r c =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', _⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          exact join_congr k (stepEntries_sound hmem depth hl') (Rel.refl level C r)
            (Expr.Rel.refl level C c)
        · obtain ⟨⟨r', _⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          exact join_congr k (Rel.refl level C l) (stepEntries_sound hmem depth hr')
            (Expr.Rel.refl level C c)
      | setOp op all l r =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', _⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          exact setOp_congr op all (stepEntries_sound hmem depth hl') (Rel.refl level C r)
        · obtain ⟨⟨r', _⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          exact setOp_congr op all (Rel.refl level C l) (stepEntries_sound hmem depth hr')
      | depJoin k l r c =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', _⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          exact depJoin_congr k (stepEntries_sound hmem depth hl') (Rel.refl level C r)
            (Expr.Rel.refl level C c)
        · obtain ⟨⟨r', _⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          exact depJoin_congr k (Rel.refl level C l) (stepEntries_sound hmem depth hr')
            (Expr.Rel.refl level C c)
      | letRel b body =>
        rcases orElse_eq_some hchild with hb | hbody
        · obtain ⟨⟨b', _⟩, hb', heq⟩ := Option.map_eq_some_iff.mp hb
          cases heq
          exact letRel_congr (stepEntries_sound hmem depth hb') (Rel.refl level C body)
        · obtain ⟨⟨body', _⟩, hbody', heq⟩ := Option.map_eq_some_iff.mp hbody
          cases heq
          exact letRel_congr (Rel.refl level C b) (stepEntries_sound hmem depth hbody')
      | letRec all base step body =>
        rcases orElse_eq_some hchild with hbase | hrest
        · obtain ⟨⟨base', _⟩, hbase', heq⟩ := Option.map_eq_some_iff.mp hbase
          cases heq
          exact letRec_congr all (stepEntries_sound hmem depth hbase') (Rel.refl level C step)
            (Rel.refl level C body)
        · rcases orElse_eq_some hrest with hstep | hbody
          · obtain ⟨⟨step', _⟩, hstep', heq⟩ := Option.map_eq_some_iff.mp hstep
            cases heq
            exact letRec_congr all (Rel.refl level C base) (stepEntries_sound hmem depth hstep')
              (Rel.refl level C body)
          · obtain ⟨⟨body', _⟩, hbody', heq⟩ := Option.map_eq_some_iff.mp hbody
            cases heq
            exact letRec_congr all (Rel.refl level C base) (Rel.refl level C step)
              (stepEntries_sound hmem depth hbody')
      | opaquePlan op ps =>
        obtain ⟨⟨ps', _⟩, hps', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        exact opaquePlan_congr op
          (stepPhasePlans_sound (fun h' => stepEntries_sound hmem depth h') 0 hps')

/-- `stepPhase` returns a plan related to its input at `level`. -/
theorem stepPhase_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    (names : List String) (depth : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s}
    {t : TraceStep} (h : stepPhase C level names depth p = some (q, t)) : Rel level C p q :=
  stepEntries_sound (fun _ he => resolvePhaseRules_mem he) depth h

/-- `runEntries` returns a plan related to its input at `level` whenever every
entry in `entries` belongs to `catalog C`. -/
theorem runEntries_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {entries : List (CatalogEntry D)} (hmem : ∀ e ∈ entries, e ∈ catalog C) (depth : Nat) :
    ∀ (fuel : Nat) {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s),
      Rel level C p (runEntries level entries depth fuel p).1
  | 0, _, _, p => Rel.refl level C p
  | fuel + 1, _, _, p => by
    simp only [runEntries]
    cases hstep : stepEntries level entries depth p with
    | none => exact Rel.refl level C p
    | some res =>
      rcases res with ⟨q, step⟩
      exact Rel.trans (stepEntries_sound hmem depth hstep) (runEntries_sound hmem depth fuel q)

/-- `runPhase` returns a plan related to its input at `level`. -/
theorem runPhase_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    (names : List String) (depth fuel : Nat) {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Rel level C p (runPhase C level names depth fuel p).1 :=
  runEntries_sound (fun _ he => resolvePhaseRules_mem he) depth fuel p

/-- Soundness of the multi-phase normalizer: for any constraints `C`, guarantee
`level`, and `fuel`, the normalized plan is related to the input plan at `level`
(`SPEC.md` §8.3). -/
theorem normalize_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {fuel : Nat} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Rel level C p (normalize C level fuel p).1 := by
  simp only [normalize, normalizeWithPhases, mkNormPhases]
  have hmem : ∀ names, ∀ e ∈ resolvePhaseRules (catalog C) names, e ∈ catalog C :=
    fun _ _ he => resolvePhaseRules_mem he
  exact Rel.trans (runEntries_sound (level := level) (hmem simplifyRules) fuel fuel p)
    (Rel.trans (runEntries_sound (level := level) (hmem decorrelateRules) fuel fuel _)
      (Rel.trans (runEntries_sound (level := level) (hmem filterPushRules) fuel fuel _)
        (Rel.trans (runEntries_sound (level := level) (hmem projectRules) fuel fuel _)
          (runEntries_sound (level := level) (hmem simplifyRules) fuel fuel _))))

/-- Soundness of `normalizeRule`. -/
theorem normalizeRule_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {fuel : Nat} {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : normalizeRule C level fuel p = some (q, g)) :
    Rel g C p q := by
  dsimp only [normalizeRule] at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact normalize_sound p

/-- Soundness of `checkEquiv`: when `checkEquiv C fuel p q = .equal`, the two
plans are semantically equivalent under `C` (`SPEC.md` §8.3). -/
theorem checkEquiv_sound [LawfulDialect D] {C : List (Constraint D)} {fuel : Nat}
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s}
    (h : checkEquiv C fuel p q = .equal) :
    Equiv C p q := by
  unfold checkEquiv at h
  split at h
  · rename_i heq
    have hp : Equiv C p (normalize C .equiv fuel p).1 := normalize_sound p
    have hq : Equiv C q (normalize C .equiv fuel q).1 := normalize_sound q
    rw [heq] at hp
    exact fun M hM ρ => (hp M hM ρ).trans (hq M hM ρ).symm
  · cases h

end Sqlemma
