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

private theorem min_atLeast_left (a b : Guarantee) : a.atLeast (Guarantee.min a b) = true := by
  cases a <;> cases b <;> rfl

private theorem min_atLeast_right (a b : Guarantee) : b.atLeast (Guarantee.min a b) = true := by
  cases a <;> cases b <;> rfl

private theorem min_atLeast_of {a b level : Guarantee}
    (ha : a.atLeast level = true) (hb : b.atLeast level = true) :
    (Guarantee.min a b).atLeast level = true := by
  cases a <;> cases b <;> cases level <;> first | rfl | exact ha | exact hb

private theorem traceGuarantee_append (t₁ t₂ : List TraceStep) :
    traceGuarantee (t₁ ++ t₂) = Guarantee.min (traceGuarantee t₁) (traceGuarantee t₂) := by
  induction t₁ with
  | nil => simp only [List.nil_append, traceGuarantee, Guarantee.min]
  | cons s rest ih =>
    simp only [List.cons_append, traceGuarantee, ih]
    cases s.guarantee <;> cases traceGuarantee rest <;> cases traceGuarantee t₂ <;> rfl

private theorem rel_trans_min {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {g₁ g₂ : Guarantee} {p q r : Plan D Γ s}
    (h₁ : Rel g₁ C p q) (h₂ : Rel g₂ C q r) :
    Rel (Guarantee.min g₁ g₂) C p r :=
  Rel.trans (Rel.of_atLeast (min_atLeast_left g₁ g₂) h₁)
    (Rel.of_atLeast (min_atLeast_right g₁ g₂) h₂)

/-- `tryEntriesAtRoot` returns a plan related to its input at the step's own
guarantee (which is at or above `level`) whenever every entry belongs to `catalog C`. -/
private theorem tryEntriesAtRoot_sound_step [LawfulDialect D] {C : List (Constraint D)}
    {level : Guarantee} :
    ∀ {entries : List (CatalogEntry D)},
      (∀ e ∈ entries, e ∈ catalog C) →
      ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
        tryEntriesAtRoot level entries p = some (q, t) →
          Rel t.guarantee C p q ∧ t.guarantee.atLeast level = true
  | [], _, _, _, _, _, _, h => nomatch h
  | entry :: rest, hmem, _, _, p, q, t, h => by
    simp only [tryEntriesAtRoot] at h
    cases hrule : entry.rule p with
    | none =>
      rw [hrule] at h
      exact tryEntriesAtRoot_sound_step (fun e he => hmem e (List.mem_cons_of_mem _ he)) h
    | some res =>
      rw [hrule] at h
      dsimp only at h
      rcases res with ⟨q', g⟩
      by_cases hle : g.atLeast level = true
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨catalog_sound entry (hmem entry List.mem_cons_self) hrule, hle⟩
      · simp only [hle] at h
        exact tryEntriesAtRoot_sound_step (fun e he => hmem e (List.mem_cons_of_mem _ he)) h

/-- `tryEntriesAtRoot` returns a plan related to its input at `level` whenever
every entry in `entries` belongs to `catalog C`. -/
theorem tryEntriesAtRoot_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {entries : List (CatalogEntry D)} (hmem : ∀ e ∈ entries, e ∈ catalog C)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep}
    (h : tryEntriesAtRoot level entries p = some (q, t)) : Rel level C p q :=
  let ⟨hr, hle⟩ := tryEntriesAtRoot_sound_step hmem h
  Rel.of_atLeast hle hr

private theorem orElse_eq_some {α : Type} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ f () = some x := by
  cases o with
  | none => exact Or.inr h
  | some _ => exact Or.inl h

private theorem stepPhasePlans_sound_step {C : List (Constraint D)} {level : Guarantee} {Γ : Ctx D}
    {f : {s : Schema D} → Plan D Γ s → Option (Plan D Γ s × TraceStep)}
    (hf : ∀ {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
      f p = some (q, t) → Rel t.guarantee C p q ∧ t.guarantee.atLeast level = true) :
    ∀ (idx : Nat) {ss : List (Schema D)} {ps ps' : Plans D Γ ss} {t : TraceStep},
      stepPhasePlans f idx ps = some (ps', t) →
        Plans.Rel t.guarantee C ps ps' ∧ t.guarantee.atLeast level = true
  | _, _, .nil, _, _, h => by cases h
  | idx, _, .cons p ps, _, _, h => by
    simp only [stepPhasePlans] at h
    rcases orElse_eq_some h with hp | hps
    · obtain ⟨⟨p', t'⟩, hp', heq⟩ := Option.map_eq_some_iff.mp hp
      cases heq
      obtain ⟨hr, hle⟩ := hf hp'
      exact ⟨evalPlans_congr hr (Plans.Rel.refl t'.guarantee C ps), hle⟩
    · obtain ⟨⟨ps', t'⟩, hps', heq⟩ := Option.map_eq_some_iff.mp hps
      cases heq
      obtain ⟨hr, hle⟩ := stepPhasePlans_sound_step hf (idx + 1) hps'
      exact ⟨evalPlans_congr (Rel.refl t'.guarantee C p) hr, hle⟩

private theorem stepEntries_sound_step [LawfulDialect D] {C : List (Constraint D)}
    {level : Guarantee} {entries : List (CatalogEntry D)}
    (hmem : ∀ e ∈ entries, e ∈ catalog C) :
    ∀ (depth : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep},
      stepEntries level entries depth p = some (q, t) →
        Rel t.guarantee C p q ∧ t.guarantee.atLeast level = true
  | 0, _, _, _, _, _, h => nomatch h
  | depth + 1, _, _, p, q, t, h => by
    simp only [stepEntries] at h
    rcases orElse_eq_some h with hroot | hchild
    · exact tryEntriesAtRoot_sound_step hmem hroot
    · cases p with
      | scan _ | values _ | relRef _ => cases hchild
      | filter p' e =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨filter_congr hr (Expr.Rel.refl t'.guarantee C e), hle⟩
      | project p' es =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨project_congr hr (Exprs.Rel.refl t'.guarantee C es), hle⟩
      | distinct p' =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨distinct_congr hr, hle⟩
      | limit p' ks f o =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨limit_congr ks f o hr, hle⟩
      | aggregate p' grp aggs =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨aggregate_congr grp aggs hr, hle⟩
      | window p' calls =>
        obtain ⟨⟨q', t'⟩, hq', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hr, hle⟩ := stepEntries_sound_step hmem depth hq'
        exact ⟨window_congr calls hr, hle⟩
      | join k l r c =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', t'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hl'
          exact ⟨join_congr k hrel (Rel.refl t'.guarantee C r) (Expr.Rel.refl t'.guarantee C c), hle⟩
        · obtain ⟨⟨r', t'⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hr'
          exact ⟨join_congr k (Rel.refl t'.guarantee C l) hrel (Expr.Rel.refl t'.guarantee C c), hle⟩
      | setOp op all l r =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', t'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hl'
          exact ⟨setOp_congr op all hrel (Rel.refl t'.guarantee C r), hle⟩
        · obtain ⟨⟨r', t'⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hr'
          exact ⟨setOp_congr op all (Rel.refl t'.guarantee C l) hrel, hle⟩
      | depJoin k l r c =>
        rcases orElse_eq_some hchild with hl | hr
        · obtain ⟨⟨l', t'⟩, hl', heq⟩ := Option.map_eq_some_iff.mp hl
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hl'
          exact ⟨depJoin_congr k hrel (Rel.refl t'.guarantee C r) (Expr.Rel.refl t'.guarantee C c), hle⟩
        · obtain ⟨⟨r', t'⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hr'
          exact ⟨depJoin_congr k (Rel.refl t'.guarantee C l) hrel (Expr.Rel.refl t'.guarantee C c), hle⟩
      | letRel b body =>
        rcases orElse_eq_some hchild with hb | hbody
        · obtain ⟨⟨b', t'⟩, hb', heq⟩ := Option.map_eq_some_iff.mp hb
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hb'
          exact ⟨letRel_congr hrel (Rel.refl t'.guarantee C body), hle⟩
        · obtain ⟨⟨body', t'⟩, hbody', heq⟩ := Option.map_eq_some_iff.mp hbody
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hbody'
          exact ⟨letRel_congr (Rel.refl t'.guarantee C b) hrel, hle⟩
      | letRec all base step body =>
        rcases orElse_eq_some hchild with hbase | hrest
        · obtain ⟨⟨base', t'⟩, hbase', heq⟩ := Option.map_eq_some_iff.mp hbase
          cases heq
          obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hbase'
          exact ⟨letRec_congr all hrel (Rel.refl t'.guarantee C step) (Rel.refl t'.guarantee C body), hle⟩
        · rcases orElse_eq_some hrest with hstep | hbody
          · obtain ⟨⟨step', t'⟩, hstep', heq⟩ := Option.map_eq_some_iff.mp hstep
            cases heq
            obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hstep'
            exact ⟨letRec_congr all (Rel.refl t'.guarantee C base) hrel (Rel.refl t'.guarantee C body), hle⟩
          · obtain ⟨⟨body', t'⟩, hbody', heq⟩ := Option.map_eq_some_iff.mp hbody
            cases heq
            obtain ⟨hrel, hle⟩ := stepEntries_sound_step hmem depth hbody'
            exact ⟨letRec_congr all (Rel.refl t'.guarantee C base) (Rel.refl t'.guarantee C step) hrel, hle⟩
      | opaquePlan op ps =>
        obtain ⟨⟨ps', t'⟩, hps', heq⟩ := Option.map_eq_some_iff.mp hchild
        cases heq
        obtain ⟨hrel, hle⟩ := stepPhasePlans_sound_step (fun h' => stepEntries_sound_step hmem depth h') 0 hps'
        exact ⟨opaquePlan_congr op hrel, hle⟩

/-- `stepEntries` returns a plan related to its input at `level` whenever every
entry in `entries` belongs to `catalog C`. -/
theorem stepEntries_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {entries : List (CatalogEntry D)} (hmem : ∀ e ∈ entries, e ∈ catalog C)
    (depth : Nat) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {t : TraceStep}
    (h : stepEntries level entries depth p = some (q, t)) : Rel level C p q :=
  let ⟨hr, hle⟩ := stepEntries_sound_step hmem depth h
  Rel.of_atLeast hle hr

private theorem runEntries_sound_trace [LawfulDialect D] {C : List (Constraint D)}
    {level : Guarantee} {entries : List (CatalogEntry D)}
    (hmem : ∀ e ∈ entries, e ∈ catalog C) (depth : Nat) :
    ∀ (fuel : Nat) {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s),
      Rel (traceGuarantee (runEntries level entries depth fuel p).2) C p
        (runEntries level entries depth fuel p).1 ∧
      (traceGuarantee (runEntries level entries depth fuel p).2).atLeast level = true
  | 0, _, _, p => ⟨Rel.refl .equiv C p, rfl⟩
  | fuel + 1, _, _, p => by
    simp only [runEntries]
    cases hstep : stepEntries level entries depth p with
    | none => exact ⟨Rel.refl .equiv C p, rfl⟩
    | some res =>
      rcases res with ⟨q, step⟩
      obtain ⟨hstepRel, hstepLe⟩ := stepEntries_sound_step hmem depth hstep
      obtain ⟨hrestRel, hrestLe⟩ := runEntries_sound_trace hmem depth fuel q
      exact ⟨rel_trans_min hstepRel hrestRel, min_atLeast_of hstepLe hrestLe⟩

/-- `runEntries` returns a plan related to its input at `level` whenever every
entry in `entries` belongs to `catalog C`. -/
theorem runEntries_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {entries : List (CatalogEntry D)} (hmem : ∀ e ∈ entries, e ∈ catalog C) (depth : Nat)
    (fuel : Nat) {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Rel level C p (runEntries level entries depth fuel p).1 :=
  let ⟨hr, hle⟩ := runEntries_sound_trace hmem depth fuel p
  Rel.of_atLeast hle hr

private theorem postDecorrelate_sound_trace [LawfulDialect D] {C : List (Constraint D)}
    {level : Guarantee} {phases : NormPhases D}
    (hsimp : ∀ e ∈ phases.simplify, e ∈ catalog C) (fuel : Nat) {Γ : Ctx D} {s : Schema D}
    {p₀ : Plan D Γ s} (res : Plan D Γ s × List TraceStep)
    (hres : Rel (traceGuarantee res.2) C p₀ res.1 ∧ (traceGuarantee res.2).atLeast level = true) :
    Rel (traceGuarantee (postDecorrelate phases level fuel res).2) C p₀
      (postDecorrelate phases level fuel res).1 ∧
    (traceGuarantee (postDecorrelate phases level fuel res).2).atLeast level = true := by
  rcases res with ⟨p, t⟩
  cases t with
  | nil => exact hres
  | cons st rest =>
    simp only [postDecorrelate, traceGuarantee_append]
    obtain ⟨hsimpRel, hsimpLe⟩ := runEntries_sound_trace (level := level) hsimp fuel fuel p
    exact ⟨rel_trans_min hres.1 hsimpRel, min_atLeast_of hres.2 hsimpLe⟩

/-- Soundness of the multi-phase normalizer at the weakest guarantee actually
recorded in its trace (`traceGuarantee`), which is at or above `level`. -/
theorem normalize_sound_trace [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {fuel : Nat} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Rel (traceGuarantee (normalize C level fuel p).2) C p (normalize C level fuel p).1 ∧
    (traceGuarantee (normalize C level fuel p).2).atLeast level = true := by
  simp only [normalize, normalizeWithPhases, mkNormPhases, mkNormPhasesFromTable]
  have hmem : ∀ names, ∀ e ∈ resolvePhaseRules (catalog C) names, e ∈ catalog C :=
    fun _ _ he => resolvePhaseRules_mem he
  obtain ⟨hr1, hl1⟩ := runEntries_sound_trace (level := level) (hmem simplifyRules) fuel fuel p
  obtain ⟨hr2, hl2⟩ := postDecorrelate_sound_trace (phases := mkNormPhases C) (hmem simplifyRules) fuel _
    (runEntries_sound_trace (level := level) (hmem decorrelateRules) fuel fuel _)
  obtain ⟨hr3, hl3⟩ := runEntries_sound_trace (level := level) (hmem filterPushRules) fuel fuel _
  obtain ⟨hr4, hl4⟩ := runEntries_sound_trace (level := level) (hmem projectRules) fuel fuel _
  obtain ⟨hr5, hl5⟩ := runEntries_sound_trace (level := level) (hmem simplifyRules) fuel fuel _
  simp only [traceGuarantee_append]
  exact ⟨rel_trans_min (rel_trans_min (rel_trans_min (rel_trans_min hr1 hr2) hr3) hr4) hr5,
    min_atLeast_of (min_atLeast_of (min_atLeast_of (min_atLeast_of hl1 hl2) hl3) hl4) hl5⟩

/-- Soundness of the multi-phase normalizer: for any constraints `C`, guarantee
`level`, and `fuel`, the normalized plan is related to the input plan at `level`
(`SPEC.md` §8.3). -/
theorem normalize_sound [LawfulDialect D] {C : List (Constraint D)} {level : Guarantee}
    {fuel : Nat} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Rel level C p (normalize C level fuel p).1 :=
  let ⟨hr, hle⟩ := normalize_sound_trace p
  Rel.of_atLeast hle hr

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
    exact (normalize_sound_trace p).1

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
