import Runner.Falsify.Registry
import SqlemmaProofs

/-!
# Soundness of the falsification registry

Proves that every probe in `Runner/Falsify/Registry.lean` (`Sqlemma.Runner.probes`)
satisfies the guarantee it emits (`SPEC.md` §9.4):

* every `(q, g) ∈ pr.rewrites p` satisfies `Rel g C p q`;
* every `⟨u, a, b, g⟩ ∈ pr.pairs p` satisfies `Rel g C a b`.

Because the theorem quantifies over `pr ∈ probes`, adding a rule or law to
`Runner/Falsify/Registry.lean`, or changing a guarantee tag there without a
matching proof, fails `lake test` here.
-/

namespace Sqlemma.Tests

open Sqlemma.Runner

variable {D : Dialect}

/-- A probe is sound under constraints `C` when every rewrite or pair it emits
satisfies the guarantee it attaches. -/
def ProbeSound (C : List (Constraint D)) (pr : Probe D) : Prop :=
  (∀ {s : Schema D} (p q : Plan D [] s) (g : Guarantee),
    (q, g) ∈ pr.rewrites p → Rel g C p q) ∧
  (∀ {s u : Schema D} (p : Plan D [] s) (a b : Plan D [] u) (g : Guarantee),
    ⟨u, a, b, g⟩ ∈ pr.pairs p → Rel g C a b)

/-- A relation proved under no constraints (`[]`) holds under any constraints `C`. -/
private theorem rel_of_empty {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {g : Guarantee} {p q : Plan D Γ s} (h : Rel g [] p q) : Rel g C p q :=
  fun M _ ρ => h M (fun _ hc => nomatch hc) ρ

private theorem probeSound_ofRule {C : List (Constraint D)} {name : String}
    {gs : List Guarantee} {r : Rule D}
    (hr : ∀ {s : Schema D} {p q : Plan D [] s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ProbeSound C (Probe.ofRule name gs r) := by
  refine ⟨fun p q g h => ?_, fun _ _ _ _ h => by cases h⟩
  simp only [Probe.ofRule, Option.mem_toList] at h
  exact hr h

private theorem probeSound_ofRuleOn {C : List (Constraint D)} {name : String}
    {gs : List Guarantee} {r : Rule D} {lhs : LhsBuilder D}
    (hr : ∀ {s : Schema D} {p q : Plan D [] s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ProbeSound C (Probe.ofRuleOn name gs r lhs) := by
  refine ⟨fun _ _ _ h => (by cases h), fun p a b g h => ?_⟩
  simp only [Probe.ofRuleOn, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨u', q⟩, _, ⟨q', g'⟩, hreq, heq⟩ := h
  cases heq
  exact hr hreq

private theorem ruleEntry_probes_sound {C : List (Constraint D)} {e : RuleEntry D}
    (hr : ∀ {s : Schema D} {p q : Plan D [] s} {g : Guarantee},
      e.rule p = some (q, g) → Rel g C p q) :
    ∀ pr ∈ e.probes, ProbeSound C pr := by
  intro pr hpr
  unfold RuleEntry.probes at hpr
  rcases List.mem_cons.mp hpr with rfl | htail
  · exact probeSound_ofRule hr
  · split at htail
    · cases htail
    · rcases List.mem_singleton.mp htail with rfl
      exact probeSound_ofRuleOn hr

private theorem ruleEntry_expr_sound [LawfulDialect D] {C : List (Constraint D)} {name : String}
    {gs : List Guarantee} {r : ExprRule D} {lhs : List (PredicateBuilder D)}
    (hr : ∀ {Γ : Ctx D} {t : D.Ty} {e e' : Expr D Γ t} {g : Guarantee},
      r e = some (e', g) → Expr.Rel g C e e') :
    ∀ pr ∈ (RuleEntry.expr name gs r lhs).probes, ProbeSound C pr :=
  ruleEntry_probes_sound fun h => Plan.rewriteExpr_sound (fun _ _ _ he => hr he) h

private theorem probeSound_ofLaw {C : List (Constraint D)} {name : String} {g : Guarantee}
    {ps : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u)}
    (hp : ∀ {s u : Schema D} (p : Plan D [] s) (a b : Plan D [] u),
      ⟨u, a, b⟩ ∈ ps p → Rel g C a b) :
    ProbeSound C (Probe.ofLaw name g ps) := by
  refine ⟨fun _ _ _ h => (by cases h), fun p a b g' h => ?_⟩
  simp only [Probe.ofLaw, List.mem_map] at h
  obtain ⟨⟨u', a', b'⟩, hmem, heq⟩ := h
  cases heq
  exact hp p a' b' hmem

private theorem probeSound_ofPredicateLaw [LawfulDialect D] {C : List (Constraint D)} {name : String} {g : Guarantee}
    {f : {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy × Expr D Γ D.boolTy)}
    (hf : ∀ {Γ : Ctx D} (e x y : Expr D Γ D.boolTy), (x, y) ∈ f e → Expr.Rel g C x y) :
    ProbeSound C (Probe.ofPredicateLaw name g f) := by
  refine probeSound_ofLaw fun p a b h => ?_
  simp only [List.mem_map] at h
  obtain ⟨⟨a', b'⟩, hmem, heq⟩ := h
  cases heq
  cases p with
  | filter p₀ e =>
    simp only [predicatePairs, List.mem_map] at hmem
    obtain ⟨⟨x, y⟩, hxy, hpair⟩ := hmem
    cases hpair
    exact filter_congr (Rel.refl g C p₀) (hf e x y hxy)
  | join k l r c =>
    simp only [predicatePairs, List.mem_map] at hmem
    obtain ⟨⟨x, y⟩, hxy, hpair⟩ := hmem
    cases hpair
    exact join_congr k (Rel.refl g C l) (Rel.refl g C r) (hf c x y hxy)
  | scan _ | values _ | project _ _ | distinct _ | setOp _ _ _ _ | limit _ _ _ _ | aggregate _ _ _
      | depJoin _ _ _ _ | letRel _ _ | relRef _ =>
    cases hmem

/-- Every probe in `Sqlemma.Runner.rules` is sound. -/
theorem registry_rules_sound [LawfulDialect D] {C : List (Constraint D)} :
    ∀ e ∈ rules (D := D), ∀ pr ∈ e.probes, ProbeSound C pr := by
  intro e he
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact ruleEntry_probes_sound filterSplit_sound
  · exact ruleEntry_probes_sound filterMerge_sound
  · exact ruleEntry_probes_sound filterComm_sound
  · exact ruleEntry_probes_sound filterTrue_sound
  · exact ruleEntry_probes_sound filterFalse_sound
  · exact ruleEntry_probes_sound filterPushUnion_sound
  · exact ruleEntry_probes_sound filterIntoJoin_sound
  · exact ruleEntry_probes_sound filterPushJoinLeft_sound
  · exact ruleEntry_probes_sound filterPushJoinRight_sound
  · exact ruleEntry_probes_sound filterPushDistinct_sound
  · exact ruleEntry_probes_sound filterPushProject_sound
  · exact ruleEntry_probes_sound joinComm_sound
  · exact ruleEntry_probes_sound joinAssocRight_sound
  · exact ruleEntry_probes_sound joinAssocLeft_sound
  · exact ruleEntry_probes_sound joinFalse_sound
  · exact ruleEntry_probes_sound joinCondSplit_sound
  · exact ruleEntry_probes_sound leftJoinToInner_sound
  · exact ruleEntry_probes_sound fullJoinToLeft_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (leftJoinElimUnique_sound h)
  · exact ruleEntry_probes_sound unionComm_sound
  · exact ruleEntry_probes_sound unionAssoc_sound
  · exact ruleEntry_probes_sound unionEmpty_sound
  · exact ruleEntry_probes_sound unionDistinctComm_sound
  · exact ruleEntry_probes_sound unionDistinctAssoc_sound
  · exact ruleEntry_probes_sound unionDistinctEmpty_sound
  · exact ruleEntry_probes_sound intersectComm_sound
  · exact ruleEntry_probes_sound intersectAssoc_sound
  · exact ruleEntry_probes_sound intersectEmpty_sound
  · exact ruleEntry_probes_sound exceptEmptyRight_sound
  · exact ruleEntry_probes_sound exceptEmptyLeft_sound
  · exact ruleEntry_probes_sound distinctIdem_sound
  · exact ruleEntry_probes_sound distinctValues_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (distinctUnique_sound h)
  · exact ruleEntry_probes_sound filterPushAggregate_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (aggKeysNoCalls_sound h)
  · exact ruleEntry_probes_sound fun h => rel_of_empty (aggUniqueSimplify_sound h)
  · exact ruleEntry_probes_sound aggDupInsensitiveDrop_sound
  · exact ruleEntry_probes_sound limitZero_sound
  · exact ruleEntry_probes_sound limitNoneZero_sound
  · exact ruleEntry_probes_sound limitProject_sound
  · exact ruleEntry_probes_sound limitPushUnionAll_sound
  · exact ruleEntry_probes_sound projectId_sound
  · exact ruleEntry_probes_sound projectFuse_sound
  · exact ruleEntry_probes_sound projectPrune_sound
  · exact ruleEntry_probes_sound projectPushUnion_sound
  · exact ruleEntry_probes_sound filterQuantToDepJoin_sound
  · exact ruleEntry_probes_sound subqueryToDepJoin_sound
  · exact ruleEntry_probes_sound depJoinToJoin_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (singleToLeft_sound h)
  · exact ruleEntry_probes_sound antiNAToAnti_sound
  · exact ruleEntry_probes_sound quantFilterToJoin_sound
  · exact ruleEntry_probes_sound depJoinFilter_sound
  · exact ruleEntry_probes_sound depJoinProject_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (depJoinDomain_sound h)
  · exact ruleEntry_probes_sound fun h => rel_of_empty (depJoinAggregate_sound h)
  · exact ruleEntry_probes_sound fun h => rel_of_empty (depJoinSetOp_sound h)
  · exact ruleEntry_probes_sound fun h => rel_of_empty (depJoinDistinct_sound h)
  · exact ruleEntry_probes_sound depJoinProjectExprs_sound
  · exact ruleEntry_probes_sound depJoinJoin_sound
  · exact ruleEntry_probes_sound depJoinValues_sound
  · exact ruleEntry_probes_sound fun h => rel_of_empty (decorrelate_sound 20 h)
  · exact ruleEntry_expr_sound andComm_sound
  · exact ruleEntry_expr_sound orComm_sound
  · exact ruleEntry_expr_sound andAssoc_sound
  · exact ruleEntry_expr_sound orAssoc_sound
  · exact ruleEntry_expr_sound notAnd_sound
  · exact ruleEntry_expr_sound notOr_sound
  · exact ruleEntry_expr_sound notNot_sound
  · exact ruleEntry_expr_sound andTrue_sound
  · exact ruleEntry_expr_sound orFalse_sound
  · exact ruleEntry_expr_sound andFalse_sound
  · exact ruleEntry_expr_sound orTrue_sound
  · exact ruleEntry_expr_sound iteLit_sound
  · exact ruleEntry_expr_sound coalesceNull_sound
  · exact ruleEntry_expr_sound coalesceAssoc_sound
  · exact ruleEntry_expr_sound coalesceNotNull_sound
  · exact ruleEntry_expr_sound isNullNotNull_sound

/-- Every law probe in `Sqlemma.Runner.laws` is sound. -/
theorem registry_laws_sound [LawfulDialect D] {C : List (Constraint D)} :
    ∀ pr ∈ laws (D := D), ProbeSound C pr := by
  intro pr hpr
  simp only [laws, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · refine probeSound_ofPredicateLaw fun _ _ _ h => ?_
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Expr.and_self _
  · refine probeSound_ofPredicateLaw fun _ _ _ h => ?_
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Expr.or_self _
  · refine probeSound_ofPredicateLaw fun _ _ _ h => ?_
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Expr.coalesce_self _
  · refine probeSound_ofPredicateLaw fun _ _ _ h => ?_
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Expr.ite_self _ _
  · refine probeSound_ofPredicateLaw fun _ _ _ h => ?_
    split at h
    · rename_i he
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Expr.ite_self_equiv _ _ (Expr.errorFree_sound he)
    · cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    cases p with
    | filter p₀ e =>
      simp only [partitionPairs, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at h
      cases h
      exact filter_partition p₀ e
    | scan _ | values _ | project _ _ | distinct _ | join _ _ _ _ | setOp _ _ _ _ | limit _ _ _ _ | aggregate _ _ _
      | depJoin _ _ _ _ | letRel _ _ | relRef _ => cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    cases p with
    | filter p₀ e =>
      simp only [partitionPairs, Bool.true_and, Bool.false_and, Bool.or_false] at h
      split at h
      · cases h
      · rename_i hne
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not] at hne
        simp only [List.mem_singleton] at h
        cases h
        exact filter_partition_refines p₀ e (Expr.errorFree_sound hne)
    | scan _ | values _ | project _ _ | distinct _ | join _ _ _ _ | setOp _ _ _ _ | limit _ _ _ _ | aggregate _ _ _
      | depJoin _ _ _ _ | letRel _ _ | relRef _ => cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    cases p with
    | filter p₀ e =>
      simp only [partitionPairs, Bool.true_and] at h
      split at h
      · cases h
      · rename_i hne
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.eq_false_iff, ne_eq,
          not_not, Bool.and_eq_true] at hne
        simp only [List.mem_singleton] at h
        cases h
        exact filter_partition_equiv p₀ e (Expr.errorFree_sound hne.1)
          (Expr.deterministic_sound hne.2.1) (Plan.deterministic_sound hne.2.2)
    | scan _ | values _ | project _ _ | distinct _ | join _ _ _ _ | setOp _ _ _ _ | limit _ _ _ _ | aggregate _ _ _
      | depJoin _ _ _ _ | letRel _ _ | relRef _ => cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    simp only [List.mem_singleton] at h
    cases h
    exact union_distinct_self p
  · refine probeSound_ofLaw fun p a b h => ?_
    split at h
    · rename_i hdet
      simp only [List.mem_singleton] at h
      cases h
      exact union_distinct_self_equiv p (Plan.deterministic_sound hdet)
    · cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    simp only [List.mem_singleton] at h
    cases h
    exact intersect_distinct_self p
  · refine probeSound_ofLaw fun p a b h => ?_
    split at h
    · rename_i hdet
      simp only [List.mem_singleton] at h
      cases h
      exact intersect_distinct_self_equiv p (Plan.deterministic_sound hdet)
    · cases h
  · refine probeSound_ofLaw fun p a b h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h; exact except_self true p
    · cases h; exact except_self false p
  · refine probeSound_ofLaw fun p a b h => ?_
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · cases h
        exact except_self_equiv true p (Plan.errorFree_sound hcond.1)
          (Plan.deterministic_sound hcond.2)
      · cases h
        exact except_self_equiv false p (Plan.errorFree_sound hcond.1)
          (Plan.deterministic_sound hcond.2)
    · cases h

/-- Every probe in `Sqlemma.Runner.probes` satisfies the guarantee it claims. -/
theorem registry_probes_sound [LawfulDialect D] {C : List (Constraint D)} :
    ∀ pr ∈ probes (D := D), ProbeSound C pr := by
  intro pr hpr
  simp only [probes, List.mem_append, List.mem_flatMap] at hpr
  rcases hpr with ⟨e, he, hmem⟩ | hlaw
  · exact registry_rules_sound e he pr hmem
  · exact registry_laws_sound pr hlaw

end Sqlemma.Tests
