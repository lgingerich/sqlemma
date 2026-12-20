module

public import Sqlemma.Catalog
public import Sqlemma.Laws.Aggregate
public import Sqlemma.Laws.Boolean
public import Sqlemma.Laws.Congruence
public import Sqlemma.Laws.Decorrelate
public import Sqlemma.Laws.DepJoin
public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.DepJoinInner
public import Sqlemma.Laws.DepJoinPush
public import Sqlemma.Laws.DepJoinSetOp
public import Sqlemma.Laws.Distinct
public import Sqlemma.Laws.Filter
public import Sqlemma.Laws.FilterPush
public import Sqlemma.Laws.Join
public import Sqlemma.Laws.JoinAssoc
public import Sqlemma.Laws.JoinElim
public import Sqlemma.Laws.LetRec
public import Sqlemma.Laws.LetRel
public import Sqlemma.Laws.Limit
public import Sqlemma.Laws.OuterJoin
public import Sqlemma.Laws.Project
public import Sqlemma.Laws.Rule
public import Sqlemma.Laws.SetOp
public import Sqlemma.Laws.Subquery
public import Sqlemma.Laws.Union
public import Sqlemma.Laws.Window

/-!
# Soundness of the rule catalog and `applyAt`

Proves:
* `applyAt_sound`: applying any sound rule at any `Path` in a plan satisfies the
  emitted `Guarantee` under `C` (by congruence).
* `catalog_sound`: every entry in `catalog C` satisfies the `Guarantee` it emits
  under `C` (`SPEC.md` §8.3, §13 item 7).
* `catalogLookup_sound`: any entry returned by `catalogLookup C name` is sound.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

private theorem applyResult_map_eq_applied {Γ₁ Γ₂ : Ctx D} {s₁ s₂ : Schema D}
    {f : Plan D Γ₁ s₁ → Plan D Γ₂ s₂} {res : ApplyResult D Γ₁ s₁}
    {q : Plan D Γ₂ s₂} {g : Guarantee}
    (h : res.map f = .applied q g) :
    ∃ p', res = .applied p' g ∧ q = f p' := by
  cases res with
  | applied p' g' =>
    simp only [ApplyResult.map, ApplyResult.applied.injEq] at h
    exact ⟨p', h.2 ▸ rfl, h.1.symm⟩
  | noMatch => cases h
  | badPath => cases h

private theorem applyAtPlans_sound {C : List (Constraint D)} {Γ : Ctx D} {out : Schema D}
    {f : {s : Schema D} → Plan D Γ s → ApplyResult D Γ s}
    (hf : ∀ {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      f p = .applied q g → Rel g C p q) :
    ∀ (idx : Nat) {ss : List (Schema D)} (ps : Plans D Γ ss)
      (rebuild : Plans D Γ ss → Plan D Γ out)
      (_hcongr : ∀ {g : Guarantee} {ps₁ ps₂ : Plans D Γ ss},
        Plans.Rel g C ps₁ ps₂ → Rel g C (rebuild ps₁) (rebuild ps₂))
      {q : Plan D Γ out} {g : Guarantee},
      applyAtPlans f idx ps rebuild = .applied q g → Rel g C (rebuild ps) q
  | _, _, .nil, _, _, _, _, h => by simp only [applyAtPlans] at h; cases h
  | 0, _, .cons p ps, rebuild, hcongr, _, g, h => by
    obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
    exact hcongr (evalPlans_congr (hf hp') (Plans.Rel.refl g C ps))
  | idx + 1, _, .cons p ps, rebuild, hcongr, _, g, h =>
    applyAtPlans_sound hf idx ps (fun ps' => rebuild (.cons p ps'))
      (fun hps => hcongr (evalPlans_congr (Rel.refl _ C p) hps)) h

/-- If rule `r` is sound under constraints `C`, then applying `r` at any `path`
in a plan satisfies the returned guarantee `g` (`SPEC.md` §8.3). -/
theorem applyAt_sound [LawfulDialect D] {C : List (Constraint D)} {r : Rule D}
    (hr : ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      r p = some (q, g) → Rel g C p q) :
    ∀ (path : Path) {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      applyAt path r p = .applied q g → Rel g C p q
  | [], _, _, p, q, g, h => by
    simp only [applyAt] at h
    split at h
    · rename_i hreq
      cases h
      exact hr hreq
    · cases h
  | st :: rest, _, _, p, q, g, h => by
    cases st <;> cases p <;> simp only [applyAt] at h
    all_goals try cases h
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact filter_congr (applyAt_sound hr rest hp') (Expr.Rel.refl g C _)
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact project_congr (applyAt_sound hr rest hp') (Exprs.Rel.refl g C _)
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact distinct_congr (applyAt_sound hr rest hp')
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact limit_congr _ _ _ (applyAt_sound hr rest hp')
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact aggregate_congr _ _ (applyAt_sound hr rest hp')
    · obtain ⟨p', hp', rfl⟩ := applyResult_map_eq_applied h
      exact window_congr _ (applyAt_sound hr rest hp')
    · obtain ⟨l', hl', rfl⟩ := applyResult_map_eq_applied h
      exact join_congr _ (applyAt_sound hr rest hl') (Rel.refl g C _) (Expr.Rel.refl g C _)
    · obtain ⟨l', hl', rfl⟩ := applyResult_map_eq_applied h
      exact setOp_congr _ _ (applyAt_sound hr rest hl') (Rel.refl g C _)
    · obtain ⟨l', hl', rfl⟩ := applyResult_map_eq_applied h
      exact depJoin_congr _ (applyAt_sound hr rest hl') (Rel.refl g C _) (Expr.Rel.refl g C _)
    · obtain ⟨r'', hr'', rfl⟩ := applyResult_map_eq_applied h
      exact join_congr _ (Rel.refl g C _) (applyAt_sound hr rest hr'') (Expr.Rel.refl g C _)
    · obtain ⟨r'', hr'', rfl⟩ := applyResult_map_eq_applied h
      exact setOp_congr _ _ (Rel.refl g C _) (applyAt_sound hr rest hr'')
    · obtain ⟨r'', hr'', rfl⟩ := applyResult_map_eq_applied h
      exact depJoin_congr _ (Rel.refl g C _) (applyAt_sound hr rest hr'') (Expr.Rel.refl g C _)
    · obtain ⟨b', hb', rfl⟩ := applyResult_map_eq_applied h
      exact letRel_congr (applyAt_sound hr rest hb') (Rel.refl g C _)
    · obtain ⟨base', hbase', rfl⟩ := applyResult_map_eq_applied h
      exact letRec_congr _ (applyAt_sound hr rest hbase') (Rel.refl g C _) (Rel.refl g C _)
    · obtain ⟨step', hstep', rfl⟩ := applyResult_map_eq_applied h
      exact letRec_congr _ (Rel.refl g C _) (applyAt_sound hr rest hstep') (Rel.refl g C _)
    · obtain ⟨body', hbody', rfl⟩ := applyResult_map_eq_applied h
      exact letRel_congr (Rel.refl g C _) (applyAt_sound hr rest hbody')
    · obtain ⟨body', hbody', rfl⟩ := applyResult_map_eq_applied h
      exact letRec_congr _ (Rel.refl g C _) (Rel.refl g C _) (applyAt_sound hr rest hbody')
    · exact applyAtPlans_sound (fun h' => applyAt_sound hr rest h') _ _ _
        (fun hps => opaquePlan_congr _ hps) h

/-- Every entry in `catalog C` satisfies the guarantee it emits under `C`
(`SPEC.md` §8.3, §13 item 7). -/
theorem catalog_sound [LawfulDialect D] {C : List (Constraint D)} :
    ∀ e ∈ catalog C, ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      e.rule p = some (q, g) → Rel g C p q := by
  intro e he
  simp only [catalog, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Filter
  · exact filterSplit_sound
  · exact filterMerge_sound
  · exact filterComm_sound
  · exact filterCommSubquery_sound
  · exact filterTrue_sound
  · exact filterFalse_sound
  · exact filterIsNullNotNull_sound
  · exact filterRedundantEq_sound
  · exact filterEqRewrite_sound
  · exact filterPushUnion_sound
  · exact filterIntoJoin_sound
  · exact filterPushJoinLeft_sound
  · exact filterPushJoinRight_sound
  · exact filterPullJoinLeft_sound
  · exact filterPullJoinRight_sound
  · exact filterPushLeftJoinLeft_sound
  · exact filterPushSemiAntiLeft_sound
  · exact filterPushDistinct_sound
  · exact filterPushProject_sound
  -- Join & outer join & join elimination
  · exact joinComm_sound
  · exact joinAssocRight_sound
  · exact joinAssocLeft_sound
  · exact joinFalse_sound
  · exact joinCondSplit_sound
  · exact joinCondToFilter_sound
  · exact leftJoinToInner_sound
  · exact fullJoinToLeft_sound
  · exact leftJoinElimUnique_sound
  · exact innerJoinElimFK_sound
  · exact leftJoinToInnerFK_sound
  · exact innerJoinUniqueToSemi_sound
  · exact leftJoinNullToAnti_sound
  · exact semiAntiDropDistinct_sound
  · exact semiAntiPullProjectRight_sound
  · exact semiAntiPullFilterRight_sound
  · exact semiAntiPullJoinLeft_sound
  · exact semiAntiPullJoinRight_sound
  · exact aggInnerJoinUniqueToSemi_sound
  -- Union & set operations
  · exact unionComm_sound
  · exact unionAssoc_sound
  · exact unionEmpty_sound
  · exact unionDistinctComm_sound
  · exact unionDistinctAssoc_sound
  · exact unionDistinctEmpty_sound
  · exact unionDistinctSelf_sound
  · exact intersectComm_sound
  · exact intersectAssoc_sound
  · exact intersectEmpty_sound
  · exact intersectDistinctSelf_sound
  · exact exceptEmptyRight_sound
  · exact exceptEmptyLeft_sound
  · exact exceptSelf_sound
  · exact distinctSetOpAbsorb_sound
  -- Distinct
  · exact distinctIdem_sound
  · exact distinctValues_sound
  · exact distinctUnique_sound
  -- Aggregate
  · exact filterPushAggregate_sound
  · exact aggKeysNoCalls_sound
  · exact aggUniqueSimplify_sound
  · exact aggDupInsensitiveDrop_sound
  · exact aggProjectCols_sound
  · exact aggEmptyValues_sound
  · exact aggDistinctDrop_sound
  -- Limit
  · exact limitZero_sound
  · exact limitNoneZero_sound
  · exact limitProject_sound
  · exact limitPushUnionAll_sound
  -- Project
  · exact projectId_sound
  · exact projectFuse_sound
  · exact projectPrune_sound
  · exact projectPushUnion_sound
  · exact projectPullJoinLeft_sound
  · exact projectPullJoinRight_sound
  · exact projectPullSemiAntiLeft_sound
  -- Subqueries, dependent joins & decorrelation
  · exact filterQuantToDepJoin_sound
  · exact subqueryToDepJoin_sound
  · exact depJoinToJoin_sound
  · exact singleToLeft_sound
  · exact antiNAToAnti_sound
  · exact iteTrueFalseCond_sound
  · exact quantFilterToJoin_sound
  · exact depJoinFilter_sound
  · exact depJoinProject_sound
  · exact depJoinDomain_sound
  · exact depJoinAggregate_sound
  · exact depJoinSetOp_sound
  · exact depJoinDistinct_sound
  · exact depJoinProjectExprs_sound
  · exact depJoinJoin_sound
  · exact depJoinValues_sound
  · exact decorrelate_sound 200
  -- Boolean, CASE, COALESCE, IS NULL (lifted to plans)
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andComm_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orComm_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andAssoc_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orAssoc_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andSwap_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orSwap_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => eqComm_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => notDistinctComm_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => notAnd_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => notOr_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => notNot_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andTrue_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orFalse_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andFalse_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orTrue_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => andSelf_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => orSelf_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteLit_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteSelf_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteIsNullToCoalesce_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteNullIfSelf_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteNestedSameCond_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => iteNotCond_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => coalesceNull_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => coalesceAssoc_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => coalesceNotNull_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => coalesceSelf_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => isNullNotNull_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => constFold_sound he) h
  · exact fun h => Plan.rewriteExpr_sound (fun _ _ _ he => neToNotEq_sound he) h
  -- CTEs (`letRel`), window functions (`window`), and recursive CTEs (`letRec`)
  · exact letRelId_sound
  · exact letRelUnused_sound
  · exact letRelInline_sound
  · exact letRelAssoc_sound
  · exact filterPushLetRel_sound
  · exact projectPushLetRel_sound
  · exact windowNil_sound
  · exact windowEmpty_sound
  · exact projectDropWindow_sound
  · exact filterPushWindow_sound
  · exact windowUniqueDropOrder_sound
  · exact windowUniqueDropPartition_sound
  · exact letRecUnused_sound
  · exact letRecEmptyBase_sound
  · exact letRecEmptyStep_sound
  · exact filterPushLetRec_sound
  · exact projectPushLetRec_sound

/-- Any entry returned by `catalogLookup C name` is sound under `C`. -/
theorem catalogLookup_sound [LawfulDialect D] {C : List (Constraint D)} {name : String}
    {e : CatalogEntry D} (hl : catalogLookup C name = some e)
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : e.rule p = some (q, g)) :
    Rel g C p q :=
  catalog_sound e (List.mem_of_find?_eq_some hl) h

private theorem verifyTraceAux_sound [LawfulDialect D] {C : List (Constraint D)}
    {table : List (CatalogEntry D)}
    (htable : ∀ e ∈ table, ∀ {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s} {g : Guarantee},
      e.rule p = some (q, g) → Rel g C p q)
    {Γ : Ctx D} {s : Schema D} {after : Plan D Γ s} :
    ∀ (steps : List (Path × String)) (idx : Nat) (accG : Guarantee)
      (orig cur : Plan D Γ s) (g : Guarantee),
      Rel accG C orig cur →
      verifyTraceAux table after idx accG cur steps = .certified g →
      Rel g C orig after
  | [], idx, accG, orig, cur, g, hacc, h => by
    simp only [verifyTraceAux] at h
    split at h
    · rename_i heq
      cases h
      have hcur : cur = after := of_decide_eq_true heq
      exact hcur ▸ hacc
    · cases h
  | (path, ruleName) :: rest, idx, accG, orig, cur, g, hacc, h => by
    simp only [verifyTraceAux] at h
    cases hlk : table.find? fun e => e.name == ruleName with
    | none => rw [hlk] at h; cases h
    | some entry =>
      rw [hlk] at h
      dsimp only at h
      cases happ : applyAt path entry.rule cur with
      | applied next gStep =>
        rw [happ] at h
        have hstep : Rel gStep C cur next :=
          applyAt_sound (fun hr => htable entry (List.mem_of_find?_eq_some hlk) hr) path happ
        exact verifyTraceAux_sound htable rest (idx + 1) (accG.weaker gStep) orig next g
          (Rel.weaker hacc hstep) h
      | noMatch => rw [happ] at h; cases h
      | badPath => rw [happ] at h; cases h

/-- If `verifyTrace C steps before after` returns `.certified g`, then `before`
is related to `after` at guarantee `g` under constraints `C`. -/
theorem verifyTrace_sound [LawfulDialect D] {C : List (Constraint D)}
    {steps : List (Path × String)} {Γ : Ctx D} {s : Schema D}
    {before after : Plan D Γ s} {g : Guarantee}
    (h : verifyTrace C steps before after = .certified g) :
    Rel g C before after :=
  verifyTraceAux_sound (fun e he => catalog_sound e he) steps 0 .equiv before before g
    (Rel.refl .equiv C before) h

/-- Every 1-step rewrite move returned by `expandAt C groups path p` satisfies
its certified guarantee under constraints `C`. -/
theorem expandAt_sound [LawfulDialect D] {C : List (Constraint D)}
    {groups : List RuleGroup} {path : Path} {Γ : Ctx D} {s : Schema D}
    {p : Plan D Γ s} {m : Move D Γ s}
    (hm : m ∈ expandAt C groups path p) :
    Rel m.guarantee C p m.plan := by
  simp only [expandAt, List.mem_filterMap] at hm
  obtain ⟨entry, hentry, hres⟩ := hm
  split at hres
  · cases happ : applyAt path entry.rule p with
    | applied q g =>
      rw [happ] at hres
      cases hres
      exact applyAt_sound (fun hr => catalog_sound entry hentry hr) path happ
    | noMatch => rw [happ] at hres; cases hres
    | badPath => rw [happ] at hres; cases hres
  · cases hres

end Sqlemma
