module

public import Sqlemma.Analyses.Property
public import Sqlemma.Analyses.Static
public import Sqlemma.Core.BagFilter
public import Sqlemma.Core.JoinRows
public import Sqlemma.Core.Lawful
public import Sqlemma.Core.OuterJoin

/-!
# Soundness of `errorFree`

The `errorFree` analysis of `Analyses/Static.lean` implies the semantic
properties of `Analyses/Property.lean` (`SPEC.md` §7): `Expr.errorFree_sound`,
`Exprs.errorFree_sound`, `Plan.errorFree_sound`, and `Exprs.errorFreeExcept_sound`
for the check projection pruning uses. Expressions hold subqueries, so the
proof is one induction over expressions and plans.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Soundness of `errorFree` -/

private theorem evalAggCall_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) (h : c.errorFree = true) :
    .error () ∉ evalAggCall env c grp := by
  rintro ⟨xs, _, heq⟩
  exact LawfulDialect.aggErrorFree_spec c.op h env xs heq.symm

private theorem evalAggCalls_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} :
    {as : Schema D} → (aggs : AggCalls D s as) → (grp : Bag D s) →
    aggs.errorFree = true → .error () ∉ evalAggCalls env aggs grp
  | _, .nil, _, _ => Outcomes.error_not_mem_pure _
  | _, .cons c cs, grp, h => by
    simp only [AggCalls.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both
      (evalAggCall_errorFree env c grp h.1)
      (evalAggCalls_errorFree env cs grp h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

private theorem evalWinFn_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    (frame : WinFrame) (part : List (Nat × Row D s)) (peerStart peerEnd groupIdx offset : Nat) :
    {ret : D.Ty} → (fn : WinFn D s ret) → fn.errorFree = true →
    evalWinFn env frame part peerStart peerEnd groupIdx offset fn ≠ .error ()
  | _, .rowNumber, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .rank, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .denseRank, _ => by simp only [evalWinFn, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | _, .agg op _ _, h => LawfulDialect.aggErrorFree_spec op h env _

private theorem evalWinPartition_evalRun_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    {ret : D.Ty} (call : WinCall D s ret) (part : List (Nat × Row D s))
    (h : call.errorFree = true) (peerStart peerEnd groupIdx : Nat) :
    ∀ (offset : Nat) (run : List (Nat × Row D s)),
      evalWinPartition.evalRun env call part peerStart peerEnd groupIdx offset run ≠ .error ()
  | _, [] => by simp only [evalWinPartition.evalRun, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | offset, (idx, r) :: rest => by
    simp only [evalWinPartition.evalRun, bind, Except.bind]
    have hfn := evalWinFn_errorFree env call.frame part peerStart peerEnd groupIdx offset call.fn h
    cases hv : evalWinFn env call.frame part peerStart peerEnd groupIdx offset call.fn with
    | error u => cases u; exact absurd hv hfn
    | ok v =>
      have htail := evalWinPartition_evalRun_errorFree env call part h peerStart peerEnd groupIdx
        (offset + 1) rest
      cases ht : evalWinPartition.evalRun env call part peerStart peerEnd groupIdx (offset + 1) rest with
      | error u => cases u; exact absurd ht htail
      | ok tail => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem evalWinPartition_evalRuns_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    {ret : D.Ty} (call : WinCall D s ret) (part : List (Nat × Row D s))
    (h : call.errorFree = true) :
    ∀ (startIdx groupIdx : Nat) (runs : List (List (Nat × Row D s))),
      evalWinPartition.evalRuns env call part startIdx groupIdx runs ≠ .error ()
  | _, _, [] => by simp only [evalWinPartition.evalRuns, pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]
  | startIdx, groupIdx, run :: rest => by
    simp only [evalWinPartition.evalRuns, bind, Except.bind]
    have hhead := evalWinPartition_evalRun_errorFree env call part h startIdx (startIdx + run.length)
      groupIdx startIdx run
    cases hh : evalWinPartition.evalRun env call part startIdx (startIdx + run.length) groupIdx startIdx run with
    | error u => cases u; exact absurd hh hhead
    | ok head =>
      have htail := evalWinPartition_evalRuns_errorFree env call part h (startIdx + run.length)
        (groupIdx + 1) rest
      cases ht : evalWinPartition.evalRuns env call part (startIdx + run.length) (groupIdx + 1) rest with
      | error u => cases u; exact absurd ht htail
      | ok tail => simp only [pure, Except.pure, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem evalWinPart_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) (h : call.errorFree = true) :
    .error () ∉ evalWinPart env call part := by
  rintro ⟨sorted, _, _, heq⟩
  exact evalWinPartition_evalRuns_errorFree env call sorted h 0 0 _ heq.symm

private theorem evalWinCall_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) (h : call.errorFree = true) :
    .error () ∉ evalWinCall env call indexed :=
  Outcomes.error_not_mem_map
    (error_not_mem_evalListMap (fun _ => evalWinPart_errorFree env call _ h) _)

private theorem evalWinCalls_errorFree [LawfulDialect D] (env : D.Env) {s : Schema D}
    (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → (calls : WinCalls D s ws) →
    calls.errorFree = true → .error () ∉ evalWinCalls env indexed calls
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons c cs, h => by
    simp only [WinCalls.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both
      (evalWinCall_errorFree env c indexed h.1)
      (evalWinCalls_errorFree env indexed cs h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- A scalar subquery in `anyRow` mode never fails on its own. -/
private theorem error_not_mem_scalarOutcomes_anyRow {t : D.Ty} (b : Bag D [t]) :
    .error () ∉ scalarOutcomes .anyRow b := by
  rintro ⟨xs, _, heq⟩
  match xs, heq with
  | [], h => cases h
  | [.cons _ .nil], h => cases h
  | .cons _ .nil :: _ :: _, h => cases h

/-- Every row produced by `evalEs M ρ es` agrees with `es.asLitOpts`. -/
private theorem evalEs_matchesLitOpts (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → {xs : Row D ts} →
    .ok xs ∈ evalEs M ρ es → Row.matchesLitOpts es.asLitOpts xs
  | _, .nil, .nil, _ => trivial
  | _, .cons e es, .cons x xs, h => by
    simp only [evalEs] at h
    obtain ⟨ra, hra, rb, hrb, hr⟩ := h
    cases ra with
    | error u => cases u; cases hr
    | ok a =>
      cases rb with
      | error u => cases u; cases hr
      | ok b =>
        simp only [Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hr
        cases hr
        have htail := evalEs_matchesLitOpts M ρ es hrb
        cases e with
        | lit v =>
          simp only [evalE, Outcomes.pure, Set.mem_singleton_iff, Except.ok.injEq] at hra
          exact ⟨hra, htail⟩
        | var _ | call _ _ | and _ _ | or _ _ | not _ | ite _ _ _ | coalesce _ _
        | isNull _ | eq _ _ | notDistinct _ _ | scalar _ _ | quant _ _ _ | opaqueOp _ _ =>
          exact htail

mutual

/-- If `e.errorFree = true`, then `evalE M ρ e` never contains `.error ()`. -/
theorem evalE_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → (e : Expr D Γ t) → e.errorFree = true → .error () ∉ evalE M ρ e
  | _, .var _, _ => Outcomes.error_not_mem_pure _
  | _, .lit _, _ => Outcomes.error_not_mem_pure _
  | _, .call f es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true, Bool.or_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs hxs herr => by
      simp only [Outcomes.ofExcept, Set.mem_singleton_iff] at herr
      rcases h.1 with hf | hfa
      · exact LawfulDialect.opErrorFree_spec f hf M.env xs herr.symm
      · exact LawfulDialect.opErrorFreeArgs_spec f es.asLitOpts hfa M.env xs
          (evalEs_matchesLitOpts M ρ es hxs) herr.symm
  | _, .and a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .or a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .not a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .ite c a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ c h.1.1) fun x _ => ?_
    by_cases hx : truthOf x = some true
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ a h.1.2
    · simp only [hx, ↓reduceIte]; exact evalE_errorFree M ρ b h.2
  | _, .coalesce a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h.1) fun x _ => ?_
    cases x with
    | some _ => exact Outcomes.error_not_mem_pure _
    | none => exact evalE_errorFree M ρ b h.2
  | _, .isNull a, h =>
    Outcomes.error_not_mem_bind (evalE_errorFree M ρ a h)
      (fun _ _ => Outcomes.error_not_mem_pure _)
  | _, .eq (t := t) a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1.2) (evalE_errorFree M ρ b h.2)
      fun x y _ _ => ?_
    cases x with
    | none => exact Outcomes.error_not_mem_pure _
    | some vx =>
      cases y with
      | none => exact Outcomes.error_not_mem_pure _
      | some vy =>
        simp only [LawfulDialect.eqIsKeyEq_spec t h.1.1 vx vy, Except.map, Outcomes.ofExcept,
          Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
  | _, .notDistinct a b, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ a h.1) (evalE_errorFree M ρ b h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)
  | _, .scalar .anyRow q, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ q h) fun b _ =>
      error_not_mem_scalarOutcomes_anyRow b
  | _, .quant k q e, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ q h.1) fun b _ =>
      Outcomes.error_not_mem_map (error_not_mem_evalQuant k b fun r =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2))
  | _, .opaqueOp op es, h => by
    simp only [Expr.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalEs_errorFree M ρ es h.2) fun xs _ =>
      M.interpOp_errorFree op xs h.1

/-- If `es.errorFree = true`, then `evalEs M ρ es` never contains `.error ()`. -/
theorem evalEs_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → (es : Exprs D Γ ts) → es.errorFree = true → .error () ∉ evalEs M ρ es
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons e es, h => by
    simp only [Exprs.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalE_errorFree M ρ e h.1) (evalEs_errorFree M ρ es h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- If `p.errorFree = true`, then `eval M ρ p` never contains `.error ()`. -/
theorem eval_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (p : Plan D Γ s) → p.errorFree = true → .error () ∉ eval M ρ p
  | _, .scan _, _ => Outcomes.error_not_mem_pure _
  | _, .values rs, h => evalRows_errorFree M ρ rs h
  | _, .filter p e, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagFilter fun r =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row r ρ) e h.2)
  | _, .project p es, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_evalBagMap fun r => evalEs_errorFree M (.row r ρ) es h.2
  | _, .distinct p, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun b _ =>
      error_not_mem_distinctOutcomes b
  | _, .join .inner l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun _ _ _ _ => error_not_mem_evalBagFilter fun xy =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row xy ρ) c h.2)
  | _, .join .left l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin false bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .full l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl br _ _ => error_not_mem_evalOuterJoin true bl br fun x y =>
        Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .semi l r c, h | _, .join .anti l r c, h | _, .join .antiNA l r c, h
  | _, .join .mark l r c, h | _, .join .mark2 l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1.1.2) (eval_errorFree M ρ r h.1.2)
      fun bl _ _ _ => error_not_mem_evalPerLeftRow (by decide) bl
        (fun _ => Outcomes.error_not_mem_pure _) fun x y =>
          Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .join .single _ _ _, h => by
    simp only [Plan.errorFree, bne_self_eq_false, Bool.false_and, Bool.false_eq_true] at h
  | _, .depJoin k l r c, h => by
    simp only [Plan.errorFree, Bool.and_eq_true, bne_iff_ne] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ l h.1.1.2) fun bl _ =>
      error_not_mem_evalPerLeftRow h.1.1.1 bl (fun x => eval_errorFree M (.row x ρ) r h.1.2)
        fun x y => Outcomes.error_not_mem_map (evalE_errorFree M (.row (Row.append x y) ρ) c h.2)
  | _, .letRel b body, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ b h.1) fun _ _ =>
      error_not_mem_overLists fun xs => eval_errorFree M (.rel xs ρ) body h.2
  | _, .letRec _ _ _ _, h => by cases h
  | _, .relRef _, _ => Outcomes.error_not_mem_pure _
  | _, .setOp .union all l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    refine Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun bl br _ _ => ?_
    cases all with
    | true => exact Outcomes.error_not_mem_pure _
    | false => exact error_not_mem_distinctOutcomes _
  | _, .setOp .intersect _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .setOp .except _ l r, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ l h.1) (eval_errorFree M ρ r h.2)
      fun _ _ _ _ ⟨_, _, heq⟩ => by cases heq
  | _, .limit p _ _ _, h =>
    Outcomes.error_not_mem_bind (eval_errorFree M ρ p h) fun _ _ ⟨_, _, _, heq⟩ => by cases heq
  | _, .window p calls, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun _ _ =>
      error_not_mem_overLists fun xs =>
        Outcomes.error_not_mem_map (evalWinCalls_errorFree M.env (enumRows xs) calls h.2)
  | _, .aggregate p .scalar aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs b h.2)
  | _, .aggregate p (.keys cols) aggs, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    simp only [eval]
    exact Outcomes.error_not_mem_bind (eval_errorFree M ρ p h.1) fun b _ =>
      Outcomes.error_not_mem_bind (error_not_mem_distinctOutcomes _) fun reps _ =>
        error_not_mem_evalBagMap fun kv =>
          Outcomes.error_not_mem_map (evalAggCalls_errorFree M.env aggs _ h.2)
  | _, .opaquePlan op ps, h => by
    simp only [Plan.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_bind (evalPlans_errorFree M ρ ps h.2) fun bs _ =>
      M.interpPlan_errorFree op bs h.1

/-- If `ps.errorFree = true`, then `evalPlans M ρ ps` never contains `.error ()`. -/
theorem evalPlans_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ss : List (Schema D)} → (ps : Plans D Γ ss) → ps.errorFree = true → .error () ∉ evalPlans M ρ ps
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons p ps, h => by
    simp only [Plans.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (eval_errorFree M ρ p h.1) (evalPlans_errorFree M ρ ps h.2)
      (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

/-- If `rs.errorFree = true`, then `evalRows M ρ rs` never contains `.error ()`. -/
theorem evalRows_errorFree [LawfulDialect D] (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → (rs : Rows D Γ s) → rs.errorFree = true → .error () ∉ evalRows M ρ rs
  | _, .nil, _ => Outcomes.error_not_mem_pure _
  | _, .cons es rs, h => by
    simp only [Rows.errorFree, Bool.and_eq_true] at h
    exact Outcomes.error_not_mem_both (evalEs_errorFree M ρ es h.1)
      (evalRows_errorFree M ρ rs h.2) (fun _ _ _ _ => Outcomes.error_not_mem_pure _)

end

/-- Soundness of `Expr.errorFree`: statically error-free expressions satisfy
`Expr.ErrorFree C e` under any constraints `C` (`SPEC.md` §7). -/
theorem Expr.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D} {t : D.Ty}
    {e : Expr D Γ t} (h : e.errorFree = true) : Expr.ErrorFree C e :=
  fun M _ ρ => evalE_errorFree M ρ e h

/-- Soundness of `Exprs.errorFree`: statically error-free expression lists
satisfy `Exprs.ErrorFree C es`. -/
theorem Exprs.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} (h : es.errorFree = true) : Exprs.ErrorFree C es :=
  fun M _ ρ => evalEs_errorFree M ρ es h

/-- Soundness of `AggCalls.errorFree`: an aggregate call list that is
statically error-free satisfies `AggCalls.ErrorFree` (`SPEC.md` §7). -/
theorem AggCalls.errorFree_sound [LawfulDialect D] {s as : Schema D}
    {aggs : AggCalls D s as} (h : aggs.errorFree = true) : AggCalls.ErrorFree aggs :=
  fun env grp => evalAggCalls_errorFree env aggs grp h

/-- Soundness of `WinCalls.errorFree`: a window call list that is statically
error-free satisfies `WinCalls.ErrorFree` (`SPEC.md` §7). -/
theorem WinCalls.errorFree_sound [LawfulDialect D] {s ws : Schema D}
    {calls : WinCalls D s ws} (h : calls.errorFree = true) : WinCalls.ErrorFree calls :=
  fun env indexed => evalWinCalls_errorFree env indexed calls h

/-- Soundness of `Plan.errorFree`: no evaluation of a statically error-free plan
yields `.error ()`, under any constraints `C` (`SPEC.md` §7). -/
theorem Plan.errorFree_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p : Plan D Γ s} (h : p.errorFree = true) : Plan.ErrorFree C p :=
  fun M _ ρ => eval_errorFree M ρ p h

/-- `Exprs.errorFreeExcept` reads true only if every expression at a column `keep`
rejects is statically error-free. -/
private theorem Exprs.errorFree_get_of_errorFreeExcept {Γ : Ctx D} : {ts : Schema D} →
    (es : Exprs D Γ ts) → {keep : {t : D.Ty} → Col ts t → Bool} →
    es.errorFreeExcept keep = true → {t : D.Ty} → (c : Col ts t) → keep c = false →
    (es.get c).errorFree = true
  | _, .cons e _, _, h, _, .here, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true, Bool.or_eq_true, hc, Bool.false_eq_true,
      false_or] at h
    exact h.1
  | _, .cons _ es, _, h, _, .there c, hc => by
    simp only [Exprs.errorFreeExcept, Bool.and_eq_true] at h
    exact Exprs.errorFree_get_of_errorFreeExcept es h.2 c hc

/-- Soundness of `Exprs.errorFreeExcept`: every expression at a column `keep`
rejects cannot fail. -/
theorem Exprs.errorFreeExcept_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {ts : Schema D} {es : Exprs D Γ ts} {keep : {t : D.Ty} → Col ts t → Bool}
    (h : es.errorFreeExcept keep = true) {t : D.Ty} (c : Col ts t) (hc : keep c = false) :
    Expr.ErrorFree C (es.get c) :=
  Expr.errorFree_sound (Exprs.errorFree_get_of_errorFreeExcept es h c hc)

/-! ## Non-vacuity examples

The example of a column equality, which is error-free only at a type with
`eqIsKeyEq`, is in `Dialects/PostgresLawful.lean`, where a concrete dialect
discharges the flag. -/

/-- Concrete example: `EXISTS (SELECT * FROM t WHERE c IS NULL)` cannot fail. -/
example [LawfulDialect D] (u : D.Ty) :
    Expr.ErrorFree (D := D) (Γ := []) []
      (.quant .any (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))
        (.lit (some (D.ofBool true)))) :=
  Expr.errorFree_sound rfl

/-- Concrete example: a `DISTINCT` over a filter with an `IS NULL` predicate on a
base table cannot fail. -/
example [LawfulDialect D] (u : D.Ty) :
    Plan.ErrorFree (D := D) (Γ := []) []
      (.distinct (.filter (.scan ⟨"t", [u]⟩) (.isNull (.var (.here .here))))) :=
  Plan.errorFree_sound rfl

end Sqlemma
