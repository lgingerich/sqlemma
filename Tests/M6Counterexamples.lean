import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Core.ExecSound
import Sqlemma.Core.JoinRows
import Sqlemma.Core.Outcomes
import Sqlemma.Core.Semantics
import Sqlemma.Dialects.PostgresLawful
import Tests.Support

/-!
# Proof-level M6 semantic counterexamples

Semantic counterexamples for `Outcome.diverge` vs `Outcome.err` and symmetric
`Outcomes.both`, kept separate from `Tests/M6Rewrite.lean` so `sqlemma-test`
(`Tests.Main`) remains Mathlib-free (`lakefile.lean`). Built by `lake test`
alongside `Tests.AxiomCheck` and `Tests.RegistrySound`.
-/

namespace Sqlemma.Tests.M6Counterexamples

open Sqlemma.Tests
open Sqlemma.Tests.Support (I1 vals boomP)

/-- A concrete diverging recursive CTE:
`WITH RECURSIVE r AS (VALUES (1) UNION ALL SELECT * FROM r) SELECT * FROM r`. -/
private def divergingPlan : Plan P [] I1 :=
  .letRec true (vals [some 1]) (.relRef .here) (.relRef .here)

private theorem evalRecSteps_id_eq_empty {s : Schema P} :
    ∀ (n : Nat) (acc work : Bag P s), work ≠ 0 →
      evalRecSteps true (fun w => Outcomes.pure w) n acc work = ∅
  | 0, _, _, hne => by simp only [evalRecSteps, hne, ↓reduceIte]
  | n + 1, acc, work, hne => by
    simp only [evalRecSteps, hne, ↓reduceIte, Outcomes.bind_pure]
    exact evalRecSteps_id_eq_empty n (acc + work) work hne

/-- Separating `Outcome.diverge` from `Outcome.err` ensures that a diverging
`letRec` cannot be refined (even under `RefinesRemoveErr`) to an empty table. -/
theorem divergingPlan_not_refinesRemoveErr_empty :
    ¬ RefinesRemoveErr ([] : List (Constraint P)) divergingPlan (.values .nil) := by
  intro href
  let M : Model P := { db := ⟨fun _ => []⟩, env := {} }
  have hrel := href M (fun _ hc => nomatch hc) .nil
  let r₁ : Row P I1 := .cons (some (1 : Int64)) .nil
  have hbase : eval M .nil (vals [some 1]) = Outcomes.pure ({r₁} : Bag P I1) := by
    simp only [vals, List.foldr, eval, evalRows, evalEs, evalE, Outcomes.both_pure_right,
      Outcomes.bind_pure]
    rfl
  have hstep : (fun w : Bag P I1 => overLists w fun xs =>
      eval M (.rel xs .nil) (.relRef .here)) = fun w => Outcomes.pure w := by
    funext w
    simp only [eval, Valuation.lookupRel, overLists_eq]
  have hsub : eval M .nil divergingPlan ⊆ {.diverge} := by
    have heval : eval M .nil divergingPlan =
        evalRec true (Outcomes.pure ({r₁} : Bag P I1)) (fun w => Outcomes.pure w) := by
      change (evalRec true (eval M .nil (vals [some 1]))
          (fun w => overLists w fun xs => eval M (.rel xs .nil) (.relRef .here))).bind
          (fun res => overLists res fun xs => eval M (.rel xs .nil) (.relRef .here)) = _
      rw [hbase, hstep, Outcomes.bind_pure_self]
    rw [heval]
    rintro r hr
    simp only [evalRec, Outcomes.bind_pure, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hr
    rcases hr with ⟨n, hn⟩ | ⟨rfl, _⟩
    · have hne : ({r₁} : Bag P I1) ≠ 0 := Multiset.singleton_ne_zero r₁
      rw [evalRecSteps_id_eq_empty n {r₁} {r₁} hne] at hn
      exact False.elim hn
    · rfl
  have hnoerr : .err ∉ eval M .nil divergingPlan := fun herr => by cases hsub herr
  have hok : .ok (0 : Bag P I1) ∈ eval M .nil divergingPlan := hrel hnoerr rfl
  cases hsub hok

/-- Under symmetric `Outcomes.both`, `divergingPlan UNION ALL boomP` has both
`.err` and `.diverge` as outcomes, so it is NOT equivalent to `boomP` alone
(which only has `.err`). -/
theorem union_diverge_err_not_equiv_err :
    ¬ Equiv ([] : List (Constraint P)) (.setOp .union true divergingPlan boomP) boomP := by
  intro heq
  let M : Model P := { db := ⟨fun _ => []⟩, env := {} }
  have hrel : eval M .nil boomP = eval M .nil (.setOp .union true divergingPlan boomP) :=
    heq M (fun _ hc => nomatch hc) .nil
  let r₁ : Row P I1 := .cons (some (1 : Int64)) .nil
  have hbase : eval M .nil (vals [some 1]) = Outcomes.pure ({r₁} : Bag P I1) := by
    simp only [vals, List.foldr, eval, evalRows, evalEs, evalE, Outcomes.both_pure_right,
      Outcomes.bind_pure]
    rfl
  have hstep : (fun w : Bag P I1 => overLists w fun xs =>
      eval M (.rel xs .nil) (.relRef .here)) = fun w => Outcomes.pure w := by
    funext w
    simp only [eval, Valuation.lookupRel, overLists_eq]
  have hdiv_in : .diverge ∈ eval M .nil divergingPlan := by
    change .diverge ∈ (evalRec true (eval M .nil (vals [some 1]))
        (fun w => overLists w fun xs => eval M (.rel xs .nil) (.relRef .here))).bind
        (fun res => overLists res fun xs => eval M (.rel xs .nil) (.relRef .here))
    rw [hbase, hstep, Outcomes.bind_pure_self]
    simp only [evalRec, Outcomes.bind_pure, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
    refine Or.inr ⟨trivial, ?_⟩
    exact ⟨fun n => (n + 1) • ({r₁} : Bag P I1), fun _ => {r₁}, one_nsmul _, rfl, fun n =>
      ⟨Multiset.singleton_ne_zero r₁, {r₁}, rfl, succ_nsmul _ _, rfl⟩⟩
  have hboom_ne : (eval M .nil boomP).Nonempty := eval_nonempty M .nil boomP
  have hdiv_union : .diverge ∈ eval M .nil (.setOp .union true divergingPlan boomP) := by
    change .diverge ∈ Outcomes.both (eval M .nil divergingPlan) (eval M .nil boomP) _
    exact Outcomes.diverge_mem_both_left hboom_ne hdiv_in
  rw [← hrel] at hdiv_union
  exact Plan.terminates_sound (C := ([] : List (Constraint P))) (p := boomP) rfl M
    (fun _ hc => nomatch hc) .nil hdiv_union

end Sqlemma.Tests.M6Counterexamples
