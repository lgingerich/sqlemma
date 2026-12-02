import Lean
import Sqlemma.Core.Dialect
import Sqlemma.Core.Ctx
import Sqlemma.Core.Plan
import Sqlemma.Core.Subst
import Sqlemma.Core.Exec
import Sqlemma.Core.Lawful
import Sqlemma.Core.Semantics
import Sqlemma.Core.ExecSound
import Sqlemma.Dialects.Postgres
import Sqlemma.Dialects.PostgresLawful
import Sqlemma.Analyses.Static
import Sqlemma.Analyses.Sound
import Sqlemma.Rewrite.Rule
import Sqlemma.Rewrite.Filter
import Sqlemma.Rewrite.Join
import Sqlemma.Rewrite.Boolean
import Sqlemma.Laws.Congruence
import Sqlemma.Laws.Outcomes
import Sqlemma.Laws.Eval
import Sqlemma.Laws.Filter
import Sqlemma.Laws.Join
import Sqlemma.Laws.Rule
import Sqlemma.Laws.Boolean
import Sqlemma.Laws.Subst
import Sqlemma.Laws.FilterPush
import Sqlemma.Rewrite.Project
import Sqlemma.Laws.Project
import Sqlemma.Rewrite.Union
import Sqlemma.Laws.Union
import Sqlemma.Rewrite.Distinct
import Sqlemma.Laws.Distinct

/-!
# Axiom check

Every declaration of the `Sqlemma` modules may depend only on `propext`,
`Quot.sound` and `Classical.choice` (`SPEC.md` §13). This rejects `sorry`
(`sorryAx`), `native_decide` (`Lean.ofReduceBool`) and any declared axiom.

The check runs while this file is compiled, so `lake test` fails if it fails.
-/

open Lean Elab Command

/-- Fail if any declaration from a module under `Sqlemma` depends on an axiom
other than `propext`, `Quot.sound` and `Classical.choice`. -/
elab "#check_sqlemma_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Sqlemma).isPrefixOf mod do continue
    checked := checked + 1
    for ax in ← liftCoreM (collectAxioms n) do
      unless allowed.contains ax do bad := bad.push (n, ax)
  if checked == 0 then throwError "axiom check found no Sqlemma declarations"
  unless bad.isEmpty do
    throwError m!"forbidden axioms:\n{bad.toList.map fun (n, ax) => m!"{n} uses {ax}"}"
  logInfo m!"axiom check: {checked} declarations, all within propext, Quot.sound, Classical.choice"

#check_sqlemma_axioms
