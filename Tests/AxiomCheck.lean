import Lean
import SqlemmaRuntime
import SqlemmaProofs
import Tests.RegistrySound

/-!
# Axiom check

Every declaration of the `Sqlemma` modules and `Tests.RegistrySound` may depend
only on `propext`, `Quot.sound` and `Classical.choice` (`SPEC.md` §13). This
rejects `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`),
`decide +native` (the auxiliary axiom it declares) and any declared axiom.

The modules are imported through the two layer umbrellas, so every module of
either layer is checked; `lake test` separately checks that every file under
`Sqlemma/` is in one umbrella. An axiom check cannot see a declaration that was
added without kernel checking (`debug.skipKernelTC`); the scan in `Tests/Main.lean`
rejects the commands and options that can add one.

The check runs while this file is compiled, so `lake test` fails if it fails.
-/

open Lean Elab Command

/-- Fail if any declaration from a module under `Sqlemma`, an umbrella (which
should hold none), or `Tests.RegistrySound` depends on an axiom other than
`propext`, `Quot.sound` and `Classical.choice`. -/
elab "#check_sqlemma_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Sqlemma).isPrefixOf mod || mod == `SqlemmaRuntime || mod == `SqlemmaProofs ||
        mod == `Tests.RegistrySound do
      continue
    checked := checked + 1
    for ax in ← liftCoreM (collectAxioms n) do
      unless allowed.contains ax do bad := bad.push (n, ax)
  if checked == 0 then throwError "axiom check found no Sqlemma declarations"
  unless bad.isEmpty do
    throwError m!"forbidden axioms:\n{bad.toList.map fun (n, ax) => m!"{n} uses {ax}"}"
  logInfo m!"axiom check: {checked} declarations, all within propext, Quot.sound, Classical.choice"

#check_sqlemma_axioms
