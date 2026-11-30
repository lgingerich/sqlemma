import Lake
open Lake DSL

/-- Options shared by every library: `autoImplicit` is off so that a typo cannot
silently become a universally quantified variable (`AGENTS.md`, Lean rules). -/
abbrev sqlemmaOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩
]

package sqlemma where
  leanOptions := sqlemmaOptions

/-- The compute layer (`SPEC.md` §11): syntax, the `Generic` dialect and the
evaluator. It imports no Mathlib and no proof module; every compute module is
listed here by name. The proof library `SqlemmaProofs` arrives with the semantics
in M1 step 3. -/
@[default_target]
lean_lib SqlemmaRuntime where
  roots := #[`Sqlemma.Core.Dialect, `Sqlemma.Core.Ctx, `Sqlemma.Core.Plan, `Sqlemma.Core.Subst,
    `Sqlemma.Core.Exec,
    `Sqlemma.Dialects.Generic]
  leanOptions := sqlemmaOptions

/-- `#guard` tests of `exec` and the axiom check; they run while this library builds. -/
lean_lib Tests where
  globs := #[.submodules `Tests]
  leanOptions := sqlemmaOptions

/-- `lake test`: builds the tests (running every `#guard` and the axiom check),
then scans the sources for escape hatches. -/
@[test_driver]
lean_exe «sqlemma-test» where
  root := `Tests.Main
