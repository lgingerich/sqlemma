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

/-- The compute layer (`SPEC.md` §11): syntax, the `Postgres` dialect and the
evaluator. It imports no Mathlib and no proof module; every compute module is
listed here by name. The proof library `SqlemmaProofs` arrives with the semantics
in M1 step 3. -/
@[default_target]
lean_lib SqlemmaRuntime where
  roots := #[`Sqlemma.Core.Dialect, `Sqlemma.Core.Ctx, `Sqlemma.Core.Plan, `Sqlemma.Core.Subst,
    `Sqlemma.Core.Exec,
    `Sqlemma.Dialects.Postgres]
  leanOptions := sqlemmaOptions

/-- The Lean side of the conformance harness (`SPEC.md` §9.2): raw plans and their
JSON decoding, the elaborator, the `Postgres` front end and the request handler.
Untrusted test tooling; it imports no Mathlib. -/
@[default_target]
lean_lib Runner where
  roots := #[`Runner.RawPlan, `Runner.Elaborate, `Runner.Postgres, `Runner.Handler]
  leanOptions := sqlemmaOptions

/-- `sqlemma-run`: the JSON-lines driver the Rust harness talks to. -/
@[default_target]
lean_exe «sqlemma-run» where
  root := `Runner.Main
  leanOptions := sqlemmaOptions

/-- `#guard` tests of `exec` and the runner, and the axiom check; they run while
this library builds. -/
lean_lib Tests where
  globs := #[.submodules `Tests]
  leanOptions := sqlemmaOptions

/-- `lake test`: builds the tests (running every `#guard` and the axiom check),
then scans the sources for escape hatches. -/
@[test_driver]
lean_exe «sqlemma-test» where
  root := `Tests.Main
