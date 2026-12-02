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

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

/-- The compute layer (`SPEC.md` §11): syntax, the `Postgres` dialect, static
analyses, rewrite rules and the evaluator. It imports no Mathlib and no proof
module; every compute module is listed here by name. -/
@[default_target]
lean_lib SqlemmaRuntime where
  roots := #[`Sqlemma.Core.Dialect, `Sqlemma.Core.Ctx, `Sqlemma.Core.Plan, `Sqlemma.Core.Subst,
    `Sqlemma.Core.Exec,
    `Sqlemma.Dialects.Postgres,
    `Sqlemma.Analyses.Static,
    `Sqlemma.Rewrite.Rule, `Sqlemma.Rewrite.Filter, `Sqlemma.Rewrite.Join,
    `Sqlemma.Rewrite.Boolean, `Sqlemma.Rewrite.Project, `Sqlemma.Rewrite.Union,
    `Sqlemma.Rewrite.Distinct]
  leanOptions := sqlemmaOptions

/-- The proof layer (`SPEC.md` §11): dialect lawfulness, the trusted SQL
semantics, evaluator agreement and totality, analysis soundness and rewrite-law
proofs. May import targeted Mathlib modules. -/
@[default_target]
lean_lib SqlemmaProofs where
  roots := #[`Sqlemma.Core.Lawful, `Sqlemma.Core.Semantics, `Sqlemma.Core.ExecSound,
    `Sqlemma.Dialects.PostgresLawful,
    `Sqlemma.Analyses.Sound,
    `Sqlemma.Laws.Congruence, `Sqlemma.Laws.Outcomes, `Sqlemma.Laws.Eval, `Sqlemma.Laws.Filter, `Sqlemma.Laws.Join,
    `Sqlemma.Laws.Rule, `Sqlemma.Laws.Boolean, `Sqlemma.Laws.Subst, `Sqlemma.Laws.FilterPush,
    `Sqlemma.Laws.Project, `Sqlemma.Laws.Union, `Sqlemma.Laws.Distinct]
  leanOptions := sqlemmaOptions

/-- The Lean side of the conformance harness (`SPEC.md` §9.2, §9.4): raw plans and
their JSON decoding, the elaborator, the `Postgres` front end, rule falsification
and the request handler. Untrusted test tooling; it imports no Mathlib. -/
@[default_target]
lean_lib Runner where
  roots := #[`Runner.RawPlan, `Runner.Elaborate, `Runner.Postgres, `Runner.Falsify,
    `Runner.Handler]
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

/-- The `#guard` + escape-hatch scanner executable (Mathlib-free). -/
lean_exe «sqlemma-test» where
  root := `Tests.Main

/-- `lake test`: builds `Tests.AxiomCheck` (elaborating the axiom check without
linking Mathlib C objects) and `sqlemma-test` (running every `#guard`), then
runs the escape-hatch scan. -/
@[test_driver]
script test do
  let lake := (← getLakeInstall).lake.toString
  let s1 ← (← IO.Process.spawn {
    cmd := lake
    args := #["build", "Tests.AxiomCheck", "sqlemma-test", "--wfail"]
  }).wait
  if s1 != 0 then return s1
  let bin := ((← getRootPackage).binDir / "sqlemma-test").toString
  (← IO.Process.spawn { cmd := bin }).wait
