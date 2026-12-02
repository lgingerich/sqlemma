import Lake
open Lake DSL

/-- Options for every module of the package, set once here: Lake passes a package's
`leanOptions` to the modules of all its libraries and executables. `autoImplicit`
is off so that a typo cannot silently become a universally quantified variable
(`AGENTS.md`, Lean rules). -/
abbrev sqlemmaOptions : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩
]

package sqlemma where
  leanOptions := sqlemmaOptions

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

/-- Every module under `Sqlemma/`. This library tells Lake where those modules live;
which layer each belongs to is decided by the umbrella module that imports it,
`SqlemmaRuntime.lean` or `SqlemmaProofs.lean`, and `lake test` checks that every
file is in exactly one (`SPEC.md` §11, §13). -/
lean_lib Sqlemma where
  globs := #[.submodules `Sqlemma]

/-- The compute layer (`SPEC.md` §11): syntax, the `Postgres` dialect, static
analyses, rewrite rules and the evaluator, as listed by `SqlemmaRuntime.lean`. It
imports no Mathlib and no proof module. -/
@[default_target]
lean_lib SqlemmaRuntime

/-- The proof layer (`SPEC.md` §11): dialect lawfulness, the trusted SQL
semantics, evaluator agreement and totality, analysis soundness and rewrite-law
proofs, as listed by `SqlemmaProofs.lean`. May import targeted Mathlib modules. -/
@[default_target]
lean_lib SqlemmaProofs

/-- The Lean side of the conformance harness (`SPEC.md` §9.2, §9.4): raw plans and
their JSON decoding, the elaborator, the `Postgres` front end, the resource bound,
rule falsification (checker, input builders, registry), the wire protocol and the
request handler. Untrusted test tooling; it imports no Mathlib. -/
@[default_target]
lean_lib Runner where
  roots := #[`Runner.RawPlan, `Runner.Elaborate, `Runner.Postgres, `Runner.Bound,
    `Runner.Falsify.Check, `Runner.Falsify.Inputs, `Runner.Falsify.Registry, `Runner.Protocol,
    `Runner.Handler]

/-- `sqlemma-run`: the JSON-lines driver the Rust harness talks to. -/
@[default_target]
lean_exe «sqlemma-run» where
  root := `Runner.Main

/-- `#guard` tests of `exec` and the runner, the axiom check and the registry
soundness proof; they run while this library builds. -/
lean_lib Tests where
  globs := #[.submodules `Tests]

/-- The `#guard` + escape-hatch scanner executable (Mathlib-free). -/
lean_exe «sqlemma-test» where
  root := `Tests.Main

/-- `lake test`: builds `Tests.AxiomCheck` (elaborating the axiom check without
linking Mathlib C objects), `Tests.RegistrySound` (proving every falsification
probe satisfies its guarantee) and `sqlemma-test` (running every `#guard`), then
runs the layering and escape-hatch scan from the package root. -/
@[test_driver]
script test do
  let lake := (← getLakeInstall).lake.toString
  let s1 ← (← IO.Process.spawn {
    cmd := lake
    args := #["build", "Tests.AxiomCheck", "Tests.RegistrySound", "sqlemma-test", "--wfail"]
  }).wait
  if s1 != 0 then return s1
  let pkg ← getRootPackage
  (← IO.Process.spawn { cmd := (pkg.binDir / "sqlemma-test").toString, cwd := pkg.dir }).wait
