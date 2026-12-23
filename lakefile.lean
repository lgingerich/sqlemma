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

/-- The compute layer (`SPEC.md` §11): syntax, the `Postgres` and `DataFusion`
dialects, static analyses, rewrite rules and the evaluator, as listed by
`SqlemmaRuntime.lean`. It imports no Mathlib and no proof module. -/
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

/-- Public optimization and verification API (`SPEC.md` §11, §12 M7.2):
bidirectional typed IR JSON codec, versioned wire protocol, and pure request
handler. Imports no Mathlib. -/
@[default_target]
lean_lib Api where
  roots := #[`Api.Codec, `Api.PostgresCodec, `Api.DataFusionCodec, `Api.Protocol, `Api.Handler]

/-- `sqlemma-api`: the public JSON-lines optimization and verification server. -/
@[default_target]
lean_exe «sqlemma-api» where
  root := `Api.Main

/-- `#guard` tests of `exec` and the runner, the axiom check and the registry
soundness proof; they run while this library builds. -/
lean_lib Tests where
  globs := #[.submodules `Tests]

/-- The `#guard` + escape-hatch scanner executable (Mathlib-free). -/
lean_exe «sqlemma-test» where
  root := `Tests.Main

/-- Strip `--` line comments and nested `/- -/` block comments from Lean source,
matching `Tests/Main.lean`'s umbrella parser. -/
private def stripLeanComments (s : String) : String :=
  String.ofList (go 0 s.toList [])
where
  go : Nat → List Char → List Char → List Char
    | 0, [], acc => acc.reverse
    | 0, '-' :: '-' :: cs, acc => goLine cs (' ' :: acc)
    | 0, '/' :: '-' :: cs, acc => go 1 cs (' ' :: acc)
    | 0, c :: cs, acc => go 0 cs (c :: acc)
    | _ + 1, [], acc => acc.reverse
    | d + 1, '/' :: '-' :: cs, acc => go (d + 2) cs acc
    | d + 1, '-' :: '/' :: cs, acc => go d cs (' ' :: acc)
    | d + 1, _ :: cs, acc => go (d + 1) cs acc
  goLine : List Char → List Char → List Char
    | [], acc => acc.reverse
    | '\n' :: cs, acc => go 0 cs ('\n' :: acc)
    | _ :: cs, acc => goLine cs acc

/-- Module names imported by an umbrella file (`SqlemmaRuntime.lean` or
`SqlemmaProofs.lean`), parsed identically to `Tests/Main.lean:parseHeader`. -/
private def umbrellaModules (path : System.FilePath) : IO (Array String) := do
  let text := stripLeanComments (← IO.FS.readFile path)
  let ws := (text.splitOn "\n").flatMap fun line =>
    ((line.replace "\t" " ").replace "\r" " ").splitOn " " |>.filter (!·.isEmpty)
  let unquote (m : String) : String :=
    String.ofList (m.toList.filter fun c => c != '«' && c != '»')
  let rec parse : List String → Array String → Array String
    | "module" :: rest, acc | "prelude" :: rest, acc | "public" :: rest, acc
    | "meta" :: rest, acc | "private" :: rest, acc => parse rest acc
    | "import" :: "all" :: m :: rest, acc => parse rest (acc.push (unquote m))
    | "import" :: m :: rest, acc => parse rest (acc.push (unquote m))
    | _, acc => acc
  return parse ws #[]

/-- Replay `mods` through Lean's external kernel checker, one module per process
(passing several large modules at once crashes `leanchecker` on Lean 4.36), with
bounded parallelism. -/
private def runLeanchecker (leanchecker : String) (env : Array (String × Option String))
    (mods : Array String) (workers : Nat := 6) : IO UInt32 := do
  if mods.isEmpty then
    IO.eprintln "leanchecker: no modules found"
    return 1
  let nWorkers := min (max workers 1) mods.size
  let mut tasks : Array (Task (Except IO.Error (Array (String × UInt32 × String)))) := #[]
  for w in [:nWorkers] do
    let task ← IO.asTask (prio := .dedicated) do
      let mut failed : Array (String × UInt32 × String) := #[]
      let mut i := w
      while h : i < mods.size do
        let m := mods[i]
        let out ← IO.Process.output {
          cmd := leanchecker
          args := #[m]
          env := env
        }
        if out.exitCode != 0 then
          failed := failed.push (m, out.exitCode, out.stderr ++ out.stdout)
        i := i + nWorkers
      return failed
    tasks := tasks.push task
  let mut allFailed : Array (String × UInt32 × String) := #[]
  for task in tasks do
    let res ← IO.ofExcept (← IO.wait task)
    allFailed := allFailed ++ res
  if allFailed.isEmpty then
    IO.println s!"leanchecker: {mods.size} modules replayed cleanly"
    return 0
  for (m, code, msg) in allFailed do
    IO.eprintln s!"leanchecker failed on {m} (exit {code}):\n{msg}"
  return 1

/-- `lake test`: builds `Tests.AxiomCheck` (elaborating the axiom check without
linking Mathlib C objects), `Tests.RegistrySound` (proving every falsification
probe satisfies its guarantee) and `sqlemma-test` (running every `#guard`), runs
the layering and escape-hatch scan from the package root, and replays every
`Sqlemma` module and `Tests.RegistrySound` through `leanchecker`. -/
@[test_driver]
script test do
  let lake := (← getLakeInstall).lake.toString
  let s1 ← (← IO.Process.spawn {
    cmd := lake
    args := #["build", "Tests.AxiomCheck", "Tests.RegistrySound", "Tests.M6Counterexamples",
      "sqlemma-test", "--wfail"]
  }).wait
  if s1 != 0 then return s1
  let pkg ← getRootPackage
  let s2 ← (← IO.Process.spawn {
    cmd := (pkg.binDir / "sqlemma-test").toString
    cwd := pkg.dir
  }).wait
  if s2 != 0 then return s2
  let runtimeMods ← umbrellaModules (pkg.dir / "SqlemmaRuntime.lean")
  let proofMods ← umbrellaModules (pkg.dir / "SqlemmaProofs.lean")
  let mods := runtimeMods ++ proofMods ++ #["Tests.RegistrySound"]
  let leanchecker := ((← getLeanInstall).binDir / "leanchecker").toString
  let env ← getAugmentedEnv
  runLeanchecker leanchecker env mods
