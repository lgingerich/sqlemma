import Tests.Guards
import Tests.Runner
import Tests.Falsify
import Tests.Boolean
import Tests.Filter
import Tests.FilterPush
import Tests.Project
import Tests.JoinUnionDistinct

/-!
# `lake test`

Importing `Tests.Guards`, `Tests.Runner`, `Tests.Falsify`, `Tests.Boolean`, `Tests.Filter`,
`Tests.FilterPush`, `Tests.Project` and `Tests.JoinUnionDistinct`
makes Lake build them first, which runs every `#guard`. This executable then
scans the sources under `Sqlemma/` and `Runner/` for escape hatches (`SPEC.md`
§13, `AGENTS.md`).

`Tests.AxiomCheck` is built separately by the `lakefile.lean` `test` script so
this executable stays Mathlib-free (no Mathlib C compilation on clean builds).

Comments and string literals are stripped before scanning, so prose may name
the forbidden words.
-/

/-- The directories scanned. `Runner/` is untrusted test tooling, but it is held to
the same rules as the compute modules: no escape hatches and no Mathlib. -/
def scannedDirs : List System.FilePath := ["Sqlemma", "Runner"]

/-- Modules that belong to the proof layer (`SqlemmaProofs` in `lakefile.lean`).
Every other file under `Sqlemma/` and `Runner/` is treated as a compute module
and checked against `forbiddenInCompute`. -/
def proofFiles : List System.FilePath :=
  [ "Sqlemma/Core/Lawful.lean"
  , "Sqlemma/Core/Semantics.lean"
  , "Sqlemma/Core/ExecSound.lean"
  , "Sqlemma/Dialects/PostgresLawful.lean"
  , "Sqlemma/Analyses/Sound.lean"
  ]

/-- Whether a file is in the proof layer (`SqlemmaProofs`). -/
def isProofFile (path : System.FilePath) : Bool :=
  proofFiles.contains path || path.toString.startsWith "Sqlemma/Laws/"

/-- Words forbidden in every scanned source file (both compute and proof). -/
def forbiddenEverywhere : List String :=
  ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe", "partial",
   "opaque", "panic!", "get!", "unreachable!"]

/-- Words additionally forbidden in compute modules (`SqlemmaRuntime` and `Runner`). -/
def forbiddenInCompute : List String :=
  ["noncomputable", "Classical", "Mathlib"]

/-- Remove `--` line comments, nested `/- -/` block comments and string literals. -/
partial def stripCode (cs : List Char) (depth : Nat := 0) (acc : Array Char := #[]) : String :=
  match depth, cs with
  | _, [] => String.ofList acc.toList
  | 0, '-' :: '-' :: rest => stripCode (rest.dropWhile (· != '\n')) 0 acc
  | d, '/' :: '-' :: rest => stripCode rest (d + 1) (acc.push ' ')
  | d + 1, '-' :: '/' :: rest => stripCode rest d acc
  | d + 1, _ :: rest => stripCode rest (d + 1) (acc.push ' ')
  | 0, '"' :: rest => stripCode (skipString rest) 0 (acc.push ' ')
  | 0, c :: rest => stripCode rest 0 (acc.push c)
where
  skipString : List Char → List Char
    | [] => []
    | '\\' :: _ :: rest => skipString rest
    | '"' :: rest => rest
    | _ :: rest => skipString rest

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '!' || c == '.' || c == '\''

/-- The identifier-like tokens of a stripped source. -/
def tokens (s : String) : List String :=
  let (toks, cur) := s.toList.foldl (init := ([], [])) fun (toks, cur) c =>
    if isIdentChar c then (toks, c :: cur)
    else if cur.isEmpty then (toks, cur) else (String.ofList cur.reverse :: toks, [])
  if cur.isEmpty then toks else String.ofList cur.reverse :: toks

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out := out ++ (← leanFiles entry.path)
    else if entry.path.extension == some "lean" then out := out.push entry.path
  return out

def main : IO UInt32 := do
  let mut files := #[]
  for dir in scannedDirs do
    let found ← leanFiles dir
    if found.isEmpty then
      IO.eprintln s!"escape-hatch scan: no files under {dir}/"
      return 1
    files := files ++ found
  let mut failures := 0
  for file in files do
    let forbidden :=
      if isProofFile file then forbiddenEverywhere
      else forbiddenEverywhere ++ forbiddenInCompute
    let toks := tokens (stripCode (← IO.FS.readFile file).toList)
    for tok in toks do
      -- A qualified name such as `Classical.choice` is caught by its components.
      for part in tok.splitOn "." do
        if forbidden.contains part then
          IO.eprintln s!"{file}: forbidden token `{part}`"
          failures := failures + 1
  if failures == 0 then
    IO.println s!"escape-hatch scan: {files.size} files clean"
    return 0
  else
    return 1
