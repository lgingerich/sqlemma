import Tests.Guards
import Tests.Runner
import Tests.AxiomCheck

/-!
# `lake test`

Importing `Tests.Guards`, `Tests.Runner` and `Tests.AxiomCheck` makes Lake build
them first, which runs every `#guard` and the axiom check. This executable then
scans the sources under `Sqlemma/` and `Runner/` for escape hatches (`SPEC.md`
§13, `AGENTS.md`).

Comments and string literals are stripped before scanning, so prose may name
the forbidden words.
-/

/-- The directories scanned. `Runner/` is untrusted test tooling, but it is held to
the same rules as the compute modules: no escape hatches and no Mathlib. -/
def scannedDirs : List System.FilePath := ["Sqlemma", "Runner"]

/-- Words forbidden in every scanned source file. -/
def forbiddenEverywhere : List String :=
  ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe", "partial",
   "opaque"]

/-- Words also forbidden in compute modules; every module under `Sqlemma/` is a
compute module until the proof library arrives in M1 step 3, and `Runner/` follows
the same rules. -/
def forbiddenInCompute : List String :=
  ["noncomputable", "Classical", "panic!", "get!", "unreachable!", "Mathlib"]

/-- Remove `--` line comments, nested `/- -/` block comments and string literals. -/
partial def stripCode (cs : List Char) (depth : Nat := 0) (acc : Array Char := #[]) : String :=
  match depth, cs with
  | _, [] => String.ofList acc.toList
  | 0, '-' :: '-' :: rest => stripCode (rest.dropWhile (· != '\n')) 0 acc
  | d, '/' :: '-' :: rest => stripCode rest (d + 1) (acc.push ' ')
  | d + 1, '-' :: '/' :: rest => stripCode rest d acc
  | d + 1, _ :: rest => stripCode rest (d + 1) acc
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
  let forbidden := forbiddenEverywhere ++ forbiddenInCompute
  let mut failures := 0
  for file in files do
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
