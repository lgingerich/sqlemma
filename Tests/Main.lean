import Tests.Guards
import Tests.Runner
import Tests.Falsify
import Tests.Boolean
import Tests.Support
import Tests.Filter
import Tests.FilterPush
import Tests.Project
import Tests.JoinUnionDistinct
import Tests.M2Rewrite
import Tests.Subquery
import Tests.JoinKinds
import Tests.Decorrelate
import Tests.DepJoinPush
import Tests.DecorrelateDriver
import Tests.Normalize
import Tests.M6Rewrite
import Tests.Opaque
import Tests.Api
import Tests.DataFusion

/-!
# `lake test`

Importing `Tests.Guards`, `Tests.Runner`, `Tests.Falsify`, `Tests.Boolean`, `Tests.Support`,
`Tests.Filter`, `Tests.FilterPush`, `Tests.Project`, `Tests.JoinUnionDistinct`,
`Tests.M2Rewrite`, `Tests.Subquery`, `Tests.JoinKinds`, `Tests.Decorrelate`,
`Tests.DepJoinPush` and `Tests.DecorrelateDriver` makes Lake
build them first, which runs every `#guard`. This executable then
checks the sources under `Sqlemma/` and `Runner/` (`SPEC.md` §11, §13, `AGENTS.md`):

* **Layers.** `SqlemmaRuntime.lean` and `SqlemmaProofs.lean` import every module of
  the compute and of the proof layer. They are the only record of which layer a
  file is in: every `.lean` file under `Sqlemma/` must be imported by exactly one of
  them, every module they import must exist under `Sqlemma/`, and they hold nothing
  but imports.
* **Imports.** A compute module imports only core (`Init`, `Std`, `Lean`) and compute
  modules; a `Runner/` module may also import `Runner` modules and `SqlemmaRuntime`.
  So neither reaches Mathlib or a proof module, even through another import.
* **Words.** No file under `Sqlemma/` or `Runner/` contains a word of
  `forbiddenEverywhere` or a `#` command. Compute and `Runner/` files also contain no
  word of `forbiddenInCompute` and no panicking `!` accessor (`head!`, `xs[i]!`).

`Tests/` as a whole is not scanned because the axiom check is a metaprogram
that imports the proof layer and the test files are made of `#guard` commands;
however, `Tests/RegistrySound.lean` proves soundness of the falsification
registry and is scanned under the proof-layer escape-hatch rules.

`Tests.AxiomCheck` and the kernel replay are run separately by the `lakefile.lean`
`test` script, so this executable stays Mathlib-free (no Mathlib C compilation on
clean builds).

Comments and the text of string and character literals are blanked before
scanning, so prose may name the forbidden words; the code in the `{…}` holes of an
interpolated string is scanned.
-/

/-! ## Reading Lean source -/

/-- A comment or literal character, blanked; a line break is kept so that line
numbers survive. -/
def blank (c : Char) : Char := if c == '\n' then '\n' else ' '

/-- Whether `c` can continue an identifier: Lean's own rule (letters, digits, `_`,
`'`, `!`, `?`, letter-like and subscript characters), plus `.` so that a qualified
name is one token. -/
def isIdentChar (c : Char) : Bool := Lean.isIdRest c || c == '.'

/-- What the stripper is inside, innermost first. Code at the top of the file is
the empty stack. -/
inductive StripCtx where
  /-- The text of an interpolated string (`s!"…"`). -/
  | interp
  /-- The code of a `{…}` hole of an interpolated string, with `braces` `{` open in it. -/
  | hole (braces : Nat)

/-- Skip a `--` comment up to its line break. -/
def lineComment : List Char → Array Char → List Char × Array Char
  | [], acc => ([], acc)
  | '\n' :: rest, acc => ('\n' :: rest, acc)
  | c :: rest, acc => lineComment rest (acc.push (blank c))

/-- Skip the rest of a `/- -/` comment, `depth` levels deep. -/
def blockComment : List Char → Nat → Array Char → List Char × Array Char
  | [], _, acc => ([], acc)
  | '-' :: '/' :: rest, 1, acc => (rest, acc ++ #[' ', ' '])
  | '-' :: '/' :: rest, d + 2, acc => blockComment rest (d + 1) (acc ++ #[' ', ' '])
  | '/' :: '-' :: rest, d, acc => blockComment rest (d + 1) (acc ++ #[' ', ' '])
  | c :: rest, d, acc => blockComment rest d (acc.push (blank c))

/-- Skip the rest of a string literal, after its opening `"`. -/
def plainString : List Char → Array Char → List Char × Array Char
  | [], acc => ([], acc)
  | '\\' :: c :: rest, acc => plainString rest (acc.push ' ' |>.push (blank c))
  | '"' :: rest, acc => (rest, acc.push ' ')
  | c :: rest, acc => plainString rest (acc.push (blank c))

/-- Skip the rest of a raw string literal `r#…#"…"#…#` with `hashes` hashes, after
its opening `"`. -/
def rawString (hashes : Nat) : List Char → Array Char → List Char × Array Char
  | [], acc => ([], acc)
  | '"' :: rest, acc =>
    if rest.take hashes == List.replicate hashes '#' then
      (rest.drop hashes, acc ++ Array.replicate (hashes + 1) ' ')
    else rawString hashes rest (acc.push ' ')
  | c :: rest, acc => rawString hashes rest (acc.push (blank c))

/-- The opening of a raw string after its `r`: the number of hashes, and the input
after the `"`. -/
def rawStringOpen? (cs : List Char) : Option (Nat × List Char) :=
  let hashes := (cs.takeWhile (· == '#')).length
  match cs.drop hashes with
  | '"' :: rest => some (hashes, rest)
  | _ => none

/-- A character literal after its opening `'`: the input after the closing `'`, and
the literal's length without its opening quote. -/
def charLiteral? : List Char → Option (List Char × Nat)
  | '\\' :: _ :: rest =>
    -- The character after `\` belongs to the escape, even when it is `'`.
    let body := rest.takeWhile (· != '\'')
    match rest.drop body.length with
    | '\'' :: after => some (after, body.length + 3)
    | _ => none
  | c :: '\'' :: after => if c == '\n' then none else some (after, 2)
  | _ => none

/-- Replace comments and the text of string and character literals by blanks,
keeping the code in the holes of interpolated strings. The result has one
character per input character, so positions and line numbers are kept. -/
partial def strip (cs : List Char) (stack : List StripCtx) (acc : Array Char) : Array Char :=
  match stack, cs with
  | _, [] => acc
  | .interp :: st, '\\' :: c :: rest => strip rest (.interp :: st) (acc.push ' ' |>.push (blank c))
  | .interp :: st, '"' :: rest => strip rest st (acc.push ' ')
  | .interp :: st, '{' :: rest => strip rest (.hole 0 :: .interp :: st) (acc.push ' ')
  | .interp :: st, c :: rest => strip rest (.interp :: st) (acc.push (blank c))
  | st, '-' :: '-' :: rest =>
    let (rest, acc) := lineComment rest (acc ++ #[' ', ' '])
    strip rest st acc
  | st, '/' :: '-' :: rest =>
    let (rest, acc) := blockComment rest 1 (acc ++ #[' ', ' '])
    strip rest st acc
  | .hole 0 :: st, '}' :: rest => strip rest st (acc.push ' ')
  | .hole (n + 1) :: st, '}' :: rest => strip rest (.hole n :: st) (acc.push '}')
  | .hole n :: st, '{' :: rest => strip rest (.hole (n + 1) :: st) (acc.push '{')
  | st, '"' :: rest =>
    -- `s!"`, `m!"`, `f!"`: an identifier ending in `!` opens an interpolated string.
    if acc.size ≥ 2 && acc.back? == some '!' && (acc[acc.size - 2]?.any isIdentChar) then
      strip rest (.interp :: st) (acc.push ' ')
    else
      let (rest, acc) := plainString rest (acc.push ' ')
      strip rest st acc
  | st, '\'' :: rest =>
    -- After an identifier character, `'` is a prime (`x'`), not a character literal.
    if acc.back?.any isIdentChar then strip rest st (acc.push '\'')
    else match charLiteral? rest with
      | some (after, n) => strip after st (acc ++ Array.replicate (n + 1) ' ')
      | none => strip rest st (acc.push '\'')
  | st, 'r' :: rest =>
    match rawStringOpen? rest with
    | some (hashes, body) =>
      if acc.back?.any isIdentChar then strip rest st (acc.push 'r')
      else
        let (after, acc) := rawString hashes body (acc ++ Array.replicate (hashes + 2) ' ')
        strip after st acc
    | none => strip rest st (acc.push 'r')
  | st, c :: rest => strip rest st (acc.push c)

/-- The code of a Lean source: comments and the text of string and character
literals blanked, line breaks kept. -/
def stripCode (src : String) : String := String.ofList (strip src.toList [] #[]).toList

/-- The identifier-like tokens of a line of stripped code. `!` belongs to a token
(`get!`, `!b`) except in `!=`. -/
def tokens (s : String) : List String :=
  go s.toList [] []
where
  flush (cur : List Char) (toks : List String) : List String :=
    if cur.isEmpty then toks else String.ofList cur.reverse :: toks
  go : List Char → List Char → List String → List String
    | [], cur, toks => (flush cur toks).reverse
    | '!' :: '=' :: rest, cur, toks => go rest [] (flush cur toks)
    | c :: rest, cur, toks =>
      if isIdentChar c then go rest (c :: cur) toks else go rest [] (flush cur toks)

/-- The whitespace-separated words of a string. -/
def words (s : String) : List String :=
  (s.splitOn "\n").flatMap fun line =>
    ((line.replace "\t" " ").replace "\r" " ").splitOn " " |>.filter (!·.isEmpty)

/-- A module name as written in an import, with any `«»` quoting removed. -/
def unquote (m : String) : String := String.ofList (m.toList.filter fun c => c != '«' && c != '»')

/-- The imports in the header of a stripped source (`module`, `prelude`, and `import`
with its `public`, `meta`, `private` and `all` modifiers), and the words after the
header. -/
def parseHeader : List String → List String × List String
  | ws => go ws []
where
  go : List String → List String → List String × List String
    | "module" :: ws, acc | "prelude" :: ws, acc | "public" :: ws, acc
    | "meta" :: ws, acc | "private" :: ws, acc => go ws acc
    | "import" :: "all" :: m :: ws, acc => go ws (unquote m :: acc)
    | "import" :: m :: ws, acc => go ws (unquote m :: acc)
    | ws, acc => (acc.reverse, ws)

/-- The source file of a module of this package: `Sqlemma.Core.Plan` is
`Sqlemma/Core/Plan.lean`. -/
def modulePath (m : String) : System.FilePath :=
  (System.FilePath.mk ("/".intercalate (m.splitOn "."))).addExtension "lean"

/-- The first component of a module name. -/
def moduleRoot (m : String) : String := (m.splitOn ".").headD ""

/-- The `#` commands of a line of stripped code (`#eval`, `#exit`, `#print`). -/
def hashCommands : List Char → List String
  | [] => []
  | '#' :: tl@(c :: rest) =>
    if c.isAlpha then ("#" ++ String.ofList (tl.takeWhile isIdentChar)) :: hashCommands rest
    else hashCommands tl
  | _ :: rest => hashCommands rest

/-- Whether a line of stripped code indexes with `]!`, which panics out of range
(`]!=` is a comparison). -/
def hasBangIndex : List Char → Bool
  | [] => false
  | ']' :: '!' :: '=' :: rest => hasBangIndex rest
  | ']' :: '!' :: _ => true
  | _ :: rest => hasBangIndex rest

/-! ## Rules -/

/-- The umbrella of the compute layer: it imports every compute module. -/
def runtimeUmbrella : System.FilePath := "SqlemmaRuntime.lean"

/-- The umbrella of the proof layer: it imports every proof module. -/
def proofsUmbrella : System.FilePath := "SqlemmaProofs.lean"

/-- The directories scanned. `Runner/` and `Api/` are outside `Sqlemma/`, but
they are held to the same rules as the compute modules: no escape hatches and
no Mathlib. -/
def scannedDirs : List System.FilePath := ["Sqlemma", "Runner", "Api"]

/-- Proof-bearing files outside `Sqlemma/` that are held to the proof-layer
escape-hatch rules. -/
def extraProofFiles : List System.FilePath := [("Tests" : System.FilePath) / "RegistrySound.lean"]

/-- The layer of a scanned file. -/
inductive Layer where
  /-- A module of the compute layer (`SqlemmaRuntime.lean`). -/
  | compute
  /-- A module of the proof layer (`SqlemmaProofs.lean`). -/
  | proof
  /-- A module of the harness's Lean side (`Runner/`), held to the compute rules. -/
  | runner
  /-- A module of the public API (`Api/`), held to the compute rules. -/
  | api
  deriving BEq

/-- Words forbidden in every scanned source file, compute and proof. The first line
holds the proof escape hatches. The rest run or declare metaprograms or set
options, with which a file can add a theorem the kernel never checked
(`set_option debug.skipKernelTC true in run_cmd … addDecl …`, or the same through
`#eval` or an elaborator attribute) or switch on `decide +native`; library code
needs none of them. `#` commands and the names of `forbiddenPrefixes` are rejected
too. -/
def forbiddenEverywhere : List String :=
  ["sorry", "admit", "axiom", "native_decide", "implemented_by", "extern", "unsafe", "partial",
   "opaque", "panic!", "get!", "unreachable!",
   "set_option", "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",
   "elab", "elab_rules", "command_elab", "term_elab", "tactic", "macro", "macro_rules",
   "initialize", "builtin_initialize",
   "addAndCompile", "skipKernelTC", "native", "debug"]

/-- Name prefixes forbidden in every scanned source file: `addDecl` and the functions
that add a declaration without checking it, `addDeclCore` and
`addDeclWithoutChecking`. -/
def forbiddenPrefixes : List String := ["addDecl"]

/-- Whether a name component is forbidden in a file whose forbidden words are
`forbidden`. -/
def isForbidden (forbidden : List String) (part : String) : Bool :=
  forbidden.contains part || forbiddenPrefixes.any fun pre => part.startsWith pre

/-- Words additionally forbidden in compute modules and `Runner/`. -/
def forbiddenInCompute : List String :=
  ["noncomputable", "Classical", "Mathlib"]

/-- The string interpolation prefixes, which end in `!` but do not panic. -/
def interpolationPrefixes : List String := ["s!", "m!", "f!"]

/-- Whether a name component is a panicking `!` accessor (`head!`, `toNat!`): it ends
in `!`, is longer than `!` itself, and is not an interpolation prefix. -/
def isBangAccessor (part : String) : Bool :=
  part.length > 1 && part.endsWith "!" && !interpolationPrefixes.contains part

/-- Why a compute or `Runner/` file may not import module `m`, if it may not. Allowed
are core (`Init`, `Std`, `Lean`) and compute modules, and for `Runner/` also `Runner`
modules and the compute umbrella. -/
def importProblem (layer : Layer) (computeMods proofMods : List String) (m : String) :
    Option String :=
  if moduleRoot m == "Mathlib" then some s!"imports Mathlib (`{m}`)"
  else if proofMods.contains m || m == "SqlemmaProofs" then some s!"imports proof module `{m}`"
  else if ["Init", "Std", "Lean"].contains (moduleRoot m) || computeMods.contains m then none
  else if layer == .runner && (moduleRoot m == "Runner" || m == "SqlemmaRuntime") then none
  else if layer == .api && (moduleRoot m == "Api" || m == "SqlemmaRuntime") then none
  else some s!"imports `{m}`, which is neither core (`Init`, `Std`, `Lean`) nor a compute module"

/-- The modules an umbrella imports, and the problems with it: a module outside
`Sqlemma/`, a module whose file does not exist, or anything besides imports. -/
def readUmbrella (path : System.FilePath) : IO (List String × Array String) := do
  unless (← path.pathExists) do return ([], #[s!"{path}: missing"])
  let (mods, rest) := parseHeader (words (stripCode (← IO.FS.readFile path)))
  let mut problems := #[]
  if let w :: _ := rest then
    problems := problems.push s!"{path}: holds something besides imports, from `{w}`"
  for m in mods do
    if moduleRoot m != "Sqlemma" then
      problems := problems.push s!"{path}: imports `{m}`, which is not a module under Sqlemma/"
    else if !(← (modulePath m).pathExists) then
      problems := problems.push s!"{path}: imports `{m}`, but {modulePath m} does not exist"
  return (mods, problems)

/-- The problems in one scanned file of the given layer. -/
def scanFile (path : System.FilePath) (layer : Layer) (computeMods proofMods : List String) :
    IO (Array String) := do
  let code := stripCode (← IO.FS.readFile path)
  let mut problems := #[]
  if layer != .proof then
    for m in (parseHeader (words code)).1 do
      if let some why := importProblem layer computeMods proofMods m then
        problems := problems.push s!"{path}: {why}"
  let forbidden :=
    if layer == .proof then forbiddenEverywhere else forbiddenEverywhere ++ forbiddenInCompute
  let mut lineNo := 0
  for line in code.splitOn "\n" do
    lineNo := lineNo + 1
    for tok in tokens line do
      -- A qualified name such as `Classical.choice` is caught by its components.
      for part in tok.splitOn "." do
        if isForbidden forbidden part then
          problems := problems.push s!"{path}:{lineNo}: forbidden token `{part}`"
        else if layer != .proof && isBangAccessor part then
          problems := problems.push s!"{path}:{lineNo}: panicking accessor `{part}`"
    if layer != .proof && hasBangIndex line.toList then
      problems := problems.push s!"{path}:{lineNo}: panicking index `]!`"
    for cmd in hashCommands line.toList do
      problems := problems.push s!"{path}:{lineNo}: `{cmd}` command"
  return problems

partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out := out ++ (← leanFiles entry.path)
    else if entry.path.extension == some "lean" then out := out.push entry.path
  return out.qsort (·.toString < ·.toString)

def main : IO UInt32 := do
  let (computeMods, p1) ← readUmbrella runtimeUmbrella
  let (proofMods, p2) ← readUmbrella proofsUmbrella
  let mut problems := p1 ++ p2
  let mut files : Array (System.FilePath × Layer) := #[]
  for dir in scannedDirs do
    let found ← leanFiles dir
    if found.isEmpty then
      IO.eprintln s!"scan: no files under {dir}/"
      return 1
    for file in found do
      if dir == "Runner" then files := files.push (file, .runner)
      else if dir == "Api" then files := files.push (file, .api)
      else
        let inCompute := computeMods.any (modulePath · == file)
        let inProofs := proofMods.any (modulePath · == file)
        if inCompute && inProofs then
          problems := problems.push s!"{file}: imported by both {runtimeUmbrella} and {proofsUmbrella}"
        else if !inCompute && !inProofs then
          problems := problems.push s!"{file}: imported by neither {runtimeUmbrella} nor {proofsUmbrella}"
        -- A file in both or neither umbrella is held to the stricter, compute rules.
        files := files.push (file, if inProofs && !inCompute then .proof else .compute)
  for file in extraProofFiles do
    if !(← file.pathExists) then
      problems := problems.push s!"{file}: missing"
    else
      files := files.push (file, .proof)
  for (file, layer) in files do
    problems := problems ++ (← scanFile file layer computeMods proofMods)
  if problems.isEmpty then
    let count (l : Layer) := (files.filter (·.2 == l)).size
    IO.println s!"scan: {files.size} files clean ({count .compute} compute, {count .proof} proof, \
      {count .runner} runner, {count .api} api); layers, imports and escape hatches checked"
    return 0
  else
    for p in problems do IO.eprintln p
    IO.eprintln s!"scan: {problems.size} problems"
    return 1

/-! ## Tests of the scanner -/

-- Comments, strings and character literals are blanked; an interpolated string's
-- holes are code.
#guard tokens (stripCode "a -- sorry\n/- sorry /- nested -/ sorry -/ b") == ["a", "b"]
#guard tokens (stripCode "x := \"sorry\" ++ s!\"sorry {xs.head!} sorry\"") ==
  ["x", "s!", "xs.head!"]
#guard tokens (stripCode "c = '\"' ++ d -- \"") == ["c", "d"]
#guard tokens (stripCode "c = '\\'' ++ '\\\\' ++ d") == ["c", "d"]
#guard tokens (stripCode "r\"\\\" sorry r#\"a \"b\" sorry\"# c") == ["sorry", "c"]
#guard tokens (stripCode "h' x'' (y', 'a') ρ'") == ["h'", "x''", "y'", "ρ'"]
-- Line breaks inside comments and strings are kept.
#guard ((stripCode "/- a\nb -/ \"c\nd\" e").splitOn "\n").length == 3
-- `!=` is not part of a token; `!b` and `get!` are.
#guard tokens "a!= b != !c xs.get! i" == ["a", "b", "!c", "xs.get!", "i"]
#guard isForbidden forbiddenEverywhere "addDeclWithoutChecking" &&
  isForbidden forbiddenEverywhere "elab" && !isForbidden forbiddenEverywhere "Elab" &&
  !isForbidden forbiddenEverywhere "eval"
#guard isBangAccessor "head!" && isBangAccessor "toNat!" && !isBangAccessor "s!" &&
  !isBangAccessor "!" && !isBangAccessor "!b"
#guard hasBangIndex "xs[i]!".toList && !hasBangIndex "xs[i]!= y".toList &&
  !hasBangIndex "xs[i]? != y".toList
#guard hashCommands "#eval f #[1] #exit".toList == ["#eval", "#exit"]
-- The header ends at the first word that is not part of an import.
#guard parseHeader (words (stripCode
    "module\n-- c\npublic import Sqlemma.Core.Plan\nimport all «Mathlib».Data\n\
     /-! doc -/\n@[expose] public section")) ==
  (["Sqlemma.Core.Plan", "Mathlib.Data"], ["@[expose]", "public", "section"])
#guard modulePath "Sqlemma.Core.Plan" == ("Sqlemma" : System.FilePath) / "Core" / "Plan.lean"
#guard importProblem .compute ["Sqlemma.Core.Plan"] ["Sqlemma.Core.Semantics"] "Sqlemma.Core.Plan"
  == none
#guard (importProblem .compute [] ["Sqlemma.Core.Semantics"] "Sqlemma.Core.Semantics").isSome
#guard (importProblem .compute [] [] "Mathlib.Data.Set.Basic").isSome
#guard (importProblem .compute [] [] "Tests.AxiomCheck").isSome
#guard (importProblem .compute [] [] "Runner.RawPlan").isSome
#guard importProblem .runner [] [] "Runner.RawPlan" == none
#guard importProblem .runner [] [] "Lean.Data.Json" == none
