module

/-!
# PostgreSQL `LIKE` pattern matcher (`C` collation)

Linear-time NFA matcher for SQL `LIKE` / `LIKE ... ESCAPE` (PostgreSQL manual §9.7.1).
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

/-- A compiled token of a SQL `LIKE` pattern (PostgreSQL manual §9.7.1). -/
inductive LikeToken where
  /-- `%`: matches any sequence of zero or more characters. -/
  | anySeq
  /-- `_`: matches any single character. -/
  | anyChar
  /-- A literal character (escaped or ordinary). -/
  | lit (c : Char)
  deriving DecidableEq, Repr

/-- Compile a `LIKE` pattern into tokens under escape character `esc`
(PostgreSQL manual §9.7.1). A trailing escape character raises
`invalid_escape_sequence` (`SQLSTATE 22025`). -/
def compileLikePattern (esc : Option Char) : List Char → Except Unit (List LikeToken)
  | [] => .ok []
  | c :: rest =>
    match esc with
    | some e =>
      if c == e then
        match rest with
        | [] => .error ()
        | d :: rest' => do
          let tail ← compileLikePattern esc rest'
          .ok (.lit d :: tail)
      else if c == '%' then do
        let tail ← compileLikePattern esc rest
        .ok (.anySeq :: tail)
      else if c == '_' then do
        let tail ← compileLikePattern esc rest
        .ok (.anyChar :: tail)
      else do
        let tail ← compileLikePattern esc rest
        .ok (.lit c :: tail)
    | none =>
      if c == '%' then do
        let tail ← compileLikePattern esc rest
        .ok (.anySeq :: tail)
      else if c == '_' then do
        let tail ← compileLikePattern esc rest
        .ok (.anyChar :: tail)
      else do
        let tail ← compileLikePattern esc rest
        .ok (.lit c :: tail)

/-- Propagate reachability across `.anySeq` (`%`) tokens without consuming a character. -/
def likeEpsilon : List LikeToken → List Bool → List Bool
  | [], bs => bs
  | t :: ts, b :: b' :: bs =>
    let bNext := match t with
      | .anySeq => b || b'
      | .anyChar | .lit _ => b'
    b :: likeEpsilon ts (bNext :: bs)
  | _ :: _, bs => bs

/-- Advance the `LIKE` NFA state vector across one input character `c` (before ε-closure). -/
def likeStepAux (c : Char) : List LikeToken → List Bool → List Bool
  | [], _ => []
  | t :: ts, b :: b' :: bs =>
    let hit := match t with
      | .anySeq => b || b'
      | .anyChar => b
      | .lit d => b && (c == d)
    hit :: likeStepAux c ts (b' :: bs)
  | _ :: _, _ => []

/-- Advance the `LIKE` NFA state vector across one input character `c`, including ε-closure. -/
def likeStep (tokens : List LikeToken) (dp : List Bool) (c : Char) : List Bool :=
  likeEpsilon tokens (false :: likeStepAux c tokens dp)

/-- Match a character list against compiled `LIKE` tokens in `O(|str| * |tokens|)` time. -/
def matchLikeTokens (tokens : List LikeToken) (str : List Char) : Bool :=
  let init := likeEpsilon tokens (true :: List.replicate tokens.length false)
  let final := str.foldl (likeStep tokens) init
  final.getLast?.getD false

/-- Evaluate `s LIKE pat` with PostgreSQL's default escape character `'\\'`
(PostgreSQL manual §9.7.1, `C` collation). -/
def evalLike (s pat : String) : Except Unit (Option Bool) := do
  let tokens ← compileLikePattern (some '\\') pat.toList
  .ok (some (matchLikeTokens tokens s.toList))

/-- Evaluate `s LIKE pat ESCAPE escStr` (PostgreSQL manual §9.7.1, `C` collation).
An empty `escStr` disables escaping; a multi-character `escStr` raises
`invalid_escape_character` (`SQLSTATE 22019`). -/
def evalLikeEscape (s pat escStr : String) : Except Unit (Option Bool) := do
  let esc : Option Char ← match escStr.toList with
    | [] => .ok none
    | [c] => .ok (some c)
    | _ :: _ :: _ => .error ()
  let tokens ← compileLikePattern esc pat.toList
  .ok (some (matchLikeTokens tokens s.toList))

end Postgres

end Sqlemma
