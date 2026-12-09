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

/-- Compile a `LIKE` pattern into `(tokens, hasTrailingEscape)` under escape character `esc`
(PostgreSQL manual §9.7.1, `like_match.c`). A trailing escape character is recorded rather
than raising immediately, because PostgreSQL raises `invalid_escape_sequence` (`SQLSTATE
22025`) only when the matcher reaches the trailing escape with input characters remaining. -/
def compileLikePattern (esc : Option Char) : List Char → List LikeToken × Bool
  | [] => ([], false)
  | c :: rest =>
    match esc with
    | some e =>
      if c == e then
        match rest with
        | [] => ([], true)
        | d :: rest' =>
          let (tail, hasTrail) := compileLikePattern esc rest'
          (.lit d :: tail, hasTrail)
      else if c == '%' then
        let (tail, hasTrail) := compileLikePattern esc rest
        (.anySeq :: tail, hasTrail)
      else if c == '_' then
        let (tail, hasTrail) := compileLikePattern esc rest
        (.anyChar :: tail, hasTrail)
      else
        let (tail, hasTrail) := compileLikePattern esc rest
        (.lit c :: tail, hasTrail)
    | none =>
      if c == '%' then
        let (tail, hasTrail) := compileLikePattern esc rest
        (.anySeq :: tail, hasTrail)
      else if c == '_' then
        let (tail, hasTrail) := compileLikePattern esc rest
        (.anyChar :: tail, hasTrail)
      else
        let (tail, hasTrail) := compileLikePattern esc rest
        (.lit c :: tail, hasTrail)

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

/-- Match against a pattern ending in an unescaped escape character: raises `.error ()`
(`SQLSTATE 22025`) if the prefix before the trailing escape matches while characters remain
in `str`, else returns `.ok false` (matching PostgreSQL `like_match.c`). -/
def matchLikeTrailingEscape (tokens : List LikeToken) (str : List Char) : Except Unit Bool :=
  let init := likeEpsilon tokens (true :: List.replicate tokens.length false)
  let rec go (dp : List Bool) : List Char → Except Unit Bool
    | [] => .ok false
    | c :: rest =>
      if dp.getLast?.getD false then .error ()
      else go (likeStep tokens dp c) rest
  go init str

/-- Evaluate `s LIKE pat` with PostgreSQL's default escape character `'\\'`
(PostgreSQL manual §9.7.1, `C` collation). -/
def evalLike (s pat : String) : Except Unit (Option Bool) :=
  let (tokens, hasTrail) := compileLikePattern (some '\\') pat.toList
  if hasTrail then do
    let b ← matchLikeTrailingEscape tokens s.toList
    .ok (some b)
  else
    .ok (some (matchLikeTokens tokens s.toList))

/-- Evaluate `s LIKE pat ESCAPE escStr` (PostgreSQL manual §9.7.1, `C` collation).
An empty `escStr` disables escaping; a multi-character `escStr` raises
`invalid_escape_character` (`SQLSTATE 22019`). -/
def evalLikeEscape (s pat escStr : String) : Except Unit (Option Bool) := do
  let esc : Option Char ← match escStr.toList with
    | [] => .ok none
    | [c] => .ok (some c)
    | _ :: _ :: _ => .error ()
  let (tokens, hasTrail) := compileLikePattern esc pat.toList
  if hasTrail then
    let b ← matchLikeTrailingEscape tokens s.toList
    .ok (some b)
  else
    .ok (some (matchLikeTokens tokens s.toList))

end Postgres

end Sqlemma
