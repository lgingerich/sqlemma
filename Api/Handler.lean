import Api.Protocol
import Sqlemma.Analyses.Static
import Sqlemma.Core.Exec

/-!
# Public API request handler

Pure, total, dialect-polymorphic request handler for `sqlemma-api`
(`SPEC.md` §11, §12 M7.2, M8.2). `handle` dispatches all 8 protocol endpoints
(`hello`, `catalog`, `normalize`, `checkEquiv`, `applyAt`, `verifyTrace`,
`expand`, `exec`), and `handleLine` decodes a JSON line, runs `handle`, and
encodes the compressed JSON response.
-/

namespace Sqlemma.Api

/-- Handle one decoded API request for dialect `D`. -/
def handle {D : Dialect} (C : DialectCodec D) : Request D → Response D
  | .hello =>
    .hello apiVersion C.name (catalog (D := D) []).length
  | .catalog =>
    let items := (catalog (D := D) []).map fun e =>
      { name := e.name, group := e.group : CatalogItem }
    .catalog items
  | .normalize cs ⟨s, p⟩ level fuel =>
    let (p', trace) := normalize cs level fuel p
    let g := trace.foldl (fun acc t => acc.weaker t.guarantee) .equiv
    let analyses : PlanAnalyses := {
      errorFree := p'.errorFree
      deterministic := p'.deterministic
    }
    .normalized ⟨s, p'⟩ g trace analyses
  | .checkEquiv cs ⟨sA, pA⟩ ⟨sB, pB⟩ fuel =>
    have : DecidableEq D.Ty := D.tyDecEq
    if h : sA = sB then
      let pB' : Plan D [] sA := h ▸ pB
      let (normA, traceA) := normalize cs .equiv fuel pA
      let (normB, traceB) := normalize cs .equiv fuel pB'
      let res : EquivResult := if normA == normB then .equal else .unknown
      .equiv res traceA traceB
    else
      .error s!"plan schemas do not match: {encodeSchema C sA} vs {encodeSchema C sB}"
  | .applyAt cs ⟨s, p⟩ path ruleName =>
    match catalogLookup cs ruleName with
    | none => .error s!"unknown rule `{ruleName}`"
    | some entry =>
      match applyAt path entry.rule p with
      | .applied q g => .applied ⟨s, q⟩ g
      | .noMatch => .appliedNoMatch
      | .badPath => .appliedBadPath
  | .verifyTrace cs ⟨sB, before⟩ ⟨sA, after⟩ trace =>
    have : DecidableEq D.Ty := D.tyDecEq
    if h : sA = sB then
      let after' : Plan D [] sB := h ▸ after
      .verified (verifyTrace cs trace before after')
    else
      .error s!"plan schemas do not match: {encodeSchema C sB} vs {encodeSchema C sA}"
  | .expand cs ⟨_, p⟩ path groups =>
    .expanded (expandAt cs groups path p)
  | .exec tables ⟨_, p⟩ =>
    let ef := p.errorFree
    match exec C.defaultEnv (dbOfTables tables) .nil p with
    | .ok rows => .execOk rows ef
    | .error err => .execErr err ef

/-- Handle one JSON-lines request string and return the compressed JSON response line. -/
def handleLine {D : Dialect} (C : DialectCodec D) (line : String) : String :=
  let resp := match parseRequest C line with
    | .ok req => handle C req
    | .error msg => .error s!"malformed request: {msg}"
  (resp.toJson C).compress

end Sqlemma.Api
