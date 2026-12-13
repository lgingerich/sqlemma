import Api.Protocol
import Sqlemma.Analyses.Static

/-!
# Public API request handler

Pure, total request handler for `sqlemma-api` (`SPEC.md` §11, §12 M7.2).
`handle` dispatches all 7 protocol endpoints (`hello`, `catalog`, `normalize`,
`checkEquiv`, `applyAt`, `verifyTrace`, `expand`), and `handleLine` decodes a
JSON line, runs `handle`, and encodes the compressed JSON response.
-/

namespace Sqlemma.Api

/-- Handle one decoded API request. -/
def handle : Request → Response
  | .hello =>
    .hello apiVersion "postgres" (catalog (D := Postgres) []).length
  | .catalog =>
    let items := (catalog (D := Postgres) []).map fun e =>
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
    if h : sA = sB then
      let pB' : Plan Postgres [] sA := h ▸ pB
      let (normA, traceA) := normalize cs .equiv fuel pA
      let (normB, traceB) := normalize cs .equiv fuel pB'
      let res : EquivResult := if normA == normB then .equal else .unknown
      .equiv res traceA traceB
    else
      .error s!"plan schemas do not match: {encodeSchema sA} vs {encodeSchema sB}"
  | .applyAt cs ⟨s, p⟩ path ruleName =>
    match catalogLookup cs ruleName with
    | none => .error s!"unknown rule `{ruleName}`"
    | some entry =>
      match applyAt path entry.rule p with
      | .applied q g => .applied ⟨s, q⟩ g
      | .noMatch => .appliedNoMatch
      | .badPath => .appliedBadPath
  | .verifyTrace cs ⟨sB, before⟩ ⟨sA, after⟩ trace =>
    if h : sA = sB then
      let after' : Plan Postgres [] sB := h ▸ after
      .verified (verifyTrace cs trace before after')
    else
      .error s!"plan schemas do not match: {encodeSchema sB} vs {encodeSchema sA}"
  | .expand cs ⟨_, p⟩ path groups =>
    .expanded (expandAt cs groups path p)

/-- Handle one JSON-lines request string and return the compressed JSON response line. -/
def handleLine (line : String) : String :=
  let resp := match parseRequest line with
    | .ok req => handle req
    | .error msg => .error s!"malformed request: {msg}"
  resp.toJson.compress

end Sqlemma.Api
