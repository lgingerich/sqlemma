module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Filter rewrite rules

Computable rewrite rules for `Plan.filter` (`SPEC.md` §6.5, §8.1, §12): split,
merge, commutation, literal predicates, through `UNION ALL`, into an inner
join's condition and below one side of it, below `distinct` and below `project`.
Each rule checks static analyses (`errorFree`, `respectsKeys`) and returns the
strongest `Guarantee` it can certify (`SPEC.md` §6.5, §8.1). The ternary
partition is a law without a rule (`Laws/FilterPartition.lean`). Soundness
proofs live in `Laws/Filter.lean` and, for the rules that push a filter into or
below a join, below `distinct` or below `project`, `Laws/FilterPush.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Split a conjunctive filter `σ[a ∧ b](p)` into `σ[b](σ[a](p))`. Certifies
`.equiv` when `b` is statically error-free, `.refinesRemoveErr` when `b` is
statically terminating, and returns `none` otherwise (`filterSplit_sound`),
since rows rejected by `a` no longer evaluate `b`. -/
def filterSplit : Rule D
  | _, _, .filter p (.and a b) =>
    if b.errorFree then some (.filter (.filter p a) b, .equiv)
    else if b.terminates then some (.filter (.filter p a) b, .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Merge stacked filters `σ[b](σ[a](p))` into `σ[a ∧ b](p)` when the outer
predicate `b` is statically error-free. Certifies `.equiv` (`filterMerge_sound`).
Without error-freedom on `b`, merging could introduce an error on a row that `a`
originally filtered out. -/
def filterMerge : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then some (.filter p (.and a b), .equiv) else none
  | _, _, _ => none

/-! ## Commuting stacked filters -/

/-- Commute stacked filters `σ[b](σ[a](p))` into `σ[a](σ[b](p))` when `b`, the
predicate that moves inward and is then evaluated on every row of `p`, is
statically error-free. Certifies `.equiv` when `a` is statically error-free too,
`.refinesRemoveErr` when `a` is statically terminating, and returns `none`
otherwise (`filterComm_sound`): `a` is now evaluated only on the rows `b` keeps. -/
def filterComm : Rule D
  | _, _, .filter (.filter p a) b =>
    if b.errorFree then
      if a.errorFree then some (.filter (.filter p b) a, .equiv)
      else if a.terminates then some (.filter (.filter p b) a, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

mutual

/-- Whether an expression contains a `scalar` or `quant` subquery. -/
def Expr.hasSubquery {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ | _, .lit _ => false
  | _, .call _ es | _, .opaqueOp _ es => Exprs.hasSubquery es
  | _, .and a b | _, .or a b | _, .coalesce a b | _, .eq a b | _, .notDistinct a b =>
    a.hasSubquery || b.hasSubquery
  | _, .not a | _, .isNull a => a.hasSubquery
  | _, .ite c a b => c.hasSubquery || a.hasSubquery || b.hasSubquery
  | _, .scalar _ _ | _, .quant _ _ _ => true

/-- Whether any expression in a list contains a `scalar` or `quant` subquery. -/
def Exprs.hasSubquery {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => false
  | _, .cons e es => e.hasSubquery || es.hasSubquery

end

/-- Commute a subquery-free filter below a filter that contains a subquery:
`σ[b](σ[a](p)) → σ[a](σ[b](p))` when `a.hasSubquery`, `!b.hasSubquery`, and both
`a` and `b` are statically error-free. Certifies `.equiv`
(`filterCommSubquery_sound`). Runs before `decorrelate` so cheap predicates are
pushed below correlated subqueries before domain-based decorrelation introduces
a `letRel`. -/
def filterCommSubquery : Rule D
  | _, _, .filter (.filter p a) b =>
    if a.hasSubquery && !b.hasSubquery && a.errorFree && b.errorFree then
      some (.filter (.filter p b) a, .equiv)
    else none
  | _, _, _ => none

/-! ## Literal predicates -/

/-- Drop a filter whose predicate is the literal `TRUE`: `σ[TRUE](p) → p`.
Certifies `.equiv` (`filterTrue_sound`). -/
def filterTrue : Rule D
  | _, _, .filter p e => if e.boolLit? = some true then some (p, .equiv) else none
  | _, _, _ => none

/-- Replace a filter whose predicate is the literal `FALSE` or `NULL` by the empty
`values`: `σ[FALSE](p) → ∅`. Certifies `.equiv` when `p` is statically
error-free, `.refinesRemoveErr` when `p` is statically terminating, and returns
`none` otherwise (`filterFalse_sound`): `p` is no longer evaluated. -/
def filterFalse : Rule D
  | _, _, .filter p e =>
    if e.isRejectLit then
      if p.errorFree then some (.values .nil, .equiv)
      else if p.terminates then some (.values .nil, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-! ## Through `UNION ALL` -/

/-- Push a filter into both inputs of a `UNION ALL`:
`σ[e](l ∪ r) → σ[e](l) ∪ σ[e](r)` when `e` is statically error-free, both
branches are statically error-free, or both branches and `e` statically
terminate. Certifies `.equiv` (`filterPushUnion_sound`).
`UNION` without `ALL` is out of stage (`SPEC.md` §2) and does not match. -/
def filterPushUnion : Rule D
  | _, _, .filter (.setOp .union true l r) e =>
    if e.errorFree || (l.errorFree && r.errorFree) ||
       (l.terminates && r.terminates && e.terminates) then
      some (.setOp .union true (.filter l e) (.filter r e), .equiv)
    else none
  | _, _, _ => none

/-! ## Into and through an inner join -/

/-- Move a filter into an inner join's condition: `σ[e](l ⋈[c] r) → l ⋈[c ∧ e] r`
when `e` is statically error-free. Certifies `.equiv` (`filterIntoJoin_sound`).
Without error-freedom it is not a law: `e` would be evaluated on the pairs `c`
rejects. -/
def filterIntoJoin : Rule D
  | _, _, .filter (.join .inner l r c) e =>
    if e.errorFree then some (.join .inner l r (.and c e), .equiv) else none
  | _, _, _ => none

/-- Push a filter that reads only the left input below an inner join:
`σ[e](l ⋈[c] r) → σ[e'](l) ⋈[c] r`, where `e'` is `e` over the left schema,
when `e'` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e'` statically deterministic, and `.refinesRemoveErr`
otherwise (`filterPushJoinLeft_sound`): `c` is now evaluated only on the pairs
whose left row `e'` keeps. -/
def filterPushJoinLeft : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree then
        if c.errorFree && e'.deterministic then
          some (.join .inner (.filter l e') r c, .equiv)
        else if c.terminates then
          some (.join .inner (.filter l e') r c, .refinesRemoveErr)
        else none
      else none
    | none => none
  | _, _, _ => none

/-- Push a filter that reads only the right input below an inner join:
`σ[e](l ⋈[c] r) → l ⋈[c] σ[e'](r)`, where `e'` is `e` over the right schema,
when `e'` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e'` statically deterministic, `.refinesRemoveErr` when `c`
is statically terminating, and returns `none` otherwise (`filterPushJoinRight_sound`). -/
def filterPushJoinRight : Rule D
  | _, _, .filter (.join .inner (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropLeft (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree then
        if c.errorFree && e'.deterministic then
          some (.join .inner l (.filter r e') c, .equiv)
        else if c.terminates then
          some (.join .inner l (.filter r e') c, .refinesRemoveErr)
        else none
      else none
    | none => none
  | _, _, _ => none

/-- Pull a filter out of the left input of an inner join:
`σ[e](l) ⋈[c] r → σ[e'](l ⋈[c] r)` where `e'` lifts `e` to `l ++ r`, when `e`
is statically error-free and deterministic and `c` is statically error-free.
Certifies `.equiv` (`filterPullJoinLeft_sound`). -/
def filterPullJoinLeft : Rule D
  | _, _, .join .inner (a := a) (b := b) (.filter l e) r c =>
    if e.errorFree && e.deterministic && c.errorFree then
      some (.filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inl (a := a) (b := b)))), .equiv)
    else none
  | _, _, _ => none

/-- Pull a filter out of the right input of an inner join:
`l ⋈[c] σ[e](r) → σ[e'](l ⋈[c] r)` where `e'` lifts `e` to `l ++ r`, when `e`
is statically error-free and deterministic and `c` is statically error-free.
Certifies `.equiv` (`filterPullJoinRight_sound`). -/
def filterPullJoinRight : Rule D
  | _, _, .join .inner (a := a) (b := b) l (.filter r e) c =>
    if e.errorFree && e.deterministic && c.errorFree then
      some (.filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inr (a := a) (b := b)))), .equiv)
    else none
  | _, _, _ => none

/-- Push a filter that reads only the left input below a `LEFT OUTER JOIN`:
`σ[e](l ⟕[c] r) → σ[e'](l) ⟕[c] r`, where `e'` is `e` over the left schema,
when `e'` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e'` statically deterministic, and `.refinesRemoveErr`
otherwise (`filterPushLeftJoinLeft_sound`). -/
def filterPushLeftJoinLeft : Rule D
  | _, _, .filter (.join .left (a := a) (b := b) l r c) e =>
    match e.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | some e' =>
      if e'.errorFree then
        if c.errorFree && e'.deterministic then
          some (.join .left (.filter l e') r c, .equiv)
        else if c.terminates then
          some (.join .left (.filter l e') r c, .refinesRemoveErr)
        else none
      else none
    | none => none
  | _, _, _ => none

/-- Push a filter below a semi-join or anti-join on its left input:
`σ[e](l ⋉[c] r) → σ[e](l) ⋉[c] r` and `σ[e](l ▷[c] r) → σ[e](l) ▷[c] r`,
when `e` is statically error-free. Certifies `.equiv` when `c` is statically
error-free too and `e` statically deterministic, `.refinesRemoveErr` when `c`
is statically terminating, and returns `none` otherwise (`filterPushSemiAntiLeft_sound`). -/
def filterPushSemiAntiLeft : Rule D
  | _, _, .filter (.join .semi l r c) e =>
    if e.errorFree then
      if c.errorFree && e.deterministic then
        some (.join .semi (.filter l e) r c, .equiv)
      else if c.terminates then
        some (.join .semi (.filter l e) r c, .refinesRemoveErr)
      else none
    else none
  | _, _, .filter (.join .anti l r c) e =>
    if e.errorFree then
      if c.errorFree && e.deterministic then
        some (.join .anti (.filter l e) r c, .equiv)
      else if c.terminates then
        some (.join .anti (.filter l e) r c, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-! ## Below `distinct` and `project` -/

/-- Push a filter below `distinct`: `σ[e](δ(p)) → δ(σ[e](p))`. Certifies
`.equiv` when `e` statically respects keys and Boolean grouping keys are
injective (so `e` has the same truth value on every row of a key class), and
`.refines` otherwise (`filterPushDistinct_sound`). -/
def filterPushDistinct : Rule D
  | _, _, .filter (.distinct p) e =>
    some (.distinct (.filter p e), if e.respectsKeys && D.keyIsId D.boolTy then .equiv else .refines)
  | _, _, _ => none

/-- Push a filter below a `project`: `σ[e](π[es](p)) → π[es](σ[e[es]](p))`, where
`e[es]` reads each projected column as its expression (`Sub.ofExprs`). Certifies
`.equiv` when `es` is statically error-free, and `.refinesRemoveErr` otherwise
(`filterPushProject_sound`): `es` is no longer evaluated on the rows the filter
rejects. Fires only when `es` is statically deterministic, since the rewrite
copies it into the predicate. -/
def filterPushProject : Rule D
  | _, _, .filter (.project p es) e =>
    if es.deterministic then
      some (.project (.filter p (e.subst (Sub.ofExprs es))) es,
        if es.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- Simplify `v IS NULL → FALSE` and `v IS NOT NULL → TRUE` inside top-level
Boolean connectives when `nn v = true`. Returns `some e'` if at least one
occurrence was eliminated, or `none` if unchanged. -/
def Expr.elimIsNullVar {Γ : Ctx D}
    (nn : {t : D.Ty} → Var Γ t → Bool) :
    {t' : D.Ty} → Expr D Γ t' → Option (Expr D Γ t')
  | _, .isNull (.var v) =>
    if nn v then some (.lit (ofTruth (some false))) else none
  | _, .not e =>
    match e with
    | .isNull (.var v) =>
      if nn v then some (.lit (ofTruth (some true))) else none
    | _ => (e.elimIsNullVar nn).map .not
  | _, .and a b =>
    match a.elimIsNullVar nn, b.elimIsNullVar nn with
    | some a', some b' => some (.and a' b')
    | some a', none => some (.and a' b)
    | none, some b' => some (.and a b')
    | none, none => none
  | _, .or a b =>
    match a.elimIsNullVar nn, b.elimIsNullVar nn with
    | some a', some b' => some (.or a' b')
    | some a', none => some (.or a' b)
    | none, some b' => some (.or a b')
    | none, none => none
  | _, _ => none

/-- Check whether a head-row variable is guaranteed non-`NULL` by `p.notNullWith C`. -/
def Plan.headVarNotNull {Γ : Ctx D} {s : Schema D} (C : List (Constraint D))
    (p : Plan D Γ s) : {t : D.Ty} → Var (.row s :: Γ) t → Bool
  | _, .here c => p.notNullWith C c
  | _, .there _ => false

/-- Eliminate `col IS NULL` / `col IS NOT NULL` checks in a filter predicate
when `p.notNullWith C` guarantees `col` is never `NULL` on any row of `p`.
Certifies `.equiv` (`filterIsNullNotNull_sound`). -/
def filterIsNullNotNull (C : List (Constraint D)) : Rule D
  | _, _, .filter p e =>
    (e.elimIsNullVar (p.headVarNotNull C)).map fun e' => (.filter p e', .equiv)
  | _, _, _ => none

/-! ## Transitive equality elimination and canonicalization -/

/-- Collect all error-free, deterministic equality pairs `(a, b)` at type `t`
enforced by stacked `.filter` nodes on `p`. -/
def Plan.filterEqEdges {Γ : Ctx D} {s : Schema D} (t : D.Ty) :
    Plan D Γ s → List (Expr D (.row s :: Γ) t × Expr D (.row s :: Γ) t)
  | .filter p' (.eq (t := t') a b) =>
    let rest := p'.filterEqEdges t
    if h : t' = t then
      if a.errorFree && a.deterministic && b.errorFree && b.deterministic then
        (h ▸ a, h ▸ b) :: rest
      else rest
    else rest
  | .filter p' _ => p'.filterEqEdges t
  | _ => []

/-- One undirected graph-expansion step along `edges` from `frontier`, appending
newly discovered endpoints onto `init`. -/
def eqStepFrom {α : Type} [DecidableEq α] (edges : List (α × α)) (frontier init : List α) :
    List α :=
  edges.foldl (fun acc (a, b) =>
    let acc := if frontier.contains a && !acc.contains b then b :: acc else acc
    if frontier.contains b && !acc.contains a then a :: acc else acc) init

/-- Iterate `eqStepFrom` up to `fuel` times, stopping early at a fixpoint. -/
def eqReachGo {α : Type} [DecidableEq α] (edges : List (α × α)) : Nat → List α → List α
  | 0, vis => vis
  | n + 1, vis =>
    let next := eqStepFrom edges vis vis
    if next.length == vis.length then vis else eqReachGo edges n next

/-- All elements reachable from `src` via a non-empty undirected path in `edges`. -/
def eqReachable {α : Type} [DecidableEq α] (edges : List (α × α)) (src : α) : List α :=
  eqReachGo edges edges.length (eqStepFrom edges [src] [])

/-- Pick the expression in `zs` with the smallest `sortKey` strictly smaller
than `cur.sortKey`, or `none` if no element in `zs` is strictly smaller. -/
def pickMinSmallerExpr {Γ : Ctx D} {t : D.Ty} (cur : Expr D Γ t) :
    List (Expr D Γ t) → Option (Expr D Γ t)
  | [] => none
  | z :: zs =>
    let bestRest := pickMinSmallerExpr cur zs
    if listNatLt z.sortKey cur.sortKey then
      match bestRest with
      | none => some z
      | some w => if listNatLt z.sortKey w.sortKey then some z else some w
    else bestRest

/-- Drop an equality filter `σ[x = y](p)` when `D.eqIsKeyEq t = true`, `x` and
`y` are error-free and deterministic, and `x = y` is already implied by a
non-empty chain of stacked equality filters on `p` (so both `x` and `y` are
guaranteed non-`NULL` and key-equal on every row of `p`). Certifies `.equiv`
(`filterRedundantEq_sound`). -/
def filterRedundantEq : Rule D
  | _, _, .filter p (.eq (t := t) x y) =>
    if D.eqIsKeyEq t && x.errorFree && x.deterministic && y.errorFree && y.deterministic then
      if (eqReachable (p.filterEqEdges t) x).contains y then
        some (p, .equiv)
      else none
    else none
  | _, _, _ => none

/-- Canonically rewrite an equality filter `σ[x = y](p)` by replacing `x` (or
`y`) with a strictly smaller (`Expr.sortKey`) equivalent expression implied by
stacked equality filters on `p`, converging any spanning tree of an equality
equivalence class to its unique minimum-rooted star. Certifies `.equiv`
(`filterEqRewrite_sound`). -/
def filterEqRewrite : Rule D
  | _, _, .filter p (.eq (t := t) x y) =>
    if D.eqIsKeyEq t && x.errorFree && x.deterministic && y.errorFree && y.deterministic then
      let edges := p.filterEqEdges t
      match pickMinSmallerExpr x (eqReachable edges x) with
      | some z => some (.filter p (.eq z y), .equiv)
      | none =>
        match pickMinSmallerExpr y (eqReachable edges y) with
        | some z => some (.filter p (.eq x z), .equiv)
        | none => none
    else none
  | _, _, _ => none

end Sqlemma
