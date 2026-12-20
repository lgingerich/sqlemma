module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Rewrite rules for `Plan.letRel`

Computable rewrite rules for non-recursive relation bindings (`Plan.letRel`,
`SPEC.md` §12 M6.1). Soundness proofs live in `Laws/LetRel.lean`.

* `letRelId`: `letRel b (relRef .here) → b` (`.equiv`).
* `letRelUnused`: `letRel b body → body'` when `body.strengthen = some body'`
  (`.equiv` if `b.errorFree`, else `.refinesRemoveErr`).
* `letRelInline`: `letRel b body → body.substRel (RelSub.single b)` when
  `b.deterministic` and `body.countRel .here ≤ 1` (`.equiv` if `b.errorFree`,
  else `.refinesRemoveErr`). The single-use guard avoids duplicating a CTE plan
  when it is referenced more than once; the underlying semantic law holds for any
  use count.
* `letRelAssoc`: `letRel (letRel b₁ b₂) body → letRel b₁ (letRel b₂ body')`
  (`.equiv`).
* `filterPushLetRel`: `filter (letRel b body) e → letRel b (filter body e')`
  (`.equiv`).
* `projectPushLetRel`: `project (letRel b body) es → letRel b (project body es')`
  (`.equiv`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether two relation variables in the same context refer to the same frame.
Stated across schemas, as `Col.sameAs` is, so it needs no schema equality. -/
def RelVar.sameAs {Γ : Ctx D} : {a b : Schema D} → RelVar Γ a → RelVar Γ b → Bool
  | _, _, .here, .here => true
  | _, _, .there x, .there y => x.sameAs y
  | _, _, _, _ => false

mutual

/-- Count syntactic occurrences of relation variable `x` in an expression. -/
def Expr.countRel {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) : {t : D.Ty} → Expr D Γ t → Nat
  | _, .var _ => 0
  | _, .lit _ => 0
  | _, .call _ es => es.countRel x
  | _, .and e₁ e₂ => e₁.countRel x + e₂.countRel x
  | _, .or e₁ e₂ => e₁.countRel x + e₂.countRel x
  | _, .not e => e.countRel x
  | _, .ite c e₁ e₂ => c.countRel x + e₁.countRel x + e₂.countRel x
  | _, .coalesce e₁ e₂ => e₁.countRel x + e₂.countRel x
  | _, .isNull e => e.countRel x
  | _, .eq e₁ e₂ => e₁.countRel x + e₂.countRel x
  | _, .notDistinct e₁ e₂ => e₁.countRel x + e₂.countRel x
  | _, .scalar _ q => q.countRel x
  | _, .quant _ q e => q.countRel x + e.countRel (.there x)
  | _, .opaqueOp _ es => es.countRel x

/-- Count syntactic occurrences of relation variable `x` in an expression list. -/
def Exprs.countRel {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) :
    {ts : Schema D} → Exprs D Γ ts → Nat
  | _, .nil => 0
  | _, .cons e es => e.countRel x + es.countRel x

/-- Count syntactic occurrences of relation variable `x` in a plan. -/
def Plan.countRel {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) :
    {s : Schema D} → Plan D Γ s → Nat
  | _, .scan _ => 0
  | _, .values rs => rs.countRel x
  | _, .filter p e => p.countRel x + e.countRel (.there x)
  | _, .project p es => p.countRel x + es.countRel (.there x)
  | _, .distinct p => p.countRel x
  | _, .join _ l r c => l.countRel x + r.countRel x + c.countRel (.there x)
  | _, .setOp _ _ l r => l.countRel x + r.countRel x
  | _, .limit p _ _ _ => p.countRel x
  | _, .aggregate p _ _ => p.countRel x
  | _, .window p _ => p.countRel x
  | _, .depJoin _ l r c => l.countRel x + r.countRel (.there x) + c.countRel (.there x)
  | _, .letRel b body => b.countRel x + body.countRel (.there x)
  | _, .letRec _ base step body =>
    base.countRel x + step.countRel (.there x) + body.countRel (.there x)
  | _, .relRef v => if v.sameAs x then 1 else 0
  | _, .opaquePlan _ ps => ps.countRel x

/-- Count syntactic occurrences of relation variable `x` in a plan list. -/
def Plans.countRel {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) :
    {ss : List (Schema D)} → Plans D Γ ss → Nat
  | _, .nil => 0
  | _, .cons p ps => p.countRel x + ps.countRel x

/-- Count syntactic occurrences of relation variable `x` in `VALUES` rows. -/
def Rows.countRel {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) :
    {s : Schema D} → Rows D Γ s → Nat
  | _, .nil => 0
  | _, .cons es rs => es.countRel x + rs.countRel x

end

/-- Eliminate a trivial binding `letRel b (relRef .here) → b`. Certifies
`.equiv` (`letRelId_sound`). -/
def letRelId : Rule D
  | _, _, .letRel b (.relRef .here) => some (b, .equiv)
  | _, _, _ => none

/-- Eliminate a dead binding `letRel b body → body'` when `body` does not mention
the bound relation (`body.strengthen = some body'`). Certifies `.equiv` when `b`
is statically error-free, and `.refinesRemoveErr` otherwise
(`letRelUnused_sound`). -/
def letRelUnused : Rule D
  | _, _, .letRel b body =>
    match body.strengthen with
    | some body' =>
      if b.errorFree then some (body', .equiv)
      else if b.terminates then some (body', .refinesRemoveErr)
      else none
    | none => none
  | _, _, _ => none

/-- Whether a plan is a small leaf or simple single-projection wrapper that can be
inlined into multiple CTE references without risking exponential AST blowup.
Capped at 4 rows and 32 AST nodes for `values` and 32 expression nodes for
`project` over a `scan`/`relRef`. -/
def Plan.isSmall {Γ : Ctx D} {s : Schema D} : Plan D Γ s → Bool
  | .scan _ | .relRef _ => true
  | .values rs => rs.length ≤ 4 && rs.nodeSize ≤ 32
  | .project (.scan _) es | .project (.relRef _) es => es.nodeSize ≤ 32
  | _ => false

/-- Whether `p` is guaranteed to evaluate relation variable `x` unconditionally
(in a strict position, never guarded by a subquery or recursive step). When
`body.usesRelStrictly .here = true`, an error in a deterministic bound plan `b`
still propagates after inlining `b` into `body`, so `letRelInline` certifies
`.equiv` even without `b.errorFree`. -/
def Plan.usesRelStrictly {Γ : Ctx D} {a : Schema D} (x : RelVar Γ a) :
    {s : Schema D} → Plan D Γ s → Bool
  | _, .relRef v => v.sameAs x
  | _, .filter p _ | _, .project p _ | _, .distinct p | _, .limit p _ _ _
  | _, .aggregate p _ _ | _, .window p _ => p.usesRelStrictly x
  | _, .join _ l r _ | _, .setOp _ _ l r =>
    (l.usesRelStrictly x && r.terminates) || (r.usesRelStrictly x && l.terminates)
  | _, .depJoin _ l _ _ => l.usesRelStrictly x
  | _, .letRel b body => b.usesRelStrictly x || (b.terminates && body.usesRelStrictly (.there x))
  | _, .scan _ | _, .values _ | _, .letRec _ _ _ _ | _, .opaquePlan _ _ => false

/-- Inline a deterministic `letRel` binding `letRel b body → body[b/0]`.
Guarded by `body.countRel .here ≤ 1 || b.isSmall` to avoid duplicating complex
CTE plans while still inlining trivial pass-through CTEs. Certifies `.equiv`
when `b` is statically error-free or `body` evaluates `.here` strictly, and
`.refinesRemoveErr` otherwise (`letRelInline_sound`). -/
def letRelInline : Rule D
  | _, _, .letRel b body =>
    if b.deterministic && (body.countRel .here ≤ 1 || b.isSmall) then
      let g := if b.errorFree || body.usesRelStrictly .here then .equiv else .refinesRemoveErr
      some (body.substRel (RelSub.single b), g)
    else none
  | _, _, _ => none

/-- Flatten a nested binding `letRel (letRel b₁ b₂) body` into
`letRel b₁ (letRel b₂ body')`. Certifies `.equiv` (`letRelAssoc_sound`). -/
def letRelAssoc : Rule D
  | Γ, _, .letRel (.letRel (a := a₁) b₁ b₂) body =>
    some (.letRel b₁ (.letRel b₂ (body.rename ((Ren.weaken Γ (.rel a₁)).lift _))), .equiv)
  | _, _, _ => none

/-- Push a filter inside a `letRel` body:
`filter (letRel b body) e → letRel b (filter body e')`. Certifies `.equiv`
(`filterPushLetRel_sound`). -/
def filterPushLetRel : Rule D
  | Γ, _, .filter (.letRel (a := a) b body) e =>
    some (.letRel b (.filter body (e.rename ((Ren.weaken Γ (.rel a)).lift _))), .equiv)
  | _, _, _ => none

/-- Push a projection inside a `letRel` body:
`project (letRel b body) es → letRel b (project body es')`. Certifies `.equiv`
(`projectPushLetRel_sound`). -/
def projectPushLetRel : Rule D
  | Γ, _, .project (.letRel (a := a) b body) es =>
    some (.letRel b (.project body (es.rename ((Ren.weaken Γ (.rel a)).lift _))), .equiv)
  | _, _, _ => none

end Sqlemma
