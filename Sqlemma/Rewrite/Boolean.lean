module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Eq
public import Sqlemma.Rewrite.Rule

/-!
# Boolean, `CASE` and `COALESCE` rewrite rules

Computable expression rules for the Boolean connectives, `ite`, `coalesce` and
`isNull` (`SPEC.md` §6.5, §8.1, §12 step 6). Each is an `ExprRule` returning the
rewritten expression with the strongest `Guarantee` it can certify, lifted to
plans by `Plan.rewriteExpr`; the soundness proofs live in `Laws/Boolean.lean`.

Literals are recognised by `Expr.boolLit?` and `Expr.isNullLit`
(`Rewrite/Rule.lean`). Syntactic-equality rules (`andSelf`, `orSelf`, `iteSelf`,
`coalesceSelf`) use `DecidableEq` from `Core/Eq.lean` (M4.1).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Commutativity and associativity -/

/-- `a AND b → b AND a`. Certifies `.equiv` (`andComm_sound`). -/
def andComm : ExprRule D
  | _, _, .and a b => some (.and b a, .equiv)
  | _, _, _ => none

/-- `a OR b → b OR a`. Certifies `.equiv` (`orComm_sound`). -/
def orComm : ExprRule D
  | _, _, .or a b => some (.or b a, .equiv)
  | _, _, _ => none

/-- `(a AND b) AND c → a AND (b AND c)`. Certifies `.equiv` (`andAssoc_sound`). -/
def andAssoc : ExprRule D
  | _, _, .and (.and a b) c => some (.and a (.and b c), .equiv)
  | _, _, _ => none

/-- `(a OR b) OR c → a OR (b OR c)`. Certifies `.equiv` (`orAssoc_sound`). -/
def orAssoc : ExprRule D
  | _, _, .or (.or a b) c => some (.or a (.or b c), .equiv)
  | _, _, _ => none

/-- `a AND (b AND c) → b AND (a AND c)`. Together with `andComm` and `andAssoc`,
generates all permutations of a right-associated conjunction chain. Certifies
`.equiv` (`andSwap_sound`). -/
def andSwap : ExprRule D
  | _, _, .and a (.and b c) => some (.and b (.and a c), .equiv)
  | _, _, _ => none

/-- `a OR (b OR c) → b OR (a OR c)`. Together with `orComm` and `orAssoc`,
generates all permutations of a right-associated disjunction chain. Certifies
`.equiv` (`orSwap_sound`). -/
def orSwap : ExprRule D
  | _, _, .or a (.or b c) => some (.or b (.or a c), .equiv)
  | _, _, _ => none

/-- `a = b → b = a` when `=` coincides with grouping-key equality at the operand
type (`D.eqIsKeyEq t = true`). Certifies `.equiv` (`eqComm_sound`). -/
def eqComm : ExprRule D
  | _, _, .eq (t := t) a b =>
    if D.eqIsKeyEq t then some (.eq b a, .equiv) else none
  | _, _, _ => none

/-- `a IS NOT DISTINCT FROM b → b IS NOT DISTINCT FROM a`. Unconditionally
certifies `.equiv` (`notDistinctComm_sound`). -/
def notDistinctComm : ExprRule D
  | _, _, .notDistinct a b => some (.notDistinct b a, .equiv)
  | _, _, _ => none

/-! ## Negation -/

/-- De Morgan, pushing `NOT` inward: `NOT (a AND b) → NOT a OR NOT b`.
Certifies `.equiv` (`notAnd_sound`). -/
def notAnd : ExprRule D
  | _, _, .not (.and a b) => some (.or (.not a) (.not b), .equiv)
  | _, _, _ => none

/-- De Morgan, pushing `NOT` inward: `NOT (a OR b) → NOT a AND NOT b`.
Certifies `.equiv` (`notOr_sound`). -/
def notOr : ExprRule D
  | _, _, .not (.or a b) => some (.and (.not a) (.not b), .equiv)
  | _, _, _ => none

/-- `NOT NOT a → a`. Certifies `.equiv` (`notNot_sound`). -/
def notNot : ExprRule D
  | _, _, .not (.not a) => some (a, .equiv)
  | _, _, _ => none

/-! ## Units and zeros -/

/-- Drop a `TRUE` operand of `AND`, on either side. Certifies `.equiv`
(`andTrue_sound`). -/
def andTrue : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some true then some (a, .equiv)
    else if a.boolLit? = some true then some (b, .equiv)
    else none
  | _, _, _ => none

/-- Drop a `FALSE` operand of `OR`, on either side. Certifies `.equiv`
(`orFalse_sound`). -/
def orFalse : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some false then some (a, .equiv)
    else if a.boolLit? = some false then some (b, .equiv)
    else none
  | _, _, _ => none

/-- `a AND FALSE → FALSE`, on either side. Certifies `.equiv` when the dropped
operand is statically error-free, and `.refinesRemoveErr` otherwise
(`andFalse_sound`). -/
def andFalse : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some false then
      some (b, if a.errorFree then .equiv else .refinesRemoveErr)
    else if a.boolLit? = some false then
      some (a, if b.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-- `a OR TRUE → TRUE`, on either side. Certifies `.equiv` when the dropped
operand is statically error-free, and `.refinesRemoveErr` otherwise
(`orTrue_sound`). -/
def orTrue : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some true then
      some (b, if a.errorFree then .equiv else .refinesRemoveErr)
    else if a.boolLit? = some true then
      some (a, if b.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-! ## `CASE`, `COALESCE` and `IS NULL` -/

/-- `CASE WHEN v THEN a ELSE b END → a` if the literal `v` is `TRUE`, and `→ b` if
it is `FALSE` or `NULL`. Certifies `.equiv` (`iteLit_sound`). -/
def iteLit : ExprRule D
  | _, _, .ite (.lit v) a b => some (if truthOf v = some true then a else b, .equiv)
  | _, _, _ => none

/-- `COALESCE(NULL, b) → b` and `COALESCE(a, NULL) → a`. Certifies `.equiv`
(`coalesceNull_sound`). -/
def coalesceNull : ExprRule D
  | _, _, .coalesce a b =>
    if a.isNullLit then some (b, .equiv)
    else if b.isNullLit then some (a, .equiv)
    else none
  | _, _, _ => none

/-- `COALESCE(COALESCE(a, b), c) → COALESCE(a, COALESCE(b, c))`. Certifies
`.equiv` (`coalesceAssoc_sound`). -/
def coalesceAssoc : ExprRule D
  | _, _, .coalesce (.coalesce a b) c => some (.coalesce a (.coalesce b c), .equiv)
  | _, _, _ => none

/-- `COALESCE(a, b) → a` when `a` is statically never `NULL`. Certifies `.equiv`
(`coalesceNotNull_sound`), with no error condition: `b` is then never evaluated.

The ceiling is `Expr.notNull` with no variable known to be non-`NULL`, so a
column is never seen to be non-`NULL` here. The upgrade path is a plan-level
rule that passes the input's `Plan.notNullCols` for the current row. -/
def coalesceNotNull : ExprRule D
  | _, _, .coalesce a _ => if a.notNull (fun _ => false) then some (a, .equiv) else none
  | _, _, _ => none

/-- `a IS NULL → FALSE` when `a` is statically never `NULL`. Certifies `.equiv`
when `a` is statically error-free, and `.refinesRemoveErr` otherwise
(`isNullNotNull_sound`).

Ceiling and upgrade path as `coalesceNotNull`. -/
def isNullNotNull : ExprRule D
  | _, _, .isNull a =>
    if a.notNull (fun _ => false) then
      some (.lit (some (D.ofBool false)), if a.errorFree then .equiv else .refinesRemoveErr)
    else none
  | _, _, _ => none

/-! ## Idempotence (M4.1) -/

/-- `a AND a → a`. Certifies `.equiv` (`andSelf_sound`). -/
def andSelf : ExprRule D
  | _, _, .and a b => if a = b then some (a, .equiv) else none
  | _, _, _ => none

/-- `a OR a → a`. Certifies `.equiv` (`orSelf_sound`). -/
def orSelf : ExprRule D
  | _, _, .or a b => if a = b then some (a, .equiv) else none
  | _, _, _ => none

/-- `CASE WHEN c THEN a ELSE a END → a`. Certifies `.equiv` when `c` is
statically error-free, and `.refinesRemoveErr` otherwise (`iteSelf_sound`). -/
def iteSelf : ExprRule D
  | _, _, .ite c a b =>
    if a = b then some (a, if c.errorFree then .equiv else .refinesRemoveErr) else none
  | _, _, _ => none

/-- `COALESCE(a, a) → a`. Certifies `.equiv` (`coalesceSelf_sound`). -/
def coalesceSelf : ExprRule D
  | _, _, .coalesce a b => if a = b then some (a, .equiv) else none
  | _, _, _ => none

/-! ## Constant folding -/

/-- Extract a row of literal values if every expression in `es` is a `.lit`. -/
def Exprs.asLits {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Option (Row D ts)
  | _, .nil => some .nil
  | _, .cons (.lit v) es => (es.asLits).map (.cons v)
  | _, .cons _ _ => none

/-- Fold a call `f(v₁, ..., vₙ)` on literal arguments to `.lit v` when
`D.constFoldOp f [v₁, ..., vₙ] = some v`. Certifies `.equiv` (`constFold_sound`). -/
def constFold : ExprRule D
  | _, _, .call f es =>
    match es.asLits with
    | some xs => (D.constFoldOp f xs).map fun v => (.lit v, .equiv)
    | none => none
  | _, _, _ => none

/-- Helper for `neToNotEq` matching a binary call's argument list structurally. -/
def neToNotEqCall {Γ : Ctx D} :
    {ts : Schema D} → {r : D.Ty} → D.Op ts r → Exprs D Γ ts → Option (Expr D Γ r × Guarantee)
  | [t₁, t₂], r, f, .cons a (.cons b .nil) =>
    if h₁ : t₁ = t₂ then
      if h₂ : r = D.boolTy then
        let f' : D.Op [t₂, t₂] D.boolTy := h₂ ▸ h₁ ▸ f
        if D.isNotEqOp f' then
          some (h₂ ▸ .not (.eq (h₁ ▸ a) b), .equiv)
        else none
      else none
    else none
  | [], _, _, _ => none
  | [_], _, _, _ => none
  | _ :: _ :: _ :: _, _, _, _ => none

/-- Normalize a dialect inequality call `a <> b` (`D.isNotEqOp f = true`) to
`NOT (a = b)`. Certifies `.equiv` (`neToNotEq_sound`). -/
def neToNotEq : ExprRule D
  | _, _, .call f es => neToNotEqCall f es
  | _, _, _ => none

end Sqlemma
