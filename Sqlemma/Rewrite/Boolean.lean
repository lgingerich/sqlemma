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
operand is statically error-free, `.refinesRemoveErr` when it is statically
terminating, and returns `none` otherwise (`andFalse_sound`). -/
def andFalse : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some false then
      if a.errorFree then some (b, .equiv)
      else if a.terminates then some (b, .refinesRemoveErr)
      else none
    else if a.boolLit? = some false then
      if b.errorFree then some (a, .equiv)
      else if b.terminates then some (a, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- `a OR TRUE → TRUE`, on either side. Certifies `.equiv` when the dropped
operand is statically error-free, `.refinesRemoveErr` when it is statically
terminating, and returns `none` otherwise (`orTrue_sound`). -/
def orTrue : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some true then
      if a.errorFree then some (b, .equiv)
      else if a.terminates then some (b, .refinesRemoveErr)
      else none
    else if a.boolLit? = some true then
      if b.errorFree then some (a, .equiv)
      else if b.terminates then some (a, .refinesRemoveErr)
      else none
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
when `a` is statically error-free, `.refinesRemoveErr` when `a` is statically
terminating, and returns `none` otherwise (`isNullNotNull_sound`).

Ceiling and upgrade path as `coalesceNotNull`. -/
def isNullNotNull : ExprRule D
  | _, _, .isNull a =>
    if a.notNull (fun _ => false) then
      if a.errorFree then some (.lit (some (D.ofBool false)), .equiv)
      else if a.terminates then some (.lit (some (D.ofBool false)), .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-! ## Idempotence (M4.1) -/

/-- `a AND a → a` when `a` is statically deterministic. Certifies `.equiv`
(`andSelf_sound`). Requiring `a.deterministic` prevents collapsing volatile SQL
expressions (such as `random() > 0.5 AND random() > 0.5`) whose runtime
distributions or state differ from a single evaluation. -/
def andSelf : ExprRule D
  | _, _, .and a b => if a = b && a.deterministic then some (a, .equiv) else none
  | _, _, _ => none

/-- `a OR a → a` when `a` is statically deterministic. Certifies `.equiv`
(`orSelf_sound`). Requiring `a.deterministic` prevents collapsing volatile SQL
expressions. -/
def orSelf : ExprRule D
  | _, _, .or a b => if a = b && a.deterministic then some (a, .equiv) else none
  | _, _, _ => none

/-- `CASE WHEN c THEN a ELSE a END → a`. Certifies `.equiv` when `c` is
statically error-free, `.refinesRemoveErr` when `c` is statically terminating,
and returns `none` otherwise (`iteSelf_sound`). -/
def iteSelf : ExprRule D
  | _, _, .ite c a b =>
    if a = b then
      if c.errorFree then some (a, .equiv)
      else if c.terminates then some (a, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- `COALESCE(a, a) → a` when `a` is statically deterministic. Certifies `.equiv`
(`coalesceSelf_sound`). Requiring `a.deterministic` prevents collapsing volatile
SQL expressions. -/
def coalesceSelf : ExprRule D
  | _, _, .coalesce a b => if a = b && a.deterministic then some (a, .equiv) else none
  | _, _, _ => none

/-- `CASE WHEN x IS NULL THEN y ELSE x END → COALESCE(x, y)` and
`CASE WHEN NOT (x IS NULL) THEN x ELSE y END → COALESCE(x, y)` when `x` is
statically deterministic. Certifies `.equiv` (`iteIsNullToCoalesce_sound`). -/
def iteIsNullToCoalesce : ExprRule D
  | _, t, .ite (.isNull (t := tx) x) y z =>
    if h : tx = t then
      if (h ▸ x) = z && z.deterministic then some (.coalesce z y, .equiv) else none
    else none
  | _, t, .ite (.not (.isNull (t := tx) x)) y z =>
    if h : tx = t then
      if (h ▸ x) = y && y.deterministic then some (.coalesce y z, .equiv) else none
    else none
  | _, _, _ => none

/-- `NULLIF(x, x)` (`CASE WHEN x = x THEN NULL ELSE x END`) folds to `NULL` when
`D.eqIsKeyEq t = true` and `x` is statically deterministic. Certifies `.equiv`
when `x` is statically error-free, and `.refinesRemoveErr` otherwise
(`iteNullIfSelf_sound`). -/
def iteNullIfSelf : ExprRule D
  | _, t, .ite (.eq (t := tx) x₁ x₂) y z =>
    if h : tx = t then
      if D.eqIsKeyEq t && y.isNullLit && (h ▸ x₁) = z && (h ▸ x₂) = z && z.deterministic then
        some (.lit none, if z.errorFree then .equiv else .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- Collapse redundant nested `CASE` expressions with the same deterministic
condition:
* `CASE WHEN c THEN (CASE WHEN c THEN a ELSE b END) ELSE d END → CASE WHEN c THEN a ELSE d END`
* `CASE WHEN c THEN a ELSE (CASE WHEN c THEN b ELSE d END) END → CASE WHEN c THEN a ELSE d END`
Certifies `.equiv` (`iteNestedSameCond_sound`). -/
def iteNestedSameCond : ExprRule D
  | _, _, .ite c (.ite c' a _) d =>
    if c = c' && c.deterministic then some (.ite c a d, .equiv) else none
  | _, _, .ite c a (.ite c' _ d) =>
    if c = c' && c.deterministic then some (.ite c a d, .equiv) else none
  | _, _, _ => none

/-- Flip a negated `CASE` condition when `c` is statically never `NULL`:
`CASE WHEN NOT c THEN a ELSE b END → CASE WHEN c THEN b ELSE a END`.
Certifies `.equiv` (`iteNotCond_sound`). Without `notNull`, `c = NULL` selects
`b` on the left and `a` on the right. -/
def iteNotCond : ExprRule D
  | _, _, .ite (.not c) a b =>
    if c.notNull (fun _ => false) then some (.ite c b a, .equiv) else none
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
