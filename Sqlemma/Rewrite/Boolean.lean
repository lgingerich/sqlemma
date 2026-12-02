module

public import Sqlemma.Analyses.Static
public import Sqlemma.Rewrite.Rule

/-!
# Boolean, `CASE` and `COALESCE` rewrite rules

Computable expression rules for the Boolean connectives, `ite`, `coalesce` and
`isNull` (`SPEC.md` §6.5, §8.1, §12 step 6). Each is an `ExprRule`, lifted to
plans by `Plan.rewriteExpr`; the soundness proofs live in `Laws/Boolean.lean`.

A Boolean literal is recognised as `.lit (some v)` with `D.toBool v`
(`Expr.boolLit?`), so a lawful dialect's `TRUE` and `FALSE` are found whatever
value represents them.

**No rule for idempotence.** `a AND a → a`, `a OR a → a`,
`CASE WHEN c THEN a ELSE a END → a` and `COALESCE(a, a) → a` are proved as laws
(`Expr.and_self`, `Expr.or_self`, `Expr.ite_self`, `Expr.coalesce_self`), but
have no rule here: a rule would have to decide whether two expressions are
syntactically equal, which needs decidable equality on `Expr`, hence on `D.Op`,
a `Dialect` field that does not exist yet. M4's equivalence checker needs the
same field; until then these laws are falsified over the corpus by law probes
(`Runner/Falsify.lean`, `SPEC.md` §9.4).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The truth value of a non-`NULL` Boolean literal, `none` for any other
expression (including the `NULL` literal). -/
def Expr.boolLit? {Γ : Ctx D} : Expr D Γ D.boolTy → Option Bool
  | .lit (some v) => some (D.toBool v)
  | _ => none

/-- Whether an expression is the `NULL` literal. -/
def Expr.isNullLit {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Bool
  | .lit none => true
  | _ => false

/-! ## Commutativity and associativity -/

/-- `a AND b → b AND a`. Sound at `Equiv` (`andComm_sound`). -/
def andComm : ExprRule D
  | _, _, .and a b => some (.and b a)
  | _, _, _ => none

/-- `a OR b → b OR a`. Sound at `Equiv` (`orComm_sound`). -/
def orComm : ExprRule D
  | _, _, .or a b => some (.or b a)
  | _, _, _ => none

/-- `(a AND b) AND c → a AND (b AND c)`. Sound at `Equiv` (`andAssoc_sound`). -/
def andAssoc : ExprRule D
  | _, _, .and (.and a b) c => some (.and a (.and b c))
  | _, _, _ => none

/-- `(a OR b) OR c → a OR (b OR c)`. Sound at `Equiv` (`orAssoc_sound`). -/
def orAssoc : ExprRule D
  | _, _, .or (.or a b) c => some (.or a (.or b c))
  | _, _, _ => none

/-! ## Negation -/

/-- De Morgan, pushing `NOT` inward: `NOT (a AND b) → NOT a OR NOT b`. Sound at
`Equiv` (`notAnd_sound`). -/
def notAnd : ExprRule D
  | _, _, .not (.and a b) => some (.or (.not a) (.not b))
  | _, _, _ => none

/-- De Morgan, pushing `NOT` inward: `NOT (a OR b) → NOT a AND NOT b`. Sound at
`Equiv` (`notOr_sound`). -/
def notOr : ExprRule D
  | _, _, .not (.or a b) => some (.and (.not a) (.not b))
  | _, _, _ => none

/-- `NOT NOT a → a`. Sound at `Equiv` (`notNot_sound`). -/
def notNot : ExprRule D
  | _, _, .not (.not a) => some a
  | _, _, _ => none

/-! ## Units and zeros -/

/-- Drop a `TRUE` operand of `AND`, on either side. Sound at `Equiv`
(`andTrue_sound`). -/
def andTrue : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some true then some a
    else if a.boolLit? = some true then some b
    else none
  | _, _, _ => none

/-- Drop a `FALSE` operand of `OR`, on either side. Sound at `Equiv`
(`orFalse_sound`). -/
def orFalse : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some false then some a
    else if a.boolLit? = some false then some b
    else none
  | _, _, _ => none

/-- `a AND FALSE → FALSE`, on either side. Sound at `RefinesRemoveErr`
(`andFalse_sound`): the dropped operand `a` may fail. -/
def andFalse : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some false then some b
    else if a.boolLit? = some false then some a
    else none
  | _, _, _ => none

/-- `a AND FALSE → FALSE`, on either side, when the dropped operand is statically
error-free. Sound at `Equiv` (`andFalseEquiv_sound`). -/
def andFalseEquiv : ExprRule D
  | _, _, .and a b =>
    if b.boolLit? = some false ∧ a.errorFree then some b
    else if a.boolLit? = some false ∧ b.errorFree then some a
    else none
  | _, _, _ => none

/-- `a OR TRUE → TRUE`, on either side. Sound at `RefinesRemoveErr`
(`orTrue_sound`): the dropped operand `a` may fail. -/
def orTrue : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some true then some b
    else if a.boolLit? = some true then some a
    else none
  | _, _, _ => none

/-- `a OR TRUE → TRUE`, on either side, when the dropped operand is statically
error-free. Sound at `Equiv` (`orTrueEquiv_sound`). -/
def orTrueEquiv : ExprRule D
  | _, _, .or a b =>
    if b.boolLit? = some true ∧ a.errorFree then some b
    else if a.boolLit? = some true ∧ b.errorFree then some a
    else none
  | _, _, _ => none

/-! ## `CASE`, `COALESCE` and `IS NULL` -/

/-- `CASE WHEN v THEN a ELSE b END → a` if the literal `v` is `TRUE`, and `→ b` if
it is `FALSE` or `NULL`. Sound at `Equiv` (`iteLit_sound`). -/
def iteLit : ExprRule D
  | _, _, .ite (.lit v) a b => some (if truthOf v = some true then a else b)
  | _, _, _ => none

/-- `COALESCE(NULL, b) → b` and `COALESCE(a, NULL) → a`. Sound at `Equiv`
(`coalesceNull_sound`). -/
def coalesceNull : ExprRule D
  | _, _, .coalesce a b =>
    if a.isNullLit then some b
    else if b.isNullLit then some a
    else none
  | _, _, _ => none

/-- `COALESCE(COALESCE(a, b), c) → COALESCE(a, COALESCE(b, c))`. Sound at
`Equiv` (`coalesceAssoc_sound`). -/
def coalesceAssoc : ExprRule D
  | _, _, .coalesce (.coalesce a b) c => some (.coalesce a (.coalesce b c))
  | _, _, _ => none

/-- `COALESCE(a, b) → a` when `a` is statically never `NULL`. Sound at `Equiv`
(`coalesceNotNull_sound`), with no error condition: `b` is then never evaluated.

The ceiling is `Expr.notNull` with no variable known to be non-`NULL`, so a
column is never seen to be non-`NULL` here. The upgrade path is a plan-level
rule that passes the input's `Plan.notNullCols` for the current row. -/
def coalesceNotNull : ExprRule D
  | _, _, .coalesce a _ => if a.notNull (fun _ => false) then some a else none
  | _, _, _ => none

/-- `a IS NULL → FALSE` when `a` is statically never `NULL`. Sound at
`RefinesRemoveErr` (`isNullNotNull_sound`): `a` may fail.

Ceiling and upgrade path as `coalesceNotNull`. -/
def isNullNotNull : ExprRule D
  | _, _, .isNull a =>
    if a.notNull (fun _ => false) then some (.lit (some (D.ofBool false))) else none
  | _, _, _ => none

/-- `a IS NULL → FALSE` when `a` is statically never `NULL` and error-free. Sound
at `Equiv` (`isNullNotNullEquiv_sound`).

Ceiling and upgrade path as `coalesceNotNull`. -/
def isNullNotNullEquiv : ExprRule D
  | _, _, .isNull a =>
    if a.notNull (fun _ => false) ∧ a.errorFree then some (.lit (some (D.ofBool false)))
    else none
  | _, _, _ => none

end Sqlemma
