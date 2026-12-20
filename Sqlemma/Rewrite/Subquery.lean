module

public import Sqlemma.Analyses.Static
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Subqueries to dependent joins

Computable rules that move a subquery expression out of a node's expressions into
a dependent join below the node (`SPEC.md` §8.2 item 1, §12 M3.3). Soundness
proofs live in `Laws/Subquery.lean`.

* `filterQuantToDepJoin`: a filter whose whole predicate is a quantified subquery
  or its negation keeps the left rows of a `semi` or `antiNA` dependent join. The
  quantifier's predicate, over the subquery's row inside the filtered row, becomes
  the join condition over the joined row (`Ren.merge`):

  | Predicate | Kept when | Dependent join |
  |---|---|---|
  | `quant any q e` | some `e` is `TRUE` | `semi` on `e` |
  | `NOT quant any q e` | every `e` is `FALSE` | `antiNA` on `e` |
  | `quant all q e` | every `e` is `TRUE` | `antiNA` on `NOT e` |
  | `NOT quant all q e` | some `e` is `FALSE` | `semi` on `NOT e` |

  Always `.equiv`. A `quant` that is one conjunct of a larger predicate is first
  split off by `filterSplit` (`Rewrite/Filter.lean`), which already certifies
  `.equiv` when the other conjuncts cannot fail. `anti` is never emitted here: it
  agrees with `antiNA` only on a condition that is never `NULL`, and
  `antiNAToAnti` (`Rewrite/DepJoin.lean`) makes that step.
* `subqueryToDepJoin`: elsewhere, the first subquery in a strict position of a
  `project`'s expressions or a `filter`'s predicate (`Expr.extractSub`) becomes a
  column computed by a dependent join below the node (`Plan.withSubColumn`):
  `quant any` by a `mark` join, whose flag is the quantifier's Kleene `OR`;
  `quant all` as the negation of `quant any` of the negated predicate; and
  `scalar errorOnMany` by a `single` join on `TRUE`. The node then reads that
  column in the subquery's place; a filter is wrapped in a `project` that drops
  the column again. Always `.equiv`.

  Only strict positions are searched: an operand that is evaluated whenever the
  expression is (`SPEC.md` §6.3), so never a `CASE` branch, a `COALESCE`
  argument after the first, or a quantifier's own predicate. There the subquery
  is evaluated only on some rows, and computing it for every row could add an
  error (`SPEC.md` §8.1). `scalar anyRow` is not extracted: no join kind returns
  one row of several (*upgrade path:* a `single` join over the subquery under
  `LIMIT 1`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## A quantified filter -/

/-- Rewrite `σ[e](p)`, for `e` a quantified subquery or its negation, to a `semi` or
`antiNA` dependent join of `p` with the subquery on the quantifier's predicate
(read over the joined row). Certifies `.equiv` (`filterQuantToDepJoin_sound`). -/
def filterQuantToDepJoin : Rule D
  | _, _, .filter p (.quant .any q e) => some (.depJoin .semi p q (e.rename Ren.merge), .equiv)
  | _, _, .filter p (.not (.quant .any q e)) =>
    some (.depJoin .antiNA p q (e.rename Ren.merge), .equiv)
  | _, _, .filter p (.quant .all q e) =>
    some (.depJoin .antiNA p q (.not (e.rename Ren.merge)), .equiv)
  | _, _, .filter p (.not (.quant .all q e)) =>
    some (.depJoin .semi p q (.not (e.rename Ren.merge)), .equiv)
  | _, _, _ => none

/-! ## A subquery in a strict position -/

mutual

/-- The first subquery of `e`, in pre-order, in a strict position (an operand
evaluated whenever `e` is), and `e` with it replaced by the value of a new
innermost row frame of one column: the subquery `sub` and `e'` with
`evalE ρ e = (evalE ρ sub).bind fun v => evalE (.row [v] ρ) e'`
(`Expr.extractSub_spec`). Every other subexpression of `e'` is weakened past the
new frame.

The subquery returned is `quant any` or `scalar errorOnMany`, the two a dependent
join computes (`Plan.withSubColumn`); `quant all q e` is returned as
`quant any q (NOT e)`, with `NOT` of the new column in its place. Only the
condition of `CASE` and the first argument of `COALESCE` are searched among their
operands, and never a quantifier's predicate or a subquery's plan. `none` when
there is no such subquery. -/
def Expr.extractSub : {Γ : Ctx D} → {t : D.Ty} → Expr D Γ t →
    Option (Σ u, Expr D Γ u × Expr D (.row [u] :: Γ) t)
  | _, _, .var _ => none
  | _, _, .lit _ => none
  | _, _, .call f es => (Exprs.extractSub es).map fun ⟨u, sub, es'⟩ => ⟨u, sub, .call f es'⟩
  | Γ, _, .and a b =>
    match Expr.extractSub a with
    | some ⟨u, sub, a'⟩ => some ⟨u, sub, .and a' (b.rename (Ren.weaken Γ _))⟩
    | none => (Expr.extractSub b).map fun ⟨u, sub, b'⟩ =>
        ⟨u, sub, .and (a.rename (Ren.weaken Γ _)) b'⟩
  | Γ, _, .or a b =>
    match Expr.extractSub a with
    | some ⟨u, sub, a'⟩ => some ⟨u, sub, .or a' (b.rename (Ren.weaken Γ _))⟩
    | none => (Expr.extractSub b).map fun ⟨u, sub, b'⟩ =>
        ⟨u, sub, .or (a.rename (Ren.weaken Γ _)) b'⟩
  | _, _, .not a => (Expr.extractSub a).map fun ⟨u, sub, a'⟩ => ⟨u, sub, .not a'⟩
  | Γ, _, .ite c a b => (Expr.extractSub c).map fun ⟨u, sub, c'⟩ =>
      ⟨u, sub, .ite c' (a.rename (Ren.weaken Γ _)) (b.rename (Ren.weaken Γ _))⟩
  | Γ, _, .coalesce a b => (Expr.extractSub a).map fun ⟨u, sub, a'⟩ =>
      ⟨u, sub, .coalesce a' (b.rename (Ren.weaken Γ _))⟩
  | _, _, .isNull a => (Expr.extractSub a).map fun ⟨u, sub, a'⟩ => ⟨u, sub, .isNull a'⟩
  | Γ, _, .eq a b =>
    match Expr.extractSub a with
    | some ⟨u, sub, a'⟩ => some ⟨u, sub, .eq a' (b.rename (Ren.weaken Γ _))⟩
    | none => (Expr.extractSub b).map fun ⟨u, sub, b'⟩ =>
        ⟨u, sub, .eq (a.rename (Ren.weaken Γ _)) b'⟩
  | Γ, _, .notDistinct a b =>
    match Expr.extractSub a with
    | some ⟨u, sub, a'⟩ => some ⟨u, sub, .notDistinct a' (b.rename (Ren.weaken Γ _))⟩
    | none => (Expr.extractSub b).map fun ⟨u, sub, b'⟩ =>
        ⟨u, sub, .notDistinct (a.rename (Ren.weaken Γ _)) b'⟩
  | _, _, .scalar .errorOnMany q => some ⟨_, .scalar .errorOnMany q, .var (.here .here)⟩
  | _, _, .scalar .anyRow _ => none
  | _, _, .quant .any q e => some ⟨_, .quant .any q e, .var (.here .here)⟩
  | _, _, .quant .all q e => some ⟨_, .quant .any q (.not e), .not (.var (.here .here))⟩
  | _, _, .opaqueOp op es => (Exprs.extractSub es).map fun ⟨u, sub, es'⟩ => ⟨u, sub, .opaqueOp op es'⟩

/-- The first subquery in a strict position of a list of expressions, from the
left (`Expr.extractSub`), and the list with it replaced by the new frame's
column. -/
def Exprs.extractSub : {Γ : Ctx D} → {ts : Schema D} → Exprs D Γ ts →
    Option (Σ u, Expr D Γ u × Exprs D (.row [u] :: Γ) ts)
  | _, _, .nil => none
  | Γ, _, .cons e es =>
    match Expr.extractSub e with
    | some ⟨u, sub, e'⟩ => some ⟨u, sub, .cons e' (es.rename (Ren.weaken Γ _))⟩
    | none => (Exprs.extractSub es).map fun ⟨u, sub, es'⟩ =>
        ⟨u, sub, .cons (e.rename (Ren.weaken Γ _)) es'⟩

end

/-- `p` with the value of the subquery `sub`, evaluated on each row of `p`, as an
extra last column: a `mark` dependent join for `quant any q e`, whose flag is the
Kleene `OR` of `e` over the rows of `q`, and a `single` dependent join on `TRUE`
for `scalar errorOnMany q`, which pads a row with `NULL` when `q` is empty and
fails when `q` has two rows (`Plan.withSubColumn_spec`). `none` for any other
expression. -/
def Plan.withSubColumn {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    {u : D.Ty} → Expr D (.row s :: Γ) u → Option (Plan D Γ (s ++ [u]))
  | _, .quant .any q e => some (.depJoin .mark p q (e.rename Ren.merge))
  | _, .scalar .errorOnMany q => some (.depJoin .single p q (.lit (some (D.ofBool true))))
  | _, _ => none

/-- Move the first subquery in a strict position of a `project`'s expressions, or
of a `filter`'s predicate, into a dependent join below the node that computes it
as a column (`Plan.withSubColumn`), and read that column in its place. A filter
is wrapped in a `project` that restores its schema. Certifies `.equiv`
(`subqueryToDepJoin_sound`). -/
def subqueryToDepJoin : Rule D
  | _, _, .project p es =>
    match Exprs.extractSub es with
    | some ⟨_, sub, es'⟩ =>
      if sub.terminates && (es'.terminates || sub.errorFree) then
        (p.withSubColumn sub).map fun p' => (.project p' (es'.rename Ren.merge), .equiv)
      else none
    | none => none
  | _, _, .filter (s := s) p e =>
    match Expr.extractSub e with
    | some ⟨u, sub, e'⟩ =>
      if sub.terminates && (e'.terminates || sub.errorFree) then
        (p.withSubColumn sub).map fun p' =>
          (.project (.filter p' (e'.rename Ren.merge))
            (Exprs.ofCols ((Cols.id s).map (Col.inl (b := [u])))), .equiv)
      else none
    | none => none
  | _, _, _ => none

end Sqlemma
