module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule
public import Sqlemma.Rewrite.Subquery

/-!
# Dependent joins to joins

Computable rules on the join kinds and dependent joins of M3.2 (`SPEC.md` §6.5,
§8.2, §12 M3.3). Soundness proofs live in `Laws/DepJoin.lean`.

* `depJoinToJoin`: a dependent join whose right side does not read the left row
  (`Plan.strengthen` succeeds) becomes a `join` of the same kind. A `join`
  evaluates its right side once, even over an empty left input, where a
  dependent join evaluates it not at all, so the rule needs the right side
  statically error-free; and a dependent join resolves the right side's choice
  separately for each left row, where a `join` makes one choice for all of them,
  so it certifies `.refines`, and `.equiv` when the right side is also
  statically deterministic.
* `singleToLeft C`: a `single` join (dependent or not) becomes a `left` join.
  `.equiv` when the right side has at most one row under constraints `C`
  (`Plan.atMostOneRow`), so that no left row has two matches; otherwise
  `.refinesRemoveErr`, since the `single` join fails exactly where a left row has
  two matches and otherwise agrees with `left`.
* `antiNAToAnti C`: an `antiNA` join (dependent or not) on a condition that is never
  `NULL` on rows of its inputs under constraints `C` (`Expr.notNull` with
  `joinNotNullVars (l.notNullColsWith C) (r.notNullColsWith C)`) becomes an `anti`
  join: "`FALSE` on every right row" and "`TRUE` on none" then coincide. Certifies
  `.equiv`. This is how both `NOT EXISTS` (decorrelated to `antiNA` on `TRUE`) and
  `NOT IN` over statically non-`NULL` keys reach `anti`.
* `quantFilterToJoin`: `filterQuantToDepJoin` followed by `depJoinToJoin`, the
  minimal composition that takes `NOT IN (SELECT ...)` to an `antiNA` join.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Rewrite a dependent join whose right side does not read the left row to a
`join` of the same kind, when the right side is statically error-free. Certifies
`.equiv` when the right side is also statically deterministic, `.refines`
otherwise (`depJoinToJoin_sound`). -/
def depJoinToJoin : Rule D
  | _, _, .depJoin k l r c =>
    match r.strengthen with
    | some r' =>
      if r'.errorFree then
        some (.join k.toJoin l r' c, if r'.deterministic then .equiv else .refines)
      else none
    | none => none
  | _, _, _ => none

/-- Rewrite a `single` join, dependent or not, to a `left` join. Certifies `.equiv`
when the right side has at most one row under constraints `C`, and
`.refinesRemoveErr` otherwise (`singleToLeft_sound`). -/
def singleToLeft (C : List (Constraint D)) : Rule D
  | _, _, .depJoin .single l r c =>
    some (.depJoin .left l r c, if r.atMostOneRow C then .equiv else .refinesRemoveErr)
  | _, _, .join .single l r c =>
    some (.join .left l r c, if r.atMostOneRow C then .equiv else .refinesRemoveErr)
  | _, _, _ => none

/-- Non-`NULL` variables of a joined row `a ++ b` given the statically non-`NULL`
columns `nl` of the left input and `nr` of the right input. -/
def joinNotNullVars {Γ : Ctx D} {a b : Schema D} (nl : ColSet a) (nr : ColSet b) :
    {t : D.Ty} → Var (.row (a ++ b) :: Γ) t → Bool
  | _, .here col =>
    match col.split with
    | .inl ca => nl.contains ca
    | .inr cb => nr.contains cb
  | _, .there _ => false

/-- Rewrite an `antiNA` join, dependent or not, to an `anti` join when its
condition is never `NULL` on rows of its inputs under constraints `C` (using
`Plan.notNullColsWith C` on both sides). Certifies `.equiv`
(`antiNAToAnti_sound`). -/
def antiNAToAnti (C : List (Constraint D)) : Rule D
  | _, _, .depJoin .antiNA l r c =>
    if c.notNull (joinNotNullVars (l.notNullColsWith C) (r.notNullColsWith C)) then
      some (.depJoin .anti l r c, .equiv)
    else none
  | _, _, .join .antiNA l r c =>
    if c.notNull (joinNotNullVars (l.notNullColsWith C) (r.notNullColsWith C)) then
      some (.join .anti l r c, .equiv)
    else none
  | _, _, _ => none

/-- `filterQuantToDepJoin`, then `depJoinToJoin` on its result: a filter on a
quantified subquery that does not read the filtered row becomes a `semi` or
`antiNA` `join`. The minimal driver of `SPEC.md` §12 target 3 (`NOT IN` to an
`antiNA` join); the general `decorrelate` driver is M3.4's. Certifies the weaker
of the two rules' guarantees (`quantFilterToJoin_sound`). -/
def quantFilterToJoin : Rule D :=
  Rule.andThen filterQuantToDepJoin depJoinToJoin

/-- Whether a `JoinKind` treats `FALSE` and `NULL` identically (testing only
whether the condition is `TRUE`). Every join kind except `antiNA` and `mark`
has this property. -/
def JoinKind.boolOnly : JoinKind → Bool
  | .antiNA | .mark => false
  | _ => true

/-- Simplify `CASE WHEN e THEN TRUE ELSE FALSE END` to `e` in a `filter`
predicate, a `JoinKind.boolOnly` `join` condition, or a `JoinKind.boolOnly`
`depJoin` condition. Unconditionally certifies `.equiv` (`iteTrueFalseCond_sound`),
cleaning up the `CASE` wrapper introduced by `depJoinFilter`. -/
def iteTrueFalseCond : Rule D
  | _, _, .filter p (.ite e t f) =>
    if t.boolLit? = some true && f.boolLit? = some false then some (.filter p e, .equiv) else none
  | _, _, .join k l r (.ite e t f) =>
    if k.boolOnly && t.boolLit? = some true && f.boolLit? = some false then
      some (.join k l r e, .equiv)
    else none
  | _, _, .depJoin k l r (.ite e t f) =>
    if k.toJoin.boolOnly && t.boolLit? = some true && f.boolLit? = some false then
      some (.depJoin k l r e, .equiv)
    else none
  | _, _, _ => none

end Sqlemma
