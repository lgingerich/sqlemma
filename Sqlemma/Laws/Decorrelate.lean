module

public import Sqlemma.Laws.DepJoin

/-!
# `NOT IN` decorrelated (`SPEC.md` §12 M3.3, target 3)

`SELECT l.k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)`, as the front end builds
it (`notInPlan`): a filter on the negation of `quant any` over the subquery, with
the predicate `l.k = r.k`. Two rules take it to a plan with neither a subquery
nor a dependent join (`notInJoin`): `filterQuantToDepJoin` makes the filter an
`antiNA` dependent join, and `depJoinToJoin`, since the subquery does not read
`l`'s row and is error-free and deterministic, makes that a `join` of the same
kind (`quantFilterToJoin`, applied below the `project` by `Rule.atProjectInput`).

The rewrite is computed by evaluation (`notIn_decorrelates`, `rfl`) and is an
equivalence (`notIn_equiv`), for any lawful dialect, any two tables and any key
columns of one type. `Tests/Decorrelate.lean` runs both plans on `NULL` keys,
duplicate outer rows and an empty subquery.
-/

@[expose] public section

namespace Sqlemma.Examples

variable {D : Dialect}

/-- `SELECT l.k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)` as the front end
builds it, for key columns `kl` of `l` and `kr` of `r`. -/
def notInPlan (l r : Table D) {t : D.Ty} (kl : Col l.schema t) (kr : Col r.schema t) :
    Plan D [] [t] :=
  .project
    (.filter (.scan l)
      (.not (.quant .any (.project (.scan r) (.cons (.var (.here kr)) .nil))
        (.eq (.var (.there (.here kl))) (.var (.here .here))))))
    (.cons (.var (.here kl)) .nil)

/-- The same query as an `antiNA` join of `l` with the subquery on `l.k = r.k`:
no subquery and no dependent join. -/
def notInJoin (l r : Table D) {t : D.Ty} (kl : Col l.schema t) (kr : Col r.schema t) :
    Plan D [] [t] :=
  .project
    (.join .antiNA (.scan l) (.project (.scan r) (.cons (.var (.here kr)) .nil))
      (.eq (.var (.here (Col.inl kl))) (.var (.here (Col.inr .here)))))
    (.cons (.var (.here kl)) .nil)

/-- The rules compute the decorrelated plan, certifying `.equiv`. -/
theorem notIn_decorrelates (l r : Table D) {t : D.Ty} (kl : Col l.schema t)
    (kr : Col r.schema t) :
    Rule.atProjectInput quantFilterToJoin (notInPlan l r kl kr) =
      some (notInJoin l r kl kr, .equiv) :=
  rfl

/-- `NOT IN` over an uncorrelated subquery is an `antiNA` join: the two plans
have the same outcomes, under any constraints, for a lawful dialect. -/
theorem notIn_equiv [LawfulDialect D] (C : List (Constraint D)) (l r : Table D) {t : D.Ty}
    (kl : Col l.schema t) (kr : Col r.schema t) :
    Equiv C (notInPlan l r kl kr) (notInJoin l r kl kr) :=
  Rule.atProjectInput_sound (fun h => quantFilterToJoin_sound h) (notIn_decorrelates l r kl kr)

end Sqlemma.Examples
