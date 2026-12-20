module

public import Sqlemma.Dialects.PostgresLawful
public import Sqlemma.Laws.DepJoin
public import Sqlemma.Laws.DepJoinAggregate
public import Sqlemma.Laws.DepJoinSetOp
public import Sqlemma.Laws.DepJoinInner
public import Sqlemma.Rewrite.Decorrelate

/-!
# Decorrelation, end to end

Soundness of the `decorrelate` driver (`Rewrite/Decorrelate.lean`; `SPEC.md` §8.2,
§12 M3.4), by composition of the drivers' soundness (`Laws/Rule.lean`) with each
rule's, and the end-to-end targets whose plans `Rewrite/Decorrelate.lean` holds.

* M3.3 target 3: `SELECT l.k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)`
  (`notInPlan`). `filterQuantToDepJoin` makes the filter an `antiNA` dependent
  join, and `depJoinToJoin`, since the subquery does not read `l`'s row and is
  error-free and deterministic, makes that a `join` (`quantFilterToJoin`, applied
  below the `project` by `Rule.atProjectInput`): `notIn_decorrelates`, `rfl`, and
  `notIn_equiv`, for any lawful dialect, any two tables and any key columns.
* M3.4 target 2: `SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k =
  l.k)` (`countPlan`, in PostgreSQL). `decorrelate` computes a plan with neither a
  subquery nor a dependent join (`count_decorrelates`, `count_decorrelated`, both by
  `rfl`), and it is an equivalence under any model (`count_equiv`). The subquery is
  a scalar aggregate, so the plan goes through the domain form and
  `depJoinAggregate`, and a left row with no rows of `r` gets `COUNT(*) = 0`, not
  `NULL` (the count bug; `Tests/DecorrelateTargets.lean` runs it).
* M3.4 target 1: `SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k
  EXCEPT SELECT 10)` (`existsExceptPlan`, in PostgreSQL). The `EXISTS` becomes a
  `semi` dependent join, the domain form puts `distinct l.k` on its left, which is
  unique and deterministic, so `depJoinSetOp` pushes the dependent join into both
  sides of the `EXCEPT`, where the filter and projection rules turn it into joins:
  `existsExcept_decorrelates`, `existsExcept_decorrelated` (both `rfl`) and
  `existsExcept_equiv`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- `subqueryStep` is sound: `Equiv` (`filterQuantToDepJoin_sound`,
`subqueryToDepJoin_sound`). -/
theorem subqueryStep_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : subqueryStep p = some (q, g)) : Rel g C p q :=
  Rule.orElse_sound filterQuantToDepJoin_sound subqueryToDepJoin_sound h

/-- `depJoinPushStep C` is sound: each of its rules is. -/
theorem depJoinPushStep_sound [LawfulDialect D] {C : List (Constraint D)} {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : depJoinPushStep C p = some (q, g)) : Rel g C p q :=
  Rule.orElse_sound depJoinToJoin_sound (Rule.orElse_sound singleToLeft_sound
    (Rule.orElse_sound antiNAToAnti_sound (Rule.orElse_sound depJoinFilter_sound
      (Rule.orElse_sound depJoinProject_sound (Rule.orElse_sound depJoinAggregate_sound
        (Rule.orElse_sound depJoinSetOp_sound
          (Rule.orElse_sound depJoinDistinct_sound
            (Rule.orElse_sound depJoinProjectExprs_sound
              (Rule.orElse_sound depJoinJoin_sound
                (Rule.orElse_sound depJoinValues_sound depJoinDomain_sound)))))))))) h

/-- `decorrelate C fuel` is sound: what it returns is related to its input by the
guarantee it certifies, which is `.equiv` (every step is `Rule.equivOnly`). -/
theorem decorrelate_sound [LawfulDialect D] {C : List (Constraint D)} (fuel : Nat) {Γ : Ctx D}
    {s : Schema D} {p q : Plan D Γ s} {g : Guarantee}
    (h : decorrelate C fuel p = some (q, g)) : Rel g C p q := by
  unfold decorrelate at h
  dsimp only at h
  split at h
  · rename_i q' g' hit
    split at h
    · cases h
      exact Rule.iterate_sound (Rule.orElse_sound
        (Rule.anywhere_sound (Rule.equivOnly_sound subqueryStep_sound) (max fuel 64))
        (Rule.anywhere_sound (Rule.equivOnly_sound depJoinPushStep_sound) (max fuel 64))) fuel hit
    · cases h
  · cases h

end Sqlemma

namespace Sqlemma.Examples

variable {D : Dialect}

/-! ## M3.3 target 3: `NOT IN` -/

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

/-! ## M3.4 target 2: a correlated `COUNT(*)` -/

/-- What `decorrelate` makes of `countPlan`, with fuel `20`. -/
def countJoin : Plan Postgres [] [.int] :=
  ((decorrelate [] 20 countPlan).map (·.1)).getD countPlan

/-- `decorrelate` fires on `countPlan`, certifying `.equiv`. -/
theorem count_decorrelates : decorrelate [] 20 countPlan = some (countJoin, .equiv) := rfl

/-- The decorrelated plan holds neither a subquery nor a dependent join. -/
theorem count_decorrelated : countJoin.decorrelated = true := rfl

/-- The correlated `COUNT(*)` query and its decorrelated plan have the same outcomes
in every PostgreSQL model. -/
theorem count_equiv : Equiv [] countPlan countJoin :=
  decorrelate_sound 20 count_decorrelates

/-! ## M3.4 target 1: `EXISTS` of an `EXCEPT` -/

/-- What `decorrelate` makes of `existsExceptPlan`, with fuel `20`. -/
def existsExceptJoin : Plan Postgres [] [.int] :=
  ((decorrelate [] 20 existsExceptPlan).map (·.1)).getD existsExceptPlan

/-- `decorrelate` fires on `existsExceptPlan`, certifying `.equiv`. -/
theorem existsExcept_decorrelates :
    decorrelate [] 20 existsExceptPlan = some (existsExceptJoin, .equiv) := rfl

/-- The decorrelated plan holds neither a subquery nor a dependent join. -/
theorem existsExcept_decorrelated : existsExceptJoin.decorrelated = true := rfl

/-- The `EXISTS` of a correlated `EXCEPT` and its decorrelated plan have the same
outcomes in every PostgreSQL model. -/
theorem existsExcept_equiv : Equiv [] existsExceptPlan existsExceptJoin :=
  decorrelate_sound 20 existsExcept_decorrelates

end Sqlemma.Examples
