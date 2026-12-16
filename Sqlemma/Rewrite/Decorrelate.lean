module

public import Sqlemma.Dialects.Postgres
public import Sqlemma.Rewrite.DepJoin
public import Sqlemma.Rewrite.DepJoinPush

/-!
# `decorrelate`: subqueries to joins, atomically

The M3.4 driver (`SPEC.md` §8.2, §12 M3.4). `decorrelate C fuel` applies, anywhere
in a plan (`Rule.anywhere`, never inside an expression), first the M3.3 rules that
move a subquery into a dependent join (`filterQuantToDepJoin`, `subqueryToDepJoin`,
which only take subqueries in strict positions), then the rules that push a
dependent join down until it becomes a `join` (`depJoinPushStep`), repeating up to
`fuel` times (`Rule.iterate`). It is atomic: when a dependent join is left in the
result (`Plan.hasDepJoin`), it returns `none` rather than a half-decorrelated plan.
Every step is kept only where it certifies `.equiv` (`Rule.equivOnly`), so the
driver certifies `.equiv` (`decorrelate_sound`, `Laws/DecorrelateDriver.lean`).

*Ceiling:* atomicity is over the whole plan, not per subquery: one subquery that
cannot be decorrelated (a `LIMIT` in it, a set operation over a left input not
known unique and deterministic, a column without `keyIsId`) makes `decorrelate` return `none` for the whole plan. *Upgrade path:*
a per-subquery driver that rewrites one subquery's dependent join to completion
and leaves the others as subqueries.

The plans of the end-to-end targets (`SPEC.md` §12) live here too, as the front
end builds them, so that tests and proofs share them.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Move one subquery in a strict position into a dependent join. -/
def subqueryStep : Rule D := Rule.orElse filterQuantToDepJoin subqueryToDepJoin

/-- One step of pushing a dependent join down, at the node itself: to a `join` when
the right side no longer reads the left row, a `single` kind to `left` and `antiNA`
to `anti` where exact, through a filter, a column projection, a scalar aggregate,
a set operation, a `DISTINCT`, a computing projection, an `inner` join or a one-row
`VALUES` at the right side's top, and otherwise to the domain form (last, since the
other rules are cheaper where they fire). -/
def depJoinPushStep (C : List (Constraint D)) : Rule D :=
  Rule.orElse depJoinToJoin <| Rule.orElse (singleToLeft C) <| Rule.orElse (antiNAToAnti C) <|
    Rule.orElse depJoinFilter <| Rule.orElse depJoinProject <| Rule.orElse (depJoinAggregate C) <|
      Rule.orElse (depJoinSetOp C) <| Rule.orElse (depJoinDistinct C) <|
        Rule.orElse depJoinProjectExprs <| Rule.orElse depJoinJoin <|
          Rule.orElse depJoinValues (depJoinDomain C)

/-- One decorrelation step anywhere in the plan, `fuel` levels deep, kept only
where it certifies `.equiv`. All subqueries in strict positions are lowered to
dependent joins (`subqueryStep` anywhere) before any dependent join is pushed
down (`depJoinPushStep` anywhere), so outer `depJoinFilter` / `depJoinProjectExprs`
cannot hoist a nested subquery into a join condition where it would be stranded. -/
def decorrelateStep (C : List (Constraint D)) (fuel : Nat) : Rule D :=
  Rule.orElse
    (Rule.anywhere (Rule.equivOnly subqueryStep) fuel)
    (Rule.anywhere (Rule.equivOnly (depJoinPushStep C)) fuel)

/-! ## Plans free of subqueries -/

mutual

/-- Whether an expression holds no subquery. -/
def Expr.subqueryFree : {Γ : Ctx D} → {t : D.Ty} → Expr D Γ t → Bool
  | _, _, .var _ => true
  | _, _, .lit _ => true
  | _, _, .call _ es => Exprs.subqueryFree es
  | _, _, .and a b => a.subqueryFree && b.subqueryFree
  | _, _, .or a b => a.subqueryFree && b.subqueryFree
  | _, _, .not a => a.subqueryFree
  | _, _, .ite c a b => c.subqueryFree && a.subqueryFree && b.subqueryFree
  | _, _, .coalesce a b => a.subqueryFree && b.subqueryFree
  | _, _, .isNull a => a.subqueryFree
  | _, _, .eq a b => a.subqueryFree && b.subqueryFree
  | _, _, .notDistinct a b => a.subqueryFree && b.subqueryFree
  | _, _, .scalar _ _ => false
  | _, _, .quant _ _ _ => false
  | _, _, .opaqueOp _ es => Exprs.subqueryFree es

/-- Whether a list of expressions holds no subquery. -/
def Exprs.subqueryFree : {Γ : Ctx D} → {ts : Schema D} → Exprs D Γ ts → Bool
  | _, _, .nil => true
  | _, _, .cons e es => e.subqueryFree && Exprs.subqueryFree es

end

/-- Whether the rows of a `values` plan hold no subquery. -/
def Rows.subqueryFree {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Bool
  | .nil => true
  | .cons es rs => es.subqueryFree && rs.subqueryFree

mutual

/-- Whether a plan holds neither a dependent join nor a subquery, looking `fuel`
levels of input plans deep and answering `false` where the fuel runs out. -/
def Plan.decorrelated {Γ : Ctx D} : Nat → {s : Schema D} → Plan D Γ s → Bool
  | 0, _, _ => false
  | _ + 1, _, .scan _ | _ + 1, _, .relRef _ => true
  | _ + 1, _, .values rs => rs.subqueryFree
  | n + 1, _, .filter p e => e.subqueryFree && Plan.decorrelated n p
  | n + 1, _, .project p es => es.subqueryFree && Plan.decorrelated n p
  | n + 1, _, .distinct p | n + 1, _, .limit p _ _ _ | n + 1, _, .aggregate p _ _
  | n + 1, _, .window p _ =>
    Plan.decorrelated n p
  | n + 1, _, .join _ l r c => c.subqueryFree && Plan.decorrelated n l && Plan.decorrelated n r
  | n + 1, _, .setOp _ _ l r => Plan.decorrelated n l && Plan.decorrelated n r
  | _ + 1, _, .depJoin _ _ _ _ => false
  | n + 1, _, .letRel b body => Plan.decorrelated n b && Plan.decorrelated n body
  | n + 1, _, .letRec _ base step body =>
    Plan.decorrelated n base && Plan.decorrelated n step && Plan.decorrelated n body
  | n + 1, _, .opaquePlan _ ps => Plans.decorrelated n ps

/-- Whether every plan in a `Plans` list is decorrelated. -/
def Plans.decorrelated {Γ : Ctx D} (n : Nat) : {ss : List (Schema D)} → Plans D Γ ss → Bool
  | _, .nil => true
  | _, .cons p ps => Plan.decorrelated n p && Plans.decorrelated n ps

end

/-- Decorrelate a plan: up to `fuel` steps of `decorrelateStep`, each looking
`fuel` levels deep; `none` when no step fires or any dependent join or subquery
remains (`Plan.decorrelated`). -/
def decorrelate (C : List (Constraint D)) (fuel : Nat) : Rule D := fun p =>
  match Rule.iterate (decorrelateStep C fuel) fuel p with
  | some (q, g) => if Plan.decorrelated fuel q then some (q, g) else none
  | none => none

end Sqlemma

namespace Sqlemma.Examples

variable {D : Dialect}

/-! ## M3.3 target 3: `NOT IN` -/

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

/-! ## M3.4 target 2: a correlated `COUNT(*)` -/

/-- The table `l(k int)` of the M3.4 targets. -/
def tableL : Table Postgres := ⟨"l", [.int]⟩

/-- The table `r(k int, v int)` of the M3.4 targets. -/
def tableR : Table Postgres := ⟨"r", [.int, .int]⟩

/-- `r`'s rows with `r.k = l.k`, for the outer row `l`. -/
def correlatedR : Plan Postgres [.row [.int]] [.int, .int] :=
  .filter (.scan tableR) (.eq (.var (.here .here)) (.var (.there (.here .here))))

/-- `SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k = l.k)` as the
front end builds it (`m3_4_target_plans` in `conformance/src/frontend/tests.rs`): a
filter on `l.k` equal to a scalar subquery (`errorOnMany`) over the projection to
its one column of the scalar aggregate `COUNT(*)` of the empty argument projection
of `r`'s rows with `r.k = l.k`. -/
def countPlan : Plan Postgres [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.eq (.var (.here .here))
        (.scalar .errorOnMany
          (.project
            (.aggregate (.project correlatedR .nil) .scalar
              (.cons ⟨[], .countStar, .nil, false, none, []⟩ .nil))
            (.cons (.var (.here .here)) .nil)))))
    (.cons (.var (.here .here)) .nil)

/-! ## M3.4 target 1: `EXISTS` of an `EXCEPT` -/

/-- `SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k EXCEPT SELECT 10)`
as the front end builds it (`m3_4_target_plans`): a filter on `quant any` with
predicate `TRUE` over a distinct `EXCEPT` of `r.v` for `r`'s rows with `r.k = l.k`
and the one-row `SELECT 10`. -/
def existsExceptPlan : Plan Postgres [] [.int] :=
  .project
    (.filter (.scan tableL)
      (.quant .any
        (.setOp .except false (.project correlatedR (.cons (.var (.here (.there .here))) .nil))
          (.project (.values (.cons .nil .nil)) (.cons (.lit (some (Int64.ofInt 10))) .nil)))
        (.lit (some true))))
    (.cons (.var (.here .here)) .nil)

end Sqlemma.Examples
