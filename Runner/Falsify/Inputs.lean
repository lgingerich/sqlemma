import Runner.Falsify.Check
import Sqlemma.Analyses.Static
import Sqlemma.Core.Subst
import Sqlemma.Rewrite.Subquery

/-!
# Rule falsification: inputs built from corpus nodes

The left-hand sides the registry (`Runner/Falsify/Registry.lean`) runs a rule on
when the corpus rarely contains them, built from each node of a corpus query and
so evaluated on the corpus's own data (`SPEC.md` §9.4). Each builder is meant for
the rules whose left-hand side it builds, and returns nothing at a node it does
not apply to. The ternary partition's instances, a law with no rule, are built
here too (`partitionPairs`).

A builder only shapes inputs: whether a rule fires on one, and so whether its
preconditions hold, is the rule's own decision.
-/

namespace Sqlemma.Runner

variable {D : Dialect}

/-- The Boolean literal `b`. -/
def truthLit {Γ : Ctx D} (b : Bool) : Expr D Γ D.boolTy := .lit (some (D.ofBool b))

/-! ## Predicates, for the expression rules -/

/-- `e AND v` and `v AND e` for the Boolean literal `v`: the left-hand sides of the
`AND` unit (`v = TRUE`) and zero (`v = FALSE`) rules. -/
def conjunctionsWith (v : Bool) : PredicateBuilder D :=
  fun e => [.and e (truthLit v), .and (truthLit v) e]

/-- `e OR v` and `v OR e` for the Boolean literal `v`: the left-hand sides of the
`OR` unit (`v = FALSE`) and zero (`v = TRUE`) rules. -/
def disjunctionsWith (v : Bool) : PredicateBuilder D :=
  fun e => [.or e (truthLit v), .or (truthLit v) e]

/-- `NOT (e OR e IS NULL)`: a left-hand side of De Morgan's `NOT (a OR b)`. -/
def negatedDisjunctions : PredicateBuilder D :=
  fun e => [.not (.or e (.isNull e))]

/-- `CASE` on each literal condition, choosing `e`: `CASE WHEN TRUE THEN e ELSE
NOT e END`, and `CASE WHEN v THEN NOT e ELSE e END` for `v` `FALSE` and `NULL`. -/
def literalConditionals : PredicateBuilder D :=
  fun e => [.ite (truthLit true) e (.not e), .ite (truthLit false) (.not e) e,
    .ite (.lit none) (.not e) e]

/-- `COALESCE(NULL, e)` and `COALESCE(e, NULL)`. -/
def nullCoalesces : PredicateBuilder D :=
  fun e => [.coalesce (.lit none) e, .coalesce e (.lit none)]

/-- `COALESCE(COALESCE(e, NOT e), e IS NULL)`: a left-nested `COALESCE` whose
later arguments are reached exactly where `e` is `NULL`. -/
def nestedCoalesces : PredicateBuilder D :=
  fun e => [.coalesce (.coalesce e (.not e)) (.isNull e)]

/-! ## Filters -/

/-- Two predicates to stack from a corpus predicate `e`, for the filter
commutation rules: the two conjuncts of `e` in both orders when `e` is a
conjunction, and `e` with `e IS NOT NULL` in both orders. -/
def commPairs {Γ : Ctx D} (e : Expr D Γ D.boolTy) : List (Expr D Γ D.boolTy × Expr D Γ D.boolTy) :=
  (match e with
    | .and x y => [(x, y), (y, x)]
    | _ => []) ++ [(e, .not (.isNull e)), (.not (.isNull e), e)]

/-- At `filter p e`, `p` filtered by each pair of `commPairs e`, stacked. -/
def stackedFilters : LhsBuilder D
  | _, .filter p e => (commPairs e).map fun (a, b) => ⟨_, .filter (.filter p a) b⟩
  | _, _ => []

/-- At any node `p`, `σ[TRUE](p)`. -/
def trueFilters : LhsBuilder D
  | _, p => [⟨_, .filter p (truthLit true)⟩]

/-- At any node `p`, `σ[FALSE](p)` and `σ[NULL](p)`. -/
def rejectingFilters : LhsBuilder D
  | _, p => [⟨_, .filter p (truthLit false)⟩, ⟨_, .filter p (.lit none)⟩]

/-- At `filter p e`, `e` over the `UNION ALL` of `p` with itself and of `p` with
its rows where `e` is not `TRUE`. -/
def filteredUnions : LhsBuilder D
  | _, .filter p e =>
    [⟨_, .filter (.setOp .union true p p) e⟩,
      ⟨_, .filter (.setOp .union true p (.filter p (.not e))) e⟩]
  | _, _ => []

/-- Predicates over the rows of a plan of schema `s`, to stack above a join:
`c₀ IS NULL` and `NOT c₀ IS NULL` on its first column, and its own predicate when
the plan is a filter. -/
def sidePredicates : {s : Schema D} → Plan D [] s → List (Expr D [.row s] D.boolTy)
  | s, p =>
    let own : List (Expr D [.row s] D.boolTy) := match p with
      | .filter _ e => [e]
      | _ => []
    let first : List (Expr D [.row s] D.boolTy) := match s with
      | [] => []
      | _ :: _ => [.isNull (.var (.here .here)), .not (.isNull (.var (.here .here)))]
    first ++ own

/-- At an inner join `l ⋈[c] r`, the join filtered by each predicate of
`sidePredicates` of `l` (when `left`) or of `r` (otherwise), renamed to the
join's schema: the left-hand sides of the filter pushdown below one input, and,
with both inputs, of moving a filter into the join's condition, from the corpus's
own joins and data. -/
def filteredJoins (left : Bool) : LhsBuilder D
  | _, .join .inner (a := a) (b := b) l r c =>
    if left then
      (sidePredicates l).map fun e =>
        ⟨_, .filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inl (b := b))))⟩
    else
      (sidePredicates r).map fun e =>
        ⟨_, .filter (.join .inner l r c) (e.rename (Ren.mapHead (Col.inr (a := a))))⟩
  | _, _ => []

/-- At `filter p e`, the same filter over `distinct p`: the left-hand side of the
filter pushdown below `distinct`, from the corpus's own filters and data. -/
def filteredDistincts : LhsBuilder D
  | _, .filter p e => [⟨_, .filter (.distinct p) e⟩]
  | _, _ => []

/-- Predicates over a row of schema `s`, to stack above a `project`: `c₀ IS NULL`,
`NOT c₀ IS NULL`, `c₀ = c₀` and `c₀ IS NOT DISTINCT FROM c₀` on its first column.
Pushed below the `project`, each reads the first projected expression, so an
expression that can fail is evaluated on the rows the filter sees. -/
def projectedPredicates : (s : Schema D) → List (Expr D [.row s] D.boolTy)
  | [] => []
  | _ :: _ =>
    let c := Expr.var (.here .here)
    [.isNull c, .not (.isNull c), .eq c c, .notDistinct c c]

/-- At `project p es`, the projection filtered by each predicate of
`projectedPredicates`: the left-hand sides of the filter pushdown below `project`,
from the corpus's own projections and data. -/
def filteredProjects : LhsBuilder D
  | _, .project p es => (projectedPredicates _).map fun e => ⟨_, .filter (.project p es) e⟩
  | _, _ => []

/-- The ternary partition law at a node `filter p e` (`filter_partition`): the
`UNION ALL` of `p`'s rows where `e` is true, false and `NULL` (the original)
against `p` (the rewritten); none at any other node.
* `requireErrorFree`: require `e.errorFree` (`filter_partition_refines`);
* `requireDet`: also require `e.deterministic` and `p.deterministic`
  (`filter_partition_equiv`). -/
def partitionPairs (requireErrorFree requireDet : Bool) :
    {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u)
  | _, .filter p e =>
    if !e.terminates || (requireErrorFree && !e.errorFree) ||
        (requireDet && !(e.deterministic && p.deterministic))
    then []
    else [⟨_, .setOp .union true (.setOp .union true (.filter p e) (.filter p (.not e)))
      (.filter p (.isNull e)), p⟩]
  | _, _ => []

/-! ## Projections -/

/-- At any node `p`, the identity projection of `p`. -/
def identityProjects : LhsBuilder D
  | _, p => [⟨_, .project p (Exprs.ofCols (Cols.id _))⟩]

/-- Outer expression lists over a row of schema `s`, each with its own output
schema, to stack above a `project` node for the fusion and pruning rules: the
column lists `c₀, …, cₙ` (the identity), `c₁, …, cₙ` (the first column dropped),
`c₀` (only the first kept) and `c₀, c₀, …, cₙ` (the first duplicated), and the
non-column list `c₀ IS NULL, COALESCE(c₀, c₀)`, which reads `c₀` once in a lazy
position. A projected expression that can fail is then dropped, kept, read twice
or read lazily. -/
def outerLists : (s : Schema D) → List (Σ u, Exprs D [.row s] u)
  | [] => [⟨_, Exprs.ofCols (Cols.id [])⟩]
  | t :: s =>
    let c : Expr D [.row (t :: s)] t := .var (.here .here)
    [⟨_, Exprs.ofCols (Cols.id (t :: s))⟩,
      ⟨_, Exprs.ofCols ((Cols.id s).map .there)⟩,
      ⟨_, Exprs.ofCols (.cons .here .nil)⟩,
      ⟨_, Exprs.ofCols (.cons .here (Cols.id (t :: s)))⟩,
      ⟨_, .cons (.isNull c) (.cons (.coalesce c c) .nil)⟩]

/-- At `project p es`, the projection under each list of `outerLists`: the
left-hand sides of projection fusion and pruning, from the corpus's own
projections and data. -/
def stackedProjects : LhsBuilder D
  | _, .project p es => (outerLists _).map fun ⟨_, es₂⟩ => ⟨_, .project (.project p es) es₂⟩
  | _, _ => []

/-- At `project p es`, the same projection over `p ∪ p`: the left-hand side of
pushing a projection through `UNION ALL`. -/
def projectedUnions : LhsBuilder D
  | _, .project p es => [⟨_, .project (.setOp .union true p p) es⟩]
  | _, _ => []

/-! ## Joins and outer joins -/

/-- At an inner join `l ⋈[c] r`, the same join on `FALSE` and on `NULL`: the
left-hand sides of `joinFalse`, from the corpus's own joins and data. -/
def rejectingJoins : LhsBuilder D
  | _, .join .inner l r _ =>
    [⟨_, .join .inner l r (truthLit false)⟩, ⟨_, .join .inner l r (.lit none)⟩]
  | _, _ => []

/-- At an inner join `l ⋈[c] r`, the same join on conditions with an extra
conjunct, in both orders: `c` itself, `c IS NULL`, and each input's own predicate
when it is a filter, read on the join's columns. These are the left-hand sides of
the condition split, from the corpus's own joins and data; with `c IS NULL` the
split-off conjunct is evaluated on pairs the other rejects. -/
def conjoinedJoins : LhsBuilder D
  | _, .join .inner (a := a) (b := b) l r c =>
    let own : List (Expr D [.row (a ++ b)] D.boolTy) :=
      (match l with
        | .filter _ e => [e.rename (Ren.mapHead (Col.inl (b := b)))]
        | _ => []) ++
      (match r with
        | .filter _ e => [e.rename (Ren.mapHead (Col.inr (a := a)))]
        | _ => [])
    ([c, .isNull c] ++ own).flatMap fun e =>
      [⟨_, .join .inner l r (.and c e)⟩, ⟨_, .join .inner l r (.and e c)⟩]
  | _, _ => []

/-- Build null-rejecting filters over a `LEFT JOIN` on right column `0`. -/
def leftOuterPreds {a : Schema D} : {b : Schema D} → Plan D [] a → Plan D [] b →
    Expr D [.row (a ++ b)] D.boolTy → List (Σ u, Plan D [] u)
  | [], _, _, _ => []
  | _ :: b', l, r, c =>
    let cr : Expr D [.row (a ++ (_ :: b'))] _ := .var (.here (Col.inr (a := a) .here))
    let base : List (Expr D [.row (a ++ (_ :: b'))] D.boolTy) := [.not (.isNull cr), .eq cr cr]
    let extra : List (Expr D [.row (a ++ (_ :: b'))] D.boolTy) := match l with
      | .filter _ le => [.and (.not (.isNull cr)) (le.rename (Ren.mapHead (Col.inl (b := _ :: b'))))]
      | _ => []
    (base ++ extra).map fun e => ⟨_, .filter (.join .left l r c) e⟩

/-- Build null-rejecting filters over a `FULL JOIN` on left column `0`. -/
def fullOuterPreds {b : Schema D} : {a : Schema D} → Plan D [] a → Plan D [] b →
    Expr D [.row (a ++ b)] D.boolTy → List (Σ u, Plan D [] u)
  | [], _, _, _ => []
  | _ :: a', l, r, c =>
    let cl : Expr D [.row ((_ :: a') ++ b)] _ := .var (.here (Col.inl (b := b) .here))
    let base : List (Expr D [.row ((_ :: a') ++ b)] D.boolTy) := [.not (.isNull cl), .eq cl cl]
    let extra : List (Expr D [.row ((_ :: a') ++ b)] D.boolTy) := match r with
      | .filter _ re => [.and (.not (.isNull cl)) (re.rename (Ren.mapHead (Col.inr (a := _ :: a'))))]
      | _ => []
    (base ++ extra).map fun e => ⟨_, .filter (.join .full l r c) e⟩

/-- At any join `l ⋈[c] r`, build a `LEFT` or `FULL` outer join filtered by a
predicate rejecting `NULL` on the right (for `left`) or left (for `full`), plus
a conjunction with the other side's own filter predicate when present (exercising
error-bearing predicates too). -/
def filteredOuterJoins (kind : JoinKind) : LhsBuilder D
  | _, .join _ l r c =>
    match kind with
    | .left => leftOuterPreds l r c
    | .full => fullOuterPreds l r c
    | .inner | .semi | .anti | .antiNA | .mark | .mark2 | .single => []
  | _, _ => []

/-- Build an equi-join elimination LHS for a 1-column plan `p`: `π[l](p ⟕[l.0 = r.0] δ(p))`. -/
def singleColEquiLeftJoin : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u)
  | [t], p =>
    let eq0 : Expr D [.row ([t] ++ [t])] D.boolTy :=
      .eq (.var (.here (Col.inl (b := [t]) .here))) (.var (.here (Col.inr (a := [t]) .here)))
    let projLeft : Exprs D [.row ([t] ++ [t])] [t] :=
      Exprs.ofCols ((Cols.id [t]).map (Col.inl (b := [t])))
    [⟨_, .project (.join .left p (.distinct (.limit p [] (some 4) 0)) eq0) projLeft⟩]
  | _, _ => []

/-- Left-hand sides for `leftJoinElimUnique []`: at any plan `p`, a left join
with a 1-row `limit` on `TRUE` projected onto left columns (and for 1-column
plans, a left join with `distinct p` on `l.0 = r.0`), plus at any join `l ⋈[c] r`,
a left join with `limit r [] (some 1) 0` on `c` projected onto `l`. -/
def eliminableLeftJoins : LhsBuilder D
  | s, p =>
    let projLeft {a b : Schema D} : Exprs D [.row (a ++ b)] a :=
      Exprs.ofCols ((Cols.id a).map (Col.inl (b := b)))
    let oneRow := ⟨_, .project (.join .left p (.limit p [] (some 1) 0) (truthLit true)) projLeft⟩
    let equi := singleColEquiLeftJoin p
    let fromJoin : List (Σ u, Plan D [] u) := match p with
      | .join _ l r c =>
        [⟨_, .project (.join .left l (.limit r [] (some 1) 0) c) projLeft⟩]
      | _ => []
    oneRow :: equi ++ fromJoin

/-! ## Set operations and `distinct` -/

/-- At any node `p`, `UNION ALL`s built from it: `p ∪ ∅`, `∅ ∪ p`, `p ∪ p`, and,
at `filter q e`, `p ∪ q`, so that the two inputs differ. The left-hand sides of
the `UNION ALL` commutation and empty identity, from the corpus's own nodes and
data. -/
def unionsOf : LhsBuilder D
  | _, p =>
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp .union true p q]
      | _ => []
    let base : List (Plan D [] _) :=
      [.setOp .union true p (.values .nil), .setOp .union true (.values .nil) p,
        .setOp .union true p p]
    (base ++ own).map (⟨_, ·⟩)

/-- At any node `p`, a left-nested `UNION ALL` of three inputs: `(p ∪ ∅) ∪ p`, and,
at `filter q e`, `(p ∪ q) ∪ p`, and at `l ∪ r`, `(l ∪ r) ∪ l`. The left-hand sides
of `UNION ALL` reassociation, from the corpus's own nodes and data. -/
def leftNestedUnions : LhsBuilder D
  | _, p =>
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp .union true (.setOp .union true p q) p]
      | .setOp .union true l _ => [.setOp .union true p l]
      | _ => []
    (.setOp .union true (.setOp .union true p (.values .nil)) p :: own).map (⟨_, ·⟩)

/-- Cap a node to at most 8 rows via `limit` while preserving its schema, errors,
`NULL`s and duplicates, so quadratic set-op / aggregate `@lhs` builders stay fast on
100- and 1000-row corpus tables. -/
def capRows {s : Schema D} (p : Plan D [] s) : Plan D [] s :=
  .limit p [] (some 8) 0

/-- At any node `p`, `setOp op all` with itself and (at a filter) with its input. -/
def setOpsOf (op : SetOp) (all : Bool) : LhsBuilder D
  | _, p =>
    let p' := capRows p
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp op all p' (capRows q)]
      | _ => []
    (.setOp op all p' p' :: own).map (⟨_, ·⟩)

/-- At any node `p`, `setOp op all` with itself for the self-idempotence and
self-cancellation rules: capped (`capRows p`, nondeterministic, exercising `.refines`
and `.refinesRemoveErr`), plus uncapped on small bounded nodes (`values`, a projection
over `values`, or a scalar aggregate) so deterministic inputs also exercise `.equiv`. -/
def selfSetOpsOf (op : SetOp) (all : Bool) : LhsBuilder D
  | _, p =>
    let p' := capRows p
    let small : List (Plan D [] _) := match p with
      | .values _ | .project (.values _) _ | .aggregate _ .scalar _ => [.setOp op all p p]
      | _ => []
    (.setOp op all p' p' :: small).map (⟨_, ·⟩)

/-- At any node `p`, left-nested `setOp op all` of three inputs. -/
def leftNestedSetOps (op : SetOp) (all : Bool) : LhsBuilder D
  | _, p =>
    let p' := capRows p
    let own : List (Plan D [] _) := match p with
      | .filter q _ => [.setOp op all (.setOp op all p' (capRows q)) p']
      | _ => []
    (.setOp op all (.setOp op all p' (.values .nil)) p' :: own).map (⟨_, ·⟩)

/-- At any node `p`, `setOp op all` with an empty `values` on either side. -/
def setOpEmptyOf (op : SetOp) (all : Bool) : LhsBuilder D
  | _, p =>
    let p' := capRows p
    [⟨_, .setOp op all p' (.values .nil)⟩, ⟨_, .setOp op all (.values .nil) p'⟩]

/-- At any node `p`, `EXCEPT ALL` and `EXCEPT DISTINCT` with an empty right input. -/
def exceptRightEmptyOf : LhsBuilder D
  | _, p =>
    let p' := capRows p
    [⟨_, .setOp .except true p' (.values .nil)⟩, ⟨_, .setOp .except false p' (.values .nil)⟩]

/-- At any node `p`, `EXCEPT ALL` and `EXCEPT DISTINCT` with an empty left input. -/
def exceptLeftEmptyOf : LhsBuilder D
  | _, p =>
    let p' := capRows p
    [⟨_, .setOp .except true (.values .nil) p'⟩, ⟨_, .setOp .except false (.values .nil) p'⟩]

/-- At any node `p`, `δ(δ(p))`. -/
def doubleDistincts : LhsBuilder D
  | _, p => [⟨_, .distinct (.distinct p)⟩]

/-- At a `values` node, `δ` of it; the rule over it fires when it has at most one
row. -/
def distinctOverValues : LhsBuilder D
  | _, .values rs => [⟨_, .distinct (.values rs)⟩]
  | _, _ => []

/-- At any node `p`, `distinct` over a plan with a unique key (`limit 1`, or `p`
itself when `p` is already `distinct`, `aggregate`, or `UNION DISTINCT`). -/
def distinctOverUnique : LhsBuilder D
  | _, p =>
    let own : List (Plan D [] _) := match p with
      | .distinct _ => [.distinct p]
      | .aggregate _ _ _ => [.distinct p]
      | .setOp .union false _ _ => [.distinct p]
      | _ => []
    (.distinct (.limit p [] (some 1) 0) :: own).map (⟨_, ·⟩)

/-! ## Aggregates -/

/-- Mark every aggregate call in `aggs` as `DISTINCT`. -/
def markDistinct {s : Schema D} : {as : Schema D} → AggCalls D s as → AggCalls D s as
  | _, .nil => .nil
  | _, .cons c cs => .cons { c with distinct := true } (markDistinct cs)

/-- Build filters over a grouped aggregate on its first grouping key `k₀`. -/
def aggKeyFilters {s as : Schema D} (p : Plan D [] s) (aggs : AggCalls D s as) :
    {ks : Schema D} → Cols s ks → List (Σ u, Plan D [] u)
  | [], _ => []
  | _ :: ks', cols =>
    let k0 : Expr D [.row ((_ :: ks') ++ as)] _ := .var (.here (Col.inl (b := as) .here))
    [.isNull k0, .not (.isNull k0), .eq k0 k0].map fun e =>
      ⟨_, .filter (.aggregate p (.keys cols) aggs) e⟩

/-- At a grouped `aggregate p (.keys cols) aggs`, filters on the first grouping
key: `k₀ IS NULL`, `k₀ IS NOT NULL`, `k₀ = k₀`. -/
def filteredAggregates : LhsBuilder D
  | _, .aggregate p (.keys cols) aggs => aggKeyFilters p aggs cols
  | _, _ => []

/-- At any node `p`, a key-only grouped aggregate over a 1-row `limit` of `p`
(and over `distinct p`). -/
def keyOnlyAggregates : LhsBuilder D
  | s, p =>
    [⟨_, .aggregate (.limit p [] (some 1) 0) (.keys (Cols.id s)) .nil⟩,
      ⟨_, .aggregate (.distinct (capRows p)) (.keys (Cols.id s)) .nil⟩]

/-- At any `aggregate p _ aggs`, group by all input columns over `limit p [] (some 1) 0`
(and over `distinct p`) with all calls marked `DISTINCT`, exercising
`aggUniqueSimplify []` on every corpus aggregate call. -/
def uniqueAggregates : LhsBuilder D
  | _, .aggregate (s := s) p _ aggs =>
    [⟨_, .aggregate (.limit p [] (some 1) 0) (.keys (Cols.id s)) (markDistinct aggs)⟩,
      ⟨_, .aggregate (.distinct p) (.keys (Cols.id s)) (markDistinct aggs)⟩]
  | _, _ => []

/-- At any `aggregate p g aggs`, mark all calls `DISTINCT`, exercising
`aggDupInsensitiveDrop` on corpus `MIN`/`MAX` calls. -/
def distinctAggregates : LhsBuilder D
  | _, .aggregate p g aggs => [⟨_, .aggregate p g (markDistinct aggs)⟩]
  | _, _ => []

/-! ## Limits -/

/-- The sort key on column 0 (`ASC NULLS LAST`), if the schema is non-empty. -/
def firstSortKey : (s : Schema D) → List (SortKey s)
  | [] => []
  | t :: _ => [{ ty := t, col := .here, desc := false, nullsFirst := false }]

/-- At any node `p`, `LIMIT 0` with offset 0 and offset 2. -/
def zeroLimits : LhsBuilder D
  | _, p => [⟨_, .limit p [] (some 0) 0⟩, ⟨_, .limit p [] (some 0) 2⟩]

/-- At any node `p`, vacuous `LIMIT NONE OFFSET 0` (unsorted and sorted on `c₀`). -/
def vacuousLimits : LhsBuilder D
  | s, p =>
    let sorted : List (Plan D [] s) := match firstSortKey s with
      | [] => []
      | ks => [.limit p ks none 0]
    (.limit p [] none 0 :: sorted).map (⟨_, ·⟩)

/-- At `project p es`, inner `limit`s over it (unsorted and sorted on `c₀`). -/
def limitedProjects : LhsBuilder D
  | ts, .project p es =>
    let sorted : List (Plan D [] ts) := match firstSortKey ts with
      | [] => []
      | ks => [.limit (.project p es) ks (some 2) 1]
    (.limit (.project p es) [] (some 2) 1 :: sorted).map (⟨_, ·⟩)
  | _, _ => []

/-- At any node `p`, `LIMIT 2 OFFSET 1` over `UNION ALL` (sorted on `c₀` when
non-empty). -/
def limitedUnions : LhsBuilder D
  | s, p =>
    let ks := firstSortKey s
    let own : List (Plan D [] s) := match p with
      | .filter q _ => [.limit (.setOp .union true p q) ks (some 2) 1]
      | _ => []
    (.limit (.setOp .union true p p) ks (some 2) 1 :: own).map (⟨_, ·⟩)

/-! ## Subqueries and dependent joins -/

/-- At `filter p e` whose predicate has `quant any q c` in a strict position
(`Expr.extractSub`, which also returns `quant all q c` as `quant any q (NOT c)`),
`p` filtered by `quant any q c`, `quant all q c` and their negations: the four
forms `filterQuantToDepJoin` rewrites. -/
def quantFilters : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q c, _⟩ =>
      [⟨_, .filter p (.quant .any q c)⟩, ⟨_, .filter p (.not (.quant .any q c))⟩,
        ⟨_, .filter p (.quant .all q c)⟩, ⟨_, .filter p (.not (.quant .all q c))⟩]
    | _ => []
  | _, _ => []

/-- At `filter p e` whose predicate has a subquery in a strict position, `p`
filtered by `e AND TRUE` and `p` projected to `e`: a subquery under an operator
of a filter, and one in a `project` list, for `subqueryToDepJoin`. -/
def subqueryNodes : LhsBuilder D
  | _, .filter p e =>
    if (Expr.extractSub e).isSome then
      [⟨_, .filter p (.and e (truthLit true))⟩, ⟨_, .project p (.cons e .nil)⟩]
    else []
  | _, _ => []

/-- Every dependent join kind. -/
def allDepKinds : List DepKind := [.inner, .left, .semi, .anti, .antiNA, .mark, .mark2, .single]

/-- The dependent join of kind `k` of `p` with `q` on `c`, and, when `q` does not
read `p`'s row (`Plan.strengthen`), the `join` of the same kind. -/
def joinsOfKind {s b : Schema D} (p : Plan D [] s) (q : Plan D [.row s] b)
    (c : Expr D [.row (s ++ b)] D.boolTy) (k : DepKind) : List (Σ u, Plan D [] u) :=
  ⟨_, .depJoin k p q c⟩ ::
    match q.strengthen with
    | some q' => [⟨_, .join k.toJoin p q' c⟩]
    | none => []

/-- At `filter p e` whose predicate has a subquery over `q` in a strict position,
the dependent joins of `p` with `q` of every kind, and the joins where `q` does
not read `p`'s row (`joinsOfKind`): on `TRUE`, and for `quant any q c` also on `c`
read over the joined row. The left-hand sides of the dependent-join rules. -/
def dependentJoins : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q c, _⟩ =>
      allDepKinds.flatMap fun k =>
        joinsOfKind p q (c.rename Ren.merge) k ++ joinsOfKind p q (truthLit true) k
    | some ⟨_, .scalar _ q, _⟩ => allDepKinds.flatMap (joinsOfKind p q (truthLit true))
    | _ => []
  | _, _ => []

/-- The dependent join of kind `k` of `p` with `q` on `c`, and, when `q` is a
projection, with the projection's input on `TRUE`: a right side with a
projection at its top, and one with what a subquery's `SELECT` list sits on (a
filter for a correlated `WHERE`) at its top. -/
def depJoinsBelow {s b : Schema D} (p : Plan D [] s) (q : Plan D [.row s] b)
    (c : Expr D [.row (s ++ b)] D.boolTy) (k : DepKind) : List (Σ u, Plan D [] u) :=
  ⟨_, .depJoin k p q c⟩ ::
    match q with
    | .project q' _ => [⟨_, .depJoin k p q' (truthLit true)⟩]
    | _ => []

/-- At `filter p e` whose predicate has a subquery over `q` in a strict position,
the dependent joins of `p` with `q`, and with the input of a projection at `q`'s
top, of every kind (`depJoinsBelow`): the left-hand sides of the rules that push
a dependent join down. -/
def pushableDepJoins : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q c, _⟩ => allDepKinds.flatMap (depJoinsBelow p q (c.rename Ren.merge))
    | some ⟨_, .scalar _ q, _⟩ => allDepKinds.flatMap (depJoinsBelow p q (truthLit true))
    | _ => []
  | _, _ => []

/-- The `inner` dependent joins of `p`'s distinct rows on `TRUE` with `q` and with
the input of a projection at `q`'s top (a subquery's `SELECT` list sits on its
aggregate, and `depJoinProject` lifts it out first). -/
def domainDepJoinsOf {s b : Schema D} (p : Plan D [] s) (q : Plan D [.row s] b) :
    List (Σ u, Plan D [] u) :=
  ⟨_, .depJoin .inner (.distinct p) q (truthLit true)⟩ ::
    match q with
    | .project q' _ => [⟨_, .depJoin .inner (.distinct p) q' (truthLit true)⟩]
    | _ => []

/-- At `filter p e` or `project p es` with a scalar subquery over `q` in a strict
position, `domainDepJoinsOf p q`: the left-hand sides of `depJoinAggregate` when
`q` is a scalar aggregate, in the shape the domain of `depJoinDomain` gives it. -/
def domainDepJoins : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .scalar _ q, _⟩ => domainDepJoinsOf p q
    | _ => []
  | _, .project p es =>
    match Exprs.extractSub es with
    | some ⟨_, .scalar _ q, _⟩ => domainDepJoinsOf p q
    | _ => []
  | _, _ => []

/-- The six set operations: `UNION`, `INTERSECT` and `EXCEPT`, each `ALL` and not. -/
def allSetOps : List (SetOp × Bool) :=
  [(.union, true), (.union, false), (.intersect, true), (.intersect, false), (.except, true),
    (.except, false)]

/-- Set operations of a subquery's plan `q` with a second branch, since the corpus
has few correlated set operations of its own: every set operation of `q` with
itself, with no rows on either side, and with its first row (`LIMIT 1`). -/
def setOpsWith {Γ : Ctx D} {b : Schema D} (q : Plan D Γ b) : List (Plan D Γ b) :=
  allSetOps.flatMap fun (op, all) =>
    [.setOp op all q q, .setOp op all q (.values .nil), .setOp op all (.values .nil) q,
      .setOp op all q (.limit q [] (some 1) 0)]

/-- The `inner` dependent joins on `TRUE` of `p`'s distinct rows with each set
operation of `setOpsWith q`. -/
def setOpDepJoinsOf {s b : Schema D} (p : Plan D [] s) (q : Plan D [.row s] b) :
    List (Σ u, Plan D [] u) :=
  (setOpsWith q).map fun r => ⟨_, .depJoin .inner (.distinct p) r (truthLit true)⟩

/-- At `filter p e` or `project p es` with a subquery over `q` in a strict position,
`setOpDepJoinsOf p q`: the left-hand sides of `depJoinSetOp`, in the shape the
domain of `depJoinDomain` gives them. -/
def setOpDepJoins : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q _, _⟩ => setOpDepJoinsOf p q
    | some ⟨_, .scalar _ q, _⟩ => setOpDepJoinsOf p q
    | _ => []
  | _, .project p es =>
    match Exprs.extractSub es with
    | some ⟨_, .quant .any q _, _⟩ => setOpDepJoinsOf p q
    | some ⟨_, .scalar _ q, _⟩ => setOpDepJoinsOf p q
    | _ => []
  | _, _ => []

/-- At `filter p e` whose predicate has `quant any q c` in a strict position, `p`
filtered by `quant any r c` for each set operation `r` of `setOpsWith q`: queries of
the shape of `SPEC.md` §12's target 1, for `decorrelate`. -/
def setOpQuantFilters : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q c, _⟩ => (setOpsWith q).map fun r => ⟨_, .filter p (.quant .any r c)⟩
    | _ => []
  | _, _ => []

/-- At `filter p e` or `project p es` with a subquery over `q` in a strict position,
the `inner` dependent join on `TRUE` of `p`'s distinct rows with `DISTINCT q`:
the left-hand side of `depJoinDistinct`, in the shape the domain of
`depJoinDomain` gives it. -/
def distinctDepJoins : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q _, _⟩ => [⟨_, .depJoin .inner (.distinct p) (.distinct q) (truthLit true)⟩]
    | some ⟨_, .scalar _ q, _⟩ => [⟨_, .depJoin .inner (.distinct p) (.distinct q) (truthLit true)⟩]
    | _ => []
  | _, .project p es =>
    match Exprs.extractSub es with
    | some ⟨_, .quant .any q _, _⟩ => [⟨_, .depJoin .inner (.distinct p) (.distinct q) (truthLit true)⟩]
    | some ⟨_, .scalar _ q, _⟩ => [⟨_, .depJoin .inner (.distinct p) (.distinct q) (truthLit true)⟩]
    | _ => []
  | _, _ => []

/-- At `filter p e` whose predicate has `quant any q c` in a strict position, `p`
filtered by `quant any (DISTINCT q) c`: correlated `DISTINCT` subqueries, for
`decorrelate`. -/
def distinctSubFilters : LhsBuilder D
  | _, .filter p e =>
    match Expr.extractSub e with
    | some ⟨_, .quant .any q c, _⟩ => [⟨_, .filter p (.quant .any (.distinct q) c)⟩]
    | _ => []
  | _, _ => []

/-- A Boolean of a subquery's row and the outer row, at `filter p e` whose
predicate has a subquery over `q` in a strict position: the quantifier's predicate
`c` for `quant any q c`, and otherwise the filter's predicate `e`, which reads the
outer row only. -/
def subqueryPred {s : Schema D} (e : Expr D [.row s] D.boolTy) :
    Option (Σ b', Plan D [.row s] b' × Expr D [.row b', .row s] D.boolTy) :=
  match Expr.extractSub e with
  | some ⟨_, .quant .any q c, _⟩ => some ⟨_, q, c⟩
  | some ⟨_, .scalar _ q, _⟩ => some ⟨_, q, e.rename (Ren.weaken [.row s] (.row _))⟩
  | _ => none

/-- At `filter p e` whose predicate has a subquery over `q` in a strict position,
with `c` the predicate `subqueryPred` gives: the `inner` dependent joins of `p` with
the computing projection `π[c](q)`, on `TRUE` and on the computed column; of `p`
with `q ⋈ p` and `p ⋈ q` (`p` read again, uncorrelated, on the right and on the
left), on `TRUE` and on `c` read over the join's row (a `JOIN … ON` reading the
outer row), and with `q ⋈[c] (p LIMIT 1)` (an uncorrelated input that is not
deterministic, for `depJoinJoin`'s `Refines`); and of `p` with the one-row
`VALUES (e)`, on `TRUE` and on its column.
The left-hand sides of `depJoinProjectExprs`, `depJoinJoin` and `depJoinValues`. -/
def innerDepJoins : LhsBuilder D
  | _, .filter (s := s) p e =>
    match subqueryPred e with
    | some ⟨b, q, c⟩ =>
      let pUp : Plan D [.row s] s := p.rename (Ren.weaken [] (.row s))
      let onJoin : Expr D [.row (b ++ s), .row s] D.boolTy := c.rename (Ren.mapHead Col.inl)
      [⟨_, .depJoin .inner p (.project q (.cons c .nil)) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.project q (.cons c .nil)) (.var (.here (Col.inr .here)))⟩,
        ⟨_, .depJoin .inner p (.join .inner q pUp (truthLit true)) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.join .inner q pUp onJoin) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.join .inner pUp q (truthLit true)) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.join .inner q (.limit pUp [] (some 1) 0) onJoin) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.values (.cons (.cons e .nil) .nil)) (truthLit true)⟩,
        ⟨_, .depJoin .inner p (.values (.cons (.cons e .nil) .nil)) (.var (.here (Col.inr .here)))⟩]
    | none => []
  | _, _ => []

/-- At `filter p e` whose predicate has a subquery over `q` in a strict position,
with `c` the predicate `subqueryPred` gives: `p` filtered by `EXISTS` over `q ⋈[c] p`
(a correlated `JOIN … ON`), by `TRUE IN (SELECT c FROM q)` (a computing `SELECT`
list) and by `TRUE IN (VALUES (e))` (a correlated `VALUES`), for `decorrelate`. -/
def innerSubFilters : LhsBuilder D
  | _, .filter (s := s) p e =>
    match subqueryPred e with
    | some ⟨b, q, c⟩ =>
      let pUp : Plan D [.row s] s := p.rename (Ren.weaken [] (.row s))
      let onJoin : Expr D [.row (b ++ s), .row s] D.boolTy := c.rename (Ren.mapHead Col.inl)
      [⟨_, .filter p (.quant .any (.join .inner q pUp onJoin) (truthLit true))⟩,
        ⟨_, .filter p (.quant .any (.project q (.cons c .nil)) (.var (.here .here)))⟩,
        ⟨_, .filter p (.quant .any (.values (.cons (.cons e .nil) .nil)) (.var (.here .here)))⟩]
    | none => []
  | _, _ => []

/-! ## CTEs (`letRel`), window functions (`window`), and recursive CTEs (`letRec`) -/

/-- At any node `p`, `letRel p (relRef .here)` for `letRelId`. -/
def letRelIds : LhsBuilder D
  | _, p => [⟨_, .letRel p (.relRef .here)⟩]

/-- At any node `p`, `letRel p (values .nil)` for `letRelUnused`. -/
def letRelUnuseds : LhsBuilder D
  | s, p => [⟨_, .letRel p (.values .nil : Plan D [.rel s] s)⟩]

/-- At any node `p`, both a strict-use (`filter (relRef .here) TRUE`) and a
non-strict-use (`values .nil`) `letRel` for `letRelInline`. -/
def letRelInlines : LhsBuilder D
  | s, p =>
    [ ⟨_, .letRel p (.filter (.relRef .here) (truthLit true))⟩
    , ⟨_, .letRel p (.values .nil : Plan D [.rel s] s)⟩ ]

/-- At any node `p`, `letRel (letRel p (relRef .here)) (relRef .here)` for `letRelAssoc`. -/
def letRelAssocs : LhsBuilder D
  | _, p => [⟨_, .letRel (.letRel p (.relRef .here)) (.relRef .here)⟩]

/-- At `filter p e`, `filter (letRel p (relRef .here)) e` for `filterPushLetRel`. -/
def filteredLetRels : LhsBuilder D
  | _, .filter p e => [⟨_, .filter (.letRel p (.relRef .here)) e⟩]
  | _, _ => []

/-- At `project p es`, `project (letRel p (relRef .here)) es` for `projectPushLetRel`. -/
def projectedLetRels : LhsBuilder D
  | _, .project p es => [⟨_, .project (.letRel p (.relRef .here)) es⟩]
  | _, _ => []

/-- `row_number() OVER (PARTITION BY pcols)` over schema `s`. -/
def rnWinCall {s pks : Schema D} (pcols : Cols s pks) : WinCall D s D.rankTy :=
  ⟨.rowNumber, pks, pcols, [], .rows .unboundedPreceding .currentRow⟩

/-- Lift aggregate calls over `s` to window calls partitioned by `pcols`, so
fallible corpus aggregates (such as `sumR`) also exercise `.refinesRemoveErr`
on window rules. -/
def aggCallsToWinCalls {s pks : Schema D} (pcols : Cols s pks) :
    {as : Schema D} → AggCalls D s as → WinCalls D s as
  | _, .nil => .nil
  | _, .cons c cs =>
    .cons ⟨.agg c.op c.argCols c.filter, pks, pcols, [],
      .rows .unboundedPreceding .unboundedFollowing⟩ (aggCallsToWinCalls pcols cs)

/-- At any node `p`, `window p .nil` for `windowNil`. -/
def nilWindows : LhsBuilder D
  | _, p => [⟨_, .window p .nil⟩]

/-- At any node `p`, `window (values .nil) [row_number()]` for `windowEmpty`. -/
def emptyWindows : LhsBuilder D
  | s, _ => [⟨_, .window (.values .nil : Plan D [] s) (.cons (rnWinCall .nil) .nil)⟩]

/-- At any node `p`, a projection of input columns over `window (capRows p) [row_number()]`,
and at `aggregate q _ aggs`, also over `window (capRows q) (aggCallsToWinCalls .nil aggs)`,
for `projectDropWindow`. -/
def projectedWindows : LhsBuilder D
  | s, p =>
    let base : Σ u, Plan D [] u :=
      ⟨_, .project (.window (capRows p) (.cons (rnWinCall .nil) .nil))
        (Exprs.ofCols ((Cols.id s).map (Col.inl (b := [D.rankTy]))))⟩
    let fromAgg : List (Σ u, Plan D [] u) := match p with
      | .aggregate (s := s') (as := as) q _ aggs =>
        [⟨_, .project (.window (capRows q) (aggCallsToWinCalls .nil aggs))
          (Exprs.ofCols ((Cols.id s').map (Col.inl (b := as))))⟩]
      | _ => []
    base :: fromAgg

/-- Build key-respecting filters on column 0 over `window (capRows q) calls`. -/
def firstColWindowFilters {t : D.Ty} {s' ws : Schema D} (q : Plan D [] (t :: s'))
    (calls : WinCalls D (t :: s') ws) : List (Σ u, Plan D [] u) :=
  let c0In : Expr D [.row ((t :: s') ++ ws)] t := .var (.here (Col.inl (b := ws) .here))
  [⟨_, .filter (.window (capRows q) calls) (.not (.isNull c0In))⟩,
    ⟨_, .filter (.window (capRows q) calls) (.isNull c0In)⟩]

/-- At any non-empty-schema node `p`, filters on `c₀` over a window partitioned
by `c₀` (`row_number()`), and at `aggregate q _ aggs` (with non-empty input
schema), also over `aggCallsToWinCalls [c₀] aggs`, for `filterPushWindow`. -/
def filteredWindows : LhsBuilder D
  | s, p =>
    let base : List (Σ u, Plan D [] u) := match s, p with
      | _ :: _, p' => firstColWindowFilters p' (.cons (rnWinCall (.cons .here .nil)) .nil)
      | [], _ => []
    let fromAgg : List (Σ u, Plan D [] u) := match p with
      | .aggregate (s := _ :: _) q _ aggs =>
        firstColWindowFilters q (aggCallsToWinCalls (.cons .here .nil) aggs)
      | _ => []
    base ++ fromAgg

/-- At any node `p`, a dead recursive binding with empty step for `letRecUnused`. -/
def letRecUnuseds : LhsBuilder D
  | s, p => [⟨_, .letRec true (capRows p) (.values .nil) (.values .nil : Plan D [.rel s] s)⟩]

/-- At any node `p`, `letRec` with empty `values` base (both `ALL` and `DISTINCT`)
for `letRecEmptyBase`. -/
def letRecEmptyBases : LhsBuilder D
  | s, p =>
    let body : Plan D [.rel s] s :=
      .setOp .union true (.relRef .here) ((capRows p).rename (Ren.weaken [] (.rel s)))
    [⟨_, .letRec true (.values .nil) (.relRef .here) body⟩,
      ⟨_, .letRec false (.values .nil) (.relRef .here) body⟩]

/-- At any node `p`, `letRec` with empty `values` step (both `ALL` and `DISTINCT`)
for `letRecEmptyStep`. -/
def letRecEmptySteps : LhsBuilder D
  | _, p =>
    [⟨_, .letRec true (capRows p) (.values .nil) (.relRef .here)⟩,
      ⟨_, .letRec false (capRows p) (.values .nil) (.relRef .here)⟩]

/-- At `filter p e`, `filter (letRec true (capRows p) ∅ (relRef .here)) e` for
`filterPushLetRec`. -/
def filteredLetRecs : LhsBuilder D
  | _, .filter p e =>
    [⟨_, .filter (.letRec true (capRows p) (.values .nil) (.relRef .here)) e⟩]
  | _, _ => []

/-- At `project p es`, `project (letRec true (capRows p) ∅ (relRef .here)) es`
for `projectPushLetRec`. -/
def projectedLetRecs : LhsBuilder D
  | _, .project p es =>
    [⟨_, .project (.letRec true (capRows p) (.values .nil) (.relRef .here)) es⟩]
  | _, _ => []

/-! ## Semi / anti join builders -/

/-- Equality condition on column 0 of `a` and column 0 of `b` when both schemas
are non-empty and start with the same type, else `TRUE`. -/
def firstColJoinCond : (a b : Schema D) → Expr D [.row (a ++ b)] D.boolTy
  | t₁ :: _, t₂ :: _ =>
    if h : t₁ = t₂ then
      .eq (.var (.here (Col.inl .here))) (.var (.here (h ▸ Col.inr .here)))
    else .lit (some (D.ofBool true))
  | _, _ => .lit (some (D.ofBool true))

/-- At any node `p`, `p ⋉ δ(p)` and `p ▷ δ(p)` for `semiAntiDropDistinct`. -/
def semiAntiDistincts : LhsBuilder D
  | s, p =>
    let p' := capRows p
    let c := firstColJoinCond s s
    [⟨_, .join .semi p' (.distinct p') c⟩, ⟨_, .join .anti p' (.distinct p') c⟩]

/-- At `project p es`, `p ⋉ π[es](p)` (and `▷`) when `es` is a column projection,
for `semiAntiPullProjectRight`. -/
def semiAntiProjectRights : LhsBuilder D
  | s', .project (s := s) p es =>
    let p' := capRows p
    let c := firstColJoinCond s s'
    [⟨_, .join .semi p' (.project p' es) c⟩, ⟨_, .join .anti p' (.project p' es) c⟩]
  | _, _ => []

/-- At `filter p e`, `p ⋉ σ[e](p)` and `p ▷ σ[e](p)` for `semiAntiPullFilterRight`. -/
def semiAntiFilterRights : LhsBuilder D
  | s, .filter p e =>
    let p' := capRows p
    let c := firstColJoinCond s s
    [⟨_, .join .semi p' (.filter p' e) c⟩, ⟨_, .join .anti p' (.filter p' e) c⟩]
  | _, _ => []

/-- At `filter p e`, `σ[e](p ⋉ p)` and `σ[e](p ▷ p)`; at `join .inner l r c`
(preserving any fallible join condition `c` to exercise `.refinesRemoveErr`),
`σ[l.0 IS NULL](l ⋉[c] r)` and `σ[l.0 IS NULL](l ▷[c] r)` for `filterPushSemiAntiLeft`. -/
def filteredSemiAntis : LhsBuilder D
  | s, .filter p e =>
    let p' := capRows p
    let c := firstColJoinCond s s
    [⟨_, .filter (.join .semi p' p' c) e⟩, ⟨_, .filter (.join .anti p' p' c) e⟩]
  | _, .join .inner (a := _ :: _) l r c =>
    let e : Expr D [.row (_ :: _)] D.boolTy := .isNull (.var (.here .here))
    [⟨_, .filter (.join .semi (capRows l) (capRows r) c) e⟩,
     ⟨_, .filter (.join .anti (capRows l) (capRows r) c) e⟩]
  | _, _ => []

/-- At `project p es`, `π[es](p) ⋉ p` and `π[es](p) ▷ p` for `projectPullSemiAntiLeft`. -/
def projectedSemiAntis : LhsBuilder D
  | s', .project (s := s) p es =>
    let p' := capRows p
    let c := firstColJoinCond s' s
    [⟨_, .join .semi (.project p' es) p' c⟩, ⟨_, .join .anti (.project p' es) p' c⟩]
  | _, _ => []

/-- At any node `p`, `(p ⋉ p) ⋈ p` (and `▷`) for `semiAntiPullJoinLeft`. -/
def semiAntiJoinLefts : LhsBuilder D
  | s, p =>
    let p' := capRows p
    let c := firstColJoinCond s s
    [⟨_, .join .inner (.join .semi p' p' c) p' c⟩,
     ⟨_, .join .inner (.join .anti p' p' c) p' c⟩]

/-- At any node `p`, `p ⋈ (p ⋉ p)` (and `▷`) for `semiAntiPullJoinRight`. -/
def semiAntiJoinRights : LhsBuilder D
  | s, p =>
    let p' := capRows p
    let c := firstColJoinCond s s
    [⟨_, .join .inner p' (.join .semi p' p' c) c⟩,
     ⟨_, .join .inner p' (.join .anti p' p' c) c⟩]

end Sqlemma.Runner
