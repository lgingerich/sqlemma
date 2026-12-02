import Runner.Falsify.Check
import Sqlemma.Analyses.Static
import Sqlemma.Core.Subst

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
* `requireDet`: also require `p.deterministic` (`filter_partition_equiv`). -/
def partitionPairs (requireErrorFree requireDet : Bool) :
    {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u)
  | _, .filter p e =>
    if (requireErrorFree && !e.errorFree) || (requireDet && !p.deterministic) then []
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

/-! ## Joins -/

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

/-! ## `UNION ALL` and `distinct` -/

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

/-- At any node `p`, `δ(δ(p))`. -/
def doubleDistincts : LhsBuilder D
  | _, p => [⟨_, .distinct (.distinct p)⟩]

/-- At a `values` node, `δ` of it; the rule over it fires when it has at most one
row. -/
def distinctOverValues : LhsBuilder D
  | _, .values rs => [⟨_, .distinct (.values rs)⟩]
  | _, _ => []

end Sqlemma.Runner
