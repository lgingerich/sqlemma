import Sqlemma.Rewrite.OuterJoin
import Sqlemma.Rewrite.JoinElim
import Sqlemma.Rewrite.Distinct
import Sqlemma.Rewrite.Aggregate
import Sqlemma.Rewrite.SetOp
import Sqlemma.Rewrite.Limit
import Tests.Support

/-!
# `#guard` tests of the M2 rewrite rules

Covers every M2 rewrite rule on concrete plans and databases, including
constraint-parameterized rules (`innerJoinElimFK`, `leftJoinElimUnique`,
`distinctUnique`, `aggKeysNoCalls`, `aggUniqueSimplify`), near misses,
error-removal vs equivalence guarantees, and non-laws that justify side
conditions.
-/

namespace Sqlemma.Tests.M2Rewrite

open Sqlemma.Tests Sqlemma.Tests.Support

/-! ## Schema and table fixtures with constraints -/

/-- Two-column child table `(id int, parent_id int)` and parent table `(id int, tag text)`. -/
abbrev ChildS : Schema P := [.int, .int]
abbrev ParentS : Schema P := [.int, .text]

def tChild : Table P := ⟨"child", ChildS⟩
def tParent : Table P := ⟨"parent", ParentS⟩

def cChildId : Col ChildS .int := .here
def cChildPid : Col ChildS .int := .there .here
def cParentId : Col ParentS .int := .here
def cParentTag : Col ParentS .text := .there .here

def fkConstraints : List (Constraint P) :=
  [ .primaryKey tChild (.cons cChildId .nil)
  , .notNull tChild cChildPid
  , .primaryKey tParent (.cons cParentId .nil)
  , .foreignKey tChild tParent (.cons cChildPid .nil) (.cons cParentId .nil) ]

/-- Constraints with `parent.id` primary key, `child.parent_id` nullable. -/
def nullableFkConstraints : List (Constraint P) :=
  [ .primaryKey tParent (.cons cParentId .nil)
  , .foreignKey tChild tParent (.cons cChildPid .nil) (.cons cParentId .nil) ]

/-- Constraints with `parent.id` unique (`NULLS DISTINCT`, nullable). -/
def uniqueNullsDistinctConstraints : List (Constraint P) :=
  [ .unique tParent (.cons cParentId .nil) false ]

/-- Constraints with `parent.id` unique (`NULLS NOT DISTINCT`). -/
def uniqueNndConstraints : List (Constraint P) :=
  [ .unique tParent (.cons cParentId .nil) true ]

def childRows : List (Row P ChildS) :=
  [ .cons (vi 1) (.cons (vi 10) .nil)
  , .cons (vi 2) (.cons (vi 10) .nil)
  , .cons (vi 3) (.cons (vi 20) .nil) ]

def parentRows : List (Row P ParentS) :=
  [ .cons (vi 10) (.cons (some "ten") .nil)
  , .cons (vi 20) (.cons (some "twenty") .nil)
  , .cons (vi 30) (.cons (some "thirty") .nil) ]

def fkDB : DB P where
  rows t :=
    if h : t.name = "child" ∧ t.schema = ChildS then h.2 ▸ childRows
    else if h : t.name = "parent" ∧ t.schema = ParentS then h.2 ▸ parentRows
    else []

def execFK {s : Schema P} (p : Plan P [] s) : Option (List (Row P s)) :=
  match exec ({} : Postgres.Env) fkDB .nil p with
  | .ok rs => some rs
  | .error () => none

def firesFK (r : Rule P) {s : Schema P} (p : Plan P [] s) :
    Option (Option (List (Row P s)) × Guarantee) :=
  (r p).map fun (q, g) => (execFK q, g)

def sameBag {s : Schema P} (a b : Option (List (Row P s))) : Bool :=
  match a, b with
  | none, none => true
  | some xs, some ys =>
    xs.length == ys.length && xs.all (fun x => xs.count x == ys.count x)
  | _, _ => false

/-! ## Outer join simplification (`leftJoinToInner`, `fullJoinToLeft`) -/

abbrev I1 : Schema P := [.int]
def pL : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) (.cons (.cons (null .int) .nil) .nil)))
def pR : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 3) .nil) .nil))

-- `σ[r.0 = 1](pL ⟕[l.0 = r.0] pR) → σ[r.0 = 1](pL ⋈[l.0 = r.0] pR)` (`.equiv`)
def ljFilterSafe : Plan P [] (I1 ++ I1) :=
  .filter (.join .left pL pR (.eq c0 c1)) (.eq c1 (int 1))
#guard fires leftJoinToInner ljFilterSafe = some (runBag ljFilterSafe, .equiv)

-- With erroring outer predicate (`1 / l.0 = 1 ∧ r.0 IS NOT NULL`), certifies `.refinesRemoveErr`
def pL0 : Plan P [] I1 :=
  .values (.cons (.cons (int 0) .nil) (.cons (.cons (int 1) .nil) .nil))
def ljFilterErr : Plan P [] (I1 ++ I1) :=
  .filter (.join .left pL0 pR (.eq c0 c1))
    (.and (.not (.isNull c1)) (.eq (call2 .div (int 1) c0) (int 1)))
#guard run ljFilterErr = none
#guard fires leftJoinToInner ljFilterErr = some (some [["1", "1"]], .refinesRemoveErr)

-- Near miss: `r.0 IS NULL` does NOT reject `NULL` on right column
#guard (leftJoinToInner (.filter (.join .left pL pR (.eq c0 c1)) (.isNull c1))).isNone = true

-- `fullJoinToLeft`: null-rejecting on left column
def fjFilterSafe : Plan P [] (I1 ++ I1) :=
  .filter (.join .full pL pR (.eq c0 c1)) (.eq c0 (int 1))
#guard fires fullJoinToLeft fjFilterSafe = some (runBag fjFilterSafe, .equiv)
-- Near miss: filter only on right column does not convert FULL to LEFT
#guard (fullJoinToLeft (.filter (.join .full pL pR (.eq c0 c1)) (.eq c1 (int 1)))).isNone = true

/-! ## Join elimination (`leftJoinElimUnique`, `innerJoinElimFK`) -/

-- `π[child.id, child.parent_id](child ⋈[child.parent_id = parent.id] parent)` under `fkConstraints`
def fkJoinPlan : Plan P [] ChildS :=
  .project (.join .inner (.scan tChild) (.scan tParent)
      (.eq (.var (.here (Col.inl (b := ParentS) cChildPid)))
        (.var (.here (Col.inr (a := ChildS) cParentId)))))
    (.cons (.var (.here (Col.inl (b := ParentS) cChildId)))
      (.cons (.var (.here (Col.inl (b := ParentS) cChildPid))) .nil))

#guard match innerJoinElimFK fkConstraints fkJoinPlan with
  | some (q, .equiv) => sameBag (execFK fkJoinPlan) (execFK q)
  | _ => false

-- Near misses for `innerJoinElimFK`:
-- 1) Missing `NOT NULL` on FK column (`nullableFkConstraints`): refused
#guard (innerJoinElimFK nullableFkConstraints fkJoinPlan).isNone = true
-- 2) Missing constraints altogether: refused
#guard (innerJoinElimFK [] fkJoinPlan).isNone = true
-- 3) Projection reads a right column (`parent.tag`): refused
def fkJoinReadRight : Plan P [] [.int, .text] :=
  .project (.join .inner (.scan tChild) (.scan tParent)
      (.eq (.var (.here (Col.inl (b := ParentS) cChildPid)))
        (.var (.here (Col.inr (a := ChildS) cParentId)))))
    (.cons (.var (.here (Col.inl (b := ParentS) cChildId)))
      (.cons (.var (.here (Col.inr (a := ChildS) cParentTag))) .nil))
#guard (innerJoinElimFK fkConstraints fkJoinReadRight).isNone = true

-- `leftJoinElimUnique`: succeeds even under `nullableFkConstraints` (unique target, nullable FK)
def leftJoinElimPlan : Plan P [] ChildS :=
  .project (.join .left (.scan tChild) (.scan tParent)
      (.eq (.var (.here (Col.inl (b := ParentS) cChildPid)))
        (.var (.here (Col.inr (a := ChildS) cParentId)))))
    (.cons (.var (.here (Col.inl (b := ParentS) cChildId)))
      (.cons (.var (.here (Col.inl (b := ParentS) cChildPid))) .nil))
#guard match leftJoinElimUnique nullableFkConstraints leftJoinElimPlan with
  | some (q, .equiv) => sameBag (execFK leftJoinElimPlan) (execFK q)
  | _ => false
-- Refused without uniqueness on `parent.id`
#guard (leftJoinElimUnique [] leftJoinElimPlan).isNone = true
-- Succeeds on `atMostOneRow` (`limit 1`) without any schema constraints
def leftJoinLimit1 : Plan P [] I1 :=
  .project (.join .left pL (.limit pR [] (some 1) 0) (bool true)) (.cons c0 .nil)
#guard fires (leftJoinElimUnique []) leftJoinLimit1 = some (runBag leftJoinLimit1, .equiv)

/-! ## `distinctUnique` -/

-- Primary key on `parent.id` makes `distinct (scan parent)` redundant
#guard match distinctUnique fkConstraints (.distinct (.scan tParent)) with
  | some (q, .equiv) => sameBag (execFK (.distinct (.scan tParent))) (execFK q)
  | _ => false
-- Nullable `UNIQUE` (`nullsNotDistinct = false`) does NOT eliminate `distinct`
#guard (distinctUnique uniqueNullsDistinctConstraints (.distinct (.scan tParent) : Plan P [] ParentS)).isNone = true
-- `UNIQUE NULLS NOT DISTINCT` DOES eliminate `distinct`
#guard (distinctUnique uniqueNndConstraints (.distinct (.scan tParent) : Plan P [] ParentS)).isSome = true

/-! ## Aggregate rules -/

-- `aggKeysNoCalls`: `GROUP BY id` with no aggregate calls over PK table → `project`
def keyOnlyPK : Plan P [] ([.int] ++ []) :=
  .aggregate (.scan tParent) (.keys (.cons cParentId .nil)) .nil
#guard match aggKeysNoCalls fkConstraints keyOnlyPK with
  | some (q, .equiv) => sameBag (execFK keyOnlyPK) (execFK q)
  | _ => false
-- Refused without uniqueness
#guard (aggKeysNoCalls [] keyOnlyPK).isNone = true

-- `aggUniqueSimplify`: drops `DISTINCT` when grouping by a unique key
def aggDistinctOnPK : Plan P [] ([.int] ++ [.int]) :=
  .aggregate (.scan tParent) (.keys (.cons cParentId .nil))
    (.cons ⟨[.text], .count .text, .cons cParentTag .nil, true, none, []⟩ .nil)
#guard match aggUniqueSimplify fkConstraints aggDistinctOnPK with
  | some (q, .equiv) => sameBag (execFK aggDistinctOnPK) (execFK q)
  | _ => false
#guard (aggUniqueSimplify [] aggDistinctOnPK).isNone = true

-- `aggDupInsensitiveDrop`: drops `DISTINCT` on `MIN(int)` but NOT on `COUNT(int)` or `MIN(real)`
def aggMinInt : Plan P [] ([] ++ [.int]) :=
  .aggregate pL .scalar (.cons ⟨[.int], .min .int, .cons .here .nil, true, none, []⟩ .nil)
#guard fires aggDupInsensitiveDrop aggMinInt = some (runBag aggMinInt, .equiv)

def aggCountInt : Plan P [] ([] ++ [.int]) :=
  .aggregate pL .scalar (.cons ⟨[.int], .count .int, .cons .here .nil, true, none, []⟩ .nil)
#guard (aggDupInsensitiveDrop aggCountInt).isNone = true

def pReal : Plan P [] [.real] :=
  .values (.cons (.cons (.lit (some (0.0 : Float))) .nil)
    (.cons (.cons (.lit (some (-0.0 : Float))) .nil) .nil))
def aggMinReal : Plan P [] ([] ++ [.real]) :=
  .aggregate pReal .scalar (.cons ⟨[.real], .min .real, .cons .here .nil, true, none, []⟩ .nil)
#guard (aggDupInsensitiveDrop aggMinReal).isNone = true

-- `filterPushAggregate`: pushes key-only filter; `.equiv` for `count` and `sum8` (exact `Numeric`), `.refinesRemoveErr` for `sum4`
def filterOverCountAgg : Plan P [] ([.int] ++ [.int]) :=
  .filter (.aggregate pL (.keys (.cons .here .nil))
      (.cons ⟨[.int], .count .int, .cons .here .nil, false, none, []⟩ .nil))
    (.eq c0 (int 1))
#guard fires filterPushAggregate filterOverCountAgg = some (runBag filterOverCountAgg, .equiv)

def filterOverSumAgg : Plan P [] ([.int] ++ [.numeric]) :=
  .filter (.aggregate pL (.keys (.cons .here .nil))
      (.cons ⟨[.int], .sum8, .cons .here .nil, false, none, []⟩ .nil))
    (.eq c0 (int 1))
#guard fires filterPushAggregate filterOverSumAgg = some (runBag filterOverSumAgg, .equiv)

def pL4 : Plan P [] [.int4] :=
  .values (.cons (.cons (int4 1) .nil) (.cons (.cons (int4 2) .nil) .nil))
def filterOverSum4Agg : Plan P [] ([.int4] ++ [.int]) :=
  .filter (.aggregate pL4 (.keys (.cons .here .nil))
      (.cons ⟨[.int4], .sum4, .cons .here .nil, false, none, []⟩ .nil))
    (.eq (.var (.here .here)) (int4 1))
#guard (filterPushAggregate filterOverSum4Agg).map Prod.snd = some .refinesRemoveErr
-- Refused when filter mentions aggregate output column (`c1`)
def filterOnAggOut : Plan P [] ([.int] ++ [.int]) :=
  .filter (.aggregate pL (.keys (.cons .here .nil))
      (.cons ⟨[.int], .count .int, .cons .here .nil, false, none, []⟩ .nil))
    (.eq c1 (int 1))
#guard (filterPushAggregate filterOnAggOut).isNone = true

/-! ## Set operation rules -/

def pA : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) .nil)))
def pB : Plan P [] I1 :=
  .values (.cons (.cons (int 1) .nil) (.cons (.cons (int 2) .nil) (.cons (.cons (int 3) .nil) .nil)))

#guard fires unionDistinctComm (.setOp .union false pA pB) =
  some (runBag (.setOp .union false pA pB), .equiv)
#guard fires unionDistinctAssoc (.setOp .union false (.setOp .union false pA pB) pL) =
  some (runBag (.setOp .union false (.setOp .union false pA pB) pL), .equiv)
#guard fires unionDistinctEmpty (.setOp .union false pA (.values .nil)) =
  some (runBag (.setOp .union false pA (.values .nil)), .equiv)
#guard fires intersectComm (.setOp .intersect true pA pB) =
  some (runBag (.setOp .intersect true pA pB), .equiv)
#guard fires intersectAssoc (.setOp .intersect false (.setOp .intersect false pA pB) pL) =
  some (runBag (.setOp .intersect false (.setOp .intersect false pA pB) pL), .equiv)
#guard fires intersectEmpty (.setOp .intersect true pA (.values .nil)) =
  some (some [], .equiv)
-- `exceptEmptyRight`: `.equiv` on exact `.int`, `.refines` on `.real`, `.equiv` on `EXCEPT DISTINCT`
#guard fires exceptEmptyRight (.setOp .except true pA (.values .nil)) =
  some (runBag pA, .equiv)
#guard (exceptEmptyRight (.setOp .except true pReal (.values .nil))).map Prod.snd = some .refines
#guard fires exceptEmptyRight (.setOp .except false pA (.values .nil)) =
  some (runBag (.distinct pA), .equiv)
#guard fires exceptEmptyLeft (.setOp .except true (.values .nil) pA) =
  some (some [], .equiv)

/-! ## Limit rules -/

def sk0 : List (SortKey I1) := [⟨.int, .here, false, false⟩]
#guard fires limitZero (.limit pA sk0 (some 0) 1) = some (some [], .equiv)
#guard fires limitNoneZero (.limit pA sk0 none 0) = some (runBag pA, .equiv)
#guard fires limitProject (.limit (.project pA (.cons c0 .nil)) sk0 (some 2) 0) =
  some (runBag (.limit (.project pA (.cons c0 .nil)) sk0 (some 2) 0), .equiv)
-- Near miss: sort key on computed expression `c0 + 1` cannot pull through `project`
#guard (limitProject (.limit (.project pA (.cons (call2 .add c0 (int 1)) .nil)) sk0 (some 2) 0)).isNone = true
#guard fires limitPushUnionAll (.limit (.setOp .union true pA pB) sk0 (some 2) 1) =
  some (runBag (.limit (.setOp .union true pA pB) sk0 (some 2) 1), .equiv)

end Sqlemma.Tests.M2Rewrite
