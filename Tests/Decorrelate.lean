import Sqlemma.Rewrite.DepJoin
import Tests.JoinKinds
import Tests.Support

/-!
# `#guard` tests of the M3.3 rules: subqueries to dependent joins to joins

Each rule of `Rewrite/Subquery.lean` and `Rewrite/DepJoin.lean` (`SPEC.md` §8.2,
§12 M3.3) fires on a matching plan with the expected `Guarantee`, and its result
has the original's rows under `exec` (as a bag), including where both fail; it
returns `none` on a near miss. The inputs are those of `Tests/JoinKinds.lean`:
`L = (1, 2, NULL, 2)`, `R = (2, NULL, 2, 3)`, the empty `E` and the failing `errR`.

Then the pinned counterexamples to the stronger statements: `depJoinToJoin` on a
right side that can fail (a `join` evaluates it even over an empty left input),
`singleToLeft` at `Equiv` on a right side with several rows, and `antiNAToAnti`
on a condition that can be `NULL`.

Last, `SPEC.md` §12 target 3: `SELECT l.k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)`
taken to an `antiNA` join on tables with `NULL` keys and values, duplicate outer
rows, a subquery with and without a `NULL`, and an empty subquery. The plans are
those of `Laws/Decorrelate.lean` at these tables (that module is in the proof
layer, which the test executable does not link).
-/

namespace Sqlemma.Tests.Decorrelate

open Sqlemma.Tests
open Sqlemma.Tests.JoinKinds (vals L R E errR eqXY outerX eqRows)
open Sqlemma.Tests.Support (fires same)

/-- The left row equals the subquery's row: `x = y` inside a filter on `x`. -/
def xEqY : Expr P [.row [.int], .row [.int]] .bool := .eq outerX c0

/-- Whether a rule fires on `p` with guarantee `g` and a result with `p`'s rows. -/
def agrees {s : Schema P} (r : Rule P) (p : Plan P [] s) (g : Guarantee) : Bool :=
  fires r p == some (runBag p, g)

/-- Whether a rule does not fire on `p`. -/
def misses {s : Schema P} (r : Rule P) (p : Plan P [] s) : Bool := (r p).isNone

/-- The guarantee a rule certifies on `p`, if it fires. -/
def certifies {s : Schema P} (r : Rule P) (p : Plan P [] s) : Option Guarantee :=
  (r p).map (·.2)

/-! ## `filterQuantToDepJoin`

`IN`, `NOT IN`, `ALL` and `NOT ALL` as filters; `x = y` is `NULL` on the `NULL`s. -/

#guard agrees filterQuantToDepJoin (.filter L (.quant .any R xEqY)) .equiv
#guard agrees filterQuantToDepJoin (.filter L (.not (.quant .any R xEqY))) .equiv
#guard agrees filterQuantToDepJoin (.filter L (.quant .all R xEqY)) .equiv
#guard agrees filterQuantToDepJoin (.filter L (.not (.quant .all R xEqY))) .equiv
-- An empty subquery: `IN` keeps no row, `NOT IN` and `ALL` keep every row, even `NULL`.
#guard agrees filterQuantToDepJoin (.filter L (.not (.quant .any E xEqY))) .equiv
#guard run (.filter L (.not (.quant .any E xEqY))) = run L
#guard agrees filterQuantToDepJoin (.filter L (.quant .all E xEqY)) .equiv
-- A failing subquery or predicate fails both sides.
#guard run (.filter L (.quant .any errR xEqY)) = none
#guard agrees filterQuantToDepJoin (.filter L (.quant .any errR xEqY)) .equiv
#guard agrees filterQuantToDepJoin
  (.filter L (.quant .any (vals [vi 0]) (.eq outerX (call2 .div (int 1) c0)))) .equiv
-- Correlated: the subquery reads the left row.
#guard agrees filterQuantToDepJoin
  (.filter L (.quant .any (eqRows [vi 1, vi 2, vi 2]) (bool true))) .equiv
-- Near misses: a quantifier under `AND`, and a filter with no subquery.
#guard misses filterQuantToDepJoin (.filter L (.and (.quant .any R xEqY) (bool true)))
#guard misses filterQuantToDepJoin (.filter L (.eq c0 (int 1)))

/-! ## `subqueryToDepJoin`

A scalar subquery under `errorOnMany` in a `project` list, and a subquery under an
operator of a filter's predicate. -/

/-- The left row's matches in `ys`, as a scalar subquery. -/
def matchOf (ys : List (Option (Postgres.Val .int))) : Expr P [.row [.int]] .int :=
  .scalar .errorOnMany (eqRows ys)

-- No match is `NULL`, one is its value; several fail, on both sides.
#guard agrees subqueryToDepJoin (.project L (.cons (matchOf [vi 1, vi 2, vi 3]) .nil)) .equiv
#guard run (.project L (.cons (matchOf [vi 1, vi 2, vi 3]) .nil)) =
  some [["1"], ["2"], ["NULL"], ["2"]]
#guard run (.project L (.cons (matchOf [vi 2, vi 2]) .nil)) = none
#guard agrees subqueryToDepJoin (.project L (.cons (matchOf [vi 2, vi 2]) .nil)) .equiv
-- A quantifier under `AND`, and a scalar subquery inside a comparison.
#guard agrees subqueryToDepJoin (.filter L (.and (.quant .any R xEqY) (bool true))) .equiv
#guard agrees subqueryToDepJoin (.filter L (.eq c0 (matchOf [vi 1, vi 3]))) .equiv
-- An empty `project` input: the failing subquery is never evaluated.
#guard run (.project E (.cons (.scalar .errorOnMany errR) .nil)) = some []
#guard agrees subqueryToDepJoin (.project E (.cons (.scalar .errorOnMany errR) .nil)) .equiv
-- Near misses: no subquery, and a subquery only in a lazy position (`CASE` branch).
#guard misses subqueryToDepJoin (.project L (.cons c0 .nil))
#guard misses subqueryToDepJoin (.project L (.cons (.ite (bool false) (matchOf []) c0) .nil))

/-! ## `depJoinToJoin` -/

-- Every kind, uncorrelated over a deterministic, error-free right side: `.equiv`.
#guard agrees depJoinToJoin (.depJoin .inner L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .left L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .semi L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .anti L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .antiNA L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .mark L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .mark2 L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .single L R eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .single L (vals [vi 2, none, vi 3]) eqXY) .equiv
-- Empty sides.
#guard agrees depJoinToJoin (.depJoin .anti L E eqXY) .equiv
#guard agrees depJoinToJoin (.depJoin .semi E R eqXY) .equiv
-- A right side that is not deterministic (`LIMIT 1` with no order): `.refines`.
#guard certifies depJoinToJoin (.depJoin .semi L (.limit R [] (some 1) 0) eqXY) = some .refines
-- Near misses: a correlated right side, and one that can fail.
#guard misses depJoinToJoin (.depJoin .inner L (eqRows [vi 1, vi 2]) (bool true))
#guard misses depJoinToJoin (.depJoin .semi L errR eqXY)
-- Why the right side must be error-free: over an empty left input a dependent join
-- never evaluates it, and a `join` does. The rewrite would introduce an error.
#guard run (.depJoin .semi E errR eqXY) = some []
#guard run (.join .semi E errR eqXY) = none

/-! ## `singleToLeft` -/

-- At most one right row (`LIMIT 1`): `.equiv`, dependent or not.
#guard agrees (singleToLeft []) (.depJoin .single L (.limit R [] (some 1) 0) eqXY) .equiv
#guard agrees (singleToLeft []) (.join .single L (.limit R [] (some 1) 0) eqXY) .equiv
-- Otherwise `.refinesRemoveErr`: equal where no left row has two matches ...
#guard certifies (singleToLeft []) (.depJoin .single L (vals [vi 2, none, vi 3]) eqXY) =
  some .refinesRemoveErr
#guard same (.depJoin .single L (vals [vi 2, none, vi 3]) eqXY)
  (.depJoin .left L (vals [vi 2, none, vi 3]) eqXY)
-- ... and the pinned counterexample at `Equiv`: two matches fail `single`, not `left`.
#guard certifies (singleToLeft []) (.join .single L R eqXY) = some .refinesRemoveErr
#guard run (.join .single L R eqXY) = none
#guard runBag (.join .left L R eqXY) =
  some [["1", "NULL"], ["2", "2"], ["2", "2"], ["2", "2"], ["2", "2"], ["NULL", "NULL"]]
-- Near miss: a `left` join.
#guard misses (singleToLeft []) (.depJoin .left L R eqXY)

/-! ## `antiNAToAnti` -/

-- A condition that is never `NULL` (`NOT EXISTS`, decorrelated): `.equiv`.
#guard agrees (antiNAToAnti []) (.depJoin .antiNA L R (bool true)) .equiv
#guard agrees (antiNAToAnti []) (.join .antiNA L E (bool true)) .equiv
#guard agrees (antiNAToAnti []) (.join .antiNA L R (.isNull c1)) .equiv
-- Near miss, and why: `x = y` can be `NULL`, where `antiNA` and `anti` differ.
#guard misses (antiNAToAnti []) (.join .antiNA L R eqXY)
#guard run (.join .antiNA L R eqXY) = some []
#guard run (.join .anti L R eqXY) = some [["1"], ["NULL"]]
-- With `NOT NULL` filters on both inputs, `x = y` is never `NULL` so `antiNA` becomes `anti`.
#guard agrees (antiNAToAnti [])
  (.join .antiNA (.filter L (.not (.isNull c0))) (.filter R (.not (.isNull c0))) eqXY) .equiv
-- Near miss: an `anti` join.
#guard misses (antiNAToAnti []) (.join .anti L R (bool true))

/-! ## `iteTrueFalseCond` -/

#guard agrees iteTrueFalseCond (.filter L (.ite (.eq c0 (int 1)) (bool true) (bool false))) .equiv
#guard agrees iteTrueFalseCond (.join .anti L R (.ite eqXY (bool true) (bool false))) .equiv
#guard agrees iteTrueFalseCond (.join .semi L R (.ite eqXY (bool true) (bool false))) .equiv
-- Near misses: `antiNA` and `mark` distinguish `FALSE` from `NULL`, so the rule must not fire.
#guard misses iteTrueFalseCond (.join .antiNA L R (.ite eqXY (bool true) (bool false)))
#guard misses iteTrueFalseCond (.join .mark L R (.ite eqXY (bool true) (bool false)))
#guard misses iteTrueFalseCond (.filter L (.ite (.eq c0 (int 1)) (bool false) (bool true)))

/-! ## `quantFilterToJoin` -/

#guard agrees quantFilterToJoin (.filter L (.not (.quant .any R xEqY))) .equiv
#guard agrees quantFilterToJoin (.filter L (.quant .all R xEqY)) .equiv
#guard certifies quantFilterToJoin (.filter L (.quant .any (.limit R [] (some 1) 0) xEqY)) =
  some .refines
-- A correlated or failing subquery stops at the dependent join (`depJoinToJoin`'s near
-- misses above), still at `.equiv`.
#guard agrees quantFilterToJoin (.filter L (.quant .any (eqRows [vi 2]) (bool true))) .equiv
#guard agrees quantFilterToJoin (.filter L (.quant .any errR xEqY)) .equiv
-- Near miss: no quantifier.
#guard misses quantFilterToJoin (.filter L (.eq c0 (int 1)))

/-! ## Target 3: `NOT IN` decorrelated

`l` has duplicate rows, a `NULL` key and a `NULL` value; `r` has a `NULL` key and
a duplicate; `s` has a duplicate and no `NULL`; `none` is empty. -/

/-- The outer table's schema: a key and a value. -/
abbrev LS : Schema P := [.int, .text]

/-- A one-column key table named `n`. -/
def keys (n : String) : Table P := ⟨n, [.int]⟩

/-- The outer table. -/
def tL : Table P := ⟨"l", LS⟩

/-- `l`'s rows. -/
def lRows : List (Row P LS) :=
  [r2 (vi 1) (vt "a"), r2 (vi 2) none, r2 none (vt "c"), r2 (vi 1) (vt "a"), r2 (vi 3) (vt "d")]

/-- A key table's rows. -/
def keyRows (xs : List (Option (Postgres.Val .int))) : List (Row P [.int]) :=
  xs.map fun x => .cons x .nil

/-- The database of the target. -/
def targetDB : DB P where
  rows t :=
    if h : t.name = "l" ∧ t.schema = LS then h.2 ▸ lRows
    else if h : t.name = "r" ∧ t.schema = [.int] then h.2 ▸ keyRows [vi 2, none, vi 2]
    else if h : t.name = "s" ∧ t.schema = [.int] then h.2 ▸ keyRows [vi 2, vi 4, vi 2]
    else []

/-- Execute on the target's database, rows sorted. -/
def runT {s : Schema P} (p : Plan P [] s) : Option (List (List String)) :=
  (render (exec ({} : Postgres.Env) targetDB .nil p)).map fun rows => rows.mergeSort (fun a b => decide (a ≤ b))

/-- `SELECT l.k FROM l WHERE l.k NOT IN (SELECT k FROM n)`, as `notInPlan` in
`Laws/Decorrelate.lean`. -/
def notInPlan (n : String) : Plan P [] [.int] :=
  .project
    (.filter (.scan tL)
      (.not (.quant .any (.project (.scan (keys n)) (.cons (.var (.here .here)) .nil))
        (.eq (.var (.there (.here .here))) (.var (.here .here))))))
    (.cons (.var (.here .here)) .nil)

/-- The same as an `antiNA` join, as `notInJoin` in `Laws/Decorrelate.lean`. -/
def notInJoin (n : String) : Plan P [] [.int] :=
  .project
    (.join .antiNA (.scan tL) (.project (.scan (keys n)) (.cons (.var (.here .here)) .nil))
      (.eq (.var (.here (Col.inl .here))) (.var (.here (Col.inr .here)))))
    (.cons (.var (.here .here)) .nil)

/-- What the rules make of `notInPlan n`, executed, with the certified guarantee. -/
def decorrelated (n : String) : Option (Option (List (List String)) × Guarantee) :=
  (Rule.atProjectInput quantFilterToJoin (notInPlan n)).map fun (q, g) => (runT q, g)

-- The rewrite yields `notInJoin` (its rows here; `notIn_decorrelates` proves the plan
-- itself), certifying `.equiv`, and the result has neither subquery nor dependent join.
#guard decorrelated "r" = some (runT (notInJoin "r"), .equiv)
#guard match Rule.atProjectInput quantFilterToJoin (notInPlan "r") with
  | some (.project (.join .antiNA (.scan _) (.project (.scan _) _) _) _, .equiv) => true
  | _ => false
-- A `NULL` in the subquery: `NOT IN` is never `TRUE`, so no row, on both sides.
#guard runT (notInPlan "r") = some []
#guard runT (notInJoin "r") = some []
-- No `NULL` in the subquery: the keys not in it, duplicates kept; the `NULL` key is
-- `NULL` against every row, and dropped.
#guard runT (notInPlan "s") = some [["1"], ["1"], ["3"]]
#guard decorrelated "s" = some (some [["1"], ["1"], ["3"]], .equiv)
-- An empty subquery: every row, the `NULL` key included.
#guard runT (notInPlan "none") = some [["1"], ["1"], ["2"], ["3"], ["NULL"]]
#guard decorrelated "none" = some (some [["1"], ["1"], ["2"], ["3"], ["NULL"]], .equiv)

end Sqlemma.Tests.Decorrelate
