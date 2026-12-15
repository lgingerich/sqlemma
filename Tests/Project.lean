import Sqlemma.Rewrite.Project
import Tests.Support

/-!
# `#guard` tests of the projection laws and rules

For each law of `Laws/Project.lean`, both sides are evaluated with `exec` on the
inputs of `Tests/Support.lean` (`NULL`s, duplicate rows, an empty input and a row
on which an expression fails), with inner projections that can and cannot fail
and outer lists that keep, drop, reorder, duplicate or lazily read the inner
columns. Each rule is shown to fire on a match, agreeing with `exec` and
returning the strongest certified `Guarantee`, and to return `none` on a near
miss; so are the helpers `Exprs.select`, `Exprs.asCols`, `Cols.contains`,
`Cols.sameAs` and `Exprs.errorFreeExcept`.

The non-laws are pinned as counterexamples: fusion and pruning at `Equiv` when
an inner expression the outer list does not read fails. A further case shows that
pruning's condition is finer than fusion's: an inner list with a failing
*selected* expression prunes at `Equiv`, since both sides fail.
-/

namespace Sqlemma.Tests.Project

open Sqlemma.Tests Sqlemma.Tests.Support

/-! ## Helpers -/

/-- Three integer columns. -/
abbrev I3 : Schema P := [.int, .int, .int]

/-- `1 / c₀, c₀`: the first fails on zero. -/
def riskyFirst : Exprs P [.row I1] I2 := .cons (call2 .div (int 1) c0) (.cons c0 .nil)

/-- The two columns of `I2`. -/
def col0 : Col I2 .int := .here
def col1 : Col I2 .int := .there .here

/-- Column lists over `I2`: the identity, the swap, each column alone, and the
first column duplicated in front of both. -/
def idCols : Cols I2 I2 := Cols.id I2
def swapCols : Cols I2 I2 := .cons col1 (.cons col0 .nil)
def firstOnly : Cols I2 [.int] := .cons col0 .nil
def secondOnly : Cols I2 [.int] := .cons col1 .nil
def dupFirst : Cols I2 I3 := .cons col0 (.cons col0 (.cons col1 .nil))

/-- A column list as an outer projection's expressions. -/
def cols {u : Schema P} (cs : Cols I2 u) : Exprs P [.row I2] u := Exprs.ofCols cs

/-- `c₀, COALESCE(c₀, c₁)`: reads `c₁` only where `c₀` is `NULL`. -/
def lazyEs : Exprs P [.row I2] I2 := .cons c0 (.cons (.coalesce c0 c1) .nil)
/-- `c₀ + c₁`: reads both columns. -/
def sumEs : Exprs P [.row I2] [.int] := .cons (call2 .add c0 c1) .nil

/-- Both sides of fusion: the stacked projections and the fused one. -/
def fused {u : Schema P} (p : Plan P [] I1) (es₁ : Exprs P [.row I1] I2)
    (es₂ : Exprs P [.row I2] u) : Plan P [] u × Plan P [] u :=
  (.project (.project p es₁) es₂, .project p (es₂.subst (Sub.ofExprs es₁)))

/-- Both sides of pruning: the stacked projections and the pruned one. -/
def pruned {u : Schema P} (p : Plan P [] I1) (es : Exprs P [.row I1] I2) (cs : Cols I2 u) :
    Plan P [] u × Plan P [] u :=
  (.project (.project p es) (cols cs), .project p (es.select cs))

/-- The cases of fusion over every input, for each inner list. -/
def fuseCases {u : Schema P} (inner : List (Exprs P [.row I1] I2)) (es₂ : Exprs P [.row I2] u) :
    List (Plan P [] u × Plan P [] u) :=
  inner.flatMap fun es₁ => inputs.map fun p => fused p es₁ es₂

/-- Over all cases, the sides agree wherever the original succeeds: the law holds
at `RefinesRemoveErr` on these cases. -/
def removesOnly {s : Schema P} (cases : List (Plan P [] s × Plan P [] s)) : Bool :=
  cases.all fun (p, q) => (run p).isNone || same p q

/-- Over all cases, the sides agree, errors included: the law holds at `Equiv`. -/
def allSame {s : Schema P} (cases : List (Plan P [] s × Plan P [] s)) : Bool :=
  cases.all fun (p, q) => same p q

/-! ## Helpers: `Exprs.select`, `Cols.contains`, `Cols.sameAs`, `Exprs.asCols` -/

-- `select` picks expressions by position, in the selection's order, with repeats.
#guard runBag (.project nums (safeEs.select swapCols)) =
  some [["0", "NULL"], ["1", "1"], ["1", "1"], ["2", "2"]]
#guard runBag (.project nums (safeEs.select dupFirst)) =
  some [["1", "1", "1"], ["1", "1", "1"], ["2", "2", "2"], ["NULL", "NULL", "0"]]
#guard runBag (.project nums (safeEs.select (.nil : Cols I2 []))) = some [[], [], [], []]

#guard swapCols.contains col0 && swapCols.contains col1
#guard firstOnly.contains col0 && !firstOnly.contains col1
#guard !(Cols.nil : Cols I2 []).contains col0
#guard dupFirst.contains col1

#guard idCols.sameAs idCols && swapCols.sameAs swapCols
#guard !swapCols.sameAs idCols
-- A strict prefix and a longer list are not the same selection.
#guard !firstOnly.sameAs idCols && !idCols.sameAs firstOnly && !dupFirst.sameAs idCols

-- `asCols` reads back a column list; any other expression, or a column of an outer
-- frame, gives `none`.
#guard ((cols swapCols).asCols.map (·.sameAs swapCols)) = some true
#guard ((cols dupFirst).asCols.map (·.sameAs dupFirst)) = some true
#guard ((Exprs.nil : Exprs P [.row I2] []).asCols.map (·.sameAs (.nil : Cols I2 []))) = some true
#guard riskyEs.asCols.isNone
#guard lazyEs.asCols.isNone
#guard (Exprs.cons (.var (.there (.here .here))) .nil : Exprs P [.row I1, .row I1] I1).asCols.isNone

-- `errorFreeExcept` asks error-freedom of the unselected expressions only.
#guard riskyEs.errorFreeExcept fun c => secondOnly.contains c
#guard !riskyEs.errorFreeExcept fun c => firstOnly.contains c
#guard riskyFirst.errorFreeExcept fun c => dupFirst.contains c
#guard safeEs.errorFreeExcept fun c => (Cols.nil : Cols I2 []).contains c

/-! ## Identity: `π[c₀, …, cₙ](p) → p` -/

-- `Equiv`: the identity projection returns the input, errors included.
#guard inputs.all fun p => same (.project p (Exprs.ofCols (Cols.id I1))) p
#guard inputs.all fun p =>
  same (.project (.project p riskyEs) (cols idCols)) (.project p riskyEs)

#guard fires projectId (.project nums (Exprs.ofCols (Cols.id I1))) = some (runBag nums, .equiv)
#guard fires projectId (.project boomP (Exprs.ofCols (Cols.id I1))) = some (none, .equiv)
#guard fires projectId (.project (.project numsZ safeEs) (cols idCols)) =
  some (runBag (.project numsZ safeEs), .equiv)
-- Near misses: a permuted column list, a column list repeating a column, a list of the
-- right length with one non-column expression, a strict prefix, a non-`project` node.
#guard fires projectId (.project (.project nums safeEs) (cols swapCols)) = none
#guard fires projectId (.project (.project nums safeEs) (cols (.cons col0 (.cons col0 .nil)))) = none
#guard fires projectId (.project (.project nums safeEs) lazyEs) = none
#guard fires projectId (.project (.project nums safeEs) (cols firstOnly)) = none
#guard fires projectId nums = none

/-! ## Fusion: `π[es₂](π[es₁](p)) → π[es₂[es₁]](p)` -/

-- `Equiv` when the inner list cannot fail, whatever the outer list reads.
#guard safeEs.errorFree
#guard allSame (fuseCases [safeEs] (cols idCols))
#guard allSame (fuseCases [safeEs] (cols swapCols))
#guard allSame (fuseCases [safeEs] (cols firstOnly))
#guard allSame (fuseCases [safeEs] (cols dupFirst))
#guard allSame (fuseCases [safeEs] lazyEs)
#guard allSame (fuseCases [safeEs] sumEs)
-- `RefinesRemoveErr` when it can fail: the sides differ only where the original fails,
-- and an error disappears where the outer list does not read the failing column, or
-- reads it lazily.
#guard !riskyEs.errorFree && !riskyFirst.errorFree
#guard removesOnly (fuseCases [riskyEs, riskyFirst] (cols idCols))
#guard removesOnly (fuseCases [riskyEs, riskyFirst] (cols swapCols))
#guard removesOnly (fuseCases [riskyEs, riskyFirst] (cols dupFirst))
#guard removesOnly (fuseCases [riskyEs, riskyFirst] sumEs)
#guard differOnError (fuseCases [riskyEs, riskyFirst] (cols firstOnly))
#guard differOnError (fuseCases [riskyEs, riskyFirst] (cols secondOnly))
#guard differOnError (fuseCases [riskyEs, riskyFirst] lazyEs)
-- An outer list that reads every column evaluates every inner expression: both sides
-- agree, errors included.
#guard allSame (fuseCases [riskyEs, riskyFirst] (cols idCols))
#guard allSame (fuseCases [riskyEs, riskyFirst] sumEs)

-- Non-law at `Equiv`: `1 / c₀` fails on the zero, and the outer list `c₀` does not read
-- it. The original projects it and fails; the fused plan never evaluates it.
#guard run (fused numsZ riskyEs (cols firstOnly)).1 = none
#guard runBag (fused numsZ riskyEs (cols firstOnly)).2 =
  some [["0"], ["1"], ["1"], ["2"], ["NULL"]]
-- The same through a lazy read: `COALESCE(c₀, 1 / c₀)` evaluates `1 / c₀` only where `c₀`
-- is `NULL`, and `1 / NULL` is `NULL`.
#guard run (fused numsZ riskyEs lazyEs).1 = none
#guard runBag (fused numsZ riskyEs lazyEs).2 =
  some [["0", "0"], ["1", "1"], ["1", "1"], ["2", "2"], ["NULL", "NULL"]]
-- An outer list that reads the failing column fails on both sides.
#guard run (fused numsZ riskyEs (cols secondOnly)).1 = none
#guard run (fused numsZ riskyEs (cols secondOnly)).2 = none

#guard fires projectFuse (.project (.project numsZ riskyEs) (cols firstOnly)) =
  some (some [["0"], ["1"], ["1"], ["2"], ["NULL"]], .refinesRemoveErr)
#guard fires projectFuse (.project (.project nums safeEs) sumEs) =
  some (runBag (.project (.project nums safeEs) sumEs), .equiv)
#guard fires projectFuse (.project (.project nums safeEs) lazyEs) =
  some (runBag (.project (.project nums safeEs) lazyEs), .equiv)
-- Near misses: a single projection, a projection over a filter, a filter over a projection.
#guard fires projectFuse (.project nums safeEs) = none
#guard fires projectFuse (.project (.filter (.project nums safeEs) (bool true)) sumEs) = none
#guard fires projectFuse (.filter (.project nums safeEs) (bool true)) = none

/-! ## Pruning: `π[cs](π[es](p)) → π[es.select cs](p)` -/

-- The pruned plan is the fused one on a column list (`Exprs.ofCols_subst_ofExprs`).
#guard inputs.all fun p =>
  same (pruned p riskyEs firstOnly).2 (fused p riskyEs (cols firstOnly)).2
-- `RefinesRemoveErr` always; an error disappears when a failing expression is dropped.
#guard removesOnly ([riskyEs, riskyFirst].flatMap fun es => inputs.map fun p => pruned p es dupFirst)
#guard differOnError ([riskyEs, riskyFirst].flatMap fun es => inputs.map fun p => pruned p es firstOnly)
-- `Equiv` when every dropped expression cannot fail.
#guard allSame ([safeEs, riskyEs, riskyFirst].flatMap fun es => inputs.map fun p => pruned p es dupFirst)
#guard allSame (inputs.map fun p => pruned p riskyEs secondOnly)
#guard allSame (inputs.map fun p => pruned p riskyFirst firstOnly)

-- Non-law at `Equiv`: dropping the failing `1 / c₀` removes the original's error.
#guard run (pruned numsZ riskyEs firstOnly).1 = none
#guard runBag (pruned numsZ riskyEs firstOnly).2 = some [["0"], ["1"], ["1"], ["2"], ["NULL"]]
-- The condition is finer than fusion's: `c₀, 1 / c₀` is not error-free, yet keeping only
-- `1 / c₀` drops nothing that fails. Both sides fail on the zero and agree elsewhere, so
-- pruning certifies `.equiv` here, while fusion certifies only `.refinesRemoveErr`.
#guard run (pruned numsZ riskyEs secondOnly).1 = none
#guard run (pruned numsZ riskyEs secondOnly).2 = none
#guard runBag (pruned nums riskyEs secondOnly).2 = some [["0"], ["1"], ["1"], ["NULL"]]

#guard fires projectPrune (.project (.project numsZ riskyEs) (cols secondOnly)) = some (none, .equiv)
#guard fires projectPrune (.project (.project nums riskyEs) (cols secondOnly)) =
  some (some [["0"], ["1"], ["1"], ["NULL"]], .equiv)
#guard fires projectFuse (.project (.project numsZ riskyEs) (cols secondOnly)) =
  some (none, .refinesRemoveErr)
#guard fires projectPrune (.project (.project nums safeEs) (cols dupFirst)) =
  some (runBag (.project (.project nums safeEs) (cols dupFirst)), .equiv)
#guard fires projectPrune (.project (.project numsZ riskyEs) (cols firstOnly)) =
  some (some [["0"], ["1"], ["1"], ["2"], ["NULL"]], .refinesRemoveErr)
-- Near misses: a non-column outer list, a single projection.
#guard fires projectPrune (.project (.project nums safeEs) lazyEs) = none
#guard fires projectPrune (.project nums safeEs) = none

/-! ## Through `UNION ALL`: `π[es](l ∪ r) → π[es](l) ∪ π[es](r)` -/

/-- Both sides of the push through `UNION ALL`. -/
def unioned (l r : Plan P [] I1) (es : Exprs P [.row I1] I2) : Plan P [] I2 × Plan P [] I2 :=
  (.project (.setOp .union true l r) es, .setOp .union true (.project l es) (.project r es))

-- `Equiv`, on every pair of inputs, whether the projection can fail or not.
#guard allSame ([safeEs, riskyEs, riskyFirst].flatMap fun es =>
  inputs.flatMap fun l => inputs.map fun r => unioned l r es)
-- Duplicates are kept: each side has both copies of every row.
#guard runBag (unioned nums nums safeEs).2 =
  some [["1", "1"], ["1", "1"], ["1", "1"], ["1", "1"], ["2", "2"], ["2", "2"],
    ["NULL", "0"], ["NULL", "0"]]
-- An error in either input, or in the projection on either input, fails both sides.
#guard run (unioned nums numsZ riskyEs).1 = none
#guard run (unioned nums numsZ riskyEs).2 = none
#guard run (unioned none0 boomP safeEs).2 = none

#guard fires projectPushUnion (.project (.setOp .union true nums numsZ) safeEs) =
  some (runBag (.project (.setOp .union true nums numsZ) safeEs), .equiv)
#guard fires projectPushUnion (.project (.setOp .union true nums numsZ) riskyEs) = some (none, .equiv)
-- Near misses: `UNION` without `ALL`, a union of projections, a projection of a filter.
#guard fires projectPushUnion (.project (.setOp .union false nums numsZ) safeEs) = none
#guard fires projectPushUnion (.setOp .union true (.project nums safeEs) (.project nums safeEs)) = none
#guard fires projectPushUnion (.project (.filter nums isOne) safeEs) = none

/-! ## Pulling a column projection out of an inner join -/

#guard fires projectPullJoinLeft
    (.join .inner (.project nums (Exprs.ofCols (Cols.id I1))) numsZ (.eq c0 c1)) =
  some (runBag (.join .inner (.project nums (Exprs.ofCols (Cols.id I1))) numsZ (.eq c0 c1)), .equiv)
#guard fires projectPullJoinLeft
    (.join .inner (.project nums safeEs) numsZ (bool true)) = none
#guard fires projectPullJoinLeft
    (.join .left (.project nums (Exprs.ofCols (Cols.id I1))) numsZ (bool true)) = none
#guard fires projectPullJoinLeft
    (.join .inner nums numsZ (.eq c0 c1)) = none

#guard fires projectPullJoinRight
    (.join .inner nums (.project numsZ (Exprs.ofCols (Cols.id I1))) (.eq c0 c1)) =
  some (runBag (.join .inner nums (.project numsZ (Exprs.ofCols (Cols.id I1))) (.eq c0 c1)), .equiv)
#guard fires projectPullJoinRight
    (.join .inner nums (.project numsZ safeEs) (bool true)) = none
#guard fires projectPullJoinRight
    (.join .left nums (.project numsZ (Exprs.ofCols (Cols.id I1))) (bool true)) = none
#guard fires projectPullJoinRight
    (.join .inner nums numsZ (.eq c0 c1)) = none

end Sqlemma.Tests.Project
