module

public import Sqlemma.Core.Constraint
public import Sqlemma.Core.Plan

/-!
# Cardinality, unique-key and functional-dependency analyses

Computable static analyses on plans (`SPEC.md` §7):

* `Plan.atMostOneRow C p`: `p` returns zero or one row (`Plan.AtMostOneRow`).
* `Plan.uniqueKeys C p cols`: no two rows of `p` agree on `cols` by grouping-key
  equality (`Plan.UniqueKeys`).
* `Plan.funcDeps C p lhs rhs`: rows of `p` agreeing on `lhs` by grouping-key
  equality also agree on `rhs` (`Plan.FuncDep`).

Every analysis is sound and conservative: `true` is a guarantee, `false` means
"not shown". Soundness proofs live in `Analyses/UniqueSound.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- If every column selected by `cols` in `es` is a direct column reference
`.var (.here orig)` of the input row, recover the corresponding input columns. -/
def Exprs.extractCols {Γ : Ctx D} {s ts : Schema D} (es : Exprs D (.row s :: Γ) ts) :
    {ks : Schema D} → Cols ts ks → Option (Cols s ks)
  | _, .nil => some .nil
  | _, .cons c cs =>
    match es.get c with
    | .var (.here orig) =>
      match Exprs.extractCols es cs with
      | some origs => some (.cons orig origs)
      | none => none
    | _ => none

/-- Whether a plan is syntactically the empty `VALUES` literal `.values .nil`. -/
def Plan.isEmptyValues {Γ : Ctx D} {s : Schema D} : Plan D Γ s → Bool
  | .values .nil => true
  | _ => false

/-- Whether a join of kind `k`, evaluated one left row at a time, outputs at most
one row for each left row whatever its right rows are: every kind but `inner` and
`left` (`DepKind.joinRows`). -/
def DepKind.oneRowPerLeft : DepKind → Bool
  | .inner | .left => false
  | .semi | .anti | .antiNA | .mark | .mark2 | .single => true

/-- Whether a plan is guaranteed to return at most one row under constraints `C`
(`SPEC.md` §7).

Conservative simplifications:
* `VALUES` checks only zero-row and one-row literals.
* `UNION` checks only an empty `.values .nil` input on either side.
* `FULL OUTER JOIN` returns `false` (unmatched rows from both sides can yield two rows).
* The joins of M3.2 and `depJoin` output at most one row per left row
  (`DepKind.oneRowPerLeft`), or, for `inner` and `left`, per left and right row;
  a `depJoin`'s right side must then have at most one row under every left row.
* `relRef` is answered `false`: the analysis does not look at the bound plan. The
  upgrade is to carry what is known about each relation variable down from its
  `letRel`. -/
def Plan.atMostOneRow (C : List (Constraint D)) {Γ : Ctx D} :
    {s : Schema D} → Plan D Γ s → Bool
  | _, .scan t => Constraint.tableHasEmptyKey C t
  | _, .values .nil => true
  | _, .values (.cons _ .nil) => true
  | _, .values _ => false
  | _, .filter p _ => Plan.atMostOneRow C p
  | _, .project p _ => Plan.atMostOneRow C p
  | _, .distinct p => Plan.atMostOneRow C p
  | _, .join .inner l r _ => Plan.atMostOneRow C l && Plan.atMostOneRow C r
  | _, .join .left l r _ => Plan.atMostOneRow C l && Plan.atMostOneRow C r
  | _, .join .full _ _ _ => false
  | _, .join .semi l _ _ => Plan.atMostOneRow C l
  | _, .join .anti l _ _ => Plan.atMostOneRow C l
  | _, .join .antiNA l _ _ => Plan.atMostOneRow C l
  | _, .join .mark l _ _ => Plan.atMostOneRow C l
  | _, .join .mark2 l _ _ => Plan.atMostOneRow C l
  | _, .join .single l _ _ => Plan.atMostOneRow C l
  | _, .depJoin k l r _ => Plan.atMostOneRow C l && (k.oneRowPerLeft || Plan.atMostOneRow C r)
  | _, .letRel _ body => Plan.atMostOneRow C body
  | _, .letRec _ _ _ body => Plan.atMostOneRow C body
  | _, .relRef _ => false
  | _, .setOp .union _ l r =>
    (l.isEmptyValues && Plan.atMostOneRow C r) ||
      (r.isEmptyValues && Plan.atMostOneRow C l)
  | _, .setOp .intersect _ l r => Plan.atMostOneRow C l || Plan.atMostOneRow C r
  | _, .setOp .except _ l _ => Plan.atMostOneRow C l
  | _, .limit p _ fetch _ =>
    (match fetch with
      | some 0 | some 1 => true
      | _ => false) || Plan.atMostOneRow C p
  | _, .aggregate _ .scalar _ => true
  | _, .aggregate p (.keys _) _ => Plan.atMostOneRow C p
  | _, .window p _ => Plan.atMostOneRow C p
  | _, .opaquePlan _ _ => false

/-- Whether column selection `cols` is guaranteed to be a unique key of `p`
under constraints `C` (`SPEC.md` §7): no two rows of `p` agree on `cols` by
grouping-key equality.

Conservative simplifications:
* `project` tracks only direct column references (`Exprs.extractCols`), not
  injective expressions.
* `join` checks only that `cols` contains a unique key of each side (`inner`/`left`),
  not equi-join key transfer across the join condition; `full` returns `false` unless
  the input is empty/singleton.
* `semi`, `anti` and `antiNA` joins, dependent or not, output a sub-bag of their
  left input, so a key of the left input is one of theirs. The other M3.2 kinds
  and dependent `inner`/`left` answer `false`; the upgrade for `mark`, `mark2` and
  `single` is that each outputs one row per left row extending it, so a key of the
  left columns carries over, as `join .left` checks with `Cols.filterLeft`.
  `relRef` answers `false`, as in `Plan.atMostOneRow`. -/
def Plan.uniqueKeys (C : List (Constraint D)) {Γ : Ctx D} :
    {s ks : Schema D} → Plan D Γ s → Cols s ks → Bool
  | _, _, .scan t, cols => Constraint.tableHasUnique C t cols
  | _, _, .values .nil, _ => true
  | _, _, .values (.cons _ .nil), _ => true
  | _, _, .values _, _ => false
  | _, _, .filter p _, cols => Plan.uniqueKeys C p cols
  | _, _, .project p es, cols =>
    Plan.atMostOneRow C p ||
    match Exprs.extractCols es cols with
    | some origs => Plan.uniqueKeys C p origs
    | none => false
  | s, _, .distinct p, cols => (Cols.id s).subset cols || Plan.uniqueKeys C p cols
  | _, _, .join .inner l r _, cols =>
    Plan.uniqueKeys C l cols.filterLeft.2 && Plan.uniqueKeys C r cols.filterRight.2
  | _, _, .join .left l r _, cols =>
    Plan.uniqueKeys C l cols.filterLeft.2 && Plan.uniqueKeys C r cols.filterRight.2
  | _, _, .join .full _ _ _, _ => false
  | _, _, .join .semi l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .anti l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .antiNA l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .mark _ _ _, _ => false
  | _, _, .join .mark2 _ _ _, _ => false
  | _, _, .join .single _ _ _, _ => false
  | _, _, .depJoin .semi l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .anti l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .antiNA l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .inner _ _ _, _ => false
  | _, _, .depJoin .left _ _ _, _ => false
  | _, _, .depJoin .mark _ _ _, _ => false
  | _, _, .depJoin .mark2 _ _ _, _ => false
  | _, _, .depJoin .single _ _ _, _ => false
  | _, _, .letRel _ body, cols => Plan.uniqueKeys C body cols
  | _, _, .letRec _ _ _ body, cols => Plan.uniqueKeys C body cols
  | _, _, .relRef _, _ => false
  | s, _, .setOp .union false _ _, cols => (Cols.id s).subset cols
  | _, _, .setOp .union true l r, cols =>
    (l.isEmptyValues && Plan.uniqueKeys C r cols) ||
      (r.isEmptyValues && Plan.uniqueKeys C l cols)
  | s, _, .setOp .intersect all l r, cols =>
    (!all && (Cols.id s).subset cols) || Plan.uniqueKeys C l cols || Plan.uniqueKeys C r cols
  | s, _, .setOp .except all l _, cols =>
    (!all && (Cols.id s).subset cols) || Plan.uniqueKeys C l cols
  | _, _, .limit p _ fetch _, cols =>
    (match fetch with
      | some 0 | some 1 => true
      | _ => false) || Plan.uniqueKeys C p cols
  | _, _, .aggregate _ .scalar _, _ => true
  | _, _, .aggregate (ks := gks) p (.keys _) _, cols =>
    Plan.atMostOneRow C p || ((Cols.id gks).map Col.inl).subset cols
  | _, _, .window p _, cols => Plan.uniqueKeys C p cols.filterLeft.2
  | _, _, .opaquePlan _ _, _ => false

/-- Whether `lhs` functionally determines single column `col` on plan `p` under
constraints `C`. -/
def Plan.funcDepCol (C : List (Constraint D)) {Γ : Ctx D} :
    {s ls : Schema D} → {t : D.Ty} → Plan D Γ s → Cols s ls → Col s t → Bool
  | _, _, _, .scan t, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.scan (Γ := Γ) t) lhs
  | _, _, _, .values rs, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.values rs) lhs
  | _, _, _, .filter p' e, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.filter p' e) lhs || Plan.funcDepCol C p' lhs col
  | _, _, _, .distinct p', lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.distinct p') lhs || Plan.funcDepCol C p' lhs col
  | _, _, _, .limit p' ks fetch off, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.limit p' ks fetch off) lhs ||
      Plan.funcDepCol C p' lhs col
  | _, _, _, .setOp .except all l r, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.setOp .except all l r) lhs ||
      Plan.funcDepCol C l lhs col
  | _, _, _, .setOp .intersect all l r, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.setOp .intersect all l r) lhs ||
      Plan.funcDepCol C l lhs col || Plan.funcDepCol C r lhs col
  | _, _, _, .setOp .union all l r, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.setOp .union all l r) lhs
  | _, _, _, .project p' es, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.project p' es) lhs ||
      match es.get col with
      | .lit _ => true
      | .var (.here orig) =>
        match Exprs.extractCols es lhs with
        | some origLhs => Plan.funcDepCol C p' origLhs orig
        | none => false
      | _ => false
  | _, _, _, .join .inner l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .inner l r c) lhs ||
      match col.split with
      | .inl ca => Plan.funcDepCol C l lhs.filterLeft.2 ca
      | .inr cb => Plan.funcDepCol C r lhs.filterRight.2 cb
  | _, _, _, .join .left l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .left l r c) lhs ||
      match col.split with
      | .inl ca => Plan.funcDepCol C l lhs.filterLeft.2 ca
      | .inr _ => false
  | _, _, _, .join .full l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .full l r c) lhs
  | _, _, _, .join .semi l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .semi l r c) lhs || Plan.funcDepCol C l lhs col
  | _, _, _, .join .anti l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .anti l r c) lhs || Plan.funcDepCol C l lhs col
  | _, _, _, .join .antiNA l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .antiNA l r c) lhs ||
      Plan.funcDepCol C l lhs col
  | _, _, _, .join .mark l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .mark l r c) lhs
  | _, _, _, .join .mark2 l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .mark2 l r c) lhs
  | _, _, _, .join .single l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.join .single l r c) lhs
  | _, _, _, .aggregate p' g aggs, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.aggregate p' g aggs) lhs
  | _, _, _, .window p' calls, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.window p' calls) lhs ||
      match col.split with
      | .inl ca => Plan.funcDepCol C p' lhs.filterLeft.2 ca
      | .inr _ => false
  | _, _, _, .depJoin .semi l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.depJoin .semi l r c) lhs ||
      Plan.funcDepCol C l lhs col
  | _, _, _, .depJoin .anti l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.depJoin .anti l r c) lhs ||
      Plan.funcDepCol C l lhs col
  | _, _, _, .depJoin .antiNA l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.depJoin .antiNA l r c) lhs ||
      Plan.funcDepCol C l lhs col
  | _, _, _, .depJoin k l r c, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.depJoin k l r c) lhs
  | _, _, _, .letRel b body, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.letRel b body) lhs || Plan.funcDepCol C body lhs col
  | _, _, _, .letRec all base step body, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.letRec all base step body) lhs ||
      Plan.funcDepCol C body lhs col
  | _, _, _, .relRef v, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.relRef v) lhs
  | _, _, _, .opaquePlan op ps, lhs, col =>
    lhs.contains col || Plan.uniqueKeys C (.opaquePlan op ps) lhs

/-- Whether functional dependency `lhs → rhs` is guaranteed on plan `p` under
constraints `C` (`SPEC.md` §7): any two rows agreeing on `lhs` by grouping-key
equality also agree on `rhs` by grouping-key equality. -/
def Plan.funcDeps (C : List (Constraint D)) {Γ : Ctx D} {s ls rs : Schema D}
    (p : Plan D Γ s) (lhs : Cols s ls) (rhs : Cols s rs) : Bool :=
  rhs.allP (Plan.funcDepCol C p lhs)

end Sqlemma
