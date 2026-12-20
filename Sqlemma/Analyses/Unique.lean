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

/-- Extract the variable when an expression is `.var v`. -/
def Expr.asVar? {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Option (Var Γ t)
  | .var v => some v
  | _ => none

/-- Generic helper for `extractEquiRightCols` and `extractEquiLeftCols` with
unconstrained context and type indices (`SPEC.md` §4.3). -/
def extractEquiRightColsAux {Γ : Ctx D} {a b : Schema D}
    (splitVar : {t : D.Ty} → Var Γ t → Option (Sum (Col a t) (Col b t))) :
    {t : D.Ty} → Expr D Γ t → Σ ks, Cols b ks
  | _, .and c₁ c₂ =>
    let r₁ := extractEquiRightColsAux splitVar c₁
    let r₂ := extractEquiRightColsAux splitVar c₂
    ⟨r₁.1 ++ r₂.1, r₁.2.append r₂.2⟩
  | _, .eq (t := t) e₁ e₂ =>
    if D.eqIsKeyEq t then
      match e₁.asVar?, e₂.asVar? with
      | some v₁, some v₂ =>
        match splitVar v₁, splitVar v₂ with
        | some (.inl _), some (.inr cb) => ⟨[t], .cons cb .nil⟩
        | some (.inr cb), some (.inl _) => ⟨[t], .cons cb .nil⟩
        | _, _ => ⟨[], .nil⟩
      | _, _ => ⟨[], .nil⟩
    else ⟨[], .nil⟩
  | _, _ => ⟨[], .nil⟩

/-- Split a variable in `.row (a ++ b) :: Γ` into left/right head columns, or
`none` for outer variables. -/
def splitHeadJoinVar {Γ : Ctx D} {a b : Schema D} {t : D.Ty} :
    Var (.row (a ++ b) :: Γ) t → Option (Sum (Col a t) (Col b t))
  | .here c => some c.split
  | .there _ => none

/-- Swap the two sides of a `Sum`. -/
def swapSum {α β : Type} : Sum α β → Sum β α
  | .inl x => .inr x
  | .inr y => .inl y

/-- Collect every right column `cb : Col b t` equated to some left column
`ca : Col a t` via `.eq` (in either operand order) at a type with `D.eqIsKeyEq t = true`
among the top-level `.and` conjuncts of `c`. -/
def extractEquiRightCols {Γ : Ctx D} {a b : Schema D}
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) : Σ ks, Cols b ks :=
  extractEquiRightColsAux splitHeadJoinVar c

/-- Collect every left column `ca : Col a t` equated to some right column
`cb : Col b t` via `.eq` (in either operand order) at a type with `D.eqIsKeyEq t = true`
among the top-level `.and` conjuncts of `c`. -/
def extractEquiLeftCols {Γ : Ctx D} {a b : Schema D}
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) : Σ ks, Cols a ks :=
  extractEquiRightColsAux (fun v => (splitHeadJoinVar v).map swapSum) c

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
* `join .inner` propagates keys when `cols` contains keys of both sides, or
  when `cols` contains a unique key of one side and `c` equates a unique key of
  the other side to columns of the first (`extractEquiRightCols` /
  `extractEquiLeftCols`). `join .left` propagates keys when `cols` contains a
  left key and either a right key or `c` equates a right unique key to left
  columns. `full` returns `false`.
* `semi`, `anti`, `antiNA`, `mark`, `mark2`, and `single` joins (dependent or
  not) emit at most one output row per left row, so any unique key of the left
  input carries over (`cols` or `cols.filterLeft.2`). Dependent `inner`/`left`
  and `relRef` answer `false`. -/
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
  | _, _, .join .inner l r c, cols =>
    (Plan.uniqueKeys C l cols.filterLeft.2 &&
      (Plan.uniqueKeys C r cols.filterRight.2 ||
        Plan.uniqueKeys C r (extractEquiRightCols c).2)) ||
    (Plan.uniqueKeys C r cols.filterRight.2 &&
      Plan.uniqueKeys C l (extractEquiLeftCols c).2)
  | _, _, .join .left l r c, cols =>
    Plan.uniqueKeys C l cols.filterLeft.2 &&
      (Plan.uniqueKeys C r cols.filterRight.2 ||
        Plan.uniqueKeys C r (extractEquiRightCols c).2)
  | _, _, .join .full _ _ _, _ => false
  | _, _, .join .semi l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .anti l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .antiNA l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .join .mark l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
  | _, _, .join .mark2 l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
  | _, _, .join .single l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
  | _, _, .depJoin .semi l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .anti l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .antiNA l _ _, cols => Plan.uniqueKeys C l cols
  | _, _, .depJoin .inner _ _ _, _ => false
  | _, _, .depJoin .left _ _ _, _ => false
  | _, _, .depJoin .mark l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
  | _, _, .depJoin .mark2 l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
  | _, _, .depJoin .single l _ _, cols => Plan.uniqueKeys C l cols.filterLeft.2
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

/-- Structural core of `Plan.funcDepCol` that descends through wrappers without
re-checking `Plan.uniqueKeys` at every unary node (keeping `funcDepCol` linear on
operator chains). `Plan.uniqueKeys` is checked once at the entry point and when
an inner/left join projects `lhs` to a single input side. -/
def Plan.funcDepColCore (C : List (Constraint D)) {Γ : Ctx D} :
    {s ls : Schema D} → {t : D.Ty} → Plan D Γ s → Cols s ls → Col s t → Bool
  | _, _, _, .scan _, _, _ => false
  | _, _, _, .values _, _, _ => false
  | _, _, _, .filter p' _, lhs, col => Plan.funcDepColCore C p' lhs col
  | _, _, _, .distinct p', lhs, col => Plan.funcDepColCore C p' lhs col
  | _, _, _, .limit p' _ _ _, lhs, col => Plan.funcDepColCore C p' lhs col
  | _, _, _, .setOp .except _ l _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .setOp .intersect _ l r, lhs, col =>
    Plan.funcDepColCore C l lhs col || Plan.funcDepColCore C r lhs col
  | _, _, _, .setOp .union _ _ _, _, _ => false
  | _, _, _, .project p' es, lhs, col =>
    match es.get col with
    | .lit _ => true
    | .var (.here orig) =>
      match Exprs.extractCols es lhs with
      | some origLhs => origLhs.contains orig || Plan.funcDepColCore C p' origLhs orig
      | none => false
    | _ => false
  | _, _, _, .join .inner l r _, lhs, col =>
    match col.split with
    | .inl ca =>
      let lLhs := lhs.filterLeft.2
      Plan.uniqueKeys C l lLhs || Plan.funcDepColCore C l lLhs ca
    | .inr cb =>
      let rLhs := lhs.filterRight.2
      Plan.uniqueKeys C r rLhs || Plan.funcDepColCore C r rLhs cb
  | _, _, _, .join .left l _ _, lhs, col =>
    match col.split with
    | .inl ca =>
      let lLhs := lhs.filterLeft.2
      Plan.uniqueKeys C l lLhs || Plan.funcDepColCore C l lLhs ca
    | .inr _ => false
  | _, _, _, .join .full _ _ _, _, _ => false
  | _, _, _, .join .semi l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .join .anti l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .join .antiNA l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .join .mark _ _ _, _, _ => false
  | _, _, _, .join .mark2 _ _ _, _, _ => false
  | _, _, _, .join .single _ _ _, _, _ => false
  | _, _, _, .aggregate _ _ _, _, _ => false
  | _, _, _, .window p' _, lhs, col =>
    match col.split with
    | .inl ca => Plan.funcDepColCore C p' lhs.filterLeft.2 ca
    | .inr _ => false
  | _, _, _, .depJoin .semi l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .depJoin .anti l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .depJoin .antiNA l _ _, lhs, col => Plan.funcDepColCore C l lhs col
  | _, _, _, .depJoin _ _ _ _, _, _ => false
  | _, _, _, .letRel _ body, lhs, col => Plan.funcDepColCore C body lhs col
  | _, _, _, .letRec _ _ _ body, lhs, col => Plan.funcDepColCore C body lhs col
  | _, _, _, .relRef _, _, _ => false
  | _, _, _, .opaquePlan _ _, _, _ => false

/-- Whether `lhs` functionally determines single column `col` on plan `p` under
constraints `C`. -/
def Plan.funcDepCol (C : List (Constraint D)) {Γ : Ctx D} {s ls : Schema D} {t : D.Ty}
    (p : Plan D Γ s) (lhs : Cols s ls) (col : Col s t) : Bool :=
  lhs.contains col || Plan.uniqueKeys C p lhs || Plan.funcDepColCore C p lhs col

/-- Whether functional dependency `lhs → rhs` is guaranteed on plan `p` under
constraints `C` (`SPEC.md` §7): any two rows agreeing on `lhs` by grouping-key
equality also agree on `rhs` by grouping-key equality. -/
def Plan.funcDeps (C : List (Constraint D)) {Γ : Ctx D} {s ls rs : Schema D}
    (p : Plan D Γ s) (lhs : Cols s ls) (rhs : Cols s rs) : Bool :=
  rhs.allP (Plan.funcDepCol C p lhs)

end Sqlemma
