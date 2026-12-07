module

public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Pushing dependent joins down

Computable rules that move a dependent join below the operator at the top of its
right side (`SPEC.md` §8.2 item 2, §12 M3.4), toward the point where the right
side no longer reads the left row and `depJoinToJoin` (`Rewrite/DepJoin.lean`)
makes it a `join`. Soundness proofs live in `Laws/DepJoinPush.lean`.

* `depJoinFilter`: a filter at the top of the right side becomes part of the join
  condition, as `CASE WHEN e THEN c ELSE FALSE END`. The `CASE` keeps the
  original's evaluation exactly: the filter's predicate `e` is evaluated on every
  right row, and the condition `c` only on the rows where `e` is `TRUE`. Folding
  the filter in as `e AND c` would evaluate `c` on the rows the filter drops too,
  which can add an error (`AND` evaluates both operands, `SPEC.md` §6.3). A right
  row the filter drops now contributes a `FALSE` condition, which no join kind
  can tell from a missing row. Every kind, `.equiv`.
* `depJoinProject`: a column projection (`Exprs.asCols`) at the top of the right
  side moves above the dependent join: the condition reads each projected column
  as the column it selects, and for the kinds that output the right row (`inner`,
  `left`, `single`) a `project` above the join selects the left row and the
  projected columns. A `NULL`-padded right row projects to a `NULL`-padded row,
  so `left` and `single` agree too. Every kind, `.equiv`. *Ceiling:* a projection
  that computes expressions is not moved: for `left` and `single` the
  expressions would be evaluated on `NULL`-padded rows, and for the other kinds
  the condition would evaluate them lazily, removing errors. *Upgrade path:* for
  `inner`, a `project` above a dependent join on `TRUE` and a filter on the
  condition, which evaluates the expressions on exactly the original's rows.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## A filter on the right side -/

/-- `FALSE`, as a literal. -/
def Expr.falseLit {Γ : Ctx D} : Expr D Γ D.boolTy := .lit (some (D.ofBool false))

/-- Rewrite `l ⋈dep[c] σ[e](r)` to `l ⋈dep[CASE WHEN e THEN c ELSE FALSE END] r`,
for every kind, with `e` read over the joined row. Certifies `.equiv`
(`depJoinFilter_sound`). -/
def depJoinFilter : Rule D
  | _, _, .depJoin k l (.filter r e) c =>
    some (.depJoin k l r (.ite (e.rename Ren.merge) c .falseLit), .equiv)
  | _, _, _ => none

/-! ## A column projection on the right side -/

/-- Read a column of `a ++ b'`, with `b'` the columns `cols` selects from `b`, as a
column of `a ++ b`: a left column is itself, and a right column is the column of
`b` it selects. -/
def Col.selectRight {a b b' : Schema D} (cols : Cols b b') {t : D.Ty} (c : Col (a ++ b') t) :
    Col (a ++ b) t :=
  match Col.split c with
  | .inl c => Col.inl c
  | .inr c => Col.inr (cols.get c)

/-- The columns of a join of kind `k` over a right side of schema `b` that make up
its output over the right columns `cols` selects: for the kinds that output the
right row, the left row and the selected right columns; for the others, every
column, since their output does not depend on the right side's schema. -/
def DepKind.keepCols {a b b' : Schema D} (cols : Cols b b') :
    (k : DepKind) → Cols (k.toJoin.out D a b) (k.toJoin.out D a b')
  | .inner => ((Cols.id a).map Col.inl).append (cols.map Col.inr)
  | .left => ((Cols.id a).map Col.inl).append (cols.map Col.inr)
  | .single => ((Cols.id a).map Col.inl).append (cols.map Col.inr)
  | .semi => Cols.id a
  | .anti => Cols.id a
  | .antiNA => Cols.id a
  | .mark => Cols.id (a ++ [D.boolTy])
  | .mark2 => Cols.id (a ++ [D.boolTy])

/-- The condition of a dependent join over a right side `π[cols](r)`, read over the
joined row of `r` instead. -/
def Expr.selectRight {Γ : Ctx D} {a b b' : Schema D} (cols : Cols b b')
    (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) : Expr D (.row (a ++ b) :: Γ) D.boolTy :=
  c.rename (Ren.mapHead (Col.selectRight cols))

/-- The dependent join of `l` with `r` on `c` read through `cols`: what a dependent
join of kind `k` of `l` with `π[cols](r)` on `c` becomes. For `inner`, `left`
and `single`, a `project` above it selects the left row and the selected
columns; the other kinds' output does not depend on the right side's schema. -/
def depJoinSelectRight {Γ : Ctx D} {a b b' : Schema D} (l : Plan D Γ a)
    (r : Plan D (.row a :: Γ) b) (cols : Cols b b') (c : Expr D (.row (a ++ b') :: Γ) D.boolTy) :
    (k : DepKind) → Plan D Γ (k.toJoin.out D a b')
  | .inner =>
    .project (.depJoin .inner l r (c.selectRight cols)) (Exprs.ofCols (DepKind.keepCols cols .inner))
  | .left =>
    .project (.depJoin .left l r (c.selectRight cols)) (Exprs.ofCols (DepKind.keepCols cols .left))
  | .single =>
    .project (.depJoin .single l r (c.selectRight cols))
      (Exprs.ofCols (DepKind.keepCols cols .single))
  | .semi => (.depJoin .semi l r (c.selectRight cols) : Plan D Γ a)
  | .anti => (.depJoin .anti l r (c.selectRight cols) : Plan D Γ a)
  | .antiNA => (.depJoin .antiNA l r (c.selectRight cols) : Plan D Γ a)
  | .mark => (.depJoin .mark l r (c.selectRight cols) : Plan D Γ (a ++ [D.boolTy]))
  | .mark2 => (.depJoin .mark2 l r (c.selectRight cols) : Plan D Γ (a ++ [D.boolTy]))

/-- Rewrite `l ⋈dep[c] π[cols](r)`, for a column selection `cols`, to the dependent
join of `l` with `r` on `c` read through `cols` (`depJoinSelectRight`). Certifies
`.equiv` (`depJoinProject_sound`). -/
def depJoinProject : Rule D
  | _, _, .depJoin k l (.project r es) c =>
    es.asCols.map fun cols => (depJoinSelectRight l r cols c k, .equiv)
  | _, _, _ => none

end Sqlemma
