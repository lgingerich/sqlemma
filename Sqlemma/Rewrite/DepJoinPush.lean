module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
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
    if (e.terminates || c.errorFree) && (e.errorFree || c.terminates) then
      some (.depJoin k l r (.ite (e.rename Ren.merge) c .falseLit), .equiv)
    else none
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

/-! ## The domain of a dependent join -/

/-- `TRUE`, as a literal. -/
def Expr.trueLit {Γ : Ctx D} : Expr D Γ D.boolTy := .lit (some (D.ofBool true))

/-- `x IS NOT DISTINCT FROM y` for every pair of columns `x` of `xs` and `y` of
`ys`, as one conjunction (`TRUE` for none): grouping equality of the two rows
they select. -/
def Expr.colsNotDistinct {Γ : Ctx D} {s : Schema D} :
    {ts : Schema D} → Cols s ts → Cols s ts → Expr D (.row s :: Γ) D.boolTy
  | [], .nil, .nil => .trueLit
  | _ :: _, .cons x xs, .cons y ys =>
    .and (.notDistinct (.var (.here x)) (.var (.here y))) (colsNotDistinct xs ys)

/-- The right columns of `a ++ b`: what a row of the domain joined with the right
side keeps once the domain row is dropped. -/
def Cols.dropDomain (a b : Schema D) : Cols (a ++ b) b := (Cols.id b).map Col.inr

/-- The plan `depJoinDomain` rewrites `l ⋈dep[c] r` of kind `k` to, with the left
input `l` bound by `letRel` and read as `L`:
`π(L ⋈[CASE WHEN L IS NOT DISTINCT FROM d THEN c ELSE FALSE END] (δ(L) ⋈dep[TRUE] r))`,
the join of kind `k` of `L` with the dependent join of its distinct rows `d`, the
domain, with `r`, on grouping equality of the left row with the domain row, and
then `c`; the `project` drops the domain row (`DepKind.keepCols`). The right side
is evaluated once per distinct left row instead of once per left row, and the
dependent join's left input is unique on all its columns. -/
def depJoinOverDomain {Γ : Ctx D} {a b : Schema D} (k : DepKind) (l : Plan D Γ a)
    (r : Plan D (.row a :: Γ) b) (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Plan D Γ (k.toJoin.out D a b) :=
  .letRel l (.project (.join k.toJoin (.relRef .here) (domainJoin r) (domainCond c))
    (Exprs.ofCols (DepKind.keepCols (Cols.dropDomain a b) k)))
where
  /-- The dependent join of the domain `δ(L)`, with `L` the bound left input, with
  the right side. -/
  domainJoin {Γ : Ctx D} {a b : Schema D} (r : Plan D (.row a :: Γ) b) :
      Plan D (.rel a :: Γ) (a ++ b) :=
    .depJoin .inner (.distinct (.relRef .here)) (r.rename ((Ren.weaken Γ (.rel a)).lift (.row a)))
      .trueLit
  /-- The condition joining a left row `x` back to a row `d ++ y` of `domainJoin`:
  `CASE WHEN x IS NOT DISTINCT FROM d THEN c(x, y) ELSE FALSE END`. -/
  domainCond {Γ : Ctx D} {a b : Schema D} (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
      Expr D (.row (a ++ (a ++ b)) :: .rel a :: Γ) D.boolTy :=
    .ite (Expr.colsNotDistinct ((Cols.id a).map Col.inl) ((Cols.id a).map fun x => Col.inr (Col.inl x)))
      ((c.rename ((Ren.weaken Γ (.rel a)).lift (.row (a ++ b)))).selectRight (Cols.dropDomain a b))
      .falseLit

/-- Zero-based column position in a schema. -/
def Col.idx {s : Schema D} {t : D.Ty} : Col s t → Nat
  | .here => 0
  | .there c => c.idx + 1

/-- If `v` refers to a column in the frame at depth `d` (`0` = head frame),
return its zero-based column position. -/
def Var.colIdxAt? {Γ : Ctx D} {t : D.Ty} : Nat → Var Γ t → Option Nat
  | 0, .here c => some c.idx
  | 0, .there _ => none
  | _ + 1, .here _ => none
  | d + 1, .there v => v.colIdxAt? d

mutual

/-- Collect the zero-based column indices of the frame at depth `d` read by `e`. -/
def Expr.usedColsAt (d : Nat) {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → List Nat
  | _, .var v => match v.colIdxAt? d with | some i => [i] | none => []
  | _, .lit _ => []
  | _, .call _ es | _, .opaqueOp _ es => Exprs.usedColsAt d es
  | _, .and a b | _, .or a b | _, .coalesce a b | _, .eq a b | _, .notDistinct a b =>
    Expr.usedColsAt d a ++ Expr.usedColsAt d b
  | _, .not a | _, .isNull a => Expr.usedColsAt d a
  | _, .ite c a b => Expr.usedColsAt d c ++ Expr.usedColsAt d a ++ Expr.usedColsAt d b
  | _, .scalar _ q => Plan.usedColsAt d q
  | _, .quant _ q e => Plan.usedColsAt d q ++ Expr.usedColsAt (d + 1) e

/-- `Expr.usedColsAt` over an expression list. -/
def Exprs.usedColsAt (d : Nat) {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → List Nat
  | _, .nil => []
  | _, .cons e es => Expr.usedColsAt d e ++ Exprs.usedColsAt d es

/-- `Expr.usedColsAt` over `values` rows. -/
def Rows.usedColsAt (d : Nat) {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → List Nat
  | _, .nil => []
  | _, .cons es rs => Exprs.usedColsAt d es ++ Rows.usedColsAt d rs

/-- Collect the zero-based column indices of the frame at depth `d` read by `p`. -/
def Plan.usedColsAt (d : Nat) {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → List Nat
  | _, .scan _ => []
  | _, .values rs => Rows.usedColsAt d rs
  | _, .filter p e => Plan.usedColsAt d p ++ Expr.usedColsAt (d + 1) e
  | _, .project p es => Plan.usedColsAt d p ++ Exprs.usedColsAt (d + 1) es
  | _, .distinct p | _, .limit p _ _ _ | _, .aggregate p _ _ | _, .window p _ =>
    Plan.usedColsAt d p
  | _, .join _ l r c =>
    Plan.usedColsAt d l ++ Plan.usedColsAt d r ++ Expr.usedColsAt (d + 1) c
  | _, .depJoin _ l r c =>
    Plan.usedColsAt d l ++ Plan.usedColsAt (d + 1) r ++ Expr.usedColsAt (d + 1) c
  | _, .setOp _ _ l r => Plan.usedColsAt d l ++ Plan.usedColsAt d r
  | _, .letRel b body => Plan.usedColsAt d b ++ Plan.usedColsAt (d + 1) body
  | _, .letRec _ b st body =>
    Plan.usedColsAt d b ++ Plan.usedColsAt (d + 1) st ++ Plan.usedColsAt (d + 1) body
  | _, .relRef _ => []
  | _, .opaquePlan _ ps => Plans.usedColsAt d ps

/-- `Plan.usedColsAt` over a list of plans. -/
def Plans.usedColsAt (d : Nat) {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → List Nat
  | _, .nil => []
  | _, .cons p ps => Plan.usedColsAt d p ++ Plans.usedColsAt d ps

end

/-- Filter a column selection `cols` to those columns whose index satisfies `keep`. -/
def Cols.filterByIdx {a : Schema D} (keep : Nat → Bool) :
    {a' : Schema D} → Cols a a' → Σ d, Cols a d
  | _, .nil => ⟨[], .nil⟩
  | _, .cons c cs =>
    let rest := cs.filterByIdx keep
    if keep c.idx then ⟨_ :: rest.1, .cons c rest.2⟩ else rest

/-- Find the position of `c : Col a t` in `cols : Cols a d`, if present. -/
def Cols.findCol? {a : Schema D} :
    {d : Schema D} → Cols a d → {t : D.Ty} → Col a t → Option (Col d t)
  | [], .nil, _, _ => none
  | u :: _, .cons col cols, t, c =>
    if h : u = t then
      if (h ▸ col).sameAs c then some (h ▸ .here)
      else (cols.findCol? c).map .there
    else (cols.findCol? c).map .there

/-- The projected-domain plan `depJoinDomain` rewrites `l ⋈dep[c] r` to when `r`
reads only a proper subset `domCols : Cols a d` of `l`'s columns (`r = r'.rename
(Ren.mapHead domCols.get)`):
`π(L ⋈[CASE WHEN L.domCols IS NOT DISTINCT FROM dv THEN c ELSE FALSE END]
    (δ(π[domCols](L)) ⋈dep[TRUE] r'))`.
Only the correlated columns `d` need `keyIsId`, and the domain is `δ(π[domCols](L))`
rather than `δ(L)`. -/
def depJoinOverDomainProj {Γ : Ctx D} {a d b : Schema D} (k : DepKind) (l : Plan D Γ a)
    (domCols : Cols a d) (r' : Plan D (.row d :: Γ) b)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
    Plan D Γ (k.toJoin.out D a b) :=
  .letRel l (.project (.join k.toJoin (.relRef .here) (domainJoinProj domCols r')
      (domainCondProj domCols c))
    (Exprs.ofCols (DepKind.keepCols (Cols.dropDomain d b) k)))
where
  /-- The dependent join of the projected domain `δ(π[domCols](L))` with `r'`. -/
  domainJoinProj {Γ : Ctx D} {a d b : Schema D} (domCols : Cols a d)
      (r' : Plan D (.row d :: Γ) b) : Plan D (.rel a :: Γ) (d ++ b) :=
    .depJoin .inner (.distinct (.project (.relRef .here) (Exprs.ofCols domCols)))
      (r'.rename ((Ren.weaken Γ (.rel a)).lift (.row d))) .trueLit
  /-- The condition joining a left row `x` back to a row `dv ++ y` of `domainJoinProj`:
  `CASE WHEN x.domCols IS NOT DISTINCT FROM dv THEN c(x, y) ELSE FALSE END`. -/
  domainCondProj {Γ : Ctx D} {a d b : Schema D} (domCols : Cols a d)
      (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) :
      Expr D (.row (a ++ (d ++ b)) :: .rel a :: Γ) D.boolTy :=
    .ite (Expr.colsNotDistinct (domCols.map Col.inl) ((Cols.id d).map fun x => Col.inr (Col.inl x)))
      ((c.rename ((Ren.weaken Γ (.rel a)).lift (.row (a ++ b)))).selectRight (Cols.dropDomain d b))
      .falseLit

/-- Rewrite `l ⋈dep[c] r` of any kind, with `r` reading the left row, to its
domain form: `depJoinOverDomainProj k l domCols r' c` when `r` reads a proper
subset `domCols : Cols a d` of `l`'s columns (requiring `keyIsId` only on `d`),
or `depJoinOverDomain k l r c` when `r` reads every column of `l` (requiring
`keyIsId` on `a`). Fires when `r` (or `r'`) is deterministic and either error-free
or `c` terminates; certifies `.equiv` (`depJoinDomain_sound`). It does not fire
when the join is already an `inner` dependent join on `TRUE` whose left input is
unique on all its columns, where the domain form would be a no-op and could loop. -/
def depJoinDomain (C : List (Constraint D)) : Rule D
  | _, _, .depJoin (a := a) k l r c =>
    if r.strengthen.isNone &&
        !(k == .inner && c.boolLit? == some true && l.uniqueKeys C (Cols.id a)) then
      let used := r.usedColsAt 0
      let ⟨d, domCols⟩ := (Cols.id a).filterByIdx (used.contains ·)
      if d.length < a.length then
        match r.renameOpt (PRen.mapHead (Cols.findCol? domCols)) with
        | some r' =>
          if d.all D.keyIsId && r'.deterministic && (r'.errorFree || c.terminates) then
            some (depJoinOverDomainProj k l domCols r' c, .equiv)
          else none
        | none =>
          if a.all D.keyIsId && r.deterministic && (r.errorFree || c.terminates) then
            some (depJoinOverDomain k l r c, .equiv)
          else none
      else if a.all D.keyIsId && r.deterministic && (r.errorFree || c.terminates) then
        some (depJoinOverDomain k l r c, .equiv)
      else none
    else none
  | _, _, _ => none

/-! ## A scalar aggregate on the right side -/

/-- An aggregate call over rows of `b`, read over rows `d ++ y` of `a ++ b` as the
same call over their right part `y`. -/
def AggCall.shiftRight (a : Schema D) {b : Schema D} {r : D.Ty} (c : AggCall D b r) :
    AggCall D (a ++ b) r where
  args := c.args
  op := c.op
  argCols := c.argCols.map Col.inr
  distinct := c.distinct
  filter := c.filter.map Col.inr
  order := c.order.map fun k => ⟨k.ty, Col.inr k.col, k.desc, k.nullsFirst⟩

/-- `AggCall.shiftRight` on every call of a list. -/
def AggCalls.shiftRight (a : Schema D) {b : Schema D} :
    {as : Schema D} → AggCalls D b as → AggCalls D (a ++ b) as
  | _, .nil => .nil
  | _, .cons c cs => .cons (c.shiftRight a) (shiftRight a cs)

/-- The columns `cs`, as column expressions, followed by the expressions `es`. -/
def Exprs.prependCols {Γ : Ctx D} {s : Schema D} :
    {ts us : Schema D} → Cols s ts → Exprs D (.row s :: Γ) us → Exprs D (.row s :: Γ) (ts ++ us)
  | [], _, .nil, es => es
  | _ :: _, _, .cons c cs, es => .cons (.var (.here c)) (prependCols cs es)

/-- For each aggregate call of `aggs`, its value in the column `cols` selects, or
the call's value on no rows (`Dialect.aggOnEmpty`) when the column `flag` is
`NULL`: `CASE WHEN flag IS NULL THEN aggOnEmpty ELSE col END`. -/
def AggCalls.orEmpty {Γ : Ctx D} {s b : Schema D} (flag : Col s D.boolTy) :
    {as : Schema D} → AggCalls D b as → Cols s as → Exprs D (.row s :: Γ) as
  | [], .nil, .nil => .nil
  | _ :: _, .cons c cs, .cons col cols =>
    .cons (.ite (.isNull (.var (.here flag))) (.lit (D.aggOnEmpty c.op)) (.var (.here col)))
      (orEmpty flag cs cols)

/-- The plan `depJoinAggregate` rewrites `l ⋈dep[TRUE] γ[; aggs](p)` (an `inner`
dependent join with a scalar aggregate) to, with `l` bound by `letRel` and read as
`L`: the grouped aggregate `G = γ[L's columns; aggs](L ⋈dep[TRUE] p)` with a `TRUE`
flag column in front, left-joined back to `L` on grouping equality of the left
row with the group key, and projected to the left row and, per call, the
aggregate's value, or the call's value on no rows where the flag is `NULL` (the
left row had no rows of `p`: the count bug). -/
def aggregateOverDomain {Γ : Ctx D} {a b as : Schema D} (l : Plan D Γ a)
    (p : Plan D (.row a :: Γ) b) (aggs : AggCalls D b as) : Plan D Γ (a ++ as) :=
  .letRel l (.project (.join .left (.relRef .here) (grouped p aggs) rejoinCond)
    (Exprs.prependCols ((Cols.id a).map Col.inl)
      (aggs.orEmpty (Col.inr .here) ((Cols.id as).map fun c => Col.inr (Col.there (Col.inr c))))))
where
  /-- `G`: the aggregate of `L ⋈dep[TRUE] p` grouped by `L`'s columns, with a
  `TRUE` flag column in front. -/
  grouped {Γ : Ctx D} {a b as : Schema D} (p : Plan D (.row a :: Γ) b) (aggs : AggCalls D b as) :
      Plan D (.rel a :: Γ) (D.boolTy :: (a ++ as)) :=
    .project
      (.aggregate (.depJoin .inner (.relRef .here) (p.rename ((Ren.weaken Γ (.rel a)).lift (.row a)))
        .trueLit) (.keys ((Cols.id a).map Col.inl)) (aggs.shiftRight a))
      (.cons .trueLit (Exprs.ofCols (Cols.id (a ++ as))))
  /-- Grouping equality of a left row and the key of a row of `G`. -/
  rejoinCond {Γ : Ctx D} {a as : Schema D} :
      Expr D (.row (a ++ (D.boolTy :: (a ++ as))) :: .rel a :: Γ) D.boolTy :=
    Expr.colsNotDistinct ((Cols.id a).map Col.inl)
      ((Cols.id a).map fun c => Col.inr (Col.there (Col.inl c)))

/-- Rewrite `l ⋈dep[TRUE] γ[; aggs](p)`, an `inner` dependent join with a scalar
aggregate, to `aggregateOverDomain l p aggs`: one grouped aggregate of
`l ⋈dep[TRUE] p` by the rows of `l`, left-joined back to `l`, with the calls' values
on no rows where a left row has no rows of `p`. Fires when `l` is unique on all
its columns under `C` by grouping key (`Plan.uniqueKeys`; the domain
`depJoinDomain` builds is), so the group of a left row is its own rows of `p`;
certifies `.equiv` (`depJoinAggregate_sound`). *Ceiling:* only
the `inner` kind; a `left` or `single` dependent join with a scalar aggregate
reaches it through `depJoinDomain`, whose domain join is `inner`. -/
def depJoinAggregate (C : List (Constraint D)) : Rule D
  | _, _, .depJoin .inner l (.aggregate p grp aggs) c => ofGroup C l p grp aggs c
  | _, _, _ => none
where
  /-- `depJoinAggregate` on an `inner` dependent join with an aggregate: it fires on
  a scalar one only. -/
  ofGroup (C : List (Constraint D)) {Γ : Ctx D} {a b as : Schema D} (l : Plan D Γ a)
      (p : Plan D (.row a :: Γ) b) : {ks : Schema D} → Group b ks → AggCalls D b as →
      Expr D (.row (a ++ (ks ++ as)) :: Γ) D.boolTy → Option (Plan D Γ (a ++ (ks ++ as)) × Guarantee)
    | _, .scalar, aggs, c =>
      if c.boolLit? = some true && l.uniqueKeys C (Cols.id a) && (p.terminates || aggs.errorFree) then
        some (aggregateOverDomain l p aggs, .equiv)
      else none
    | _, .keys _, _, _ => none

/-! ## A set operation on the right side -/

/-- Rewrite `l ⋈dep[TRUE] (r₁ op r₂)`, an `inner` dependent join with a set
operation of any kind (`UNION`, `INTERSECT`, `EXCEPT`, `ALL` or not), to
`(l ⋈dep[TRUE] r₁) op (l ⋈dep[TRUE] r₂)`: each branch joined with the left row,
and the set operation over the joined rows. Fires when `l` is unique on all its
columns under `C` by grouping key (`Plan.uniqueKeys`; the domain `depJoinDomain`
builds is) and deterministic (it is evaluated twice); certifies `.equiv`
(`depJoinSetOp_sound`). The set operation compares rows by grouping key, so
keeping the left row in each branch separates the left rows: two joined rows
of different left rows never share a key class. *Ceiling:* only the `inner` kind
on `TRUE`; the other kinds, and other conditions, reach it through
`depJoinDomain`, so a left input already unique with another kind is a near
miss. -/
def depJoinSetOp (C : List (Constraint D)) : Rule D
  | _, _, .depJoin (a := a) .inner l (.setOp op all r₁ r₂) c =>
    if c.boolLit? = some true && l.uniqueKeys C (Cols.id a) && l.deterministic then
      some (.setOp op all (.depJoin .inner l r₁ .trueLit) (.depJoin .inner l r₂ .trueLit), .equiv)
    else none
  | _, _, _ => none

/-! ## `DISTINCT` on the right side -/

/-- Rewrite `l ⋈dep[TRUE] (DISTINCT r)`, an `inner` dependent join, to
`DISTINCT (l ⋈dep[TRUE] r)`. Fires when `l` is unique on all its columns under
`C` by grouping key (`Plan.uniqueKeys`; the domain `depJoinDomain` builds is);
certifies `.equiv` (`depJoinDistinct_sound`). Each joined row keeps its left row,
so the `DISTINCT` above separates the left rows as the one below did. `l` is
evaluated once on both sides, so it need not be deterministic. *Ceiling:* only
the `inner` kind on `TRUE`; a `single` dependent join is not a law (it fails on a
duplicate right row only without the `DISTINCT`), and another condition can fail
on a row the `DISTINCT` would not have chosen, when grouping equality is coarser
than identity. -/
def depJoinDistinct (C : List (Constraint D)) : Rule D
  | _, _, .depJoin (a := a) .inner l (.distinct r) c =>
    if c.boolLit? = some true && l.uniqueKeys C (Cols.id a) then
      some (.distinct (.depJoin .inner l r .trueLit), .equiv)
    else none
  | _, _, _ => none

/-! ## An `inner` dependent join's condition as a filter

An `inner` dependent join keeps the joined rows on which its condition is `TRUE`,
so its condition can be a filter above the same join on `TRUE`: the condition is
evaluated on the same joined rows either way. The three rules below push an
`inner` dependent join on `TRUE` through the operator at the right side's top, and
put any other condition back as that filter. -/

/-- `σ[c](p)`, or `p` itself when `c` is the literal `TRUE`. -/
def Plan.filterUnlessTrue {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s)
    (c : Expr D (.row s :: Γ) D.boolTy) : Plan D Γ s :=
  if c.boolLit? = some true then p else .filter p c

/-! ## A computing projection on the right side -/

/-- Rewrite `l ⋈dep[c] π[es](r)`, an `inner` dependent join with a projection of
any expressions at the right side's top, to `σ[c](π[l's columns, es](l ⋈dep[TRUE] r))`
(no filter when `c` is `TRUE`): the projection computes `es` above the join, on
each left row joined with each right row, so on exactly the pairs the original
computes them on, and the condition becomes a filter on the projected rows.
Certifies `.equiv` (`depJoinProjectExprs_sound`). *Ceiling:* only the `inner`
kind. For `left` and `single`, the expressions would be computed on the
`NULL`-padded rows too; for the other kinds the condition would have to read
them in place of the columns, evaluating them lazily. Those kinds reach it
through `depJoinDomain`, whose domain join is `inner` on `TRUE`. -/
def depJoinProjectExprs : Rule D
  | _, _, .depJoin (a := a) .inner l (.project r es) c =>
    if (r.terminates || es.errorFree) && (r.errorFree || es.terminates) &&
        ((r.terminates && es.terminates) || c.errorFree) &&
        ((r.errorFree && es.errorFree) || c.terminates) then
      some ((Plan.project (.depJoin .inner l r .trueLit)
        (Exprs.prependCols ((Cols.id a).map Col.inl) (es.rename Ren.merge))).filterUnlessTrue c,
        .equiv)
    else none
  | _, _, .depJoin .semi l (.project (s := b) r es) c =>
    if es.errorFree && es.deterministic then
      some (.depJoin (b := b) .semi l r (c.subst (Sub.ofDepRightExprs es)), .equiv)
    else none
  | _, _, .depJoin .anti l (.project (s := b) r es) c =>
    if es.errorFree && es.deterministic then
      some (.depJoin (b := b) .anti l r (c.subst (Sub.ofDepRightExprs es)), .equiv)
    else none
  | _, _, .depJoin .antiNA l (.project (s := b) r es) c =>
    if es.errorFree && es.deterministic then
      some (.depJoin (b := b) .antiNA l r (c.subst (Sub.ofDepRightExprs es)), .equiv)
    else none
  | _, _, _ => none

/-! ## An `inner` join on the right side -/

/-- A join condition over the right row `y₁ ++ y₂` of a dependent join with the
left row `x`, read over the row `(x ++ y₁) ++ y₂` of the join of the dependent
join of `x` with `y₁`'s side with `y₂`'s side. -/
def Expr.assocJoined {Γ : Ctx D} {a b₁ b₂ : Schema D}
    (e : Expr D (.row (b₁ ++ b₂) :: .row a :: Γ) D.boolTy) :
    Expr D (.row ((a ++ b₁) ++ b₂) :: Γ) D.boolTy :=
  (e.rename Ren.merge).rename (Ren.mapHead fun c => (Cols.assocLeft a b₁ b₂).get c)

/-- Rewrite `l ⋈dep[c] (r₁ ⋈[k, e] r₂)`, an `inner` dependent join with an `inner`,
`semi`, `anti`, or `antiNA` join at the right side's top:

* for `.inner`, when `r₂` does not read the left row (`Plan.strengthen`) and is
  statically error-free, to `σ[c](π((l ⋈dep[TRUE] r₁) ⋈[e] r₂))`, the dependent
  join moved onto `r₁` and the columns put back in order by the `project` (no
  filter when `c` is `TRUE`). Certifies `.refines`, or `.equiv` when `r₂` is
  also statically deterministic (`depJoinJoin_sound`). When `r₂` cannot be pulled
  out (reads the left row or is not error-free) and `r₁` does not read the left
  row and is error-free, commutes the right side's `inner` join (`π(r₂ ⋈ r₁)`,
  `join_comm`, `.equiv`) so the next step can push through;
* for `.semi`, `.anti`, or `.antiNA`, when `r₂` does not read the left row and
  is statically error-free, to `σ[c]((l ⋈dep[TRUE] r₁) ⋈[k, e] r₂)` (no
  projection needed since the output schema is `a ++ b₁`), certifying `.refines`
  or `.equiv` when `r₂` is also deterministic.

*Ceiling:* only the `inner` dependent-join kind (others reach it through
`depJoinDomain`), and not when both inputs read the left row. -/
def depJoinJoin : Rule D
  | Γ, _, .depJoin (a := a) .inner l (.join (a := b₁) (b := b₂) .inner r₁ r₂ e) c =>
    let tryCommute : Option (Plan D Γ (a ++ (b₁ ++ b₂)) × Guarantee) :=
      match r₁.strengthen with
      | some r₁' =>
        if r₁'.errorFree then
          some (.depJoin .inner l (.project (.join .inner r₂ r₁ (e.rename (Ren.mapHead Col.swap)))
            (Exprs.ofCols (Cols.swap b₁ b₂))) c, .equiv)
        else none
      | none => none
    match r₂.strengthen with
    | some r₂' =>
      if r₂'.errorFree && (r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
          ((r₁.terminates && e.terminates) || c.errorFree) &&
          ((r₁.errorFree && e.errorFree) || c.terminates) then
        some ((Plan.project (.join .inner (.depJoin .inner l r₁ .trueLit) r₂' e.assocJoined)
          (Exprs.ofCols (Cols.assocLeft a b₁ b₂))).filterUnlessTrue c,
          if r₂'.deterministic then .equiv else .refines)
      else tryCommute
    | none => tryCommute
  | _, _, .depJoin .inner l (.join .semi r₁ r₂ e) c =>
    match r₂.strengthen with
    | some r₂' =>
      if r₂'.errorFree && (r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
          ((r₁.terminates && e.terminates) || c.errorFree) &&
          ((r₁.errorFree && e.errorFree) || c.terminates) then
        some ((Plan.join .semi (.depJoin .inner l r₁ .trueLit) r₂' e.assocJoined).filterUnlessTrue c,
          if r₂'.deterministic then .equiv else .refines)
      else none
    | none => none
  | _, _, .depJoin .inner l (.join .anti r₁ r₂ e) c =>
    match r₂.strengthen with
    | some r₂' =>
      if r₂'.errorFree && (r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
          ((r₁.terminates && e.terminates) || c.errorFree) &&
          ((r₁.errorFree && e.errorFree) || c.terminates) then
        some ((Plan.join .anti (.depJoin .inner l r₁ .trueLit) r₂' e.assocJoined).filterUnlessTrue c,
          if r₂'.deterministic then .equiv else .refines)
      else none
    | none => none
  | _, _, .depJoin .inner l (.join .antiNA r₁ r₂ e) c =>
    match r₂.strengthen with
    | some r₂' =>
      if r₂'.errorFree && (r₁.terminates || e.errorFree) && (r₁.errorFree || e.terminates) &&
          ((r₁.terminates && e.terminates) || c.errorFree) &&
          ((r₁.errorFree && e.errorFree) || c.terminates) then
        some ((Plan.join .antiNA (.depJoin .inner l r₁ .trueLit) r₂' e.assocJoined).filterUnlessTrue c,
          if r₂'.deterministic then .equiv else .refines)
      else none
    | none => none
  | _, _, _ => none

/-! ## `VALUES` on the right side -/

/-- Rewrite `l ⋈dep[c] VALUES (es)`, an `inner` dependent join with a one-row
`values` (whose expressions may read the left row), to `σ[c](π[l's columns, es](l))`
(no filter when `c` is `TRUE`): each left row is joined with the one row its
expressions give, computed by the projection on exactly that left row. Certifies
`.equiv` (`depJoinValues_sound`). *Ceiling:* one row, and the `inner` kind; other
kinds reach it through `depJoinDomain`. Several rows would need the left input
deterministic (`l ⋈dep VALUES (r₁), (r₂)` as the `UNION ALL` of two dependent
joins evaluates `l` twice). -/
def depJoinValues : Rule D
  | _, _, .depJoin (a := a) .inner l (.values (.cons es .nil)) c =>
    if (es.terminates || c.errorFree) && (es.errorFree || c.terminates) then
      some ((Plan.project l (Exprs.prependCols (Cols.id a) es)).filterUnlessTrue c, .equiv)
    else none
  | _, _, _ => none

end Sqlemma
