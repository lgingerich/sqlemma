module

public import Sqlemma.Core.Constraint
public import Sqlemma.Core.Plan

/-!
# Static analyses

Computable analyses on expressions and plans (`SPEC.md` §7). Each analysis is a
total, structurally recursive function importing no Mathlib. The semantic
property each one establishes is defined in `Analyses/Property.lean`, and its
soundness proof against `eval` lives in `Analyses/ErrorFreeSound.lean`,
`Analyses/NullSound.lean` or `Analyses/KeysSound.lean`.

The Core (M1) analyses:

* `Expr.errorFree`, `Exprs.errorFree`, `Plan.errorFree`: no evaluation fails.
  `Exprs.errorFreeExcept` asks it only of the expressions at the columns a
  projection drops.
* `Expr.terminates`, `Exprs.terminates`, `Plan.terminates`: no evaluation
  diverges (a SQL runtime error is still allowed). `Exprs.terminatesExcept`
  asks it only of the expressions at the columns a projection drops.
* `Plan.notNull p i`: column `i` of `p` is never `NULL`. `Plan.notNullCols`
  answers for every column in one pass.
* `Expr.nullRejects e i`: `e` is not `TRUE` when column `i` is `NULL`.
* `Expr.respectsKeys`, `Exprs.respectsKeys`: key-equal inputs give key-equal
  results.
* `Expr.deterministic`, `Exprs.deterministic`, `Plan.deterministic`: every
  evaluation has at most one outcome.

Expressions hold subqueries (`scalar`, `quant`), so an analysis that must look
into them is one mutual recursion over expressions and plans.

`notNull` and `nullRejects` share one abstract interpretation, `Expr.truthSet`,
which computes the truth values an expression may take from what is known about
its variables.

Every analysis is sound and conservative: `true` is a guarantee, `false` means
"not shown". Each docstring names what its analysis gives up and how that could
be recovered.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Error-freedom -/

/-- Whether an aggregate call can never raise an error. -/
def AggCall.errorFree {s : Schema D} {r : D.Ty} (c : AggCall D s r) : Bool :=
  D.aggErrorFree c.op

/-- Whether every aggregate call in a list can never raise an error. -/
def AggCalls.errorFree {s : Schema D} : {as : Schema D} → AggCalls D s as → Bool
  | _, .nil => true
  | _, .cons c cs => c.errorFree && cs.errorFree

/-- Whether a window function can never raise an error: ranking functions never
fail, and a window aggregate never fails when its dialect aggregate operator is
error-free. -/
def WinFn.errorFree {s : Schema D} : {ret : D.Ty} → WinFn D s ret → Bool
  | _, .rowNumber => true
  | _, .rank => true
  | _, .denseRank => true
  | _, .agg op _ _ => D.aggErrorFree op

/-- Whether a window call can never raise an error. -/
def WinCall.errorFree {s : Schema D} {ret : D.Ty} (c : WinCall D s ret) : Bool :=
  c.fn.errorFree

/-- Whether every window call in a list can never raise an error. -/
def WinCalls.errorFree {s : Schema D} : {ws : Schema D} → WinCalls D s ws → Bool
  | _, .nil => true
  | _, .cons c cs => c.errorFree && cs.errorFree

/-- Extract statically known literal values from an expression list (`some v` for
`.lit v`, `none` for any non-literal expression). -/
def Exprs.asLitOpts {Γ : Ctx D} :
    {ts : Schema D} → Exprs D Γ ts → HList (fun t => Option (Option (D.Val t))) ts
  | _, .nil => .nil
  | _, .cons (.lit v) es => .cons (some v) es.asLitOpts
  | _, .cons _ es => .cons none es.asLitOpts

/-- Whether a plan is guaranteed (without schema constraints) to return at most
one row: scalar aggregates, `LIMIT 0`/`LIMIT 1`, 0- or 1-row `VALUES`, and
cardinality-preserving wrappers (`filter`, `project`, `distinct`, `window`,
`letRel`, `letRec`, `limit`). Used by `Expr.errorFree` for `scalar .errorOnMany`
and by `Plan.errorFree` for `single` joins. -/
def Plan.atMostOneRowSimple {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Bool
  | _, .scan _ => false
  | _, .values .nil => true
  | _, .values (.cons _ .nil) => true
  | _, .values (.cons _ (.cons _ _)) => false
  | _, .filter p _ => p.atMostOneRowSimple
  | _, .project p _ => p.atMostOneRowSimple
  | _, .distinct p => p.atMostOneRowSimple
  | _, .join _ _ _ _ => false
  | _, .depJoin _ _ _ _ => false
  | _, .setOp _ _ _ _ => false
  | _, .limit p _ fetch _ =>
    (match fetch with | some 0 | some 1 => true | _ => false) || p.atMostOneRowSimple
  | _, .aggregate _ .scalar _ => true
  | _, .aggregate p (.keys _) _ => p.atMostOneRowSimple
  | _, .window p _ => p.atMostOneRowSimple
  | _, .letRel _ body => body.atMostOneRowSimple
  | _, .letRec _ _ _ body => body.atMostOneRowSimple
  | _, .relRef _ => false
  | _, .opaquePlan _ _ => false

mutual

/-- Whether an expression is guaranteed never to raise a runtime error
(`SPEC.md` §7).

Conservative simplifications (each is sound and can be tightened later):
* `ite` and `coalesce` require all subexpressions to be error-free, rather than
  ignoring dead branches or checking `notNull` on the first argument of `coalesce`.
* `eq` requires `D.eqIsKeyEq t = true`, since `LawfulDialect` does not currently
  have a separate error-freedom flag for `evalEq` at non-`eqIsKeyEq` types.
* `scalar .errorOnMany q` requires `q.atMostOneRowSimple && q.errorFree`, which
  covers scalar aggregates, `LIMIT 0`/`LIMIT 1`, and 0/1-row `VALUES` under
  cardinality-preserving wrappers without needing schema constraints `C`.
* `scalar .anyRow` and `quant` fail only when their subquery or predicate does. -/
def Expr.errorFree {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .call f es => (D.opErrorFree f || D.opErrorFreeArgs f es.asLitOpts) && es.errorFree
  | _, .and a b => a.errorFree && b.errorFree
  | _, .or a b => a.errorFree && b.errorFree
  | _, .not a => a.errorFree
  | _, .ite c a b => c.errorFree && a.errorFree && b.errorFree
  | _, .coalesce a b => a.errorFree && b.errorFree
  | _, .isNull a => a.errorFree
  | _, .eq (t := t) a b => D.eqIsKeyEq t && a.errorFree && b.errorFree
  | _, .notDistinct a b => a.errorFree && b.errorFree
  | _, .scalar .errorOnMany q => q.atMostOneRowSimple && q.errorFree
  | _, .scalar .anyRow q => q.errorFree
  | _, .quant _ q e => q.errorFree && e.errorFree
  | _, .opaqueOp op es => op.errorFree && es.errorFree

/-- Whether every expression in a list is guaranteed never to raise a runtime error. -/
def Exprs.errorFree {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => true
  | _, .cons e es => e.errorFree && es.errorFree

/-- Whether a plan is guaranteed never to raise a runtime error (`SPEC.md` §7):
every expression in it is error-free, and any `single` join has a right side
statically guaranteed to return at most one row (`Plan.atMostOneRowSimple`).

Deliberately conservative: `single` joins check only `Plan.atMostOneRowSimple`
(not constraint-dependent `Plan.atMostOneRow C`). An expression must be
error-free on every row of its type, not only on the rows its input can produce.
So `π[1 / x](σ[x <> 0](p))` and a failing filter over an empty input are both
answered `false`, although neither can fail. The ceiling is plans whose
expressions are each `Expr.errorFree`. The upgrade path is to give
`Expr.errorFree` facts about the current row (the columns `Plan.notNullCols`
finds, value ranges implied by enclosing filters). -/
def Plan.errorFree {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Bool
  | _, .scan _ => true
  | _, .values rs => rs.errorFree
  | _, .filter p e => p.errorFree && e.errorFree
  | _, .project p es => p.errorFree && es.errorFree
  | _, .distinct p => p.errorFree
  | _, .join k l r c => (k != .single || r.atMostOneRowSimple) && l.errorFree && r.errorFree && c.errorFree
  | _, .setOp _ _ l r => l.errorFree && r.errorFree
  | _, .limit p _ _ _ => p.errorFree
  | _, .aggregate p _ aggs => p.errorFree && aggs.errorFree
  | _, .window p calls => p.errorFree && calls.errorFree
  | _, .depJoin k l r c => (k != .single || r.atMostOneRowSimple) && l.errorFree && r.errorFree && c.errorFree
  | _, .letRel b body => b.errorFree && body.errorFree
  | _, .letRec _ _ _ _ => false
  | _, .relRef _ => true
  | _, .opaquePlan op ps => op.errorFree && ps.errorFree

/-- Whether every plan in a list is guaranteed never to raise a runtime error. -/
def Plans.errorFree {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → Bool
  | _, .nil => true
  | _, .cons p ps => p.errorFree && ps.errorFree

/-- Whether every row of a `values` plan is guaranteed never to raise a runtime error. -/
def Rows.errorFree {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → Bool
  | _, .nil => true
  | _, .cons es rs => es.errorFree && rs.errorFree

end

/-- Whether every expression of `es` at a column that `keep` rejects is
statically error-free: the condition for dropping those expressions without
dropping an error. Like `Exprs.errorFree`, `true` is a guarantee
(`Exprs.errorFreeExcept_sound`) and `false` means "not shown". -/
def Exprs.errorFreeExcept {Γ : Ctx D} :
    {ts : Schema D} → Exprs D Γ ts → ({t : D.Ty} → Col ts t → Bool) → Bool
  | _, .nil, _ => true
  | _, .cons e es, keep =>
    (keep .here || e.errorFree) && es.errorFreeExcept fun c => keep (.there c)

/-! ## Termination -/

mutual

/-- Whether an expression is guaranteed never to diverge (`.diverge ∉ evalE`).
Only `Plan.letRec` can diverge; all other operators terminate (though they may
raise a SQL runtime error `.err`). -/
def Expr.terminates {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .call _ es => es.terminates
  | _, .and a b => a.terminates && b.terminates
  | _, .or a b => a.terminates && b.terminates
  | _, .not a => a.terminates
  | _, .ite c a b => c.terminates && a.terminates && b.terminates
  | _, .coalesce a b => a.terminates && b.terminates
  | _, .isNull a => a.terminates
  | _, .eq a b => a.terminates && b.terminates
  | _, .notDistinct a b => a.terminates && b.terminates
  | _, .scalar _ q => q.terminates
  | _, .quant _ q e => q.terminates && e.terminates
  | _, .opaqueOp _ es => es.terminates

/-- Whether every expression in a list is guaranteed never to diverge. -/
def Exprs.terminates {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => true
  | _, .cons e es => e.terminates && es.terminates

/-- Whether a plan is guaranteed never to diverge (`.diverge ∉ eval`).
Deliberately conservative on `letRec`: only trivially terminating base/step
cases (`.values .nil` base or `.values .nil` step) are accepted; all other
recursive CTEs return `false`. The upgrade path is a termination check on the
recursive step (e.g. `UNION` over a finite domain or bounded counter). -/
def Plan.terminates {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Bool
  | _, .scan _ => true
  | _, .values rs => rs.terminates
  | _, .filter p e => p.terminates && e.terminates
  | _, .project p es => p.terminates && es.terminates
  | _, .distinct p => p.terminates
  | _, .join _ l r c => l.terminates && r.terminates && c.terminates
  | _, .setOp _ _ l r => l.terminates && r.terminates
  | _, .limit p _ _ _ => p.terminates
  | _, .aggregate p _ _ => p.terminates
  | _, .window p _ => p.terminates
  | _, .depJoin _ l r c => l.terminates && r.terminates && c.terminates
  | _, .letRel b body => b.terminates && body.terminates
  | _, .letRec _ base step body =>
    match base, step with
    | .values .nil, _ => body.terminates
    | _, .values .nil => base.terminates && body.terminates
    | _, _ => false
  | _, .relRef _ => true
  | _, .opaquePlan _ ps => ps.terminates

/-- Whether every plan in a list is guaranteed never to diverge. -/
def Plans.terminates {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → Bool
  | _, .nil => true
  | _, .cons p ps => p.terminates && ps.terminates

/-- Whether every row of a `values` plan is guaranteed never to diverge. -/
def Rows.terminates {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → Bool
  | _, .nil => true
  | _, .cons es rs => es.terminates && rs.terminates

end

/-- Whether every expression of `es` at a column that `keep` rejects is
statically terminating: the condition for dropping those expressions at
`refinesRemoveErr` without dropping divergence. -/
def Exprs.terminatesExcept {Γ : Ctx D} :
    {ts : Schema D} → Exprs D Γ ts → ({t : D.Ty} → Col ts t → Bool) → Bool
  | _, .nil, _ => true
  | _, .cons e es, keep =>
    (keep .here || e.terminates) && es.terminatesExcept fun c => keep (.there c)

/-! ## Truth sets -/

/-- What an analysis knows about a possibly-`NULL` value: whether it may be
`NULL`, `TRUE` or `FALSE`. A flag is `false` only when the value cannot take
that truth value, so the set of all three flags says nothing.

A non-`NULL` value of a type other than Boolean has no truth value, and the
analysis cannot tell which type an expression has. Such a value is therefore
read as possibly `TRUE` and possibly `FALSE`: for it, `mayTrue` and `mayFalse`
both mean "may be non-`NULL`". -/
structure TruthSet where
  mayNull : Bool
  mayTrue : Bool
  mayFalse : Bool

/-- Nothing is known. -/
def TruthSet.any : TruthSet := ⟨true, true, true⟩

/-- The value is `NULL`. -/
def TruthSet.null : TruthSet := ⟨true, false, false⟩

/-- The value is not `NULL`. -/
def TruthSet.notNull : TruthSet := ⟨false, true, true⟩

/-- Whether the value may be non-`NULL`. -/
def TruthSet.mayNotNull (a : TruthSet) : Bool := a.mayTrue || a.mayFalse

/-- The truth values of `NOT a`. -/
def TruthSet.not (a : TruthSet) : TruthSet := ⟨a.mayNull, a.mayFalse, a.mayTrue⟩

/-- The truth values of Kleene `a AND b`: `TRUE` needs both `TRUE`, `FALSE` needs
one `FALSE`, and `NULL` needs one `NULL` beside a `NULL` or a `TRUE`. -/
def TruthSet.and (a b : TruthSet) : TruthSet :=
  ⟨(a.mayNull && (b.mayNull || b.mayTrue)) || (a.mayTrue && b.mayNull),
    a.mayTrue && b.mayTrue,
    a.mayFalse || b.mayFalse⟩

/-- The truth values of Kleene `a OR b`, dual to `TruthSet.and`. -/
def TruthSet.or (a b : TruthSet) : TruthSet :=
  ⟨(a.mayNull && (b.mayNull || b.mayFalse)) || (a.mayFalse && b.mayNull),
    a.mayTrue || b.mayTrue,
    a.mayFalse && b.mayFalse⟩

/-- The truth values of `CASE WHEN c THEN a ELSE b END`: those of `a` if `c` may
be `TRUE`, and those of `b` if `c` may be `FALSE` or `NULL`. -/
def TruthSet.ite (c a b : TruthSet) : TruthSet :=
  let otherwise := c.mayNull || c.mayFalse
  ⟨(c.mayTrue && a.mayNull) || (otherwise && b.mayNull),
    (c.mayTrue && a.mayTrue) || (otherwise && b.mayTrue),
    (c.mayTrue && a.mayFalse) || (otherwise && b.mayFalse)⟩

/-- The truth values of `COALESCE(a, b)`: the non-`NULL` ones of `a`, and those
of `b` if `a` may be `NULL`. -/
def TruthSet.coalesce (a b : TruthSet) : TruthSet :=
  ⟨a.mayNull && b.mayNull,
    a.mayTrue || (a.mayNull && b.mayTrue),
    a.mayFalse || (a.mayNull && b.mayFalse)⟩

/-- The truth values of `a IS NULL`, which is never `NULL` itself. -/
def TruthSet.isNull (a : TruthSet) : TruthSet := ⟨false, a.mayNull, a.mayNotNull⟩

/-- The truth values of `a = b`: `NULL` if either side may be, or if `=` on
non-`NULL` values may be (`total = false`); `TRUE` or `FALSE` if both sides may
be non-`NULL`. -/
def TruthSet.eq (total : Bool) (a b : TruthSet) : TruthSet :=
  let decided := a.mayNotNull && b.mayNotNull
  ⟨a.mayNull || b.mayNull || !total, decided, decided⟩

mutual

/-- The truth values an expression may take when it does not fail, given what
is `known` about each variable (`TruthSet`). `Expr.notNull` and
`Expr.nullRejects` both read their answer off this set.

Deliberately conservative, with a nonempty set even for an expression that
always fails:
* `call` knows only strictness: a function with `D.opStrict` applied to an
  argument that must be `NULL` is `NULL`, and anything else is unknown. So
  `x < y` is not seen to be non-`NULL` when `x` and `y` are. The upgrade is a
  `Dialect` flag saying a function is `NULL` only on a `NULL` argument, with its
  `LawfulDialect` obligation.
* `lit` reads a non-`NULL` literal as non-`NULL`, never as `TRUE` or `FALSE`,
  so `x = 1 OR FALSE` may be `TRUE` as far as the analysis knows. The upgrade is
  to compare the literal's type with `D.boolTy`.
* `eq` on non-`NULL` operands may be `NULL` unless `D.eqIsKeyEq` holds at their
  type, the only promise the dialect makes about `evalEq`.
* `notDistinct` is non-`NULL`; its truth value is not tracked.
* Subexpressions are analysed independently, so `x IS NULL AND x IS NOT NULL`
  may be `TRUE`. The ceiling is what follows from each variable's own truth
  set.
* `scalar` and `quant` are unknown: the analysis does not look into a
  subquery. So `EXISTS (q)` is not seen to be non-`NULL`, although it always
  is. The upgrade is to read `quant .any q (lit TRUE)` as non-`NULL`, and a
  `quant` over a plan whose rows make the predicate non-`NULL` likewise. -/
def Expr.truthSet {Γ : Ctx D} (known : {t : D.Ty} → Var Γ t → TruthSet) :
    {t : D.Ty} → Expr D Γ t → TruthSet
  | _, .var v => known v
  | _, .lit c => if c.isSome then .notNull else .null
  | _, .call f es => if D.opStrict f && es.anyNull known then .null else .any
  | _, .and a b => (a.truthSet known).and (b.truthSet known)
  | _, .or a b => (a.truthSet known).or (b.truthSet known)
  | _, .not a => (a.truthSet known).not
  | _, .ite c a b => .ite (c.truthSet known) (a.truthSet known) (b.truthSet known)
  | _, .coalesce a b => (a.truthSet known).coalesce (b.truthSet known)
  | _, .isNull a => (a.truthSet known).isNull
  | _, .eq (t := t) a b => .eq (D.eqIsKeyEq t) (a.truthSet known) (b.truthSet known)
  | _, .notDistinct _ _ => .notNull
  | _, .scalar _ _ => .any
  | _, .quant _ _ _ => .any
  | _, .opaqueOp op es => if op.strict && es.anyNull known then .null else .any

/-- Whether some expression of a list must be `NULL` whenever the list
evaluates, given what is `known` about each variable. -/
def Exprs.anyNull {Γ : Ctx D} (known : {t : D.Ty} → Var Γ t → TruthSet) :
    {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => false
  | _, .cons e es => !(e.truthSet known).mayNotNull || es.anyNull known

end

/-- Whether an expression is never `NULL`, given the variables `nonNull` says
are not `NULL`. Conservative exactly as `Expr.truthSet` is. -/
def Expr.notNull {Γ : Ctx D} (nonNull : {t : D.Ty} → Var Γ t → Bool) {t : D.Ty}
    (e : Expr D Γ t) : Bool :=
  !(e.truthSet fun v => if nonNull v then .notNull else .any).mayNull

/-- What is known about each variable when column `i` of the current row is
`NULL` and nothing else is assumed. -/
def TruthSet.whenNull {Γ : Ctx D} {s : Schema D} {t : D.Ty} (i : Col s t) :
    {u : D.Ty} → Var (.row s :: Γ) u → TruthSet
  | _, .here c => if c.sameAs i then .null else .any
  | _, .there _ => .any

/-- Whether a predicate over the current row is not `TRUE` whenever column `i`
of that row is `NULL` (`SPEC.md` §7), so that a filter or a join condition
rejects every such row.

Conservative as `Expr.truthSet` is. It also assumes nothing about the other
columns or the outer frames, so `x = y OR y IS NULL` is not seen to reject a
`NULL` `x` even over an input whose `y` is never `NULL`. The upgrade is to pass
in the input's `Plan.notNullCols`. -/
def Expr.nullRejects {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (e : Expr D (.row s :: Γ) D.boolTy) (i : Col s t) : Bool :=
  !(e.truthSet (TruthSet.whenNull i)).mayTrue

/-! ## Non-`NULL` columns -/

/-- A set of columns of a schema: one flag per column. -/
abbrev ColSet {D : Dialect} (s : Schema D) := HList (fun _ : D.Ty => Bool) s

/-- Whether a column is in the set. -/
def ColSet.contains : {s : Schema D} → {t : D.Ty} → ColSet s → Col s t → Bool
  | _ :: _, _, .cons b _, .here => b
  | _ :: _, _, .cons _ bs, .there c => contains bs c

/-- The set of the columns satisfying `f`, with `f` evaluated once per column. -/
def ColSet.ofFn : (s : Schema D) → ({t : D.Ty} → Col s t → Bool) → ColSet s
  | [], _ => .nil
  | _ :: s, f => .cons (f .here) (ofFn s fun c => f (.there c))

/-- The variables of the current row at the columns of `n`. No variable of an
outer frame is included. -/
def ColSet.vars {Γ : Ctx D} {s : Schema D} (n : ColSet s) :
    {t : D.Ty} → Var (.row s :: Γ) t → Bool
  | _, .here c => n.contains c
  | _, .there _ => false

/-- The columns guaranteed non-`NULL` in the output of a join of kind `k` that is
evaluated one left row at a time (`DepKind.joinRows`), given the non-`NULL`
columns `nl` of its left input. Every output row extends a left row, so every
left column of `nl` stays non-`NULL`; `mark2`'s flag is never `NULL`.

Deliberately conservative: a right column is never tracked, not even for
`inner`, whose matched right rows are non-`NULL` wherever the right input is or
the condition rejects a `NULL`. The upgrade is to pass in the right input's
columns and the condition, as `Plan.notNullColsWith` does for `join inner`. -/
def DepKind.notNullCols {a b : Schema D} (nl : ColSet a) :
    (k : DepKind) → ColSet (k.toJoin.out D a b)
  | .inner | .left | .single =>
    .ofFn (a ++ b) fun i =>
      match i.split with
      | .inl ca => nl.contains ca
      | .inr _ => false
  | .semi | .anti | .antiNA => nl
  | .mark =>
    .ofFn (a ++ [D.boolTy]) fun i =>
      match i.split with
      | .inl ca => nl.contains ca
      | .inr _ => false
  | .mark2 =>
    .ofFn (a ++ [D.boolTy]) fun i =>
      match i.split with
      | .inl ca => nl.contains ca
      | .inr _ => true

mutual

/-- The columns of a plan that are guaranteed never to be `NULL`, for all
columns in one pass over the plan.

Deliberately conservative:
* `scan` finds no column: Core has no integrity constraints. From M2, when the
  constraints move to a compute module, the upgrade is to take them as an
  argument and return the columns declared `NOT NULL`.
* `filter` and `join` keep a column their condition `Expr.nullRejects`, with
  that analysis's ceiling.
* `project` and `values` use `Expr.notNull`, with its ceiling. The variables of
  outer frames are taken to be possibly `NULL`; the upgrade, needed from M3 for
  correlated subplans, is to pass in what is known about them.
* The joins of M3.2 and every `depJoin` keep their left input's columns
  (`DepKind.notNullCols`), with that function's ceiling. `letRel` has its body's
  columns, and `relRef` none: the analysis does not look at the bound plan. -/
def Plan.notNullColsWith (C : List (Constraint D)) {Γ : Ctx D} :
    {s : Schema D} → Plan D Γ s → ColSet s
  | _, .scan t => .ofFn t.schema (Constraint.tableColNotNull C t)
  | _, .values rs => rs.notNullCols
  | s, .filter p e =>
    let n := p.notNullColsWith C
    .ofFn s fun i => n.contains i || e.nullRejects i
  | _, .project (s' := s') p es =>
    let n := p.notNullColsWith C
    .ofFn s' fun i => (es.get i).notNull n.vars
  | _, .distinct p => p.notNullColsWith C
  | _, .join .inner (a := a) (b := b) l r c =>
    let nl := l.notNullColsWith C
    let nr := r.notNullColsWith C
    .ofFn (a ++ b) fun i =>
      (match i.split with
        | .inl ca => nl.contains ca
        | .inr cb => nr.contains cb) || c.nullRejects i
  | _, .join .left (a := a) (b := b) l _ _ =>
    let nl := l.notNullColsWith C
    .ofFn (a ++ b) fun i =>
      match i.split with
        | .inl ca => nl.contains ca
        | .inr _ => false
  | _, .join .full (a := a) (b := b) _ _ _ =>
    .ofFn (a ++ b) fun _ => false
  | _, .join .semi (b := b) l _ _ => DepKind.semi.notNullCols (b := b) (l.notNullColsWith C)
  | _, .join .anti (b := b) l _ _ => DepKind.anti.notNullCols (b := b) (l.notNullColsWith C)
  | _, .join .antiNA (b := b) l _ _ => DepKind.antiNA.notNullCols (b := b) (l.notNullColsWith C)
  | _, .join .mark (b := b) l _ _ => DepKind.mark.notNullCols (b := b) (l.notNullColsWith C)
  | _, .join .mark2 (b := b) l _ _ => DepKind.mark2.notNullCols (b := b) (l.notNullColsWith C)
  | _, .join .single (b := b) l _ _ => DepKind.single.notNullCols (b := b) (l.notNullColsWith C)
  | _, .depJoin k (b := b) l _ _ => k.notNullCols (b := b) (l.notNullColsWith C)
  | _, .letRel _ body => body.notNullColsWith C
  | _, .letRec _ _ _ body => body.notNullColsWith C
  | s, .relRef _ => .ofFn s fun _ => false
  | s, .setOp .union _ l r =>
    let nl := l.notNullColsWith C
    let nr := r.notNullColsWith C
    .ofFn s fun i => nl.contains i && nr.contains i
  | s, .setOp .intersect _ l r =>
    let nl := l.notNullColsWith C
    let nr := r.notNullColsWith C
    .ofFn s fun i => nl.contains i || nr.contains i
  | _, .setOp .except _ l _ => l.notNullColsWith C
  | _, .limit p _ _ _ => p.notNullColsWith C
  | _, .aggregate (as := as) _ .scalar _ => .ofFn as fun _ => false
  | _, .window (s := s) (ws := ws) p _ =>
    let n := p.notNullColsWith C
    .ofFn (s ++ ws) fun i =>
      match i.split with
      | .inl cs => n.contains cs
      | .inr _ => false
  | _, .aggregate (ks := ks) (as := as) p (.keys cols) _ =>
    let n := p.notNullColsWith C
    .ofFn (ks ++ as) fun i =>
      match i.split with
      | .inl ck => n.contains (Cols.get cols ck)
      | .inr _ => false
  | s, .opaquePlan _ _ => .ofFn s fun _ => false

/-- The columns that are non-`NULL` in every row of a `values` plan: all of them
when there is no row. -/
def Rows.notNullCols {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → ColSet s
  | s, .nil => .ofFn s fun _ => true
  | s, .cons es rs =>
    let n := rs.notNullCols
    .ofFn s fun i => (es.get i).notNull (fun _ => false) && n.contains i

end

/-- The columns of a plan guaranteed never to be `NULL` without using constraints. -/
def Plan.notNullCols {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) : ColSet s :=
  p.notNullColsWith []

/-- Whether column `i` of a plan is guaranteed never to be `NULL` under constraints `C`
(`SPEC.md` §7). -/
def Plan.notNullWith (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (p : Plan D Γ s) (i : Col s t) : Bool :=
  (p.notNullColsWith C).contains i

/-- Whether column `i` of a plan is guaranteed never to be `NULL` without using constraints
(`SPEC.md` §7). -/
def Plan.notNull {Γ : Ctx D} {s : Schema D} {t : D.Ty} (p : Plan D Γ s) (i : Col s t) : Bool :=
  p.notNullWith [] i

/-! ## Respecting key equality -/

mutual

/-- Whether an expression gives key-equal results on key-equal inputs
(`SPEC.md` §5.1, §7): the same failure, or values with the same grouping key.

A variable, a literal, `isNull`, `notDistinct` and `coalesce` respect keys in
every dialect. Elsewhere the analysis is deliberately conservative, because it
reasons from two dialect flags only:
* `call` requires `D.keyIsId` at every argument type, so that key-equal
  arguments are the same arguments. A comparison under a case-insensitive
  collation respects keys but is answered `false`. The upgrade is a `Dialect`
  flag saying a function respects keys, with its `LawfulDialect` obligation.
* `and`, `or`, `not` and the condition of `ite` require `D.keyIsId D.boolTy`,
  so that key-equal conditions have the same truth value. `LawfulDialect` does
  not promise that `TRUE` and `FALSE` have different keys; if it did, these
  checks could go.
* `eq` requires `D.eqIsKeyEq` or `D.keyIsId` at the operand type.
* `scalar` and `quant` are answered `false`: a subquery may use the outer row
  in a way that does not respect keys. The upgrade is a plan-level analysis of
  key respect over the outer frames, checking every expression of the subquery
  as this one does. -/
def Expr.respectsKeys {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .call (ts := ts) _ es => ts.all D.keyIsId && es.respectsKeys
  | _, .and a b => D.keyIsId D.boolTy && a.respectsKeys && b.respectsKeys
  | _, .or a b => D.keyIsId D.boolTy && a.respectsKeys && b.respectsKeys
  | _, .not a => D.keyIsId D.boolTy && a.respectsKeys
  | _, .ite c a b => D.keyIsId D.boolTy && c.respectsKeys && a.respectsKeys && b.respectsKeys
  | _, .coalesce a b => a.respectsKeys && b.respectsKeys
  | _, .isNull a => a.respectsKeys
  | _, .eq (t := t) a b => (D.eqIsKeyEq t || D.keyIsId t) && a.respectsKeys && b.respectsKeys
  | _, .notDistinct a b => a.respectsKeys && b.respectsKeys
  | _, .scalar _ _ => false
  | _, .quant _ _ _ => false
  | _, .opaqueOp (ts := ts) op es => op.deterministic && ts.all D.keyIsId && es.respectsKeys

/-- Whether every expression in a list gives key-equal results on key-equal inputs. -/
def Exprs.respectsKeys {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => true
  | _, .cons e es => e.respectsKeys && es.respectsKeys

end

/-! ## Determinism -/

/-- Whether an aggregate call has at most one outcome for any input group bag. -/
def AggCall.deterministic {s : Schema D} {r : D.Ty} (c : AggCall D s r) : Bool :=
  D.aggPermInvariant c.op && (!c.distinct || c.args.all D.keyIsId)

/-- Whether every aggregate call in a list is deterministic. -/
def AggCalls.deterministic {s : Schema D} : {as : Schema D} → AggCalls D s as → Bool
  | _, .nil => true
  | _, .cons c cs => c.deterministic && cs.deterministic

mutual

/-- Whether an expression is guaranteed to have at most one outcome
(`SPEC.md` §7). Every expression without a subquery has one. `scalar .anyRow`
returns the value of any row of its subquery, so it is answered `false`; the
upgrade is to accept it when `Plan.atMostOneRow` holds of the subquery.
`scalar .errorOnMany` and `quant` have one outcome when their subquery and
predicate do: the value of a one-row bag, an error, and a Kleene `OR` or `AND`
do not depend on the order of the rows. -/
def Expr.deterministic {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | _, .var _ => true
  | _, .lit _ => true
  | _, .call _ es => es.deterministic
  | _, .and a b => a.deterministic && b.deterministic
  | _, .or a b => a.deterministic && b.deterministic
  | _, .not a => a.deterministic
  | _, .ite c a b => c.deterministic && a.deterministic && b.deterministic
  | _, .coalesce a b => a.deterministic && b.deterministic
  | _, .isNull a => a.deterministic
  | _, .eq a b => a.deterministic && b.deterministic
  | _, .notDistinct a b => a.deterministic && b.deterministic
  | _, .scalar .errorOnMany q => q.deterministic
  | _, .scalar .anyRow _ => false
  | _, .quant _ q e => q.deterministic && e.deterministic
  | _, .opaqueOp op es => op.deterministic && es.deterministic

/-- Whether every expression in a list is guaranteed to have at most one outcome. -/
def Exprs.deterministic {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Bool
  | _, .nil => true
  | _, .cons e es => e.deterministic && es.deterministic

/-- Whether a plan is guaranteed to have at most one outcome (`SPEC.md` §7): its
expressions are deterministic, and it has no `distinct` or `UNION` without
`ALL` over a schema that contains a type whose grouping key is not injective
(`D.keyIsId t = false`), no order-dependent `limit`, and no aggregate whose
result depends on the order of its input. A join of any kind, dependent or not,
is deterministic when its inputs and condition are: its output depends on each
left row's right rows and truth values only as a bag.

Deliberately conservative: `letRel` is answered `false`. Its body is evaluated
on every list presentation of the bound bag, and showing that the body's
outcomes do not depend on the presentation needs a lemma that `eval` reads a
relation variable only as a bag. The upgrade is that lemma (a renaming
agreement that compares relation frames as bags), after which `letRel` is
deterministic when its two plans are. -/
def Plan.deterministic {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Bool
  | _, .scan _ => true
  | _, .values rs => rs.deterministic
  | _, .filter p e => p.deterministic && e.deterministic
  | _, .project p es => p.deterministic && es.deterministic
  | s, .distinct p => s.all D.keyIsId && p.deterministic
  | _, .join _ l r c => l.deterministic && r.deterministic && c.deterministic
  | s, .setOp .union all l r => (all || s.all D.keyIsId) && l.deterministic && r.deterministic
  | s, .setOp .intersect _ l r => s.all D.keyIsId && l.deterministic && r.deterministic
  | s, .setOp .except _ l r => s.all D.keyIsId && l.deterministic && r.deterministic
  | _, .limit p _ fetch offset =>
    (fetch == some 0 || (offset == 0 && fetch.isNone)) && p.deterministic
  | _, .aggregate (ks := ks) p g aggs =>
    p.deterministic && aggs.deterministic &&
      match g with
      | .scalar => true
      | .keys _ => ks.all D.keyIsId
  | _, .window _ _ => false
  | _, .depJoin _ l r c => l.deterministic && r.deterministic && c.deterministic
  | _, .letRel _ _ => false
  | _, .letRec _ _ _ _ => false
  | _, .relRef _ => true
  | _, .opaquePlan op ps => op.deterministic && ps.deterministic

/-- Whether every plan in a list is guaranteed to have at most one outcome. -/
def Plans.deterministic {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → Bool
  | _, .nil => true
  | _, .cons p ps => p.deterministic && ps.deterministic

/-- Whether every row of a `values` plan is guaranteed to have at most one outcome. -/
def Rows.deterministic {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → Bool
  | _, .nil => true
  | _, .cons es rs => es.deterministic && rs.deterministic

end

end Sqlemma
