module

public import Sqlemma.Core.Subst

/-!
# The executable evaluator

`exec` is a computable, list-based evaluator that resolves every choice
deterministically (`SPEC.md` §6.6). It is what the `#guard` tests and the
conformance suites run, and `Core/ExecSound.lean` proves that its outcome, read
as a bag, is one of the outcomes of the trusted semantics `eval`.

Errors and divergence follow `SPEC.md` §6.3: there is one SQL runtime error
(`Outcome.err`, `.sql` in `exec`) and one divergence outcome (`Outcome.diverge`,
bounded by `recFuel` via `.outOfFuel` in `exec`); a plan operator fails or
diverges if any of its children or any evaluation of its expressions does; `and`
and `or` evaluate both operands; only `ite` and `coalesce` skip an operand.
Stopping at the first error or fuel exhaustion returns one outcome admitted by
symmetric `Outcomes.both` in `eval`.

Deterministic choices: `distinct` keeps the first row of each key class, and
sorting is stable, so ties keep the plan's order. A subquery is evaluated once
per evaluation of the expression holding it, so once per outer row; `scalar` in
`anyRow` mode returns the first row's value. `execQ` computes a subquery that does
not read its row once (`Plan.hoist`), which gives the same result.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Keep the rows that are not key-equal to an earlier row or to a row of `seen`. -/
def dedupKeyFrom {s : Schema D} (seen : List (Row D s)) : List (Row D s) → List (Row D s)
  | [] => []
  | r :: rs =>
    if seen.any (Row.keyEq · r) then dedupKeyFrom seen rs else r :: dedupKeyFrom (r :: seen) rs

/-- Keep the first row of each key class, in order.

Deliberate simplification: this compares each row with every kept row, so it is
quadratic. It is correct for any `gkey`, which has no order to sort by; if the
conformance corpus makes it too slow, the upgrade is to hash or sort by key when
the dialect provides one. -/
def dedupKey {s : Schema D} (rows : List (Row D s)) : List (Row D s) := dedupKeyFrom [] rows

/-- Remove the first row in `rs` that is key-equal to `x`, returning the
remaining rows if one was found. -/
def removeFirstKey {s : Schema D} (x : Row D s) : List (Row D s) → Option (List (Row D s))
  | [] => none
  | y :: ys =>
    if Row.keyEq x y then some ys
    else (removeFirstKey x ys).map (y :: ·)

/-- `INTERSECT ALL`: keep `min m n` rows per key class from `ls` against `rs`. -/
def intersectAll {s : Schema D} : List (Row D s) → List (Row D s) → List (Row D s)
  | [], _ => []
  | x :: xs, rs =>
    match removeFirstKey x rs with
    | some rs' => x :: intersectAll xs rs'
    | none => intersectAll xs rs

/-- `EXCEPT ALL`: keep `m - n` rows per key class from `ls` not matched in `rs`. -/
def exceptAll {s : Schema D} : List (Row D s) → List (Row D s) → List (Row D s)
  | [], _ => []
  | x :: xs, rs =>
    match removeFirstKey x rs with
    | some rs' => exceptAll xs rs'
    | none => x :: exceptAll xs rs

/-- Filter rows by an aggregate call's optional Boolean filter column. -/
def aggFilter {s : Schema D} (f : Option (Col s D.boolTy)) (rows : List (Row D s)) :
    List (Row D s) :=
  match f with
  | none => rows
  | some c => rows.filter fun r => truthOf (r.get c) == some true

/-- Evaluate one aggregate call on a list of input rows belonging to one group. -/
def execAggCall (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (rows : List (Row D s)) : Except Unit (Option (D.Val r)) :=
  let filt := aggFilter c.filter rows
  let sorted := filt.mergeSort fun x y => cmpRows c.order x y != .gt
  let projected := sorted.map fun row => row.select c.argCols
  let args := if c.distinct then dedupKey projected else projected
  D.evalAgg env c.op args

/-- Evaluate a list of aggregate calls on one group's rows. -/
def execAggCalls (env : D.Env) {s : Schema D} :
    {as : Schema D} → AggCalls D s as → List (Row D s) → Except Unit (Row D as)
  | _, .nil, _ => pure .nil
  | _, .cons c cs, rows => do
    let v ← execAggCall env c rows
    let vs ← execAggCalls env cs rows
    pure (.cons v vs)

/-- Evaluate `GROUP BY cols` with aggregate calls `aggs` on `rows`. -/
def execGroupKeys (env : D.Env) {s ks as : Schema D}
    (cols : Cols s ks) (aggs : AggCalls D s as) (rows : List (Row D s)) :
    Except Unit (List (Row D (ks ++ as))) :=
  let reps := dedupKey (rows.map fun r => r.select cols)
  reps.mapM fun kv => do
    let grp := rows.filter fun r => Row.key (r.select cols) == Row.key kv
    let av ← execAggCalls env aggs grp
    pure (Row.append kv av)

/-- Evaluate one window call over an indexed list of rows, sorting each
partition stably by `call.orderBy`. -/
def execWinCall (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) :
    Except Unit (List (Option (D.Val ret))) := do
  let pkeys := (indexed.map fun (_, r) => Row.key (r.select call.partitionBy)).eraseDups
  let parts ← pkeys.mapM fun k =>
    let part := indexed.filter fun (_, r) => Row.key (r.select call.partitionBy) == k
    let sorted := part.mergeSort fun a b => cmpRows call.orderBy a.2 b.2 != .gt
    evalWinPartition env call sorted
  pure (attachWinCol indexed parts.flatten)

/-- Evaluate a list of window calls over an indexed list of rows. -/
def execWinCalls (env : D.Env) {s : Schema D} (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → WinCalls D s ws → Except Unit (List (Row D ws))
  | _, .nil => pure (indexed.map fun _ => .nil)
  | _, .cons c cs => do
    let col ← execWinCall env c indexed
    let rest ← execWinCalls env indexed cs
    pure (List.zipWith HList.cons col rest)

/-- Default iteration limit for recursive CTEs (`Plan.letRec`). -/
def defaultRecFuel : Nat := 1000

/-- Error returned by `exec`: a SQL runtime error (`.sql`, corresponding to
`Outcome.err` in `eval`), exhausting the recursive CTE iteration budget
(`.outOfFuel`), or encountering an uninterpreted opaque operator (`.opaqueOp`). -/
inductive ExecErr : Type where
  | sql
  | outOfFuel
  | opaqueOp
  deriving DecidableEq, Repr

/-- Lift a SQL error (`Except Unit`) into `Except ExecErr`. -/
def ExecErr.ofSql {α : Type} : Except Unit α → Except ExecErr α
  | .ok a => .ok a
  | .error () => .error .sql

/-- Bounded recursive CTE iteration: apply `step` to the working table `work`
up to `fuel` times, accumulating into `acc` and halting when `work` is empty.
Returns `.error .outOfFuel` if `work` is still non-empty when `fuel` reaches 0. -/
def execRecLoop (all : Bool) {s : Schema D}
    (step : List (Row D s) → Except ExecErr (List (Row D s))) :
    Nat → List (Row D s) → List (Row D s) → Except ExecErr (List (Row D s))
  | 0, acc, work => if work.isEmpty then pure acc else .error .outOfFuel
  | fuel + 1, acc, work =>
    if work.isEmpty then pure acc
    else do
      let next ← step work
      if all then execRecLoop all step fuel (acc ++ next) next
      else
        let fresh := dedupKey (next.filter fun x => !acc.any (Row.keyEq x ·))
        execRecLoop all step fuel (acc ++ fresh) fresh

/-- Evaluate a join of kind `k` one left row at a time (`SPEC.md` §12, "Per-left-row
join semantics"): for each row `x` of `ls`, take the right rows `right x`, evaluate
the condition `p x y` on every right row `y`, and let `DepKind.joinRows` make
`x`'s output rows. A `join` passes the same right rows for every `x`; a `depJoin`
evaluates its right side under `x`. -/
def execPerLeftRow {a b : Schema D} (k : DepKind) (ls : List (Row D a))
    (right : Row D a → Except ExecErr (List (Row D b)))
    (p : Row D a → Row D b → Except ExecErr (Option Bool)) :
    Except ExecErr (List (Row D (k.toJoin.out D a b))) := do
  let outs ← ls.mapM fun x => do
    let rs ← right x
    let ms ← rs.mapM fun y => do pure (y, ← p x y)
    ExecErr.ofSql (k.joinRows x ms)
  pure outs.flatten

mutual

/-- Evaluate an expression under a valuation of its context. -/
def execE (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {t : D.Ty} (e : Expr D Γ t) (fuel : Nat := defaultRecFuel) :
    Except ExecErr (Option (D.Val t)) :=
  match e with
  | .var v => pure (ρ.lookup v)
  | .lit c => pure c
  | .call f es => do ExecErr.ofSql (D.evalOp env f (← execEs env db ρ es fuel))
  | .and a b => do
    let x ← execE env db ρ a fuel
    let y ← execE env db ρ b fuel
    pure (ofTruth (kleeneAnd (truthOf x) (truthOf y)))
  | .or a b => do
    let x ← execE env db ρ a fuel
    let y ← execE env db ρ b fuel
    pure (ofTruth (kleeneOr (truthOf x) (truthOf y)))
  | .not a => do
    let x ← execE env db ρ a fuel
    pure (ofTruth ((truthOf x).map (!·)))
  | .ite c a b => do
    let x ← execE env db ρ c fuel
    if truthOf x = some true then execE env db ρ a fuel else execE env db ρ b fuel
  | .coalesce a b => do
    match ← execE env db ρ a fuel with
    | some x => pure (some x)
    | none => execE env db ρ b fuel
  | .isNull a => do
    let x ← execE env db ρ a fuel
    pure (some (D.ofBool x.isNone))
  | .eq (t := t) a b => do
    let x ← execE env db ρ a fuel
    let y ← execE env db ρ b fuel
    match x, y with
    | some x, some y => return ofTruth (← ExecErr.ofSql (D.evalEq t x y))
    | _, _ => pure none
  | .notDistinct (t := t) a b => do
    let x ← execE env db ρ a fuel
    let y ← execE env db ρ b fuel
    pure (some (D.ofBool (Row.keyEqVal t x y)))
  | .scalar m q => do ExecErr.ofSql (m.ofRows (← exec env db ρ q fuel))
  | .quant k q e => do
    let rows ← exec env db ρ q fuel
    let ts ← rows.mapM fun r => do pure (truthOf (← execE env db (.row r ρ) e fuel))
    pure (ofTruth (k.truth ts))
  | .opaqueOp _ _ => .error .opaqueOp

/-- Evaluate a list of expressions into a row. -/
def execEs (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D Γ ts) (fuel : Nat := defaultRecFuel) :
    Except ExecErr (Row D ts) :=
  match es with
  | .nil => pure .nil
  | .cons e es => do
    let x ← execE env db ρ e fuel
    let xs ← execEs env db ρ es fuel
    pure (.cons x xs)

/-- Evaluate a plan under a valuation of its context. -/
def exec (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} (p : Plan D Γ s) (fuel : Nat := defaultRecFuel) :
    Except ExecErr (List (Row D s)) :=
  match p with
  | .scan t => pure (db.rows t)
  | .values rs => execRows env db ρ rs fuel
  | .filter p e => do
    let rows ← exec env db ρ p fuel
    rows.filterMapM fun r => do
      let x ← execE env db (.row r ρ) e fuel
      pure (if truthOf x = some true then some r else none)
  | .project p es => do
    let rows ← exec env db ρ p fuel
    rows.mapM fun r => execEs env db (.row r ρ) es fuel
  | .distinct p => do
    let rows ← exec env db ρ p fuel
    pure (dedupKey rows)
  | .join .inner l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    let pairs := ls.flatMap fun x => rs.map fun y => Row.append x y
    pairs.filterMapM fun xy => do
      let v ← execE env db (.row xy ρ) c fuel
      pure (if truthOf v = some true then some xy else none)
  | .join .left l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    let grid ← ls.mapM fun x => rs.mapM fun y => do
      let v ← execE env db (.row (Row.append x y) ρ) c fuel
      pure (truthOf v == some true)
    pure (outerJoinRows false ls rs grid)
  | .join .full l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    let grid ← ls.mapM fun x => rs.mapM fun y => do
      let v ← execE env db (.row (Row.append x y) ρ) c fuel
      pure (truthOf v == some true)
    pure (outerJoinRows true ls rs grid)
  | .join .semi l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .semi ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .join .anti l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .anti ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .join .antiNA l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .antiNA ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .join .mark l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .mark ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .join .mark2 l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .mark2 ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .join .single l r c => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    execPerLeftRow .single ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .depJoin k l r c => do
    let ls ← exec env db ρ l fuel
    execPerLeftRow k ls (fun x => exec env db (.row x ρ) r fuel) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c fuel))
  | .letRel b body => do
    let rows ← exec env db ρ b fuel
    exec env db (.rel rows ρ) body fuel
  | .letRec all base step body => do
    let b₀ ← exec env db ρ base fuel
    let r₀ := if all then b₀ else dedupKey b₀
    let res ← execRecLoop all (fun w => exec env db (.rel w ρ) step fuel) fuel r₀ r₀
    exec env db (.rel res ρ) body fuel
  | .relRef v => pure (ρ.lookupRel v)
  | .setOp .union all l r => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    pure (if all then ls ++ rs else dedupKey (ls ++ rs))
  | .setOp .intersect all l r => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    pure (if all then intersectAll ls rs else dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)))
  | .setOp .except all l r => do
    let ls ← exec env db ρ l fuel
    let rs ← exec env db ρ r fuel
    pure (if all then exceptAll ls rs else dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)))
  | .limit p keys fetch offset => do
    let rows ← exec env db ρ p fuel
    let sorted := rows.mergeSort fun x y => cmpRows keys x y != .gt
    pure (sliceRows offset fetch sorted)
  | .aggregate p .scalar aggs => do
    let rows ← exec env db ρ p fuel
    let av ← ExecErr.ofSql (execAggCalls env aggs rows)
    pure [av]
  | .aggregate p (.keys cols) aggs => do
    let rows ← exec env db ρ p fuel
    ExecErr.ofSql (execGroupKeys env cols aggs rows)
  | .window p calls => do
    let rows ← exec env db ρ p fuel
    let wrows ← ExecErr.ofSql (execWinCalls env (enumRows rows) calls)
    pure (List.zipWith Row.append rows wrows)
  | .opaquePlan _ _ => .error .opaqueOp

/-- Evaluate the rows of a `values` plan. -/
def execRows (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} (rs : Rows D Γ s) (fuel : Nat := defaultRecFuel) :
    Except ExecErr (List (Row D s)) :=
  match rs with
  | .nil => pure []
  | .cons es rs => do
    let r ← execEs env db ρ es fuel
    let rs ← execRows env db ρ rs fuel
    pure (r :: rs)

end

/-! ## Subqueries that do not read their row

A subquery in an expression of a plan node is evaluated once per row the
expression is evaluated on (`SPEC.md` §6.3). When it does not read that row, every
one of those evaluations has the same result, so `execQ` computes it once,
before evaluating the plan, and puts its rows in its place as literals. This is
`exec` itself, unchanged in result (`exec_hoist`), only faster: an uncorrelated
`IN (SELECT …)` over a table of `n` rows in a filter over `n` rows evaluates the
subquery's predicates `n` times rather than `n²` times.

Deliberate simplification: only the subqueries of the expressions of the
top-level plan's nodes are computed once; a subquery that reads only frames
further out, or one nested in another subquery, in a quantifier's predicate, in
the right side of a `depJoin` or in the body of a `letRel`, is still evaluated
each time. A subquery whose evaluation fails is left in place,
so it fails exactly where it did, and only if it is evaluated. -/

/-- The expressions of a `values` row holding the values of a row, as literals. -/
def Row.toLits {Γ : Ctx D} : {s : Schema D} → Row D s → Exprs D Γ s
  | _, .nil => .nil
  | _, .cons v r => .cons (.lit v) (Row.toLits r)

/-- The rows of a `values` plan holding a list of rows, as literals. -/
def Rows.ofList {Γ : Ctx D} {s : Schema D} : List (Row D s) → Rows D Γ s
  | [] => .nil
  | r :: rs => .cons (Row.toLits r) (Rows.ofList rs)

/-- A subquery of an expression over a row `b`, with its result put in place as a
`values` plan when it does not read `b` and its evaluation under `ρ` succeeds;
otherwise the subquery itself. -/
def Plan.hoistSub (env : D.Env) (db : DB D) {Γ : Ctx D} {b : Binding D} {s : Schema D}
    (ρ : Valuation D Γ) (q : Plan D (b :: Γ) s) (fuel : Nat := defaultRecFuel) :
    Plan D (b :: Γ) s :=
  match q.strengthen with
  | some q' =>
    match exec env db ρ q' fuel with
    | .ok rows => .values (Rows.ofList rows)
    | .error _ => q
  | none => q

mutual

/-- An expression over a row `b` with each unconditionally evaluated subquery at its
top level put through `Plan.hoistSub`. Short-circuit branches of `ite` and `coalesce`
and a quantifier's predicate are left alone so untaken branches are never eagerly
evaluated. -/
def Expr.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {b : Binding D} (ρ : Valuation D Γ)
    {t : D.Ty} (e : Expr D (b :: Γ) t) (fuel : Nat := defaultRecFuel) : Expr D (b :: Γ) t :=
  match e with
  | .var v => .var v
  | .lit c => .lit c
  | .call f es => .call f (Exprs.hoist env db ρ es fuel)
  | .and a c => .and (Expr.hoist env db ρ a fuel) (Expr.hoist env db ρ c fuel)
  | .or a c => .or (Expr.hoist env db ρ a fuel) (Expr.hoist env db ρ c fuel)
  | .not a => .not (Expr.hoist env db ρ a fuel)
  | .ite c a a' => .ite (Expr.hoist env db ρ c fuel) a a'
  | .coalesce a c => .coalesce (Expr.hoist env db ρ a fuel) c
  | .isNull a => .isNull (Expr.hoist env db ρ a fuel)
  | .eq a c => .eq (Expr.hoist env db ρ a fuel) (Expr.hoist env db ρ c fuel)
  | .notDistinct a c => .notDistinct (Expr.hoist env db ρ a fuel) (Expr.hoist env db ρ c fuel)
  | .scalar m q => .scalar m (Plan.hoistSub env db ρ q fuel)
  | .quant k q e => .quant k (Plan.hoistSub env db ρ q fuel) e
  | .opaqueOp op es => .opaqueOp op (Exprs.hoist env db ρ es fuel)

/-- `Expr.hoist` on each expression of a list. -/
def Exprs.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {b : Binding D} (ρ : Valuation D Γ)
    {ts : Schema D} (es : Exprs D (b :: Γ) ts) (fuel : Nat := defaultRecFuel) :
    Exprs D (b :: Γ) ts :=
  match es with
  | .nil => .nil
  | .cons e es => .cons (Expr.hoist env db ρ e fuel) (Exprs.hoist env db ρ es fuel)

end

mutual

/-- A plan whose nodes' expressions are put through `Expr.hoist`: their subqueries
that do not read the node's row are evaluated once, under `ρ`. -/
def Plan.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {s : Schema D} (p : Plan D Γ s) (fuel : Nat := defaultRecFuel) : Plan D Γ s :=
  match p with
  | .scan t => .scan t
  | .values rs => .values rs
  | .filter p e => .filter (Plan.hoist env db ρ p fuel) (Expr.hoist env db ρ e fuel)
  | .project p es => .project (Plan.hoist env db ρ p fuel) (Exprs.hoist env db ρ es fuel)
  | .distinct p => .distinct (Plan.hoist env db ρ p fuel)
  | .join k l r c =>
    .join k (Plan.hoist env db ρ l fuel) (Plan.hoist env db ρ r fuel) (Expr.hoist env db ρ c fuel)
  | .setOp o all l r => .setOp o all (Plan.hoist env db ρ l fuel) (Plan.hoist env db ρ r fuel)
  | .limit p keys fetch offset => .limit (Plan.hoist env db ρ p fuel) keys fetch offset
  | .aggregate p g aggs => .aggregate (Plan.hoist env db ρ p fuel) g aggs
  | .window p calls => .window (Plan.hoist env db ρ p fuel) calls
  | .depJoin k l r c => .depJoin k (Plan.hoist env db ρ l fuel) r (Expr.hoist env db ρ c fuel)
  | .letRel b body => .letRel (Plan.hoist env db ρ b fuel) body
  | .letRec all base step body => .letRec all (Plan.hoist env db ρ base fuel) step body
  | .relRef v => .relRef v
  | .opaquePlan op ps => .opaquePlan op (Plans.hoist env db ρ ps fuel)

/-- `Plan.hoist` on each plan of a list. -/
def Plans.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ)
    {ss : List (Schema D)} (ps : Plans D Γ ss) (fuel : Nat := defaultRecFuel) : Plans D Γ ss :=
  match ps with
  | .nil => .nil
  | .cons p ps => .cons (Plan.hoist env db ρ p fuel) (Plans.hoist env db ρ ps fuel)

end

/-- Evaluate a query under statement parameter arguments `args`: evaluate the
plan in `.row args .nil`, with its uncorrelated subqueries computed once
(`Plan.hoist`, which does not change the result), sort it stably by the
ordering, drop `offset` rows, keep `fetch` rows, and select the output columns. -/
def execQ {params out : Schema D} (env : D.Env) (db : DB D) (q : Query D params out)
    (args : Row D params) (fuel : Nat := defaultRecFuel) :
    Except ExecErr (List (Row D out)) := do
  let rows ← exec env db (.row args .nil) (q.plan.hoist env db (.row args .nil) fuel) fuel
  let sorted := rows.mergeSort fun x y => cmpRows q.order x y != .gt
  let kept := sliceRows q.offset q.fetch sorted
  pure (kept.map fun r => r.select q.output)

end Sqlemma
