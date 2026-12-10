module

public import Sqlemma.Core.Subst

/-!
# The executable evaluator

`exec` is a computable, list-based evaluator that resolves every choice
deterministically (`SPEC.md` §6.6). It is what the `#guard` tests and the
conformance suites run, and `Core/ExecSound.lean` proves that its outcome, read
as a bag, is one of the outcomes of the trusted semantics `eval`.

Errors follow `SPEC.md` §6.3: there is one error value; a plan operator fails if
any of its children or any evaluation of its expressions fails; `and` and `or`
evaluate both operands; only `ite` and `coalesce` skip an operand. Since all
errors are the same value, stopping at the first one gives the same outcome as
evaluating everything.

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

/-- Evaluate a join of kind `k` one left row at a time (`SPEC.md` §12, "Per-left-row
join semantics"): for each row `x` of `ls`, take the right rows `right x`, evaluate
the condition `p x y` on every right row `y`, and let `DepKind.joinRows` make
`x`'s output rows. A `join` passes the same right rows for every `x`; a `depJoin`
evaluates its right side under `x`. -/
def execPerLeftRow {a b : Schema D} (k : DepKind) (ls : List (Row D a))
    (right : Row D a → Except Unit (List (Row D b)))
    (p : Row D a → Row D b → Except Unit (Option Bool)) :
    Except Unit (List (Row D (k.toJoin.out D a b))) := do
  let outs ← ls.mapM fun x => do
    let rs ← right x
    let ms ← rs.mapM fun y => do pure (y, ← p x y)
    k.joinRows x ms
  pure outs.flatten

mutual

/-- Evaluate an expression under a valuation of its context. -/
def execE (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → Expr D Γ t → Except Unit (Option (D.Val t))
  | _, .var v => pure (ρ.lookup v)
  | _, .lit c => pure c
  | _, .call f es => do D.evalOp env f (← execEs env db ρ es)
  | _, .and a b => do
    let x ← execE env db ρ a
    let y ← execE env db ρ b
    pure (ofTruth (kleeneAnd (truthOf x) (truthOf y)))
  | _, .or a b => do
    let x ← execE env db ρ a
    let y ← execE env db ρ b
    pure (ofTruth (kleeneOr (truthOf x) (truthOf y)))
  | _, .not a => do
    let x ← execE env db ρ a
    pure (ofTruth ((truthOf x).map (!·)))
  | _, .ite c a b => do
    let x ← execE env db ρ c
    if truthOf x = some true then execE env db ρ a else execE env db ρ b
  | _, .coalesce a b => do
    match ← execE env db ρ a with
    | some x => pure (some x)
    | none => execE env db ρ b
  | _, .isNull a => do
    let x ← execE env db ρ a
    pure (some (D.ofBool x.isNone))
  | _, .eq (t := t) a b => do
    let x ← execE env db ρ a
    let y ← execE env db ρ b
    match x, y with
    | some x, some y => return ofTruth (← D.evalEq t x y)
    | _, _ => pure none
  | _, .notDistinct (t := t) a b => do
    let x ← execE env db ρ a
    let y ← execE env db ρ b
    pure (some (D.ofBool (Row.keyEqVal t x y)))
  | _, .scalar m q => do m.ofRows (← exec env db ρ q)
  | _, .quant k q e => do
    let rows ← exec env db ρ q
    let ts ← rows.mapM fun r => do pure (truthOf (← execE env db (.row r ρ) e))
    pure (ofTruth (k.truth ts))

/-- Evaluate a list of expressions into a row. -/
def execEs (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → Exprs D Γ ts → Except Unit (Row D ts)
  | _, .nil => pure .nil
  | _, .cons e es => do
    let x ← execE env db ρ e
    let xs ← execEs env db ρ es
    pure (.cons x xs)

/-- Evaluate a plan under a valuation of its context. -/
def exec (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Plan D Γ s → Except Unit (List (Row D s))
  | _, .scan t => pure (db.rows t)
  | _, .values rs => execRows env db ρ rs
  | _, .filter p e => do
    let rows ← exec env db ρ p
    rows.filterMapM fun r => do
      let x ← execE env db (.row r ρ) e
      pure (if truthOf x = some true then some r else none)
  | _, .project p es => do
    let rows ← exec env db ρ p
    rows.mapM fun r => execEs env db (.row r ρ) es
  | _, .distinct p => do
    let rows ← exec env db ρ p
    pure (dedupKey rows)
  | _, .join .inner l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    let pairs := ls.flatMap fun x => rs.map fun y => Row.append x y
    pairs.filterMapM fun xy => do
      let v ← execE env db (.row xy ρ) c
      pure (if truthOf v = some true then some xy else none)
  | _, .join .left l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    let grid ← ls.mapM fun x => rs.mapM fun y => do
      let v ← execE env db (.row (Row.append x y) ρ) c
      pure (truthOf v == some true)
    pure (outerJoinRows false ls rs grid)
  | _, .join .full l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    let grid ← ls.mapM fun x => rs.mapM fun y => do
      let v ← execE env db (.row (Row.append x y) ρ) c
      pure (truthOf v == some true)
    pure (outerJoinRows true ls rs grid)
  | _, .join .semi l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .semi ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .join .anti l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .anti ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .join .antiNA l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .antiNA ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .join .mark l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .mark ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .join .mark2 l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .mark2 ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .join .single l r c => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    execPerLeftRow .single ls (fun _ => pure rs) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .depJoin k l r c => do
    let ls ← exec env db ρ l
    execPerLeftRow k ls (fun x => exec env db (.row x ρ) r) fun x y => do
      pure (truthOf (← execE env db (.row (Row.append x y) ρ) c))
  | _, .letRel b body => do
    let rows ← exec env db ρ b
    exec env db (.rel rows ρ) body
  | _, .relRef v => pure (ρ.lookupRel v)
  | _, .setOp .union all l r => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    pure (if all then ls ++ rs else dedupKey (ls ++ rs))
  | _, .setOp .intersect all l r => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    pure (if all then intersectAll ls rs else dedupKey (ls.filter fun x => rs.any (Row.keyEq x ·)))
  | _, .setOp .except all l r => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    pure (if all then exceptAll ls rs else dedupKey (ls.filter fun x => !rs.any (Row.keyEq x ·)))
  | _, .limit p keys fetch offset => do
    let rows ← exec env db ρ p
    let sorted := rows.mergeSort fun x y => cmpRows keys x y != .gt
    pure (sliceRows offset fetch sorted)
  | _, .aggregate p .scalar aggs => do
    let rows ← exec env db ρ p
    let av ← execAggCalls env aggs rows
    pure [av]
  | _, .aggregate p (.keys cols) aggs => do
    let rows ← exec env db ρ p
    execGroupKeys env cols aggs rows
  | _, .window p calls => do
    let rows ← exec env db ρ p
    let wrows ← execWinCalls env (enumRows rows) calls
    pure (List.zipWith Row.append rows wrows)

/-- Evaluate the rows of a `values` plan. -/
def execRows (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Rows D Γ s → Except Unit (List (Row D s))
  | _, .nil => pure []
  | _, .cons es rs => do
    let r ← execEs env db ρ es
    let rs ← execRows env db ρ rs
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
    (ρ : Valuation D Γ) (q : Plan D (b :: Γ) s) : Plan D (b :: Γ) s :=
  match q.strengthen with
  | some q' =>
    match exec env db ρ q' with
    | .ok rows => .values (Rows.ofList rows)
    | .error _ => q
  | none => q

mutual

/-- An expression over a row `b` with each subquery at its top level put through
`Plan.hoistSub`. A quantifier's predicate is left alone. -/
def Expr.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {b : Binding D} (ρ : Valuation D Γ) :
    {t : D.Ty} → Expr D (b :: Γ) t → Expr D (b :: Γ) t
  | _, .var v => .var v
  | _, .lit c => .lit c
  | _, .call f es => .call f (Exprs.hoist env db ρ es)
  | _, .and a c => .and (Expr.hoist env db ρ a) (Expr.hoist env db ρ c)
  | _, .or a c => .or (Expr.hoist env db ρ a) (Expr.hoist env db ρ c)
  | _, .not a => .not (Expr.hoist env db ρ a)
  | _, .ite c a a' => .ite (Expr.hoist env db ρ c) (Expr.hoist env db ρ a) (Expr.hoist env db ρ a')
  | _, .coalesce a c => .coalesce (Expr.hoist env db ρ a) (Expr.hoist env db ρ c)
  | _, .isNull a => .isNull (Expr.hoist env db ρ a)
  | _, .eq a c => .eq (Expr.hoist env db ρ a) (Expr.hoist env db ρ c)
  | _, .notDistinct a c => .notDistinct (Expr.hoist env db ρ a) (Expr.hoist env db ρ c)
  | _, .scalar m q => .scalar m (Plan.hoistSub env db ρ q)
  | _, .quant k q e => .quant k (Plan.hoistSub env db ρ q) e

/-- `Expr.hoist` on each expression of a list. -/
def Exprs.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} {b : Binding D} (ρ : Valuation D Γ) :
    {ts : Schema D} → Exprs D (b :: Γ) ts → Exprs D (b :: Γ) ts
  | _, .nil => .nil
  | _, .cons e es => .cons (Expr.hoist env db ρ e) (Exprs.hoist env db ρ es)

end

/-- A plan whose nodes' expressions are put through `Expr.hoist`: their subqueries
that do not read the node's row are evaluated once, under `ρ`. -/
def Plan.hoist (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Plan D Γ s → Plan D Γ s
  | _, .scan t => .scan t
  | _, .values rs => .values rs
  | _, .filter p e => .filter (Plan.hoist env db ρ p) (Expr.hoist env db ρ e)
  | _, .project p es => .project (Plan.hoist env db ρ p) (Exprs.hoist env db ρ es)
  | _, .distinct p => .distinct (Plan.hoist env db ρ p)
  | _, .join k l r c => .join k (Plan.hoist env db ρ l) (Plan.hoist env db ρ r) (Expr.hoist env db ρ c)
  | _, .setOp o all l r => .setOp o all (Plan.hoist env db ρ l) (Plan.hoist env db ρ r)
  | _, .limit p keys fetch offset => .limit (Plan.hoist env db ρ p) keys fetch offset
  | _, .aggregate p g aggs => .aggregate (Plan.hoist env db ρ p) g aggs
  | _, .window p calls => .window (Plan.hoist env db ρ p) calls
  | _, .depJoin k l r c => .depJoin k (Plan.hoist env db ρ l) r (Expr.hoist env db ρ c)
  | _, .letRel b body => .letRel (Plan.hoist env db ρ b) body
  | _, .relRef v => .relRef v

/-- Evaluate a query under statement parameter arguments `args`: evaluate the
plan in `.row args .nil`, with its uncorrelated subqueries computed once
(`Plan.hoist`, which does not change the result), sort it stably by the
ordering, drop `offset` rows, keep `fetch` rows, and select the output columns. -/
def execQ {params out : Schema D} (env : D.Env) (db : DB D) (q : Query D params out)
    (args : Row D params) : Except Unit (List (Row D out)) := do
  let rows ← exec env db (.row args .nil) (q.plan.hoist env db (.row args .nil))
  let sorted := rows.mergeSort fun x y => cmpRows q.order x y != .gt
  let kept := sliceRows q.offset q.fetch sorted
  pure (kept.map fun r => r.select q.output)

end Sqlemma
