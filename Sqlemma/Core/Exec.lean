module

public import Sqlemma.Core.Plan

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
sorting is stable, so ties keep the plan's order.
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

/-- Evaluate the rows of a `values` plan. -/
def execRows (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Rows D Γ s → Except Unit (List (Row D s))
  | _, .nil => pure []
  | _, .cons es rs => do
    let r ← execEs env db ρ es
    let rs ← execRows env db ρ rs
    pure (r :: rs)

end

/-- Evaluate a query: evaluate the plan, sort it stably by the ordering, drop
`offset` rows, keep `fetch` rows, and select the output columns. -/
def execQ {out : Schema D} (env : D.Env) (db : DB D) (q : Query D out) :
    Except Unit (List (Row D out)) := do
  let rows ← exec env db .nil q.plan
  let sorted := rows.mergeSort fun x y => cmpRows q.order x y != .gt
  let kept := sliceRows q.offset q.fetch sorted
  pure (kept.map fun r => r.select q.output)

end Sqlemma
