import Sqlemma.Core.Plan

/-!
# The executable evaluator

`exec` is a computable, list-based evaluator that resolves every choice
deterministically (`SPEC.md` §6.6). It is what the `#guard` tests and the
conformance suites run, and M1 step 3 proves that its outcome, read as a bag, is
one of the outcomes of the trusted semantics `eval`.

Errors follow `SPEC.md` §6.3: there is one error value; a plan operator fails if
any of its children or any evaluation of its expressions fails; `and` and `or`
evaluate both operands; only `ite` and `coalesce` skip an operand. Since all
errors are the same value, stopping at the first one gives the same outcome as
evaluating everything.

Deterministic choices: `distinct` keeps the first row of each key class, and
sorting is stable, so ties keep the plan's order.
-/

namespace Sqlemma

variable {D : Dialect}

/-- `TRUE`, `FALSE` or `NULL` as `Option Bool`. -/
def truthOf (v : Option (D.Val D.boolTy)) : Option Bool := v.map D.toBool

/-- A truth value as a dialect value. -/
def ofTruth (b : Option Bool) : Option (D.Val D.boolTy) := b.map D.ofBool

/-- Kleene `AND`: `FALSE` if either side is `FALSE`, else `NULL` if either is `NULL`. -/
def kleeneAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Kleene `OR`: `TRUE` if either side is `TRUE`, else `NULL` if either is `NULL`. -/
def kleeneOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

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
    rows.filterM fun r => do
      let x ← execE env db (.row r ρ) e
      pure (truthOf x = some true)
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
    pairs.filterM fun xy => do
      let v ← execE env db (.row xy ρ) c
      pure (truthOf v = some true)
  | _, .setOp .union all l r => do
    let ls ← exec env db ρ l
    let rs ← exec env db ρ r
    pure (if all then ls ++ rs else dedupKey (ls ++ rs))

/-- Evaluate the rows of a `values` plan. -/
def execRows (env : D.Env) (db : DB D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Rows D Γ s → Except Unit (List (Row D s))
  | _, .nil => pure []
  | _, .cons es rs => do
    let r ← execEs env db ρ es
    let rs ← execRows env db ρ rs
    pure (r :: rs)

end

/-- Compare two possibly-`NULL` values for one sort key. -/
def SortKey.cmpVal {s : Schema D} (k : SortKey s) :
    Option (D.Val k.ty) → Option (D.Val k.ty) → Ordering
  | none, none => .eq
  | none, some _ => if k.nullsFirst then .lt else .gt
  | some _, none => if k.nullsFirst then .gt else .lt
  | some x, some y => if k.desc then D.cmp k.ty y x else D.cmp k.ty x y

/-- Compare two rows by a list of sort keys, the first key first. -/
def cmpRows {s : Schema D} : List (SortKey s) → Row D s → Row D s → Ordering
  | [], _, _ => .eq
  | k :: ks, x, y => (k.cmpVal (x.get k.col) (y.get k.col)).then (cmpRows ks x y)

/-- Evaluate a query: evaluate the plan, sort it stably by the ordering, drop
`offset` rows, keep `fetch` rows, and select the output columns. -/
def execQ {out : Schema D} (env : D.Env) (db : DB D) (q : Query D out) :
    Except Unit (List (Row D out)) := do
  let rows ← exec env db .nil q.plan
  let sorted := rows.mergeSort fun x y => cmpRows q.order x y != .gt
  let window := sorted.drop q.offset
  let kept := match q.fetch with
    | none => window
    | some n => window.take n
  pure (kept.map fun r => r.select q.output)

end Sqlemma
