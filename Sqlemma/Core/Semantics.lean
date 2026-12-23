module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Set.Basic
public import Sqlemma.Core.Guarantee
public import Sqlemma.Core.Constraint
public import Sqlemma.Core.Plan

/-!
# Trusted SQL semantics

This module is the trusted specification (`SPEC.md` §1.2, §6). Every rewrite
law in `Laws/` is proved against `eval` and the three relations defined here,
and `Core/ExecSound.lean` proves that the executable evaluator `exec` agrees
with `eval`.

Key design points (`SPEC.md` §6):

* **Bags:** a plan returns a finite bag (`Multiset`) of rows.
* **Choice:** every evaluation returns a set of outcomes (`Outcomes`), where
  a set with more than one element represents implementation-defined choice
  (e.g., choosing a representative from a grouping-key class when `gkey` is
  non-injective, or breaking ties in a query's `ORDER BY`).
* **Errors & divergence:** there are two distinct non-value outcomes:
  `.err` for SQL runtime errors (e.g. division by zero, overflow) and `.diverge`
  for non-termination (an infinite `WITH RECURSIVE` trace). Operators absorb
  both and evaluate all children and expressions; `and`, `or`, `eq`,
  `notDistinct`, `Exprs.cons`, `Rows.cons`, `join` and `setOp` evaluate both
  operands symmetrically via `Outcomes.both` (where pairing `.err` with
  `.diverge` yields both `{.err, .diverge}`); only `ite` and `coalesce` are
  lazy via `Outcomes.bind`.
* **Relations:** `Equiv` (`O₂ = O₁`), `Refines` (`O₂ ⊆ O₁`) and
  `RefinesRemoveErr` (`.err ∉ O₁ → O₂ ⊆ O₁`), all parameterized by a list of
  integrity constraints `C`. Because `.diverge ≠ .err`, `RefinesRemoveErr`
  removes SQL runtime errors without allowing non-terminating queries to be
  replaced by arbitrary terminating results.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- A finite bag of rows of schema `s` (`SPEC.md` §6.1). -/
abbrev Bag (D : Dialect) (s : Schema D) := Multiset (Row D s)

/-- A single evaluation outcome (`SPEC.md` §6.1, §6.3):
* `ok val`: normal termination with value `val`;
* `err`: a SQL runtime error (such as division by zero or overflow);
* `diverge`: non-termination (an infinite `WITH RECURSIVE` CTE trace). -/
inductive Outcome (α : Type) where
  | ok (val : α)
  | err
  | diverge
  deriving DecidableEq, Repr

namespace Outcome

/-- Apply a pure function to a successful outcome, leaving `.err` and `.diverge` unchanged. -/
def map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .err => .err
  | .diverge => .diverge

/-- Lift a deterministic `Except Unit α` result (which cannot diverge) to an `Outcome α`. -/
def ofExcept {α : Type} : Except Unit α → Outcome α
  | .ok a => .ok a
  | .error () => .err

end Outcome

/-- A set of possible evaluation outcomes: each outcome is `.ok val`, a SQL
runtime error `.err`, or non-termination `.diverge` (`SPEC.md` §6.1). -/
abbrev Outcomes (α : Type) := Set (Outcome α)

namespace Outcomes

/-- A single successful outcome. -/
def pure {α : Type} (a : α) : Outcomes α := {.ok a}

/-- A single SQL runtime error outcome. -/
def err {α : Type} : Outcomes α := {.err}

/-- A single non-termination outcome. -/
def diverge {α : Type} : Outcomes α := {.diverge}

/-- The singleton outcome set of a deterministic `Except` result. -/
def ofExcept {α : Type} (r : Except Unit α) : Outcomes α := {Outcome.ofExcept r}

/-- Apply a pure function to every successful outcome, keeping errors and
divergence unchanged. -/
def map {α β : Type} (f : α → β) (ox : Outcomes α) : Outcomes β :=
  { r | ∃ x ∈ ox, r = x.map f }

/-- Sequential (lazy) composition of outcomes: `.err` and `.diverge` in `ox`
propagate without evaluating `f`; every successful outcome of `ox` is passed to
`f`. -/
def bind {α β : Type} (ox : Outcomes α) (f : α → Outcomes β) : Outcomes β :=
  { r | (r = .err ∧ .err ∈ ox) ∨ (r = .diverge ∧ .diverge ∈ ox) ∨ ∃ a, .ok a ∈ ox ∧ r ∈ f a }

/-- Symmetric strict binary composition of outcomes (`SPEC.md` §6.3): both `ox`
and `oy` are evaluated without fixing an evaluation order. If one yields `.err`
and the other yields `.diverge`, either outcome is possible (`{.err, .diverge}`),
matching engines that evaluate the left or right operand first; otherwise `.err`
propagates `.err`, `.diverge` propagates `.diverge`, and two successful outcomes
are combined by `g`. -/
def both {α β γ : Type} (ox : Outcomes α) (oy : Outcomes β) (g : α → β → Outcomes γ) :
    Outcomes γ :=
  { r | ∃ rx ∈ ox, ∃ ry ∈ oy,
      match rx, ry with
      | .ok a, .ok b => r ∈ g a b
      | .err, .diverge | .diverge, .err => r = .err ∨ r = .diverge
      | .err, _ | _, .err => r = .err
      | .diverge, _ | _, .diverge => r = .diverge }

end Outcomes

/-- A model for evaluation: a finite database, a statement environment, and
interpretations of uninterpreted pure, terminating scalar (`OpaqueOp`) and
relational (`OpaquePlan`) operators respecting their declared flags
(`SPEC.md` §6.1). -/
structure Model (D : Dialect) where
  db : DB D
  env : D.Env
  interpOp : ∀ {ts : Schema D} {t : D.Ty},
      OpaqueOp D ts t → Row D ts → Outcomes (Option (D.Val t)) :=
    fun _ _ => Outcomes.pure none
  interpPlan : ∀ {ins : List (Schema D)} {out : Schema D},
      OpaquePlan D ins out → HList (Bag D) ins → Outcomes (Bag D out) :=
    fun _ _ => Outcomes.pure 0
  interpOp_nonempty : ∀ {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) (xs : Row D ts),
      (interpOp op xs).Nonempty := by
    intro _ _ _ _; exact ⟨.ok none, rfl⟩
  interpOp_errorFree : ∀ {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) (xs : Row D ts),
      op.errorFree = true → .err ∉ interpOp op xs := by
    intro _ _ _ _ _ h; cases h
  interpOp_terminates : ∀ {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) (xs : Row D ts),
      .diverge ∉ interpOp op xs := by
    intro _ _ _ _ h; cases h
  interpOp_strict : ∀ {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) (xs : Row D ts),
      op.strict = true → Row.hasNull xs = true → interpOp op xs = Outcomes.pure none := by
    intro _ _ _ _ _ _; rfl
  interpOp_deterministic : ∀ {ts : Schema D} {t : D.Ty} (op : OpaqueOp D ts t) (xs : Row D ts),
      op.deterministic = true → ∃ r, interpOp op xs = {r} := by
    intro _ _ _ _ _; exact ⟨.ok none, rfl⟩
  interpPlan_nonempty : ∀ {ins : List (Schema D)} {out : Schema D}
      (op : OpaquePlan D ins out) (bs : HList (Bag D) ins),
      (interpPlan op bs).Nonempty := by
    intro _ _ _ _; exact ⟨.ok 0, rfl⟩
  interpPlan_errorFree : ∀ {ins : List (Schema D)} {out : Schema D}
      (op : OpaquePlan D ins out) (bs : HList (Bag D) ins),
      op.errorFree = true → .err ∉ interpPlan op bs := by
    intro _ _ _ _ _ h; cases h
  interpPlan_terminates : ∀ {ins : List (Schema D)} {out : Schema D}
      (op : OpaquePlan D ins out) (bs : HList (Bag D) ins),
      .diverge ∉ interpPlan op bs := by
    intro _ _ _ _ h; cases h
  interpPlan_deterministic : ∀ {ins : List (Schema D)} {out : Schema D}
      (op : OpaquePlan D ins out) (bs : HList (Bag D) ins),
      op.deterministic = true → ∃ r, interpPlan op bs = {r} := by
    intro _ _ _ _ _; exact ⟨.ok 0, rfl⟩

/-- `out` is a valid `DISTINCT` representative of bag `b` (`SPEC.md` §5.1, §6.4):
every row of `out` comes from `b`, no two rows of `out` share a grouping key,
and every grouping key present in `b` is represented in `out`. -/
def IsDistinctRep {s : Schema D} (b out : Bag D s) : Prop :=
  (∀ r ∈ out, r ∈ b) ∧
  (out.map Row.key).Nodup ∧
  (∀ r ∈ b, Row.key r ∈ out.map Row.key)

/-- All valid outcomes of `DISTINCT` on a bag `b`: one member of each key class
of `b`. -/
def distinctOutcomes {s : Schema D} (b : Bag D s) : Outcomes (Bag D s) :=
  { r | ∃ out, IsDistinctRep b out ∧ r = .ok out }

/-- `out` is a valid `INTERSECT` (`all = false`) or `INTERSECT ALL` (`all = true`)
result of bags `bl` and `br` (`SPEC.md` §5.1, §6.4): `out` is a sub-bag of
`bl + br`, and each grouping key `k` appears `min m n` times (`all = true`) or
once when both bags contain `k` (`all = false`). -/
def IsIntersectRep {s : Schema D} (all : Bool) (bl br out : Bag D s) : Prop :=
  out ≤ bl + br ∧
  ∀ k : RowKey D s,
    (out.map Row.key).count k =
      let m := (bl.map Row.key).count k
      let n := (br.map Row.key).count k
      if all then min m n else if m > 0 ∧ n > 0 then 1 else 0

/-- `out` is a valid `EXCEPT` (`all = false`) or `EXCEPT ALL` (`all = true`)
result of bags `bl` and `br` (`SPEC.md` §5.1, §6.4): `out` is a sub-bag of `bl`,
and each grouping key `k` appears `m - n` times (`all = true`) or once when `bl`
contains `k` and `br` does not (`all = false`). -/
def IsExceptRep {s : Schema D} (all : Bool) (bl br out : Bag D s) : Prop :=
  out ≤ bl ∧
  ∀ k : RowKey D s,
    (out.map Row.key).count k =
      let m := (bl.map Row.key).count k
      let n := (br.map Row.key).count k
      if all then m - n else if m > 0 ∧ n = 0 then 1 else 0

/-- All valid outcomes of `INTERSECT [ALL]` on bags `bl` and `br`. -/
def intersectOutcomes {s : Schema D} (all : Bool) (bl br : Bag D s) : Outcomes (Bag D s) :=
  { r | ∃ out, IsIntersectRep all bl br out ∧ r = .ok out }

/-- All valid outcomes of `EXCEPT [ALL]` on bags `bl` and `br`. -/
def exceptOutcomes {s : Schema D} (all : Bool) (bl br : Bag D s) : Outcomes (Bag D s) :=
  { r | ∃ out, IsExceptRep all bl br out ∧ r = .ok out }

/-- Evaluate `f` on every element of a list, collecting the outputs or failing if
any element fails. -/
def evalListMap {α β : Type} : List α → (α → Outcomes β) → Outcomes (List β)
  | [], _ => Outcomes.pure []
  | x :: xs, f => Outcomes.both (f x) (evalListMap xs f) fun y ys => Outcomes.pure (y :: ys)

/-- Lift per-row evaluation `f` to a bag `b`: evaluate `f` on every element of
any list representation of `b` and read the resulting list back as a bag.
(The outcome set is independent of the chosen list order.) -/
def evalBagMap {α β : Type} (b : Multiset α) (f : α → Outcomes β) : Outcomes (Multiset β) :=
  { r | ∃ xs : List α, (xs : Multiset α) = b ∧
      r ∈ (evalListMap xs f).map Multiset.ofList }

/-- Evaluate a three-valued predicate `p` on every element of a list, keeping
elements where `p` evaluates to `some true` and failing if any element fails. -/
def evalListFilter {α : Type} : List α → (α → Outcomes (Option Bool)) → Outcomes (List α)
  | [], _ => Outcomes.pure []
  | x :: xs, p =>
    Outcomes.both (p x) (evalListFilter xs p) fun v ys =>
      Outcomes.pure (if v = some true then x :: ys else ys)

/-- Lift per-row three-valued filtering `p` to a bag `b`: evaluate `p` on every
element of any list representation of `b`, keeping elements where `p` is
`some true` and failing if any element fails. (The outcome set is independent
of the chosen list order.) -/
def evalBagFilter {α : Type} (b : Multiset α) (p : α → Outcomes (Option Bool)) :
    Outcomes (Multiset α) :=
  { r | ∃ xs : List α, (xs : Multiset α) = b ∧
      r ∈ (evalListFilter xs p).map Multiset.ofList }

/-- Evaluate the join predicate `p` on every `(x, y)` pair of `ls × rs` into a
Boolean match matrix (one row per element of `ls`, one entry per element of
`rs`), failing if any pair fails. -/
def evalPairMatrix {α β : Type} (ls : List α) (rs : List β)
    (p : α → β → Outcomes (Option Bool)) : Outcomes (List (List Bool)) :=
  evalListMap ls fun x => evalListMap rs fun y => (p x y).map (· == some true)

/-- Evaluate a `LEFT` (`includeRight = false`) or `FULL` (`includeRight = true`)
outer join over bags `bl` and `br` (`SPEC.md` §6.3, §6.4): evaluate `p` on every
pair of `bl × br`, failing if any pair fails, and assemble matched pairs together
with `NULL`-padded unmatched rows. (The outcome set is independent of the chosen
list presentations `ls` and `rs`.) -/
def evalOuterJoin {a b : Schema D} (includeRight : Bool) (bl : Bag D a) (br : Bag D b)
    (p : Row D a → Row D b → Outcomes (Option Bool)) : Outcomes (Bag D (a ++ b)) :=
  { r | ∃ (ls : List (Row D a)) (rs : List (Row D b)),
      (ls : Bag D a) = bl ∧ (rs : Bag D b) = br ∧
      r ∈ (evalPairMatrix ls rs p).map fun grid =>
        (outerJoinRows includeRight ls rs grid : Bag D (a ++ b)) }

/-- All valid outcomes of ordering bag `b` consistently with `keys`, dropping
`offset` rows, and keeping at most `fetch` rows (`SPEC.md` §6.4). -/
def limitOutcomes {s : Schema D} (keys : List (SortKey s)) (fetch : Option Nat)
    (offset : Nat) (b : Bag D s) : Outcomes (Bag D s) :=
  { r | ∃ xs : List (Row D s),
      (xs : Bag D s) = b ∧
      xs.Pairwise (fun x y => cmpRows keys x y ≠ .gt) ∧
      r = .ok (sliceRows offset fetch xs : Bag D s) }

/-- Filter a bag by an aggregate call's optional Boolean filter column. -/
def aggFilterBag {s : Schema D} (f : Option (Col s D.boolTy)) (b : Bag D s) : Bag D s :=
  match f with
  | none => b
  | some c => b.filter fun r => truthOf (r.get c) == some true

/-- Valid argument-row lists for one aggregate call on a filtered group bag `fg`:
* when `c.distinct = false`: the projections of any ordering of `fg` consistent with `c.order`;
* when `c.distinct = true`: the projections of any list `l` sorted by `c.order` whose rows come
  from `fg` and whose projected bag is a `DISTINCT` representative of `fg.map (·.select c.argCols)`. -/
def aggArgLists {s : Schema D} {r : D.Ty} (c : AggCall D s r) (fg : Bag D s) :
    Set (List (Row D c.args)) :=
  if c.distinct then
    { xs | ∃ l : List (Row D s),
        (∀ row ∈ l, row ∈ fg) ∧
        l.Pairwise (fun x y => cmpRows c.order x y ≠ .gt) ∧
        IsDistinctRep (fg.map (·.select c.argCols)) (l.map (·.select c.argCols) : Bag D c.args) ∧
        xs = l.map (·.select c.argCols) }
  else
    { xs | ∃ l : List (Row D s),
        (l : Bag D s) = fg ∧
        l.Pairwise (fun x y => cmpRows c.order x y ≠ .gt) ∧
        xs = l.map (·.select c.argCols) }

/-- Evaluate one aggregate call on a group bag `grp`. -/
def evalAggCall (env : D.Env) {s : Schema D} {r : D.Ty}
    (c : AggCall D s r) (grp : Bag D s) : Outcomes (Option (D.Val r)) :=
  { o | ∃ xs ∈ aggArgLists c (aggFilterBag c.filter grp), o = Outcome.ofExcept (D.evalAgg env c.op xs) }

/-- Evaluate a list of aggregate calls on a group bag `grp`, evaluating every call
symmetrically (`SPEC.md` §6.3). -/
def evalAggCalls (env : D.Env) {s : Schema D} :
    {as : Schema D} → AggCalls D s as → Bag D s → Outcomes (Row D as)
  | _, .nil, _ => Outcomes.pure .nil
  | _, .cons c cs, grp =>
    Outcomes.both (evalAggCall env c grp) (evalAggCalls env cs grp) fun v vs =>
      Outcomes.pure (.cons v vs)

/-- Evaluate `GROUP BY cols` with aggregate calls `aggs` on an input bag `b`:
choose one key-class representative `kv` per non-empty group class of `b.map (·.select cols)`,
evaluate `aggs` on all rows of `b` in that key class, and prepend `kv`. -/
def evalGroupKeys (env : D.Env) {s ks as : Schema D}
    (cols : Cols s ks) (aggs : AggCalls D s as) (b : Bag D s) :
    Outcomes (Bag D (ks ++ as)) :=
  Outcomes.bind (distinctOutcomes (b.map (·.select cols))) fun reps =>
    evalBagMap reps fun kv =>
      let grp := b.filter fun r => Row.key (r.select cols) == Row.key kv
      Outcomes.map (Row.append kv) (evalAggCalls env aggs grp)

/-- All outcomes of evaluating one window call `call` on a single partition
`part` of indexed rows: pick any ordering `sorted` of `part` consistent with
`call.orderBy` and run `evalWinPartition`. -/
def evalWinPart (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (part : List (Nat × Row D s)) :
    Outcomes (List (Nat × Option (D.Val ret))) :=
  { o | ∃ sorted : List (Nat × Row D s),
      (sorted : Multiset (Nat × Row D s)) = (part : Multiset (Nat × Row D s)) ∧
      sorted.Pairwise (fun a b => cmpRows call.orderBy a.2 b.2 ≠ .gt) ∧
      o = Outcome.ofExcept (evalWinPartition env call sorted) }

/-- Evaluate one window call over an indexed list of rows: partition by
`call.partitionBy`, evaluate every partition symmetrically (`evalListMap`),
and re-attach the computed values to `indexed`. -/
def evalWinCall (env : D.Env) {s : Schema D} {ret : D.Ty}
    (call : WinCall D s ret) (indexed : List (Nat × Row D s)) :
    Outcomes (List (Option (D.Val ret))) :=
  let pkeys := (indexed.map fun (_, r) => Row.key (r.select call.partitionBy)).eraseDups
  (evalListMap pkeys fun k =>
    let part := indexed.filter fun (_, r) => Row.key (r.select call.partitionBy) == k
    evalWinPart env call part).map fun parts => attachWinCol indexed parts.flatten

/-- Evaluate a list of window calls over an indexed list of rows, evaluating
every call symmetrically (`SPEC.md` §6.3). -/
def evalWinCalls (env : D.Env) {s : Schema D} (indexed : List (Nat × Row D s)) :
    {ws : Schema D} → WinCalls D s ws → Outcomes (List (Row D ws))
  | _, .nil => Outcomes.pure (indexed.map fun _ => .nil)
  | _, .cons c cs =>
    Outcomes.both (evalWinCall env c indexed) (evalWinCalls env indexed cs) fun col rest =>
      Outcomes.pure (List.zipWith HList.cons col rest)

/-- All outcomes of a scalar subquery in mode `m` whose plan returned the bag `b`
(`SPEC.md` §6.4): `ScalarMode.ofRows` on every list presentation of `b`. So no row
gives `NULL`, one row its value, and more rows an error (`errorOnMany`) or the
value of any of them (`anyRow`). -/
def scalarOutcomes {t : D.Ty} (m : ScalarMode) (b : Bag D [t]) : Outcomes (Option (D.Val t)) :=
  { r | ∃ xs : List (Row D [t]), (xs : Bag D [t]) = b ∧ r = Outcome.ofExcept (m.ofRows xs) }

/-- All outcomes of `quant k` over the bag `b` of a subquery's rows, with `p` the
predicate on one row (`SPEC.md` §6.3, §6.4): evaluate `p` on every row of any list
presentation of `b`, failing if any evaluation fails, and combine the truth values
with `Quant.truth` (Kleene `OR` for `any`, Kleene `AND` for `all`). -/
def evalQuant {α : Type} (k : Quant) (b : Multiset α) (p : α → Outcomes (Option Bool)) :
    Outcomes (Option Bool) :=
  { r | ∃ xs : List α, (xs : Multiset α) = b ∧ r ∈ (evalListMap xs p).map k.truth }

/-- All outcomes of `f` on every list presentation of the bag `b`: a computation
that reads a bag through a list (a relation variable's rows, a join's right rows)
may have any of them. -/
def overLists {α β : Type} (b : Multiset α) (f : List α → Outcomes β) : Outcomes β :=
  { r | ∃ xs : List α, (xs : Multiset α) = b ∧ r ∈ f xs }

/-- Evaluate a join of kind `k` one left row at a time (`SPEC.md` §6.3, §6.4, §12
"Per-left-row join semantics"). For each row `x` of `bl`: evaluate the right side
`right x` to a bag, evaluate the condition `p x y` on every row `y` of it (failing
if any evaluation fails), and hand `x` with the right rows and their truth values
to `DepKind.joinRows`, which returns `x`'s output rows or fails. The outcome is the
sum of every left row's output; it fails if any left row's does.

A `join` passes the bag of its right input, evaluated once, for every `x`; a
`depJoin` evaluates its right side under `x`, so separately for each left row and
not at all when `bl` is empty. -/
def evalPerLeftRow {a b : Schema D} (k : DepKind) (bl : Bag D a)
    (right : Row D a → Outcomes (Bag D b)) (p : Row D a → Row D b → Outcomes (Option Bool)) :
    Outcomes (Bag D (k.toJoin.out D a b)) :=
  (evalBagMap bl fun x =>
    (right x).bind fun br =>
      overLists br fun ys =>
        (evalListMap ys fun y => (p x y).map ((y, ·))).bind fun ms =>
          Outcomes.ofExcept ((k.joinRows x ms).map Multiset.ofList)).map Multiset.join

/-- Bounded recursive CTE iteration: `evalRecSteps all step n acc work` returns
all outcomes of iterating `step` on the working table `work` for at most `n`
additional steps (halting with `acc` when `work = 0`). -/
def evalRecSteps (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) :
    Nat → Bag D s → Bag D s → Outcomes (Bag D s)
  | 0, acc, work => if work = 0 then Outcomes.pure acc else ∅
  | n + 1, acc, work =>
    if work = 0 then Outcomes.pure acc
    else (step work).bind fun next =>
      if all then evalRecSteps all step n (acc + next) next
      else (exceptOutcomes false next acc).bind fun fresh =>
        evalRecSteps all step n (acc + fresh) fresh

/-- `Diverges all step acc₀ work₀` holds when there is an infinite non-empty
working-table trace starting from `(acc₀, work₀)`. -/
def Diverges (all : Bool) {s : Schema D}
    (step : Bag D s → Outcomes (Bag D s)) (acc₀ work₀ : Bag D s) : Prop :=
  ∃ (acc work : Nat → Bag D s),
    acc 0 = acc₀ ∧ work 0 = work₀ ∧
    ∀ n, work n ≠ 0 ∧ ∃ next, .ok next ∈ step (work n) ∧
      if all then acc (n + 1) = acc n + next ∧ work (n + 1) = next
      else ∃ fresh, IsExceptRep false next (acc n) fresh ∧
        acc (n + 1) = acc n + fresh ∧ work (n + 1) = fresh

/-- Semantics of the recursive fixed-point table of a `WITH RECURSIVE` CTE:
terminating outcomes from `evalRecSteps`, plus `.diverge` if a diverging
trace exists. -/
def evalRec (all : Bool) {s : Schema D}
    (base : Outcomes (Bag D s)) (step : Bag D s → Outcomes (Bag D s)) :
    Outcomes (Bag D s) :=
  base.bind fun b₀ =>
    (if all then Outcomes.pure b₀ else distinctOutcomes b₀).bind fun r₀ =>
      { r | ∃ n : Nat, r ∈ evalRecSteps all step n r₀ r₀ } ∪
      { r | r = .diverge ∧ Diverges all step r₀ r₀ }

mutual

/-- Evaluate a scalar expression under a model and valuation (`SPEC.md` §6.1, §6.3). -/
def evalE (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {t : D.Ty} → Expr D Γ t → Outcomes (Option (D.Val t))
  | _, .var v => Outcomes.pure (ρ.lookup v)
  | _, .lit c => Outcomes.pure c
  | _, .call f es =>
    (evalEs M ρ es).bind fun xs => Outcomes.ofExcept (D.evalOp M.env f xs)
  | _, .and a b =>
    Outcomes.both (evalE M ρ a) (evalE M ρ b) fun x y =>
      Outcomes.pure (ofTruth (kleeneAnd (truthOf x) (truthOf y)))
  | _, .or a b =>
    Outcomes.both (evalE M ρ a) (evalE M ρ b) fun x y =>
      Outcomes.pure (ofTruth (kleeneOr (truthOf x) (truthOf y)))
  | _, .not a =>
    (evalE M ρ a).bind fun x => Outcomes.pure (ofTruth ((truthOf x).map (!·)))
  | _, .ite c a b =>
    (evalE M ρ c).bind fun x =>
      if truthOf x = some true then evalE M ρ a else evalE M ρ b
  | _, .coalesce a b =>
    (evalE M ρ a).bind fun x =>
      match x with
      | some v => Outcomes.pure (some v)
      | none => evalE M ρ b
  | _, .isNull a =>
    (evalE M ρ a).bind fun x => Outcomes.pure (some (D.ofBool x.isNone))
  | _, .eq (t := t) a b =>
    Outcomes.both (evalE M ρ a) (evalE M ρ b) fun x y =>
      match x, y with
      | some x, some y => Outcomes.ofExcept ((D.evalEq t x y).map ofTruth)
      | _, _ => Outcomes.pure none
  | _, .notDistinct (t := t) a b =>
    Outcomes.both (evalE M ρ a) (evalE M ρ b) fun x y =>
      Outcomes.pure (some (D.ofBool (Row.keyEqVal t x y)))
  | _, .scalar m q => (eval M ρ q).bind (scalarOutcomes m)
  | _, .quant k q e =>
    (eval M ρ q).bind fun b =>
      (evalQuant k b fun r => (evalE M (.row r ρ) e).map truthOf).map ofTruth
  | _, .opaqueOp op es =>
    (evalEs M ρ es).bind fun xs => M.interpOp op xs

/-- Evaluate a list of scalar expressions into a row, evaluating every expression
symmetrically (`SPEC.md` §6.3). -/
def evalEs (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ts : Schema D} → Exprs D Γ ts → Outcomes (Row D ts)
  | _, .nil => Outcomes.pure .nil
  | _, .cons e es =>
    Outcomes.both (evalE M ρ e) (evalEs M ρ es) fun x xs => Outcomes.pure (.cons x xs)

/-- Evaluate a relational plan to a set of possible bag outcomes (`SPEC.md` §6.1, §6.4). -/
def eval (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Plan D Γ s → Outcomes (Bag D s)
  | _, .scan t => Outcomes.pure (M.db.rows t : Bag D t.schema)
  | _, .values rs => evalRows M ρ rs
  | _, .filter p e =>
    (eval M ρ p).bind fun b =>
      evalBagFilter b fun r => (evalE M (.row r ρ) e).map truthOf
  | _, .project p es =>
    (eval M ρ p).bind fun b =>
      evalBagMap b fun r => evalEs M (.row r ρ) es
  | _, .distinct p =>
    (eval M ρ p).bind distinctOutcomes
  | _, .join .inner l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalBagFilter ((bl.product br).map fun xy => Row.append xy.1 xy.2) fun xy =>
        (evalE M (.row xy ρ) c).map truthOf
  | _, .join .left l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalOuterJoin false bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .full l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalOuterJoin true bl br fun x y => (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .semi l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .semi bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .anti l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .anti bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .antiNA l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .antiNA bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .mark l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .mark bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .mark2 l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .mark2 bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .join .single l r c =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      evalPerLeftRow .single bl (fun _ => Outcomes.pure br) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .depJoin k l r c =>
    (eval M ρ l).bind fun bl =>
      evalPerLeftRow k bl (fun x => eval M (.row x ρ) r) fun x y =>
        (evalE M (.row (Row.append x y) ρ) c).map truthOf
  | _, .letRel b body =>
    (eval M ρ b).bind fun bb => overLists bb fun xs => eval M (.rel xs ρ) body
  | _, .letRec all base step body =>
    (evalRec all (eval M ρ base) (fun w => overLists w fun xs => eval M (.rel xs ρ) step)).bind
      fun res => overLists res fun xs => eval M (.rel xs ρ) body
  | _, .relRef v => Outcomes.pure (ρ.lookupRel v : Bag D _)
  | _, .setOp .union all l r =>
    Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br =>
      if all then Outcomes.pure (bl + br)
      else distinctOutcomes (bl + br)
  | _, .setOp .intersect all l r =>
    Outcomes.both (eval M ρ l) (eval M ρ r) (intersectOutcomes all)
  | _, .setOp .except all l r =>
    Outcomes.both (eval M ρ l) (eval M ρ r) (exceptOutcomes all)
  | _, .limit p keys fetch offset =>
    (eval M ρ p).bind (limitOutcomes keys fetch offset)
  | _, .aggregate p .scalar aggs =>
    (eval M ρ p).bind fun b =>
      Outcomes.map (fun av => ({av} : Bag D _)) (evalAggCalls M.env aggs b)
  | _, .aggregate p (.keys cols) aggs =>
    (eval M ρ p).bind (evalGroupKeys M.env cols aggs)
  | _, .window p calls =>
    (eval M ρ p).bind fun b =>
      overLists b fun xs =>
        (evalWinCalls M.env (enumRows xs) calls).map fun wrows =>
          (List.zipWith Row.append xs wrows : Bag D _)
  | _, .opaquePlan op ps =>
    (evalPlans M ρ ps).bind fun bs => M.interpPlan op bs

/-- Evaluate a list of relational plans into a heterogeneous list of bags,
evaluating every plan symmetrically (`SPEC.md` §6.3). -/
def evalPlans (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {ss : List (Schema D)} → Plans D Γ ss → Outcomes (HList (Bag D) ss)
  | _, .nil => Outcomes.pure .nil
  | _, .cons p ps =>
    Outcomes.both (eval M ρ p) (evalPlans M ρ ps) fun b bs => Outcomes.pure (.cons b bs)

/-- Evaluate the rows of a `values` plan into a bag, evaluating every row
symmetrically. -/
def evalRows (M : Model D) {Γ : Ctx D} (ρ : Valuation D Γ) :
    {s : Schema D} → Rows D Γ s → Outcomes (Bag D s)
  | _, .nil => Outcomes.pure 0
  | _, .cons es rs =>
    Outcomes.both (evalEs M ρ es) (evalRows M ρ rs) fun r b => Outcomes.pure (r ::ₘ b)

end

/-- Evaluate a top-level query under statement parameter arguments `args`
(`SPEC.md` §4.1, §6.1, §6.4): evaluate the underlying plan in the outermost
parameter row frame `.row args .nil`, take any ordering of its output bag
consistent with `q.order`, apply `offset` and `fetch`, and select the output
columns `q.output`. -/
def evalQ (M : Model D) {params out : Schema D} (q : Query D params out)
    (args : Row D params) : Outcomes (List (Row D out)) :=
  (eval M (.row args .nil) q.plan).bind fun b =>
    { r | ∃ xs : List (Row D q.full),
        (xs : Bag D q.full) = b ∧
        xs.Pairwise (fun x y => cmpRows q.order x y ≠ .gt) ∧
        r = .ok ((sliceRows q.offset q.fetch xs).map fun row => row.select q.output) }

/-! ## Integrity constraints -/

/-- Whether model `M` satisfies a single integrity constraint (`SPEC.md` §4.2, §6.1):
* `notNull t col`: column `col` of table `t` is never `NULL`.
* `unique t cols nullsNotDistinct`: if `nullsNotDistinct`, no two rows of `t` share
  the same projected grouping keys on `cols`; otherwise (`NULLS DISTINCT`), no two
  rows whose `cols` are all non-`NULL` share those projected keys.
* `primaryKey t cols`: every column in `cols` is non-`NULL` on every row of `t`,
  and no two rows of `t` share the same projected grouping keys on `cols`.
* `foreignKey child parent childCols parentCols`: every row of `child` whose
  `childCols` are all non-`NULL` (`MATCH SIMPLE`) has a row in `parent` with the
  same projected grouping keys on `parentCols`. -/
def Constraint.Holds (M : Model D) : Constraint D → Prop
  | .notNull t col =>
    ∀ r ∈ (M.db.rows t : Bag D t.schema), r.get col ≠ none
  | .unique t cols nullsNotDistinct =>
    if nullsNotDistinct then
      (((M.db.rows t : Bag D t.schema).map fun r => Row.key (r.select cols))).Nodup
    else
      ((((M.db.rows t : Bag D t.schema).filter fun r => Row.allNotNull (r.select cols)).map
        fun r => Row.key (r.select cols))).Nodup
  | .primaryKey t cols =>
    (∀ r ∈ (M.db.rows t : Bag D t.schema), Row.allNotNull (r.select cols) = true) ∧
    (((M.db.rows t : Bag D t.schema).map fun r => Row.key (r.select cols))).Nodup
  | .foreignKey child parent childCols parentCols =>
    ∀ r ∈ (M.db.rows child : Bag D child.schema),
      Row.allNotNull (r.select childCols) = true →
      ∃ p ∈ (M.db.rows parent : Bag D parent.schema),
        Row.key (r.select childCols) = Row.key (p.select parentCols)

/-- Whether model `M` satisfies every constraint in `C` (`SPEC.md` §6.1). -/
def Satisfies (M : Model D) (C : List (Constraint D)) : Prop :=
  ∀ c ∈ C, c.Holds M

/-- Notation `M ⊨ C` for `Satisfies M C`. -/
infix:50 " ⊨ " => Satisfies

/-! ## Semantic relations -/

/-- The outcome-set relation corresponding to a guarantee `g`, where `o₁` is the
original outcome set and `o₂` is the rewritten outcome set (`SPEC.md` §6.5). -/
def Outcomes.Rel {α : Type} : Guarantee → Outcomes α → Outcomes α → Prop
  | .equiv, o₁, o₂ => o₂ = o₁
  | .refines, o₁, o₂ => o₂ ⊆ o₁
  | .refinesRemoveErr, o₁, o₂ => .err ∉ o₁ → o₂ ⊆ o₁

/-- Plan `q` satisfies guarantee `g` with respect to original plan `p` under
constraints `C`: for every model `M ⊨ C` and valuation `ρ`, `eval M ρ q` is
related to `eval M ρ p` by `Outcomes.Rel g` (`SPEC.md` §6.5). -/
def Rel (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p q : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), Outcomes.Rel g (eval M ρ p) (eval M ρ q)

/-- Plan equivalence (`O₂ = O₁`) under constraints `C` (`SPEC.md` §6.5). -/
abbrev Equiv (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} (p q : Plan D Γ s) : Prop :=
  Rel .equiv C p q

/-- Choice refinement (`O₂ ⊆ O₁`) under constraints `C` (`SPEC.md` §6.5). -/
abbrev Refines (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} (p q : Plan D Γ s) : Prop :=
  Rel .refines C p q

/-- Error-removing refinement (`.err ∉ O₁ → O₂ ⊆ O₁`) under constraints `C`
(`SPEC.md` §6.5). -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p q : Plan D Γ s) : Prop :=
  Rel .refinesRemoveErr C p q

namespace Expr

/-- Scalar expression `e₂` satisfies guarantee `g` with respect to `e₁` under
constraints `C`. -/
def Rel (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e₁ e₂ : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), Outcomes.Rel g (evalE M ρ e₁) (evalE M ρ e₂)

/-- Scalar expression equivalence (`O₂ = O₁`) under constraints `C`. -/
abbrev Equiv (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty} (e₁ e₂ : Expr D Γ t) : Prop :=
  Rel .equiv C e₁ e₂

/-- Scalar expression choice refinement (`O₂ ⊆ O₁`) under constraints `C`. -/
abbrev Refines (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty} (e₁ e₂ : Expr D Γ t) : Prop :=
  Rel .refines C e₁ e₂

/-- Scalar expression error-removing refinement under constraints `C`. -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e₁ e₂ : Expr D Γ t) : Prop :=
  Rel .refinesRemoveErr C e₁ e₂

end Expr

namespace Exprs

/-- Expression list `es₂` satisfies guarantee `g` with respect to `es₁` under
constraints `C`. -/
def Rel (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es₁ es₂ : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), Outcomes.Rel g (evalEs M ρ es₁) (evalEs M ρ es₂)

/-- Expression list equivalence (`O₂ = O₁`) under constraints `C`. -/
abbrev Equiv (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es₁ es₂ : Exprs D Γ ts) : Prop :=
  Rel .equiv C es₁ es₂

/-- Expression list choice refinement (`O₂ ⊆ O₁`) under constraints `C`. -/
abbrev Refines (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es₁ es₂ : Exprs D Γ ts) : Prop :=
  Rel .refines C es₁ es₂

/-- Expression list error-removing refinement under constraints `C`. -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es₁ es₂ : Exprs D Γ ts) : Prop :=
  Rel .refinesRemoveErr C es₁ es₂

end Exprs

namespace Rows

/-- `VALUES` row list `rs₂` satisfies guarantee `g` with respect to `rs₁` under
constraints `C`. -/
def Rel (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs₁ rs₂ : Rows D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ),
    Outcomes.Rel g (evalRows M ρ rs₁) (evalRows M ρ rs₂)

/-- `VALUES` row list equivalence (`O₂ = O₁`) under constraints `C`. -/
abbrev Equiv (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs₁ rs₂ : Rows D Γ s) : Prop :=
  Rel .equiv C rs₁ rs₂

/-- `VALUES` row list choice refinement (`O₂ ⊆ O₁`) under constraints `C`. -/
abbrev Refines (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs₁ rs₂ : Rows D Γ s) : Prop :=
  Rel .refines C rs₁ rs₂

/-- `VALUES` row list error-removing refinement under constraints `C`. -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (rs₁ rs₂ : Rows D Γ s) : Prop :=
  Rel .refinesRemoveErr C rs₁ rs₂

end Rows

namespace Plans

/-- Plan list `ps₂` satisfies guarantee `g` with respect to `ps₁` under
constraints `C`. -/
def Rel (g : Guarantee) (C : List (Constraint D)) {Γ : Ctx D} {ss : List (Schema D)}
    (ps₁ ps₂ : Plans D Γ ss) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ),
    Outcomes.Rel g (evalPlans M ρ ps₁) (evalPlans M ρ ps₂)

/-- Plan list equivalence (`O₂ = O₁`) under constraints `C`. -/
abbrev Equiv (C : List (Constraint D)) {Γ : Ctx D} {ss : List (Schema D)}
    (ps₁ ps₂ : Plans D Γ ss) : Prop :=
  Rel .equiv C ps₁ ps₂

/-- Plan list choice refinement (`O₂ ⊆ O₁`) under constraints `C`. -/
abbrev Refines (C : List (Constraint D)) {Γ : Ctx D} {ss : List (Schema D)}
    (ps₁ ps₂ : Plans D Γ ss) : Prop :=
  Rel .refines C ps₁ ps₂

/-- Plan list error-removing refinement under constraints `C`. -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {Γ : Ctx D} {ss : List (Schema D)}
    (ps₁ ps₂ : Plans D Γ ss) : Prop :=
  Rel .refinesRemoveErr C ps₁ ps₂

end Plans

namespace Query

/-- Top-level query `q₂` satisfies guarantee `g` with respect to `q₁` under
constraints `C`, for every model `M ⊨ C` and every parameter row `args`. -/
def Rel (g : Guarantee) (C : List (Constraint D)) {params out : Schema D}
    (q₁ q₂ : Query D params out) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (args : Row D params),
    Outcomes.Rel g (evalQ M q₁ args) (evalQ M q₂ args)

/-- Top-level query equivalence (`O₂ = O₁`) under constraints `C`. -/
abbrev Equiv (C : List (Constraint D)) {params out : Schema D}
    (q₁ q₂ : Query D params out) : Prop :=
  Rel .equiv C q₁ q₂

/-- Top-level query choice refinement (`O₂ ⊆ O₁`) under constraints `C`. -/
abbrev Refines (C : List (Constraint D)) {params out : Schema D}
    (q₁ q₂ : Query D params out) : Prop :=
  Rel .refines C q₁ q₂

/-- Top-level query error-removing refinement under constraints `C`. -/
abbrev RefinesRemoveErr (C : List (Constraint D)) {params out : Schema D}
    (q₁ q₂ : Query D params out) : Prop :=
  Rel .refinesRemoveErr C q₁ q₂

end Query

end Sqlemma
