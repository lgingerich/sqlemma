import Lean.Data.Json
import Runner.Bound
import Sqlemma.Core.Exec
import Sqlemma.Core.Guarantee
import Sqlemma.Rewrite.Rule

/-!
# Rule falsification: probes and the checker

The checker of `SPEC.md` §9.4: for a query's plan, at every node, compare what a
probe makes of the node with the node itself, by evaluating both with `exec`, and
check the guarantee the probe claims. It runs on every query of the conformance
corpus (`conformance falsify`) with the registry of
`Runner/Falsify/Registry.lean`, and on the hand-written cases of
`Tests/Falsify.lean`, so a false candidate rule is found before anyone tries to
prove it, and a rule already proved keeps being checked against `exec`.

This is untrusted test tooling, like the rest of `Runner/`. It uses the library's
own `Guarantee` (`Sqlemma/Core/Guarantee.lean`), and `Tests/RegistrySound.lean`
proves that every probe in `Runner/Falsify/Registry.lean` satisfies the guarantee
it returns.

**Local comparison.** Each comparison is made at the node where the probe fires,
not through the query root, so a parent operator (a filter that rejects the rows
that differ, a projection that drops the column) cannot mask a difference. In M1
every node of a closed query lives in context `[]`, so each node is a closed plan
that evaluates on its own under the empty valuation.

**Ceiling.** `exec` resolves implementation-defined choice deterministically, so
for `refines` and `equiv` the checker demands equal bags, where the relations
only demand one outcome set inside, or equal to, the other. That is exact when
every plan has one outcome, which holds for a dialect whose `gkey` is injective
(`Postgres` in M1). With a non-injective `gkey`, `distinct` and the `DISTINCT`
set operations may legally pick different representatives on the two sides, and
the checker can report a violation that is not one. The upgrade path is the
verified result checker of `SPEC.md` §10, which decides membership of a result in
`eval`'s outcome set.

**Bag equality** compares the rendered rows: each row is rendered as JSON, the
encodings are sorted, and the sorted lists are compared, in `O(n log n)`. This is
row identity whenever the front end's rendering is injective, as `Postgres`'s is.
-/

namespace Sqlemma.Runner

open Lean (Json)

variable {D : Dialect}

/-- A candidate rule or law to falsify.

At each node `p` of a query's plan, `rewrites p` are `(rewritten, guarantee)`
pairs to compare with `p` itself, and `pairs p` are `(original, rewritten,
guarantee)` triples of other plans to compare. A rule at the corpus's own nodes
fills `rewrites` (`Probe.ofRule`), so the node is evaluated once however many
rules fire there. Everything else fills `pairs`: a rule run on left-hand sides
built from the node (`Probe.ofRuleOn`), and a law with no rule (`Probe.ofLaw`),
such as the ternary partition, which at `filter p e` compares the `UNION ALL` of
`p`'s rows where `e` is true, false and `NULL` with `p`. A pair may have another
schema than the node: an outer projection built over a `project` node, for the
projection fusion and pruning rules, selects other columns.

`guarantees` lists the guarantees this probe pre-seeds in the report's tally
array (with zero counts when it never fires); any other guarantee emitted at
runtime is still checked and tallied. -/
structure Probe (D : Dialect) where
  name : String
  guarantees : List Guarantee
  rewrites : {s : Schema D} → Plan D [] s → List (Plan D [] s × Guarantee) := fun _ => []
  pairs : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u × Guarantee) := fun _ => []

/-- Plans built from a node, of any schema: the left-hand sides a rule is run on
when the corpus rarely contains them (`Runner/Falsify/Inputs.lean`). -/
abbrev LhsBuilder (D : Dialect) := {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u)

/-- Predicates built from a predicate: the left-hand sides an expression rule is
run on, instantiated at every `filter` and `join` (`atPredicates`). -/
abbrev PredicateBuilder (D : Dialect) :=
  {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy)

/-- The probe of a plan rule at the corpus's own nodes: at a node `p` where
`r p = some (q, g)`, compare `p` with `q` at guarantee `g`. -/
def Probe.ofRule (name : String) (guarantees : List Guarantee) (r : Rule D) : Probe D where
  name := name
  guarantees := guarantees
  rewrites p := (r p).toList

/-- The probe of a plan rule on left-hand sides built from each node: every plan
`lhs p` builds from a node `p` is compared with what `r` makes of it, at the
guarantee `r` returns, where `r` fires. The rule itself, not a restatement of
its law, is checked on the corpus's data, preconditions included. -/
def Probe.ofRuleOn (name : String) (guarantees : List Guarantee) (r : Rule D) (lhs : LhsBuilder D) :
    Probe D where
  name := name
  guarantees := guarantees
  pairs p := (lhs p).filterMap fun ⟨_, q⟩ => (r q).map fun (q', g) => ⟨_, q, q', g⟩

/-- The probe of a law with no rule (`SPEC.md` §8.1): `pairs p` are the law's
(original, rewritten) instances built from a node `p`, checked at guarantee `g`. -/
def Probe.ofLaw (name : String) (g : Guarantee)
    (pairs : {s : Schema D} → Plan D [] s → List (Σ u, Plan D [] u × Plan D [] u)) : Probe D where
  name := name
  guarantees := [g]
  pairs p := (pairs p).map fun ⟨u, a, b⟩ => ⟨u, a, b, g⟩

/-- At a `filter` or `join` node, the node with its predicate `e` replaced by each
expression of `f e`; none at any other node. This instantiates an expression
rule's left-hand sides from the corpus's own predicates, so the rule is checked on
the corpus's data. -/
def atPredicates (f : PredicateBuilder D) : LhsBuilder D
  | _, .filter p e => (f e).map fun x => ⟨_, .filter p x⟩
  | _, .join k l r c => (f c).map fun x => ⟨_, .join k l r x⟩
  | _, _ => []

/-- The (original, rewritten) pairs of plans obtained at a `filter` or `join`
node by replacing its predicate `e` with each pair of expressions `f e`; none at
any other node. This instantiates an expression law from the corpus's own
predicates, so the law is checked on the corpus's data. -/
def predicatePairs
    (f : {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy × Expr D Γ D.boolTy)) :
    {s : Schema D} → Plan D [] s → List (Plan D [] s × Plan D [] s)
  | _, .filter p e => (f e).map fun (x, y) => (.filter p x, .filter p y)
  | _, .join k l r c => (f c).map fun (x, y) => (.join k l r x, .join k l r y)
  | _, _ => []

/-- The probe of an expression law with no rule, instantiated at every `filter`
and `join` predicate by `f` (`predicatePairs`). -/
def Probe.ofPredicateLaw (name : String) (g : Guarantee)
    (f : {Γ : Ctx D} → Expr D Γ D.boolTy → List (Expr D Γ D.boolTy × Expr D Γ D.boolTy)) :
    Probe D :=
  Probe.ofLaw name g fun p => (predicatePairs f p).map (⟨_, ·⟩)

mutual

/-- Every node of a plan, in pre-order: the plan itself first, then the nodes of
its children from left to right. A node's position in this list is its index in
the report.

It does not enter the subqueries of a node's expressions, the right side of a
`depJoin` or the body of a `letRel`. Their plans live in a context with an
enclosing row frame or relation variable, so they are not closed and cannot be
evaluated on their own under the empty valuation; such a plan is still checked
as part of the node that holds it. -/
def Plan.nodes {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → List (Σ s, Plan D Γ s)
  | _, .scan t => [⟨_, .scan t⟩]
  | _, .values rs => [⟨_, .values rs⟩]
  | _, .filter p e => ⟨_, .filter p e⟩ :: Plan.nodes p
  | _, .project p es => ⟨_, .project p es⟩ :: Plan.nodes p
  | _, .distinct p => ⟨_, .distinct p⟩ :: Plan.nodes p
  | _, .join k l r c => ⟨_, .join k l r c⟩ :: (Plan.nodes l ++ Plan.nodes r)
  | _, .setOp op all l r => ⟨_, .setOp op all l r⟩ :: (Plan.nodes l ++ Plan.nodes r)
  | _, .limit p keys fetch offset => ⟨_, .limit p keys fetch offset⟩ :: Plan.nodes p
  | _, .aggregate p grp aggs => ⟨_, .aggregate p grp aggs⟩ :: Plan.nodes p
  | _, .window p calls => ⟨_, .window p calls⟩ :: Plan.nodes p
  | _, .depJoin k l r c => ⟨_, .depJoin k l r c⟩ :: Plan.nodes l
  | _, .letRel b body => ⟨_, .letRel b body⟩ :: Plan.nodes b
  | _, .letRec all base step body => ⟨_, .letRec all base step body⟩ :: Plan.nodes base
  | _, .relRef v => [⟨_, .relRef v⟩]
  | _, .opaquePlan op ps => ⟨_, .opaquePlan op ps⟩ :: Plans.nodes ps

/-- Every node of each plan in a `Plans` list, in pre-order. -/
def Plans.nodes {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → List (Σ s, Plan D Γ s)
  | _, .nil => []
  | _, .cons p ps => Plan.nodes p ++ Plans.nodes ps

end

/-- A rendered row: its JSON encoding, which is what rows are compared by, and its
values. -/
abbrev RenderedRow := String × List Json

/-- A plan's outcome as the checker compares it: the runtime error, or the rows,
rendered and sorted by encoding, so that two bags are equal exactly when their
encodings are equal lists. -/
abbrev Outcome := Except Unit (List RenderedRow)

/-- Result of evaluating one side of a falsification pair: a rendered `Outcome`,
recursive-CTE fuel exhaustion (flagged as a violation if the original produced rows),
or an uninterpreted opaque operator (always skipped). -/
inductive EvalRes where
  | outcome (o : Outcome)
  | outOfFuel
  | opaqueOp

/-- Evaluate and render a plan outcome for falsification. -/
def EvalRes.of (render : {s : Schema D} → Row D s → List Json) {s : Schema D} :
    Except ExecErr (List (Row D s)) → EvalRes
  | .error .outOfFuel => .outOfFuel
  | .error .opaqueOp => .opaqueOp
  | .error .sql => .outcome (.error ())
  | .ok rows =>
    .outcome (.ok <|
      (rows.map fun row => let vals := render row; ((Json.arr vals.toArray).compress, vals)).mergeSort
        fun x y => decide (x.1 ≤ y.1))

/-- Whether the rewritten plan's outcome `b` is allowed by guarantee `g` given the
original's outcome `a`: both errors hold; an error removed holds for
`refinesRemoveErr` only; an error introduced never holds; two results must be
equal as bags. -/
def holds : Guarantee → Outcome → Outcome → Bool
  | _, .error _, .error _ => true
  | .refinesRemoveErr, .error _, .ok _ => true
  | .refines, .error _, .ok _ => false
  | .equiv, .error _, .ok _ => false
  | _, .ok _, .error _ => false
  | _, .ok a, .ok b => a.map (·.1) == b.map (·.1)

/-- The two sides of a bag difference of sorted rendered rows: the rows of `a`
missing from `b`, and those of `b` missing from `a`, counting multiplicity.
`fuel` bounds the walk; the caller passes the sum of the lengths, which suffices. -/
def bagDiff : Nat → List RenderedRow → List RenderedRow → List (List Json) × List (List Json)
  | 0, a, b => (a.map (·.2), b.map (·.2))
  | _ + 1, [], b => ([], b.map (·.2))
  | _ + 1, a, [] => (a.map (·.2), [])
  | n + 1, x :: xs, y :: ys =>
    if x.1 < y.1 then
      let (l, r) := bagDiff n xs (y :: ys)
      (x.2 :: l, r)
    else if y.1 < x.1 then
      let (l, r) := bagDiff n (x :: xs) ys
      (l, y.2 :: r)
    else bagDiff n xs ys

/-- The most rows a violation shows of each side. -/
def sampleRows : Nat := 5

/-- The most violations listed for one query; every violation is counted. -/
def maxViolations : Nat := 10

/-- One side of a violation as reported: the SQL runtime error, recursive-CTE
fuel exhaustion, or the row count and up to `sampleRows` rows. -/
inductive Shown where
  | error
  | outOfFuel
  | rows (count : Nat) (sample : List (List Json))

/-- An outcome as reported, showing the rows of `sample`. -/
def Shown.of (sample : List (List Json)) : Outcome → Shown
  | .error _ => .error
  | .ok rs => .rows rs.length (sample.take sampleRows)

/-- Both outcomes of a violation as reported. When both are results, each side's
sample is the rows it has and the other side lacks, counting multiplicity, so the
difference is what is shown; otherwise a result's sample is its first rows. -/
def violationOutcomes (a b : Outcome) : Shown × Shown :=
  match a, b with
  | .ok ra, .ok rb =>
    let (da, db) := bagDiff (ra.length + rb.length) ra rb
    (Shown.of da a, Shown.of db b)
  | _, _ =>
    let rows : Outcome → List (List Json)
      | .ok r => r.map (·.2)
      | .error _ => []
    (Shown.of (rows a) a, Shown.of (rows b) b)

/-- What one `(probe, guarantee)` did over one query: comparisons made,
comparisons skipped by the row limit, and comparisons that violated `relation`
(a subset of those made). -/
structure Tally where
  name : String
  relation : Guarantee
  checked : Nat
  skipped : Nat
  violated : Nat

/-- A comparison that violated its claimed guarantee, at the node of the given
pre-order index (`Plan.nodes`). -/
structure Violation where
  probe : String
  relation : Guarantee
  node : Nat
  original : Shown
  rewritten : Shown

/-- The result of falsifying one query: a tally for every `(probe, guarantee)`
pair (in the order of the probe list, with zero counts where a pair never fired),
and the first `maxViolations` violations. -/
structure Report where
  tallies : Array Tally
  violations : Array Violation

/-- Precomputed tally indices for a probe's three possible guarantees, for O(1)
updates in the inner loop of `falsify`. -/
private structure ProbeSlots where
  equiv : Option Nat := none
  refines : Option Nat := none
  refinesRemoveErr : Option Nat := none

private def ProbeSlots.get (s : ProbeSlots) : Guarantee → Option Nat
  | .equiv => s.equiv
  | .refines => s.refines
  | .refinesRemoveErr => s.refinesRemoveErr

private def ProbeSlots.set (s : ProbeSlots) (idx : Nat) : Guarantee → ProbeSlots
  | .equiv => { s with equiv := some idx }
  | .refines => { s with refines := some idx }
  | .refinesRemoveErr => { s with refinesRemoveErr := some idx }

/-- Falsify `probes` over every node of `plan`, evaluating with `exec` under
statement environment `env` and database `db`.

A comparison is skipped, and counted as skipped, when the largest intermediate row
count of either side, bounded by `Plan.rowBound` with table sizes `size`, exceeds
`maxRows`: `exec` materializes cross products, and a rewrite such as join
reassociation can enlarge an intermediate result. A node is evaluated at most
once, and only when some probe compares something with it within the limit. -/
def falsify (render : {s : Schema D} → Row D s → List Json) (env : D.Env) (db : DB D)
    (size : String → Nat) (maxRows : Nat) (probes : List (Probe D)) {s : Schema D}
    (plan : Plan D [] s) : Report := Id.run do
  let mut tallies : Array Tally := #[]
  let mut slots : Array ProbeSlots := #[]
  for pr in probes do
    let mut s : ProbeSlots := {}
    for g in pr.guarantees do
      let idx := tallies.size
      tallies := tallies.push
        { name := pr.name, relation := g, checked := 0, skipped := 0, violated := 0 }
      s := s.set idx g
    slots := slots.push s
  let mut violations : Array Violation := #[]
  for (⟨_, p⟩, node) in (Plan.nodes plan).zipIdx do
    let evalOf {s : Schema D} (q : Plan D [] s) : EvalRes :=
      EvalRes.of render (exec env db .nil q)
    let within {s : Schema D} (q : Plan D [] s) : Bool := (Plan.rowBound size [] q).2 ≤ maxRows
    let here := Thunk.mk fun _ => evalOf p
    for (pr, k) in probes.zipIdx do
      -- Each comparison: whether both sides are within the limit, its guarantee, and
      -- how to evaluate both sides. A pair's sides may have another schema than the
      -- node, so they are kept as their bounds and evaluations rather than as plans.
      let comparisons : List (Bool × Guarantee × (Unit → EvalRes) × (Unit → EvalRes)) :=
        (pr.rewrites p).map (fun (b, g) =>
          (within p && within b, g, fun (_ : Unit) => here.get, fun (_ : Unit) => evalOf b)) ++
        (pr.pairs p).map fun ⟨_, a, b, g⟩ =>
          (within a && within b, g, fun (_ : Unit) => evalOf a, fun (_ : Unit) => evalOf b)
      for (ok, g, evalA, evalB) in comparisons do
        let idx ← match (slots[k]?.getD {}).get g with
          | some i => pure i
          | none =>
            let i := tallies.size
            tallies := tallies.push
              { name := pr.name, relation := g, checked := 0, skipped := 0, violated := 0 }
            slots := slots.modify k fun s => s.set i g
            pure i
        unless ok do
          tallies := tallies.modify idx fun t => { t with skipped := t.skipped + 1 }
          continue
        match evalA (), evalB () with
        | .outcome ra, .outcome rb =>
          let held := holds g ra rb
          tallies := tallies.modify idx fun t =>
            { t with checked := t.checked + 1, violated := t.violated + (if held then 0 else 1) }
          if !held && violations.size < maxViolations then
            let (original, rewritten) := violationOutcomes ra rb
            violations := violations.push
              { probe := pr.name, relation := g, node, original, rewritten }
        | .outcome (.ok ra), .outOfFuel =>
          -- Rewriting a terminating plan into one that exhausts recursive-CTE fuel
          -- violates every guarantee rather than being silently skipped.
          tallies := tallies.modify idx fun t =>
            { t with checked := t.checked + 1, violated := t.violated + 1 }
          if violations.size < maxViolations then
            let original := Shown.of (ra.map (·.2)) (.ok ra)
            violations := violations.push
              { probe := pr.name, relation := g, node, original, rewritten := .outOfFuel }
        | .outOfFuel, .outcome (.ok rb) =>
          -- Under `.equiv` and `.refines`, a diverging plan cannot be replaced by
          -- a terminating result. Under `.refinesRemoveErr`, skip because the
          -- original may have `{.err, .diverge}` where `exec` hit `.outOfFuel`
          -- before `.err`, and removing `.err` can legitimately yield `.ok rb`.
          match g with
          | .equiv | .refines =>
            tallies := tallies.modify idx fun t =>
              { t with checked := t.checked + 1, violated := t.violated + 1 }
            if violations.size < maxViolations then
              let rewritten := Shown.of (rb.map (·.2)) (.ok rb)
              violations := violations.push
                { probe := pr.name, relation := g, node, original := .outOfFuel, rewritten }
          | .refinesRemoveErr =>
            tallies := tallies.modify idx fun t => { t with skipped := t.skipped + 1 }
        | _, _ =>
          -- Both `.outOfFuel`, or one `.error` and one `.outOfFuel` (which can
          -- legitimately arise on `Equiv` rewrites like `unionComm` over
          -- `union (1/0) divergingPlan` whose outcome set is `{.err, .diverge}`).
          tallies := tallies.modify idx fun t => { t with skipped := t.skipped + 1 }
  return { tallies, violations }

end Sqlemma.Runner
