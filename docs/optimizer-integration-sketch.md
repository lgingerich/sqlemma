# Query Engine Optimizer Integration — Conceptual Sketch

> **Exploratory sketch only — not a specification or implemented API.**
> This document is an early imagination of how a query engine optimizer *could* integrate with `sqlemma` once a public API is designed (see [`SPEC.md` §10](../SPEC.md)). Every type, method name, and code snippet below is illustrative pseudocode, not a committed interface.

---

## Core Idea

`sqlemma` never needs a cost model, table statistics, or physical operators. Instead, responsibilities split cleanly along two lines:

- **`sqlemma` (verified, Lean 4):** owns semantic correctness — typed logical IR (`Plan D Γ s`), verified analyses (`errorFree`, `nullRejects`, `uniqueKeys`), and machine-checked rewrite rules (`Equiv`, `Refines`, `RefinesRemoveErr`).
- **Your query engine (untrusted, fast):** owns everything about *speed* — statistics, cardinality estimation, search strategy, cost model, and physical execution (hash joins, index scans, sorting).

There are two main ways to wire them together:

1. **Pattern A — Co-Driven Optimizer (Recommended when building/delegating rewrites):** `sqlemma` drives all "always-good" normalizations *and* acts as the verified move generator for cost-based exploration, while your engine makes all cost decisions.
2. **Pattern B — Translation Validation (Useful for checking an existing optimizer):** Your engine runs its own untrusted rewriter, emits a short trace of the winning steps, and `sqlemma` replays that trace to certify the result.

---

## Pattern A: Co-Driven Optimizer (`sqlemma` as Verified Move Generator)

Think of this like a chess engine split in two: **`sqlemma` is the legal move generator**, and **your engine is the search and evaluation function**. Because every `PlanId` in a `sqlemma` session is reachable only through verified rules, whatever plan your cost model picks is **correct by construction**.

### Architecture Flow

```mermaid
flowchart TD
    subgraph P1["Phase 1 · Knowable Rewrites (1-Shot Normalization)"]
        A["Initial Bound Logical Plan (P₀) + Constraints"] --> B["sqlemma.normalize(P₀, AlwaysWin)"]
        B --> C["Session Root: PlanId(0)"]
    end

    C --> D

    subgraph P2["Phase 2 · Cost-Guided Exploration (Co-Driven Loop)"]
        direction LR
        subgraph ENG["Your Engine (Search + Cost Model)"]
            D["Search Frontier / Memo (Beam, DP, Cascades)"]
            E["Stats, Indexes & Physical Cost Estimator"]
        end

        subgraph SQL["sqlemma Kernel (Verified Move Generator)"]
            F["Verified Rule Catalog (JoinReorder, FilterPlacement, Decorrelate, OuterToInner)"]
            G["Precondition Checks (errorFree, nullRejects, uniqueKeys)"]
            H["Schema-Preserving Arena (Plan D Γ s + Dedup)"]
            F --> G --> H
        end

        D -- "expand(plan_id, rule_groups)" --> F
        H -- "legal moves: [(PlanId, RuleId, Guarantee)]" --> E
        E -- "inspect(plan_id) -> lightweight PlanView" --> H
        E --> D
    end

    D -- "search budget reached -> pick lowest-cost PlanId" --> I

    subgraph P3["Phase 3 · Extract & Lower Winner"]
        I["session.export(best_id) -> (LogicalPlan, Guarantee)"] --> J["Physical Lowering (HashJoin, IndexScan, Sort)"]
        J --> K["Execute Plan"]
    end
```

### Mock Public API Surface (Imagined)

A stateful **session-and-handle** API (exposed via C FFI, Rust wrapper, or IPC) avoids serializing full plan trees on every search step and keeps `sqlemma`'s intrinsically typed IR inside Lean:

```rust
// Illustrative pseudocode — not a real crate or committed API.

pub struct Session { /* owns typed Plan arena, hash-cons dedup table, dialect, constraints */ }
pub struct PlanId(u32); // opaque handle to a verified plan inside the session

pub enum RuleGroup {
    AlwaysWin,       // dead-column prune, const fold, drop redundant DISTINCT on unique key
    JoinReorder,     // join commute, join associate (left / right / bushy)
    FilterPlacement, // split/merge AND, push/pull filters across joins & aggregates
    Decorrelate,     // subquery -> semi/anti/mark/single join (Neumann-Kemper)
    OuterToInner,    // simplify outer joins under null-rejecting filters
}

pub struct Move {
    pub next: PlanId,
    pub rule: RuleId,
    pub guarantee: Guarantee, // Equiv | Refines | RefinesRemoveErr
}

impl Session {
    /// Load and elaborate the engine's initial logical plan into sqlemma's typed IR.
    pub fn open(
        initial: RawPlan,
        dialect: Dialect,
        constraints: Constraints, // PKs, FKs, NOT NULL enforced by the engine
        allowed: Guarantee,       // weakest acceptable relation
    ) -> Result<(Self, PlanId), UnsupportedReason>;

    /// Phase 1: run deterministic, always-good rewrites to a fixed point.
    pub fn normalize(&mut self, plan: PlanId, groups: &[RuleGroup]) -> PlanId;

    /// Phase 2: generate all legal 1-step rewrites from `plan`.
    /// Preconditions (errorFree, nullRejects, uniqueKeys) are checked inside sqlemma;
    /// unsound moves are never returned.
    pub fn expand(&mut self, plan: PlanId, groups: &[RuleGroup]) -> Vec<Move>;

    /// Lightweight read-only structural view for cardinality & cost estimation.
    pub fn inspect(&self, plan: PlanId) -> PlanView;

    /// Phase 3: export the winning logical plan + its proved relation to P₀.
    pub fn export(&self, winner: PlanId) -> (RawPlan, Guarantee);
}
```

### Mock Engine Optimizer Loop

Your engine writes **no rewrite rules** — only search, costing, and physical lowering:

```rust
fn optimize(initial: LogicalPlan, stats: &Stats, catalog: &Catalog) -> PhysicalPlan {
    // 1. Open a verified session
    let (mut sess, root) = sqlemma::Session::open(
        to_raw_plan(&initial),
        Dialect::Generic,
        catalog.enforced_constraints(),
        Guarantee::RefinesRemoveErr,
    )?;

    // 2. Let sqlemma drive all knowable / always-win cleanups first
    let clean = sess.normalize(root, &[RuleGroup::AlwaysWin]);

    // 3. Cost-guided search (beam search, Cascades memo, DP, etc.)
    //    Your engine decides which branches to explore and which plan wins.
    let mut best = (clean, estimate_physical_cost(&sess.inspect(clean), stats, catalog));
    let mut frontier = PriorityQueue::from([best]);
    let mut seen = HashSet::from([clean]);

    for _ in 0..MAX_STEPS {
        let Some((current, _)) = frontier.pop_lowest_cost() else { break };

        // Ask sqlemma for every verified move from `current`
        for mv in sess.expand(current, &[
            RuleGroup::JoinReorder,
            RuleGroup::FilterPlacement,
            RuleGroup::Decorrelate,
            RuleGroup::OuterToInner,
        ]) {
            if !seen.insert(mv.next) { continue; }

            let view = sess.inspect(mv.next);
            let (_phys_hint, cost) = estimate_physical_cost(&view, stats, catalog);

            if cost < best.1 {
                best = (mv.next, cost);
            }
            frontier.push(mv.next, cost);
        }
    }

    // 4. Export the winning logical plan (guaranteed valid) and pick physical ops
    let (winning_logical, _guarantee) = sess.export(best.0);
    lower_to_physical(from_raw_plan(winning_logical), stats, catalog)
}
```

---

## Pattern B: Translation Validation (Checking an Existing Optimizer)

If you already have a working cost-based optimizer and don't want it calling into `sqlemma` inside its search loop, you can keep your optimizer untrusted and validate only the **winning derivation** after the fact.

### Architecture Flow

```mermaid
flowchart TD
    subgraph ENG["1. Your Query Engine (Untrusted · Speed & Cost)"]
        A["Binder -> Initial Logical Plan (P₀)"] --> B["Cost-Based Search -> Winning Physical Plan + Trace"]
        B --> C["Physical-to-Logical Adapter -> Candidate Plan (P₁)"]
    end

    C -- "FFI / IPC: { dialect, constraints, P₀, P₁, trace }" --> D

    subgraph SQL["2. sqlemma Checker (Machine-Checked Lean 4 Laws)"]
        D["Elaborate IR (Plan D Γ s)"] --> E["Replay Trace via applyAt (track weakest relation R)"]
        E --> F["Syntactic Equality Check: Q == P₁ ?"]
    end

    F --> V1["Certified(R): Execute optimized physical plan"]
    F --> V2["Unsupported(reason): Run uncertified & log coverage metric"]
    F --> V3["Failed(step): Fail CI / fuzzer, or fall back to P₀ in strict mode"]
```

### Mock Validation Wrapper

```rust
fn compile_query(sql: &str, catalog: &Catalog, policy: VerifyPolicy) -> PhysicalPlan {
    let initial_logical = bind(sql, catalog);
    let (best_physical, trace) = cost_based_optimize(&initial_logical, catalog);

    // Strip physical details (HashJoin -> inner join, IndexScan -> filter + scan)
    let p0 = to_sqlemma_ir(&initial_logical);
    let p1 = to_sqlemma_ir(&strip_physical_ops(&best_physical));

    let verdict = sqlemma::verify(VerifyRequest {
        dialect: Dialect::Generic,
        constraints: catalog.enforced_constraints(),
        before: p0,
        after: p1,
        trace, // only the winning ~5-20 steps, not the whole search space
    });

    match verdict {
        Verdict::Certified(rel) if rel >= policy.min_guarantee => best_physical,
        Verdict::Certified(rel) => handle_weak_guarantee(rel, initial_logical, policy),
        Verdict::Unsupported(reason) => {
            metrics::inc("sqlemma.unsupported", reason);
            best_physical
        }
        Verdict::Failed { step, reason } => {
            log::error!("Unverified rewrite at step {step}: {reason}");
            match policy.mode {
                Mode::AuditOrCI => panic!("unsound rewrite detected"),
                Mode::SafeProd  => lower_without_rewrites(initial_logical),
            }
        }
    }
}
```

### Example Trace Payload

For:

```sql
SELECT o.id FROM orders o
JOIN customers c ON o.cid = c.id
WHERE c.country = 'US' AND 100 / o.qty > 2
```

If the optimizer pushes `c.country = 'US'` below the join and flips the join order, while keeping `100 / o.qty > 2` above the join:

```json
{
  "dialect": "Generic",
  "constraints": [{ "table": "customers", "unique": [0] }],
  "trace": [
    { "path": [],        "rule": "split_filter_and" },
    { "path": ["child"], "rule": "push_filter_inner_join_right" },
    { "path": ["child"], "rule": "commute_inner_join" }
  ]
}
```

- **Valid rewrite:** `c.country = 'US'` is `errorFree`, so pushing it past the join succeeds, and `split_filter_and` proves `RefinesRemoveErr` (because `100 / o.qty > 2` can divide by zero). Verdict: `Certified(RefinesRemoveErr)`.
- **Buggy rewrite:** If the optimizer mistakenly pushed `100 / o.qty > 2` past a join or filter that previously removed `qty = 0`, `errorFree` fails and `sqlemma` returns `Failed { step: 1, reason: "predicate not error-free" }`.

---

## How This Relates to `SPEC.md`

One existing design decision in [`SPEC.md` §3 (#4)](../SPEC.md) already lines up naturally with both patterns: **every rule preserves the exact output schema** (`Plan D Γ s → Option (Plan D Γ s)`). Because schemas and positional bindings stay invariant, any rewritten subtree can be dropped into a Cascades memo group or e-graph equivalence class without invalidating parent column references.

Turning this sketch into a real public API (deferred to [`SPEC.md` §10](../SPEC.md), after M4) would likely require adding:

1. **Rule tags (`AlwaysWin` vs `Exploration`):** Separating indisputable cleanups from cost-sensitive rewrites (filter pushdown, decorrelation, join reordering) so `normalize` doesn't commit to heuristics the engine wants to cost-model.
2. **Subtree / memo-group expansion (`expand_at`):** Exploring subtrees independently rather than cloning full plans on every move.
3. **Structural deduplication (hash-consing) in `Session`:** Preventing cycles on bidirectional rules like `commute(commute(P))` and keeping `PlanId` comparisons O(1).
4. **Opaque operators (`SPEC.md` §10):** Letting queries with window functions, recursive CTEs, or custom engine operators enter `Session::open` so `sqlemma` can still optimize the relational structure around them.
5. **Engine-matched dialect & enforced constraints:** Ensuring `sqlemma`'s dialect model matches the engine's SQL semantics (e.g., PostgreSQL vs `Generic`) and only passing integrity constraints the engine actually enforces.
