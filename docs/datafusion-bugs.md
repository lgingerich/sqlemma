# Verified Apache DataFusion Bugs Found by `sqlemma-datafusion`

This document tracks verified bugs in **Apache DataFusion** (originally discovered on **47.0.0** and re-verified on **56.0.0**) found by `sqlemma-datafusion`'s differential testing, fuzzing, and optimizer bisection suites (`df_fuzz` / `tests/datafusion_diff_fuzz.rs`).

## Summary

| ID | Severity | Offending Rule / Component | Category | 47.0.0 Status | 56.0.0 Status |
|---|---|---|---|---|---|
| [DF-BUG-001](#df-bug-001) | High (Crash / Panic) | `TopKHeap::new` (`datafusion-physical-plan`) / `LimitPushdown` | Panic / Assertion Failure | Verified in 47.0.0 | **Still reproduces in 56.0.0** |
| [DF-BUG-002](#df-bug-002) | High (Soundness) | Physical `ProjectionPushdown` (`FilterExec::try_swapping_with_projection`) | Spurious Runtime Error | Verified in 47.0.0 (Default Config) | **Still reproduces in 56.0.0 (Default Config)** |
| [DF-BUG-003](#df-bug-003) | Medium (Crash / Overflow) | `Precision::<usize>::multiply` (`datafusion-common`) via `CrossJoinExec` | Panic (Debug) / Silent Wrap (Release) | Verified in 47.0.0 | **Fixed in ≤56.0.0** |
| [DF-BUG-004](#df-bug-004) | High (Soundness) | Logical `push_down_filter` + Physical `FilterPushdown` (`FilterExec::handle_child_pushdown_result`) | Spurious Runtime Error | Verified in 47.0.0 (Default Config) | **Still reproduces in 56.0.0 (Default Config)** (now via BOTH `push_down_filter` and new physical `FilterPushdown`) |
| [DF-BUG-005](#df-bug-005) | Critical (Wrong Result) | Logical `push_down_filter` (`LogicalPlan::Sort` ignoring `fetch`) + `push_down_limit` | Silent Wrong Result | Verified in 47.0.0 (Default Config) | **Fixed in ≤56.0.0** |
| [DF-BUG-006](#df-bug-006) | Critical (Wrong Result) | Physical `TopKAggregation` (`LimitAggregation`, ignoring `nulls_first`) + `push_down_limit` | Silent Wrong Result | Verified in 47.0.0 (Default Config) | **Fixed in ≤56.0.0** |
| [DF-BUG-007](#df-bug-007) | Critical (Wrong Result) | Logical `eliminate_group_by_constant` (dropping all grouping keys) | Silent Wrong Result | Verified in 47.0.0 (Default Config) | **Fixed in ≤56.0.0** |
| [DF-BUG-008](#df-bug-008) | Critical (Wrong Result) | `Hashable<T>` / `GenericDistinctBuffer<T>` (`datafusion-functions-aggregate-common`) vs `GROUP BY` / `single_distinct_aggregation_to_group_by` | Silent Wrong Result | N/A (47.0.0 kept `-0.0 ≠ +0.0` everywhere) | **NEW in 56.0.0 (Default Config)** |

---

## DF-BUG-001

**`TopKHeap::new` panics (`assertion failed: k > 0`) on `Sort` + `LIMIT 0`**

- **Severity:** High (Process crash / thread panic)
- **Category:** Panic / Crash
- **Offending Component:** `datafusion-physical-plan-56.0.0/src/topk/mod.rs:945` (`TopKHeap::new`, previously `47.0.0/src/topk/mod.rs:406`), called from `SortExec::execute` (`datafusion-physical-plan-56.0.0/src/sorts/sort.rs:1801`) via physical `LimitPushdown` or direct `LogicalPlan::Sort { fetch: Some(0) }`
- **Status:** Verified in DataFusion 47.0.0; **Still reproduces in DataFusion 56.0.0** (`TopKHeap::new` still asserts `k > 0` without guarding `fetch == Some(0)` in `SortExec::execute`)

### Root Cause

`TopKHeap::new(k: usize, batch_size: usize)` unconditionally asserts `k > 0`:

```rust
// datafusion-physical-plan-47.0.0/src/topk/mod.rs:404-407
impl TopKHeap {
    fn new(k: usize, batch_size: usize) -> Self {
        assert!(k > 0);
```

When a `SortExec` has `fetch: Some(0)`, physical execution constructs a `TopK` / `TopKHeap` with `k = 0` and immediately panics. This can be reached in two ways:
1. Running a query with `ORDER BY ... LIMIT 0` when the logical `EliminateLimit` rule is disabled (e.g., custom `SessionState` or optimizer pipeline) while physical `LimitPushdown` is enabled: `LimitPushdown` pushes `fetch = 0` into `SortExec`.
2. Constructing or passing a `LogicalPlan::Sort { fetch: Some(0), .. }` directly into the physical planner without `EliminateLimit` removing it first.

### Minimal Reproducer

**Table Setup:**
```sql
-- Table t_right(k INT, v INT) with any rows (e.g. (1, 10), (2, 20), (NULL, 99))
```

**SQL:**
```sql
SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST LIMIT 0;
```

**`SessionState` Config:**
```rust
let state = SessionStateBuilder::new()
    .with_default_features()
    .with_optimizer_rules(vec![]) // EliminateLimit disabled; default physical LimitPushdown enabled
    .build();
let ctx = SessionContext::new_with_state(state);
```

### Observed vs Expected

- **Observed:** Thread panics with `assertion failed: k > 0` at `datafusion-physical-plan-47.0.0/src/topk/mod.rs:406`.
- **Expected:** Returns an empty `RecordBatch` (0 rows) with the query's output schema, without panicking.

### Impact / Workaround

- **Impact:** Any embedder using a custom logical optimizer pipeline (without `EliminateLimit`) or directly constructing `LogicalPlan::Sort { fetch: Some(0) }` crashes the worker task on `LIMIT 0` queries.
- **Workaround:** Either keep logical `EliminateLimit` enabled, remove physical `LimitPushdown` from `SessionStateBuilder::with_physical_optimizer_rules`, or guard `TopK` / `SortExec` with `fetch == Some(0)` before invoking `TopKHeap::new`.

---

## DF-BUG-002

**Physical `ProjectionPushdown` unsoundly pushes fallible expressions below `FilterExec`, introducing spurious runtime errors under default `SessionContext::new()`**

- **Severity:** High (Optimizer Soundness Bug)
- **Category:** Spurious Runtime Error (violates both `Equiv` and `RefinesRemoveErr`)
- **Offending Component:** Physical `ProjectionPushdown` calling `FilterExec::try_swapping_with_projection` at `datafusion-physical-plan-56.0.0/src/filter.rs:771-793` (previously `47.0.0/src/filter.rs:413-435`)
- **Status:** Verified in DataFusion 47.0.0; **Still reproduces in DataFusion 56.0.0** (reproduces under **default** `SessionContext::new()`)

### Root Cause

In `datafusion-physical-plan-47.0.0/src/filter.rs:413-435`, `FilterExec::try_swapping_with_projection` swaps a `ProjectionExec` below a `FilterExec` whenever:
1. The projection narrows the schema (`projection.expr().len() < projection.input().schema().fields().len()`), and
2. Every column referenced in the filter predicate is preserved by the projection (`update_expr(self.predicate(), projection.expr(), false)?` returns `Some(new_predicate)`).

```rust
// datafusion-physical-plan-47.0.0/src/filter.rs:413-435
fn try_swapping_with_projection(
    &self,
    projection: &ProjectionExec,
) -> Result<Option<Arc<dyn ExecutionPlan>>> {
    // If the projection does not narrow the schema, we should not try to push it down:
    if projection.expr().len() < projection.input().schema().fields().len() {
        // Each column in the predicate expression must exist after the projection.
        if let Some(new_predicate) =
            update_expr(self.predicate(), projection.expr(), false)?
        {
            return FilterExec::try_new(
                new_predicate,
                make_with_child(projection, self.input())?,
            )
            // ...
```

Crucially, `try_swapping_with_projection` **never checks whether the projection's expressions are error-free (infallible)**. When `projection` computes a fallible expression such as integer division (`i32 / i32`), modulo (`i32 % i32`), checked `CAST`, or `ABS(INT_MIN)`, swapping `ProjectionExec` below `FilterExec` causes the expression to be evaluated on **all input rows** — including rows that `WHERE` was explicitly written to filter out (such as `WHERE i32 <> 0`).

### Minimal Reproducer

**Table Setup:**
```rust
// Table t_ints with > 2 columns (so projecting 2 columns narrows the schema),
// including an Int32 column `i32` containing 0 (e.g. [Some(0), Some(1), Some(-1), None]).
```

**SQL (reproduces under default `SessionContext::new()` on any CPU core count):**
```sql
SELECT s, ((a + b) / s) AS c1
FROM (
  SELECT i8, SUM(CAST(i8 AS INT)) AS a, SUM(CAST(i16 AS INT)) AS b, SUM(i32) AS s
  FROM t_ints
  GROUP BY i8
) g
WHERE s <> 0;
```
*(Because `AggregateExec` is already partitioned and cannot push `WHERE s <> 0` down, `FilterExec(s <> 0)` sits directly below `ProjectionExec([s, (a + b) / s])` with 3 input columns (`a, b, s`) vs 2 output columns (`2 < 3`), triggering `try_swapping_with_projection` under default `SessionContext::new()`. Without logical `OptimizeProjections` and `RepartitionExec` (e.g., `target_partitions = 1`), even `SELECT i32, (i32 / i32) AS c1 FROM t_ints WHERE i32 <> 0` triggers the same bug directly.)*

**`SessionState` Config:**
```rust
// Default DataFusion 47.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Fails at runtime with `ArrowError(DivideByZero)` because `ProjectionExec([i32, i32 / i32])` is pushed below `FilterExec(i32 <> 0)` and evaluates `0 / 0` on the discarded row.
- **Expected:** Succeeds and returns `(i32, 1)` for every row where `i32 <> 0` (excluding `0` and `NULL`), matching SQL semantics and unoptimized DataFusion execution.

### Impact / Workaround

- **Impact:** Standard defensive SQL queries (`SELECT x, y / x FROM ... WHERE x <> 0`) fail with spurious divide-by-zero / overflow / cast errors whenever `FilterExec`'s input has more columns than the `ProjectionExec` above it.
- **Workaround:** Disable physical `ProjectionPushdown`, or fix `FilterExec::try_swapping_with_projection` to reject swapping when any projected expression can error (i.e. is not statically proved error-free).

---

## DF-BUG-003

**`Precision::<usize>::multiply` performs unchecked multiplication, panicking on overflow in debug builds (and silently wrapping in release) on multi-way cross joins**

- **Severity:** Medium (Crash in debug builds / corrupted statistics in release builds)
- **Category:** Panic / Integer Overflow
- **Offending Component:** `datafusion-common-47.0.0/src/stats.rs:147-155` (`Precision::<usize>::multiply`) triggered via `CrossJoinExec` statistics propagation
- **Status:** Verified in DataFusion 47.0.0 (discovered on official TPC-H Q5); **Fixed in ≤56.0.0** (`datafusion-common-56.0.0/src/stats.rs:167-180` now uses `checked_mul` + `saturating_mul`)

### Root Cause

In `datafusion-common-47.0.0/src/stats.rs:147-155`, `Precision::<usize>::multiply` uses raw `*` instead of `checked_mul`:

```rust
// datafusion-common-47.0.0/src/stats.rs:147-155
pub fn multiply(&self, other: &Precision<usize>) -> Precision<usize> {
    match (self, other) {
        (Precision::Exact(a), Precision::Exact(b)) => Precision::Exact(a * b),
        (Precision::Inexact(a), Precision::Exact(b))
        | (Precision::Exact(a), Precision::Inexact(b))
        | (Precision::Inexact(a), Precision::Inexact(b)) => Precision::Inexact(a * b),
        (_, _) => Precision::Absent,
    }
}
```

When executing a multi-way comma join (such as official TPC-H Q5 joining 6 tables: `customer, orders, lineitem, supplier, nation, region`) without logical `EliminateCrossJoin`, `CrossJoinExec` repeatedly multiplies `total_byte_size` statistics across all 6 tables, overflowing `usize`.

### Minimal Reproducer

**Table Setup:** Standard 8-table TPC-H schema (`customer`, `orders`, `lineitem`, `supplier`, `nation`, `region`) populated as `MemTable`s (even with tiny 5–12 row tables, `total_byte_size` in bytes across 6 tables exceeds `usize::MAX` when multiplied).

**SQL:** Official TPC-H Query 5 (`testdata/lingo-db/resources/sql/tpch/5.sql`).

**`SessionState` Config:**
```rust
let state = SessionStateBuilder::new()
    .with_default_features()
    .with_optimizer_rules(vec![]) // EliminateCrossJoin disabled
    .build();
let ctx = SessionContext::new_with_state(state);
```

### Observed vs Expected

- **Observed:** Panics in debug builds with `attempt to multiply with overflow` at `datafusion-common-47.0.0/src/stats.rs:149:76` (and silently wraps to a bogus byte-size statistic in release builds).
- **Expected:** `Precision::multiply` should use `a.checked_mul(*b)` and fall back to `Precision::Absent` on overflow.

### Impact / Workaround

- **Impact:** Any query with genuine multi-way `CROSS JOIN`s (or custom pipelines without `EliminateCrossJoin`) crashes debug builds and corrupts physical optimizer statistics in release builds.
- **Workaround:** Keep logical `EliminateCrossJoin` enabled for inner-joinable comma joins, or patch `Precision::<usize>::multiply` to use `checked_mul`.

---

## DF-BUG-004

**Logical `push_down_filter` reverses nested `Filter` conjunction order (`parent` before `child`), introducing spurious runtime errors under default `SessionContext::new()`**

- **Severity:** High (Optimizer Soundness Bug)
- **Category:** Spurious Runtime Error (violates both `Equiv` and `RefinesRemoveErr`)
- **Offending Component:** Logical `push_down_filter` (`datafusion-optimizer-56.0.0/src/push_down_filter.rs:933-948`, previously `47.0.0/src/push_down_filter.rs:782-804`) **and** DataFusion 56's new physical `FilterPushdown` (`FilterExec::handle_child_pushdown_result` at `datafusion-physical-plan-56.0.0/src/filter.rs:869-872`)
- **Status:** Verified in DataFusion 47.0.0; **Still reproduces in DataFusion 56.0.0 (Default Config)** — logical `push_down_filter` fixed the predicate chaining order (`child` before `parent`), **but** merging a fallible outer `Filter` into an inner `Filter` still evaluates `10 / i32` on filtered-out rows in the batch (vectorized `AND` does not short-circuit per row); **furthermore**, DataFusion 56's new physical `FilterPushdown` rule (`filter.rs:869-872`) chains `unsupported_parent_filters.into_iter().chain(unsupported_self_filters)`, independently re-introducing both the merge and the parent-before-child reversal. Both rules independently trigger `DivideByZero` (`stage=Interaction culprit_rules=[FilterPushdown, push_down_filter]`).

### Root Cause

When `PushDownFilter` merges a parent `LogicalPlan::Filter` with an immediately nested child `LogicalPlan::Filter`, it chains `parents_predicates` **before** `child_predicates`:

```rust
// datafusion-optimizer-47.0.0/src/push_down_filter.rs:782-794
LogicalPlan::Filter(child_filter) => {
    let parents_predicates = split_conjunction_owned(filter.predicate);

    // remove duplicated filters
    let child_predicates = split_conjunction_owned(child_filter.predicate);
    let new_predicates = parents_predicates
        .into_iter()
        .chain(child_predicates)
        // use IndexSet to remove dupes while preserving predicate order
        .collect::<IndexSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
```

Because DataFusion evaluates `AND` left-to-right (short-circuiting only after evaluating the left operand), placing `parents_predicates` ahead of `child_predicates` evaluates the **outer** predicate before the **inner** guard predicate. This breaks defensive subquery / CTE patterns where an inner `WHERE i32 <> 0` guards an outer fallible predicate `WHERE 10 / i32 > 0` (or via `rewrite_projection`, an outer `WHERE d > 0` over an inner `10 / i32 AS d`).

### Minimal Reproducer

**Table Setup:**
```sql
-- Table t_ints(i32 INT, ...) containing 0, 1, -1, 42, NULL
```

**SQL (reproduces under default `SessionContext::new()`):**
```sql
SELECT i32
FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub
WHERE 10 / i32 > 0;
```
*(Also reproduces through a projection: `SELECT i32, d FROM (SELECT i32, 10 / i32 AS d FROM t_ints WHERE i32 <> 0) sub WHERE d > 0;`.)*

**`SessionState` Config:**
```rust
// Default DataFusion 47.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Fails at runtime with `Arrow error: Divide by zero error` because `push_down_filter` merges the filters into `(10 / i32 > 0) AND (i32 <> 0)`, evaluating `10 / 0` before `i32 <> 0`.
- **Expected:** Succeeds and returns the 2 matching rows (`1`, `1` — or `1`, `1`, `42` depending on integer division `10 / 42 = 0`), matching unoptimized DataFusion execution.

### Impact / Workaround

- **Impact:** Standard subquery/CTE guard patterns (`WITH safe AS (SELECT ... WHERE x <> 0) SELECT ... FROM safe WHERE 10 / x > 0`) crash with spurious divide-by-zero / overflow / cast errors.
- **Workaround:** Chain `child_predicates.into_iter().chain(parents_predicates)` when merging nested `Filter` nodes so inner guards remain before outer predicates, or avoid merging when outer predicates are fallible.

---

## DF-BUG-005

**Logical `push_down_filter` pushes outer `WHERE` predicates below `LogicalPlan::Sort { fetch: Some(k) }` (Top-N), silently returning wrong results under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** Logical `push_down_filter` (`datafusion-optimizer-47.0.0/src/push_down_filter.rs:817-822`) interacting with `push_down_limit` (`datafusion-optimizer-47.0.0/src/optimizer.rs:239-241`)
- **Status:** Verified in DataFusion 47.0.0; **Fixed in ≤56.0.0** (`datafusion-optimizer-56.0.0/src/push_down_filter.rs:924` now guards `if filter.input.fetch()?.is_some() || filter.input.skip()?.is_some()`)

### Root Cause

In `datafusion-optimizer-47.0.0/src/optimizer.rs:239-241`, `PushDownLimit` runs immediately before `PushDownFilter`:

```rust
// datafusion-optimizer-47.0.0/src/optimizer.rs:239-241
// Filters can't be pushed down past Limits, we should do PushDownFilter after PushDownLimit
Arc::new(PushDownLimit::new()),
Arc::new(PushDownFilter::new()),
```

`PushDownLimit` fuses `Limit(fetch: Some(k)) -> Sort` into a single `LogicalPlan::Sort { fetch: Some(k), .. }` node. Immediately afterward, `PushDownFilter` matches `LogicalPlan::Sort(sort)` **without checking `sort.fetch.is_none()`** and pushes the outer `Filter` below the Top-N `Sort`:

```rust
// datafusion-optimizer-47.0.0/src/push_down_filter.rs:817-822
LogicalPlan::Sort(sort) => {
    let new_filter =
        Filter::try_new(filter.predicate, Arc::clone(&sort.input))
            .map(LogicalPlan::Filter)?;
    insert_below(LogicalPlan::Sort(sort), new_filter)
}
```

Pushing `WHERE` below a `LIMIT`-bearing `Sort` filters the table **before** taking the top-`k` rows instead of filtering the top-`k` rows, completely violating SQL Top-N semantics.

### Minimal Reproducer

**Table Setup:**
```sql
-- Table t_right(k INT, v INT) with rows:
-- (1, 10), (2, 20), (2, 25), (6, 60), (NULL, 99), (3, NULL)
```

**SQL (reproduces under default `SessionContext::new()`):**
```sql
SELECT k, v
FROM (
  SELECT k, v FROM t_right ORDER BY v DESC NULLS FIRST LIMIT 3
) sub
WHERE k = 2;
```

**`SessionState` Config:**
```rust
// Default DataFusion 47.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Silently returns **2 rows**: `(2, 20)` and `(2, 25)` — because `WHERE k = 2` is pushed below `Sort { fetch: Some(3) }`.
- **Expected:** Returns **0 rows** — the top 3 rows ordered by `v DESC NULLS FIRST` are `(3, NULL)`, `(NULL, 99)`, and `(6, 60)`, none of which satisfy `k = 2`.

### Impact / Workaround

- **Impact:** Any query filtering the output of a Top-N subquery or CTE (`WITH top_n AS (SELECT ... ORDER BY ... LIMIT k) SELECT ... FROM top_n WHERE ...`) silently returns completely wrong rows.
- **Workaround:** Guard `LogicalPlan::Sort(sort)` in `push_down_filter.rs` with `if sort.fetch.is_none()` so filters are never pushed below a `fetch`-bearing `Sort`.

---

## DF-BUG-006

**Physical `TopKAggregation` (`LimitAggregation`) ignores `NULLS FIRST` on `ORDER BY MAX/MIN(...) LIMIT k`, silently dropping all-`NULL` groups under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** Physical `TopKAggregation` (`"LimitAggregation"`, `datafusion-physical-optimizer-47.0.0/src/topk_aggregation.rs:89-100`) triggered via `push_down_limit`
- **Status:** Verified in DataFusion 47.0.0; **Fixed in ≤56.0.0** (`datafusion-physical-optimizer-56.0.0/src/topk_aggregation.rs:52-65` now forwards full `sort_options`, including `nulls_first`, to `AggregateExec::try_optimize_topk`)

### Root Cause

`TopKAggregation::transform_sort` matches `SortExec` with `fetch: Some(limit)` over a grouped `MIN`/`MAX` `AggregateExec` and pushes `limit` into the `AggregateExec`'s Top-K `PriorityMap`. However, it only inspects `order.options.descending` and **never checks `order.options.nulls_first`**:

```rust
// datafusion-physical-optimizer-47.0.0/src/topk_aggregation.rs:94-99
let order = sort.properties().output_ordering()?;
let order = order.iter().exactly_one().ok()?;
let order_desc = order.options.descending;
let order = order.expr.as_any().downcast_ref::<Column>()?;
let mut cur_col_name = order.name().to_string();
let limit = sort.fetch()?;
```

Because `AggregateExec`'s Top-K `PriorityMap` ignores/drops `NULL` aggregate values (treating `NULL`s as last / excluded from the heap), any query ordering by `MAX(v) DESC NULLS FIRST LIMIT k` or `MIN(v) ASC NULLS FIRST LIMIT k` silently omits groups whose aggregate result is `NULL` (all-`NULL` input values for that group) and fills the limit with non-`NULL` groups instead.

### Minimal Reproducer

**Table Setup:**
```sql
-- Table t_right(k INT, v INT) with rows:
-- (1, 10), (2, 20), (2, 25), (6, 60), (NULL, 99), (3, NULL)
```

**SQL (reproduces under default `SessionContext::new()`):**
```sql
SELECT k, MAX(v) AS mv
FROM t_right
GROUP BY k
ORDER BY mv DESC NULLS FIRST
LIMIT 2;
```
*(Equally reproduces with `MIN(v) AS mv ... ORDER BY mv ASC NULLS FIRST LIMIT 2`, with `Float64`, and with `OFFSET`.)*

**`SessionState` Config:**
```rust
// Default DataFusion 47.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Silently returns `(NULL, 99)` and `(6, 60)`, completely omitting `(3, NULL)`.
- **Expected:** Returns `(3, NULL)` and `(NULL, 99)`, since group `k = 3` has `MAX(v) = NULL` and `NULLS FIRST` sorts `NULL` before `99`.

### Impact / Workaround

- **Impact:** Any grouped Top-K `MIN`/`MAX` query specifying `NULLS FIRST` (including default `DESC` in dialects or explicit `ORDER BY MAX(x) DESC NULLS FIRST LIMIT k`) silently drops groups with `NULL` aggregates.
- **Workaround:** Disable `config.optimizer.enable_topk_aggregation = false` (or remove physical `LimitAggregation`), or patch `TopKAggregation::transform_sort` to bail out (`if order.options.nulls_first { return None; }`).

---

## DF-BUG-007

**Logical `eliminate_group_by_constant` removes all grouping keys when every `GROUP BY` key is constant, turning a grouped aggregate over an empty input into an ungrouped aggregate returning 1 row instead of 0 rows under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** Logical `eliminate_group_by_constant` (`datafusion-optimizer-47.0.0/src/eliminate_group_by_constant.rs:49-79`)
- **Status:** Verified in DataFusion 47.0.0; **Fixed in ≤56.0.0** (`datafusion-optimizer-56.0.0/src/eliminate_group_by_constant.rs:60` now bails out when `redundant_count == aggregate.group_expr.len()`)

### Root Cause

In `datafusion-optimizer-47.0.0/src/eliminate_group_by_constant.rs:58-70`, `EliminateGroupByConstant` only guards against removing all `group_expr`s when `aggregate.aggr_expr.is_empty()`:

```rust
// datafusion-optimizer-47.0.0/src/eliminate_group_by_constant.rs:58-70
if const_group_expr.is_empty()
    || (!const_group_expr.is_empty()
        && nonconst_group_expr.is_empty()
        && aggregate.aggr_expr.is_empty())
{
    return Ok(Transformed::no(LogicalPlan::Aggregate(aggregate)));
}

let simplified_aggregate = LogicalPlan::Aggregate(Aggregate::try_new(
    aggregate.input,
    nonconst_group_expr.into_iter().cloned().collect(),
    aggregate.aggr_expr.clone(),
)?);
```

When `nonconst_group_expr` is empty and `aggregate.aggr_expr` is **non-empty** (e.g., `COUNT(*)` or `SUM(v)`), the rule produces an `Aggregate` with an **empty `group_expr`**. In SQL, a grouped aggregate (`GROUP BY <const>`) over 0 input rows has 0 groups and MUST return **0 rows**, whereas an ungrouped aggregate (`group_expr = []`) over 0 input rows always synthesizes **1 row** (e.g., `COUNT(*) = 0`, `SUM(v) = NULL`).

### Minimal Reproducer

**Table Setup:**
```sql
-- Empty table t_empty(k INT, v INT), or any table with an unsatisfiable WHERE predicate
```

**SQL (reproduces under default `SessionContext::new()`):**
```sql
SELECT 'x' AS g, COUNT(*) AS cnt
FROM t_empty
GROUP BY 'x';
```
*(Also reproduces on non-empty tables with empty filter results, e.g. `SELECT 1 + 1 AS g, COUNT(*) AS cnt, SUM(v) AS sv FROM t_right WHERE v > 1000 GROUP BY 1 + 1;`.)*

**`SessionState` Config:**
```rust
// Default DataFusion 47.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Silently returns **1 row**: `('x', 0)` (or `(2, 0, NULL)`).
- **Expected:** Returns **0 rows** — a `GROUP BY` query over 0 input rows produces 0 groups.

### Impact / Workaround

- **Impact:** Any query with constant `GROUP BY` keys (common in generated SQL, BI tools, and constant-propagated queries after `WHERE col = 'const' ... GROUP BY col`) silently fabricates a phantom row on empty inputs.
- **Workaround:** Disable `eliminate_group_by_constant`, or patch it to keep at least one constant grouping expression (or skip optimization) whenever `nonconst_group_expr.is_empty()`.

---

## DF-BUG-008

**`Hashable<T>` / `GenericDistinctBuffer<T>` fails to normalize `-0.0` to `+0.0`, causing `COUNT(DISTINCT float)` (and `SUM`/`VAR_POP`/`STDDEV`/`PERCENTILE_CONT` `DISTINCT`) to silently disagree with `GROUP BY` and `single_distinct_aggregation_to_group_by` under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** `Hashable<T>` / `GenericDistinctBuffer<T>` (`datafusion-functions-aggregate-common-56.0.0/src/utils.rs:62-76, 172-231`), used by `FloatDistinctCountAccumulator` (`count_distinct/native.rs:123`), `DistinctSumAccumulator` (`sum_distinct/numeric.rs:25`), `DistinctVarianceAccumulator` (`variance.rs:688`), and `PercentileContAccumulator` (`percentile_cont.rs:532, 906`), disagreeing with `GROUP BY` / `single_distinct_aggregation_to_group_by`
- **Status:** **NEW in DataFusion 56.0.0** (reproduces under **default** `SessionContext::new()`; introduced when DataFusion 56 added `-0.0` → `+0.0` normalization in `datafusion-common::float_semantics`)

### Root Cause

DataFusion 56 introduced `datafusion_common::float_semantics` so that `+0.0` and `-0.0` are equal, hash the same, and fall into the same group in `GROUP BY` / `DISTINCT` / `=` / joins. However, `Hashable<T>` in `datafusion-functions-aggregate-common-56.0.0/src/utils.rs:62-76` still hashes raw `to_byte_slice()` and compares with Arrow's raw `ArrowNativeTypeOp::is_eq` (`self.to_bits() == rhs.to_bits()`) without normalizing `-0.0` to `+0.0`:

```rust
// datafusion-functions-aggregate-common-56.0.0/src/utils.rs:61-76
#[derive(Copy, Clone, Debug)]
pub struct Hashable<T>(pub T);

impl<T: ToByteSlice> std::hash::Hash for Hashable<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.to_byte_slice().hash(state)
    }
}

impl<T: ArrowNativeTypeOp> PartialEq for Hashable<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.is_eq(other.0)
    }
}

impl<T: ArrowNativeTypeOp> Eq for Hashable<T> {}
```

Because `single_distinct_aggregation_to_group_by` rewrites a single `COUNT(DISTINCT f64)` into a `GROUP BY f64` (which **does** normalize `-0.0` to `+0.0`), while multi-distinct queries (where `single_distinct_aggregation_to_group_by` does not fire) execute `FloatDistinctCountAccumulator` (which uses `GenericDistinctBuffer` / `Hashable`, **not** normalizing `-0.0`), DataFusion 56.0.0 silently returns **different answers for the exact same `COUNT(DISTINCT f64)` expression** under default `SessionContext::new()`.

### Minimal Reproducer

**Table Setup:**
```sql
-- Table t_floats(id INT, f32 FLOAT, f64 DOUBLE) containing both +0.0 and -0.0
-- (e.g. rows with f64 values: +0.0, -0.0, 1.0, -1.0, 1.0, +Inf, -Inf, NaN, NaN, NULL)
```

**SQL 1 (`opt-diff` reproducer, bisected to `single_distinct_aggregation_to_group_by`):**
```sql
SELECT COUNT(DISTINCT f64) AS c1 FROM t_floats;
```

**SQL 2 (Self-contradiction under default `SessionContext::new()` — no custom flags required!):**
```sql
-- Query A (single_distinct_aggregation_to_group_by fires → GROUP BY normalizes -0.0):
SELECT COUNT(DISTINCT f64) AS c1 FROM t_floats;
-- Returns: 6

-- Query B (two DISTINCT columns prevent single_distinct_aggregation_to_group_by → FloatDistinctCountAccumulator):
SELECT COUNT(DISTINCT f64) AS c1, COUNT(DISTINCT f32) AS c2 FROM t_floats;
-- Returns: (7, 7)  <-- c1 silently changes from 6 to 7!
```

### Observed vs Expected

- **Observed:** Query A returns `c1 = 6` (`+0.0` and `-0.0` collapsed), while Query B returns `c1 = 7, c2 = 7` (`+0.0` and `-0.0` counted as distinct) — and unoptimized baseline execution of Query A returns `7` while default optimized execution returns `6`.
- **Expected:** Both Query A and Query B (and unoptimized vs optimized execution) must agree on `c1 = 6`, matching DataFusion 56's documented `float_semantics` (`+0.0` and `-0.0` are equal and fall into the same group).

### Impact / Workaround

- **Impact:** Any query computing `COUNT(DISTINCT float)`, `SUM(DISTINCT float)`, `VAR_POP/VAR_SAMP/STDDEV(DISTINCT float)`, or `PERCENTILE_CONT` over float data containing `-0.0` silently returns wrong results whenever `single_distinct_aggregation_to_group_by` does not rewrite it (for example, whenever two distinct aggregates appear in the same `SELECT`, or `FILTER` / `ORDER BY` clauses prevent the rewrite).
- **Workaround:** Normalize `-0.0` to `+0.0` in `GenericDistinctBuffer::update_batch` / `Hashable<T>` (via `datafusion_common::float_semantics::normalize_float`) so all float distinct accumulators obey `float_semantics`.
