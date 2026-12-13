# Verified Apache DataFusion 47.0.0 Bugs Found by `sqlemma-datafusion`

This document tracks verified bugs in **Apache DataFusion 47.0.0** discovered by `sqlemma-datafusion`'s differential testing, fuzzing, and optimizer bisection suites (`df_fuzz` / `tests/datafusion_diff_fuzz.rs`).

## Summary

| ID | Severity | Offending Rule / Component | Category | Status |
|---|---|---|---|---|
| [DF-BUG-001](#df-bug-001) | High (Crash / Panic) | `TopKHeap::new` (`datafusion-physical-plan`) / `LimitPushdown` | Panic / Assertion Failure | Verified in DataFusion 47.0.0 |
| [DF-BUG-002](#df-bug-002) | High (Soundness) | Physical `ProjectionPushdown` (`FilterExec::try_swapping_with_projection`) | Spurious Runtime Error | Verified in DataFusion 47.0.0 (Default Config) |
| [DF-BUG-003](#df-bug-003) | Medium (Crash / Overflow) | `Precision::<usize>::multiply` (`datafusion-common`) via `CrossJoinExec` | Panic (Debug) / Silent Wrap (Release) | Verified in DataFusion 47.0.0 |

---

## DF-BUG-001

**`TopKHeap::new` panics (`assertion failed: k > 0`) on `Sort` + `LIMIT 0`**

- **Severity:** High (Process crash / thread panic)
- **Category:** Panic / Crash
- **Offending Component:** `datafusion-physical-plan-47.0.0/src/topk/mod.rs:406` (`TopKHeap::new`) triggered via physical `LimitPushdown` or direct `LogicalPlan::Sort { fetch: Some(0) }`
- **Status:** Verified in DataFusion 47.0.0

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
- **Offending Component:** Physical `ProjectionPushdown` calling `FilterExec::try_swapping_with_projection` at `datafusion-physical-plan-47.0.0/src/filter.rs:413-435`
- **Status:** Verified in DataFusion 47.0.0 (reproduces under **default** `SessionContext::new()`)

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
- **Status:** Verified in DataFusion 47.0.0 (discovered on official TPC-H Q5)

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
