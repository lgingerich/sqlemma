# Verified Apache DataFusion 56.0.0 Bugs Found by `sqlemma`

This document tracks open, verified bugs reproducing on **Apache DataFusion 56.0.0** found by `sqlemma`'s unified multi-engine differential testing, fuzzing, and optimizer bisection suites (`conformance diff --engine datafusion` / `conformance/tests/datafusion_conformance.rs`). Bug IDs are preserved to stay consistent with test names in `conformance/tests/datafusion_conformance.rs`.

## Summary

| ID | Severity | Offending Rule / Component | Category | 56.0.0 Status |
|---|---|---|---|---|
| [DF-BUG-001](#df-bug-001) | High (Crash / Panic) | `TopKHeap::new` (`datafusion-physical-plan`) / `LimitPushdown` | Panic / Assertion Failure | Reproduces in 56.0.0 |
| [DF-BUG-002](#df-bug-002) | High (Soundness) | Physical `ProjectionPushdown` (`FilterExec::try_swapping_with_projection`) | Spurious Runtime Error | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-004](#df-bug-004) | High (Soundness) | Logical `push_down_filter` + Physical `FilterPushdown` (`FilterExec::handle_child_pushdown_result`) | Spurious Runtime Error | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-008](#df-bug-008) | Critical (Wrong Result) | `Hashable<T>` / `GenericDistinctBuffer<T>` (`datafusion-functions-aggregate-common`) vs `GROUP BY` / `single_distinct_aggregation_to_group_by` | Silent Wrong Result | Reproduces in 56.0.0 (Default Config) |

---

## DF-BUG-001

**`TopKHeap::new` panics (`assertion failed: k > 0`) on `Sort` + `LIMIT 0`**

- **Severity:** High (Process crash / thread panic)
- **Category:** Panic / Crash
- **Offending Component:** `datafusion-physical-plan-56.0.0/src/topk/mod.rs:945` (`TopKHeap::new`), called from `SortExec::execute` (`datafusion-physical-plan-56.0.0/src/sorts/sort.rs:1801`) via physical `LimitPushdown` or direct `LogicalPlan::Sort { fetch: Some(0) }`
- **Status:** Reproduces in DataFusion 56.0.0 (`TopKHeap::new` asserts `k > 0` without guarding `fetch == Some(0)` in `SortExec::execute`)

### Root Cause

`TopKHeap::new(k: usize, batch_size: usize)` unconditionally asserts `k > 0`:

```rust
// datafusion-physical-plan-56.0.0/src/topk/mod.rs:945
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

- **Observed:** Thread panics with `assertion failed: k > 0` at `datafusion-physical-plan-56.0.0/src/topk/mod.rs:945`.
- **Expected:** Returns an empty `RecordBatch` (0 rows) with the query's output schema, without panicking.

### Impact / Workaround

- **Impact:** Any embedder using a custom logical optimizer pipeline (without `EliminateLimit`) or directly constructing `LogicalPlan::Sort { fetch: Some(0) }` crashes the worker task on `LIMIT 0` queries.
- **Workaround:** Either keep logical `EliminateLimit` enabled, remove physical `LimitPushdown` from `SessionStateBuilder::with_physical_optimizer_rules`, or guard `TopK` / `SortExec` with `fetch == Some(0)` before invoking `TopKHeap::new`.

---

## DF-BUG-002

**Physical `ProjectionPushdown` unsoundly pushes fallible expressions below `FilterExec`, introducing spurious runtime errors under default `SessionContext::new()`**

- **Severity:** High (Optimizer Soundness Bug)
- **Category:** Spurious Runtime Error (violates both `Equiv` and `RefinesRemoveErr`)
- **Offending Component:** Physical `ProjectionPushdown` calling `FilterExec::try_swapping_with_projection` at `datafusion-physical-plan-56.0.0/src/filter.rs:771-793`
- **Status:** Reproduces in DataFusion 56.0.0 (under **default** `SessionContext::new()`)

### Root Cause

In `datafusion-physical-plan-56.0.0/src/filter.rs:771-793`, `FilterExec::try_swapping_with_projection` swaps a `ProjectionExec` below a `FilterExec` whenever:
1. The projection narrows the schema (`projection.expr().len() < projection.input().schema().fields().len()`), and
2. Every column referenced in the filter predicate is preserved by the projection (`update_expr(self.predicate(), projection.expr(), false)?` returns `Some(new_predicate)`).

```rust
// datafusion-physical-plan-56.0.0/src/filter.rs:771-793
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
// Default DataFusion 56.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Fails at runtime with `ArrowError(DivideByZero)` because `ProjectionExec([i32, i32 / i32])` is pushed below `FilterExec(i32 <> 0)` and evaluates `0 / 0` on the discarded row.
- **Expected:** Succeeds and returns `(i32, 1)` for every row where `i32 <> 0` (excluding `0` and `NULL`), matching SQL semantics and unoptimized DataFusion execution.

### Impact / Workaround

- **Impact:** Standard defensive SQL queries (`SELECT x, y / x FROM ... WHERE x <> 0`) fail with spurious divide-by-zero / overflow / cast errors whenever `FilterExec`'s input has more columns than the `ProjectionExec` above it.
- **Workaround:** Disable physical `ProjectionPushdown`, or fix `FilterExec::try_swapping_with_projection` to reject swapping when any projected expression can error (i.e. is not statically proved error-free).

---

## DF-BUG-004

**Logical `push_down_filter` and physical `FilterPushdown` merge nested `Filter` predicates across fallible expressions, introducing spurious runtime errors under default `SessionContext::new()`**

- **Severity:** High (Optimizer Soundness Bug)
- **Category:** Spurious Runtime Error (violates both `Equiv` and `RefinesRemoveErr`)
- **Offending Component:** Logical `push_down_filter` (`datafusion-optimizer-56.0.0/src/push_down_filter.rs:933-948`) **and** physical `FilterPushdown` (`FilterExec::handle_child_pushdown_result` at `datafusion-physical-plan-56.0.0/src/filter.rs:869-872`)
- **Status:** Reproduces in DataFusion 56.0.0 (under **default** `SessionContext::new()`); both rules independently trigger `DivideByZero` (`stage=Interaction culprit_rules=[FilterPushdown, push_down_filter]`).

### Root Cause

Two separate rules merge an outer `Filter` into an inner `Filter` without checking whether the outer predicate is fallible:

1. **Logical `push_down_filter` (`datafusion-optimizer-56.0.0/src/push_down_filter.rs:933-948`):** Even though it chains `child_predicates` before `parents_predicates`, merging a fallible outer `Filter` (`10 / i32 > 0`) into an inner guard `Filter` (`i32 <> 0`) produces a single conjoined predicate evaluated over the unfiltered batch — and vectorized `AND` does not short-circuit per row, so `10 / 0` is still evaluated on rows that `i32 <> 0` was written to exclude.
2. **Physical `FilterPushdown` (`datafusion-physical-plan-56.0.0/src/filter.rs:869-872`):** `FilterExec::handle_child_pushdown_result` chains `unsupported_parent_filters.into_iter().chain(unsupported_self_filters)`, independently both merging the filters and reversing their order (`parent` before `child`).

This breaks defensive subquery / CTE patterns where an inner `WHERE i32 <> 0` guards an outer fallible predicate `WHERE 10 / i32 > 0` (or via projection pushdown, an outer `WHERE d > 0` over an inner `10 / i32 AS d`).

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
// Default DataFusion 56.0.0 configuration — no custom flags required!
let ctx = SessionContext::new();
```

### Observed vs Expected

- **Observed:** Fails at runtime with `Arrow error: Divide by zero error` because both `push_down_filter` and physical `FilterPushdown` merge the nested filters into a single `Filter` evaluating `10 / 0` on rows excluded by `i32 <> 0`.
- **Expected:** Succeeds and returns the matching rows where `i32 <> 0` and `10 / i32 > 0`, matching unoptimized DataFusion execution.

### Impact / Workaround

- **Impact:** Standard subquery/CTE guard patterns (`WITH safe AS (SELECT ... WHERE x <> 0) SELECT ... FROM safe WHERE 10 / x > 0`) crash with spurious divide-by-zero / overflow / cast errors.
- **Workaround:** Disable both logical `push_down_filter` and physical `FilterPushdown`, or prevent both rules from merging an outer filter into an inner filter when the outer predicate can error.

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
