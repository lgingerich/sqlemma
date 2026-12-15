# Verified Apache DataFusion 56.0.0 Bugs Found by `sqlemma`

This document tracks open, verified bugs reproducing on **Apache DataFusion 56.0.0** found by `sqlemma`'s unified multi-engine differential testing, fuzzing, and optimizer bisection suites (`conformance diff --engine datafusion` / `conformance/tests/datafusion_conformance.rs`).

## Summary

| ID | Severity | Offending Rule / Component | Category | 56.0.0 Status |
|---|---|---|---|---|
| [DF-BUG-001](#df-bug-001) | High (Crash / Panic) | `TopKHeap::new` (`datafusion-physical-plan`) / `LimitPushdown` | Panic / Assertion Failure | Reproduces in 56.0.0 |
| [DF-BUG-002](#df-bug-002) | High (Soundness) | Physical `ProjectionPushdown` (`FilterExec::try_swapping_with_projection`) | Spurious Runtime Error | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-003](#df-bug-003) | High (Soundness) | Logical `push_down_filter` + Physical `FilterPushdown` (`FilterExec::handle_child_pushdown_result`) | Spurious Runtime Error | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-004](#df-bug-004) | Critical (Wrong Result) | `Hashable<T>` / `GenericDistinctBuffer<T>` (`datafusion-functions-aggregate-common`) vs `GROUP BY` / `single_distinct_aggregation_to_group_by` | Silent Wrong Result | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-005](#df-bug-005) | Critical (Wrong Result) | `nullif_func` (`datafusion-functions`) & `compare_with_eq` (`datafusion-physical-expr-common`) | Silent Wrong Result | Reproduces in 56.0.0 (Default Config) |
| [DF-BUG-006](#df-bug-006) | Critical (Wrong Result) | `CaseExpr` (`EvalMethod::WithExpression` & `EvalMethod::WithExprScalarLookupTable` in `datafusion-physical-expr`) | Silent Wrong Result | Reproduces in 56.0.0 (Default Config) |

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

## DF-BUG-003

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
*(Also reproduces through a projection: `SELECT i32, d FROM (SELECT i32, 10 / i32 AS d FROM t_ints WHERE i32 <> 0) sub WHERE d > 0;`, through a `Window` partition key: `SELECT i32, rn FROM (SELECT i32, ROW_NUMBER() OVER (PARTITION BY i32 ORDER BY i64) AS rn FROM t_ints WHERE i32 <> 0) w WHERE 10 / i32 > 0;` — where logical `push_down_filter` alone triggers `DivideByZero` — and through `LEFT JOIN` / `RIGHT JOIN` preserved-side guards.)*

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

## DF-BUG-004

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

---

## DF-BUG-005

**`NULLIF` and `compare_with_eq` fail to normalize `-0.0` to `+0.0`, causing `NULLIF(-0.0, 0.0)` and `NULLIF(x, 0.0)` to silently return `-0.0` instead of `NULL` under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** `nullif_func` (`datafusion-functions-56.0.0/src/core/nullif.rs:104-134`) and `compare_with_eq` (`datafusion-physical-expr-common-56.0.0/src/datum.rs:123-133`)
- **Status:** **NEW in DataFusion 56.0.0** (reproduces under **default** `SessionContext::new()`; introduced when DataFusion 56 added `-0.0` → `+0.0` normalization in `datafusion-common::float_semantics`)

### Root Cause

Both the scalar-scalar fast path and the primitive array paths of `nullif` skip `float_semantics::normalize_float`:

1. **Scalar-scalar path (`datafusion-functions-56.0.0/src/core/nullif.rs:127-134`):** Calls `lhs.eq(rhs)` (`ScalarValue::PartialEq`), which compares raw float bits (`f1.to_bits() == f2.to_bits()`) without normalizing `-0.0` to `+0.0`.
2. **Array paths (`datafusion-functions-56.0.0/src/core/nullif.rs:104-126`):** Call `datafusion_physical_expr_common::datum::compare_with_eq(lhs, rhs, is_nested)`. For `!is_nested`, `compare_with_eq` (`datum.rs:123-133`) calls Arrow's raw `arrow::compute::kernels::cmp::eq` without `normalize_floats` — whereas `apply_cmp` (`=` / `<>` / `<` / `<=` / `>` / `>=`) and `compare_op_for_nested` (`is_nested = true`) **both** normalize `-0.0` to `+0.0`.

As a result, `NULLIF` violates SQL's defining identity `NULLIF(a, b) ≡ CASE WHEN a = b THEN NULL ELSE a END` and even contradicts itself between primitive arrays and nested arrays (`NULLIF(struct(x), struct(0.0))` returns `NULL`, while `NULLIF(x, 0.0)` returns `-0.0`).

### Minimal Reproducer

**SQL (reproduces under default `SessionContext::new()` — no tables or custom flags required):**
```sql
-- Scalar path: returns (true, false) — `-0.0 = 0.0` is true, yet NULLIF(-0.0, 0.0) is NOT NULL!
SELECT (-0.0 = 0.0) AS eq_res,
       NULLIF(-0.0, 0.0) IS NULL AS nullif_scalar_is_null;

-- Array path vs nested array path: returns (true, false, true)!
SELECT (x = 0.0) AS eq_res,
       NULLIF(x, 0.0) IS NULL AS nullif_arr_is_null,
       NULLIF(struct(x), struct(0.0)) IS NULL AS nullif_nested_arr_is_null
FROM (VALUES (-0.0)) t(x);
```

### Observed vs Expected

- **Observed:** `(-0.0 = 0.0)` is `true` and `NULLIF(struct(x), struct(0.0))` is `NULL`, while `NULLIF(-0.0, 0.0)` and `NULLIF(x, 0.0)` return `-0.0` (`IS NULL` is `false`).
- **Expected:** `NULLIF(-0.0, 0.0)` and `NULLIF(x, 0.0)` must return `NULL`, consistent with `(-0.0 = 0.0) = true` and `float_semantics`.

### Impact / Workaround

- **Impact:** Any query using `NULLIF(float_col, 0.0)` (for example, guarding floating-point division `x / NULLIF(y, 0.0)`) silently fails to turn `-0.0` into `NULL`, producing `-Infinity` / `NaN` instead of `NULL`.
- **Workaround:** Use searched `CASE WHEN x = 0.0 THEN NULL ELSE x END`, or normalize floats in `compare_with_eq` (`datum.rs:123-133`) and `nullif_func`'s scalar path (`nullif.rs:127-134`).

---

## DF-BUG-006

**Simple `CASE <expr> WHEN ...` fails to normalize `-0.0` to `+0.0` in both `WithExpression` and `WithExprScalarLookupTable`, silently disagreeing with searched `CASE WHEN <expr> = ...` under default `SessionContext::new()`**

- **Severity:** Critical (Silent Wrong Result)
- **Category:** Silent Wrong Result
- **Offending Component:** `CaseExpr` in `datafusion-physical-expr-56.0.0`:
  1. `EvalMethod::WithExpression` (`src/expressions/case.rs:842-849`) calling unnormalized `compare_with_eq`
  2. `EvalMethod::WithExprScalarLookupTable` (`src/expressions/case/literal_lookup_table/primitive_lookup_table.rs:164-179`, `src/expressions/case/literal_lookup_table/mod.rs:118-129`) hashing raw `self.to_bits()` without `normalize_float`
- **Status:** **NEW in DataFusion 56.0.0** (reproduces under **default** `SessionContext::new()`)

### Root Cause

Two independent evaluation paths in `CaseExpr` compare or hash floating-point `WHEN` values without applying `datafusion_common::float_semantics::normalize_float`:

1. **Single-`WHEN` (`EvalMethod::WithExpression`, `case.rs:842-849`):** Calls `compare_with_eq` (the same unnormalized helper behind DF-BUG-005), so `-0.0` does not match `WHEN 0.0`.
2. **Multi-`WHEN` literal lookup (`EvalMethod::WithExprScalarLookupTable`, `primitive_lookup_table.rs:164-179`):** `ToHashableKey::into_hashable_key` returns raw `self.to_bits()` for `f16`/`f32`/`f64`, and `literal_lookup_table/mod.rs:118-129` deduplicates `WHEN` literals in an `IndexMap<ScalarValue, ScalarValue>` using raw `ScalarValue::PartialEq`/`Hash`. Thus `-0.0` misses `WHEN 0.0` in the hash lookup table.

### Minimal Reproducer

**SQL (reproduces under default `SessionContext::new()` — no tables or custom flags required):**
```sql
-- 1. EvalMethod::WithExpression (1 WHEN clause): returns ('miss', 'hit')!
SELECT CASE x WHEN 0.0 THEN 'hit' ELSE 'miss' END AS simple_case,
       CASE WHEN x = 0.0 THEN 'hit' ELSE 'miss' END AS searched_case
FROM (VALUES (-0.0)) t(x);

-- 2. EvalMethod::WithExprScalarLookupTable (2+ literal WHEN clauses): returns ('other', 'zero')!
SELECT CASE x WHEN 0.0 THEN 'zero' WHEN 1.0 THEN 'one' ELSE 'other' END AS simple_case,
       CASE WHEN x = 0.0 THEN 'zero' WHEN x = 1.0 THEN 'one' ELSE 'other' END AS searched_case
FROM (VALUES (-0.0)) t(x);
```

### Observed vs Expected

- **Observed:** Simple `CASE` returns `'miss'` (1 `WHEN`) and `'other'` (2+ `WHEN`s), while the equivalent searched `CASE WHEN x = ...` returns `'hit'` and `'zero'`.
- **Expected:** Simple `CASE x WHEN v THEN ...` must agree with searched `CASE WHEN x = v THEN ...` (`'hit'` and `'zero'`), matching ISO SQL and DataFusion 56's `float_semantics`.

### Impact / Workaround

- **Impact:** Any simple `CASE` over a `FLOAT` / `DOUBLE` column containing `-0.0` silently takes the wrong branch (or falls through to `ELSE`).
- **Workaround:** Rewrite simple `CASE` on floats to searched `CASE WHEN x = ...`, or normalize floats in `compare_with_eq` and `ToHashableKey::into_hashable_key` / `literal_lookup_table`.
