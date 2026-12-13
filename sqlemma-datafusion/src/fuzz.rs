//! Differential, rewrite, translation-validator, TPC-H, and fuzz testing harness for
//! `sqlemma-datafusion`.
//!
//! Provides:
//! - Deterministic seeded Arrow [`MemTable`] fixtures and wire [`TableData`] export;
//! - Arrow [`RecordBatch`] → `sqlemma-api` wire JSON row conversion and bag comparison;
//! - A hand-crafted boundary matrix covering all 15 Arrow types, 3VL, arithmetic edge cases,
//!   joins, set operations, limits, and opaque barriers;
//! - A deterministic zero-dependency xorshift64 SQL fuzzer;
//! - A 3-way oracle comparing live `DataFusion`, Lean `DataFusion` `exec`, and
//!   [`SqlemmaOptimizerRule`] (at `Equiv` and `RefinesRemoveErr`) plus `errorFree` soundness;
//! - A translation-validator suite over `DataFusion`'s built-in optimizer;
//! - A synthetic TPC-H smoke suite (Q1, Q3, Q5, Q6, Q10, Q12, Q14, Q19).

use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;

use datafusion::arrow::array::{
    Array, ArrayRef, BooleanArray, Date32Array, Decimal128Array, Float32Array, Float64Array,
    Int8Array, Int16Array, Int32Array, Int64Array, LargeStringArray, RecordBatch, StringArray,
    StringViewArray, TimestampMicrosecondArray, TimestampMillisecondArray,
    TimestampNanosecondArray, TimestampSecondArray, UInt8Array, UInt16Array, UInt32Array,
    UInt64Array,
};
use datafusion::arrow::datatypes::{DataType, Field, Schema, TimeUnit};
use datafusion::datasource::MemTable;
use datafusion::execution::SessionStateBuilder;
use datafusion::logical_expr::{ColumnarValue, ScalarUDF, Volatility, create_udf};
use datafusion::optimizer::replace_distinct_aggregate::ReplaceDistinctWithAggregate;
use datafusion::prelude::SessionContext;
use serde_json::{Value, json};
use sqlemma_client::{Client, EquivResult, ExecOutcome, Guarantee, PlanJson, TableData};

use crate::error::AdapterError;
use crate::optimizer::SqlemmaOptimizerRule;
use crate::translate::{TranslationContext, arrow_to_wire_ty, lower_plan};
use crate::validator::TranslationValidator;

/// One SQL differential/fuzz test case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiffCase {
    /// Human-readable case identifier.
    pub name: String,
    /// SQL query to plan and execute.
    pub sql: String,
}

/// One recorded failure from the 3-way oracle or TPC-H smoke suite.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThreeWayFailure {
    /// Case name.
    pub case_name: String,
    /// SQL query.
    pub sql: String,
    /// Which check failed (e.g. `exec`, `equiv`, `refinesRemoveErr`, `errorFree`).
    pub check: String,
    /// Diagnostic detail.
    pub detail: String,
}

/// Summary counters and failures from [`run_three_way_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ThreeWayReport {
    /// Total cases submitted.
    pub total: usize,
    /// Cases that successfully planned in `DataFusion`.
    pub planned: usize,
    /// Cases skipped because SQL planning failed in `DataFusion`.
    pub plan_skipped: usize,
    /// Names and reasons for skipped plans.
    pub plan_skipped_cases: Vec<String>,
    /// Cases compared between live `DataFusion` and Lean `DataFusion` `exec`.
    pub exec_checked: usize,
    /// Cases skipped by `exec` because they contained an opaque operator/plan.
    pub exec_opaque_skipped: usize,
    /// Cases where Lean `exec` raised a strict runtime error that `DataFusion` short-circuited.
    pub exec_strict_error_diffs: usize,
    /// Cases checked through `SqlemmaOptimizerRule` at `Guarantee::Equiv`.
    pub equiv_checked: usize,
    /// Cases rewritten by `SqlemmaOptimizerRule` at `Guarantee::Equiv`.
    pub equiv_rewritten: usize,
    /// Cases checked through `SqlemmaOptimizerRule` at `Guarantee::RefinesRemoveErr`.
    pub refines_checked: usize,
    /// Cases rewritten by `SqlemmaOptimizerRule` at `Guarantee::RefinesRemoveErr`.
    pub refines_rewritten: usize,
    /// Cases where `error_free == true` was verified against live `DataFusion`.
    pub error_free_checked: usize,
    /// All failures encountered (must be empty for a passing run).
    pub failures: Vec<ThreeWayFailure>,
}

/// Summary counters from [`run_builtin_validator_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ValidatorReport {
    /// Total cases submitted.
    pub total: usize,
    /// Cases that successfully planned and optimized in `DataFusion`.
    pub planned: usize,
    /// Cases skipped because SQL planning or `DataFusion` optimization failed.
    pub plan_skipped: usize,
    /// Cases lowered and checked by [`TranslationValidator`].
    pub validated: usize,
    /// Cases skipped due to unsupported Arrow types or correlated subqueries.
    pub unsupported_skipped: usize,
    /// Cases certified `EquivResult::Equal`.
    pub equal: usize,
    /// Cases returning `EquivResult::Unknown`.
    pub unknown: usize,
    /// Unexpected errors (must be empty).
    pub errors: Vec<String>,
}

/// Outcome of one TPC-H smoke query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TpchQueryResult {
    /// Query name (e.g. `Q1`).
    pub name: String,
    /// Number of output rows.
    pub rows: usize,
    /// Number of rewrite steps applied by `SqlemmaOptimizerRule`.
    pub trace_len: usize,
}

/// Summary from [`run_tpch_smoke_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TpchReport {
    /// Per-query results.
    pub queries: Vec<TpchQueryResult>,
    /// Failures encountered (must be empty).
    pub failures: Vec<ThreeWayFailure>,
}

/// Deterministic xorshift64 pseudo-random number generator (zero external dependencies).
#[derive(Clone, Debug)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        let state = if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        };
        Self { state }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let Ok(bound_u64) = u64::try_from(bound) else {
            return 0;
        };
        usize::try_from(self.next_u64() % bound_u64).unwrap_or(0)
    }

    fn gen_bool(&mut self, num: usize, den: usize) -> bool {
        self.gen_range(den) < num
    }

    fn choose<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() {
            None
        } else {
            items.get(self.gen_range(items.len()))
        }
    }
}

/// Convert Arrow [`RecordBatch`]es into `sqlemma-api` wire JSON rows matching
/// `Api/DataFusionCodec.lean`.
pub fn record_batches_to_wire_rows(
    batches: &[RecordBatch],
) -> Result<Vec<Vec<Value>>, AdapterError> {
    let mut rows = Vec::new();
    for batch in batches {
        let ncols = batch.num_columns();
        for row_idx in 0..batch.num_rows() {
            let mut row = Vec::with_capacity(ncols);
            for col_idx in 0..ncols {
                let col = batch.column(col_idx);
                row.push(array_value_to_wire(col.as_ref(), row_idx)?);
            }
            rows.push(row);
        }
    }
    Ok(rows)
}

#[allow(clippy::wildcard_enum_match_arm)]
fn array_value_to_wire(array: &dyn Array, row: usize) -> Result<Value, AdapterError> {
    if array.is_null(row) {
        return Ok(Value::Null);
    }
    let dt = array.data_type();
    match dt {
        DataType::Boolean => downcast_array::<BooleanArray>(array, dt).map(|a| json!(a.value(row))),
        DataType::Int8 => downcast_array::<Int8Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::Int16 => downcast_array::<Int16Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::Int32 => downcast_array::<Int32Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::Int64 => downcast_array::<Int64Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::UInt8 => downcast_array::<UInt8Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::UInt16 => downcast_array::<UInt16Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::UInt32 => downcast_array::<UInt32Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::UInt64 => downcast_array::<UInt64Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::Float32 => {
            downcast_array::<Float32Array>(array, dt).map(|a| json!(a.value(row).to_bits()))
        }
        DataType::Float64 => {
            downcast_array::<Float64Array>(array, dt).map(|a| json!(a.value(row).to_bits()))
        }
        DataType::Utf8 => downcast_array::<StringArray>(array, dt).map(|a| json!(a.value(row))),
        DataType::LargeUtf8 => {
            downcast_array::<LargeStringArray>(array, dt).map(|a| json!(a.value(row)))
        }
        DataType::Utf8View => {
            downcast_array::<StringViewArray>(array, dt).map(|a| json!(a.value(row)))
        }
        DataType::Decimal128(_, scale) => {
            let arr = downcast_array::<Decimal128Array>(array, dt)?;
            let scale_u = u32::try_from(*scale).map_err(|_| {
                AdapterError::UnsupportedType(format!("negative decimal scale {scale}"))
            })?;
            let coeff = i64::try_from(arr.value(row)).map_err(|_| {
                AdapterError::UnsupportedType(format!(
                    "decimal128 coefficient {} exceeds i64 JSON range",
                    arr.value(row)
                ))
            })?;
            Ok(json!({ "coeff": coeff, "scale": scale_u }))
        }
        DataType::Date32 => downcast_array::<Date32Array>(array, dt).map(|a| json!(a.value(row))),
        DataType::Timestamp(TimeUnit::Second, _) => {
            downcast_array::<TimestampSecondArray>(array, dt).map(|a| json!(a.value(row)))
        }
        DataType::Timestamp(TimeUnit::Millisecond, _) => {
            downcast_array::<TimestampMillisecondArray>(array, dt).map(|a| json!(a.value(row)))
        }
        DataType::Timestamp(TimeUnit::Microsecond, _) => {
            downcast_array::<TimestampMicrosecondArray>(array, dt).map(|a| json!(a.value(row)))
        }
        DataType::Timestamp(TimeUnit::Nanosecond, _) => {
            downcast_array::<TimestampNanosecondArray>(array, dt).map(|a| json!(a.value(row)))
        }
        other => Err(AdapterError::UnsupportedType(other.to_string())),
    }
}

fn downcast_array<'a, T: 'static>(
    array: &'a dyn Array,
    dt: &DataType,
) -> Result<&'a T, AdapterError> {
    array.as_any().downcast_ref::<T>().ok_or_else(|| {
        AdapterError::SchemaMismatch(format!("failed to downcast Arrow array of type {dt}"))
    })
}

/// Canonicalize a cell for bag comparison: unifies distinct `NaN` bit patterns on `float32`/`float64`
/// while preserving all other bit patterns (including `-0.0` vs `+0.0`).
fn canonicalize_cell(cell: &Value, ty: &str) -> Value {
    match ty {
        "float32" => {
            if let Some(bits_u64) = cell.as_u64()
                && let Ok(bits) = u32::try_from(bits_u64)
                && f32::from_bits(bits).is_nan()
            {
                return json!(f32::NAN.to_bits());
            }
            cell.clone()
        }
        "float64" => {
            if let Some(bits) = cell.as_u64()
                && f64::from_bits(bits).is_nan()
            {
                return json!(f64::NAN.to_bits());
            }
            cell.clone()
        }
        _ => cell.clone(),
    }
}

/// Render and sort wire rows for order-insensitive bag comparison.
pub fn canonical_sorted_bag(rows: &[Vec<Value>], wire_schema: &[String]) -> Vec<String> {
    let mut rendered: Vec<String> = rows
        .iter()
        .map(|row| {
            let canon: Vec<Value> = row
                .iter()
                .enumerate()
                .map(|(idx, cell)| {
                    let ty = wire_schema.get(idx).map_or("", String::as_str);
                    canonicalize_cell(cell, ty)
                })
                .collect();
            Value::Array(canon).to_string()
        })
        .collect();
    rendered.sort();
    rendered
}

/// Shared test fixture containing an unoptimized `DataFusion` planning context, a minimal
/// execution context (only `ReplaceDistinctWithAggregate` so `Distinct` can be physically
/// executed), a default-optimized `DataFusion` context, and wire-encoded [`TableData`].
pub struct FuzzFixture {
    /// `DataFusion` context with zero built-in optimizer rules (for unoptimized planning).
    pub raw_ctx: SessionContext,
    /// `DataFusion` context with only `ReplaceDistinctWithAggregate` (required by the physical
    /// planner to execute `LogicalPlan::Distinct` without running algebraic optimizations).
    pub exec_ctx: SessionContext,
    /// `DataFusion` context with default built-in optimizer rules.
    pub default_ctx: SessionContext,
    /// Wire-encoded base tables for `sqlemma-api` `exec`.
    pub tables: Vec<TableData>,
}

fn make_double_i64_udf() -> ScalarUDF {
    let func = Arc::new(|args: &[ColumnarValue]| {
        let Some(first) = args.first() else {
            return Err(datafusion::error::DataFusionError::Plan(
                "double_i64 expects 1 argument".to_owned(),
            ));
        };
        let arr = first.clone().into_array(1)?;
        let Some(ints) = arr.as_any().downcast_ref::<Int64Array>() else {
            return Err(datafusion::error::DataFusionError::Plan(
                "double_i64 expects Int64Array".to_owned(),
            ));
        };
        let out: Int64Array = ints.iter().map(|v| v.map(|n| n.wrapping_mul(2))).collect();
        Ok(ColumnarValue::Array(Arc::new(out) as ArrayRef))
    });
    create_udf(
        "double_i64",
        vec![DataType::Int64],
        DataType::Int64,
        Volatility::Immutable,
        func,
    )
}

fn build_table_and_wire(
    name: &str,
    schema: &Arc<Schema>,
    batches: Vec<RecordBatch>,
) -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let wire_schema: Vec<String> = schema
        .fields()
        .iter()
        .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
        .collect::<Result<Vec<_>, _>>()?;
    let rows = record_batches_to_wire_rows(&batches)?;
    let mem = Arc::new(MemTable::try_new(Arc::clone(schema), vec![batches])?);
    let table_data = TableData {
        name: name.to_owned(),
        schema: wire_schema,
        rows,
    };
    Ok((mem, table_data))
}

fn make_t_ints() -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("i8", DataType::Int8, true),
        Field::new("i16", DataType::Int16, true),
        Field::new("i32", DataType::Int32, true),
        Field::new("i64", DataType::Int64, true),
        Field::new("u8", DataType::UInt8, true),
        Field::new("u16", DataType::UInt16, true),
        Field::new("u32", DataType::UInt32, true),
        Field::new("u64", DataType::UInt64, true),
    ]));
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int8Array::from(vec![
                Some(0),
                Some(1),
                Some(-1),
                Some(1),
                Some(i8::MIN),
                Some(i8::MAX),
                None,
                Some(5),
            ])) as ArrayRef,
            Arc::new(Int16Array::from(vec![
                Some(0),
                Some(1),
                Some(-1),
                Some(1),
                Some(i16::MIN),
                Some(i16::MAX),
                None,
                Some(10),
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![
                Some(0),
                Some(1),
                Some(-1),
                Some(1),
                Some(i32::MIN),
                Some(i32::MAX),
                None,
                Some(42),
            ])) as ArrayRef,
            Arc::new(Int64Array::from(vec![
                Some(0),
                Some(1),
                Some(-1),
                Some(1),
                Some(i64::MIN),
                Some(i64::MAX),
                None,
                Some(100),
            ])) as ArrayRef,
            Arc::new(UInt8Array::from(vec![
                Some(0),
                Some(1),
                Some(2),
                Some(1),
                Some(u8::MIN),
                Some(u8::MAX),
                None,
                Some(7),
            ])) as ArrayRef,
            Arc::new(UInt16Array::from(vec![
                Some(0),
                Some(1),
                Some(2),
                Some(1),
                Some(u16::MIN),
                Some(u16::MAX),
                None,
                Some(14),
            ])) as ArrayRef,
            Arc::new(UInt32Array::from(vec![
                Some(0),
                Some(1),
                Some(2),
                Some(1),
                Some(u32::MIN),
                Some(u32::MAX),
                None,
                Some(28),
            ])) as ArrayRef,
            Arc::new(UInt64Array::from(vec![
                Some(0),
                Some(1),
                Some(2),
                Some(1),
                Some(u64::MIN),
                Some(u64::MAX),
                None,
                Some(56),
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    build_table_and_wire("t_ints", &schema, vec![batch])
}

fn make_t_floats() -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("id", DataType::Int32, true),
        Field::new("f32", DataType::Float32, true),
        Field::new("f64", DataType::Float64, true),
    ]));
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int32Array::from(vec![
                Some(1),
                Some(2),
                Some(3),
                Some(4),
                Some(5),
                Some(6),
                Some(7),
                Some(8),
                Some(9),
                Some(10),
            ])) as ArrayRef,
            Arc::new(Float32Array::from(vec![
                Some(0.0_f32),
                Some(-0.0_f32),
                Some(1.0_f32),
                Some(-1.0_f32),
                Some(1.0_f32),
                Some(f32::INFINITY),
                Some(f32::NEG_INFINITY),
                Some(f32::NAN),
                Some(f32::NAN),
                None,
            ])) as ArrayRef,
            Arc::new(Float64Array::from(vec![
                Some(0.0_f64),
                Some(-0.0_f64),
                Some(1.0_f64),
                Some(-1.0_f64),
                Some(1.0_f64),
                Some(f64::INFINITY),
                Some(f64::NEG_INFINITY),
                Some(f64::NAN),
                Some(f64::NAN),
                None,
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    build_table_and_wire("t_floats", &schema, vec![batch])
}

fn make_t_mixed() -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("k", DataType::Int32, true),
        Field::new("b", DataType::Boolean, true),
        Field::new("s", DataType::Utf8, true),
        Field::new("d", DataType::Decimal128(10, 2), true),
        Field::new("dt", DataType::Date32, true),
        Field::new("ts", DataType::Timestamp(TimeUnit::Nanosecond, None), true),
    ]));
    let dec = Decimal128Array::from(vec![
        Some(0),
        Some(100),
        Some(-250),
        Some(100),
        Some(12345),
        None,
        Some(99999),
    ])
    .with_precision_and_scale(10, 2)
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int32Array::from(vec![
                Some(1),
                Some(2),
                Some(3),
                Some(2),
                Some(4),
                None,
                Some(5),
            ])) as ArrayRef,
            Arc::new(BooleanArray::from(vec![
                Some(true),
                Some(false),
                None,
                Some(false),
                Some(true),
                None,
                Some(false),
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some(""),
                Some("Alpha"),
                Some("beta"),
                Some("Alpha"),
                Some("GAMMA"),
                None,
                Some("delta"),
            ])) as ArrayRef,
            Arc::new(dec) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                Some(0),
                Some(19_000),
                Some(-365),
                Some(19_000),
                Some(20_000),
                None,
                Some(19_500),
            ])) as ArrayRef,
            Arc::new(TimestampNanosecondArray::from(vec![
                Some(0),
                Some(1_000_000_000),
                Some(-5_000_000_000),
                Some(1_000_000_000),
                Some(1_700_000_000_000_000_000),
                None,
                Some(42_000),
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    build_table_and_wire("t_mixed", &schema, vec![batch])
}

fn make_t_right() -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("k", DataType::Int32, true),
        Field::new("v", DataType::Int32, true),
        Field::new("tag", DataType::Utf8, true),
    ]));
    let batch = RecordBatch::try_new(
        Arc::clone(&schema),
        vec![
            Arc::new(Int32Array::from(vec![
                Some(1),
                Some(2),
                Some(2),
                Some(6),
                None,
                Some(3),
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![
                Some(10),
                Some(20),
                Some(25),
                Some(60),
                Some(99),
                None,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("r1"),
                Some("r2a"),
                Some("r2b"),
                Some("unmatched"),
                Some("nullkey"),
                None,
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    build_table_and_wire("t_right", &schema, vec![batch])
}

fn make_t_empty() -> Result<(Arc<MemTable>, TableData), AdapterError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("k", DataType::Int32, true),
        Field::new("v", DataType::Int32, true),
    ]));
    let batch = RecordBatch::new_empty(Arc::clone(&schema));
    build_table_and_wire("t_empty", &schema, vec![batch])
}

/// Build the shared fuzz/differential testing fixture with all 5 seeded tables and `double_i64`.
pub fn build_fuzz_fixture() -> Result<FuzzFixture, AdapterError> {
    let raw_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![])
        .build();
    let raw_ctx = SessionContext::new_with_state(raw_state);
    // Filter out two DataFusion 47 physical optimizer rules in `exec_ctx`:
    // 1. `LimitPushdown`: without logical `EliminateLimit`, pushes `LIMIT 0` into `SortExec`,
    //    which panics in `TopK::try_new` (`assertion failed: k > 0`).
    // 2. `ProjectionPushdown`: unsoundly swaps fallible projections (e.g. `i32 / i32`) below
    //    `FilterExec`, introducing divide-by-zero errors on rows that the filter would discard.
    let exec_phys: Vec<_> = SessionStateBuilder::new()
        .with_default_features()
        .build()
        .physical_optimizers()
        .iter()
        .filter(|r| !matches!(r.name(), "LimitPushdown" | "ProjectionPushdown"))
        .cloned()
        .collect();
    let exec_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![Arc::new(ReplaceDistinctWithAggregate::new())])
        .with_physical_optimizer_rules(exec_phys)
        .build();
    let exec_ctx = SessionContext::new_with_state(exec_state);
    let default_ctx = SessionContext::new();

    let table_specs = [
        ("t_ints", make_t_ints()?),
        ("t_floats", make_t_floats()?),
        ("t_mixed", make_t_mixed()?),
        ("t_right", make_t_right()?),
        ("t_empty", make_t_empty()?),
    ];

    let mut tables = Vec::with_capacity(table_specs.len());
    for (name, (mem, td)) in table_specs {
        let provider: Arc<dyn datafusion::datasource::TableProvider> = mem;
        let _ = raw_ctx.register_table(name, Arc::clone(&provider))?;
        let _ = exec_ctx.register_table(name, Arc::clone(&provider))?;
        let _ = default_ctx.register_table(name, provider)?;
        tables.push(td);
    }

    let udf = make_double_i64_udf();
    raw_ctx.register_udf(udf.clone());
    exec_ctx.register_udf(udf.clone());
    default_ctx.register_udf(udf);

    Ok(FuzzFixture {
        raw_ctx,
        exec_ctx,
        default_ctx,
        tables,
    })
}

/// Hand-crafted boundary matrix covering all 15 Arrow types, arithmetic edge cases, 3VL,
/// empty tables, duplicates, joins, set operations, limits, and opaque barriers.
#[allow(clippy::too_many_lines)]
pub fn boundary_cases() -> Vec<DiffCase> {
    let specs: &[(&str, &str)] = &[
        // All 15 Arrow types
        (
            "all_ints_scan",
            "SELECT i8, i16, i32, i64, u8, u16, u32, u64 FROM t_ints",
        ),
        ("all_floats_scan", "SELECT id, f32, f64 FROM t_floats"),
        ("all_mixed_scan", "SELECT k, b, s, d, dt, ts FROM t_mixed"),
        (
            "int_width_comparisons",
            "SELECT i8, u8, i16, u16, i32, u32, i64, u64 FROM t_ints WHERE i8 >= 0 AND u8 > 0 AND i16 <= 10 AND u16 < 100",
        ),
        (
            "int_safe_arith",
            "SELECT i32 + 1, i32 - 1, i32 * 2 FROM t_ints WHERE i32 > -100 AND i32 < 100",
        ),
        (
            "int_div_mod_safe",
            "SELECT i32 / 2, i32 % 2, u32 / 2, u32 % 2 FROM t_ints WHERE i32 IS NOT NULL AND u32 IS NOT NULL",
        ),
        // Checked integer runtime errors
        (
            "int_div_zero_err",
            "SELECT i32 / 0 FROM t_ints WHERE i32 IS NOT NULL",
        ),
        (
            "int_mod_zero_err",
            "SELECT i32 % 0 FROM t_ints WHERE i32 IS NOT NULL",
        ),
        (
            "int_add_wrapping",
            "SELECT i32 + CAST(1 AS INT) FROM t_ints",
        ),
        ("int_min_div_neg1_err", "SELECT i32 / -1 FROM t_ints"),
        ("int_min_neg_wrapping", "SELECT -i32 FROM t_ints"),
        (
            "uint_sub_underflow_wrapping",
            "SELECT u8 - CAST(1 AS TINYINT UNSIGNED) FROM t_ints",
        ),
        // Float32 & Float64 IEEE-754 / Arrow edge cases
        (
            "float64_div_zero_non_trapping",
            "SELECT id, f64 / 0.0 FROM t_floats",
        ),
        (
            "float32_div_zero_non_trapping",
            "SELECT id, f32 / CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        (
            "float64_zero_div_zero_nan",
            "SELECT id, f64 / f64 FROM t_floats WHERE id <= 4",
        ),
        ("float64_eq_self", "SELECT id, f64 = f64 FROM t_floats"),
        ("float64_ne_self", "SELECT id, f64 <> f64 FROM t_floats"),
        (
            "float64_lt_gt",
            "SELECT id, f64 < 1.0, f64 > 1.0, f64 <= 0.0, f64 >= 0.0 FROM t_floats",
        ),
        (
            "float64_neg_zero_eq_pos_zero",
            "SELECT id FROM t_floats WHERE f64 = 0.0",
        ),
        (
            "float64_is_not_distinct_from",
            "SELECT id, f64 IS NOT DISTINCT FROM f64 FROM t_floats",
        ),
        ("float64_distinct", "SELECT DISTINCT f64 FROM t_floats"),
        ("float32_distinct", "SELECT DISTINCT f32 FROM t_floats"),
        (
            "float64_filter_split_div",
            "SELECT id, f64 FROM t_floats WHERE (f64 / 0.0 > 0.0) AND (id > 0)",
        ),
        (
            "float64_order_limit",
            "SELECT id, f64 FROM t_floats ORDER BY f64 ASC NULLS LAST, id ASC LIMIT 5",
        ),
        // Strings, Decimal128, Date32, Timestamp
        (
            "utf8_concat_cmp",
            "SELECT k, s || '_x' FROM t_mixed WHERE s < 'gamma'",
        ),
        (
            "utf8_upper_lower",
            "SELECT k, UPPER(s), LOWER(s) FROM t_mixed",
        ),
        (
            "decimal128_cmp",
            "SELECT k, d FROM t_mixed WHERE d IS NOT NULL ORDER BY d ASC, k ASC",
        ),
        (
            "date32_cmp",
            "SELECT k, dt FROM t_mixed WHERE dt >= DATE '1970-01-01' OR dt IS NULL",
        ),
        (
            "timestamp_cmp",
            "SELECT k, ts FROM t_mixed WHERE ts IS NOT NULL ORDER BY ts DESC, k ASC",
        ),
        // Casts
        (
            "cast_widening_i32_i64_f64",
            "SELECT CAST(i32 AS BIGINT) AS c_i64, CAST(i32 AS DOUBLE) AS c_f64 FROM t_ints",
        ),
        (
            "cast_narrowing_overflow_err",
            "SELECT CAST(i64 AS TINYINT) FROM t_ints",
        ),
        // 3-valued logic
        (
            "three_vl_and_or_not",
            "SELECT k, b AND TRUE, b OR FALSE, NOT b, b AND FALSE, b OR TRUE FROM t_mixed",
        ),
        (
            "three_vl_is_null",
            "SELECT k FROM t_mixed WHERE (b IS NULL OR b) AND (s IS NOT NULL)",
        ),
        (
            "three_vl_distinct_from",
            "SELECT k FROM t_mixed WHERE b IS NOT DISTINCT FROM FALSE OR k IS DISTINCT FROM 2",
        ),
        (
            "three_vl_case_coalesce",
            "SELECT k, CASE WHEN b THEN 1 ELSE 0 END, COALESCE(k, -1) FROM t_mixed",
        ),
        // Empty tables & duplicates
        ("empty_scan_filter", "SELECT k, v FROM t_empty WHERE k > 0"),
        (
            "empty_distinct_limit",
            "SELECT DISTINCT k FROM t_empty LIMIT 5 OFFSET 1",
        ),
        ("duplicates_preserved", "SELECT k FROM t_mixed"),
        ("duplicates_distinct", "SELECT DISTINCT k FROM t_mixed"),
        // Joins
        (
            "join_inner",
            "SELECT m.k, m.s, r.v FROM t_mixed m INNER JOIN t_right r ON m.k = r.k",
        ),
        (
            "join_left",
            "SELECT m.k, m.s, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k",
        ),
        (
            "join_full",
            "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k",
        ),
        (
            "join_left_null_rejecting",
            "SELECT m.k, r.v FROM t_mixed m LEFT JOIN t_right r ON m.k = r.k WHERE r.v > 10",
        ),
        (
            "join_left_semi_exists",
            "SELECT m.k, m.s FROM t_mixed m WHERE EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        (
            "join_left_anti_not_exists",
            "SELECT m.k, m.s FROM t_mixed m WHERE NOT EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        (
            "join_with_empty",
            "SELECT m.k, e.v FROM t_mixed m LEFT JOIN t_empty e ON m.k = e.k",
        ),
        // Set operations & limits
        (
            "union_all_basic",
            "SELECT k FROM t_mixed WHERE TRUE UNION ALL SELECT k FROM t_right WHERE TRUE",
        ),
        (
            "union_all_empty",
            "SELECT k FROM t_mixed UNION ALL SELECT k FROM t_empty",
        ),
        (
            "order_limit_offset",
            "SELECT k, v FROM t_right ORDER BY k ASC NULLS LAST, v ASC NULLS LAST LIMIT 3 OFFSET 1",
        ),
        (
            "order_limit_zero",
            "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k ASC NULLS LAST LIMIT 0",
        ),
        (
            "order_limit_zero_offset",
            "SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v ASC NULLS LAST LIMIT 0 OFFSET 1",
        ),
        (
            "order_desc_nulls_first",
            "SELECT k, v FROM t_right ORDER BY k DESC NULLS FIRST, v DESC NULLS LAST LIMIT 4 OFFSET 1",
        ),
        (
            "float64_order_desc_nulls_first",
            "SELECT id, f64 FROM t_floats ORDER BY f64 DESC NULLS FIRST, id ASC LIMIT 6 OFFSET 1",
        ),
        (
            "float32_order_asc_nulls_first",
            "SELECT id, f32 FROM t_floats ORDER BY f32 ASC NULLS FIRST, id ASC LIMIT 6",
        ),
        // IS DISTINCT FROM / IS NOT DISTINCT FROM on floats & NULLs
        (
            "float64_is_distinct_from_self",
            "SELECT id, f64 IS DISTINCT FROM f64 FROM t_floats",
        ),
        (
            "float64_is_not_distinct_from_zero",
            "SELECT id, f64 IS NOT DISTINCT FROM 0.0, f64 IS DISTINCT FROM -0.0 FROM t_floats",
        ),
        (
            "float64_is_not_distinct_from_null",
            "SELECT id, f64 IS NOT DISTINCT FROM CAST(NULL AS DOUBLE), f64 IS DISTINCT FROM CAST(NULL AS DOUBLE) FROM t_floats",
        ),
        (
            "float32_is_not_distinct_from",
            "SELECT id, f32 IS NOT DISTINCT FROM f32, f32 IS DISTINCT FROM CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        // Float32 arithmetic & comparisons
        (
            "float32_arith",
            "SELECT id, f32 + CAST(1.0 AS FLOAT), f32 - CAST(0.5 AS FLOAT), f32 * CAST(2.0 AS FLOAT), -f32 FROM t_floats",
        ),
        (
            "float32_cmp",
            "SELECT id, f32 = f32, f32 <> f32, f32 < CAST(1.0 AS FLOAT), f32 >= CAST(0.0 AS FLOAT) FROM t_floats",
        ),
        // LEFT SEMI / LEFT ANTI / FULL OUTER joins with WHERE
        (
            "join_left_semi_where",
            "SELECT m.k, m.s FROM t_mixed m WHERE m.k IS NOT NULL AND EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k AND r.v > 10)",
        ),
        (
            "join_left_anti_where",
            "SELECT m.k, m.s FROM t_mixed m WHERE m.b IS NOT NULL AND NOT EXISTS (SELECT 1 FROM t_right r WHERE r.k = m.k)",
        ),
        (
            "join_full_where_null_reject",
            "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m FULL OUTER JOIN t_right r ON m.k = r.k WHERE m.k > 1 AND r.v IS NOT NULL",
        ),
        // CASE WHEN / COALESCE / NULLIF
        (
            "case_when_multi_branch",
            "SELECT k, CASE WHEN k IS NULL THEN -1 WHEN k > 2 THEN k * 10 ELSE k END FROM t_mixed",
        ),
        (
            "coalesce_nullif",
            "SELECT k, COALESCE(NULLIF(k, 2), -99), NULLIF(s, 'Alpha') FROM t_mixed",
        ),
        (
            "nullif_floats",
            "SELECT id, NULLIF(f64, 0.0), COALESCE(f64, -1.0) FROM t_floats",
        ),
        // Decimal128 arithmetic & comparisons
        (
            "decimal128_arith",
            "SELECT k, d + d, d - d, -d FROM t_mixed WHERE d IS NOT NULL",
        ),
        (
            "decimal128_mul_div",
            "SELECT k, d * d, d / CAST(2.00 AS DECIMAL(10, 2)) FROM t_mixed WHERE d IS NOT NULL",
        ),
        (
            "decimal128_pred_filter",
            "SELECT k, d FROM t_mixed WHERE d > CAST(0.00 AS DECIMAL(10, 2)) AND d <= CAST(123.45 AS DECIMAL(10, 2))",
        ),
        // Date32 & Timestamp range comparisons
        (
            "date32_range_order",
            "SELECT k, dt FROM t_mixed WHERE dt > DATE '1969-01-01' AND dt < DATE '2025-01-01' ORDER BY dt DESC NULLS FIRST, k ASC",
        ),
        (
            "timestamp_range_cmp",
            "SELECT k, ts FROM t_mixed WHERE ts >= TIMESTAMP '1970-01-01 00:00:00' OR ts IS NULL ORDER BY ts ASC NULLS FIRST, k ASC",
        ),
        // CAST chains
        (
            "cast_chain_ints",
            "SELECT CAST(CAST(i8 AS SMALLINT) AS BIGINT), CAST(CAST(u8 AS INT UNSIGNED) AS DOUBLE) FROM t_ints",
        ),
        (
            "cast_chain_floats",
            "SELECT id, CAST(CAST(f32 AS DOUBLE) AS FLOAT) FROM t_floats WHERE f32 IS NOT NULL",
        ),
        // String ops (UPPER / LOWER / ||)
        (
            "utf8_nested_ops",
            "SELECT k, UPPER(s || '_end'), LOWER(UPPER(s)) FROM t_mixed WHERE LOWER(s) >= 'alpha'",
        ),
        // Nested UNION ALL + Filter pushdown
        (
            "union_all_filter_pushdown",
            "SELECT k FROM (SELECT k FROM t_mixed UNION ALL SELECT k FROM t_right) u WHERE k > 1 AND TRUE",
        ),
        (
            "union_all_nested_three_way",
            "SELECT k FROM (SELECT k FROM t_mixed UNION ALL SELECT k FROM t_right UNION ALL SELECT k FROM t_empty) u WHERE k IS NOT NULL",
        ),
        // Opaque barriers (ScalarUDF & Aggregate / Window)
        (
            "opaque_udf_filter",
            "SELECT i64, double_i64(i64) FROM t_ints WHERE i64 > 0 AND TRUE",
        ),
        (
            "opaque_aggregate",
            "SELECT k, COUNT(v), SUM(v), MIN(v), MAX(v) FROM t_right WHERE v IS NOT NULL AND TRUE GROUP BY k",
        ),
        (
            "opaque_window",
            "SELECT k, v, ROW_NUMBER() OVER (PARTITION BY k ORDER BY v ASC NULLS LAST) FROM t_right WHERE k IS NOT NULL",
        ),
    ];

    specs
        .iter()
        .map(|(name, sql)| DiffCase {
            name: (*name).to_owned(),
            sql: (*sql).to_owned(),
        })
        .collect()
}

fn gen_int_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_bool(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => {
                const SMALL_INTS: &[&str] = &["-2", "-1", "0", "1", "2"];
                rng.choose(SMALL_INTS).copied().unwrap_or("0").to_owned()
            }
            _ => "CAST(NULL AS INT)".to_owned(),
        };
    }
    let lhs = gen_int_expr(rng, col, depth - 1);
    let rhs = gen_int_expr(rng, col, depth - 1);
    match rng.gen_range(5) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        3 => format!("({lhs} / {rhs})"),
        _ => format!("({lhs} % {rhs})"),
    }
}

fn gen_float_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_bool(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => match rng.gen_range(4) {
                0 => "0.0".to_owned(),
                1 => "-0.0".to_owned(),
                2 => "1.0".to_owned(),
                _ => "-2.5".to_owned(),
            },
            _ => "CAST(NULL AS DOUBLE)".to_owned(),
        };
    }
    let lhs = gen_float_expr(rng, col, depth - 1);
    let rhs = gen_float_expr(rng, col, depth - 1);
    match rng.gen_range(4) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_f32_expr(rng: &mut Rng, col: &str, depth: usize) -> String {
    if depth == 0 || rng.gen_bool(1, 2) {
        return match rng.gen_range(5) {
            0..=2 => col.to_owned(),
            3 => match rng.gen_range(4) {
                0 => "CAST(0.0 AS FLOAT)".to_owned(),
                1 => "CAST(-0.0 AS FLOAT)".to_owned(),
                2 => "CAST(1.0 AS FLOAT)".to_owned(),
                _ => "CAST(-2.5 AS FLOAT)".to_owned(),
            },
            _ => "CAST(NULL AS FLOAT)".to_owned(),
        };
    }
    let lhs = gen_f32_expr(rng, col, depth - 1);
    let rhs = gen_f32_expr(rng, col, depth - 1);
    match rng.gen_range(4) {
        0 => format!("({lhs} + {rhs})"),
        1 => format!("({lhs} - {rhs})"),
        2 => format!("({lhs} * {rhs})"),
        _ => format!("({lhs} / {rhs})"),
    }
}

fn gen_cmp_op(rng: &mut Rng) -> &'static str {
    const OPS: &[&str] = &[
        "=",
        "<>",
        "<",
        "<=",
        ">",
        ">=",
        "IS NOT DISTINCT FROM",
        "IS DISTINCT FROM",
    ];
    rng.choose(OPS).copied().unwrap_or("=")
}

fn gen_pred_for_table(rng: &mut Rng, table: &str, depth: usize) -> String {
    if depth > 0 && rng.gen_bool(1, 2) {
        return match rng.gen_range(3) {
            0 => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                let b = gen_pred_for_table(rng, table, depth - 1);
                format!("({a} AND {b})")
            }
            1 => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                let b = gen_pred_for_table(rng, table, depth - 1);
                format!("({a} OR {b})")
            }
            _ => {
                let a = gen_pred_for_table(rng, table, depth - 1);
                format!("(NOT ({a}))")
            }
        };
    }

    match table {
        "t_ints" => match rng.gen_range(7) {
            0 => "TRUE".to_owned(),
            1 => "FALSE".to_owned(),
            2 => "i32 IS NULL".to_owned(),
            3 => "i32 IS NOT NULL".to_owned(),
            4 => {
                const SMALL_INTS: &[&str] = &["-2", "-1", "0", "1", "2"];
                let lit = rng.choose(SMALL_INTS).copied().unwrap_or("0");
                format!("(i32 {} {lit})", gen_cmp_op(rng))
            }
            5 => {
                let e = gen_int_expr(rng, "i32", 1);
                format!("({e} {} 0)", gen_cmp_op(rng))
            }
            _ => format!("(i64 {} 1)", gen_cmp_op(rng)),
        },
        "t_floats" => match rng.gen_range(11) {
            0 => "TRUE".to_owned(),
            1 => "f64 IS NULL".to_owned(),
            2 => "f64 IS NOT NULL".to_owned(),
            3 => format!("(f64 {} 0.0)", gen_cmp_op(rng)),
            4 => format!("(f64 {} f64)", gen_cmp_op(rng)),
            5 => {
                let e = gen_float_expr(rng, "f64", 1);
                format!("({e} {} 1.0)", gen_cmp_op(rng))
            }
            6 => format!("(f32 {} CAST(0.0 AS FLOAT))", gen_cmp_op(rng)),
            7 => format!("(f32 {} f32)", gen_cmp_op(rng)),
            8 => {
                let e = gen_f32_expr(rng, "f32", 1);
                format!("({e} {} CAST(1.0 AS FLOAT))", gen_cmp_op(rng))
            }
            9 => "(f32 IS NOT DISTINCT FROM CAST(-0.0 AS FLOAT))".to_owned(),
            _ => format!("(id {} 5)", gen_cmp_op(rng)),
        },
        "t_mixed" => match rng.gen_range(13) {
            0 => "b".to_owned(),
            1 => "NOT b".to_owned(),
            2 => "b IS NULL".to_owned(),
            3 => "s IS NOT NULL".to_owned(),
            4 => format!("(k {} {})", gen_cmp_op(rng), rng.gen_range(6)),
            5 => format!("(s {} 'beta')", gen_cmp_op(rng)),
            6 => "((s || '!') > 'A')".to_owned(),
            7 => format!("(LOWER(s) {} 'beta')", gen_cmp_op(rng)),
            8 => format!("(UPPER(s) {} 'ALPHA')", gen_cmp_op(rng)),
            9 => format!("(d {} CAST(1.00 AS DECIMAL(10, 2)))", gen_cmp_op(rng)),
            10 => format!("(dt {} DATE '1970-01-01')", gen_cmp_op(rng)),
            11 => format!("(ts {} TIMESTAMP '1970-01-01 00:00:00')", gen_cmp_op(rng)),
            _ => format!("(b {} TRUE)", gen_cmp_op(rng)),
        },
        "t_right" => match rng.gen_range(6) {
            0 => "k IS NOT NULL".to_owned(),
            1 => "v IS NULL".to_owned(),
            2 => format!("(k {} {})", gen_cmp_op(rng), rng.gen_range(6)),
            3 => format!("(v {} 20)", gen_cmp_op(rng)),
            4 => format!("(tag {} 'r2a')", gen_cmp_op(rng)),
            _ => "TRUE".to_owned(),
        },
        _ => match rng.gen_range(4) {
            0 => "k IS NULL".to_owned(),
            1 => format!("(k {} 1)", gen_cmp_op(rng)),
            2 => "TRUE".to_owned(),
            _ => "FALSE".to_owned(),
        },
    }
}

#[allow(clippy::too_many_lines)]
fn gen_single_fuzz_query(rng: &mut Rng) -> String {
    const TABLES: &[&str] = &["t_ints", "t_floats", "t_mixed", "t_right", "t_empty"];
    match rng.gen_range(13) {
        // 0: Filter(Scan)
        0 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_mixed");
            let pred = gen_pred_for_table(rng, tbl, 2);
            let cols = default_select_cols(tbl);
            format!("SELECT {cols} FROM {tbl} WHERE {pred}")
        }
        // 1: Stacked Filters
        1 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_ints");
            let p1 = gen_pred_for_table(rng, tbl, 1);
            let p2 = gen_pred_for_table(rng, tbl, 1);
            let cols = default_select_cols(tbl);
            format!("SELECT {cols} FROM (SELECT * FROM {tbl} WHERE {p1}) AS sub WHERE {p2}")
        }
        // 2: Project with expressions (int, float64, float32, utf8, decimal128)
        2 => match rng.gen_range(5) {
            0 => {
                let e1 = gen_int_expr(rng, "i32", 1);
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                format!("SELECT i32, {e1} AS c1 FROM t_ints WHERE {pred}")
            }
            1 => {
                let e1 = gen_float_expr(rng, "f64", 1);
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!("SELECT id, {e1} AS c1 FROM t_floats WHERE {pred}")
            }
            2 => {
                let e1 = gen_f32_expr(rng, "f32", 1);
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!("SELECT id, {e1} AS c1 FROM t_floats WHERE {pred}")
            }
            3 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, s || '_sfx' AS c1, UPPER(s) AS c2, LOWER(s) AS c3 FROM t_mixed WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!("SELECT k, d + d AS c1, d - d AS c2, -d AS c3 FROM t_mixed WHERE {pred}")
            }
        },
        // 3: Distinct
        3 => {
            let tbl = rng.choose(TABLES).copied().unwrap_or("t_floats");
            let pred = gen_pred_for_table(rng, tbl, 1);
            let cols = default_select_cols(tbl);
            format!("SELECT DISTINCT {cols} FROM {tbl} WHERE {pred}")
        }
        // 4: Join (INNER / LEFT / FULL) + WHERE
        4 => {
            let join_kw = match rng.gen_range(3) {
                0 => "INNER JOIN",
                1 => "LEFT JOIN",
                _ => "FULL OUTER JOIN",
            };
            let post_pred = match rng.gen_range(5) {
                0 => "TRUE".to_owned(),
                1 => "r.v IS NOT NULL".to_owned(),
                2 => "m.k > 1".to_owned(),
                3 => "(r.v > 15 AND m.b IS NOT NULL)".to_owned(),
                _ => "(m.k IS NULL OR r.v IS NULL)".to_owned(),
            };
            format!(
                "SELECT m.k AS mk, r.k AS rk, r.v FROM t_mixed m {join_kw} t_right r ON m.k = r.k WHERE {post_pred}"
            )
        }
        // 5: LEFT SEMI (EXISTS) / LEFT ANTI (NOT EXISTS) + WHERE
        5 => {
            let kw = if rng.gen_bool(1, 2) {
                "EXISTS"
            } else {
                "NOT EXISTS"
            };
            let outer_pred = gen_pred_for_table(rng, "t_mixed", 1);
            let inner_pred = match rng.gen_range(3) {
                0 => "r.k = m.k".to_owned(),
                1 => "r.k = m.k AND r.v > 10".to_owned(),
                _ => "r.k = m.k AND r.tag IS NOT NULL".to_owned(),
            };
            format!(
                "SELECT m.k, m.s FROM t_mixed m WHERE ({outer_pred}) AND {kw} (SELECT 1 FROM t_right r WHERE {inner_pred})"
            )
        }
        // 6: UNION ALL (including nested UNION ALL + outer Filter pushdown)
        6 => {
            let p1 = gen_pred_for_table(rng, "t_mixed", 1);
            let p2 = gen_pred_for_table(rng, "t_right", 1);
            match rng.gen_range(3) {
                0 => format!(
                    "SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2}"
                ),
                1 => format!(
                    "SELECT k FROM (SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2}) u WHERE k > 1 AND k IS NOT NULL"
                ),
                _ => format!(
                    "SELECT k FROM (SELECT k FROM t_mixed WHERE {p1} UNION ALL SELECT k FROM t_right WHERE {p2} UNION ALL SELECT k FROM t_empty) u WHERE k IS DISTINCT FROM 2"
                ),
            }
        }
        // 7: ORDER BY ... NULLS FIRST/LAST + LIMIT / OFFSET across types
        7 => {
            let lim = rng.gen_range(5);
            let off = rng.gen_range(3);
            let dir = if rng.gen_bool(1, 2) { "ASC" } else { "DESC" };
            let nulls = if rng.gen_bool(1, 2) {
                "NULLS FIRST"
            } else {
                "NULLS LAST"
            };
            match rng.gen_range(3) {
                0 => {
                    let pred = gen_pred_for_table(rng, "t_right", 1);
                    format!(
                        "SELECT k, v FROM t_right WHERE {pred} ORDER BY k {dir} {nulls}, v ASC NULLS LAST LIMIT {lim} OFFSET {off}"
                    )
                }
                1 => {
                    let pred = gen_pred_for_table(rng, "t_floats", 1);
                    let col = if rng.gen_bool(1, 2) { "f64" } else { "f32" };
                    format!(
                        "SELECT id, {col} FROM t_floats WHERE {pred} ORDER BY {col} {dir} {nulls}, id ASC LIMIT {lim} OFFSET {off}"
                    )
                }
                _ => {
                    let pred = gen_pred_for_table(rng, "t_mixed", 1);
                    let col = match rng.gen_range(3) {
                        0 => "d",
                        1 => "dt",
                        _ => "ts",
                    };
                    format!(
                        "SELECT k, {col} FROM t_mixed WHERE {pred} ORDER BY {col} {dir} {nulls}, k ASC LIMIT {lim} OFFSET {off}"
                    )
                }
            }
        }
        // 8: CASE WHEN / COALESCE / NULLIF
        8 => match rng.gen_range(3) {
            0 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, CASE WHEN b THEN k ELSE CAST(-1 AS INT) END AS c1, COALESCE(k, CAST(0 AS INT)) AS c2 FROM t_mixed WHERE {pred}"
                )
            }
            1 => {
                let pred = gen_pred_for_table(rng, "t_mixed", 1);
                format!(
                    "SELECT k, NULLIF(k, 2) AS c1, COALESCE(NULLIF(s, 'Alpha'), 'fallback') AS c2 FROM t_mixed WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!(
                    "SELECT id, NULLIF(f64, 0.0) AS c1, COALESCE(f64, -1.0) AS c2 FROM t_floats WHERE {pred}"
                )
            }
        },
        // 9: CAST chains
        9 => match rng.gen_range(3) {
            0 => {
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                format!(
                    "SELECT CAST(CAST(i8 AS SMALLINT) AS BIGINT) AS c1, CAST(CAST(u8 AS INT UNSIGNED) AS DOUBLE) AS c2 FROM t_ints WHERE {pred}"
                )
            }
            1 => {
                let pred = gen_pred_for_table(rng, "t_floats", 1);
                format!(
                    "SELECT id, CAST(CAST(f32 AS DOUBLE) AS FLOAT) AS c1 FROM t_floats WHERE {pred}"
                )
            }
            _ => {
                let pred = gen_pred_for_table(rng, "t_ints", 1);
                format!(
                    "SELECT i32, CAST(CAST(i16 AS INT) AS DOUBLE) AS c1 FROM t_ints WHERE {pred}"
                )
            }
        },
        // 10: IS DISTINCT FROM / IS NOT DISTINCT FROM on floats & NULLs
        10 => {
            let op = if rng.gen_bool(1, 2) {
                "IS DISTINCT FROM"
            } else {
                "IS NOT DISTINCT FROM"
            };
            let rhs = match rng.gen_range(4) {
                0 => "0.0",
                1 => "-0.0",
                2 => "f64",
                _ => "CAST(NULL AS DOUBLE)",
            };
            let pred = gen_pred_for_table(rng, "t_floats", 1);
            format!("SELECT id, f64 {op} {rhs} AS cmp FROM t_floats WHERE {pred}")
        }
        // 11: GROUP BY + Aggregate (opaquePlan barrier)
        11 => {
            let pred = gen_pred_for_table(rng, "t_right", 1);
            let agg = match rng.gen_range(4) {
                0 => "COUNT(v)",
                1 => "SUM(v)",
                2 => "MIN(v)",
                _ => "MAX(v)",
            };
            format!("SELECT k, {agg} AS a FROM t_right WHERE {pred} GROUP BY k")
        }
        // 12: ScalarUDF (opaqueOp barrier)
        _ => {
            let pred = gen_pred_for_table(rng, "t_ints", 1);
            format!("SELECT i64, double_i64(i64) AS d FROM t_ints WHERE {pred}")
        }
    }
}

fn default_select_cols(table: &str) -> &'static str {
    match table {
        "t_ints" => "i32, i64",
        "t_floats" => "id, f64",
        "t_mixed" => "k, b, s",
        _ => "k, v",
    }
}

/// Generate `count` deterministic SQL queries from `seed`.
pub fn generate_fuzz_cases(seed: u64, count: usize) -> Vec<DiffCase> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for idx in 0..count {
        let sql = gen_single_fuzz_query(&mut rng);
        cases.push(DiffCase {
            name: format!("fuzz_s{seed}_{idx}"),
            sql,
        });
    }
    cases
}

fn plan_has_opaque(plan: &PlanJson) -> bool {
    value_has_opaque(plan.as_value())
}

fn value_has_opaque(v: &Value) -> bool {
    match v {
        Value::Object(map) => {
            if map.contains_key("opaquePlan") || map.contains_key("opaqueOp") {
                return true;
            }
            map.values().any(value_has_opaque)
        }
        Value::Array(items) => items.iter().any(value_has_opaque),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

async fn execute_df_plan(
    ctx: &SessionContext,
    plan: datafusion::logical_expr::LogicalPlan,
) -> Result<Vec<Vec<Value>>, String> {
    let df = ctx
        .execute_logical_plan(plan)
        .await
        .map_err(|e| e.to_string())?;
    let batches = df.collect().await.map_err(|e| e.to_string())?;
    record_batches_to_wire_rows(&batches).map_err(|e| e.to_string())
}

/// Returns `true` if `plan` contains a short-circuiting construct (`and`, `or`, `limit`, `join`)
/// where `SPEC.md §6.3` evaluates strictly while `DataFusion`'s physical engine may short-circuit
/// a runtime error.
fn plan_may_short_circuit_error(v: &Value) -> bool {
    match v {
        Value::Object(map) => {
            if map.contains_key("and")
                || map.contains_key("or")
                || map.contains_key("limit")
                || map.contains_key("join")
            {
                return true;
            }
            map.values().any(plan_may_short_circuit_error)
        }
        Value::Array(items) => items.iter().any(plan_may_short_circuit_error),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

/// Run the 3-way oracle over `cases` reusing a single `sqlemma-api --dialect datafusion` process:
///
/// 1. **Semantics:** Live unoptimized `DataFusion` vs Lean `DataFusion` `exec`.
/// 2. **Rewrite soundness:** Live unoptimized `DataFusion` vs [`SqlemmaOptimizerRule`] at both
///    `Guarantee::Equiv` and `Guarantee::RefinesRemoveErr`.
/// 3. **`errorFree` soundness:** Whenever `exec` or `normalize` reports `error_free == true` on
///    an opaque-free plan, live `DataFusion` must not raise a runtime error.
#[allow(clippy::too_many_lines)]
pub async fn run_three_way_suite(
    api_bin: &Path,
    cases: &[DiffCase],
    fuel: u64,
) -> Result<ThreeWayReport, AdapterError> {
    let fixture = build_fuzz_fixture()?;
    let mut client = Client::spawn_with_dialect(api_bin, "datafusion")?;
    let mut report = ThreeWayReport {
        total: cases.len(),
        ..ThreeWayReport::default()
    };

    for case in cases {
        let unoptimized = match fixture.raw_ctx.state().create_logical_plan(&case.sql).await {
            Ok(p) => p,
            Err(err) => {
                report.plan_skipped += 1;
                report
                    .plan_skipped_cases
                    .push(format!("{} (plan): {err}", case.name));
                continue;
            }
        };
        report.planned += 1;

        let wire_schema: Vec<String> = match unoptimized
            .schema()
            .fields()
            .iter()
            .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
            .collect()
        {
            Ok(s) => s,
            Err(err) => {
                report.plan_skipped += 1;
                report
                    .plan_skipped_cases
                    .push(format!("{} (schema): {err}", case.name));
                continue;
            }
        };

        let df_raw = execute_df_plan(&fixture.exec_ctx, unoptimized.clone()).await;

        let mut ctx = TranslationContext::new();
        let lowered = lower_plan(&mut ctx, &unoptimized);
        if let Ok((plan_json, _constraints)) = lowered {
            let has_opaque = plan_has_opaque(&plan_json);

            // Check 1: Live DataFusion vs Lean DataFusion `exec`
            match client.exec(&fixture.tables, &plan_json)? {
                ExecOutcome::OpaqueOp { .. } => {
                    report.exec_opaque_skipped += 1;
                }
                ExecOutcome::Ok {
                    rows: lean_rows,
                    error_free,
                } => {
                    report.exec_checked += 1;
                    if error_free && !has_opaque {
                        report.error_free_checked += 1;
                        if let Err(err) = &df_raw {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.sql.clone(),
                                check: "errorFree(exec)".to_owned(),
                                detail: format!(
                                    "Lean reported error_free=true, but DataFusion errored: {err}"
                                ),
                            });
                        }
                    }
                    match &df_raw {
                        Ok(df_rows) => {
                            let df_bag = canonical_sorted_bag(df_rows, &wire_schema);
                            let lean_bag = canonical_sorted_bag(&lean_rows, &wire_schema);
                            if df_bag != lean_bag {
                                report.failures.push(ThreeWayFailure {
                                    case_name: case.name.clone(),
                                    sql: case.sql.clone(),
                                    check: "exec".to_owned(),
                                    detail: format!(
                                        "bag mismatch:\n  df:   {df_bag:?}\n  lean: {lean_bag:?}"
                                    ),
                                });
                            }
                        }
                        Err(err) => {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.sql.clone(),
                                check: "exec".to_owned(),
                                detail: format!(
                                    "Lean exec returned {} rows, but DataFusion errored: {err}",
                                    lean_rows.len()
                                ),
                            });
                        }
                    }
                }
                ExecOutcome::RuntimeError { error_free } => {
                    report.exec_checked += 1;
                    if error_free && !has_opaque {
                        report.failures.push(ThreeWayFailure {
                            case_name: case.name.clone(),
                            sql: case.sql.clone(),
                            check: "errorFree(exec)".to_owned(),
                            detail: "Lean exec returned RuntimeError with error_free=true"
                                .to_owned(),
                        });
                    }
                    if let Ok(df_rows) = &df_raw {
                        if plan_may_short_circuit_error(plan_json.as_value()) {
                            report.exec_strict_error_diffs += 1;
                        } else {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.sql.clone(),
                                check: "exec".to_owned(),
                                detail: format!(
                                    "Lean exec returned RuntimeError, but DataFusion succeeded with {} rows",
                                    df_rows.len()
                                ),
                            });
                        }
                    }
                }
                ExecOutcome::OutOfFuel { .. } => {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "exec".to_owned(),
                        detail: "Lean exec returned OutOfFuel".to_owned(),
                    });
                }
            }
        }

        // Check 2a: SqlemmaOptimizerRule at Guarantee::Equiv
        let equiv_opt = match SqlemmaOptimizerRule::optimize_with_client(
            &mut client,
            &unoptimized,
            Guarantee::Equiv,
            fuel,
        ) {
            Ok(opt) => opt,
            Err(err) => {
                report.failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.sql.clone(),
                    check: "equiv(optimize)".to_owned(),
                    detail: format!("optimize_with_client failed: {err}"),
                });
                None
            }
        };
        if let Some((rebuilt, norm, changed)) = equiv_opt {
            report.equiv_checked += 1;
            if changed {
                report.equiv_rewritten += 1;
            }
            let rebuilt_display = rebuilt.display_indent().to_string();
            let df_opt = if changed {
                execute_df_plan(&fixture.exec_ctx, rebuilt).await
            } else {
                df_raw.clone()
            };

            if norm.analyses.error_free && !plan_has_opaque(&norm.plan) {
                report.error_free_checked += 1;
                if let Err(err) = &df_opt {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "errorFree(equiv)".to_owned(),
                        detail: format!(
                            "normalize(Equiv) reported error_free=true, but DataFusion errored: {err}"
                        ),
                    });
                }
            }

            match (&df_raw, &df_opt) {
                (Ok(raw_rows), Ok(opt_rows)) => {
                    let raw_bag = canonical_sorted_bag(raw_rows, &wire_schema);
                    let opt_bag = canonical_sorted_bag(opt_rows, &wire_schema);
                    if raw_bag != opt_bag {
                        report.failures.push(ThreeWayFailure {
                            case_name: case.name.clone(),
                            sql: case.sql.clone(),
                            check: "equiv".to_owned(),
                            detail: format!(
                                "bag mismatch after Equiv rewrite:\n  raw: {raw_bag:?}\n  opt: {opt_bag:?}"
                            ),
                        });
                    }
                }
                (Err(_), Err(_)) => {}
                (Ok(raw_rows), Err(err)) => {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "equiv".to_owned(),
                        detail: format!(
                            "raw succeeded ({} rows), but Equiv-rewritten plan errored: {err}\n  rebuilt:\n{rebuilt_display}",
                            raw_rows.len()
                        ),
                    });
                }
                (Err(err), Ok(opt_rows)) => {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "equiv".to_owned(),
                        detail: format!(
                            "raw errored ({err}), but Equiv-rewritten plan succeeded ({} rows)",
                            opt_rows.len()
                        ),
                    });
                }
            }
        }

        // Check 2b: SqlemmaOptimizerRule at Guarantee::RefinesRemoveErr
        let refines_opt = match SqlemmaOptimizerRule::optimize_with_client(
            &mut client,
            &unoptimized,
            Guarantee::RefinesRemoveErr,
            fuel,
        ) {
            Ok(opt) => opt,
            Err(err) => {
                report.failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.sql.clone(),
                    check: "refinesRemoveErr(optimize)".to_owned(),
                    detail: format!("optimize_with_client failed: {err}"),
                });
                None
            }
        };
        if let Some((rebuilt, norm, changed)) = refines_opt {
            report.refines_checked += 1;
            if changed {
                report.refines_rewritten += 1;
            }
            let rebuilt_display = rebuilt.display_indent().to_string();
            let df_opt = if changed {
                execute_df_plan(&fixture.exec_ctx, rebuilt).await
            } else {
                df_raw.clone()
            };

            if norm.analyses.error_free && !plan_has_opaque(&norm.plan) {
                report.error_free_checked += 1;
                if let Err(err) = &df_opt {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "errorFree(refinesRemoveErr)".to_owned(),
                        detail: format!(
                            "normalize(RefinesRemoveErr) reported error_free=true, but DataFusion errored: {err}"
                        ),
                    });
                }
            }

            if let Ok(raw_rows) = &df_raw {
                match &df_opt {
                    Ok(opt_rows) => {
                        let raw_bag = canonical_sorted_bag(raw_rows, &wire_schema);
                        let opt_bag = canonical_sorted_bag(opt_rows, &wire_schema);
                        if raw_bag != opt_bag {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.sql.clone(),
                                check: "refinesRemoveErr".to_owned(),
                                detail: format!(
                                    "bag mismatch after RefinesRemoveErr rewrite:\n  raw: {raw_bag:?}\n  opt: {opt_bag:?}"
                                ),
                            });
                        }
                    }
                    Err(err) => {
                        report.failures.push(ThreeWayFailure {
                            case_name: case.name.clone(),
                            sql: case.sql.clone(),
                            check: "refinesRemoveErr".to_owned(),
                            detail: format!(
                                "raw succeeded ({} rows), but RefinesRemoveErr-rewritten plan errored: {err}\n  rebuilt:\n{rebuilt_display}",
                                raw_rows.len()
                            ),
                        });
                    }
                }
            }
        }
    }

    Ok(report)
}

/// Run `DataFusion`'s built-in optimizer on each case and validate `(unoptimized, df_optimized)`
/// using [`TranslationValidator`].
pub async fn run_builtin_validator_suite(
    api_bin: &Path,
    cases: &[DiffCase],
    fuel: u64,
) -> Result<ValidatorReport, AdapterError> {
    let fixture = build_fuzz_fixture()?;
    let mut validator = TranslationValidator::spawn(api_bin, fuel)?;
    let mut report = ValidatorReport {
        total: cases.len(),
        ..ValidatorReport::default()
    };

    for case in cases {
        let Ok(unoptimized) = fixture.raw_ctx.state().create_logical_plan(&case.sql).await else {
            report.plan_skipped += 1;
            continue;
        };
        let Ok(df_optimized) = fixture.default_ctx.state().optimize(&unoptimized) else {
            report.plan_skipped += 1;
            continue;
        };
        report.planned += 1;

        match validator.check_equiv(&unoptimized, &df_optimized) {
            Ok(vr) => {
                report.validated += 1;
                match vr.result {
                    EquivResult::Equal => report.equal += 1,
                    EquivResult::Unknown => report.unknown += 1,
                }
            }
            Err(AdapterError::UnsupportedType(_) | AdapterError::UnsupportedExpr(_)) => {
                report.unsupported_skipped += 1;
            }
            Err(err) => {
                report.errors.push(format!("{}: {err}", case.name));
            }
        }
    }

    Ok(report)
}

#[allow(clippy::too_many_lines)]
fn register_tpch_tables(ctx: &SessionContext) -> Result<(), AdapterError> {
    // region (5 rows)
    let region_schema = Arc::new(Schema::new(vec![
        Field::new("r_regionkey", DataType::Int32, false),
        Field::new("r_name", DataType::Utf8, false),
    ]));
    let region_batch = RecordBatch::try_new(
        Arc::clone(&region_schema),
        vec![
            Arc::new(Int32Array::from(vec![0, 1, 2, 3, 4])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "AFRICA",
                "AMERICA",
                "ASIA",
                "EUROPE",
                "MIDDLE EAST",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "region",
        Arc::new(MemTable::try_new(region_schema, vec![vec![region_batch]])?),
    )?;

    // nation (6 rows)
    let nation_schema = Arc::new(Schema::new(vec![
        Field::new("n_nationkey", DataType::Int32, false),
        Field::new("n_name", DataType::Utf8, false),
        Field::new("n_regionkey", DataType::Int32, false),
    ]));
    let nation_batch = RecordBatch::try_new(
        Arc::clone(&nation_schema),
        vec![
            Arc::new(Int32Array::from(vec![0, 1, 2, 3, 4, 5])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "ALGERIA",
                "ARGENTINA",
                "INDIA",
                "JAPAN",
                "FRANCE",
                "GERMANY",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![0, 1, 2, 2, 3, 3])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "nation",
        Arc::new(MemTable::try_new(nation_schema, vec![vec![nation_batch]])?),
    )?;

    // part (6 rows)
    let part_schema = Arc::new(Schema::new(vec![
        Field::new("p_partkey", DataType::Int32, false),
        Field::new("p_brand", DataType::Utf8, true),
        Field::new("p_type", DataType::Utf8, true),
        Field::new("p_size", DataType::Int32, true),
        Field::new("p_container", DataType::Utf8, true),
    ]));
    let part_batch = RecordBatch::try_new(
        Arc::clone(&part_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("Brand#12"),
                Some("Brand#23"),
                Some("Brand#34"),
                Some("Brand#12"),
                Some("Brand#99"),
                None,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("PROMO BURNISHED TIN"),
                Some("STANDARD ANODIZED STEEL"),
                Some("PROMO PLATED BRASS"),
                Some("SMALL BRUSHED NICKEL"),
                Some("PROMO POLISHED COPPER"),
                None,
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![
                Some(5),
                Some(8),
                Some(12),
                Some(3),
                Some(20),
                None,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("SM CASE"),
                Some("MED BAG"),
                Some("LG BOX"),
                Some("SM PACK"),
                Some("JUMBO DRUM"),
                None,
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "part",
        Arc::new(MemTable::try_new(part_schema, vec![vec![part_batch]])?),
    )?;

    // supplier (5 rows)
    let supplier_schema = Arc::new(Schema::new(vec![
        Field::new("s_suppkey", DataType::Int32, false),
        Field::new("s_name", DataType::Utf8, false),
        Field::new("s_nationkey", DataType::Int32, false),
    ]));
    let supplier_batch = RecordBatch::try_new(
        Arc::clone(&supplier_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Supp#1", "Supp#2", "Supp#3", "Supp#4", "Supp#5",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![2, 3, 4, 5, 1])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "supplier",
        Arc::new(MemTable::try_new(
            supplier_schema,
            vec![vec![supplier_batch]],
        )?),
    )?;

    // partsupp (6 rows)
    let partsupp_schema = Arc::new(Schema::new(vec![
        Field::new("ps_partkey", DataType::Int32, false),
        Field::new("ps_suppkey", DataType::Int32, false),
        Field::new("ps_availqty", DataType::Int32, false),
        Field::new("ps_supplycost", DataType::Decimal128(15, 2), false),
    ]));
    let ps_cost = Decimal128Array::from(vec![1000, 2500, 1800, 4200, 950, 3100])
        .with_precision_and_scale(15, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let partsupp_batch = RecordBatch::try_new(
        Arc::clone(&partsupp_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 1])) as ArrayRef,
            Arc::new(Int32Array::from(vec![100, 50, 200, 75, 30, 10])) as ArrayRef,
            Arc::new(ps_cost) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "partsupp",
        Arc::new(MemTable::try_new(
            partsupp_schema,
            vec![vec![partsupp_batch]],
        )?),
    )?;

    // customer (6 rows)
    let customer_schema = Arc::new(Schema::new(vec![
        Field::new("c_custkey", DataType::Int32, false),
        Field::new("c_name", DataType::Utf8, false),
        Field::new("c_nationkey", DataType::Int32, false),
        Field::new("c_acctbal", DataType::Decimal128(15, 2), true),
        Field::new("c_mktsegment", DataType::Utf8, true),
    ]));
    let c_bal = Decimal128Array::from(vec![
        Some(50_000),
        Some(120_000),
        Some(-5_000),
        Some(75_000),
        Some(30_000),
        None,
    ])
    .with_precision_and_scale(15, 2)
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let customer_batch = RecordBatch::try_new(
        Arc::clone(&customer_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Cust#1", "Cust#2", "Cust#3", "Cust#4", "Cust#5", "Cust#6",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![2, 3, 4, 5, 2, 1])) as ArrayRef,
            Arc::new(c_bal) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("BUILDING"),
                Some("AUTOMOBILE"),
                Some("BUILDING"),
                Some("MACHINERY"),
                Some("BUILDING"),
                None,
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "customer",
        Arc::new(MemTable::try_new(
            customer_schema,
            vec![vec![customer_batch]],
        )?),
    )?;

    // orders (8 rows; Date32 days since 1970-01-01: 1994-01-01 = 8766, 1995-03-15 = 9204)
    let orders_schema = Arc::new(Schema::new(vec![
        Field::new("o_orderkey", DataType::Int32, false),
        Field::new("o_custkey", DataType::Int32, false),
        Field::new("o_orderdate", DataType::Date32, false),
        Field::new("o_orderpriority", DataType::Utf8, true),
        Field::new("o_shippriority", DataType::Int32, false),
    ]));
    let orders_batch = RecordBatch::try_new(
        Arc::clone(&orders_schema),
        vec![
            Arc::new(Int32Array::from(vec![10, 20, 30, 40, 50, 60, 70, 80])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 1, 3, 6])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8780, // 1994-01-15
                8900, // 1994-05-15
                9100, // 1994-12-01
                9150, // 1995-01-20
                9200, // 1995-03-11
                9300, // 1995-06-19
                8700, // 1993-10-27
                9400, // 1995-09-27
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("1-URGENT"),
                Some("2-HIGH"),
                Some("3-MEDIUM"),
                Some("1-URGENT"),
                Some("5-LOW"),
                Some("2-HIGH"),
                Some("3-MEDIUM"),
                None,
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![0, 0, 1, 0, 2, 0, 1, 0])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "orders",
        Arc::new(MemTable::try_new(orders_schema, vec![vec![orders_batch]])?),
    )?;

    // lineitem (12 rows)
    let lineitem_schema = Arc::new(Schema::new(vec![
        Field::new("l_orderkey", DataType::Int32, false),
        Field::new("l_partkey", DataType::Int32, false),
        Field::new("l_suppkey", DataType::Int32, false),
        Field::new("l_quantity", DataType::Decimal128(15, 2), false),
        Field::new("l_extendedprice", DataType::Decimal128(15, 2), false),
        Field::new("l_discount", DataType::Decimal128(15, 2), false),
        Field::new("l_tax", DataType::Decimal128(15, 2), false),
        Field::new("l_returnflag", DataType::Utf8, false),
        Field::new("l_linestatus", DataType::Utf8, false),
        Field::new("l_shipdate", DataType::Date32, false),
        Field::new("l_commitdate", DataType::Date32, false),
        Field::new("l_receiptdate", DataType::Date32, false),
        Field::new("l_shipinstruct", DataType::Utf8, true),
        Field::new("l_shipmode", DataType::Utf8, true),
    ]));
    let l_qty = Decimal128Array::from(vec![
        500, 1500, 2200, 3000, 800, 1200, 1800, 2500, 400, 900, 1100, 2000,
    ])
    .with_precision_and_scale(15, 2)
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_price = Decimal128Array::from(vec![
        10_000, 25_000, 40_000, 60_000, 15_000, 22_000, 33_000, 45_000, 8_000, 19_000, 27_000,
        35_000,
    ])
    .with_precision_and_scale(15, 2)
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_disc = Decimal128Array::from(vec![5, 6, 7, 2, 6, 5, 8, 4, 6, 7, 5, 3])
        .with_precision_and_scale(15, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_tax = Decimal128Array::from(vec![4, 5, 2, 6, 3, 4, 5, 2, 4, 3, 5, 6])
        .with_precision_and_scale(15, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let lineitem_batch = RecordBatch::try_new(
        Arc::clone(&lineitem_schema),
        vec![
            Arc::new(Int32Array::from(vec![
                10, 10, 20, 30, 30, 40, 50, 60, 70, 70, 80, 50,
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 1, 4, 2, 3, 5, 1, 3, 6, 1])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 1, 4, 2, 3, 5, 1, 3, 1, 2])) as ArrayRef,
            Arc::new(l_qty) as ArrayRef,
            Arc::new(l_price) as ArrayRef,
            Arc::new(l_disc) as ArrayRef,
            Arc::new(l_tax) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "R", "N", "A", "R", "N", "R", "N", "A", "R", "R", "N", "N",
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "F", "O", "F", "F", "O", "F", "O", "F", "F", "F", "O", "O",
            ])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8800, // 1994-02-04
                8850, // 1994-03-26
                8950, // 1994-07-04
                9210, // 1995-03-21
                9220, // 1995-03-31
                9180, // 1995-02-19
                9230, // 1995-04-10
                9380, // 1995-09-07
                8710, // 1993-11-06
                8720, // 1993-11-16
                9420, // 1995-10-17
                9390, // 1995-09-17
            ])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8810, 8860, 8960, 9215, 9225, 9185, 9235, 9385, 8715, 8725, 9425, 9395,
            ])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8820, 8870, 8970, 9220, 9230, 9190, 9240, 9390, 8720, 8730, 9430, 9400,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("DELIVER IN PERSON"),
                Some("DELIVER IN PERSON"),
                Some("COLLECT COD"),
                Some("DELIVER IN PERSON"),
                Some("TAKE BACK RETURN"),
                Some("DELIVER IN PERSON"),
                Some("DELIVER IN PERSON"),
                Some("NONE"),
                Some("DELIVER IN PERSON"),
                Some("DELIVER IN PERSON"),
                None,
                Some("DELIVER IN PERSON"),
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("AIR"),
                Some("MAIL"),
                Some("SHIP"),
                Some("AIR REG"),
                Some("TRUCK"),
                Some("MAIL"),
                Some("SHIP"),
                Some("AIR"),
                Some("MAIL"),
                Some("SHIP"),
                None,
                Some("AIR"),
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "lineitem",
        Arc::new(MemTable::try_new(
            lineitem_schema,
            vec![vec![lineitem_batch]],
        )?),
    )?;

    Ok(())
}

/// Representative TPC-H smoke queries (Q1, Q3, Q5, Q6, Q10, Q12, Q14, Q19).
#[allow(clippy::too_many_lines)]
pub fn tpch_smoke_queries() -> Vec<DiffCase> {
    let specs: &[(&str, &str)] = &[
        (
            "Q1",
            "SELECT l_returnflag, l_linestatus, SUM(l_quantity) AS sum_qty, \
             SUM(l_extendedprice) AS sum_base_price, COUNT(*) AS count_order \
             FROM lineitem \
             WHERE l_shipdate <= DATE '1998-09-02' \
             GROUP BY l_returnflag, l_linestatus \
             ORDER BY l_returnflag, l_linestatus",
        ),
        (
            "Q3",
            "SELECT l.l_orderkey, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue, \
             o.o_orderdate, o.o_shippriority \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             WHERE c.c_mktsegment = 'BUILDING' \
               AND o.o_orderdate < DATE '1995-03-15' \
               AND l.l_shipdate > DATE '1995-03-15' \
             GROUP BY l.l_orderkey, o.o_orderdate, o.o_shippriority \
             ORDER BY revenue DESC, o.o_orderdate ASC \
             LIMIT 10",
        ),
        (
            "Q5",
            "SELECT n.n_name, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             INNER JOIN supplier s ON l.l_suppkey = s.s_suppkey AND c.c_nationkey = s.s_nationkey \
             INNER JOIN nation n ON s.s_nationkey = n.n_nationkey \
             INNER JOIN region r ON n.n_regionkey = r.r_regionkey \
             WHERE r.r_name = 'ASIA' \
               AND o.o_orderdate >= DATE '1994-01-01' \
               AND o.o_orderdate < DATE '1995-01-01' \
             GROUP BY n.n_name \
             ORDER BY revenue DESC",
        ),
        (
            "Q6",
            "SELECT SUM(l_extendedprice * l_discount) AS revenue \
             FROM lineitem \
             WHERE l_shipdate >= DATE '1994-01-01' \
               AND l_shipdate < DATE '1995-01-01' \
               AND l_discount >= 0.05 AND l_discount <= 0.07 \
               AND l_quantity < 24",
        ),
        (
            "Q10",
            "SELECT c.c_custkey, c.c_name, SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue, \
             c.c_acctbal, n.n_name \
             FROM customer c \
             INNER JOIN orders o ON c.c_custkey = o.o_custkey \
             INNER JOIN lineitem l ON l.l_orderkey = o.o_orderkey \
             INNER JOIN nation n ON c.c_nationkey = n.n_nationkey \
             WHERE o.o_orderdate >= DATE '1993-10-01' \
               AND o.o_orderdate < DATE '1994-01-01' \
               AND l.l_returnflag = 'R' \
             GROUP BY c.c_custkey, c.c_name, c.c_acctbal, n.n_name \
             ORDER BY revenue DESC \
             LIMIT 20",
        ),
        (
            "Q12",
            "SELECT l.l_shipmode, \
             SUM(CASE WHEN o.o_orderpriority = '1-URGENT' OR o.o_orderpriority = '2-HIGH' THEN 1 ELSE 0 END) AS high_line_count, \
             SUM(CASE WHEN o.o_orderpriority <> '1-URGENT' AND o.o_orderpriority <> '2-HIGH' THEN 1 ELSE 0 END) AS low_line_count \
             FROM orders o \
             INNER JOIN lineitem l ON o.o_orderkey = l.l_orderkey \
             WHERE (l.l_shipmode = 'MAIL' OR l.l_shipmode = 'SHIP') \
               AND l.l_commitdate < l.l_receiptdate \
               AND l.l_shipdate < l.l_commitdate \
               AND l.l_receiptdate >= DATE '1994-01-01' \
               AND l.l_receiptdate < DATE '1995-01-01' \
             GROUP BY l.l_shipmode \
             ORDER BY l.l_shipmode",
        ),
        (
            "Q14",
            "SELECT SUM(CASE WHEN p.p_type LIKE 'PROMO%' THEN l.l_extendedprice * (1 - l.l_discount) ELSE 0 END) AS promo_rev, \
             SUM(l.l_extendedprice * (1 - l.l_discount)) AS total_rev \
             FROM lineitem l \
             INNER JOIN part p ON l.l_partkey = p.p_partkey \
             WHERE l.l_shipdate >= DATE '1995-09-01' \
               AND l.l_shipdate < DATE '1995-10-01'",
        ),
        (
            "Q19",
            "SELECT SUM(l.l_extendedprice * (1 - l.l_discount)) AS revenue \
             FROM lineitem l \
             INNER JOIN part p ON p.p_partkey = l.l_partkey \
             WHERE (p.p_brand = 'Brand#12' \
                    AND (p.p_container = 'SM CASE' OR p.p_container = 'SM PACK') \
                    AND l.l_quantity >= 1 AND l.l_quantity <= 11 \
                    AND p.p_size >= 1 AND p.p_size <= 5 \
                    AND (l.l_shipmode = 'AIR' OR l.l_shipmode = 'AIR REG') \
                    AND l.l_shipinstruct = 'DELIVER IN PERSON') \
                OR (p.p_brand = 'Brand#23' \
                    AND (p.p_container = 'MED BAG' OR p.p_container = 'MED BOX') \
                    AND l.l_quantity >= 10 AND l.l_quantity <= 20 \
                    AND p.p_size >= 1 AND p.p_size <= 10 \
                    AND (l.l_shipmode = 'AIR' OR l.l_shipmode = 'AIR REG') \
                    AND l.l_shipinstruct = 'DELIVER IN PERSON')",
        ),
    ];

    specs
        .iter()
        .map(|(name, sql)| DiffCase {
            name: (*name).to_owned(),
            sql: (*sql).to_owned(),
        })
        .collect()
}

/// Run the synthetic TPC-H smoke suite in live `DataFusion` with and without
/// [`SqlemmaOptimizerRule`] (at `Guarantee::Equiv`) and verify identical Arrow outputs.
pub async fn run_tpch_smoke_suite(api_bin: &Path, fuel: u64) -> Result<TpchReport, AdapterError> {
    let raw_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![])
        .build();
    let raw_ctx = SessionContext::new_with_state(raw_state);

    let rule = Arc::new(SqlemmaOptimizerRule::spawn(
        api_bin,
        Guarantee::Equiv,
        fuel,
    )?);
    let opt_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(vec![Arc::clone(&rule) as _])
        .build();
    let opt_ctx = SessionContext::new_with_state(opt_state);

    register_tpch_tables(&raw_ctx)?;
    register_tpch_tables(&opt_ctx)?;

    let mut report = TpchReport::default();
    for case in tpch_smoke_queries() {
        let raw_plan = raw_ctx.state().create_logical_plan(&case.sql).await?;
        let wire_schema: Vec<String> = raw_plan
            .schema()
            .fields()
            .iter()
            .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
            .collect::<Result<Vec<_>, _>>()?;

        let trace_len = match rule.optimize_with_report(&raw_plan)? {
            Some((_, norm)) => norm.trace.len(),
            None => 0,
        };

        let raw_batches = raw_ctx.sql(&case.sql).await?.collect().await?;
        let opt_batches = opt_ctx.sql(&case.sql).await?.collect().await?;

        let raw_rows = record_batches_to_wire_rows(&raw_batches)?;
        let opt_rows = record_batches_to_wire_rows(&opt_batches)?;
        let raw_bag = canonical_sorted_bag(&raw_rows, &wire_schema);
        let opt_bag = canonical_sorted_bag(&opt_rows, &wire_schema);

        if raw_bag != opt_bag {
            report.failures.push(ThreeWayFailure {
                case_name: case.name.clone(),
                sql: case.sql.clone(),
                check: "tpch".to_owned(),
                detail: format!("bag mismatch:\n  raw: {raw_bag:?}\n  opt: {opt_bag:?}"),
            });
        }

        report.queries.push(TpchQueryResult {
            name: case.name,
            rows: raw_rows.len(),
            trace_len,
        });
    }

    Ok(report)
}

/// Format a [`ThreeWayReport`] as a concise human-readable summary.
pub fn format_three_way_report(label: &str, report: &ThreeWayReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] total={} planned={} plan_skipped={} exec_checked={} exec_opaque_skipped={} exec_strict_err_diffs={} equiv_checked={} equiv_rewritten={} refines_checked={} refines_rewritten={} error_free_checked={} failures={}",
        report.total,
        report.planned,
        report.plan_skipped,
        report.exec_checked,
        report.exec_opaque_skipped,
        report.exec_strict_error_diffs,
        report.equiv_checked,
        report.equiv_rewritten,
        report.refines_checked,
        report.refines_rewritten,
        report.error_free_checked,
        report.failures.len()
    );
    for s in &report.plan_skipped_cases {
        let _ = writeln!(out, "  SKIP {s}");
    }
    for f in &report.failures {
        let _ = writeln!(
            out,
            "  FAIL [{}] {} | sql: {} | {}",
            f.check, f.case_name, f.sql, f.detail
        );
    }
    out
}
