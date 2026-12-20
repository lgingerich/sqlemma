//! Typed Arrow `MemTable` fixtures, UDFs, and canonical cell/row encoders for
//! [`super::DataFusionEngine`].

use std::sync::Arc;

use datafusion::arrow::array::{
    Array, ArrayRef, BooleanArray, Date32Array, Decimal128Array, Float32Array, Float64Array,
    Int8Array, Int16Array, Int32Array, Int64Array, LargeStringArray, RecordBatch, StringArray,
    StringViewArray, TimestampMicrosecondArray, TimestampMillisecondArray,
    TimestampNanosecondArray, TimestampSecondArray, UInt8Array, UInt16Array, UInt32Array,
    UInt64Array,
};
use datafusion::arrow::datatypes::{DataType, Field, Schema, TimeUnit};
use datafusion::arrow::util::display::array_value_to_string;
use datafusion::datasource::MemTable;
use datafusion::logical_expr::{ColumnarValue, ScalarUDF, Volatility, create_udf};
use serde_json::{Value, json};
use sqlemma_client::TableData;
use sqlemma_datafusion::arrow_to_wire_ty;

use crate::diff::engine::{EngineOutcome, SqlEngineError};

/// Convert Arrow [`RecordBatch`]es into `sqlemma-api` wire JSON rows matching
/// `Api/DataFusionCodec.lean`.
pub(crate) fn record_batches_to_wire_rows(
    batches: &[RecordBatch],
) -> Result<Vec<Vec<Value>>, SqlEngineError> {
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
fn array_value_to_wire(array: &dyn Array, row: usize) -> Result<Value, SqlEngineError> {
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
            let scale_u = u32::try_from(*scale)
                .map_err(|_| SqlEngineError::Engine(format!("negative decimal scale {scale}")))?;
            let coeff = i64::try_from(arr.value(row)).map_err(|_| {
                SqlEngineError::Engine(format!(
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
        other => Err(SqlEngineError::Engine(format!(
            "unsupported Arrow type for wire encoding: {other}"
        ))),
    }
}

fn downcast_array<'a, T: 'static>(
    array: &'a dyn Array,
    dt: &DataType,
) -> Result<&'a T, SqlEngineError> {
    array.as_any().downcast_ref::<T>().ok_or_else(|| {
        SqlEngineError::Engine(format!("failed to downcast Arrow array of type {dt}"))
    })
}

// DataFusion's `AggregateExec` / `RowConverter` normalizes `-0.0` to `+0.0` when reconstructing
// `DISTINCT` / `GROUP BY` float keys (even for singleton key classes), whereas `sqlemma`'s
// `distinct` selects an element from the input bag (`-0.0`). Canonicalize `-0.0` to `0` here
// while keeping signed-zero arithmetic observable through expressions like `1.0 / f64`.
fn format_f32_canonical(v: f32) -> String {
    if v.is_nan() {
        "f32:NaN".to_owned()
    } else if v == 0.0 {
        "f32:0".to_owned()
    } else {
        format!("f32:{}", v.to_bits())
    }
}

fn format_f64_canonical(v: f64) -> String {
    if v.is_nan() {
        "f64:NaN".to_owned()
    } else if v == 0.0 {
        "f64:0".to_owned()
    } else {
        format!("f64:{}", v.to_bits())
    }
}

/// Format an Arrow cell into a canonical `Option<String>` matching [`wire_cell_to_canonical`]
/// for all `sqlemma` wire-supported types, with canonical `NaN` / `-0.0` normalization and a
/// display fallback for extended Arrow types.
#[allow(clippy::wildcard_enum_match_arm)]
fn array_cell_to_canonical(array: &dyn Array, row: usize) -> Result<Option<String>, String> {
    if array.is_null(row) {
        return Ok(None);
    }
    let dt = array.data_type();
    let rendered = match dt {
        DataType::Boolean => downcast_array::<BooleanArray>(array, dt)
            .map(|a| format!("bool:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Int8 => downcast_array::<Int8Array>(array, dt)
            .map(|a| format!("int8:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Int16 => downcast_array::<Int16Array>(array, dt)
            .map(|a| format!("int16:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Int32 => downcast_array::<Int32Array>(array, dt)
            .map(|a| format!("int32:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Int64 => downcast_array::<Int64Array>(array, dt)
            .map(|a| format!("int64:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::UInt8 => downcast_array::<UInt8Array>(array, dt)
            .map(|a| format!("uint8:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::UInt16 => downcast_array::<UInt16Array>(array, dt)
            .map(|a| format!("uint16:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::UInt32 => downcast_array::<UInt32Array>(array, dt)
            .map(|a| format!("uint32:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::UInt64 => downcast_array::<UInt64Array>(array, dt)
            .map(|a| format!("uint64:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Float32 => downcast_array::<Float32Array>(array, dt)
            .map(|a| format_f32_canonical(a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Float64 => downcast_array::<Float64Array>(array, dt)
            .map(|a| format_f64_canonical(a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Utf8 => downcast_array::<StringArray>(array, dt)
            .map(|a| format!("utf8:{:?}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::LargeUtf8 => downcast_array::<LargeStringArray>(array, dt)
            .map(|a| format!("utf8:{:?}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Utf8View => downcast_array::<StringViewArray>(array, dt)
            .map(|a| format!("utf8:{:?}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Decimal128(_, scale) => downcast_array::<Decimal128Array>(array, dt)
            .map(|a| format!("dec({},s={scale})", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Date32 => downcast_array::<Date32Array>(array, dt)
            .map(|a| format!("date32:{}", a.value(row)))
            .map_err(|e| e.to_string())?,
        DataType::Timestamp(TimeUnit::Second, _) => {
            downcast_array::<TimestampSecondArray>(array, dt)
                .map(|a| format!("timestamp:{}", a.value(row)))
                .map_err(|e| e.to_string())?
        }
        DataType::Timestamp(TimeUnit::Millisecond, _) => {
            downcast_array::<TimestampMillisecondArray>(array, dt)
                .map(|a| format!("timestamp:{}", a.value(row)))
                .map_err(|e| e.to_string())?
        }
        DataType::Timestamp(TimeUnit::Microsecond, _) => {
            downcast_array::<TimestampMicrosecondArray>(array, dt)
                .map(|a| format!("timestamp:{}", a.value(row)))
                .map_err(|e| e.to_string())?
        }
        DataType::Timestamp(TimeUnit::Nanosecond, _) => {
            downcast_array::<TimestampNanosecondArray>(array, dt)
                .map(|a| format!("timestamp:{}", a.value(row)))
                .map_err(|e| e.to_string())?
        }
        _ => array_value_to_string(array, row)
            .map(|s| format!("{dt}:{s}"))
            .map_err(|e| e.to_string())?,
    };
    Ok(Some(rendered))
}

/// Convert Arrow [`RecordBatch`]es into an [`EngineOutcome::Rows`] with canonical cell strings
/// (including `NaN` / `-0.0` normalization and full-width `Decimal128` support).
pub(crate) fn record_batches_to_engine_outcome(
    batches: &[RecordBatch],
    types: Vec<String>,
) -> Result<EngineOutcome, String> {
    let mut rows = Vec::new();
    for batch in batches {
        let ncols = batch.num_columns();
        for row_idx in 0..batch.num_rows() {
            let mut row = Vec::with_capacity(ncols);
            for col_idx in 0..ncols {
                row.push(array_cell_to_canonical(
                    batch.column(col_idx).as_ref(),
                    row_idx,
                )?);
            }
            rows.push(row);
        }
    }
    Ok(EngineOutcome::Rows { rows, types })
}

fn json_value_to_i128(v: &Value) -> Option<i128> {
    if let Some(n) = v.as_i64() {
        Some(i128::from(n))
    } else if let Some(n) = v.as_u64() {
        Some(i128::from(n))
    } else if let Some(s) = v.as_str() {
        s.parse::<i128>().ok()
    } else {
        v.to_string().parse::<i128>().ok()
    }
}

/// Convert a single `sqlemma-api` wire JSON cell into the exact same canonical `Option<String>`
/// representation produced by [`array_cell_to_canonical`].
fn wire_cell_to_canonical(cell: &Value, ty: &str) -> Option<String> {
    if cell.is_null() {
        return None;
    }
    let rendered = match ty {
        "float32" => {
            if let Some(bits_u64) = cell.as_u64()
                && let Ok(bits) = u32::try_from(bits_u64)
            {
                format_f32_canonical(f32::from_bits(bits))
            } else {
                format!("f32:{cell}")
            }
        }
        "float64" => {
            if let Some(bits) = cell.as_u64() {
                format_f64_canonical(f64::from_bits(bits))
            } else {
                format!("f64:{cell}")
            }
        }
        "utf8" => cell
            .as_str()
            .map_or_else(|| format!("utf8:{cell}"), |s| format!("utf8:{s:?}")),
        "decimal128" => {
            if let Some(obj) = cell.as_object()
                && let Some(coeff) = obj.get("coeff").and_then(json_value_to_i128)
                && let Some(scale) = obj.get("scale").and_then(Value::as_u64)
            {
                format!("dec({coeff},s={scale})")
            } else {
                format!("dec:{cell}")
            }
        }
        "bool" | "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32"
        | "uint64" | "date32" | "timestamp" => format!("{ty}:{cell}"),
        _ => cell.to_string(),
    };
    Some(rendered)
}

/// Convert `sqlemma-api` wire rows and wire schema into an [`EngineOutcome::Rows`] compatible
/// with [`record_batches_to_engine_outcome`].
pub(crate) fn wire_rows_to_engine_outcome(
    rows: &[Vec<Value>],
    wire_schema: &[String],
) -> EngineOutcome {
    let rendered = rows
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(idx, cell)| {
                    let ty = wire_schema.get(idx).map_or("", String::as_str);
                    wire_cell_to_canonical(cell, ty)
                })
                .collect()
        })
        .collect();
    EngineOutcome::Rows {
        rows: rendered,
        types: wire_schema.to_vec(),
    }
}

pub(crate) fn make_double_i64_udf() -> ScalarUDF {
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
) -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
    let wire_schema: Vec<String> = schema
        .fields()
        .iter()
        .map(|f| {
            arrow_to_wire_ty(f.data_type())
                .map(str::to_owned)
                .map_err(|e| SqlEngineError::Engine(e.to_string()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let rows = record_batches_to_wire_rows(&batches)?;
    let mem = Arc::new(
        MemTable::try_new(Arc::clone(schema), vec![batches])
            .map_err(|e| SqlEngineError::Engine(e.to_string()))?,
    );
    let table_data = TableData {
        name: name.to_owned(),
        schema: wire_schema,
        rows,
    };
    Ok((mem, table_data))
}

fn make_t_ints() -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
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
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    build_table_and_wire("t_ints", &schema, vec![batch])
}

fn make_t_floats() -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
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
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    build_table_and_wire("t_floats", &schema, vec![batch])
}

fn make_t_mixed() -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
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
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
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
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    build_table_and_wire("t_mixed", &schema, vec![batch])
}

fn make_t_right() -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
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
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    build_table_and_wire("t_right", &schema, vec![batch])
}

fn make_t_empty() -> Result<(Arc<MemTable>, TableData), SqlEngineError> {
    let schema = Arc::new(Schema::new(vec![
        Field::new("k", DataType::Int32, true),
        Field::new("v", DataType::Int32, true),
    ]));
    let batch = RecordBatch::new_empty(Arc::clone(&schema));
    build_table_and_wire("t_empty", &schema, vec![batch])
}

/// Registered Arrow `MemTable`s, matching `sqlemma-api` wire [`TableData`], and optional scalar
/// UDFs for a built-in `DataFusion` fixture.
pub(crate) struct FixtureBundle {
    pub(crate) mem_tables: Vec<(&'static str, Arc<MemTable>)>,
    pub(crate) wire_tables: Vec<TableData>,
    pub(crate) udfs: Vec<ScalarUDF>,
}

/// Build the standard 5-table Arrow fixture (`t_ints`, `t_floats`, `t_mixed`, `t_right`, `t_empty`),
/// its wire-encoded [`TableData`], and the `double_i64` scalar UDF.
pub(crate) fn standard_fixture_tables() -> Result<FixtureBundle, SqlEngineError> {
    let specs = [
        ("t_ints", make_t_ints()?),
        ("t_floats", make_t_floats()?),
        ("t_mixed", make_t_mixed()?),
        ("t_right", make_t_right()?),
        ("t_empty", make_t_empty()?),
    ];
    let mut mem_tables = Vec::with_capacity(specs.len());
    let mut wire_tables = Vec::with_capacity(specs.len());
    for (name, (mem, wire)) in specs {
        mem_tables.push((name, mem));
        wire_tables.push(wire);
    }
    Ok(FixtureBundle {
        mem_tables,
        wire_tables,
        udfs: vec![make_double_i64_udf()],
    })
}

/// Build all 8 synthetic TPC-H Arrow `MemTable`s (matching
/// `testdata/lingo-db/resources/sql/tpch/initialize.sql`) and their wire-encoded [`TableData`].
#[allow(clippy::too_many_lines)]
pub(crate) fn tpch_fixture_tables() -> Result<FixtureBundle, SqlEngineError> {
    let mut mem_tables = Vec::with_capacity(8);
    let mut wire_tables = Vec::with_capacity(8);

    // region (5 rows)
    let region_schema = Arc::new(Schema::new(vec![
        Field::new("r_regionkey", DataType::Int32, false),
        Field::new("r_name", DataType::Utf8, false),
        Field::new("r_comment", DataType::Utf8, false),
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
            Arc::new(StringArray::from(vec![
                "region 0", "region 1", "region 2", "region 3", "region 4",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("region", &region_schema, vec![region_batch])?;
    mem_tables.push(("region", mem));
    wire_tables.push(td);

    // nation (6 rows)
    let nation_schema = Arc::new(Schema::new(vec![
        Field::new("n_nationkey", DataType::Int32, false),
        Field::new("n_name", DataType::Utf8, false),
        Field::new("n_regionkey", DataType::Int32, false),
        Field::new("n_comment", DataType::Utf8, false),
    ]));
    let nation_batch = RecordBatch::try_new(
        Arc::clone(&nation_schema),
        vec![
            Arc::new(Int32Array::from(vec![0, 1, 2, 3, 4, 5])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "ALGERIA", "BRAZIL", "INDIA", "JAPAN", "FRANCE", "GERMANY",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![0, 1, 2, 2, 3, 3])) as ArrayRef,
            Arc::new(StringArray::from(vec!["n0", "n1", "n2", "n3", "n4", "n5"])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("nation", &nation_schema, vec![nation_batch])?;
    mem_tables.push(("nation", mem));
    wire_tables.push(td);

    // part (6 rows)
    let part_schema = Arc::new(Schema::new(vec![
        Field::new("p_partkey", DataType::Int32, false),
        Field::new("p_name", DataType::Utf8, false),
        Field::new("p_mfgr", DataType::Utf8, false),
        Field::new("p_brand", DataType::Utf8, true),
        Field::new("p_type", DataType::Utf8, true),
        Field::new("p_size", DataType::Int32, true),
        Field::new("p_container", DataType::Utf8, true),
        Field::new("p_retailprice", DataType::Decimal128(12, 2), false),
        Field::new("p_comment", DataType::Utf8, false),
    ]));
    let p_retail = Decimal128Array::from(vec![90_100, 90_200, 90_300, 90_400, 90_500, 90_600])
        .with_precision_and_scale(12, 2)
        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let part_batch = RecordBatch::try_new(
        Arc::clone(&part_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "forest green widget",
                "goldenrod steel plate",
                "green brass rod",
                "forest nickel tube",
                "azure copper wire",
                "green tin bar",
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Manufacturer#1",
                "Manufacturer#2",
                "Manufacturer#3",
                "Manufacturer#1",
                "Manufacturer#4",
                "Manufacturer#5",
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("Brand#12"),
                Some("Brand#23"),
                Some("Brand#34"),
                Some("Brand#12"),
                Some("Brand#45"),
                None,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("PROMO BURNISHED TIN"),
                Some("ECONOMY ANODIZED STEEL"),
                Some("PROMO PLATED BRASS"),
                Some("SMALL BRUSHED NICKEL"),
                Some("MEDIUM POLISHED BRASS"),
                None,
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![
                Some(5),
                Some(8),
                Some(15),
                Some(3),
                Some(20),
                None,
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("SM CASE"),
                Some("MED BAG"),
                Some("MED BOX"),
                Some("SM PACK"),
                Some("JUMBO DRUM"),
                None,
            ])) as ArrayRef,
            Arc::new(p_retail) as ArrayRef,
            Arc::new(StringArray::from(vec!["p1", "p2", "p3", "p4", "p5", "p6"])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("part", &part_schema, vec![part_batch])?;
    mem_tables.push(("part", mem));
    wire_tables.push(td);

    // supplier (5 rows)
    let supplier_schema = Arc::new(Schema::new(vec![
        Field::new("s_suppkey", DataType::Int32, false),
        Field::new("s_name", DataType::Utf8, false),
        Field::new("s_address", DataType::Utf8, false),
        Field::new("s_nationkey", DataType::Int32, false),
        Field::new("s_phone", DataType::Utf8, false),
        Field::new("s_acctbal", DataType::Decimal128(12, 2), false),
        Field::new("s_comment", DataType::Utf8, false),
    ]));
    let s_bal = Decimal128Array::from(vec![57_550, 40_320, 41_920, 46_410, -2_830])
        .with_precision_and_scale(12, 2)
        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let supplier_batch = RecordBatch::try_new(
        Arc::clone(&supplier_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Supp#1", "Supp#2", "Supp#3", "Supp#4", "Supp#5",
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "10 Main St",
                "20 Oak Ave",
                "30 Pine Rd",
                "40 Elm Blvd",
                "50 Cedar Ln",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![2, 3, 4, 5, 1])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "27-918-335-1736",
                "15-679-861-2259",
                "11-383-516-1199",
                "25-843-787-7479",
                "21-151-690-3663",
            ])) as ArrayRef,
            Arc::new(s_bal) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "regular supplier",
                "Customer Complaints noted",
                "reliable vendor",
                "fast shipping",
                "standard terms",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("supplier", &supplier_schema, vec![supplier_batch])?;
    mem_tables.push(("supplier", mem));
    wire_tables.push(td);

    // partsupp (6 rows)
    let partsupp_schema = Arc::new(Schema::new(vec![
        Field::new("ps_partkey", DataType::Int32, false),
        Field::new("ps_suppkey", DataType::Int32, false),
        Field::new("ps_availqty", DataType::Int32, false),
        Field::new("ps_supplycost", DataType::Decimal128(12, 2), false),
        Field::new("ps_comment", DataType::Utf8, false),
    ]));
    let ps_cost = Decimal128Array::from(vec![1000, 2500, 1800, 4200, 950, 3100])
        .with_precision_and_scale(12, 2)
        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let partsupp_batch = RecordBatch::try_new(
        Arc::clone(&partsupp_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 1])) as ArrayRef,
            Arc::new(Int32Array::from(vec![100, 50, 200, 75, 30, 10])) as ArrayRef,
            Arc::new(ps_cost) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "ps1", "ps2", "ps3", "ps4", "ps5", "ps6",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("partsupp", &partsupp_schema, vec![partsupp_batch])?;
    mem_tables.push(("partsupp", mem));
    wire_tables.push(td);

    // customer (6 rows)
    let customer_schema = Arc::new(Schema::new(vec![
        Field::new("c_custkey", DataType::Int32, false),
        Field::new("c_name", DataType::Utf8, false),
        Field::new("c_address", DataType::Utf8, false),
        Field::new("c_nationkey", DataType::Int32, false),
        Field::new("c_phone", DataType::Utf8, false),
        Field::new("c_acctbal", DataType::Decimal128(12, 2), true),
        Field::new("c_mktsegment", DataType::Utf8, true),
        Field::new("c_comment", DataType::Utf8, false),
    ]));
    let c_bal = Decimal128Array::from(vec![
        Some(50_000),
        Some(120_000),
        Some(-5_000),
        Some(75_000),
        Some(30_000),
        Some(95_000),
    ])
    .with_precision_and_scale(12, 2)
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let customer_batch = RecordBatch::try_new(
        Arc::clone(&customer_schema),
        vec![
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 6])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Cust#1", "Cust#2", "Cust#3", "Cust#4", "Cust#5", "Cust#6",
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "Addr 1", "Addr 2", "Addr 3", "Addr 4", "Addr 5", "Addr 6",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![2, 3, 4, 5, 2, 1])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "13-111-222-3333",
                "31-222-333-4444",
                "23-333-444-5555",
                "29-444-555-6666",
                "30-555-666-7777",
                "18-666-777-8888",
            ])) as ArrayRef,
            Arc::new(c_bal) as ArrayRef,
            Arc::new(StringArray::from(vec![
                Some("BUILDING"),
                Some("AUTOMOBILE"),
                Some("BUILDING"),
                Some("MACHINERY"),
                Some("BUILDING"),
                Some("HOUSEHOLD"),
            ])) as ArrayRef,
            Arc::new(StringArray::from(vec!["c1", "c2", "c3", "c4", "c5", "c6"])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("customer", &customer_schema, vec![customer_batch])?;
    mem_tables.push(("customer", mem));
    wire_tables.push(td);

    // orders (8 rows; Date32 days since 1970-01-01: 1994-01-01 = 8766, 1995-03-15 = 9204)
    let orders_schema = Arc::new(Schema::new(vec![
        Field::new("o_orderkey", DataType::Int32, false),
        Field::new("o_custkey", DataType::Int32, false),
        Field::new("o_orderstatus", DataType::Utf8, false),
        Field::new("o_totalprice", DataType::Decimal128(12, 2), false),
        Field::new("o_orderdate", DataType::Date32, false),
        Field::new("o_orderpriority", DataType::Utf8, true),
        Field::new("o_clerk", DataType::Utf8, false),
        Field::new("o_shippriority", DataType::Int32, false),
        Field::new("o_comment", DataType::Utf8, false),
    ]));
    let o_total = Decimal128Array::from(vec![
        100_000, 200_000, 150_000, 300_000, 50_000, 175_000, 80_000, 225_000,
    ])
    .with_precision_and_scale(12, 2)
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let orders_batch = RecordBatch::try_new(
        Arc::clone(&orders_schema),
        vec![
            Arc::new(Int32Array::from(vec![10, 20, 30, 40, 50, 60, 70, 80])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 4, 5, 1, 3, 5])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "F", "O", "F", "F", "O", "F", "O", "F",
            ])) as ArrayRef,
            Arc::new(o_total) as ArrayRef,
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
            Arc::new(StringArray::from(vec![
                "Clerk#1", "Clerk#2", "Clerk#3", "Clerk#4", "Clerk#5", "Clerk#6", "Clerk#7",
                "Clerk#8",
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![0, 0, 1, 0, 2, 0, 1, 0])) as ArrayRef,
            Arc::new(StringArray::from(vec![
                "regular order",
                "special requests pending",
                "express delivery",
                "normal",
                "rush order",
                "standard",
                "bulk",
                "final",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("orders", &orders_schema, vec![orders_batch])?;
    mem_tables.push(("orders", mem));
    wire_tables.push(td);

    // lineitem (12 rows)
    let lineitem_schema = Arc::new(Schema::new(vec![
        Field::new("l_orderkey", DataType::Int32, false),
        Field::new("l_partkey", DataType::Int32, false),
        Field::new("l_suppkey", DataType::Int32, false),
        Field::new("l_linenumber", DataType::Int32, false),
        Field::new("l_quantity", DataType::Decimal128(12, 2), false),
        Field::new("l_extendedprice", DataType::Decimal128(12, 2), false),
        Field::new("l_discount", DataType::Decimal128(12, 2), false),
        Field::new("l_tax", DataType::Decimal128(12, 2), false),
        Field::new("l_returnflag", DataType::Utf8, false),
        Field::new("l_linestatus", DataType::Utf8, false),
        Field::new("l_shipdate", DataType::Date32, false),
        Field::new("l_commitdate", DataType::Date32, false),
        Field::new("l_receiptdate", DataType::Date32, false),
        Field::new("l_shipinstruct", DataType::Utf8, true),
        Field::new("l_shipmode", DataType::Utf8, true),
        Field::new("l_comment", DataType::Utf8, false),
    ]));
    let l_qty = Decimal128Array::from(vec![
        500, 1500, 2200, 3000, 800, 1200, 1800, 2500, 400, 900, 1100, 2000,
    ])
    .with_precision_and_scale(12, 2)
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let l_price = Decimal128Array::from(vec![
        10_000, 25_000, 40_000, 60_000, 15_000, 22_000, 33_000, 45_000, 8_000, 19_000, 27_000,
        35_000,
    ])
    .with_precision_and_scale(12, 2)
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let l_disc = Decimal128Array::from(vec![5, 6, 7, 2, 6, 5, 8, 4, 6, 7, 5, 3])
        .with_precision_and_scale(12, 2)
        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let l_tax = Decimal128Array::from(vec![4, 5, 2, 6, 3, 4, 5, 2, 4, 3, 5, 6])
        .with_precision_and_scale(12, 2)
        .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let lineitem_batch = RecordBatch::try_new(
        Arc::clone(&lineitem_schema),
        vec![
            Arc::new(Int32Array::from(vec![
                10, 10, 20, 30, 30, 40, 50, 60, 70, 70, 80, 50,
            ])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 1, 4, 2, 3, 5, 1, 3, 6, 1])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 3, 1, 4, 2, 3, 5, 1, 3, 1, 2])) as ArrayRef,
            Arc::new(Int32Array::from(vec![1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2])) as ArrayRef,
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
                9520, // 1996-01-25
                8710, // 1993-11-06
                8720, // 1993-11-16
                9540, // 1996-02-14
                9390, // 1995-09-17
            ])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8810, 8860, 8960, 9215, 9225, 9185, 9235, 9525, 8715, 8725, 9545, 9395,
            ])) as ArrayRef,
            Arc::new(Date32Array::from(vec![
                8820, 8870, 8970, 9220, 9230, 9190, 9240, 9530, 8720, 8730, 9550, 9400,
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
            Arc::new(StringArray::from(vec![
                "l1", "l2", "l3", "l4", "l5", "l6", "l7", "l8", "l9", "l10", "l11", "l12",
            ])) as ArrayRef,
        ],
    )
    .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
    let (mem, td) = build_table_and_wire("lineitem", &lineitem_schema, vec![lineitem_batch])?;
    mem_tables.push(("lineitem", mem));
    wire_tables.push(td);

    Ok(FixtureBundle {
        mem_tables,
        wire_tables,
        udfs: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wire_decimal128_parses_i128_coefficients_outside_i64_range() {
        let large_pos: i128 = i128::from(i64::MAX) + 1_000;
        let large_neg: i128 = i128::from(i64::MIN) - 1_000;
        let arr = Decimal128Array::from(vec![Some(large_pos), Some(large_neg)])
            .with_precision_and_scale(38, 2)
            .expect("decimal128");

        // Positive coeff > i64::MAX fitting in u64 JSON number matches array_cell_to_canonical.
        let pos_u64 = u64::try_from(large_pos).expect("fits in u64");
        assert_eq!(
            wire_cell_to_canonical(&json!({ "coeff": pos_u64, "scale": 2 }), "decimal128"),
            array_cell_to_canonical(&arr, 0).expect("row 0")
        );

        // Full-width negative i128 coeff (outside i64/u64) matches array_cell_to_canonical.
        assert_eq!(
            wire_cell_to_canonical(
                &json!({ "coeff": large_neg.to_string(), "scale": 2 }),
                "decimal128"
            ),
            array_cell_to_canonical(&arr, 1).expect("row 1")
        );
    }
}
