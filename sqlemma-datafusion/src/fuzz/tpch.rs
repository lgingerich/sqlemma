//! Synthetic 8-table TPC-H fixture (full schema matching `testdata/lingo-db/.../initialize.sql`),
//! 8-query smoke suite, and full 22-query official TPC-H runner (`SqlemmaOptimizerRule` + `opt-diff`).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use datafusion::arrow::array::{
    ArrayRef, Date32Array, Decimal128Array, Int32Array, RecordBatch, StringArray,
};
use datafusion::arrow::datatypes::{DataType, Field, Schema};
use datafusion::datasource::MemTable;
use datafusion::execution::SessionStateBuilder;
use datafusion::optimizer::eliminate_cross_join::EliminateCrossJoin;
use datafusion::prelude::SessionContext;
use sqlemma_client::Guarantee;

use crate::error::AdapterError;
use crate::optimizer::SqlemmaOptimizerRule;
use crate::translate::arrow_to_wire_ty;

use super::opt_diff::{
    ExecResult, OptDiffFinding, OptDiffReport, baseline_logical_rules, execute_sql_catch_panic,
    run_opt_diff_on_context, safe_physical_rules,
};
use super::{DiffCase, ThreeWayFailure, canonical_sorted_bag, record_batches_to_wire_rows};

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

/// Outcome of one official TPC-H query in [`run_tpch_full_suite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TpchFullQueryResult {
    /// Query name (`Q1`..`Q22`).
    pub name: String,
    /// Number of output rows produced by baseline execution.
    pub rows: usize,
    /// Number of rewrite steps applied by `SqlemmaOptimizerRule` (`Equiv`).
    pub trace_len: usize,
    /// Whether `opt-diff` (baseline vs default `DataFusion`) matched cleanly.
    pub opt_diff_ok: bool,
}

/// Summary from [`run_tpch_full_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TpchFullReport {
    /// Per-query results (up to 22).
    pub queries: Vec<TpchFullQueryResult>,
    /// Soundness failures from `SqlemmaOptimizerRule` (`Equiv`).
    pub sqlemma_failures: Vec<ThreeWayFailure>,
    /// Discrepancy findings from `opt-diff` (baseline vs default `DataFusion`).
    pub opt_diff_findings: Vec<OptDiffFinding>,
    /// Full `opt-diff` report across all 22 queries.
    pub opt_diff: OptDiffReport,
}

/// Register all 8 TPC-H tables with full schemas matching
/// `testdata/lingo-db/resources/sql/tpch/initialize.sql` and populated synthetic rows.
#[allow(clippy::too_many_lines)]
pub fn register_tpch_tables(ctx: &SessionContext) -> Result<(), AdapterError> {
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
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "nation",
        Arc::new(MemTable::try_new(nation_schema, vec![vec![nation_batch]])?),
    )?;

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
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let _ = ctx.register_table(
        "part",
        Arc::new(MemTable::try_new(part_schema, vec![vec![part_batch]])?),
    )?;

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
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
        Field::new("ps_supplycost", DataType::Decimal128(12, 2), false),
        Field::new("ps_comment", DataType::Utf8, false),
    ]));
    let ps_cost = Decimal128Array::from(vec![1000, 2500, 1800, 4200, 950, 3100])
        .with_precision_and_scale(12, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_price = Decimal128Array::from(vec![
        10_000, 25_000, 40_000, 60_000, 15_000, 22_000, 33_000, 45_000, 8_000, 19_000, 27_000,
        35_000,
    ])
    .with_precision_and_scale(12, 2)
    .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_disc = Decimal128Array::from(vec![5, 6, 7, 2, 6, 5, 8, 4, 6, 7, 5, 3])
        .with_precision_and_scale(12, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
    let l_tax = Decimal128Array::from(vec![4, 5, 2, 6, 3, 4, 5, 2, 4, 3, 5, 6])
        .with_precision_and_scale(12, 2)
        .map_err(|e| AdapterError::DataFusion(e.into()))?;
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
        .with_physical_optimizer_rules(safe_physical_rules())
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
        .with_physical_optimizer_rules(safe_physical_rules())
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

/// Load all 22 official TPC-H queries from `../testdata/lingo-db/resources/sql/tpch/{1..22}.sql`.
pub fn load_official_tpch_queries() -> Result<Vec<DiffCase>, AdapterError> {
    let dir =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/lingo-db/resources/sql/tpch");
    let mut queries = Vec::with_capacity(22);
    for idx in 1..=22_u32 {
        let path = dir.join(format!("{idx}.sql"));
        let sql = std::fs::read_to_string(&path).map_err(|e| {
            AdapterError::SchemaMismatch(format!("failed to read {}: {e}", path.display()))
        })?;
        queries.push(DiffCase {
            name: format!("Q{idx}"),
            sql,
        });
    }
    Ok(queries)
}

/// Run all 22 official TPC-H queries (`1.sql`..`22.sql`) through both [`SqlemmaOptimizerRule`]
/// (`Guarantee::Equiv`) and `opt-diff` (baseline vs default `DataFusion`), verifying identical
/// Arrow outputs.
pub async fn run_tpch_full_suite(
    api_bin: &Path,
    fuel: u64,
) -> Result<TpchFullReport, AdapterError> {
    let queries = load_official_tpch_queries()?;

    // Include `EliminateCrossJoin` in the TPC-H baseline so 6-way comma joins like Q5 run as
    // hash joins (also originally avoided DF-BUG-003 in DataFusion 47, now fixed in <=56.0.0).
    let mut tpch_base_rules = baseline_logical_rules();
    tpch_base_rules.push(Arc::new(EliminateCrossJoin::new()));

    let base_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(tpch_base_rules.clone())
        .with_physical_optimizer_rules(safe_physical_rules())
        .build();
    let base_ctx = SessionContext::new_with_state(base_state);
    register_tpch_tables(&base_ctx)?;

    let rule = Arc::new(SqlemmaOptimizerRule::spawn(
        api_bin,
        Guarantee::Equiv,
        fuel,
    )?);
    let mut opt_rules = tpch_base_rules;
    opt_rules.push(Arc::clone(&rule) as _);
    let opt_state = SessionStateBuilder::new()
        .with_default_features()
        .with_optimizer_rules(opt_rules)
        .with_physical_optimizer_rules(safe_physical_rules())
        .build();
    let opt_ctx = SessionContext::new_with_state(opt_state);
    register_tpch_tables(&opt_ctx)?;

    // Run opt-diff across all 22 queries.
    let opt_diff = run_opt_diff_on_context(&base_ctx, &queries).await?;
    let finding_names: Vec<String> = opt_diff
        .findings
        .iter()
        .map(|f| f.case_name.clone())
        .collect();

    let mut report = TpchFullReport {
        opt_diff_findings: opt_diff.findings.clone(),
        opt_diff,
        ..TpchFullReport::default()
    };

    for case in &queries {
        let base_res = execute_sql_catch_panic(&base_ctx, &case.sql).await;
        let opt_res = execute_sql_catch_panic(&opt_ctx, &case.sql).await;

        let trace_len = match base_ctx.state().create_logical_plan(&case.sql).await {
            Ok(plan) => match rule.optimize_with_report(&plan) {
                Ok(Some((_, norm))) => norm.trace.len(),
                Ok(None) => 0,
                Err(err) => {
                    report.sqlemma_failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "tpch_full(sqlemma_report)".to_owned(),
                        detail: err.to_string(),
                    });
                    0
                }
            },
            Err(_) => 0,
        };

        let rows = match (&base_res, &opt_res) {
            (ExecResult::Ok(b), ExecResult::Ok(o)) => {
                if b != o {
                    report.sqlemma_failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: "tpch_full(sqlemma)".to_owned(),
                        detail: format!("bag mismatch:\n  base: {b:?}\n  opt:  {o:?}"),
                    });
                }
                b.len()
            }
            (b, o) => {
                report.sqlemma_failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.sql.clone(),
                    check: "tpch_full(sqlemma)".to_owned(),
                    detail: format!("execution failed:\n  base: {b:?}\n  opt:  {o:?}"),
                });
                0
            }
        };

        report.queries.push(TpchFullQueryResult {
            name: case.name.clone(),
            rows,
            trace_len,
            opt_diff_ok: !finding_names.contains(&case.name),
        });
    }

    Ok(report)
}

/// Format a [`TpchFullReport`] as a concise human-readable summary.
pub fn format_tpch_full_report(report: &TpchFullReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[tpch-22] queries={} sqlemma_failures={} opt_diff_findings={}",
        report.queries.len(),
        report.sqlemma_failures.len(),
        report.opt_diff_findings.len()
    );
    for q in &report.queries {
        let _ = writeln!(
            out,
            "  {} rows={} trace_len={} opt_diff_ok={}",
            q.name, q.rows, q.trace_len, q.opt_diff_ok
        );
    }
    for f in &report.sqlemma_failures {
        let _ = writeln!(out, "  FAIL [{}] {} | {}", f.check, f.case_name, f.detail);
    }
    for f in &report.opt_diff_findings {
        let bisect = f
            .bisection
            .as_ref()
            .map_or_else(|| "none".to_owned(), |b| b.detail.clone());
        let _ = writeln!(
            out,
            "  OPT-DIFF [{}] {} | base={} | def={} | {}",
            f.kind.as_str(),
            f.case_name,
            f.baseline_outcome,
            f.default_outcome,
            bisect
        );
    }
    out
}
