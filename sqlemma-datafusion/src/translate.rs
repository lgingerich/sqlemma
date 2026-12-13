use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use datafusion::arrow::datatypes::{DataType, Field, TimeUnit};
use datafusion::common::tree_node::{Transformed, TreeNode};
use datafusion::common::{
    Column, Constraint as DfConstraint, DFSchema, NullEquality, ScalarValue, TableReference,
};
use datafusion::logical_expr::logical_plan::builder::build_join_schema;
use datafusion::logical_expr::{
    Aggregate, BinaryExpr, Case, Cast, Distinct, EmptyRelation, Expr, ExprSchemable, Filter, Join,
    JoinConstraint, JoinType, Limit, LogicalPlan, Operator, Projection, Sort, SortExpr,
    SubqueryAlias, TableScan, Union, Volatility,
};
use serde_json::{Map, Value, json};
use sqlemma_client::{Constraint, OpaqueOpDesc, OpaquePlanDesc, PlanJson, Table, expr as sq_expr};

use crate::error::AdapterError;

const PLACEHOLDER_PREFIX: &str = "__sqlemma_arg_";

/// Stored template for an opaque scalar expression (`Expr.opaqueOp`).
#[derive(Clone, Debug)]
struct OpaqueExprEntry {
    template: Expr,
}

/// Stored template for an opaque relational plan (`Plan.opaquePlan`).
#[derive(Clone, Debug)]
struct OpaquePlanEntry {
    template: LogicalPlan,
}

/// Side table preserving `DataFusion` metadata across a `LogicalPlan` ↔ `PlanJson` round-trip.
///
/// A single `TranslationContext` can also be shared across two `lower_plan` calls (for example in
/// [`crate::TranslationValidator`]) so identical table scans and opaque nodes receive identical
/// identifiers in `sqlemma`'s IR.
#[derive(Clone, Debug, Default)]
pub struct TranslationContext {
    table_scans: HashMap<String, TableScan>,
    opaque_plans: Vec<OpaquePlanEntry>,
    opaque_plan_index: HashMap<String, usize>,
    opaque_exprs: Vec<OpaqueExprEntry>,
    opaque_expr_index: HashMap<String, usize>,
}

impl TranslationContext {
    /// Create an empty translation context.
    pub fn new() -> Self {
        Self::default()
    }

    fn register_table_scan(
        &mut self,
        scan: &TableScan,
        schema_types: &[String],
    ) -> Result<String, AdapterError> {
        let key = table_scan_key(scan);
        if let Some(existing) = self.table_scans.get(&key) {
            let existing_types = df_schema_to_wire(existing.projected_schema.as_ref())?;
            if existing_types != schema_types {
                return Err(AdapterError::SchemaMismatch(format!(
                    "table scan `{key}` registered with conflicting schemas"
                )));
            }
        } else {
            self.table_scans.insert(key.clone(), scan.clone());
        }
        Ok(key)
    }

    fn register_opaque_plan(&mut self, dedup_key: String, template: LogicalPlan) -> usize {
        if let Some(&id) = self.opaque_plan_index.get(&dedup_key) {
            return id;
        }
        let id = self.opaque_plans.len();
        self.opaque_plans.push(OpaquePlanEntry { template });
        self.opaque_plan_index.insert(dedup_key, id);
        id
    }

    fn register_opaque_expr(&mut self, dedup_key: String, template: Expr) -> usize {
        if let Some(&id) = self.opaque_expr_index.get(&dedup_key) {
            return id;
        }
        let id = self.opaque_exprs.len();
        self.opaque_exprs.push(OpaqueExprEntry { template });
        self.opaque_expr_index.insert(dedup_key, id);
        id
    }
}

fn is_identity_projection(scan: &TableScan) -> bool {
    let Some(proj) = &scan.projection else {
        return true;
    };
    let n = scan.source.schema().fields().len();
    proj.len() == n && proj.iter().enumerate().all(|(i, &p)| i == p)
}

fn table_scan_key(scan: &TableScan) -> String {
    if is_identity_projection(scan) && scan.filters.is_empty() && scan.fetch.is_none() {
        scan.table_name.to_string()
    } else {
        format!(
            "{}#proj={:?}#flt={:?}#fetch={:?}",
            scan.table_name, scan.projection, scan.filters, scan.fetch
        )
    }
}

/// Map an Arrow `DataType` to its canonical `sqlemma` `DataFusion` dialect type name.
#[allow(clippy::wildcard_enum_match_arm)]
pub fn arrow_to_wire_ty(dt: &DataType) -> Result<&'static str, AdapterError> {
    match dt {
        DataType::Boolean => Ok("bool"),
        DataType::Int8 => Ok("int8"),
        DataType::Int16 => Ok("int16"),
        DataType::Int32 => Ok("int32"),
        DataType::Int64 => Ok("int64"),
        DataType::UInt8 => Ok("uint8"),
        DataType::UInt16 => Ok("uint16"),
        DataType::UInt32 => Ok("uint32"),
        DataType::UInt64 => Ok("uint64"),
        DataType::Float32 => Ok("float32"),
        DataType::Float64 => Ok("float64"),
        DataType::Utf8 | DataType::LargeUtf8 | DataType::Utf8View => Ok("utf8"),
        DataType::Decimal128(_, _) => Ok("decimal128"),
        DataType::Date32 => Ok("date32"),
        DataType::Timestamp(_, _) => Ok("timestamp"),
        other => Err(AdapterError::UnsupportedType(other.to_string())),
    }
}

fn wire_ty_to_arrow(ty: &str) -> Result<DataType, AdapterError> {
    match ty {
        "bool" => Ok(DataType::Boolean),
        "int8" => Ok(DataType::Int8),
        "int16" => Ok(DataType::Int16),
        "int32" => Ok(DataType::Int32),
        "int64" => Ok(DataType::Int64),
        "uint8" => Ok(DataType::UInt8),
        "uint16" => Ok(DataType::UInt16),
        "uint32" => Ok(DataType::UInt32),
        "uint64" => Ok(DataType::UInt64),
        "float32" => Ok(DataType::Float32),
        "float64" => Ok(DataType::Float64),
        "utf8" => Ok(DataType::Utf8),
        "decimal128" => Ok(DataType::Decimal128(38, 0)),
        "date32" => Ok(DataType::Date32),
        "timestamp" => Ok(DataType::Timestamp(TimeUnit::Nanosecond, None)),
        other => Err(AdapterError::Reconstruction(format!(
            "unknown DataFusion wire type `{other}`"
        ))),
    }
}

fn df_schema_to_wire(schema: &DFSchema) -> Result<Vec<String>, AdapterError> {
    schema
        .fields()
        .iter()
        .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
        .collect()
}

fn is_int_wire_ty(ty: &str) -> bool {
    matches!(
        ty,
        "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32" | "uint64"
    )
}

fn is_signed_int_wire_ty(ty: &str) -> bool {
    matches!(ty, "int8" | "int16" | "int32" | "int64")
}

fn is_float_wire_ty(ty: &str) -> bool {
    matches!(ty, "float32" | "float64")
}

fn is_cast_lowerable(src: &DataType, dst: &DataType) -> bool {
    // Only lower casts that `DataFusion.evalCast` in `Sqlemma/Dialects/DataFusion.lean`
    // actually models:
    // - Identity casts on non-parameterized types (`Boolean`, integers, floats, `Utf8`, `Date32`);
    // - All numeric-to-numeric casts (`Int8..Int64`, `UInt8..UInt64`, `Float32`, `Float64`).
    // Parameterized types (`Decimal128(p, s)`, `Timestamp(unit, tz)`) and unmodeled casts such as
    // `Utf8 -> Date32` or `Int32 -> Utf8` stay as `opaqueOp` so semantics and Arrow metadata are
    // preserved losslessly.
    let is_numeric = |dt: &DataType| {
        matches!(
            dt,
            DataType::Int8
                | DataType::Int16
                | DataType::Int32
                | DataType::Int64
                | DataType::UInt8
                | DataType::UInt16
                | DataType::UInt32
                | DataType::UInt64
                | DataType::Float32
                | DataType::Float64
        )
    };
    let is_simple = |dt: &DataType| {
        is_numeric(dt) || matches!(dt, DataType::Boolean | DataType::Utf8 | DataType::Date32)
    };
    (src == dst && is_simple(src)) || (is_numeric(src) && is_numeric(dst))
}

/// Lower a `DataFusion` [`LogicalPlan`] into `sqlemma`'s `PlanJson` and schema [`Constraint`]s.
///
/// Unmodeled relational operators are wrapped in `opaquePlan` (with their children recursively
/// lowered so `sqlemma` can optimize above and below them), and unmodeled scalar expressions are
/// wrapped in `opaqueOp` with their column references captured in `args[]`.
pub fn lower_plan(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
) -> Result<(PlanJson, Vec<Constraint>), AdapterError> {
    let mut constraints = Vec::new();
    let json = lower_plan_inner(ctx, plan, &mut constraints)?;
    Ok((json, constraints))
}

fn push_unique_constraint(constraints: &mut Vec<Constraint>, c: Constraint) {
    if !constraints.contains(&c) {
        constraints.push(c);
    }
}

fn extract_scan_constraints(scan: &TableScan, table: &Table, constraints: &mut Vec<Constraint>) {
    for (col_idx, field) in scan.projected_schema.fields().iter().enumerate() {
        if !field.is_nullable() {
            push_unique_constraint(
                constraints,
                Constraint::NotNull {
                    table: table.clone(),
                    col: col_idx,
                },
            );
        }
    }

    if let Some(df_constraints) = scan.source.constraints() {
        let map_cols = |source_cols: &[usize]| -> Option<Vec<usize>> {
            match &scan.projection {
                None => Some(source_cols.to_vec()),
                Some(proj) => source_cols
                    .iter()
                    .map(|src_idx| proj.iter().position(|p| p == src_idx))
                    .collect(),
            }
        };
        for c in df_constraints.iter() {
            match c {
                DfConstraint::PrimaryKey(cols) => {
                    if let Some(mapped) = map_cols(cols) {
                        push_unique_constraint(
                            constraints,
                            Constraint::PrimaryKey {
                                table: table.clone(),
                                cols: mapped,
                            },
                        );
                    }
                }
                DfConstraint::Unique(cols) => {
                    if let Some(mapped) = map_cols(cols) {
                        push_unique_constraint(
                            constraints,
                            Constraint::Unique {
                                table: table.clone(),
                                cols: mapped,
                                nulls_not_distinct: false,
                            },
                        );
                    }
                }
            }
        }
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_plan_inner(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    // Validate that the plan's output schema uses only modeled Arrow types.
    let _out_types = df_schema_to_wire(plan.schema().as_ref())?;

    match plan {
        LogicalPlan::TableScan(scan) => {
            let schema_types = df_schema_to_wire(scan.projected_schema.as_ref())?;
            let key = ctx.register_table_scan(scan, &schema_types)?;
            let table = Table {
                name: key,
                schema: schema_types,
            };
            extract_scan_constraints(scan, &table, constraints);
            Ok(PlanJson::scan(&table))
        }
        LogicalPlan::Filter(filter) => {
            let input = lower_plan_inner(ctx, filter.input.as_ref(), constraints)?;
            let pred = lower_expr(ctx, filter.input.schema().as_ref(), &filter.predicate, 0)?;
            Ok(PlanJson::filter(input, pred))
        }
        LogicalPlan::Projection(proj) => {
            let input = lower_plan_inner(ctx, proj.input.as_ref(), constraints)?;
            let mut exprs = Vec::with_capacity(proj.expr.len());
            for e in &proj.expr {
                exprs.push(lower_expr(ctx, proj.input.schema().as_ref(), e, 0)?);
            }
            Ok(PlanJson::project(input, exprs))
        }
        LogicalPlan::Distinct(Distinct::All(input)) => {
            let inner = lower_plan_inner(ctx, input.as_ref(), constraints)?;
            Ok(PlanJson::distinct(inner))
        }
        LogicalPlan::Join(join) => lower_join(ctx, join, plan, constraints),
        LogicalPlan::Union(union) => lower_union(ctx, union, plan, constraints),
        LogicalPlan::Limit(limit) => lower_limit(ctx, limit, plan, constraints),
        LogicalPlan::Sort(sort) => lower_sort(ctx, sort, plan, constraints),
        LogicalPlan::SubqueryAlias(alias) => {
            lower_plan_inner(ctx, alias.input.as_ref(), constraints)
        }
        LogicalPlan::EmptyRelation(empty) => lower_empty_relation(ctx, empty, plan, constraints),
        // Every other LogicalPlan variant (Aggregate, Window, DistinctOn, Repartition,
        // Extension, etc.) is lowered as an opaquePlan barrier while still recursively lowering
        // its children so sqlemma can optimize above and below it.
        _ => lower_opaque_plan(ctx, plan, constraints),
    }
}

fn lower_join(
    ctx: &mut TranslationContext,
    join: &Join,
    full_plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let kind = match join.join_type {
        JoinType::Inner => "inner",
        JoinType::Left => "left",
        JoinType::Full => "full",
        JoinType::LeftSemi => "semi",
        JoinType::LeftAnti => "anti",
        JoinType::Right
        | JoinType::RightSemi
        | JoinType::RightAnti
        | JoinType::LeftMark
        | JoinType::RightMark => {
            return lower_opaque_plan(ctx, full_plan, constraints);
        }
    };

    if !matches!(join.join_constraint, JoinConstraint::On) || join.null_aware {
        return lower_opaque_plan(ctx, full_plan, constraints);
    }

    let left_schema = join.left.schema().as_ref();
    let right_schema = join.right.schema().as_ref();
    let left_ncols = left_schema.fields().len();

    // If a residual join filter is present and left/right schemas collide (e.g. a
    // LeftSemi/LeftAnti self-join with a filter), `concat_df_schemas` cannot construct
    // a collision-free combined schema; preserve as an opaquePlan.
    if join.filter.is_some() && schemas_have_field_collision(left_schema, right_schema) {
        return lower_opaque_plan(ctx, full_plan, constraints);
    }

    // Verify all equijoin pairs have identical Arrow DataTypes (not just wire types) before
    // lowering, so parameterized types like Decimal128(10, 2) vs Decimal128(38, 2) are not
    // conflated.
    let mut conjuncts = Vec::new();
    for (l_expr, r_expr) in &join.on {
        let l_dt = l_expr.get_type(left_schema)?;
        let r_dt = r_expr.get_type(right_schema)?;
        let _ = arrow_to_wire_ty(&l_dt)?;
        let _ = arrow_to_wire_ty(&r_dt)?;
        if l_dt != r_dt {
            return lower_opaque_plan(ctx, full_plan, constraints);
        }
        let l_json = lower_expr(ctx, left_schema, l_expr, 0)?;
        let r_json = lower_expr(ctx, right_schema, r_expr, left_ncols)?;
        let cmp = match join.null_equality {
            NullEquality::NullEqualsNull => not_distinct_json(&l_json, &r_json),
            NullEquality::NullEqualsNothing => sq_expr::eq(l_json, r_json),
        };
        conjuncts.push(cmp);
    }

    if let Some(flt) = &join.filter {
        let combined_schema = concat_df_schemas(left_schema, right_schema)?;
        conjuncts.push(lower_expr(ctx, &combined_schema, flt, 0)?);
    }

    let left_json = lower_plan_inner(ctx, join.left.as_ref(), constraints)?;
    let right_json = lower_plan_inner(ctx, join.right.as_ref(), constraints)?;
    let cond = fold_and(conjuncts);
    Ok(PlanJson::join(kind, left_json, right_json, cond))
}

fn lower_union(
    ctx: &mut TranslationContext,
    union: &Union,
    full_plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let Some((first, rest)) = union.inputs.split_first() else {
        return lower_opaque_plan(ctx, full_plan, constraints);
    };
    if rest.is_empty() {
        return lower_opaque_plan(ctx, full_plan, constraints);
    }
    let mut acc = lower_plan_inner(ctx, first.as_ref(), constraints)?;
    for input in rest {
        let right = lower_plan_inner(ctx, input.as_ref(), constraints)?;
        acc = set_op_json("union", true, acc, right);
    }
    Ok(acc)
}

enum LimitBound {
    Unbounded,
    Literal(usize),
    Dynamic,
}

fn extract_limit_bound(expr: Option<&Expr>) -> LimitBound {
    match expr {
        None => LimitBound::Unbounded,
        Some(Expr::Literal(ScalarValue::Int64(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::Int32(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::UInt64(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(Expr::Literal(ScalarValue::UInt32(Some(n)), _)) => {
            usize::try_from(*n).map_or(LimitBound::Dynamic, LimitBound::Literal)
        }
        Some(_) => LimitBound::Dynamic,
    }
}

fn lower_sort_keys(schema: &DFSchema, exprs: &[SortExpr]) -> Option<Vec<Value>> {
    let mut keys = Vec::with_capacity(exprs.len());
    for se in exprs {
        let Expr::Column(col) = &se.expr else {
            return None;
        };
        let idx = schema.index_of_column(col).ok()?;
        keys.push(json!({
            "col": idx,
            "desc": !se.asc,
            "nullsFirst": se.nulls_first,
        }));
    }
    Some(keys)
}

fn lower_limit(
    ctx: &mut TranslationContext,
    limit: &Limit,
    full_plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let offset = match extract_limit_bound(limit.skip.as_deref()) {
        LimitBound::Unbounded => 0,
        LimitBound::Literal(n) => n,
        LimitBound::Dynamic => return lower_opaque_plan(ctx, full_plan, constraints),
    };
    let fetch_opt = match extract_limit_bound(limit.fetch.as_deref()) {
        LimitBound::Unbounded => None,
        LimitBound::Literal(n) => Some(n),
        LimitBound::Dynamic => return lower_opaque_plan(ctx, full_plan, constraints),
    };

    // If the direct child is a simple column-ref Sort without its own fetch, fold into one
    // sqlemma `limit` node so sort+limit rewrites apply directly.
    if let LogicalPlan::Sort(sort) = limit.input.as_ref()
        && sort.fetch.is_none()
        && let Some(keys) = lower_sort_keys(sort.input.schema().as_ref(), &sort.expr)
    {
        let input = lower_plan_inner(ctx, sort.input.as_ref(), constraints)?;
        return Ok(limit_json(input, &keys, fetch_opt, offset));
    }

    let input = lower_plan_inner(ctx, limit.input.as_ref(), constraints)?;
    Ok(limit_json(input, &[], fetch_opt, offset))
}

fn lower_sort(
    ctx: &mut TranslationContext,
    sort: &Sort,
    full_plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let Some(keys) = lower_sort_keys(sort.input.schema().as_ref(), &sort.expr) else {
        return lower_opaque_plan(ctx, full_plan, constraints);
    };
    let input = lower_plan_inner(ctx, sort.input.as_ref(), constraints)?;
    Ok(limit_json(input, &keys, sort.fetch, 0))
}

fn lower_empty_relation(
    ctx: &mut TranslationContext,
    empty: &EmptyRelation,
    full_plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let schema = df_schema_to_wire(empty.schema.as_ref())?;
    if !empty.produce_one_row {
        Ok(PlanJson::new(json!({
            "values": {
                "schema": schema,
                "rows": []
            }
        })))
    } else if schema.is_empty() {
        Ok(PlanJson::new(json!({
            "values": {
                "schema": [],
                "rows": [[]]
            }
        })))
    } else {
        lower_opaque_plan(ctx, full_plan, constraints)
    }
}

fn lower_opaque_plan(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
    constraints: &mut Vec<Constraint>,
) -> Result<PlanJson, AdapterError> {
    let children = plan.inputs();
    let mut lowered_inputs = Vec::with_capacity(children.len());
    let mut in_schemas = Vec::with_capacity(children.len());
    for child in &children {
        in_schemas.push(df_schema_to_wire(child.schema().as_ref())?);
        lowered_inputs.push(lower_plan_inner(ctx, child, constraints)?);
    }
    let out_schema = df_schema_to_wire(plan.schema().as_ref())?;

    let variant_name = plan_variant_name(plan);
    let dedup_key = format!(
        "{variant_name}|{}|{:?}|{in_schemas:?}|{out_schema:?}",
        plan.display(),
        plan.expressions()
    );
    let id = ctx.register_opaque_plan(dedup_key, plan.clone());

    let desc = OpaquePlanDesc {
        name: format!("df.{variant_name}"),
        payload: id.to_string(),
        ins: in_schemas,
        out: out_schema,
        error_free: false,
        deterministic: false,
    };
    Ok(PlanJson::opaque_plan(&desc, lowered_inputs))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn plan_variant_name(plan: &LogicalPlan) -> &'static str {
    match plan {
        LogicalPlan::Aggregate(_) => "Aggregate",
        LogicalPlan::Window(_) => "Window",
        LogicalPlan::Repartition(_) => "Repartition",
        LogicalPlan::Extension(_) => "Extension",
        LogicalPlan::Distinct(_) => "Distinct",
        LogicalPlan::Join(_) => "Join",
        LogicalPlan::Limit(_) => "Limit",
        LogicalPlan::Sort(_) => "Sort",
        LogicalPlan::Union(_) => "Union",
        LogicalPlan::Values(_) => "Values",
        LogicalPlan::Unnest(_) => "Unnest",
        LogicalPlan::Subquery(_) => "Subquery",
        LogicalPlan::EmptyRelation(_) => "EmptyRelation",
        _ => "LogicalPlan",
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    match expr {
        Expr::Alias(alias) => lower_expr(ctx, schema, &alias.expr, col_offset),
        Expr::Column(col) => {
            let idx = schema.index_of_column(col)?;
            Ok(sq_expr::var(0, col_offset + idx))
        }
        Expr::Literal(scalar, _) => match lower_scalar(scalar)? {
            Some(val) => Ok(val),
            None => lower_opaque_expr(ctx, schema, expr, col_offset),
        },
        Expr::BinaryExpr(bin) => lower_binary_expr(ctx, schema, bin, expr, col_offset),
        Expr::Not(inner) => Ok(sq_expr::not(lower_expr(ctx, schema, inner, col_offset)?)),
        Expr::IsNull(inner) => Ok(sq_expr::is_null(lower_expr(
            ctx, schema, inner, col_offset,
        )?)),
        Expr::IsNotNull(inner) => Ok(sq_expr::not(sq_expr::is_null(lower_expr(
            ctx, schema, inner, col_offset,
        )?))),
        Expr::Negative(inner) => {
            let inner_dt = inner.get_type(schema)?;
            let wire_ty = arrow_to_wire_ty(&inner_dt)?;
            let op_json = if is_signed_int_wire_ty(wire_ty) {
                json!({ "name": "negInt", "ty": wire_ty })
            } else if is_float_wire_ty(wire_ty) {
                json!({ "name": "negFloat", "ty": wire_ty })
            } else if wire_ty == "decimal128" {
                json!({ "name": "negDec" })
            } else {
                return lower_opaque_expr(ctx, schema, expr, col_offset);
            };
            let arg = lower_expr(ctx, schema, inner, col_offset)?;
            Ok(sq_expr::call(op_json, vec![arg]))
        }
        Expr::Cast(cast) => {
            let src_dt = cast.expr.get_type(schema)?;
            let dst_dt = cast.field.data_type();
            if !is_cast_lowerable(&src_dt, dst_dt) {
                return lower_opaque_expr(ctx, schema, expr, col_offset);
            }
            let src_ty = arrow_to_wire_ty(&src_dt)?;
            let dst_ty = arrow_to_wire_ty(dst_dt)?;
            let arg = lower_expr(ctx, schema, &cast.expr, col_offset)?;
            Ok(sq_expr::call(
                json!({ "name": "cast", "src": src_ty, "dst": dst_ty }),
                vec![arg],
            ))
        }
        // Every other Expr variant (ScalarFunction / UDF, Case, InList, Between, Like, etc.)
        // is lowered as an opaqueOp capturing leaf column refs in `args[]`.
        _ => lower_opaque_expr(ctx, schema, expr, col_offset),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_scalar(scalar: &ScalarValue) -> Result<Option<Value>, AdapterError> {
    let lit = |ty: &str, value: Value| json!({ "lit": { "ty": ty, "value": value } });
    let res = match scalar {
        ScalarValue::Boolean(v) => Some(lit("bool", json!(v))),
        ScalarValue::Int8(v) => Some(lit("int8", json!(v))),
        ScalarValue::Int16(v) => Some(lit("int16", json!(v))),
        ScalarValue::Int32(v) => Some(lit("int32", json!(v))),
        ScalarValue::Int64(v) => Some(lit("int64", json!(v))),
        ScalarValue::UInt8(v) => Some(lit("uint8", json!(v))),
        ScalarValue::UInt16(v) => Some(lit("uint16", json!(v))),
        ScalarValue::UInt32(v) => Some(lit("uint32", json!(v))),
        ScalarValue::UInt64(v) => Some(lit("uint64", json!(v))),
        ScalarValue::Float32(v) => Some(lit("float32", json!(v.map(f32::to_bits)))),
        ScalarValue::Float64(v) => Some(lit("float64", json!(v.map(f64::to_bits)))),
        ScalarValue::Utf8(v) => Some(lit("utf8", json!(v))),
        ScalarValue::Decimal128(v, prec, scale) => {
            if *prec != 38 || *scale < 0 {
                None
            } else {
                let scale_u = u32::try_from(*scale).ok();
                match (v, scale_u) {
                    (None, Some(0)) => Some(lit("decimal128", Value::Null)),
                    (Some(coeff), Some(s)) => i64::try_from(*coeff)
                        .ok()
                        .map(|c| lit("decimal128", json!({ "coeff": c, "scale": s }))),
                    _ => None,
                }
            }
        }
        ScalarValue::Date32(v) => Some(lit("date32", json!(v))),
        ScalarValue::TimestampNanosecond(v, None) => Some(lit("timestamp", json!(v))),
        other => {
            // Validate that the scalar's type itself is supported (so unsupported Arrow types
            // like Struct/List still return Err(UnsupportedType) rather than silently wrapping).
            let _ = arrow_to_wire_ty(&other.data_type())?;
            None
        }
    };
    Ok(res)
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_binary_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    full_expr: &Expr,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    let l_dt = bin.left.get_type(schema)?;
    let r_dt = bin.right.get_type(schema)?;
    let l_ty = arrow_to_wire_ty(&l_dt)?;
    let _r_ty = arrow_to_wire_ty(&r_dt)?;

    if l_dt != r_dt {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    }

    match bin.op {
        Operator::And => {
            if l_ty != "bool" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(sq_expr::and(l, r))
        }
        Operator::Or => {
            if l_ty != "bool" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(sq_expr::or(l, r))
        }
        Operator::Eq => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(sq_expr::eq(l, r))
        }
        Operator::IsNotDistinctFrom => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(not_distinct_json(&l, &r))
        }
        Operator::IsDistinctFrom => {
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(sq_expr::not(not_distinct_json(&l, &r)))
        }
        Operator::NotEq => lower_typed_bin_call(ctx, schema, bin, "ne", l_ty, col_offset),
        Operator::Lt => lower_typed_bin_call(ctx, schema, bin, "lt", l_ty, col_offset),
        Operator::LtEq => lower_typed_bin_call(ctx, schema, bin, "le", l_ty, col_offset),
        Operator::Gt => lower_typed_bin_call(ctx, schema, bin, "gt", l_ty, col_offset),
        Operator::GtEq => lower_typed_bin_call(ctx, schema, bin, "ge", l_ty, col_offset),
        Operator::Plus => lower_arith_bin_call(
            ctx, schema, bin, full_expr, l_ty, "addInt", "addFloat", "addDec", col_offset,
        ),
        Operator::Minus => lower_arith_bin_call(
            ctx, schema, bin, full_expr, l_ty, "subInt", "subFloat", "subDec", col_offset,
        ),
        Operator::Multiply => lower_arith_bin_call(
            ctx, schema, bin, full_expr, l_ty, "mulInt", "mulFloat", "mulDec", col_offset,
        ),
        Operator::Divide => lower_arith_bin_call(
            ctx, schema, bin, full_expr, l_ty, "divInt", "divFloat", "divDec", col_offset,
        ),
        Operator::Modulo => lower_arith_bin_call(
            ctx, schema, bin, full_expr, l_ty, "modInt", "modFloat", "modDec", col_offset,
        ),
        Operator::StringConcat => {
            if l_ty != "utf8" {
                return lower_opaque_expr(ctx, schema, full_expr, col_offset);
            }
            let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
            let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
            Ok(sq_expr::call(json!({ "name": "concat" }), vec![l, r]))
        }
        _ => lower_opaque_expr(ctx, schema, full_expr, col_offset),
    }
}

fn lower_typed_bin_call(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    op_name: &str,
    ty: &str,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
    let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
    Ok(sq_expr::call(
        json!({ "name": op_name, "ty": ty }),
        vec![l, r],
    ))
}

#[allow(clippy::too_many_arguments)]
fn lower_arith_bin_call(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    bin: &BinaryExpr,
    full_expr: &Expr,
    ty: &str,
    int_op: &str,
    float_op: &str,
    dec_op: &str,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    let op_json = if is_int_wire_ty(ty) {
        json!({ "name": int_op, "ty": ty })
    } else if is_float_wire_ty(ty) {
        json!({ "name": float_op, "ty": ty })
    } else if ty == "decimal128" {
        json!({ "name": dec_op })
    } else {
        return lower_opaque_expr(ctx, schema, full_expr, col_offset);
    };
    let l = lower_expr(ctx, schema, &bin.left, col_offset)?;
    let r = lower_expr(ctx, schema, &bin.right, col_offset)?;
    Ok(sq_expr::call(op_json, vec![l, r]))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn expr_is_deterministic(expr: &Expr) -> bool {
    let mut det = true;
    let _ = expr.apply(|node| {
        match node {
            Expr::ScalarFunction(func) => {
                if !matches!(func.func.signature().volatility, Volatility::Immutable) {
                    det = false;
                }
            }
            Expr::ScalarSubquery(_)
            | Expr::InSubquery(_)
            | Expr::Exists(_)
            | Expr::OuterReferenceColumn(_, _) => {
                det = false;
            }
            _ => {}
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    det
}

#[allow(clippy::wildcard_enum_match_arm)]
fn check_no_correlated_expr(expr: &Expr) -> Result<(), AdapterError> {
    let mut err: Option<AdapterError> = None;
    let _ = expr.apply(|node| {
        if err.is_some() {
            return Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop);
        }
        match node {
            Expr::OuterReferenceColumn(_, col) => {
                err = Some(AdapterError::UnsupportedExpr(format!(
                    "correlated outer reference `{col}`"
                )));
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
            }
            Expr::ScalarSubquery(sub) if !sub.outer_ref_columns.is_empty() => {
                err = Some(AdapterError::UnsupportedExpr(
                    "correlated scalar subquery".to_owned(),
                ));
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
            }
            Expr::InSubquery(sub) if !sub.subquery.outer_ref_columns.is_empty() => {
                err = Some(AdapterError::UnsupportedExpr(
                    "correlated IN subquery".to_owned(),
                ));
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
            }
            Expr::Exists(ex) if !ex.subquery.outer_ref_columns.is_empty() => {
                err = Some(AdapterError::UnsupportedExpr(
                    "correlated EXISTS subquery".to_owned(),
                ));
                Ok(datafusion::common::tree_node::TreeNodeRecursion::Stop)
            }
            _ => Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue),
        }
    });
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn lower_opaque_expr(
    ctx: &mut TranslationContext,
    schema: &DFSchema,
    expr: &Expr,
    col_offset: usize,
) -> Result<Value, AdapterError> {
    check_no_correlated_expr(expr)?;
    let ret_dt = expr.get_type(schema)?;
    let ret_ty = arrow_to_wire_ty(&ret_dt)?.to_owned();

    // Capture all leaf column references into `args[]` and replace them with synthetic
    // placeholder columns in the stored template expression.
    let mut col_to_pos: HashMap<usize, usize> = HashMap::new();
    let mut arg_types: Vec<String> = Vec::new();
    let mut args: Vec<Value> = Vec::new();
    let mut first_err: Option<AdapterError> = None;

    let transformed = expr.clone().transform_up(|node| match node {
        Expr::Column(col) => {
            let idx = match schema.index_of_column(&col) {
                Ok(i) => i,
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(AdapterError::DataFusion(e));
                    }
                    return Ok(Transformed::no(Expr::Column(col)));
                }
            };
            let pos = if let Some(&existing) = col_to_pos.get(&idx) {
                existing
            } else {
                let Some(field) = schema.fields().get(idx) else {
                    if first_err.is_none() {
                        first_err = Some(AdapterError::SchemaMismatch(format!(
                            "column index {idx} out of bounds"
                        )));
                    }
                    return Ok(Transformed::no(Expr::Column(col)));
                };
                let wire_ty = match arrow_to_wire_ty(field.data_type()) {
                    Ok(t) => t.to_owned(),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                        return Ok(Transformed::no(Expr::Column(col)));
                    }
                };
                let p = args.len();
                col_to_pos.insert(idx, p);
                arg_types.push(wire_ty);
                args.push(sq_expr::var(0, col_offset + idx));
                p
            };
            let placeholder = Column::new_unqualified(format!("{PLACEHOLDER_PREFIX}{pos}"));
            Ok(Transformed::yes(Expr::Column(placeholder)))
        }
        other => Ok(Transformed::no(other)),
    })?;

    if let Some(err) = first_err {
        return Err(err);
    }

    let name = match expr {
        Expr::ScalarFunction(func) => format!("df.udf.{}", func.func.name()),
        Expr::Case(_) => "df.Case".to_owned(),
        Expr::InList(_) => "df.InList".to_owned(),
        Expr::Between(_) => "df.Between".to_owned(),
        Expr::Like(_) => "df.Like".to_owned(),
        _ => "df.Expr".to_owned(),
    };
    let deterministic = expr_is_deterministic(expr);
    let template = transformed.data;
    let dedup_key = format!("{name}|{template:?}|{arg_types:?}|{ret_ty}|{deterministic}");
    let id = ctx.register_opaque_expr(dedup_key, template);

    let desc = OpaqueOpDesc {
        name,
        payload: id.to_string(),
        args: arg_types,
        ret: ret_ty,
        error_free: false,
        strict: false,
        deterministic,
    };
    Ok(sq_expr::opaque_op(&desc, args))
}

fn not_distinct_json(left: &Value, right: &Value) -> Value {
    json!({ "notDistinct": { "left": left, "right": right } })
}

fn set_op_json(op: &str, all: bool, left: PlanJson, right: PlanJson) -> PlanJson {
    PlanJson::new(json!({
        "setOp": {
            "op": op,
            "all": all,
            "left": left.into_value(),
            "right": right.into_value(),
        }
    }))
}

fn limit_json(input: PlanJson, order: &[Value], fetch: Option<usize>, offset: usize) -> PlanJson {
    PlanJson::new(json!({
        "limit": {
            "input": input.into_value(),
            "order": order,
            "fetch": fetch,
            "offset": offset,
        }
    }))
}

fn fold_and(mut conjuncts: Vec<Value>) -> Value {
    if conjuncts.is_empty() {
        return sq_expr::lit_bool(Some(true));
    }
    let first = conjuncts.remove(0);
    conjuncts.into_iter().fold(first, sq_expr::and)
}

fn concat_df_schemas(left: &DFSchema, right: &DFSchema) -> Result<DFSchema, AdapterError> {
    let mut fields = Vec::with_capacity(left.fields().len() + right.fields().len());
    for (qual, field) in left.iter() {
        fields.push((qual.cloned(), Arc::clone(field)));
    }
    for (qual, field) in right.iter() {
        fields.push((qual.cloned(), Arc::clone(field)));
    }
    Ok(DFSchema::new_with_metadata(fields, HashMap::new())?)
}

/// Reconstruct a `DataFusion` [`LogicalPlan`] from `sqlemma`'s `PlanJson` using the metadata
/// captured in `ctx` during [`lower_plan`], aligning the output schema to `target_schema`.
pub fn reconstruct_plan(
    ctx: &TranslationContext,
    plan_json: &PlanJson,
    target_schema: &DFSchema,
) -> Result<LogicalPlan, AdapterError> {
    let mut alias_counter = 0_usize;
    let plan = reconstruct_plan_inner(ctx, plan_json.as_value(), &mut alias_counter)?;
    align_plan_schema(plan, target_schema)
}

fn single_entry(v: &Value) -> Result<(&str, &Value), AdapterError> {
    let obj = v
        .as_object()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected JSON object, got: {v}")))?;
    if obj.len() != 1 {
        return Err(AdapterError::Reconstruction(format!(
            "expected single-key JSON object, got {} keys",
            obj.len()
        )));
    }
    let (k, val) = obj
        .iter()
        .next()
        .ok_or_else(|| AdapterError::Reconstruction("empty JSON object".to_owned()))?;
    Ok((k.as_str(), val))
}

fn req_field<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a Value, AdapterError> {
    obj.get(key)
        .ok_or_else(|| AdapterError::Reconstruction(format!("missing required field `{key}`")))
}

fn req_obj<'a>(v: &'a Value, what: &str) -> Result<&'a Map<String, Value>, AdapterError> {
    v.as_object()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected JSON object for {what}")))
}

fn req_str<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a str, AdapterError> {
    req_field(obj, key)?
        .as_str()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected string for field `{key}`")))
}

fn req_bool(obj: &Map<String, Value>, key: &str) -> Result<bool, AdapterError> {
    req_field(obj, key)?
        .as_bool()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected bool for field `{key}`")))
}

fn req_usize(obj: &Map<String, Value>, key: &str) -> Result<usize, AdapterError> {
    let n = req_field(obj, key)?.as_u64().ok_or_else(|| {
        AdapterError::Reconstruction(format!("expected non-negative integer for field `{key}`"))
    })?;
    usize::try_from(n).map_err(|_| {
        AdapterError::Reconstruction(format!("integer {n} for field `{key}` overflows usize"))
    })
}

fn req_arr<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a Vec<Value>, AdapterError> {
    req_field(obj, key)?
        .as_array()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected array for field `{key}`")))
}

fn reconstruct_plan_inner(
    ctx: &TranslationContext,
    v: &Value,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let (tag, body) = single_entry(v)?;
    match tag {
        "scan" => {
            let obj = req_obj(body, "scan")?;
            let name = req_str(obj, "name")?;
            let scan = ctx.table_scans.get(name).ok_or_else(|| {
                AdapterError::Reconstruction(format!("unknown table scan `{name}` in context"))
            })?;
            Ok(LogicalPlan::TableScan(scan.clone()))
        }
        "values" => reconstruct_values(ctx, body),
        "filter" => {
            let obj = req_obj(body, "filter")?;
            let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, alias_counter)?;
            let pred = reconstruct_expr(ctx, input.schema().as_ref(), req_field(obj, "pred")?)?;
            // Merge stacked `Filter(b, Filter(a, p))` into `Filter(a AND b, p)` when `b` is
            // statically error-free (sound by `filterMerge_sound`). This avoids DataFusion's
            // `FilterExec` interval-analysis bug where an outer `FilterExec` over an unsatisfiable
            // inner `FilterExec` attempts to cast a literal to `DataType::Null`.
            if let LogicalPlan::Filter(inner) = input {
                if expr_is_statically_error_free(&pred, inner.input.schema().as_ref()) {
                    let combined = inner.predicate.and(pred);
                    return Ok(LogicalPlan::Filter(Filter::try_new(combined, inner.input)?));
                }
                return Ok(LogicalPlan::Filter(Filter::try_new(
                    pred,
                    Arc::new(LogicalPlan::Filter(inner)),
                )?));
            }
            Ok(LogicalPlan::Filter(Filter::try_new(pred, Arc::new(input))?))
        }
        "project" => {
            let obj = req_obj(body, "project")?;
            let input = reconstruct_plan_inner(ctx, req_field(obj, "input")?, alias_counter)?;
            let raw_exprs = req_arr(obj, "exprs")?;
            let mut exprs = Vec::with_capacity(raw_exprs.len());
            for e in raw_exprs {
                exprs.push(reconstruct_expr(ctx, input.schema().as_ref(), e)?);
            }
            let deduped = deduplicate_projection_exprs(exprs);
            Ok(LogicalPlan::Projection(Projection::try_new(
                deduped,
                Arc::new(input),
            )?))
        }
        "distinct" => {
            let input = reconstruct_plan_inner(ctx, body, alias_counter)?;
            Ok(LogicalPlan::Distinct(Distinct::All(Arc::new(input))))
        }
        "join" => reconstruct_join(ctx, body, alias_counter),
        "setOp" => reconstruct_set_op(ctx, body, alias_counter),
        "limit" => reconstruct_limit(ctx, body, alias_counter),
        "opaquePlan" => reconstruct_opaque_plan(ctx, body, alias_counter),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported plan node `{other}` in reconstruction"
        ))),
    }
}

fn fields_collide(
    q1: Option<&TableReference>,
    name1: &str,
    q2: Option<&TableReference>,
    name2: &str,
) -> bool {
    name1 == name2 && (q1 == q2 || q1.is_none() || q2.is_none())
}

fn deduplicate_projection_exprs(exprs: Vec<Expr>) -> Vec<Expr> {
    let mut seen: Vec<(Option<TableReference>, String)> = Vec::with_capacity(exprs.len());
    let mut out = Vec::with_capacity(exprs.len());
    for (i, expr) in exprs.into_iter().enumerate() {
        let (q, name) = expr.qualified_name();
        let collides = seen
            .iter()
            .any(|(sq, sname)| fields_collide(sq.as_ref(), sname, q.as_ref(), &name));
        if collides {
            let mut alias = format!("__sqlemma_c{i}");
            let mut suffix = 0_usize;
            while seen
                .iter()
                .any(|(sq, sname)| fields_collide(sq.as_ref(), sname, None, &alias))
            {
                suffix += 1;
                alias = format!("__sqlemma_c{i}_{suffix}");
            }
            seen.push((None, alias.clone()));
            out.push(expr.alias(alias));
        } else {
            seen.push((q, name));
            out.push(expr);
        }
    }
    out
}

fn reconstruct_values(ctx: &TranslationContext, body: &Value) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "values")?;
    let schema_arr = req_arr(obj, "schema")?;
    let rows_arr = req_arr(obj, "rows")?;

    let mut fields = Vec::with_capacity(schema_arr.len());
    for (i, ty_val) in schema_arr.iter().enumerate() {
        let ty_str = ty_val.as_str().ok_or_else(|| {
            AdapterError::Reconstruction("values schema entry must be a string".to_owned())
        })?;
        let dt = wire_ty_to_arrow(ty_str)?;
        fields.push((None, Arc::new(Field::new(format!("c{i}"), dt, true))));
    }
    let df_schema = Arc::new(DFSchema::new_with_metadata(fields, HashMap::new())?);

    if rows_arr.is_empty() {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: false,
            schema: df_schema,
        }));
    }
    if rows_arr.len() == 1 && schema_arr.is_empty() {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: true,
            schema: df_schema,
        }));
    }

    let empty_schema = DFSchema::empty();
    let mut values = Vec::with_capacity(rows_arr.len());
    for row_val in rows_arr {
        let row_elems = row_val.as_array().ok_or_else(|| {
            AdapterError::Reconstruction("values row must be an array".to_owned())
        })?;
        let mut row_exprs = Vec::with_capacity(row_elems.len());
        for elem in row_elems {
            row_exprs.push(reconstruct_expr(ctx, &empty_schema, elem)?);
        }
        values.push(row_exprs);
    }
    Ok(LogicalPlan::Values(datafusion::logical_expr::Values {
        schema: df_schema,
        values,
    }))
}

fn schemas_have_field_collision(left: &DFSchema, right: &DFSchema) -> bool {
    left.iter().any(|(q1, f1)| {
        right
            .iter()
            .any(|(q2, f2)| fields_collide(q1, f1.name(), q2, f2.name()))
    })
}

fn schema_has_duplicate_field_names(schema: &DFSchema) -> bool {
    let mut names = HashSet::with_capacity(schema.fields().len());
    schema
        .fields()
        .iter()
        .any(|f| !names.insert(f.name().as_str()))
}

#[allow(clippy::wildcard_enum_match_arm)]
fn split_and_conjuncts(expr: Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::BinaryExpr(BinaryExpr {
            left,
            op: Operator::And,
            right,
        }) => {
            split_and_conjuncts(*left, out);
            split_and_conjuncts(*right, out);
        }
        other => out.push(other),
    }
}

fn expr_refs_only_schema(expr: &Expr, schema: &DFSchema) -> bool {
    let mut ok = true;
    let _ = expr.apply(|node| {
        if let Expr::Column(col) = node
            && schema.index_of_column(col).is_err()
        {
            ok = false;
        }
        Ok(datafusion::common::tree_node::TreeNodeRecursion::Continue)
    });
    ok
}

#[allow(clippy::wildcard_enum_match_arm)]
fn reconstruct_join(
    ctx: &TranslationContext,
    body: &Value,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "join")?;
    let kind_str = req_str(obj, "kind")?;
    let join_type = match kind_str {
        "inner" => JoinType::Inner,
        "left" => JoinType::Left,
        "full" => JoinType::Full,
        "semi" => JoinType::LeftSemi,
        "anti" => JoinType::LeftAnti,
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unsupported join kind `{other}` in reconstruction"
            )));
        }
    };

    let left = reconstruct_plan_inner(ctx, req_field(obj, "left")?, alias_counter)?;
    let mut right = reconstruct_plan_inner(ctx, req_field(obj, "right")?, alias_counter)?;

    // Avoid DataFusion duplicate-field errors on self-joins, multi-way self-joins, or
    // unqualified-vs-qualified name collisions.
    if schemas_have_field_collision(left.schema().as_ref(), right.schema().as_ref()) {
        let alias_idx = *alias_counter;
        *alias_counter += 1;
        let alias_name = format!("__sqlemma_r_{alias_idx}");
        let needs_rename = schema_has_duplicate_field_names(right.schema().as_ref())
            || left.schema().iter().any(|(lq, lf)| {
                lq.is_none()
                    && right
                        .schema()
                        .fields()
                        .iter()
                        .any(|rf| rf.name() == lf.name())
            });
        if needs_rename {
            let proj_exprs: Vec<Expr> = right
                .schema()
                .iter()
                .enumerate()
                .map(|(i, (q, f))| {
                    Expr::Column(Column::from((q, f.as_ref())))
                        .alias(format!("__sqlemma_r_{alias_idx}_c{i}"))
                })
                .collect();
            right = LogicalPlan::Projection(Projection::try_new(proj_exprs, Arc::new(right))?);
        }
        right = LogicalPlan::SubqueryAlias(SubqueryAlias::try_new(Arc::new(right), alias_name)?);
    }

    let combined = concat_df_schemas(left.schema().as_ref(), right.schema().as_ref())?;
    let cond_expr = reconstruct_expr(ctx, &combined, req_field(obj, "cond")?)?;

    // Partition top-level AND conjuncts into equijoin `on` pairs and residual `filter` so
    // DataFusion can use HashJoinExec for equijoins.
    let mut conjuncts = Vec::new();
    split_and_conjuncts(cond_expr, &mut conjuncts);

    let mut on: Vec<(Expr, Expr)> = Vec::new();
    let mut filter_parts: Vec<Expr> = Vec::new();
    let mut null_eq_mode: Option<bool> = None;

    for conj in conjuncts {
        match conj {
            Expr::Literal(ScalarValue::Boolean(Some(true)), _) => {
                // `TRUE` is a vacuous join condition conjunct.
            }
            Expr::BinaryExpr(BinaryExpr {
                left: l,
                op: op @ (Operator::Eq | Operator::IsNotDistinctFrom),
                right: r,
            }) => {
                let is_null_eq = op == Operator::IsNotDistinctFrom;
                let mode_compatible = null_eq_mode.is_none() || null_eq_mode == Some(is_null_eq);
                if mode_compatible
                    && expr_refs_only_schema(&l, left.schema().as_ref())
                    && expr_refs_only_schema(&r, right.schema().as_ref())
                {
                    null_eq_mode = Some(is_null_eq);
                    on.push((*l, *r));
                } else if mode_compatible
                    && expr_refs_only_schema(&r, left.schema().as_ref())
                    && expr_refs_only_schema(&l, right.schema().as_ref())
                {
                    null_eq_mode = Some(is_null_eq);
                    on.push((*r, *l));
                } else {
                    filter_parts.push(Expr::BinaryExpr(BinaryExpr::new(l, op, r)));
                }
            }
            other => filter_parts.push(other),
        }
    }

    let null_equality = null_equality_from_flag(null_eq_mode.unwrap_or(false));
    let filter = filter_parts.into_iter().reduce(Expr::and);
    let schema = Arc::new(build_join_schema(
        left.schema().as_ref(),
        right.schema().as_ref(),
        &join_type,
    )?);

    Ok(LogicalPlan::Join(Join {
        left: Arc::new(left),
        right: Arc::new(right),
        on,
        filter,
        join_type,
        join_constraint: JoinConstraint::On,
        schema,
        null_equality,
        null_aware: false,
        null_aware_value_keys: 0,
    }))
}

fn null_equality_from_flag(null_equals_null: bool) -> NullEquality {
    if null_equals_null {
        NullEquality::NullEqualsNull
    } else {
        NullEquality::NullEqualsNothing
    }
}

fn reconstruct_set_op(
    ctx: &TranslationContext,
    body: &Value,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "setOp")?;
    let op = req_str(obj, "op")?;
    let all = req_bool(obj, "all")?;
    if op != "union" {
        return Err(AdapterError::Reconstruction(format!(
            "unsupported setOp `{op}` in DataFusion reconstruction"
        )));
    }
    let left = reconstruct_plan_inner(ctx, req_field(obj, "left")?, alias_counter)?;
    let right_raw = reconstruct_plan_inner(ctx, req_field(obj, "right")?, alias_counter)?;
    let right = align_plan_schema(right_raw, left.schema().as_ref())?;
    // DataFusion `Union` schemas must have unqualified (`None`) fields so `type_coercion`
    // and outer `Projection` alignment agree on field qualifiers.
    let union_fields: Vec<(Option<TableReference>, Arc<Field>)> = left
        .schema()
        .fields()
        .iter()
        .zip(right.schema().fields().iter())
        .map(|(lf, rf)| {
            (
                None,
                Arc::new(Field::new(
                    lf.name(),
                    lf.data_type().clone(),
                    lf.is_nullable() || rf.is_nullable(),
                )),
            )
        })
        .collect();
    let schema = Arc::new(DFSchema::new_with_metadata(union_fields, HashMap::new())?);
    let union_plan = LogicalPlan::Union(Union {
        inputs: vec![Arc::new(left), Arc::new(right)],
        schema,
    });
    if all {
        Ok(union_plan)
    } else {
        Ok(LogicalPlan::Distinct(Distinct::All(Arc::new(union_plan))))
    }
}

fn reconstruct_limit(
    ctx: &TranslationContext,
    body: &Value,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "limit")?;
    let mut plan = reconstruct_plan_inner(ctx, req_field(obj, "input")?, alias_counter)?;
    let order_arr = req_arr(obj, "order")?;
    let fetch = if req_field(obj, "fetch")?.is_null() {
        None
    } else {
        let v = req_field(obj, "fetch")?;
        let n = v.as_u64().ok_or_else(|| {
            AdapterError::Reconstruction("limit fetch must be null or integer".to_owned())
        })?;
        Some(usize::try_from(n).map_err(|_| {
            AdapterError::Reconstruction(format!("limit fetch {n} overflows usize"))
        })?)
    };
    let offset = req_usize(obj, "offset")?;

    if !order_arr.is_empty() {
        let mut sort_exprs = Vec::with_capacity(order_arr.len());
        for k in order_arr {
            let kobj = req_obj(k, "sortKey")?;
            let col_idx = req_usize(kobj, "col")?;
            let desc = req_bool(kobj, "desc")?;
            let nulls_first = req_bool(kobj, "nullsFirst")?;
            let col_expr = column_expr_at(plan.schema().as_ref(), col_idx)?;
            sort_exprs.push(SortExpr::new(col_expr, !desc, nulls_first));
        }
        // DataFusion's TopK physical operator panics (`assertion failed: k > 0`) on
        // `Sort { fetch: Some(0) }`. Keep `LIMIT 0` as an outer `LogicalPlan::Limit` node.
        let fold_fetch_into_sort = offset == 0 && fetch != Some(0);
        let sort_fetch = if fold_fetch_into_sort { fetch } else { None };
        plan = LogicalPlan::Sort(Sort {
            expr: sort_exprs,
            input: Arc::new(plan),
            fetch: sort_fetch,
        });
        if fold_fetch_into_sort {
            return Ok(plan);
        }
    }

    if fetch.is_some() || offset > 0 {
        let skip = if offset > 0 {
            let offset_i64 = i64::try_from(offset).map_err(|_| {
                AdapterError::Reconstruction(format!("limit offset {offset} overflows i64"))
            })?;
            Some(Box::new(Expr::Literal(
                ScalarValue::Int64(Some(offset_i64)),
                None,
            )))
        } else {
            None
        };
        let fetch_expr = match fetch {
            None => None,
            Some(f) => {
                let f_i64 = i64::try_from(f).map_err(|_| {
                    AdapterError::Reconstruction(format!("limit fetch {f} overflows i64"))
                })?;
                Some(Box::new(Expr::Literal(
                    ScalarValue::Int64(Some(f_i64)),
                    None,
                )))
            }
        };
        plan = LogicalPlan::Limit(Limit {
            skip,
            fetch: fetch_expr,
            input: Arc::new(plan),
        });
    }
    Ok(plan)
}

fn reconstruct_opaque_plan(
    ctx: &TranslationContext,
    body: &Value,
    alias_counter: &mut usize,
) -> Result<LogicalPlan, AdapterError> {
    let obj = req_obj(body, "opaquePlan")?;
    let op_obj = req_obj(req_field(obj, "op")?, "opaquePlan.op")?;
    let payload = req_str(op_obj, "payload")?;
    let id: usize = payload.parse().map_err(|_| {
        AdapterError::Reconstruction(format!("invalid opaquePlan payload id `{payload}`"))
    })?;
    let entry = ctx.opaque_plans.get(id).ok_or_else(|| {
        AdapterError::Reconstruction(format!("unknown opaquePlan id {id} in context"))
    })?;

    let raw_inputs = req_arr(obj, "inputs")?;
    let orig_inputs = entry.template.inputs();
    if raw_inputs.len() != orig_inputs.len() {
        return Err(AdapterError::Reconstruction(format!(
            "opaquePlan id {id} expected {} inputs, got {}",
            orig_inputs.len(),
            raw_inputs.len()
        )));
    }

    let mut aligned_children = Vec::with_capacity(raw_inputs.len());
    for (raw_child, orig_child) in raw_inputs.iter().zip(orig_inputs.iter()) {
        let child = reconstruct_plan_inner(ctx, raw_child, alias_counter)?;
        let aligned = align_plan_schema(child, orig_child.schema().as_ref())?;
        aligned_children.push(aligned);
    }

    // DataFusion's SQL planner can produce an `Aggregate` with duplicate `group_expr` entries
    // (e.g. `GROUP BY col0, col0`) whose logical `DFSchema` has deduplicated fields while
    // physical `AggregateExec` still emits one column per `group_expr`. If `sqlemma` eliminates
    // an identity `Projection` above the `Aggregate`, the bare `AggregateExec` would emit extra
    // columns unless we deduplicate `group_expr` to match `agg.schema`.
    if let LogicalPlan::Aggregate(agg) = &entry.template
        && aligned_children.len() == 1
        && !agg
            .group_expr
            .iter()
            .any(|e| matches!(e, Expr::GroupingSet(_)))
        && agg.group_expr.len() + agg.aggr_expr.len() > agg.schema.fields().len()
    {
        let mut deduped_group = Vec::with_capacity(agg.group_expr.len());
        for g in &agg.group_expr {
            if !deduped_group.contains(g) {
                deduped_group.push(g.clone());
            }
        }
        if deduped_group.len() + agg.aggr_expr.len() == agg.schema.fields().len() {
            let child = aligned_children.remove(0);
            return Ok(LogicalPlan::Aggregate(Aggregate::try_new_with_schema(
                Arc::new(child),
                deduped_group,
                agg.aggr_expr.clone(),
                Arc::clone(&agg.schema),
            )?));
        }
    }

    Ok(entry
        .template
        .with_new_exprs(entry.template.expressions(), aligned_children)?)
}

#[allow(clippy::wildcard_enum_match_arm)]
fn is_error_free_cast(src: &DataType, dst: &DataType) -> bool {
    if src == dst {
        return true;
    }
    matches!(
        (src, dst),
        (
            DataType::Int8,
            DataType::Int16 | DataType::Int32 | DataType::Int64
        ) | (DataType::Int16, DataType::Int32 | DataType::Int64)
            | (DataType::Int32, DataType::Int64)
            | (
                DataType::UInt8,
                DataType::UInt16
                    | DataType::UInt32
                    | DataType::UInt64
                    | DataType::Int16
                    | DataType::Int32
                    | DataType::Int64
            )
            | (
                DataType::UInt16,
                DataType::UInt32 | DataType::UInt64 | DataType::Int32 | DataType::Int64
            )
            | (DataType::UInt32, DataType::UInt64 | DataType::Int64)
            | (DataType::Float32, DataType::Float64)
            | (
                DataType::Int8
                    | DataType::Int16
                    | DataType::Int32
                    | DataType::Int64
                    | DataType::UInt8
                    | DataType::UInt16
                    | DataType::UInt32
                    | DataType::UInt64,
                DataType::Float32 | DataType::Float64
            )
    )
}

/// Conservative static check that `expr` cannot raise a runtime error on any input row.
///
/// Mirrors `filterMerge_sound`'s side condition: used only when coalescing stacked `Filter`
/// nodes during reconstruction so merging can never introduce a spurious error on filtered rows.
#[allow(clippy::wildcard_enum_match_arm)]
fn expr_is_statically_error_free(expr: &Expr, schema: &DFSchema) -> bool {
    match expr {
        Expr::Column(_) | Expr::Literal(_, _) => true,
        Expr::Alias(a) => expr_is_statically_error_free(&a.expr, schema),
        Expr::Not(e)
        | Expr::IsNull(e)
        | Expr::IsNotNull(e)
        | Expr::IsTrue(e)
        | Expr::IsFalse(e)
        | Expr::IsUnknown(e)
        | Expr::IsNotTrue(e)
        | Expr::IsNotFalse(e)
        | Expr::IsNotUnknown(e) => expr_is_statically_error_free(e, schema),
        Expr::BinaryExpr(bin) => {
            matches!(
                bin.op,
                Operator::And
                    | Operator::Or
                    | Operator::Eq
                    | Operator::NotEq
                    | Operator::Lt
                    | Operator::LtEq
                    | Operator::Gt
                    | Operator::GtEq
                    | Operator::IsDistinctFrom
                    | Operator::IsNotDistinctFrom
            ) && expr_is_statically_error_free(&bin.left, schema)
                && expr_is_statically_error_free(&bin.right, schema)
        }
        Expr::Between(b) => {
            expr_is_statically_error_free(&b.expr, schema)
                && expr_is_statically_error_free(&b.low, schema)
                && expr_is_statically_error_free(&b.high, schema)
        }
        Expr::InList(in_list) => {
            expr_is_statically_error_free(&in_list.expr, schema)
                && in_list
                    .list
                    .iter()
                    .all(|e| expr_is_statically_error_free(e, schema))
        }
        Expr::Cast(cast) => {
            expr_is_statically_error_free(&cast.expr, schema)
                && cast
                    .expr
                    .get_type(schema)
                    .is_ok_and(|src_dt| is_error_free_cast(&src_dt, cast.field.data_type()))
        }
        _ => false,
    }
}

fn align_plan_schema(plan: LogicalPlan, target: &DFSchema) -> Result<LogicalPlan, AdapterError> {
    let cur = plan.schema();
    if cur.fields().len() != target.fields().len() {
        return Err(AdapterError::SchemaMismatch(format!(
            "cannot align plan schema of {} columns to target of {} columns",
            cur.fields().len(),
            target.fields().len()
        )));
    }

    let already_matches = cur.iter().zip(target.iter()).all(|((cq, cf), (tq, tf))| {
        cq == tq && cf.name() == tf.name() && cf.data_type() == tf.data_type()
    });
    if already_matches {
        return Ok(plan);
    }

    if let LogicalPlan::EmptyRelation(empty) = plan {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: empty.produce_one_row,
            schema: Arc::new(target.clone()),
        }));
    }

    let exprs: Vec<Expr> = cur
        .iter()
        .zip(target.iter())
        .map(|((cq, cf), (tq, tf))| {
            let col_expr = Expr::Column(Column::from((cq, cf.as_ref())));
            let typed_expr = if cf.data_type() == tf.data_type() {
                col_expr
            } else {
                Expr::Cast(Cast::new(Box::new(col_expr), tf.data_type().clone()))
            };
            typed_expr.alias_qualified(tq.cloned(), tf.name())
        })
        .collect();
    Ok(LogicalPlan::Projection(Projection::try_new(
        exprs,
        Arc::new(plan),
    )?))
}

fn column_expr_at(schema: &DFSchema, idx: usize) -> Result<Expr, AdapterError> {
    let (qual, field) = schema.iter().nth(idx).ok_or_else(|| {
        AdapterError::Reconstruction(format!(
            "column index {idx} out of bounds for schema of length {}",
            schema.fields().len()
        ))
    })?;
    Ok(Expr::Column(Column::from((qual, field.as_ref()))))
}

fn reconstruct_expr(
    ctx: &TranslationContext,
    schema: &DFSchema,
    v: &Value,
) -> Result<Expr, AdapterError> {
    let (tag, body) = single_entry(v)?;
    match tag {
        "var" => {
            let obj = req_obj(body, "var")?;
            let depth = req_usize(obj, "depth")?;
            if depth != 0 {
                return Err(AdapterError::Reconstruction(format!(
                    "correlated variable depth {depth} not supported in DataFusion reconstruction"
                )));
            }
            let col_idx = req_usize(obj, "col")?;
            column_expr_at(schema, col_idx)
        }
        "lit" => reconstruct_literal(body),
        "and" => {
            let obj = req_obj(body, "and")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::And,
                Box::new(r),
            )))
        }
        "or" => {
            let obj = req_obj(body, "or")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Or,
                Box::new(r),
            )))
        }
        "not" => {
            let inner = reconstruct_expr(ctx, schema, body)?;
            Ok(Expr::Not(Box::new(inner)))
        }
        "isNull" => {
            let inner = reconstruct_expr(ctx, schema, body)?;
            Ok(Expr::IsNull(Box::new(inner)))
        }
        "eq" => {
            let obj = req_obj(body, "eq")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::Eq,
                Box::new(r),
            )))
        }
        "notDistinct" => {
            let obj = req_obj(body, "notDistinct")?;
            let l = reconstruct_expr(ctx, schema, req_field(obj, "left")?)?;
            let r = reconstruct_expr(ctx, schema, req_field(obj, "right")?)?;
            Ok(Expr::BinaryExpr(BinaryExpr::new(
                Box::new(l),
                Operator::IsNotDistinctFrom,
                Box::new(r),
            )))
        }
        "ite" => {
            let obj = req_obj(body, "ite")?;
            let cond = reconstruct_expr(ctx, schema, req_field(obj, "cond")?)?;
            let then_e = reconstruct_expr(ctx, schema, req_field(obj, "then")?)?;
            let else_e = reconstruct_expr(ctx, schema, req_field(obj, "else")?)?;
            Ok(Expr::Case(Case::new(
                None,
                vec![(Box::new(cond), Box::new(then_e))],
                Some(Box::new(else_e)),
            )))
        }
        "coalesce" => {
            let obj = req_obj(body, "coalesce")?;
            let first = reconstruct_expr(ctx, schema, req_field(obj, "first")?)?;
            let second = reconstruct_expr(ctx, schema, req_field(obj, "second")?)?;
            Ok(datafusion::functions::core::coalesce().call(vec![first, second]))
        }
        "call" => reconstruct_call(ctx, schema, body),
        "opaqueOp" => reconstruct_opaque_expr(ctx, schema, body),
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported expression kind `{other}` in reconstruction"
        ))),
    }
}

fn reconstruct_literal(body: &Value) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "lit")?;
    let ty = req_str(obj, "ty")?;
    let val = req_field(obj, "value")?;

    let scalar = match ty {
        "bool" => {
            if val.is_null() {
                ScalarValue::Boolean(None)
            } else {
                ScalarValue::Boolean(Some(val.as_bool().ok_or_else(|| {
                    AdapterError::Reconstruction("expected bool literal".to_owned())
                })?))
            }
        }
        "int8" => ScalarValue::Int8(
            decode_opt_i64(val)?
                .map(i8::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int8 literal out of range".to_owned())
                })?,
        ),
        "int16" => ScalarValue::Int16(
            decode_opt_i64(val)?
                .map(i16::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int16 literal out of range".to_owned())
                })?,
        ),
        "int32" => ScalarValue::Int32(
            decode_opt_i64(val)?
                .map(i32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("int32 literal out of range".to_owned())
                })?,
        ),
        "int64" => ScalarValue::Int64(decode_opt_i64(val)?),
        "uint8" => {
            ScalarValue::UInt8(decode_opt_u64(val)?.map(u8::try_from).transpose().map_err(
                |_| AdapterError::Reconstruction("uint8 literal out of range".to_owned()),
            )?)
        }
        "uint16" => ScalarValue::UInt16(
            decode_opt_u64(val)?
                .map(u16::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("uint16 literal out of range".to_owned())
                })?,
        ),
        "uint32" => ScalarValue::UInt32(
            decode_opt_u64(val)?
                .map(u32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("uint32 literal out of range".to_owned())
                })?,
        ),
        "uint64" => ScalarValue::UInt64(decode_opt_u64(val)?),
        "float32" => ScalarValue::Float32(
            decode_opt_u64(val)?
                .map(u32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("float32 bit pattern out of range".to_owned())
                })?
                .map(f32::from_bits),
        ),
        "float64" => ScalarValue::Float64(decode_opt_u64(val)?.map(f64::from_bits)),
        "utf8" => {
            if val.is_null() {
                ScalarValue::Utf8(None)
            } else {
                ScalarValue::Utf8(Some(
                    val.as_str()
                        .ok_or_else(|| {
                            AdapterError::Reconstruction("expected utf8 string literal".to_owned())
                        })?
                        .to_owned(),
                ))
            }
        }
        "decimal128" => reconstruct_decimal128_scalar(val)?,
        "date32" => ScalarValue::Date32(
            decode_opt_i64(val)?
                .map(i32::try_from)
                .transpose()
                .map_err(|_| {
                    AdapterError::Reconstruction("date32 literal out of range".to_owned())
                })?,
        ),
        "timestamp" => ScalarValue::TimestampNanosecond(decode_opt_i64(val)?, None),
        other => {
            return Err(AdapterError::Reconstruction(format!(
                "unknown literal type `{other}`"
            )));
        }
    };
    Ok(Expr::Literal(scalar, None))
}

fn reconstruct_decimal128_scalar(val: &Value) -> Result<ScalarValue, AdapterError> {
    if val.is_null() {
        return Ok(ScalarValue::Decimal128(None, 38, 0));
    }
    let dobj = req_obj(val, "decimal128 literal")?;
    let coeff = req_field(dobj, "coeff")?.as_i64().ok_or_else(|| {
        AdapterError::Reconstruction("decimal128 coeff must be integer".to_owned())
    })?;
    let scale_u = req_usize(dobj, "scale")?;
    let scale = i8::try_from(scale_u)
        .map_err(|_| AdapterError::Reconstruction("decimal128 scale out of range".to_owned()))?;
    Ok(ScalarValue::Decimal128(Some(i128::from(coeff)), 38, scale))
}

fn decode_opt_i64(v: &Value) -> Result<Option<i64>, AdapterError> {
    if v.is_null() {
        Ok(None)
    } else {
        Ok(Some(v.as_i64().ok_or_else(|| {
            AdapterError::Reconstruction(format!("expected signed integer literal, got: {v}"))
        })?))
    }
}

fn decode_opt_u64(v: &Value) -> Result<Option<u64>, AdapterError> {
    if v.is_null() {
        Ok(None)
    } else {
        Ok(Some(v.as_u64().ok_or_else(|| {
            AdapterError::Reconstruction(format!("expected unsigned integer literal, got: {v}"))
        })?))
    }
}

fn reconstruct_call(
    ctx: &TranslationContext,
    schema: &DFSchema,
    body: &Value,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "call")?;
    let op_obj = req_obj(req_field(obj, "op")?, "call.op")?;
    let op_name = req_str(op_obj, "name")?;
    let raw_args = req_arr(obj, "args")?;
    let mut args = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        args.push(reconstruct_expr(ctx, schema, a)?);
    }

    let mut args_iter = args.into_iter();
    let mut next_arg = |what: &str| -> Result<Expr, AdapterError> {
        args_iter
            .next()
            .ok_or_else(|| AdapterError::Reconstruction(format!("missing argument for `{what}`")))
    };

    let bin = |op: Operator, l: Expr, r: Expr| {
        Expr::BinaryExpr(BinaryExpr::new(Box::new(l), op, Box::new(r)))
    };

    match op_name {
        "lt" => Ok(bin(Operator::Lt, next_arg("lt")?, next_arg("lt")?)),
        "le" => Ok(bin(Operator::LtEq, next_arg("le")?, next_arg("le")?)),
        "gt" => Ok(bin(Operator::Gt, next_arg("gt")?, next_arg("gt")?)),
        "ge" => Ok(bin(Operator::GtEq, next_arg("ge")?, next_arg("ge")?)),
        "ne" => Ok(bin(Operator::NotEq, next_arg("ne")?, next_arg("ne")?)),
        "addInt" | "addFloat" | "addDec" => {
            Ok(bin(Operator::Plus, next_arg(op_name)?, next_arg(op_name)?))
        }
        "subInt" | "subFloat" | "subDec" => {
            Ok(bin(Operator::Minus, next_arg(op_name)?, next_arg(op_name)?))
        }
        "mulInt" | "mulFloat" | "mulDec" => Ok(bin(
            Operator::Multiply,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "divInt" | "divFloat" | "divDec" => Ok(bin(
            Operator::Divide,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "modInt" | "modFloat" | "modDec" => Ok(bin(
            Operator::Modulo,
            next_arg(op_name)?,
            next_arg(op_name)?,
        )),
        "negInt" | "negFloat" | "negDec" => Ok(Expr::Negative(Box::new(next_arg(op_name)?))),
        "concat" => Ok(bin(
            Operator::StringConcat,
            next_arg("concat")?,
            next_arg("concat")?,
        )),
        "cast" => {
            let dst = req_str(op_obj, "dst")?;
            let dst_dt = wire_ty_to_arrow(dst)?;
            Ok(Expr::Cast(Cast::new(Box::new(next_arg("cast")?), dst_dt)))
        }
        other => Err(AdapterError::Reconstruction(format!(
            "unsupported DataFusion call operator `{other}` in reconstruction"
        ))),
    }
}

#[allow(clippy::wildcard_enum_match_arm)]
fn reconstruct_opaque_expr(
    ctx: &TranslationContext,
    schema: &DFSchema,
    body: &Value,
) -> Result<Expr, AdapterError> {
    let obj = req_obj(body, "opaqueOp")?;
    let op_obj = req_obj(req_field(obj, "op")?, "opaqueOp.op")?;
    let payload = req_str(op_obj, "payload")?;
    let id: usize = payload.parse().map_err(|_| {
        AdapterError::Reconstruction(format!("invalid opaqueOp payload id `{payload}`"))
    })?;
    let entry = ctx.opaque_exprs.get(id).ok_or_else(|| {
        AdapterError::Reconstruction(format!("unknown opaqueOp id {id} in context"))
    })?;

    let raw_args = req_arr(obj, "args")?;
    let mut arg_exprs = Vec::with_capacity(raw_args.len());
    for a in raw_args {
        arg_exprs.push(reconstruct_expr(ctx, schema, a)?);
    }

    let mut first_err: Option<AdapterError> = None;
    let rebuilt = entry.template.clone().transform_up(|node| match node {
        Expr::Column(ref col)
            if col.relation.is_none() && col.name.starts_with(PLACEHOLDER_PREFIX) =>
        {
            let suffix = col.name.trim_start_matches(PLACEHOLDER_PREFIX);
            if let Ok(pos) = suffix.parse::<usize>() {
                if let Some(replacement) = arg_exprs.get(pos) {
                    Ok(Transformed::yes(replacement.clone()))
                } else {
                    first_err = Some(AdapterError::Reconstruction(format!(
                        "opaqueOp placeholder index {pos} out of bounds for {} args",
                        arg_exprs.len()
                    )));
                    Ok(Transformed::no(node))
                }
            } else {
                first_err = Some(AdapterError::Reconstruction(format!(
                    "invalid opaqueOp placeholder `{}`",
                    col.name
                )));
                Ok(Transformed::no(node))
            }
        }
        other => Ok(Transformed::no(other)),
    })?;

    if let Some(err) = first_err {
        return Err(err);
    }
    Ok(rebuilt.data)
}
