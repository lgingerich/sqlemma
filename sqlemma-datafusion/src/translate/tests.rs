use std::collections::HashMap;
use std::sync::Arc;

use datafusion::arrow::datatypes::{DataType, Field, Schema, TimeUnit};
use datafusion::catalog::cte_worktable::CteWorkTable;
use datafusion::common::{Column, DFSchema, NullEquality, ScalarValue, Spans, TableReference};
use datafusion::datasource::provider_as_source;
use datafusion::logical_expr::expr::{Exists, InSubquery};
use datafusion::logical_expr::{
    BinaryExpr, Case, Expr, ExprSchemable, Filter, Join, JoinConstraint, JoinType, LogicalPlan,
    LogicalPlanBuilder, Operator, Projection, RecursiveQuery, Subquery, TryCast, Union, Values,
    col, lit, logical_plan::TableScanBuilder, logical_plan::table_scan,
};
use serde_json::{Value, json};
use sqlemma_client::PlanJson;

use crate::error::AdapterError;
use crate::translate::reconstruct::reconstruct_plan_root;
use crate::translate::{TranslationContext, lower_plan, reconstruct_plan};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn make_scan_plan(name: &str, fields: Vec<(&str, DataType)>) -> Result<LogicalPlan, AdapterError> {
    let arrow_fields: Vec<Field> = fields
        .into_iter()
        .map(|(n, dt)| Field::new(n, dt, true))
        .collect();
    let schema = Schema::new(arrow_fields);
    Ok(table_scan(Some(name), &schema, None)?.build()?)
}

fn outer_col(table: &str, name: &str, dt: DataType) -> Expr {
    Expr::OuterReferenceColumn(
        Arc::new(Field::new(name, dt, true)),
        Column::new(Some(TableReference::bare(table)), name),
    )
}

#[test]
fn try_cast_coalesce_sets_strict_false_and_bare_col_sets_strict_true() -> TestResult {
    let scan = make_scan_plan("r", vec![("x", DataType::Utf8)])?;

    let coalesce_expr = datafusion::functions::core::coalesce().call(vec![col("r.x"), lit("42")]);
    let try_cast_coalesce = Expr::TryCast(TryCast::new(Box::new(coalesce_expr), DataType::Int32));
    let try_cast_col = Expr::TryCast(TryCast::new(Box::new(col("r.x")), DataType::Int32));

    let plan = LogicalPlan::Projection(Projection::try_new(
        vec![
            try_cast_coalesce.alias("tc_coalesce"),
            try_cast_col.alias("tc_col"),
        ],
        Arc::new(scan),
    )?);

    let mut ctx = TranslationContext::new();
    let (json_plan, _) = lower_plan(&mut ctx, &plan)?;

    let exprs = json_plan
        .as_value()
        .get("project")
        .and_then(|p| p.get("exprs"))
        .and_then(Value::as_array)
        .ok_or("expected project.exprs array")?;

    let strict_coalesce = exprs
        .first()
        .and_then(|e| e.get("opaqueOp"))
        .and_then(|o| o.get("op"))
        .and_then(|op| op.get("strict"))
        .and_then(Value::as_bool);
    let strict_col = exprs
        .get(1)
        .and_then(|e| e.get("opaqueOp"))
        .and_then(|o| o.get("op"))
        .and_then(|op| op.get("strict"))
        .and_then(Value::as_bool);

    assert_eq!(strict_coalesce, Some(false));
    assert_eq!(strict_col, Some(true));
    Ok(())
}

#[test]
fn reconstruct_quant_preserves_grandparent_outer_ref() -> TestResult {
    // Q1 (t1.a) -> Q2 (t2.b) -> (t1.a + t2.b IN (SELECT t3.c FROM t3))
    // Uses Float64 so `t1.a + t2.b` is statically error-free and lowers to `quant`.
    let t1 = make_scan_plan("t1", vec![("a", DataType::Float64)])?;
    let t2 = make_scan_plan("t2", vec![("b", DataType::Float64)])?;
    let t3 = make_scan_plan("t3", vec![("c", DataType::Float64)])?;

    let t1_a_outer = outer_col("t1", "a", DataType::Float64);
    let lhs_q2 = Expr::BinaryExpr(BinaryExpr::new(
        Box::new(t1_a_outer.clone()),
        Operator::Plus,
        Box::new(col("t2.b")),
    ));
    let in_sub = Expr::InSubquery(InSubquery {
        expr: Box::new(lhs_q2),
        subquery: Subquery {
            subquery: Arc::new(t3),
            outer_ref_columns: Vec::new(),
            spans: Spans::new(),
        },
        negated: false,
    });
    let q2 = LogicalPlan::Filter(Filter::try_new(in_sub, Arc::new(t2))?);
    let q1 = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(q2),
                outer_ref_columns: vec![t1_a_outer.clone()],
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t1),
    )?);

    let mut ctx = TranslationContext::new();
    let (plan_json, _) = lower_plan(&mut ctx, &q1)?;
    let rebuilt = reconstruct_plan(&ctx, &plan_json, q1.schema().as_ref())?;

    let LogicalPlan::Filter(q1_flt) = rebuilt else {
        return Err("expected outer Filter".into());
    };
    let Expr::Exists(q2_exists) = q1_flt.predicate else {
        return Err("expected Exists(Q2)".into());
    };
    assert_eq!(
        q2_exists.subquery.outer_ref_columns,
        vec![t1_a_outer.clone()]
    );

    let LogicalPlan::Filter(q2_flt) = q2_exists.subquery.subquery.as_ref() else {
        return Err("expected inner Filter".into());
    };
    let Expr::InSubquery(rebuilt_in) = &q2_flt.predicate else {
        return Err("expected InSubquery".into());
    };
    let Expr::BinaryExpr(BinaryExpr { left, op, right }) = rebuilt_in.expr.as_ref() else {
        return Err("expected BinaryExpr LHS".into());
    };
    assert_eq!(*op, Operator::Plus);
    // Grandparent ref `t1.a` MUST stay an OuterReferenceColumn; local `t2.b` becomes Column.
    assert_eq!(left.as_ref(), &t1_a_outer);
    assert_eq!(
        right.as_ref(),
        &Expr::Column(Column::new(Some(TableReference::bare("t2")), "b"))
    );
    Ok(())
}

#[test]
fn reconstruct_quant_rejects_depth_zero_in_lhs_and_non_comparison_op() -> TestResult {
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t2 = make_scan_plan("t2", vec![("b", DataType::Int32)])?;
    let mut ctx = TranslationContext::new();
    let _ = lower_plan(&mut ctx, &t1)?;
    let _ = lower_plan(&mut ctx, &t2)?;

    // LHS references depth 0 (inner subquery column `t2.b`) -> must be rejected.
    let bad_depth0_json = json!({
        "filter": {
            "input": { "scan": { "name": "t1", "schema": ["int32"] } },
            "pred": {
                "quant": {
                    "quant": "any",
                    "plan": { "scan": { "name": "t2", "schema": ["int32"] } },
                    "pred": {
                        "eq": {
                            "left": { "var": { "depth": 0, "col": 0 } },
                            "right": { "var": { "depth": 0, "col": 0 } }
                        }
                    }
                }
            }
        }
    });
    let res_depth0 = reconstruct_plan_root(&ctx, &bad_depth0_json);
    assert!(matches!(
        res_depth0,
        Err(AdapterError::UnrepresentablePlan(_))
    ));

    // Non-comparison operator (`addInt`) in quant pred -> must be rejected.
    let bad_op_json = json!({
        "filter": {
            "input": { "scan": { "name": "t1", "schema": ["int32"] } },
            "pred": {
                "quant": {
                    "quant": "all",
                    "plan": { "scan": { "name": "t2", "schema": ["int32"] } },
                    "pred": {
                        "call": {
                            "op": { "name": "addInt", "ty": "int32" },
                            "args": [
                                { "var": { "depth": 1, "col": 0 } },
                                { "var": { "depth": 0, "col": 0 } }
                            ]
                        }
                    }
                }
            }
        }
    });
    let res_bad_op = reconstruct_plan_root(&ctx, &bad_op_json);
    assert!(matches!(
        res_bad_op,
        Err(AdapterError::UnrepresentablePlan(_))
    ));
    Ok(())
}

#[test]
fn register_table_scan_rejects_conflicting_decimal_arrow_types() -> TestResult {
    let scan_10_2 = make_scan_plan("t", vec![("x", DataType::Decimal128(10, 2))])?;
    let scan_38_0 = make_scan_plan("t", vec![("x", DataType::Decimal128(38, 0))])?;

    let mut ctx = TranslationContext::new();
    let _ = lower_plan(&mut ctx, &scan_10_2)?;
    let err = lower_plan(&mut ctx, &scan_38_0);
    assert!(matches!(err, Err(AdapterError::SchemaMismatch(_))));
    Ok(())
}

#[test]
fn case_missing_else_preserves_decimal_scale() -> TestResult {
    let scan = make_scan_plan(
        "r",
        vec![
            ("flag", DataType::Boolean),
            ("dec", DataType::Decimal128(10, 2)),
        ],
    )?;
    let case_expr = Expr::Case(Case::new(
        None,
        vec![(Box::new(col("r.flag")), Box::new(col("r.dec")))],
        None,
    ));
    let plan = LogicalPlan::Projection(Projection::try_new(
        vec![case_expr.alias("out")],
        Arc::new(scan),
    )?);

    let mut ctx = TranslationContext::new();
    let (plan_json, _) = lower_plan(&mut ctx, &plan)?;
    let rebuilt_raw = reconstruct_plan_root(&ctx, plan_json.as_value())?;

    let LogicalPlan::Projection(proj) = rebuilt_raw else {
        return Err("expected Projection".into());
    };
    let expr = proj.expr.first().ok_or("missing projection expr")?;
    assert_eq!(
        expr.get_type(proj.input.schema())?,
        DataType::Decimal128(10, 2)
    );

    let Expr::Case(rebuilt_case) = expr else {
        return Err("expected Case".into());
    };
    assert_eq!(
        rebuilt_case.else_expr.as_deref(),
        Some(&Expr::Literal(ScalarValue::Decimal128(None, 10, 2), None))
    );
    Ok(())
}

#[test]
fn coalesce_null_preserves_timestamp_and_utf8_view_types() -> TestResult {
    let ts_dt = DataType::Timestamp(TimeUnit::Microsecond, Some(Arc::from("UTC")));
    let scan = make_scan_plan("r", vec![("ts", ts_dt.clone()), ("sv", DataType::Utf8View)])?;

    let coal_ts = datafusion::functions::core::coalesce()
        .call(vec![Expr::Literal(ScalarValue::Null, None), col("r.ts")]);
    let coal_sv = datafusion::functions::core::coalesce()
        .call(vec![Expr::Literal(ScalarValue::Null, None), col("r.sv")]);
    let plan = LogicalPlan::Projection(Projection::try_new(
        vec![coal_ts.alias("c_ts"), coal_sv.alias("c_sv")],
        Arc::new(scan),
    )?);

    let mut ctx = TranslationContext::new();
    let (plan_json, _) = lower_plan(&mut ctx, &plan)?;
    let rebuilt_raw = reconstruct_plan_root(&ctx, plan_json.as_value())?;

    let LogicalPlan::Projection(proj) = rebuilt_raw else {
        return Err("expected Projection".into());
    };
    let e0 = proj.expr.first().ok_or("missing expr 0")?;
    let e1 = proj.expr.get(1).ok_or("missing expr 1")?;
    assert_eq!(e0.get_type(proj.input.schema())?, ts_dt);
    assert_eq!(e1.get_type(proj.input.schema())?, DataType::Utf8View);
    Ok(())
}

#[test]
fn reconstruct_values_infers_scaled_decimal_schema_and_nulls() -> TestResult {
    let ctx = TranslationContext::new();
    let values_json = json!({
        "values": {
            "schema": ["decimal128"],
            "rows": [
                [{ "lit": { "ty": "decimal128", "value": { "coeff": 123, "scale": 2 } } }],
                [{ "lit": { "ty": "decimal128", "value": null } }]
            ]
        }
    });

    let rebuilt = reconstruct_plan_root(&ctx, &values_json)?;
    let LogicalPlan::Values(vals) = rebuilt else {
        return Err("expected Values".into());
    };
    let col0_field = vals.schema.fields().first().ok_or("missing field 0")?;
    assert_eq!(col0_field.data_type(), &DataType::Decimal128(38, 2));
    assert_eq!(
        vals.values.get(1).and_then(|r| r.first()),
        Some(&Expr::Literal(ScalarValue::Decimal128(None, 38, 2), None))
    );
    Ok(())
}

#[test]
fn reconstruct_union_empty_values_with_decimal_preserves_decimal_type() -> TestResult {
    let dec_scan = make_scan_plan("r", vec![("d", DataType::Decimal128(10, 2))])?;
    let mut ctx = TranslationContext::new();
    let _ = lower_plan(&mut ctx, &dec_scan)?;

    let union_json = json!({
        "setOp": {
            "op": "union",
            "all": true,
            "left": {
                "values": {
                    "schema": ["decimal128"],
                    "rows": []
                }
            },
            "right": {
                "scan": { "name": "r", "schema": ["decimal128"] }
            }
        }
    });

    let rebuilt = reconstruct_plan_root(&ctx, &union_json)?;
    let LogicalPlan::Union(union_plan) = rebuilt else {
        return Err("expected Union".into());
    };
    let out_dt = union_plan
        .schema
        .fields()
        .first()
        .ok_or("missing union field 0")?
        .data_type();
    assert_eq!(out_dt, &DataType::Decimal128(10, 2));

    let left_in = union_plan.inputs.first().ok_or("missing left input")?;
    let right_in = union_plan.inputs.get(1).ok_or("missing right input")?;
    assert!(matches!(left_in.as_ref(), LogicalPlan::EmptyRelation(_)));
    assert_eq!(
        left_in.schema().fields().first().map(|f| f.data_type()),
        Some(&DataType::Decimal128(10, 2))
    );
    // Real Decimal128(10, 2) side must NOT be cast down to Decimal128(38, 0).
    assert!(matches!(right_in.as_ref(), LogicalPlan::TableScan(_)));
    Ok(())
}

#[test]
fn nested_subquery_outer_refs_exclude_inner_bound_columns() -> TestResult {
    // Q1(t1.a) -> EXISTS(Q2(t2.b) WHERE EXISTS(Q3(t3.c) WHERE t3.c = t2.b))
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t2 = make_scan_plan("t2", vec![("b", DataType::Int32)])?;
    let t3 = make_scan_plan("t3", vec![("c", DataType::Int32)])?;

    let t2_b_outer = outer_col("t2", "b", DataType::Int32);
    let q3 = LogicalPlan::Filter(Filter::try_new(
        col("t3.c").eq(t2_b_outer.clone()),
        Arc::new(t3),
    )?);
    let q2 = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(q3),
                outer_ref_columns: vec![t2_b_outer.clone()],
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t2),
    )?);
    let q1 = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(q2),
                outer_ref_columns: Vec::new(),
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t1),
    )?);

    let mut ctx = TranslationContext::new();
    let (plan_json, _) = lower_plan(&mut ctx, &q1)?;
    let rebuilt = reconstruct_plan(&ctx, &plan_json, q1.schema().as_ref())?;

    let LogicalPlan::Filter(q1_flt) = rebuilt else {
        return Err("expected Q1 Filter".into());
    };
    let Expr::Exists(q2_exists) = q1_flt.predicate else {
        return Err("expected Q2 Exists".into());
    };
    // `t2.b` is bound by Q2 itself, so Q2.outer_ref_columns MUST be empty.
    assert_eq!(q2_exists.subquery.outer_ref_columns, Vec::<Expr>::new());

    let LogicalPlan::Filter(q2_flt) = q2_exists.subquery.subquery.as_ref() else {
        return Err("expected Q2 Filter".into());
    };
    let Expr::Exists(q3_exists) = &q2_flt.predicate else {
        return Err("expected Q3 Exists".into());
    };
    assert_eq!(q3_exists.subquery.outer_ref_columns, vec![t2_b_outer]);
    Ok(())
}

#[test]
fn correlated_values_one_level_roundtrip() -> TestResult {
    // 1-level: Q1(t1.a) -> EXISTS(VALUES (t1.a))
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t1_a_outer = outer_col("t1", "a", DataType::Int32);
    let val_schema_1 = Arc::new(DFSchema::new_with_metadata(
        vec![(None, Arc::new(Field::new("c0", DataType::Int32, true)))],
        HashMap::new(),
    )?);
    let values_1 = LogicalPlan::Values(Values {
        schema: val_schema_1,
        values: vec![vec![t1_a_outer.clone()]],
    });
    let q1_one_level = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(values_1),
                outer_ref_columns: vec![t1_a_outer.clone()],
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t1),
    )?);

    let mut ctx1 = TranslationContext::new();
    let (json1, _) = lower_plan(&mut ctx1, &q1_one_level)?;
    let cell0 = json1
        .as_value()
        .pointer("/filter/pred/quant/plan/values/rows/0/0")
        .ok_or("missing 1-level values cell")?;
    assert_eq!(cell0, &json!({ "var": { "depth": 0, "col": 0 } }));

    let rebuilt1 = reconstruct_plan(&ctx1, &json1, q1_one_level.schema().as_ref())?;
    let LogicalPlan::Filter(f1) = rebuilt1 else {
        return Err("expected Filter".into());
    };
    let Expr::Exists(ex1) = f1.predicate else {
        return Err("expected Exists".into());
    };
    assert_eq!(ex1.subquery.outer_ref_columns, vec![t1_a_outer.clone()]);
    let LogicalPlan::Values(v1) = ex1.subquery.subquery.as_ref() else {
        return Err("expected Values".into());
    };
    assert_eq!(v1.values, vec![vec![t1_a_outer]]);
    Ok(())
}

#[test]
fn correlated_values_two_level_roundtrip() -> TestResult {
    // 2-level: Q1(t1.a) -> EXISTS(Q2(t2.b) WHERE EXISTS(VALUES (t1.a, t2.b)))
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t2 = make_scan_plan("t2", vec![("b", DataType::Int32)])?;
    let t1_a_outer = outer_col("t1", "a", DataType::Int32);
    let inner_b_outer = outer_col("t2", "b", DataType::Int32);
    let val_schema_2 = Arc::new(DFSchema::new_with_metadata(
        vec![
            (None, Arc::new(Field::new("c0", DataType::Int32, true))),
            (None, Arc::new(Field::new("c1", DataType::Int32, true))),
        ],
        HashMap::new(),
    )?);
    let values_2 = LogicalPlan::Values(Values {
        schema: val_schema_2,
        values: vec![vec![t1_a_outer.clone(), inner_b_outer.clone()]],
    });
    let q2 = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(values_2),
                outer_ref_columns: vec![t1_a_outer.clone(), inner_b_outer.clone()],
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t2),
    )?);
    let q1_two_level = LogicalPlan::Filter(Filter::try_new(
        Expr::Exists(Exists {
            subquery: Subquery {
                subquery: Arc::new(q2),
                outer_ref_columns: vec![t1_a_outer.clone()],
                spans: Spans::new(),
            },
            negated: false,
        }),
        Arc::new(t1),
    )?);

    let mut ctx2 = TranslationContext::new();
    let (json2, _) = lower_plan(&mut ctx2, &q1_two_level)?;
    let row0 = json2
        .as_value()
        .pointer("/filter/pred/quant/plan/filter/pred/quant/plan/values/rows/0")
        .ok_or("missing 2-level values row")?;
    assert_eq!(
        row0,
        &json!([
            { "var": { "depth": 1, "col": 0 } },
            { "var": { "depth": 0, "col": 0 } }
        ])
    );

    let rebuilt2 = reconstruct_plan(&ctx2, &json2, q1_two_level.schema().as_ref())?;
    let LogicalPlan::Filter(rf1) = rebuilt2 else {
        return Err("expected Q1 Filter".into());
    };
    let Expr::Exists(rex_q2) = rf1.predicate else {
        return Err("expected Q2 Exists".into());
    };
    assert_eq!(rex_q2.subquery.outer_ref_columns, vec![t1_a_outer.clone()]);
    let LogicalPlan::Filter(rf2) = rex_q2.subquery.subquery.as_ref() else {
        return Err("expected Q2 Filter".into());
    };
    let Expr::Exists(rex_val) = &rf2.predicate else {
        return Err("expected Values Exists".into());
    };
    assert_eq!(
        rex_val.subquery.outer_ref_columns,
        vec![t1_a_outer.clone(), inner_b_outer.clone()]
    );
    let LogicalPlan::Values(rv2) = rex_val.subquery.subquery.as_ref() else {
        return Err("expected Values".into());
    };
    assert_eq!(rv2.values, vec![vec![t1_a_outer, inner_b_outer]]);
    Ok(())
}

#[test]
fn reconstruct_union_and_let_rec_deduplicate_duplicate_joined_column_names() -> TestResult {
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t2 = make_scan_plan("t2", vec![("a", DataType::Int32)])?;
    let joined = LogicalPlanBuilder::from(t1)
        .join(
            t2,
            JoinType::Inner,
            (
                vec![Column::new(Some(TableReference::bare("t1")), "a")],
                vec![Column::new(Some(TableReference::bare("t2")), "a")],
            ),
            None,
        )?
        .build()?;

    let union_schema = Arc::new(DFSchema::new_with_metadata(
        vec![
            (None, Arc::new(Field::new("a", DataType::Int32, true))),
            (None, Arc::new(Field::new("a_1", DataType::Int32, true))),
        ],
        HashMap::new(),
    )?);
    let union_plan = LogicalPlan::Union(Union {
        inputs: vec![Arc::new(joined.clone()), Arc::new(joined.clone())],
        schema: union_schema,
    });

    let mut ctx = TranslationContext::new();
    let (union_json, _) = lower_plan(&mut ctx, &union_plan)?;
    let rebuilt_union = reconstruct_plan_root(&ctx, union_json.as_value())?;
    let LogicalPlan::Union(ru) = rebuilt_union else {
        return Err("expected Union".into());
    };
    let names: Vec<&str> = ru
        .schema
        .fields()
        .iter()
        .map(|f| f.name().as_str())
        .collect();
    assert_eq!(names, vec!["a", "a_1"]);

    // Now test `letRec` whose base term is `t1 JOIN t2` (with duplicate column name `a`).
    let (joined_json, _) = lower_plan(&mut ctx, &joined)?;
    let let_rec_json = PlanJson::new(json!({
        "letRec": {
            "all": true,
            "base": joined_json.into_value(),
            "step": { "relRef": 0 },
            "body": { "relRef": 0 }
        }
    }));
    let rebuilt_rec = reconstruct_plan_root(&ctx, let_rec_json.as_value())?;
    assert!(matches!(rebuilt_rec, LogicalPlan::RecursiveQuery(_)));
    Ok(())
}

#[test]
fn reconstruct_join_keeps_literals_outer_refs_and_subqueries_in_filter() -> TestResult {
    let t0 = make_scan_plan("t0", vec![("x", DataType::Int32)])?;
    let t1 = make_scan_plan("t1", vec![("a", DataType::Int32)])?;
    let t2 = make_scan_plan("t2", vec![("b", DataType::Int32)])?;
    let t3 = make_scan_plan("t3", vec![("c", DataType::Int32)])?;

    let mut ctx = TranslationContext::new();
    let _ = lower_plan(&mut ctx, &t0)?;
    let _ = lower_plan(&mut ctx, &t1)?;
    let _ = lower_plan(&mut ctx, &t2)?;
    let _ = lower_plan(&mut ctx, &t3)?;

    // Inside EXISTS on t0: (t1 JOIN t2 ON t1.a = 42 AND t1.a = t0.x AND t1.a = (SELECT t3.c FROM t3) AND t1.a = t2.b)
    let plan_json = json!({
        "filter": {
            "input": { "scan": { "name": "t0", "schema": ["int32"] } },
            "pred": {
                "quant": {
                    "quant": "any",
                    "plan": {
                        "join": {
                            "kind": "inner",
                            "left": { "scan": { "name": "t1", "schema": ["int32"] } },
                            "right": { "scan": { "name": "t2", "schema": ["int32"] } },
                            "cond": {
                                "and": {
                                    "left": {
                                        "and": {
                                            "left": {
                                                "eq": {
                                                    "left": { "var": { "depth": 0, "col": 0 } },
                                                    "right": { "lit": { "ty": "int32", "value": 42 } }
                                                }
                                            },
                                            "right": {
                                                "eq": {
                                                    "left": { "var": { "depth": 0, "col": 0 } },
                                                    "right": { "var": { "depth": 1, "col": 0 } }
                                                }
                                            }
                                        }
                                    },
                                    "right": {
                                        "and": {
                                            "left": {
                                                "eq": {
                                                    "left": { "var": { "depth": 0, "col": 0 } },
                                                    "right": {
                                                        "scalar": {
                                                            "mode": "errorOnMany",
                                                            "plan": { "scan": { "name": "t3", "schema": ["int32"] } }
                                                        }
                                                    }
                                                }
                                            },
                                            "right": {
                                                "eq": {
                                                    "left": { "var": { "depth": 0, "col": 0 } },
                                                    "right": { "var": { "depth": 0, "col": 1 } }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    },
                    "pred": { "lit": { "ty": "bool", "value": true } }
                }
            }
        }
    });

    let rebuilt = reconstruct_plan_root(&ctx, &plan_json)?;
    let LogicalPlan::Filter(outer_flt) = rebuilt else {
        return Err("expected outer Filter".into());
    };
    let Expr::Exists(ex) = outer_flt.predicate else {
        return Err("expected Exists".into());
    };
    let LogicalPlan::Join(Join { on, filter, .. }) = ex.subquery.subquery.as_ref() else {
        return Err("expected Join".into());
    };
    // Only `t1.a = t2.b` should be in `Join::on`; literal, outer ref, and subquery stay in `filter`.
    assert_eq!(on.len(), 1);
    assert_eq!(
        on.first(),
        Some(&(
            Expr::Column(Column::new(Some(TableReference::bare("t1")), "a")),
            Expr::Column(Column::new(Some(TableReference::bare("t2")), "b")),
        ))
    );
    assert!(filter.is_some());
    let _ = (JoinConstraint::On, NullEquality::NullEqualsNothing);
    Ok(())
}

#[test]
fn lower_cte_worktable_with_pushed_projection_filter_or_fetch_errors() -> TestResult {
    let base = make_scan_plan("t", vec![("a", DataType::Int32), ("b", DataType::Int32)])?;
    let work_schema = Arc::new(Schema::new(vec![
        Field::new("a", DataType::Int32, true),
        Field::new("b", DataType::Int32, true),
    ]));
    let work_table = Arc::new(CteWorkTable::new("rec", Arc::clone(&work_schema)));
    let work_source = provider_as_source(work_table);

    let rq_schema = Arc::new(DFSchema::new_with_metadata(
        vec![
            (None, Arc::new(Field::new("a", DataType::Int32, true))),
            (None, Arc::new(Field::new("b", DataType::Int32, true))),
        ],
        HashMap::new(),
    )?);

    // Case 1: pushed-down non-identity projection `[1, 0]`
    let proj_scan = LogicalPlan::TableScan(
        TableScanBuilder::new("rec", Arc::clone(&work_source))
            .with_projection(Some(vec![1, 0]))
            .build()?,
    );
    let rq_proj = LogicalPlan::RecursiveQuery(RecursiveQuery {
        name: "rec".to_owned(),
        static_term: Arc::new(base.clone()),
        recursive_term: Arc::new(proj_scan),
        is_distinct: false,
        schema: Arc::clone(&rq_schema),
    });
    let mut ctx = TranslationContext::new();
    assert!(matches!(
        lower_plan(&mut ctx, &rq_proj),
        Err(AdapterError::UnrepresentablePlan(_))
    ));

    // Case 2: pushed-down filter
    let flt_scan = LogicalPlan::TableScan(
        TableScanBuilder::new("rec", Arc::clone(&work_source))
            .with_filters(vec![col("rec.a").gt(lit(0_i32))])
            .build()?,
    );
    let rq_flt = LogicalPlan::RecursiveQuery(RecursiveQuery {
        name: "rec".to_owned(),
        static_term: Arc::new(base.clone()),
        recursive_term: Arc::new(flt_scan),
        is_distinct: false,
        schema: Arc::clone(&rq_schema),
    });
    assert!(matches!(
        lower_plan(&mut ctx, &rq_flt),
        Err(AdapterError::UnrepresentablePlan(_))
    ));

    // Case 3: pushed-down fetch
    let fetch_scan = LogicalPlan::TableScan(
        TableScanBuilder::new("rec", work_source)
            .with_fetch(Some(1))
            .build()?,
    );
    let rq_fetch = LogicalPlan::RecursiveQuery(RecursiveQuery {
        name: "rec".to_owned(),
        static_term: Arc::new(base),
        recursive_term: Arc::new(fetch_scan),
        is_distinct: false,
        schema: rq_schema,
    });
    assert!(matches!(
        lower_plan(&mut ctx, &rq_fetch),
        Err(AdapterError::UnrepresentablePlan(_))
    ));
    Ok(())
}

#[test]
fn case_with_nested_coalesce_null_preserves_decimal_scale() -> TestResult {
    let t = make_scan_plan(
        "t",
        vec![
            ("flag", DataType::Boolean),
            ("d", DataType::Decimal128(10, 2)),
        ],
    )?;
    let ctx = TranslationContext::new();
    let plan_json = PlanJson::new(json!({
        "project": {
            "exprs": [{
                "ite": {
                    "cond": { "var": { "depth": 0, "col": 0 } },
                    "then": { "var": { "depth": 0, "col": 1 } },
                    "else": {
                        "coalesce": {
                            "first": { "lit": { "ty": "decimal128", "value": null } },
                            "second": { "lit": { "ty": "decimal128", "value": null } }
                        }
                    }
                }
            }],
            "input": { "scan": { "schema": ["bool", "decimal128"], "name": "t" } }
        }
    }));
    let mut reg_ctx = ctx;
    let _ = lower_plan(&mut reg_ctx, &t)?;
    let out_schema = DFSchema::new_with_metadata(
        vec![(
            None,
            Arc::new(Field::new("res", DataType::Decimal128(10, 2), true)),
        )],
        HashMap::new(),
    )?;
    let rebuilt = reconstruct_plan(&reg_ctx, &plan_json, &out_schema)?;
    // Unwrap any outer schema-alignment alias Projection.
    let LogicalPlan::Projection(outer) = &rebuilt else {
        return Err("expected Projection".into());
    };
    let inner_proj = if let LogicalPlan::Projection(inner) = outer.input.as_ref() {
        inner
    } else {
        outer
    };
    let Expr::Case(case) = &inner_proj.expr[0] else {
        return Err(format!("expected Case, got {:?}", inner_proj.expr[0]).into());
    };
    let else_expr = case.else_expr.as_ref().ok_or("expected else_expr")?;
    assert_eq!(
        else_expr.get_type(inner_proj.input.schema())?,
        DataType::Decimal128(10, 2)
    );
    Ok(())
}

#[test]
fn opaque_expr_rejects_hidden_materialized_cte_scan_in_subquery() -> TestResult {
    use datafusion::logical_expr::{
        Like, MaterializedCte, MaterializedCteId, MaterializedCtePlan, MaterializedCteScan,
    };

    let s = make_scan_plan("s", vec![("pat", DataType::Utf8)])?;
    let t = make_scan_plan("t", vec![("x", DataType::Utf8)])?;
    let cte_id = MaterializedCteId::next();
    let cte_scan = LogicalPlan::MaterializedCte(MaterializedCtePlan::Scan(MaterializedCteScan {
        id: cte_id,
        name: "c".to_owned(),
        schema: Arc::clone(s.schema()),
    }));
    let like_with_cte_subquery = Expr::Like(Like::new(
        false,
        Box::new(col("t.x")),
        Box::new(Expr::ScalarSubquery(Subquery {
            subquery: Arc::new(cte_scan),
            outer_ref_columns: Vec::new(),
            spans: Spans::new(),
        })),
        None,
        false,
    ));
    let cont = LogicalPlan::Filter(Filter::try_new(like_with_cte_subquery, Arc::new(t))?);
    let plan = LogicalPlan::MaterializedCte(MaterializedCtePlan::Cte(MaterializedCte {
        id: cte_id,
        name: "c".to_owned(),
        cte: Arc::new(s),
        continuation: Arc::new(cont),
    }));

    let mut ctx = TranslationContext::new();
    assert!(
        matches!(
            lower_plan(&mut ctx, &plan),
            Err(AdapterError::UnsupportedExpr(_))
        ),
        "opaqueOp containing a MaterializedCteScan subquery must be rejected"
    );
    Ok(())
}
