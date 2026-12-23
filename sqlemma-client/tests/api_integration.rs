#![cfg(test)]

use std::collections::HashSet;
use std::path::PathBuf;

use sqlemma_client::{
    API_VERSION, ApplyOutcome, Client, ClientError, Constraint, EquivResult, ExecOutcome,
    Guarantee, OpaqueOpDesc, OpaquePlanDesc, Path, PlanJson, RuleGroup, Step, Table, TableData,
    VerifyVerdict, expr,
};

fn api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

fn spawn_client() -> Client {
    Client::spawn(api_bin()).expect("failed to spawn sqlemma-api")
}

#[test]
fn hello_and_catalog() {
    let mut client = spawn_client();
    let info = client.hello();
    assert_eq!(info.api_version, API_VERSION);
    assert_eq!(info.dialect, "postgres");
    let rule_count = info.rule_count;
    assert!(rule_count > 0, "catalog must be non-empty");

    let rules = client.catalog().expect("catalog request failed");
    assert_eq!(rules.len(), rule_count);
    let unique_names: HashSet<&str> = rules.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(unique_names.len(), rules.len(), "rule names must be unique");

    let groups: HashSet<RuleGroup> = rules.iter().map(|r| r.group).collect();
    for expected in [
        RuleGroup::AlwaysWin,
        RuleGroup::JoinReorder,
        RuleGroup::FilterPlacement,
        RuleGroup::Decorrelate,
        RuleGroup::OuterToInner,
        RuleGroup::SetOp,
        RuleGroup::Aggregate,
        RuleGroup::Limit,
    ] {
        assert!(
            groups.contains(&expected),
            "missing RuleGroup::{expected:?} in catalog"
        );
    }
}

#[test]
fn normalize_simple_and_opaque_barrier() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "bool"]);

    // 1. filter(scan(t), col1 AND TRUE) -> filter(scan(t), col1)
    let p = expr::var(0, 1);
    let plan = PlanJson::filter(
        PlanJson::scan(&t),
        expr::and(p.clone(), expr::lit_bool(Some(true))),
    );
    let res = client
        .normalize(&[], &plan, Guarantee::Equiv, 20)
        .expect("normalize failed");

    let expected = PlanJson::filter(PlanJson::scan(&t), p);
    assert_eq!(res.plan, expected);
    assert_eq!(res.guarantee, Guarantee::Equiv);
    assert_ne!(res.trace.len(), 0);
    assert!(res.analyses.error_free);
    assert!(res.analyses.deterministic);

    // 2. Plan with opaquePlan + opaqueOp: optimizes above AND below the opaque barrier
    //    while preserving name, payload, and flags losslessly.
    let op_desc = OpaqueOpDesc {
        name: "my_engine.score".to_owned(),
        payload: "v2:weights=0.5".to_owned(),
        args: vec!["int".to_owned()],
        ret: "bool".to_owned(),
        error_free: true,
        strict: true,
        deterministic: true,
    };
    let plan_desc = OpaquePlanDesc {
        name: "my_engine.vector_rerank".to_owned(),
        payload: "top_k=10;ef=64".to_owned(),
        ins: vec![vec!["int".to_owned(), "bool".to_owned()]],
        out: vec!["int".to_owned(), "bool".to_owned()],
        error_free: true,
        deterministic: true,
    };

    let inner_pred = expr::opaque_op(&op_desc, vec![expr::var(0, 0)]);
    let below = PlanJson::filter(
        PlanJson::scan(&t),
        expr::and(inner_pred.clone(), expr::lit_bool(Some(true))),
    );
    let opaque_node = PlanJson::opaque_plan(&plan_desc, vec![below]);
    let above = PlanJson::filter(
        opaque_node,
        expr::and(expr::var(0, 1), expr::lit_bool(Some(true))),
    );

    let norm = client
        .normalize(&[], &above, Guarantee::Equiv, 40)
        .expect("normalize opaque plan failed");

    let expected_below = PlanJson::filter(PlanJson::scan(&t), inner_pred);
    let expected_above = PlanJson::filter(
        PlanJson::opaque_plan(&plan_desc, vec![expected_below]),
        expr::var(0, 1),
    );
    assert_eq!(norm.plan, expected_above);
    assert_eq!(norm.guarantee, Guarantee::Equiv);
    assert!(norm.analyses.error_free);
    assert!(norm.analyses.deterministic);
    // Verify trace contains a step descending through Step::Child(0).
    assert!(
        norm.trace.iter().any(|s| s.path.contains(&Step::Child(0))),
        "expected a trace step inside opaquePlan child 0, got: {:?}",
        norm.trace
    );
}

#[test]
fn check_equiv_equal_and_unknown() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "bool", "bool"]);
    let p = expr::var(0, 1);
    let q = expr::var(0, 2);

    // filter(filter(t, p), q) ≡ filter(t, p AND q)
    let plan_a = PlanJson::filter(PlanJson::filter(PlanJson::scan(&t), p.clone()), q.clone());
    let plan_b = PlanJson::filter(PlanJson::scan(&t), expr::and(p.clone(), q));

    let eq_res = client
        .check_equiv(&[], &plan_a, &plan_b, 20)
        .expect("check_equiv failed");
    assert_eq!(eq_res.result, EquivResult::Equal);

    // Non-equivalent plans: filter(t, p) vs scan(t)
    let diff_res = client
        .check_equiv(
            &[],
            &PlanJson::filter(PlanJson::scan(&t), p),
            &PlanJson::scan(&t),
            20,
        )
        .expect("check_equiv failed");
    assert_eq!(diff_res.result, EquivResult::Unknown);
}

#[test]
fn apply_at_applied_no_match_bad_path_and_opaque_child() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "bool"]);

    let plan_desc = OpaquePlanDesc {
        name: "my_engine.custom_op".to_owned(),
        payload: "opaque-meta".to_owned(),
        ins: vec![vec!["int".to_owned(), "bool".to_owned()]],
        out: vec!["int".to_owned(), "bool".to_owned()],
        error_free: true,
        deterministic: true,
    };
    let child = PlanJson::filter(
        PlanJson::scan(&t),
        expr::and(expr::var(0, 1), expr::lit_bool(Some(true))),
    );
    let plan = PlanJson::opaque_plan(&plan_desc, vec![child]);

    // Applied at Step::Child(0) inside opaquePlan
    let outcome = client
        .apply_at(&[], &plan, &[Step::Child(0)], "andTrue")
        .expect("apply_at failed");
    let expected_child = PlanJson::filter(PlanJson::scan(&t), expr::var(0, 1));
    assert_eq!(
        outcome,
        ApplyOutcome::Applied {
            plan: PlanJson::opaque_plan(&plan_desc, vec![expected_child]),
            guarantee: Guarantee::Equiv,
        }
    );

    // NoMatch at root (opaquePlan does not match filterTrue)
    let no_match = client
        .apply_at(&[], &plan, &[], "filterTrue")
        .expect("apply_at noMatch failed");
    assert_eq!(no_match, ApplyOutcome::NoMatch);

    // BadPath: child index out of bounds
    let bad_path = client
        .apply_at(&[], &plan, &[Step::Child(5)], "andTrue")
        .expect("apply_at badPath failed");
    assert_eq!(bad_path, ApplyOutcome::BadPath);

    // Unknown rule returns structured ApiError
    let err = client
        .apply_at(&[], &plan, &[], "nonexistentRule")
        .expect_err("expected ApiError for unknown rule");
    assert!(matches!(err, ClientError::ApiError(_)));
}

#[test]
fn verify_trace_certified_and_failed() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "bool"]);

    // Multi-step normalization: filter(filter(scan(t), col1 AND TRUE), TRUE)
    let before = PlanJson::filter(
        PlanJson::filter(
            PlanJson::scan(&t),
            expr::and(expr::var(0, 1), expr::lit_bool(Some(true))),
        ),
        expr::lit_bool(Some(true)),
    );
    let norm = client
        .normalize(&[], &before, Guarantee::Equiv, 20)
        .expect("normalize failed");
    assert!(
        norm.trace.len() >= 2,
        "expected multi-step trace, got: {:?}",
        norm.trace
    );

    // Pattern B: replay the trace through verify_trace -> Certified
    let trace_pairs: Vec<(Path, String)> = norm
        .trace
        .iter()
        .map(|s| (s.path.clone(), s.rule.clone()))
        .collect();
    let verdict = client
        .verify_trace(&[], &before, &norm.plan, &trace_pairs)
        .expect("verify_trace failed");
    assert_eq!(
        verdict,
        VerifyVerdict::Certified {
            guarantee: Guarantee::Equiv,
        }
    );

    // Bad step in trace -> Failed at step 0
    let bad_trace = vec![(vec![], "filterFalse".to_owned())];
    let failed = client
        .verify_trace(&[], &before, &norm.plan, &bad_trace)
        .expect("verify_trace bad step failed");
    assert!(
        matches!(failed, VerifyVerdict::Failed { step: 0, .. }),
        "expected Failed at step 0, got: {failed:?}"
    );
}

#[test]
fn expand_move_generation_filtered_by_group() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "bool"]);
    let u = Table::new("u", &["int"]);

    // join(inner, t, u, t.0 = u.0)
    let join_plan = PlanJson::join(
        "inner",
        PlanJson::scan(&t),
        PlanJson::scan(&u),
        expr::eq(expr::var(0, 0), expr::var(0, 2)),
    );

    // Pattern A: expand filtered to JoinReorder yields joinComm
    let moves = client
        .expand(&[], &join_plan, &[], &[RuleGroup::JoinReorder])
        .expect("expand JoinReorder failed");
    assert!(
        moves.iter().any(|m| m.rule == "joinComm"),
        "expected joinComm in moves: {moves:?}"
    );
    assert!(
        moves.iter().all(|m| m.group == RuleGroup::JoinReorder),
        "expected all moves in JoinReorder: {moves:?}"
    );

    // Expanding with Limit group on a join yields no moves
    let empty_moves = client
        .expand(&[], &join_plan, &[], &[RuleGroup::Limit])
        .expect("expand Limit failed");
    assert_eq!(empty_moves.len(), 0);
}

#[test]
fn left_join_to_inner_on_strict_opaque_op() {
    let mut client = spawn_client();
    let l = Table::new("l", &["int"]);
    let r = Table::new("r", &["int"]);

    // Strict opaque predicate on right-side column (col 1 of l ++ r)
    let strict_op = OpaqueOpDesc {
        name: "my_engine.is_positive".to_owned(),
        payload: "strict-v1".to_owned(),
        args: vec!["int".to_owned()],
        ret: "bool".to_owned(),
        error_free: true,
        strict: true,
        deterministic: true,
    };

    let left_join = PlanJson::join(
        "left",
        PlanJson::scan(&l),
        PlanJson::scan(&r),
        expr::eq(expr::var(0, 0), expr::var(0, 1)),
    );
    let filtered = PlanJson::filter(
        left_join,
        expr::opaque_op(&strict_op, vec![expr::var(0, 1)]),
    );

    // 1. Direct apply_at with leftJoinToInner
    let applied = client
        .apply_at(&[], &filtered, &[], "leftJoinToInner")
        .expect("apply_at leftJoinToInner failed");
    let expected_inner = PlanJson::filter(
        PlanJson::join(
            "inner",
            PlanJson::scan(&l),
            PlanJson::scan(&r),
            expr::eq(expr::var(0, 0), expr::var(0, 1)),
        ),
        expr::opaque_op(&strict_op, vec![expr::var(0, 1)]),
    );
    assert_eq!(
        applied,
        ApplyOutcome::Applied {
            plan: expected_inner,
            guarantee: Guarantee::Equiv,
        }
    );

    // 2. normalize also converts the LEFT JOIN to INNER JOIN (and pushes the filter!)
    let norm = client
        .normalize(&[], &filtered, Guarantee::Equiv, 40)
        .expect("normalize left join failed");
    assert!(
        norm.trace.iter().any(|s| s.rule == "leftJoinToInner"),
        "expected leftJoinToInner in normalize trace, got: {:?}",
        norm.trace
    );
    assert_eq!(
        norm.plan.as_value()["join"]["kind"],
        "inner",
        "expected normalized plan to be an inner join, got: {}",
        norm.plan.as_value()
    );
}

#[test]
fn constraints_enable_distinct_unique() {
    let mut client = spawn_client();
    let t = Table::new("t", &["int", "text"]);
    let pk = Constraint::PrimaryKey {
        table: t.clone(),
        cols: vec![0],
    };
    let plan = PlanJson::distinct(PlanJson::scan(&t));

    // Without constraint, distinctUnique does not match.
    let without = client
        .apply_at(&[], &plan, &[], "distinctUnique")
        .expect("apply_at without constraints failed");
    assert_eq!(without, ApplyOutcome::NoMatch);

    // With PrimaryKey constraint, distinctUnique drops the redundant DISTINCT.
    let with_pk = client
        .apply_at(&[pk], &plan, &[], "distinctUnique")
        .expect("apply_at with PrimaryKey failed");
    assert_eq!(
        with_pk,
        ApplyOutcome::Applied {
            plan: PlanJson::scan(&t),
            guarantee: Guarantee::Equiv,
        }
    );
}

#[test]
fn spawn_nonexistent_binary_returns_spawn_error() {
    let res = Client::spawn("/nonexistent/path/to/sqlemma-api");
    assert!(matches!(res, Err(ClientError::Spawn { .. })));
}

#[test]
fn datafusion_hello_and_catalog() {
    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("failed to spawn datafusion");
    let info = client.hello();
    assert_eq!(info.api_version, API_VERSION);
    assert_eq!(info.dialect, "datafusion");
    let rule_count = info.rule_count;
    assert!(rule_count > 0, "datafusion catalog must be non-empty");

    let rules = client.catalog().expect("datafusion catalog failed");
    assert_eq!(rules.len(), rule_count);
}

#[test]
fn datafusion_normalize_float64_div_equiv_vs_int32_div() {
    use serde_json::json;

    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("failed to spawn datafusion");
    let t = Table::new("nums", &["float64", "float64", "int32", "int32"]);

    // 1. DataFusion float64 division is non-trapping (opErrorFree = true), so
    //    filter(t, col0 > 0.0 AND (col0 / col1) > 1.0) splits at Guarantee::Equiv.
    let f0 = expr::var(0, 0);
    let f1 = expr::var(0, 1);
    let f0_gt_0 = expr::call(
        json!({ "name": "gt", "ty": "float64" }),
        vec![
            f0.clone(),
            json!({ "lit": { "ty": "float64", "value": 0.0_f64.to_bits() } }),
        ],
    );
    let fdiv = expr::call(json!({ "name": "divFloat", "ty": "float64" }), vec![f0, f1]);
    let fdiv_gt_1 = expr::call(
        json!({ "name": "gt", "ty": "float64" }),
        vec![
            fdiv,
            json!({ "lit": { "ty": "float64", "value": 1.0_f64.to_bits() } }),
        ],
    );
    let float_plan = PlanJson::filter(PlanJson::scan(&t), expr::and(f0_gt_0, fdiv_gt_1));

    let float_norm = client
        .normalize(&[], &float_plan, Guarantee::Equiv, 20)
        .expect("normalize datafusion float64 div failed");
    assert_eq!(float_norm.guarantee, Guarantee::Equiv);
    assert!(
        float_norm.trace.iter().any(|s| s.rule == "filterSplit"),
        "expected filterSplit on float64 div at Equiv, got: {:?}",
        float_norm.trace
    );
    assert!(float_norm.analyses.error_free);

    // 2. DataFusion int32 division traps on division by zero (opErrorFree = false),
    //    so filter(t, col2 > 0 AND (col2 / col3) > 1) stays unsplit at Guarantee::Equiv,
    //    and splits only at Guarantee::RefinesRemoveErr.
    let i0 = expr::var(0, 2);
    let i1 = expr::var(0, 3);
    let i0_gt_0 = expr::call(
        json!({ "name": "gt", "ty": "int32" }),
        vec![i0.clone(), json!({ "lit": { "ty": "int32", "value": 0 } })],
    );
    let idiv = expr::call(json!({ "name": "divInt", "ty": "int32" }), vec![i0, i1]);
    let idiv_gt_1 = expr::call(
        json!({ "name": "gt", "ty": "int32" }),
        vec![idiv, json!({ "lit": { "ty": "int32", "value": 1 } })],
    );
    let int_plan = PlanJson::filter(PlanJson::scan(&t), expr::and(i0_gt_0, idiv_gt_1));

    let int_norm_equiv = client
        .normalize(&[], &int_plan, Guarantee::Equiv, 20)
        .expect("normalize datafusion int32 div at Equiv failed");
    assert_eq!(int_norm_equiv.plan, int_plan);
    assert_eq!(int_norm_equiv.trace.len(), 0);

    let int_norm_ref = client
        .normalize(&[], &int_plan, Guarantee::RefinesRemoveErr, 20)
        .expect("normalize datafusion int32 div at RefinesRemoveErr failed");
    assert_eq!(int_norm_ref.guarantee, Guarantee::RefinesRemoveErr);
    assert!(
        int_norm_ref.trace.iter().any(|s| s.rule == "filterSplit"),
        "expected filterSplit on int32 div at RefinesRemoveErr, got: {:?}",
        int_norm_ref.trace
    );
}

#[test]
fn datafusion_opaque_roundtrip_and_verify_trace() {
    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("failed to spawn datafusion");
    let t = Table::new("events", &["uint64", "utf8", "bool"]);

    let op_desc = OpaqueOpDesc {
        name: "df.regex_match".to_owned(),
        payload: "pattern=^foo".to_owned(),
        args: vec!["utf8".to_owned()],
        ret: "bool".to_owned(),
        error_free: true,
        strict: true,
        deterministic: true,
    };
    let plan_desc = OpaquePlanDesc {
        name: "df.parquet_scan_wrapper".to_owned(),
        payload: "compression=zstd".to_owned(),
        ins: vec![vec![
            "uint64".to_owned(),
            "utf8".to_owned(),
            "bool".to_owned(),
        ]],
        out: vec!["uint64".to_owned(), "utf8".to_owned(), "bool".to_owned()],
        error_free: true,
        deterministic: true,
    };

    let inner_pred = expr::opaque_op(&op_desc, vec![expr::var(0, 1)]);
    let below = PlanJson::filter(
        PlanJson::scan(&t),
        expr::and(inner_pred.clone(), expr::lit_bool(Some(true))),
    );
    let before = PlanJson::filter(
        PlanJson::opaque_plan(&plan_desc, vec![below]),
        expr::and(expr::var(0, 2), expr::lit_bool(Some(true))),
    );

    let norm = client
        .normalize(&[], &before, Guarantee::Equiv, 40)
        .expect("normalize datafusion opaque plan failed");

    let expected_below = PlanJson::filter(PlanJson::scan(&t), inner_pred);
    let expected_after = PlanJson::filter(
        PlanJson::opaque_plan(&plan_desc, vec![expected_below]),
        expr::var(0, 2),
    );
    assert_eq!(norm.plan, expected_after);
    assert_eq!(norm.guarantee, Guarantee::Equiv);

    let trace_pairs: Vec<(Path, String)> = norm
        .trace
        .iter()
        .map(|s| (s.path.clone(), s.rule.clone()))
        .collect();
    let verdict = client
        .verify_trace(&[], &before, &norm.plan, &trace_pairs)
        .expect("verify_trace on datafusion plan failed");
    assert_eq!(
        verdict,
        VerifyVerdict::Certified {
            guarantee: Guarantee::Equiv,
        }
    );
}

#[test]
fn postgres_exec_rows_runtime_error_and_opaque() {
    use serde_json::json;

    let mut client = spawn_client();
    let t = Table::new("t", &["int", "text"]);
    let tables = vec![TableData {
        name: "t".to_owned(),
        schema: vec!["int".to_owned(), "text".to_owned()],
        rows: vec![
            vec![json!(1), json!("a")],
            vec![json!(2), json!(null)],
            vec![json!(3), json!("c")],
        ],
    }];

    // 1. Normal rows with filter
    let filter_plan = PlanJson::filter(
        PlanJson::scan(&t),
        expr::call(
            json!({ "name": "gt", "ty": "int" }),
            vec![expr::var(0, 0), expr::lit_int(Some(1))],
        ),
    );
    let ok = client
        .exec(&tables, &filter_plan)
        .expect("postgres exec failed");
    assert_eq!(
        ok,
        ExecOutcome::Ok {
            rows: vec![vec![json!(2), json!(null)], vec![json!(3), json!("c")]],
            error_free: true,
        }
    );

    // 2. Runtime error: int4 division by zero
    let d = Table::new("d", &["int4", "int4"]);
    let div_tables = vec![TableData {
        name: "d".to_owned(),
        schema: vec!["int4".to_owned(), "int4".to_owned()],
        rows: vec![vec![json!(10), json!(0)]],
    }];
    let div_plan = PlanJson::project(
        PlanJson::scan(&d),
        vec![expr::call(
            json!({ "name": "div4" }),
            vec![expr::var(0, 0), expr::var(0, 1)],
        )],
    );
    let err = client
        .exec(&div_tables, &div_plan)
        .expect("postgres exec div-by-zero failed");
    assert_eq!(err, ExecOutcome::RuntimeError { error_free: false });

    // 3. Opaque operator -> ExecOutcome::OpaqueOp
    let op_desc = OpaqueOpDesc {
        name: "pg.custom_pred".to_owned(),
        payload: "v1".to_owned(),
        args: vec!["int".to_owned()],
        ret: "bool".to_owned(),
        error_free: true,
        strict: true,
        deterministic: true,
    };
    let opaque_plan = PlanJson::filter(
        PlanJson::scan(&t),
        expr::opaque_op(&op_desc, vec![expr::var(0, 0)]),
    );
    let opaque = client
        .exec(&tables, &opaque_plan)
        .expect("postgres exec opaqueOp failed");
    assert_eq!(opaque, ExecOutcome::OpaqueOp { error_free: true });
}

#[test]
fn datafusion_exec_float_div_int_div_and_opaque() {
    use serde_json::json;

    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("failed to spawn datafusion");
    let t = Table::new("nums", &["float64", "float64", "int32", "int32"]);

    // 1. Non-trapping float64 1.0 / 0.0 -> Ok with +Infinity bit pattern, error_free: true
    let tables = vec![TableData {
        name: "nums".to_owned(),
        schema: vec![
            "float64".to_owned(),
            "float64".to_owned(),
            "int32".to_owned(),
            "int32".to_owned(),
        ],
        rows: vec![
            vec![
                json!(1.0_f64.to_bits()),
                json!(0.0_f64.to_bits()),
                json!(10),
                json!(2),
            ],
            vec![
                json!(6.0_f64.to_bits()),
                json!(2.0_f64.to_bits()),
                json!(9),
                json!(3),
            ],
        ],
    }];
    let float_div_plan = PlanJson::project(
        PlanJson::scan(&t),
        vec![expr::call(
            json!({ "name": "divFloat", "ty": "float64" }),
            vec![expr::var(0, 0), expr::var(0, 1)],
        )],
    );
    let ok = client
        .exec(&tables, &float_div_plan)
        .expect("datafusion exec float64 div failed");
    assert_eq!(
        ok,
        ExecOutcome::Ok {
            rows: vec![
                vec![json!((1.0_f64 / 0.0_f64).to_bits())],
                vec![json!(3.0_f64.to_bits())],
            ],
            error_free: true,
        }
    );

    // 2. Trapping int32 division by zero -> RuntimeError, error_free: false
    let zero_tables = vec![TableData {
        name: "nums".to_owned(),
        schema: vec![
            "float64".to_owned(),
            "float64".to_owned(),
            "int32".to_owned(),
            "int32".to_owned(),
        ],
        rows: vec![vec![
            json!(1.0_f64.to_bits()),
            json!(2.0_f64.to_bits()),
            json!(10),
            json!(0),
        ]],
    }];
    let int_div_plan = PlanJson::project(
        PlanJson::scan(&t),
        vec![expr::call(
            json!({ "name": "divInt", "ty": "int32" }),
            vec![expr::var(0, 2), expr::var(0, 3)],
        )],
    );
    let err = client
        .exec(&zero_tables, &int_div_plan)
        .expect("datafusion exec int32 div-by-zero failed");
    assert_eq!(err, ExecOutcome::RuntimeError { error_free: false });

    // 3. Opaque operator -> OpaqueOp
    let op_desc = OpaqueOpDesc {
        name: "df.custom_pred".to_owned(),
        payload: "v1".to_owned(),
        args: vec!["int32".to_owned()],
        ret: "bool".to_owned(),
        error_free: true,
        strict: true,
        deterministic: true,
    };
    let opaque_plan = PlanJson::filter(
        PlanJson::scan(&t),
        expr::opaque_op(&op_desc, vec![expr::var(0, 2)]),
    );
    let opaque = client
        .exec(&tables, &opaque_plan)
        .expect("datafusion exec opaqueOp failed");
    assert_eq!(opaque, ExecOutcome::OpaqueOp { error_free: true });
}

#[test]
fn check_equiv_bidirectional_search_certifies_join_and_predicate_reordering() {
    let mut client = spawn_client();
    let a = Table::new("a", &["int"]);
    let b = Table::new("b", &["int"]);

    // 1. Projected join commutation with swapped equality operands:
    //    π[a.0](A ⋈[a.0 = b.0] B) ≡ π[a.0](B ⋈[b.0 = a.0] A)
    let join_ab = PlanJson::project(
        PlanJson::join(
            "inner",
            PlanJson::scan(&a),
            PlanJson::scan(&b),
            expr::eq(expr::var(0, 0), expr::var(0, 1)),
        ),
        vec![expr::var(0, 0)],
    );
    let join_ba = PlanJson::project(
        PlanJson::join(
            "inner",
            PlanJson::scan(&b),
            PlanJson::scan(&a),
            expr::eq(expr::var(0, 0), expr::var(0, 1)),
        ),
        vec![expr::var(0, 1)],
    );
    let eq_join = client
        .check_equiv(&[], &join_ab, &join_ba, 20)
        .expect("check_equiv join commutation failed");
    assert_eq!(eq_join.result, EquivResult::Equal);
    assert!(!eq_join.trace_a.is_empty() || !eq_join.trace_b.is_empty());

    // 2. 3-way disjunction odd permutation:
    //    σ[e1 ∨ (e2 ∨ e3)](A) ≡ σ[e2 ∨ (e1 ∨ e3)](A)
    let e1 = expr::eq(expr::var(0, 0), expr::lit_int(Some(1)));
    let e2 = expr::eq(expr::var(0, 0), expr::lit_int(Some(2)));
    let e3 = expr::eq(expr::var(0, 0), expr::lit_int(Some(3)));
    let or_123 = PlanJson::filter(
        PlanJson::scan(&a),
        expr::or(e1.clone(), expr::or(e2.clone(), e3.clone())),
    );
    let or_213 = PlanJson::filter(PlanJson::scan(&a), expr::or(e2, expr::or(e1, e3)));
    let eq_or = client
        .check_equiv(&[], &or_123, &or_213, 20)
        .expect("check_equiv orSwap failed");
    assert_eq!(eq_or.result, EquivResult::Equal);
}

#[test]
fn datafusion_decimal128_large_coeff_roundtrips_without_f64_truncation() {
    use serde_json::json;

    let mut client =
        Client::spawn_with_dialect(api_bin(), "datafusion").expect("failed to spawn datafusion");
    let big: i128 = 12_345_678_901_234_567_890_123_456_789_012_345_678;
    let lit_big = expr::lit("decimal128", json!({ "coeff": big, "scale": 4 }));
    let plan = PlanJson::filter(
        PlanJson::new(json!({
            "values": { "schema": ["decimal128"], "rows": [[lit_big]] }
        })),
        expr::lit_bool(Some(true)),
    );

    let norm = client
        .normalize(&[], &plan, Guarantee::Equiv, 20)
        .expect("normalize big decimal128 failed");
    let rendered = norm.plan.as_value().to_string();
    assert!(
        rendered.contains("12345678901234567890123456789012345678"),
        "expected exact 38-digit decimal128 coeff preserved across JSON round-trip, got: {rendered}"
    );

    let exec = client
        .exec(&[], &norm.plan)
        .expect("exec big decimal128 failed");
    match exec {
        ExecOutcome::Ok { rows, .. } => {
            assert_eq!(rows.len(), 1);
            let coeff_str = rows[0][0]["coeff"]
                .as_number()
                .expect("coeff must be a JSON number")
                .as_str();
            assert_eq!(coeff_str, "12345678901234567890123456789012345678");
        }
        ExecOutcome::RuntimeError { .. }
        | ExecOutcome::OutOfFuel { .. }
        | ExecOutcome::OpaqueOp { .. } => {
            panic!("expected Ok for big decimal128 exec, got: {exec:?}");
        }
    }
}
