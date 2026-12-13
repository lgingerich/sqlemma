use std::collections::HashSet;
use std::path::PathBuf;

use sqlemma_client::{
    API_VERSION, ApplyOutcome, Client, ClientError, Constraint, EquivResult, Guarantee,
    OpaqueOpDesc, OpaquePlanDesc, Path, PlanJson, RuleGroup, Step, Table, VerifyVerdict, expr,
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
    assert_eq!(info.rule_count, 100);

    let rules = client.catalog().expect("catalog request failed");
    assert_eq!(rules.len(), 100);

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
