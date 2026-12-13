use std::path::PathBuf;

use sqlemma_datafusion::fuzz::{
    boundary_cases, format_three_way_report, generate_fuzz_cases, run_builtin_validator_suite,
    run_three_way_suite, run_tpch_smoke_suite,
};

fn api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

#[tokio::test]
async fn boundary_suite_three_way_oracle() {
    let cases = boundary_cases();
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("boundary", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.plan_skipped, 0,
        "all boundary queries must plan:\n{summary}"
    );
    assert!(
        report.exec_checked >= 25,
        "expected substantial exec coverage:\n{summary}"
    );
    assert!(
        report.equiv_checked >= 40,
        "expected substantial equiv coverage:\n{summary}"
    );
    assert!(
        report.error_free_checked >= 10,
        "expected errorFree checks:\n{summary}"
    );
    assert!(
        report.failures.is_empty(),
        "boundary 3-way oracle failures:\n{summary}"
    );
}

#[tokio::test]
async fn fuzz_suite_200_queries_three_way_oracle() {
    let cases = generate_fuzz_cases(42, 200);
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("fuzz(seed=42,n=200)", &report);
    eprintln!("{summary}");
    assert!(
        report.planned >= 180,
        "expected most fuzz queries to plan:\n{summary}"
    );
    assert!(
        report.exec_checked >= 80,
        "expected substantial exec coverage:\n{summary}"
    );
    assert!(
        report.equiv_rewritten > 0,
        "expected Equiv rewrites on fuzz suite:\n{summary}"
    );
    assert!(
        report.failures.is_empty(),
        "fuzz 3-way oracle failures:\n{summary}"
    );
}

#[tokio::test]
async fn builtin_optimizer_translation_validation() {
    let mut cases = boundary_cases();
    cases.extend(generate_fuzz_cases(42, 50));
    let report = run_builtin_validator_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_builtin_validator_suite failed: {e}"));
    eprintln!(
        "[validate] total={} planned={} plan_skipped={} validated={} unsupported_skipped={} equal={} unknown={} errors={}",
        report.total,
        report.planned,
        report.plan_skipped,
        report.validated,
        report.unsupported_skipped,
        report.equal,
        report.unknown,
        report.errors.len()
    );
    assert!(
        report.errors.is_empty(),
        "validator errors: {:?}",
        report.errors
    );
    assert!(
        report.equal > 0,
        "expected non-zero certified Equal verdicts from TranslationValidator"
    );
}

#[tokio::test]
async fn tpch_smoke_suite_with_sqlemma_optimizer() {
    let report = run_tpch_smoke_suite(&api_bin(), 60)
        .await
        .unwrap_or_else(|e| panic!("run_tpch_smoke_suite failed: {e}"));
    for q in &report.queries {
        eprintln!(
            "[tpch] {} rows={} trace_len={}",
            q.name, q.rows, q.trace_len
        );
    }
    assert_eq!(report.queries.len(), 8, "expected 8 TPC-H smoke queries");
    assert!(
        report.failures.is_empty(),
        "TPC-H smoke failures: {:?}",
        report.failures
    );
}

#[tokio::test]
async fn regression_order_limit_zero_does_not_panic_topk() {
    use sqlemma_datafusion::fuzz::DiffCase;

    let cases = vec![
        DiffCase {
            name: "order_limit_zero_equiv".to_owned(),
            sql: "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k ASC NULLS LAST LIMIT 0".to_owned(),
        },
        DiffCase {
            name: "order_limit_zero_offset".to_owned(),
            sql: "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k DESC NULLS FIRST LIMIT 0 OFFSET 1".to_owned(),
        },
    ];
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("reg_limit_zero", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
}

#[tokio::test]
async fn regression_utf8_to_date32_cast_stays_opaque() {
    use sqlemma_datafusion::fuzz::DiffCase;

    let cases = vec![
        DiffCase {
            name: "date32_ne_literal".to_owned(),
            sql: "SELECT k, b, s FROM t_mixed WHERE (dt <> DATE '1970-01-01')".to_owned(),
        },
        DiffCase {
            name: "date32_lt_literal".to_owned(),
            sql: "SELECT k FROM t_mixed WHERE (dt < DATE '1970-01-01') AND TRUE".to_owned(),
        },
    ];
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("reg_date32_cast", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert_eq!(
        report.exec_opaque_skipped, 2,
        "Utf8 -> Date32 casts must stay opaqueOp rather than erroring in DataFusion.evalCast:\n{summary}"
    );
    assert!(report.failures.is_empty(), "{summary}");
}
