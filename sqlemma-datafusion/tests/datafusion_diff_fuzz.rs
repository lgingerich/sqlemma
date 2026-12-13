use std::path::PathBuf;

use sqlemma_datafusion::fuzz::{
    BisectStage, DiffCase, OptDiffKind, boundary_cases, format_opt_diff_report,
    format_rule_falsify_report, format_slt_report, format_three_way_report,
    format_tpch_full_report, generate_chaos_cases, generate_error_free_cases, generate_fuzz_cases,
    run_builtin_validator_suite, run_opt_diff_suite, run_rule_falsify_suite, run_slt_smoke_suite,
    run_three_way_suite, run_tpch_full_suite, run_tpch_smoke_suite,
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
async fn chaos_suite_three_way_oracle() {
    let cases = generate_chaos_cases(7, 80);
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("chaos(seed=7,n=80)", &report);
    eprintln!("{summary}");
    assert!(
        report.planned >= 60,
        "expected most chaos queries to plan:\n{summary}"
    );
    assert!(
        report.failures.is_empty(),
        "chaos 3-way oracle failures:\n{summary}"
    );
}

#[tokio::test]
async fn error_free_suite_three_way_oracle() {
    let cases = generate_error_free_cases(13, 80);
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("error-free(seed=13,n=80)", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.plan_skipped, 0,
        "all error-free queries must plan:\n{summary}"
    );
    assert!(
        report.error_free_checked >= 40,
        "expected aggressive errorFree coverage:\n{summary}"
    );
    assert!(
        report.failures.is_empty(),
        "error-free 3-way oracle failures:\n{summary}"
    );
}

#[tokio::test]
async fn opt_diff_detects_and_bisects_df_bug_002() {
    let cases = vec![DiffCase {
        name: "df_bug_002_projection_pushdown".to_owned(),
        sql: "SELECT s, ((a + b) / s) AS c1 FROM (SELECT i8, SUM(CAST(i8 AS INT)) AS a, SUM(CAST(i16 AS INT)) AS b, SUM(i32) AS s FROM t_ints GROUP BY i8) g WHERE s <> 0".to_owned(),
    }];
    let report = run_opt_diff_suite(&cases)
        .await
        .unwrap_or_else(|e| panic!("run_opt_diff_suite failed: {e}"));
    let summary = format_opt_diff_report("df-bug-002", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-002:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .unwrap_or_else(|| panic!("missing finding"));
    assert_eq!(finding.kind, OptDiffKind::SpuriousError, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .unwrap_or_else(|| panic!("expected bisection result:\n{summary}"));
    assert_eq!(bisect.stage, BisectStage::Physical, "{summary}");
    assert!(
        bisect
            .culprit_rules
            .iter()
            .any(|r| r == "ProjectionPushdown"),
        "expected ProjectionPushdown to be bisected as culprit:\n{summary}"
    );
}

#[tokio::test]
async fn opt_diff_detects_and_bisects_df_bug_004() {
    let cases = vec![DiffCase {
        name: "df_bug_004_push_down_filter_order_swap".to_owned(),
        sql: "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0"
            .to_owned(),
    }];
    let report = run_opt_diff_suite(&cases)
        .await
        .unwrap_or_else(|e| panic!("run_opt_diff_suite failed: {e}"));
    let summary = format_opt_diff_report("df-bug-004", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-004:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .unwrap_or_else(|| panic!("missing finding"));
    assert_eq!(finding.kind, OptDiffKind::SpuriousError, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .unwrap_or_else(|| panic!("expected bisection result:\n{summary}"));
    assert_eq!(bisect.stage, BisectStage::Logical, "{summary}");
    assert!(
        bisect.culprit_rules.iter().any(|r| r == "push_down_filter"),
        "expected push_down_filter to be bisected as culprit:\n{summary}"
    );
}

#[tokio::test]
async fn opt_diff_detects_and_bisects_df_bug_005() {
    let cases = vec![DiffCase {
        name: "df_bug_005_push_down_filter_past_sort_fetch".to_owned(),
        sql: "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v DESC NULLS FIRST LIMIT 3) sub WHERE k = 2"
            .to_owned(),
    }];
    let report = run_opt_diff_suite(&cases)
        .await
        .unwrap_or_else(|e| panic!("run_opt_diff_suite failed: {e}"));
    let summary = format_opt_diff_report("df-bug-005", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-005:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .unwrap_or_else(|| panic!("missing finding"));
    assert_eq!(finding.kind, OptDiffKind::WrongResult, "{summary}");
    assert_eq!(finding.baseline_outcome, "Ok(0 rows)", "{summary}");
    assert_eq!(finding.default_outcome, "Ok(2 rows)", "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .unwrap_or_else(|| panic!("expected bisection result:\n{summary}"));
    assert_eq!(bisect.stage, BisectStage::Logical, "{summary}");
    assert!(
        bisect.culprit_rules.iter().any(|r| r == "push_down_filter")
            && bisect.culprit_rules.iter().any(|r| r == "push_down_limit"),
        "expected push_down_filter + push_down_limit to be bisected as culprits:\n{summary}"
    );
}

#[tokio::test]
async fn opt_diff_detects_and_bisects_df_bug_006() {
    let cases = vec![DiffCase {
        name: "df_bug_006_topk_aggregation_nulls_first".to_owned(),
        sql: "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2"
            .to_owned(),
    }];
    let report = run_opt_diff_suite(&cases)
        .await
        .unwrap_or_else(|e| panic!("run_opt_diff_suite failed: {e}"));
    let summary = format_opt_diff_report("df-bug-006", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-006:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .unwrap_or_else(|| panic!("missing finding"));
    assert_eq!(finding.kind, OptDiffKind::WrongResult, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .unwrap_or_else(|| panic!("expected bisection result:\n{summary}"));
    assert_eq!(bisect.stage, BisectStage::Interaction, "{summary}");
    assert!(
        bisect.culprit_rules.iter().any(|r| r == "LimitAggregation")
            && bisect.culprit_rules.iter().any(|r| r == "push_down_limit"),
        "expected LimitAggregation + push_down_limit to be bisected as culprits:\n{summary}"
    );
}

#[tokio::test]
async fn opt_diff_detects_and_bisects_df_bug_007() {
    let cases = vec![DiffCase {
        name: "df_bug_007_eliminate_group_by_constant_empty".to_owned(),
        sql: "SELECT 'x' AS g, COUNT(*) AS cnt FROM t_empty GROUP BY 'x'".to_owned(),
    }];
    let report = run_opt_diff_suite(&cases)
        .await
        .unwrap_or_else(|e| panic!("run_opt_diff_suite failed: {e}"));
    let summary = format_opt_diff_report("df-bug-007", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-007:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .unwrap_or_else(|| panic!("missing finding"));
    assert_eq!(finding.kind, OptDiffKind::WrongResult, "{summary}");
    assert_eq!(finding.baseline_outcome, "Ok(0 rows)", "{summary}");
    assert_eq!(finding.default_outcome, "Ok(1 rows)", "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .unwrap_or_else(|| panic!("expected bisection result:\n{summary}"));
    assert_eq!(bisect.stage, BisectStage::Logical, "{summary}");
    assert!(
        bisect
            .culprit_rules
            .iter()
            .any(|r| r == "eliminate_group_by_constant"),
        "expected eliminate_group_by_constant to be bisected as culprit:\n{summary}"
    );
}

#[tokio::test]
async fn per_rule_falsify_on_datafusion() {
    let mut cases = boundary_cases();
    cases.extend(generate_fuzz_cases(42, 40));
    cases.extend(generate_error_free_cases(13, 20));
    let report = run_rule_falsify_suite(&api_bin(), &cases)
        .await
        .unwrap_or_else(|e| panic!("run_rule_falsify_suite failed: {e}"));
    let summary = format_rule_falsify_report("falsify", &report);
    eprintln!("{summary}");
    assert!(
        report.moves_checked >= 50,
        "expected substantial 1-step move coverage:\n{summary}"
    );
    assert!(
        report.failures.is_empty(),
        "per-rule falsify violations:\n{summary}"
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
            "[tpch-smoke] {} rows={} trace_len={}",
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
async fn tpch_full_22_queries_sqlemma_and_opt_diff() {
    let report = run_tpch_full_suite(&api_bin(), 60)
        .await
        .unwrap_or_else(|e| panic!("run_tpch_full_suite failed: {e}"));
    let summary = format_tpch_full_report(&report);
    eprintln!("{summary}");
    assert_eq!(
        report.queries.len(),
        22,
        "expected all 22 official TPC-H queries:\n{summary}"
    );
    assert!(
        report.sqlemma_failures.is_empty(),
        "TPC-H 22 SqlemmaOptimizerRule failures:\n{summary}"
    );
    assert!(
        report.opt_diff_findings.is_empty(),
        "TPC-H 22 opt-diff findings:\n{summary}"
    );
}

#[tokio::test]
async fn slt_smoke_suite_on_datafusion() {
    let report = run_slt_smoke_suite(&api_bin(), 60, Some(50))
        .await
        .unwrap_or_else(|e| panic!("run_slt_smoke_suite failed: {e}"));
    let summary = format_slt_report(&report);
    eprintln!("{summary}");
    assert!(
        report.files >= 10,
        "expected smoke.txt files to be processed:\n{summary}"
    );
    assert!(
        report.queries_checked >= 100,
        "expected substantial sqllogictest query coverage:\n{summary}"
    );
    assert!(
        report.sqlemma_failures.is_empty(),
        "sqllogictest SqlemmaOptimizerRule failures:\n{summary}"
    );
    assert!(
        report.opt_diff_findings.is_empty(),
        "sqllogictest opt-diff findings:\n{summary}"
    );
}

#[tokio::test]
async fn regression_order_limit_zero_does_not_panic_topk() {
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

#[tokio::test]
async fn regression_duplicate_group_by_preserves_column_count() {
    let cases = vec![
        DiffCase {
            name: "dup_group_by_single".to_owned(),
            sql: "SELECT cor0.i32 FROM t_ints AS cor0 GROUP BY cor0.i32, cor0.i32".to_owned(),
        },
        DiffCase {
            name: "dup_group_by_distinct".to_owned(),
            sql: "SELECT DISTINCT cor0.i32 FROM t_ints AS cor0 GROUP BY cor0.i32, cor0.i32"
                .to_owned(),
        },
        DiffCase {
            name: "dup_group_by_aliased".to_owned(),
            sql: "SELECT cor0.i32 AS c0 FROM t_ints cor0 GROUP BY cor0.i32, cor0.i32".to_owned(),
        },
    ];
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("reg_dup_group_by", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
}

#[tokio::test]
async fn regression_unsatisfiable_stacked_filter_does_not_cast_to_null() {
    let cases = vec![
        DiffCase {
            name: "unsat_between_int64_cast".to_owned(),
            sql: "SELECT id FROM t_floats WHERE (id BETWEEN 88 AND 72) AND id > 5 AND f32 < 48.40"
                .to_owned(),
        },
        DiffCase {
            name: "unsat_bounds_float64_cast".to_owned(),
            sql: "SELECT id FROM t_floats WHERE id < 66 AND ((id = 7)) AND ((id >= 72 AND id <= 34) AND ((f32 < 90.94))) AND f32 > 4.60"
                .to_owned(),
        },
        DiffCase {
            name: "erroring_outer_filter_not_merged".to_owned(),
            sql: "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0"
                .to_owned(),
        },
    ];
    let report = run_three_way_suite(&api_bin(), &cases, 60)
        .await
        .unwrap_or_else(|e| panic!("run_three_way_suite failed: {e}"));
    let summary = format_three_way_report("reg_unsat_filter_cast", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
}
