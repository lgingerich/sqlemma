//! Unified `DataFusion` 56 conformance, 3-way differential oracle, optimizer-bisection,
//! per-rule falsification, translation-validation, TPC-H, and `sqllogictest` integration tests.

use std::error::Error;
use std::path::{Path, PathBuf};

use conformance::diff::{
    OptDiffKind, format_opt_diff_report, format_rule_falsify_report, format_slt_report,
    format_three_way_report, format_tpch_report, format_validator_report, run_opt_diff_suite,
    run_rule_falsify_suite, run_slt_suite, run_three_way_suite, run_tpch_suite, run_validate_suite,
};
use conformance::diff_gen::{
    UnifiedDiffCase, boundary_cases, generate_chaos_cases, generate_error_free_cases,
    generate_fuzz_cases,
};
use conformance::engine::{BisectStage, SqlEngine};
use conformance::engine_df::DataFusionEngine;
use conformance::selection::smoke_files;

type TestResult = Result<(), Box<dyn Error>>;

fn api_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-api")
}

fn tpc_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/lingo-db")
}

fn slt_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/sqllogictest")
}

fn df_with_fixture() -> Result<DataFusionEngine, Box<dyn Error>> {
    let mut engine = DataFusionEngine::new()?;
    engine.load_standard_fixture()?;
    Ok(engine)
}

fn df_api_with_fixture() -> Result<DataFusionEngine, Box<dyn Error>> {
    let mut engine = DataFusionEngine::with_sqlemma_api(api_bin())?;
    engine.load_standard_fixture()?;
    Ok(engine)
}

#[test]
fn boundary_suite_three_way_oracle() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = boundary_cases(engine.capabilities());
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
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
    Ok(())
}

#[test]
fn fuzz_suite_200_queries_three_way_oracle() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = generate_fuzz_cases(engine.capabilities(), 42, 200);
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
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
    Ok(())
}

#[test]
fn chaos_suite_three_way_oracle() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = generate_chaos_cases(engine.capabilities(), 7, 80);
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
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
    Ok(())
}

#[test]
fn error_free_suite_three_way_oracle() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = generate_error_free_cases(engine.capabilities(), 13, 80);
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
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
    Ok(())
}

#[test]
fn opt_diff_detects_and_bisects_df_bug_002() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_002_projection_pushdown",
        "SELECT s, ((a + b) / s) AS c1 FROM (SELECT i8, SUM(CAST(i8 AS INT)) AS a, SUM(CAST(i16 AS INT)) AS b, SUM(i32) AS s FROM t_ints GROUP BY i8) g WHERE s <> 0",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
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
        .ok_or("missing DF-BUG-002 finding")?;
    assert_eq!(finding.kind, OptDiffKind::SpuriousError, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .ok_or("expected bisection result for DF-BUG-002")?;
    assert_eq!(bisect.stage, BisectStage::Physical, "{summary}");
    assert!(
        bisect
            .culprit_rules
            .iter()
            .any(|r| r == "ProjectionPushdown"),
        "expected ProjectionPushdown to be bisected as culprit:\n{summary}"
    );
    Ok(())
}

#[test]
fn opt_diff_detects_and_bisects_df_bug_004() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_004_push_down_filter_order_swap",
        "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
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
        .ok_or("missing DF-BUG-004 finding")?;
    assert_eq!(finding.kind, OptDiffKind::SpuriousError, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .ok_or("expected bisection result for DF-BUG-004")?;
    assert_eq!(bisect.stage, BisectStage::Interaction, "{summary}");
    assert!(
        bisect.culprit_rules.iter().any(|r| r == "push_down_filter")
            && bisect.culprit_rules.iter().any(|r| r == "FilterPushdown"),
        "expected both push_down_filter and FilterPushdown to be bisected as culprits:\n{summary}"
    );
    Ok(())
}

#[test]
fn opt_diff_confirms_df_bug_005_fixed_in_56() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_005_push_down_filter_past_sort_fetch",
        "SELECT k, v FROM (SELECT k, v FROM t_right ORDER BY v DESC NULLS FIRST LIMIT 3) sub WHERE k = 2",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
    let summary = format_opt_diff_report("df-bug-005", &report);
    eprintln!("{summary}");
    assert_eq!(report.matches, 1, "expected match in DF 56:\n{summary}");
    assert!(
        report.findings.is_empty(),
        "expected DF-BUG-005 to stay fixed in DataFusion 56:\n{summary}"
    );
    Ok(())
}

#[test]
fn opt_diff_confirms_df_bug_006_fixed_in_56() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_006_topk_aggregation_nulls_first",
        "SELECT k, MAX(v) AS mv FROM t_right GROUP BY k ORDER BY mv DESC NULLS FIRST LIMIT 2",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
    let summary = format_opt_diff_report("df-bug-006", &report);
    eprintln!("{summary}");
    assert_eq!(report.matches, 1, "expected match in DF 56:\n{summary}");
    assert!(
        report.findings.is_empty(),
        "expected DF-BUG-006 to stay fixed in DataFusion 56:\n{summary}"
    );
    Ok(())
}

#[test]
fn opt_diff_confirms_df_bug_007_fixed_in_56() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_007_eliminate_group_by_constant_empty",
        "SELECT 'x' AS g, COUNT(*) AS cnt FROM t_empty GROUP BY 'x'",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
    let summary = format_opt_diff_report("df-bug-007", &report);
    eprintln!("{summary}");
    assert_eq!(report.matches, 1, "expected match in DF 56:\n{summary}");
    assert!(
        report.findings.is_empty(),
        "expected DF-BUG-007 to stay fixed in DataFusion 56:\n{summary}"
    );
    Ok(())
}

#[test]
fn opt_diff_detects_and_bisects_df_bug_008() -> TestResult {
    let mut engine = df_with_fixture()?;
    let cases = vec![UnifiedDiffCase::new(
        "df_bug_008_count_distinct_float_neg_zero",
        "SELECT COUNT(DISTINCT f64) AS c1 FROM t_floats",
    )];
    let report = run_opt_diff_suite(&mut engine, &cases)?;
    let summary = format_opt_diff_report("df-bug-008", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.findings.len(),
        1,
        "expected opt-diff to detect DF-BUG-008 in DataFusion 56.0.0:\n{summary}"
    );
    let finding = report
        .findings
        .first()
        .ok_or("missing DF-BUG-008 finding")?;
    assert_eq!(finding.kind, OptDiffKind::WrongResult, "{summary}");
    let bisect = finding
        .bisection
        .as_ref()
        .ok_or("expected bisection result for DF-BUG-008")?;
    assert_eq!(bisect.stage, BisectStage::Logical, "{summary}");
    assert!(
        bisect
            .culprit_rules
            .iter()
            .any(|r| r == "single_distinct_aggregation_to_group_by"),
        "expected single_distinct_aggregation_to_group_by to be bisected as culprit:\n{summary}"
    );
    Ok(())
}

#[test]
fn per_rule_falsify_on_datafusion() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let caps = engine.capabilities();
    let mut cases = boundary_cases(caps);
    cases.extend(generate_fuzz_cases(caps, 42, 40));
    cases.extend(generate_error_free_cases(caps, 13, 20));
    let report = run_rule_falsify_suite(&mut engine, &cases)?;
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
    Ok(())
}

#[test]
fn builtin_optimizer_translation_validation() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let caps = engine.capabilities();
    let mut cases = boundary_cases(caps);
    cases.extend(generate_fuzz_cases(caps, 42, 50));
    let report = run_validate_suite(&mut engine, &cases, 60)?;
    let summary = format_validator_report("validate", &report);
    eprintln!("{summary}");
    assert!(report.errors.is_empty(), "validator errors:\n{summary}");
    assert!(
        report.equal > 0,
        "expected non-zero certified Equal verdicts from TranslationValidator:\n{summary}"
    );
    Ok(())
}

#[test]
fn tpch_smoke_suite_with_sqlemma_optimizer() -> TestResult {
    let mut engine = DataFusionEngine::with_sqlemma_api(api_bin())?;
    let report = run_tpch_suite(&mut engine, &tpc_root(), true, 60)?;
    let summary = format_tpch_report("tpch-smoke", &report);
    eprintln!("{summary}");
    assert_eq!(
        report.queries.len(),
        8,
        "expected 8 TPC-H smoke queries:\n{summary}"
    );
    assert!(
        report.sqlemma_failures.is_empty(),
        "TPC-H smoke failures:\n{summary}"
    );
    Ok(())
}

#[test]
fn tpch_full_22_queries_sqlemma_and_opt_diff() -> TestResult {
    let mut engine = DataFusionEngine::with_sqlemma_api(api_bin())?;
    let report = run_tpch_suite(&mut engine, &tpc_root(), false, 60)?;
    let summary = format_tpch_report("tpch-22", &report);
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
    Ok(())
}

#[test]
fn slt_smoke_suite_on_datafusion() -> TestResult {
    let mut engine = DataFusionEngine::with_sqlemma_api(api_bin())?;
    let files = smoke_files(&Path::new(env!("CARGO_MANIFEST_DIR")).join("smoke.txt"))?;
    let report = run_slt_suite(&mut engine, &slt_root(), &files, Some(50), 60)?;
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
    Ok(())
}

#[test]
fn regression_order_limit_zero_does_not_panic_topk() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = vec![
        UnifiedDiffCase::new(
            "order_limit_zero_equiv",
            "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k ASC NULLS LAST LIMIT 0",
        ),
        UnifiedDiffCase::new(
            "order_limit_zero_offset",
            "SELECT k, v FROM t_right WHERE k IS NOT NULL AND TRUE ORDER BY k DESC NULLS FIRST LIMIT 0 OFFSET 1",
        ),
    ];
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
    let summary = format_three_way_report("reg_limit_zero", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
    Ok(())
}

#[test]
fn regression_utf8_to_date32_cast_stays_opaque() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = vec![
        UnifiedDiffCase::new(
            "date32_ne_literal",
            "SELECT k, b, s FROM t_mixed WHERE (dt <> DATE '1970-01-01')",
        ),
        UnifiedDiffCase::new(
            "date32_lt_literal",
            "SELECT k FROM t_mixed WHERE (dt < DATE '1970-01-01') AND TRUE",
        ),
    ];
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
    let summary = format_three_way_report("reg_date32_cast", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert_eq!(
        report.exec_opaque_skipped, 2,
        "Utf8 -> Date32 casts must stay opaqueOp rather than erroring in DataFusion.evalCast:\n{summary}"
    );
    assert!(report.failures.is_empty(), "{summary}");
    Ok(())
}

#[test]
fn regression_duplicate_group_by_preserves_column_count() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = vec![
        UnifiedDiffCase::new(
            "dup_group_by_single",
            "SELECT cor0.i32 FROM t_ints AS cor0 GROUP BY cor0.i32, cor0.i32",
        ),
        UnifiedDiffCase::new(
            "dup_group_by_distinct",
            "SELECT DISTINCT cor0.i32 FROM t_ints AS cor0 GROUP BY cor0.i32, cor0.i32",
        ),
        UnifiedDiffCase::new(
            "dup_group_by_aliased",
            "SELECT cor0.i32 AS c0 FROM t_ints cor0 GROUP BY cor0.i32, cor0.i32",
        ),
    ];
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
    let summary = format_three_way_report("reg_dup_group_by", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
    Ok(())
}

#[test]
fn regression_unsatisfiable_stacked_filter_does_not_cast_to_null() -> TestResult {
    let mut engine = df_api_with_fixture()?;
    let cases = vec![
        UnifiedDiffCase::new(
            "unsat_between_int64_cast",
            "SELECT id FROM t_floats WHERE (id BETWEEN 88 AND 72) AND id > 5 AND f32 < 48.40",
        ),
        UnifiedDiffCase::new(
            "unsat_bounds_float64_cast",
            "SELECT id FROM t_floats WHERE id < 66 AND ((id = 7)) AND ((id >= 72 AND id <= 34) AND ((f32 < 90.94))) AND f32 > 4.60",
        ),
        UnifiedDiffCase::new(
            "erroring_outer_filter_not_merged",
            "SELECT i32 FROM (SELECT i32 FROM t_ints WHERE i32 <> 0) sub WHERE 10 / i32 > 0",
        ),
    ];
    let report = run_three_way_suite(&mut engine, &cases, 60)?;
    let summary = format_three_way_report("reg_unsat_filter_cast", &report);
    assert_eq!(report.plan_skipped, 0, "{summary}");
    assert!(report.failures.is_empty(), "{summary}");
    Ok(())
}
