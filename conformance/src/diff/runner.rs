//! Engine-agnostic differential testing, optimizer bisection, per-rule falsification,
//! translation validation, `sqllogictest` replay, and TPC-H validation runners, generic over
//! [`SqlEngine`].
//!
//! Zero engine-specific dependencies live here so `DataFusionEngine` and future engines share a
//! single implementation.

use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;

use sqlparser::ast::{
    Delete, FromTable, ObjectName, ObjectNamePart, ObjectType, OrderByKind, Statement, TableFactor,
    TableObject, TableWithJoins, Truncate, Update,
};
use sqlparser::dialect::GenericDialect;
use sqlparser::parser::Parser;

use super::DiffCase;
use super::engine::{
    BisectResult, EngineOutcome, GuaranteeLevel, RewriteCheckOutcome, SqlEngine, SqlEngineError,
    SqlemmaEvalOutcome, ValidateOutcome,
};
use super::generator::{
    boundary_cases, generate_chaos_cases, generate_error_free_cases, generate_fuzz_cases,
    targeted_optimizer_bug_probes, tpch_smoke_queries,
};
use crate::frontend::parse_statement;
use crate::slt::config::list_file;
use crate::slt::suite::{Condition, RecordKind, SortMode, read_file};

/// One recorded failure from a 3-way oracle, per-rule falsification, SLT, or TPC-H run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThreeWayFailure {
    /// Case identifier.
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
    /// Cases that successfully planned in the engine.
    pub planned: usize,
    /// Cases skipped because SQL planning or schema mapping failed.
    pub plan_skipped: usize,
    /// Names and reasons for skipped plans.
    pub plan_skipped_cases: Vec<String>,
    /// Cases compared between live engine execution and Lean `sqlemma` `exec`.
    pub exec_checked: usize,
    /// Cases skipped by `exec` because they contained an opaque operator/plan.
    pub exec_opaque_skipped: usize,
    /// Cases where Lean `exec` raised a strict runtime error that the engine short-circuited.
    pub exec_strict_error_diffs: usize,
    /// Cases checked through `rewrite_and_query` at [`GuaranteeLevel::Equiv`].
    pub equiv_checked: usize,
    /// Cases rewritten by `rewrite_and_query` at [`GuaranteeLevel::Equiv`].
    pub equiv_rewritten: usize,
    /// Cases checked through `rewrite_and_query` at [`GuaranteeLevel::RefinesRemoveErr`].
    pub refines_checked: usize,
    /// Cases rewritten by `rewrite_and_query` at [`GuaranteeLevel::RefinesRemoveErr`].
    pub refines_rewritten: usize,
    /// Cases where `error_free == true` was verified against live execution.
    pub error_free_checked: usize,
    /// All failures encountered (must be empty for a passing run).
    pub failures: Vec<ThreeWayFailure>,
}

/// Classification of a discrepancy between unoptimized baseline and default engine execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptDiffKind {
    /// Both succeeded, but produced different row multisets (or ordered sequences).
    WrongResult,
    /// Baseline succeeded, default raised a runtime error.
    SpuriousError,
    /// Baseline raised a runtime error, default succeeded (informational).
    ErrorRemoved,
    /// Baseline or default panicked during planning or execution.
    Panic,
}

impl OptDiffKind {
    /// Short human-readable label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::WrongResult => "WrongResult",
            Self::SpuriousError => "SpuriousError",
            Self::ErrorRemoved => "ErrorRemoved",
            Self::Panic => "Panic",
        }
    }
}

/// One discrepancy detected by [`run_opt_diff_suite`], [`run_slt_suite`], or [`run_tpch_suite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptDiffFinding {
    /// Test case identifier.
    pub case_name: String,
    /// SQL query.
    pub sql: String,
    /// Discrepancy kind.
    pub kind: OptDiffKind,
    /// Summary of baseline execution outcome.
    pub baseline_outcome: String,
    /// Summary of default execution outcome.
    pub default_outcome: String,
    /// Automatic rule bisection result (populated when the engine supports bisection).
    pub bisection: Option<BisectResult>,
}

/// Summary counters and findings from [`run_opt_diff_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OptDiffReport {
    /// Total cases submitted.
    pub total: usize,
    /// Cases where baseline and default were compared.
    pub checked: usize,
    /// Cases skipped because both baseline and default errored.
    pub plan_skipped: usize,
    /// Cases where baseline and default agreed.
    pub matches: usize,
    /// Informational cases where baseline errored and default succeeded.
    pub error_removed: usize,
    /// Soundness/crash bug findings (`WrongResult`, `SpuriousError`, `Panic`).
    pub findings: Vec<OptDiffFinding>,
    /// Informational `ErrorRemoved` records (tracked separately from bugs).
    pub error_removed_cases: Vec<OptDiffFinding>,
}

/// Per-rule falsification counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RuleFalsifyStats {
    /// Total 1-step moves executed and checked for this `(rule, guarantee)`.
    pub checked: usize,
    /// Total soundness violations detected (must be 0).
    pub violations: usize,
}

/// Summary report from [`run_rule_falsify_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleFalsifyReport {
    /// Total input cases submitted.
    pub total_cases: usize,
    /// Cases that planned and lowered cleanly.
    pub planned: usize,
    /// Total sub-plan paths expanded across all cases.
    pub paths_expanded: usize,
    /// Total 1-step moves checked on the live engine.
    pub moves_checked: usize,
    /// Per `(rule_name, guarantee)` breakdown.
    pub per_rule: BTreeMap<(String, String), RuleFalsifyStats>,
    /// Soundness violations (must be empty).
    pub failures: Vec<ThreeWayFailure>,
}

/// Summary counters from [`run_validate_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ValidatorReport {
    /// Total cases submitted.
    pub total: usize,
    /// Cases that successfully planned and optimized in the engine.
    pub planned: usize,
    /// Cases skipped because SQL planning or optimization failed.
    pub plan_skipped: usize,
    /// Cases lowered and checked by `validate_builtin`.
    pub validated: usize,
    /// Cases skipped due to unsupported types or expressions.
    pub unsupported_skipped: usize,
    /// Cases certified `ValidateOutcome::Equal`.
    pub equal: usize,
    /// Cases returning `ValidateOutcome::Unknown`.
    pub unknown: usize,
    /// Unexpected errors (must be empty).
    pub errors: Vec<String>,
}

/// Summary report from [`run_slt_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SltReport {
    /// Number of `.test` files processed.
    pub files: usize,
    /// Total queries executed through `opt-diff` and/or `rewrite_and_query`.
    pub queries_checked: usize,
    /// Queries skipped (poisoned table, planning error, or per-file cap).
    pub queries_skipped: usize,
    /// Queries where `rewrite_and_query(Equiv)` rewrote the plan.
    pub sqlemma_rewritten: usize,
    /// Soundness failures from `rewrite_and_query(Equiv)`.
    pub sqlemma_failures: Vec<ThreeWayFailure>,
    /// Discrepancy findings from `opt-diff` (baseline vs default).
    pub opt_diff_findings: Vec<OptDiffFinding>,
    /// Informational `ErrorRemoved` count from `opt-diff`.
    pub opt_diff_error_removed: usize,
}

/// Outcome of one TPC-H query in [`run_tpch_suite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TpchQueryResult {
    /// Query name (`Q1`..`Q22`).
    pub name: String,
    /// Number of output rows produced by baseline execution.
    pub rows: usize,
    /// Number of rewrite steps applied by `rewrite_and_query(Equiv)`.
    pub trace_len: usize,
    /// Whether `opt-diff` (baseline vs default) matched cleanly.
    pub opt_diff_ok: bool,
}

/// Summary report from [`run_tpch_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TpchReport {
    /// Per-query results.
    pub queries: Vec<TpchQueryResult>,
    /// Soundness failures from `rewrite_and_query(Equiv)` or baseline failures.
    pub sqlemma_failures: Vec<ThreeWayFailure>,
    /// Full `opt-diff` report across the TPC-H queries (including `opt_diff.findings`).
    pub opt_diff: OptDiffReport,
}

fn apply_case_setup<E: SqlEngine>(engine: &mut E, case: &DiffCase) -> Result<(), SqlEngineError> {
    if !case.setup.is_empty() {
        engine.reset()?;
        for stmt in &case.setup {
            engine.apply_ddl(stmt)?;
        }
    }
    Ok(())
}

fn outcomes_match_rows(a: &EngineOutcome, b: &EngineOutcome, ordered: bool) -> bool {
    if ordered {
        a.rows_equal_ordered(b)
    } else {
        a.bags_equal(b)
    }
}

fn classify_opt_diff(
    baseline: &EngineOutcome,
    candidate: &EngineOutcome,
    ordered: bool,
) -> Option<OptDiffKind> {
    match (baseline, candidate) {
        (EngineOutcome::Panic(_), _) | (_, EngineOutcome::Panic(_)) => Some(OptDiffKind::Panic),
        (EngineOutcome::Rows { .. }, EngineOutcome::Rows { .. }) => {
            if outcomes_match_rows(baseline, candidate, ordered) {
                None
            } else {
                Some(OptDiffKind::WrongResult)
            }
        }
        (EngineOutcome::Rows { .. }, EngineOutcome::Error(_)) => Some(OptDiffKind::SpuriousError),
        (EngineOutcome::Error(_), EngineOutcome::Rows { .. }) => Some(OptDiffKind::ErrorRemoved),
        (EngineOutcome::Error(_), EngineOutcome::Error(_) | EngineOutcome::Unsupported(_))
        | (EngineOutcome::Rows { .. }, EngineOutcome::Unsupported(_))
        | (EngineOutcome::Unsupported(_), _) => None,
    }
}

/// Returns `true` when `candidate` exhibits a soundness or crash bug relative to `baseline`:
/// wrong result (bag or ordered), spurious error on a succeeding baseline, or panic.
#[cfg_attr(not(feature = "datafusion"), allow(dead_code))]
pub(crate) fn is_opt_diff_bug(
    baseline: &EngineOutcome,
    candidate: &EngineOutcome,
    ordered: bool,
) -> bool {
    matches!(
        classify_opt_diff(baseline, candidate, ordered),
        Some(OptDiffKind::WrongResult | OptDiffKind::SpuriousError | OptDiffKind::Panic)
    )
}

fn compare_rewrite_outcome(
    baseline: &EngineOutcome,
    rewritten: &EngineOutcome,
    guarantee: GuaranteeLevel,
    ordered: bool,
    label: &str,
    rebuilt_plan_debug: Option<&str>,
) -> Option<String> {
    match (baseline, rewritten) {
        (EngineOutcome::Panic(p), _) => Some(format!("baseline panicked: {p}")),
        (_, EngineOutcome::Panic(msg)) => Some(format!("{label}-rewritten plan panicked: {msg}")),
        (EngineOutcome::Rows { .. }, EngineOutcome::Rows { .. }) => {
            if outcomes_match_rows(baseline, rewritten, ordered) {
                None
            } else {
                Some(format!(
                    "bag mismatch after {label} rewrite:\n  base: {:?}\n  opt:  {:?}",
                    baseline.canonical_bag(),
                    rewritten.canonical_bag()
                ))
            }
        }
        (EngineOutcome::Rows { rows, .. }, EngineOutcome::Error(err)) => {
            let plan_note = rebuilt_plan_debug.map_or_default(|p| format!("\n  rebuilt:\n{p}"));
            Some(format!(
                "base succeeded ({} rows), but {label}-rewritten plan errored: {err}{plan_note}",
                rows.len()
            ))
        }
        (EngineOutcome::Error(err), EngineOutcome::Rows { rows, .. })
            if matches!(guarantee, GuaranteeLevel::Equiv | GuaranteeLevel::Refines) =>
        {
            Some(format!(
                "base errored ({err}), but {}-rewritten plan succeeded ({} rows)",
                guarantee.as_str(),
                rows.len()
            ))
        }
        (EngineOutcome::Error(_), EngineOutcome::Error(_) | EngineOutcome::Rows { .. })
        | (EngineOutcome::Rows { .. } | EngineOutcome::Error(_), EngineOutcome::Unsupported(_))
        | (EngineOutcome::Unsupported(_), _) => None,
    }
}

fn check_rewrite_level<E: SqlEngine>(
    engine: &mut E,
    case: &DiffCase,
    baseline: &EngineOutcome,
    guarantee: GuaranteeLevel,
    fuel: u64,
    report: &mut ThreeWayReport,
) {
    let level_name = guarantee.as_str();
    let res = match engine.rewrite_and_query(&case.query, guarantee, fuel) {
        Ok(r) => r,
        Err(SqlEngineError::UnsupportedOperation(_)) => return,
        Err(err) => {
            report.failures.push(ThreeWayFailure {
                case_name: case.name.clone(),
                sql: case.query.clone(),
                check: format!("{level_name}(optimize)"),
                detail: format!("rewrite_and_query failed: {err}"),
            });
            return;
        }
    };

    let RewriteCheckOutcome::Checked {
        outcome,
        rewritten,
        trace_len: _,
        error_free,
        has_opaque,
        rebuilt_plan_debug,
    } = res
    else {
        return;
    };

    match guarantee {
        GuaranteeLevel::Equiv => {
            report.equiv_checked += 1;
            report.equiv_rewritten += usize::from(rewritten);
        }
        GuaranteeLevel::Refines | GuaranteeLevel::RefinesRemoveErr => {
            report.refines_checked += 1;
            report.refines_rewritten += usize::from(rewritten);
        }
    }

    if error_free && !has_opaque {
        report.error_free_checked += 1;
        if let EngineOutcome::Error(err) | EngineOutcome::Panic(err) = &outcome {
            report.failures.push(ThreeWayFailure {
                case_name: case.name.clone(),
                sql: case.query.clone(),
                check: format!("errorFree({level_name})"),
                detail: format!(
                    "normalize({level_name}) reported error_free=true, but {} failed: {err}",
                    engine.name()
                ),
            });
        }
    }

    if let Some(detail) = compare_rewrite_outcome(
        baseline,
        &outcome,
        guarantee,
        case.ordered,
        level_name,
        rebuilt_plan_debug.as_deref(),
    ) {
        report.failures.push(ThreeWayFailure {
            case_name: case.name.clone(),
            sql: case.query.clone(),
            check: level_name.to_owned(),
            detail,
        });
    }
}

/// Run the 3-way differential oracle over `cases` on `engine`:
///
/// 1. **Semantics:** Live engine baseline execution vs Lean `sqlemma` `exec` (allowing expected
///    `SPEC.md §6.3` strict-vs-short-circuiting error diffs via
///    [`SqlEngine::is_expected_strict_error_diff`]).
/// 2. **Rewrite soundness:** Live engine baseline execution vs [`SqlEngine::rewrite_and_query`]
///    at both [`GuaranteeLevel::Equiv`] and [`GuaranteeLevel::RefinesRemoveErr`].
/// 3. **`errorFree` soundness:** Whenever `exec` or `normalize` reports `error_free == true` on
///    an opaque-free plan, live execution must not raise a runtime error.
#[allow(clippy::too_many_lines)]
pub fn run_three_way_suite<E: SqlEngine>(
    engine: &mut E,
    cases: &[DiffCase],
    fuel: u64,
) -> Result<ThreeWayReport, SqlEngineError> {
    let features = engine.features();
    if !features.supports_sqlemma_exec() && !features.supports_rewrite() {
        return Err(SqlEngineError::UnsupportedOperation(format!(
            "{} supports neither sqlemma exec nor rewrite-and-query for 3-way differential testing",
            engine.name()
        )));
    }
    let mut report = ThreeWayReport {
        total: cases.len(),
        ..ThreeWayReport::default()
    };

    for case in cases {
        apply_case_setup(engine, case)?;

        // Check 1: Lean sqlemma `exec` (also tells us whether SQL planning/schema succeeded).
        let exec_eval = match engine.eval_sqlemma_exec(&case.query) {
            Ok(outcome) => Some(outcome),
            Err(SqlEngineError::UnsupportedOperation(_)) => None,
            Err(err) => return Err(err),
        };

        if let Some(SqlemmaEvalOutcome::PlanError(ref msg)) = exec_eval {
            report.plan_skipped += 1;
            report
                .plan_skipped_cases
                .push(format!("{} ({msg})", case.name));
            continue;
        }
        report.planned += 1;

        let baseline = if features.supports_unoptimized() {
            engine.query_unoptimized(&case.query)?
        } else {
            engine.query(&case.query)?
        };

        if let Some(eval_res) = exec_eval {
            match eval_res {
                SqlemmaEvalOutcome::OpaqueSkipped => {
                    report.exec_opaque_skipped += 1;
                }
                SqlemmaEvalOutcome::Ok {
                    outcome: lean_out,
                    error_free,
                    has_opaque,
                } => {
                    report.exec_checked += 1;
                    if error_free && !has_opaque {
                        report.error_free_checked += 1;
                        if let EngineOutcome::Error(err) | EngineOutcome::Panic(err) = &baseline {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.query.clone(),
                                check: "errorFree(exec)".to_owned(),
                                detail: format!(
                                    "Lean reported error_free=true, but {} errored: {err}",
                                    engine.name()
                                ),
                            });
                        }
                    }
                    match &baseline {
                        EngineOutcome::Rows { .. } => {
                            if !outcomes_match_rows(&baseline, &lean_out, case.ordered) {
                                report.failures.push(ThreeWayFailure {
                                    case_name: case.name.clone(),
                                    sql: case.query.clone(),
                                    check: "exec".to_owned(),
                                    detail: format!(
                                        "bag mismatch:\n  {}: {:?}\n  lean: {:?}",
                                        engine.name(),
                                        baseline.canonical_bag(),
                                        lean_out.canonical_bag()
                                    ),
                                });
                            }
                        }
                        EngineOutcome::Error(err) | EngineOutcome::Panic(err) => {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.query.clone(),
                                check: "exec".to_owned(),
                                detail: format!(
                                    "Lean exec returned {} rows, but {} errored: {err}",
                                    lean_out.row_count().unwrap_or(0),
                                    engine.name()
                                ),
                            });
                        }
                        EngineOutcome::Unsupported(_) => {}
                    }
                }
                SqlemmaEvalOutcome::RuntimeError {
                    error_free,
                    has_opaque,
                } => {
                    report.exec_checked += 1;
                    if error_free && !has_opaque {
                        report.failures.push(ThreeWayFailure {
                            case_name: case.name.clone(),
                            sql: case.query.clone(),
                            check: "errorFree(exec)".to_owned(),
                            detail: "Lean exec returned RuntimeError with error_free=true"
                                .to_owned(),
                        });
                    }
                    match &baseline {
                        EngineOutcome::Rows { rows, .. } => {
                            if engine.is_expected_strict_error_diff(&case.query)? {
                                report.exec_strict_error_diffs += 1;
                            } else {
                                report.failures.push(ThreeWayFailure {
                                    case_name: case.name.clone(),
                                    sql: case.query.clone(),
                                    check: "exec".to_owned(),
                                    detail: format!(
                                        "Lean exec returned RuntimeError, but {} succeeded with {} rows",
                                        engine.name(),
                                        rows.len()
                                    ),
                                });
                            }
                        }
                        EngineOutcome::Panic(msg) => {
                            report.failures.push(ThreeWayFailure {
                                case_name: case.name.clone(),
                                sql: case.query.clone(),
                                check: "exec".to_owned(),
                                detail: format!(
                                    "Lean exec returned RuntimeError, but {} panicked: {msg}",
                                    engine.name()
                                ),
                            });
                        }
                        EngineOutcome::Error(_) | EngineOutcome::Unsupported(_) => {}
                    }
                }
                SqlemmaEvalOutcome::OutOfFuel => {
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.query.clone(),
                        check: "exec".to_owned(),
                        detail: "Lean exec returned OutOfFuel".to_owned(),
                    });
                }
                SqlemmaEvalOutcome::PlanError(_) | SqlemmaEvalOutcome::Unsupported(_) => {}
            }
        }

        // Check 2a: Verified rewrite at GuaranteeLevel::Equiv
        check_rewrite_level(
            engine,
            case,
            &baseline,
            GuaranteeLevel::Equiv,
            fuel,
            &mut report,
        );
        // Check 2b: Verified rewrite at GuaranteeLevel::RefinesRemoveErr
        check_rewrite_level(
            engine,
            case,
            &baseline,
            GuaranteeLevel::RefinesRemoveErr,
            fuel,
            &mut report,
        );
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

/// Run `opt-diff` (unoptimized baseline vs default engine execution) over `cases`,
/// classifying `WrongResult`, `SpuriousError`, `ErrorRemoved`, and `Panic`, and automatically
/// running [`SqlEngine::bisect_rules`] on bug findings when supported.
pub fn run_opt_diff_suite<E: SqlEngine>(
    engine: &mut E,
    cases: &[DiffCase],
) -> Result<OptDiffReport, SqlEngineError> {
    let features = engine.features();
    if !features.supports_unoptimized() {
        return Err(SqlEngineError::UnsupportedOperation(format!(
            "{} does not support unoptimized baseline execution for opt-diff",
            engine.name()
        )));
    }

    let mut report = OptDiffReport {
        total: cases.len(),
        ..OptDiffReport::default()
    };

    for case in cases {
        apply_case_setup(engine, case)?;
        let base_res = engine.query_unoptimized(&case.query)?;
        let def_res = engine.query(&case.query)?;

        if matches!(
            (&base_res, &def_res),
            (EngineOutcome::Error(_), EngineOutcome::Error(_))
        ) {
            report.plan_skipped += 1;
            continue;
        }

        report.checked += 1;
        match classify_opt_diff(&base_res, &def_res, case.ordered) {
            None => {
                report.matches += 1;
            }
            Some(OptDiffKind::ErrorRemoved) => {
                report.error_removed += 1;
                report.error_removed_cases.push(OptDiffFinding {
                    case_name: case.name.clone(),
                    sql: case.query.clone(),
                    kind: OptDiffKind::ErrorRemoved,
                    baseline_outcome: base_res.short_summary(),
                    default_outcome: def_res.short_summary(),
                    bisection: None,
                });
            }
            Some(kind) => {
                let bisection =
                    if features.supports_bisect() && !matches!(base_res, EngineOutcome::Panic(_)) {
                        Some(engine.bisect_rules(&case.query, &base_res, case.ordered)?)
                    } else {
                        None
                    };
                report.findings.push(OptDiffFinding {
                    case_name: case.name.clone(),
                    sql: case.query.clone(),
                    kind,
                    baseline_outcome: base_res.short_summary(),
                    default_outcome: def_res.short_summary(),
                    bisection,
                });
            }
        }
    }

    Ok(report)
}

/// Format an [`OptDiffReport`] as a concise human-readable summary.
pub fn format_opt_diff_report(label: &str, report: &OptDiffReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] total={} checked={} skipped={} matches={} error_removed={} findings={}",
        report.total,
        report.checked,
        report.plan_skipped,
        report.matches,
        report.error_removed,
        report.findings.len()
    );
    for f in &report.findings {
        let bisect = f
            .bisection
            .as_ref()
            .map_or_else(|| "none".to_owned(), |b| b.detail.clone());
        let _ = writeln!(
            out,
            "  FINDING [{}] {} | base={} | def={} | {} | sql: {}",
            f.kind.as_str(),
            f.case_name,
            f.baseline_outcome,
            f.default_outcome,
            bisect,
            f.sql
        );
    }
    out
}

/// Run per-rule 1-step falsification (`expand`) over `cases` against live execution on `engine`.
pub fn run_rule_falsify_suite<E: SqlEngine>(
    engine: &mut E,
    cases: &[DiffCase],
) -> Result<RuleFalsifyReport, SqlEngineError> {
    let mut report = RuleFalsifyReport {
        total_cases: cases.len(),
        ..RuleFalsifyReport::default()
    };

    for case in cases {
        apply_case_setup(engine, case)?;
        let res = engine.falsify_rules(&case.query)?;
        if !res.planned {
            continue;
        }
        report.planned += 1;
        report.paths_expanded += res.paths_expanded;

        for mv in res.moves {
            let guar_label = mv.guarantee.as_str();
            let key = (mv.rule.clone(), guar_label.to_owned());
            let entry = report.per_rule.entry(key).or_default();
            entry.checked += 1;
            report.moves_checked += 1;

            if let Some(err) = mv.reconstruct_error {
                entry.violations += 1;
                report.failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.query.clone(),
                    check: format!("falsify({}, reconstruct)", mv.rule),
                    detail: format!("reconstruct_plan failed: {err}"),
                });
                continue;
            }

            let violation = compare_rewrite_outcome(
                &res.original,
                &mv.outcome,
                mv.guarantee,
                case.ordered,
                &format!("{} ({guar_label})", mv.rule),
                None,
            );

            if let Some(detail) = violation {
                entry.violations += 1;
                report.failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.query.clone(),
                    check: format!("falsify({}, {guar_label})", mv.rule),
                    detail,
                });
            }
        }
    }

    Ok(report)
}

/// Format a [`RuleFalsifyReport`] as a concise human-readable summary.
pub fn format_rule_falsify_report(label: &str, report: &RuleFalsifyReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] cases={} planned={} paths_expanded={} moves_checked={} distinct_rules={} failures={}",
        report.total_cases,
        report.planned,
        report.paths_expanded,
        report.moves_checked,
        report.per_rule.len(),
        report.failures.len()
    );
    for ((rule, guar), stats) in &report.per_rule {
        if stats.violations > 0 {
            let _ = writeln!(
                out,
                "  RULE {rule} ({guar}): checked={} violations={}",
                stats.checked, stats.violations
            );
        }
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

/// Validate `(unoptimized, engine_optimized)` equivalence over `cases` using
/// [`SqlEngine::validate_builtin`].
pub fn run_validate_suite<E: SqlEngine>(
    engine: &mut E,
    cases: &[DiffCase],
    fuel: u64,
) -> Result<ValidatorReport, SqlEngineError> {
    let mut report = ValidatorReport {
        total: cases.len(),
        ..ValidatorReport::default()
    };

    for case in cases {
        apply_case_setup(engine, case)?;
        match engine.validate_builtin(&case.query, fuel) {
            Ok(ValidateOutcome::Equal { .. }) => {
                report.planned += 1;
                report.validated += 1;
                report.equal += 1;
            }
            Ok(ValidateOutcome::Unknown { .. }) => {
                report.planned += 1;
                report.validated += 1;
                report.unknown += 1;
            }
            Ok(ValidateOutcome::PlanError(_)) => {
                report.plan_skipped += 1;
            }
            Ok(ValidateOutcome::Unsupported(_)) => {
                report.planned += 1;
                report.unsupported_skipped += 1;
            }
            Err(SqlEngineError::UnsupportedOperation(_)) => {
                return Err(SqlEngineError::UnsupportedOperation(format!(
                    "{} does not support built-in optimizer translation validation",
                    engine.name()
                )));
            }
            Err(err) => {
                report.errors.push(format!("{}: {err}", case.name));
            }
        }
    }

    Ok(report)
}

/// Format a [`ValidatorReport`] as a concise human-readable summary.
pub fn format_validator_report(label: &str, report: &ValidatorReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] total={} planned={} plan_skipped={} validated={} unsupported_skipped={} equal={} unknown={} errors={}",
        report.total,
        report.planned,
        report.plan_skipped,
        report.validated,
        report.unsupported_skipped,
        report.equal,
        report.unknown,
        report.errors.len()
    );
    for e in &report.errors {
        let _ = writeln!(out, "  ERROR {e}");
    }
    out
}

fn slt_applies_to_engine(conditions: &[Condition], engine_tag: &str) -> bool {
    conditions.iter().all(|c| {
        let matches = c.engine.eq_ignore_ascii_case(engine_tag);
        if c.only { matches } else { !matches }
    })
}

fn extract_target_ident(tokens: &[&str], pos: usize) -> Option<String> {
    let tok = tokens.get(pos)?;
    let before_paren = tok.split('(').next().unwrap_or(tok);
    let cleaned = before_paren
        .trim_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .to_ascii_lowercase();
    if cleaned.is_empty() {
        None
    } else {
        Some(cleaned)
    }
}

fn skip_if_exists(tokens: &[&str], mut pos: usize) -> usize {
    if tokens
        .get(pos)
        .is_some_and(|t| t.eq_ignore_ascii_case("IF"))
    {
        pos += 1;
        if tokens
            .get(pos)
            .is_some_and(|t| t.eq_ignore_ascii_case("NOT"))
        {
            pos += 1;
        }
        if tokens
            .get(pos)
            .is_some_and(|t| t.eq_ignore_ascii_case("EXISTS"))
        {
            pos += 1;
        }
    }
    pos
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SltStmtAction {
    /// Apply DDL/DML to the engine; on failure, poison the target table(s) (if identified).
    ApplyDdl(Vec<String>),
    /// Safe no-op (e.g., `CREATE INDEX` / `DROP INDEX`).
    Skip,
    /// Unmodeled mutating/DDL statement; poison the target table(s) (if identified).
    Poison(Vec<String>),
}

fn object_name_ident(name: &ObjectName) -> Option<String> {
    name.0.last().and_then(|part| match part {
        ObjectNamePart::Identifier(ident) => Some(ident.value.to_ascii_lowercase()),
        ObjectNamePart::Function(_) => None,
    })
}

fn table_object_ident(table: &TableObject) -> Option<String> {
    match table {
        TableObject::TableName(name) => object_name_ident(name),
        TableObject::TableFunction(_) | TableObject::TableQuery(_) => None,
    }
}

fn table_factor_ident(factor: &TableFactor) -> Option<String> {
    match factor {
        TableFactor::Table { name, .. } => object_name_ident(name),
        TableFactor::Derived { .. }
        | TableFactor::TableFunction { .. }
        | TableFactor::Function { .. }
        | TableFactor::UNNEST { .. }
        | TableFactor::JsonTable { .. }
        | TableFactor::OpenJsonTable { .. }
        | TableFactor::NestedJoin { .. }
        | TableFactor::Pivot { .. }
        | TableFactor::Unpivot { .. }
        | TableFactor::UnpivotExpr { .. }
        | TableFactor::MatchRecognize { .. }
        | TableFactor::XmlTable { .. }
        | TableFactor::SemanticView { .. } => None,
    }
}

fn table_with_joins_ident(twj: &TableWithJoins) -> Option<String> {
    table_factor_ident(&twj.relation)
}

fn delete_target_idents(from: &FromTable) -> Vec<String> {
    let tables = match from {
        FromTable::WithFromKeyword(t) | FromTable::WithoutKeyword(t) => t,
    };
    tables.iter().filter_map(table_with_joins_ident).collect()
}

fn parse_single_statement_any_dialect(sql: &str) -> Option<Statement> {
    if let Ok(stmt) = parse_statement(sql) {
        return Some(stmt);
    }
    let mut stmts = Parser::parse_sql(&GenericDialect {}, sql).ok()?;
    if stmts.len() == 1 { stmts.pop() } else { None }
}

/// Strip leading whitespace and SQL comments (`-- ...` and `/* ... */`) for token fallback.
fn strip_leading_sql_comments(mut sql: &str) -> &str {
    loop {
        sql = sql.trim_start();
        if let Some(rest) = sql.strip_prefix("--") {
            sql = rest.find('\n').map_or("", |i| &rest[i + 1..]);
        } else if let Some(rest) = sql.strip_prefix("/*") {
            sql = rest.find("*/").map_or("", |i| &rest[i + 2..]);
        } else {
            return sql;
        }
    }
}

fn classify_slt_statement_fallback(sql: &str) -> SltStmtAction {
    let stripped = strip_leading_sql_comments(sql);
    let tokens: Vec<&str> = stripped.split_whitespace().collect();
    let kw0 = tokens.first().map_or_default(|s| s.to_ascii_uppercase());
    let kw1 = tokens.get(1).map_or_default(|s| s.to_ascii_uppercase());

    match kw0.as_str() {
        "CREATE" => {
            let mut pos = 1;
            if tokens
                .get(pos)
                .is_some_and(|t| t.eq_ignore_ascii_case("OR"))
                && tokens
                    .get(pos + 1)
                    .is_some_and(|t| t.eq_ignore_ascii_case("REPLACE"))
            {
                pos += 2;
            }
            if tokens.get(pos).is_some_and(|t| {
                t.eq_ignore_ascii_case("TEMP") || t.eq_ignore_ascii_case("TEMPORARY")
            }) {
                pos += 1;
            }
            let obj = tokens.get(pos).map_or_default(|s| s.to_ascii_uppercase());
            match obj.as_str() {
                "TABLE" => {
                    let target_pos = skip_if_exists(&tokens, pos + 1);
                    SltStmtAction::ApplyDdl(
                        extract_target_ident(&tokens, target_pos)
                            .into_iter()
                            .collect(),
                    )
                }
                "INDEX" | "UNIQUE" => SltStmtAction::Skip,
                _ => {
                    let target_pos = skip_if_exists(&tokens, pos + 1);
                    SltStmtAction::Poison(
                        extract_target_ident(&tokens, target_pos)
                            .into_iter()
                            .collect(),
                    )
                }
            }
        }
        "DROP" => match kw1.as_str() {
            "TABLE" => {
                let target_pos = skip_if_exists(&tokens, 2);
                SltStmtAction::ApplyDdl(
                    extract_target_ident(&tokens, target_pos)
                        .into_iter()
                        .collect(),
                )
            }
            "INDEX" => SltStmtAction::Skip,
            _ => {
                let target_pos = skip_if_exists(&tokens, 2);
                SltStmtAction::Poison(
                    extract_target_ident(&tokens, target_pos)
                        .into_iter()
                        .collect(),
                )
            }
        },
        "INSERT" => {
            let target_pos = tokens
                .iter()
                .enumerate()
                .skip(1)
                .find(|(_, t)| t.eq_ignore_ascii_case("INTO"))
                .map_or(2, |(idx, _)| idx + 1);
            SltStmtAction::ApplyDdl(
                extract_target_ident(&tokens, target_pos)
                    .into_iter()
                    .collect(),
            )
        }
        "UPDATE" => SltStmtAction::Poison(extract_target_ident(&tokens, 1).into_iter().collect()),
        "DELETE" => {
            let pos = if kw1 == "FROM" { 2 } else { 1 };
            SltStmtAction::Poison(extract_target_ident(&tokens, pos).into_iter().collect())
        }
        _ => SltStmtAction::Poison(extract_target_ident(&tokens, 2).into_iter().collect()),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive match over sqlparser::ast::Statement"
)]
fn classify_slt_statement(sql: &str) -> SltStmtAction {
    let Some(stmt) = parse_single_statement_any_dialect(sql) else {
        return classify_slt_statement_fallback(sql);
    };
    match stmt {
        Statement::CreateTable(ct) => {
            SltStmtAction::ApplyDdl(object_name_ident(&ct.name).into_iter().collect())
        }
        Statement::CreateIndex(_)
        | Statement::Drop {
            object_type: ObjectType::Index,
            ..
        } => SltStmtAction::Skip,
        Statement::Drop {
            object_type: ObjectType::Table,
            names,
            ..
        } => SltStmtAction::ApplyDdl(names.iter().filter_map(object_name_ident).collect()),
        Statement::Drop { names, .. } => {
            SltStmtAction::Poison(names.iter().filter_map(object_name_ident).collect())
        }
        Statement::Insert(ins) => {
            SltStmtAction::ApplyDdl(table_object_ident(&ins.table).into_iter().collect())
        }
        Statement::Update(Update { table, .. }) => {
            SltStmtAction::Poison(table_with_joins_ident(&table).into_iter().collect())
        }
        Statement::Delete(Delete { from, .. }) => {
            SltStmtAction::Poison(delete_target_idents(&from))
        }
        Statement::CreateView(cv) => {
            SltStmtAction::Poison(object_name_ident(&cv.name).into_iter().collect())
        }
        Statement::AlterTable(alter) => {
            SltStmtAction::Poison(object_name_ident(&alter.name).into_iter().collect())
        }
        Statement::Truncate(Truncate { table_names, .. }) => SltStmtAction::Poison(
            table_names
                .iter()
                .filter_map(|t| object_name_ident(&t.name))
                .collect(),
        ),
        Statement::Merge(merge) => {
            SltStmtAction::Poison(table_factor_ident(&merge.table).into_iter().collect())
        }
        Statement::Analyze(_)
        | Statement::Set(_)
        | Statement::Msck(_)
        | Statement::Query(_)
        | Statement::Install { .. }
        | Statement::Load { .. }
        | Statement::Directory { .. }
        | Statement::Case(_)
        | Statement::If(_)
        | Statement::While(_)
        | Statement::Raise(_)
        | Statement::Call(_)
        | Statement::Copy { .. }
        | Statement::CopyIntoSnowflake { .. }
        | Statement::Open(_)
        | Statement::Close { .. }
        | Statement::CreateVirtualTable { .. }
        | Statement::CreateRole(_)
        | Statement::CreateSecret { .. }
        | Statement::CreateServer(_)
        | Statement::CreateForeignTable(_)
        | Statement::CreateForeignDataWrapper(_)
        | Statement::CreateUserMapping(_)
        | Statement::CreatePolicy(_)
        | Statement::CreateRule(_)
        | Statement::CreateConnector(_)
        | Statement::CreateOperator(_)
        | Statement::CreateOperatorFamily(_)
        | Statement::CreateOperatorClass(_)
        | Statement::CreateTextSearch(_)
        | Statement::CreateAggregate(_)
        | Statement::AlterSchema(_)
        | Statement::AlterIndex { .. }
        | Statement::AlterView(_)
        | Statement::AlterFunction(_)
        | Statement::AlterType(_)
        | Statement::AlterCollation(_)
        | Statement::AlterOperator(_)
        | Statement::AlterOperatorFamily(_)
        | Statement::AlterOperatorClass(_)
        | Statement::AlterTextSearch(_)
        | Statement::AlterRole { .. }
        | Statement::AlterPolicy(_)
        | Statement::AlterTrigger(_)
        | Statement::AlterConnector { .. }
        | Statement::AlterSession { .. }
        | Statement::AttachDatabase { .. }
        | Statement::AttachDuckDBDatabase { .. }
        | Statement::DetachDuckDBDatabase { .. }
        | Statement::DropFunction(_)
        | Statement::DropDomain(_)
        | Statement::DropProcedure { .. }
        | Statement::DropSecret { .. }
        | Statement::DropPolicy(_)
        | Statement::DropRule(_)
        | Statement::DropConnector { .. }
        | Statement::Declare { .. }
        | Statement::CreateExtension(_)
        | Statement::CreateCollation(_)
        | Statement::DropExtension(_)
        | Statement::DropOperator(_)
        | Statement::DropOperatorFamily(_)
        | Statement::DropOperatorClass(_)
        | Statement::Fetch { .. }
        | Statement::Flush { .. }
        | Statement::Discard { .. }
        | Statement::ShowFunctions { .. }
        | Statement::ShowVariable { .. }
        | Statement::ShowStatus { .. }
        | Statement::ShowVariables { .. }
        | Statement::ShowCreate { .. }
        | Statement::ShowColumns { .. }
        | Statement::ShowCatalogs { .. }
        | Statement::ShowDatabases { .. }
        | Statement::ShowProcessList { .. }
        | Statement::ShowSchemas { .. }
        | Statement::ShowCharset(_)
        | Statement::ShowObjects(_)
        | Statement::ShowTables { .. }
        | Statement::ShowViews { .. }
        | Statement::ShowCollation { .. }
        | Statement::Use(_)
        | Statement::StartTransaction { .. }
        | Statement::Comment { .. }
        | Statement::Commit { .. }
        | Statement::Rollback { .. }
        | Statement::CreateSchema { .. }
        | Statement::CreateDatabase { .. }
        | Statement::CreateFunction(_)
        | Statement::CreateTrigger(_)
        | Statement::DropTrigger(_)
        | Statement::CreateProcedure { .. }
        | Statement::CreateMacro { .. }
        | Statement::CreateStage { .. }
        | Statement::CreateFileFormat { .. }
        | Statement::CreateWarehouse(_)
        | Statement::Assert { .. }
        | Statement::Grant(_)
        | Statement::GrantRole(_)
        | Statement::Deny(_)
        | Statement::Revoke(_)
        | Statement::RevokeRole(_)
        | Statement::AlterDefaultPrivileges(_)
        | Statement::Deallocate { .. }
        | Statement::Execute { .. }
        | Statement::Prepare { .. }
        | Statement::Kill { .. }
        | Statement::ExplainTable { .. }
        | Statement::Explain { .. }
        | Statement::Savepoint { .. }
        | Statement::ReleaseSavepoint { .. }
        | Statement::Cache { .. }
        | Statement::UNCache { .. }
        | Statement::CreateSequence { .. }
        | Statement::CreateDomain(_)
        | Statement::CreateType { .. }
        | Statement::Pragma { .. }
        | Statement::Lock(_)
        | Statement::LockTables { .. }
        | Statement::UnlockTables
        | Statement::Unload { .. }
        | Statement::OptimizeTable { .. }
        | Statement::LISTEN { .. }
        | Statement::UNLISTEN { .. }
        | Statement::NOTIFY { .. }
        | Statement::LoadData { .. }
        | Statement::RenameTable(_)
        | Statement::List(_)
        | Statement::Put { .. }
        | Statement::Remove(_)
        | Statement::RaisError { .. }
        | Statement::Throw(_)
        | Statement::Print(_)
        | Statement::WaitFor(_)
        | Statement::Return(_)
        | Statement::ExportData(_)
        | Statement::CreateUser(_)
        | Statement::AlterUser(_)
        | Statement::Vacuum(_)
        | Statement::Reset(_)
        | Statement::RefreshMaterializedView(_) => SltStmtAction::Poison(Vec::new()),
    }
}

/// Whether `sql` is a `SELECT`/set-op query carrying a top-level `ORDER BY` clause.
///
/// Subquery `ORDER BY` clauses do not establish outer result order in SQL, so only the root
/// `Query.order_by` counts.
fn sql_has_top_level_order_by(sql: &str) -> bool {
    match parse_single_statement_any_dialect(sql) {
        Some(Statement::Query(q)) => q.order_by.as_ref().is_some_and(|ob| match &ob.kind {
            OrderByKind::Expressions(exprs) => !exprs.is_empty(),
            OrderByKind::All(_) => true,
        }),
        Some(_) => false,
        None => sql.to_ascii_uppercase().contains("ORDER BY"),
    }
}

fn query_mentions_any(sql: &str, poisoned: &HashSet<String>) -> bool {
    if poisoned.is_empty() {
        return false;
    }
    let lower = sql.to_ascii_lowercase();
    lower
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|word| poisoned.contains(word))
}

/// Replay `sqllogictest` (`.test`) files under `suite_root` on `engine`, reusing
/// [`crate::slt::suite::read_file`] (no duplicate parser).
///
/// Filters records by `engine.capabilities().slt_engine_tag`, applies DDL/DML via
/// [`SqlEngine::apply_ddl`], skips/poisons unsupported DDL (`UPDATE`, `DELETE`, `CREATE VIEW`,
/// failed `CREATE TABLE`/`INSERT`), and runs `opt-diff` (when supported) plus
/// `rewrite_and_query(Equiv)` on each query.
#[allow(clippy::too_many_lines)]
pub fn run_slt_suite<E: SqlEngine>(
    engine: &mut E,
    suite_root: &Path,
    files: &[String],
    max_per_file: Option<usize>,
    fuel: u64,
) -> Result<SltReport, SqlEngineError> {
    let features = engine.features();
    if !features.supports_unoptimized() && !features.supports_rewrite() {
        return Err(SqlEngineError::UnsupportedOperation(format!(
            "{} supports neither unoptimized baseline execution nor rewrite-and-query for sqllogictest replay",
            engine.name()
        )));
    }
    let caps = engine.capabilities();
    let tag = if caps.slt_engine_tag.is_empty() {
        "postgresql"
    } else {
        caps.slt_engine_tag
    };
    let mut report = SltReport::default();

    for rel_path in files {
        let full_path = suite_root.join(rel_path);
        let records = read_file(&full_path).map_err(|e| {
            SqlEngineError::Engine(format!("failed to read {}: {e}", full_path.display()))
        })?;
        report.files += 1;
        engine.reset()?;

        let mut poisoned: HashSet<String> = HashSet::new();
        let mut file_checked = 0_usize;

        for rec in records {
            if !slt_applies_to_engine(&rec.conditions, tag) {
                continue;
            }
            match rec.kind {
                RecordKind::Halt => break,
                RecordKind::HashThreshold(_)
                | RecordKind::Statement {
                    sql: _,
                    expect_ok: false,
                } => {}
                RecordKind::Statement {
                    sql,
                    expect_ok: true,
                } => match classify_slt_statement(&sql) {
                    SltStmtAction::ApplyDdl(targets) => {
                        if engine.apply_ddl(&sql).is_err() {
                            poisoned.extend(targets);
                        }
                    }
                    SltStmtAction::Skip => {}
                    SltStmtAction::Poison(targets) => {
                        poisoned.extend(targets);
                    }
                },
                RecordKind::Query(q) => {
                    if let Some(cap) = max_per_file
                        && file_checked >= cap
                    {
                        report.queries_skipped += 1;
                        continue;
                    }
                    if query_mentions_any(&q.sql, &poisoned) {
                        report.queries_skipped += 1;
                        continue;
                    }

                    let base_res = if features.supports_unoptimized() {
                        engine.query_unoptimized(&q.sql)?
                    } else {
                        engine.query(&q.sql)?
                    };
                    let def_res = if features.supports_unoptimized() {
                        engine.query(&q.sql)?
                    } else {
                        base_res.clone()
                    };

                    if matches!(
                        (&base_res, &def_res),
                        (EngineOutcome::Error(_), EngineOutcome::Error(_))
                    ) {
                        report.queries_skipped += 1;
                        continue;
                    }

                    let case_name = format!("{rel_path}:{}", rec.line);
                    file_checked += 1;
                    report.queries_checked += 1;

                    let ordered =
                        matches!(q.sort, SortMode::NoSort) && sql_has_top_level_order_by(&q.sql);

                    // Check 1: opt-diff (when engine supports unoptimized baseline)
                    if features.supports_unoptimized() {
                        match classify_opt_diff(&base_res, &def_res, ordered) {
                            None => {}
                            Some(OptDiffKind::ErrorRemoved) => {
                                report.opt_diff_error_removed += 1;
                            }
                            Some(kind) => {
                                let bisection = if features.supports_bisect()
                                    && !matches!(base_res, EngineOutcome::Panic(_))
                                {
                                    Some(engine.bisect_rules(&q.sql, &base_res, ordered)?)
                                } else {
                                    None
                                };
                                report.opt_diff_findings.push(OptDiffFinding {
                                    case_name: case_name.clone(),
                                    sql: q.sql.clone(),
                                    kind,
                                    baseline_outcome: base_res.short_summary(),
                                    default_outcome: def_res.short_summary(),
                                    bisection,
                                });
                            }
                        }
                    }

                    // Check 2: verified rewrite at GuaranteeLevel::Equiv
                    match engine.rewrite_and_query(&q.sql, GuaranteeLevel::Equiv, fuel) {
                        Ok(RewriteCheckOutcome::Checked {
                            outcome,
                            rewritten,
                            rebuilt_plan_debug,
                            ..
                        }) => {
                            if rewritten {
                                report.sqlemma_rewritten += 1;
                            }
                            if let Some(detail) = compare_rewrite_outcome(
                                &base_res,
                                &outcome,
                                GuaranteeLevel::Equiv,
                                ordered,
                                "slt(sqlemma)",
                                rebuilt_plan_debug.as_deref(),
                            ) {
                                report.sqlemma_failures.push(ThreeWayFailure {
                                    case_name,
                                    sql: q.sql,
                                    check: "slt(sqlemma)".to_owned(),
                                    detail,
                                });
                            }
                        }
                        Ok(RewriteCheckOutcome::Unsupported(_))
                        | Err(SqlEngineError::UnsupportedOperation(_)) => {}
                        Err(err) => {
                            report.sqlemma_failures.push(ThreeWayFailure {
                                case_name,
                                sql: q.sql,
                                check: "slt(sqlemma)".to_owned(),
                                detail: format!("rewrite_and_query failed: {err}"),
                            });
                        }
                    }
                }
            }
        }
    }

    Ok(report)
}

/// Format an [`SltReport`] as a concise human-readable summary.
pub fn format_slt_report(report: &SltReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[slt] files={} checked={} skipped={} sqlemma_rewritten={} sqlemma_failures={} opt_diff_findings={} opt_diff_error_removed={}",
        report.files,
        report.queries_checked,
        report.queries_skipped,
        report.sqlemma_rewritten,
        report.sqlemma_failures.len(),
        report.opt_diff_findings.len(),
        report.opt_diff_error_removed
    );
    for f in &report.sqlemma_failures {
        let _ = writeln!(
            out,
            "  FAIL [{}] {} | sql: {} | {}",
            f.check, f.case_name, f.sql, f.detail
        );
    }
    for f in &report.opt_diff_findings {
        let bisect = f
            .bisection
            .as_ref()
            .map_or_else(|| "none".to_owned(), |b| b.detail.clone());
        let _ = writeln!(
            out,
            "  OPT-DIFF [{}] {} | base={} | def={} | {} | sql: {}",
            f.kind.as_str(),
            f.case_name,
            f.baseline_outcome,
            f.default_outcome,
            bisect,
            f.sql
        );
    }
    out
}

/// TPC-H queries whose top-level `ORDER BY` is deterministic (keys cover the `GROUP BY` keys
/// or a unique/primary key).
const ORDERED_TPCH_QUERIES: &[u32] = &[1, 4, 7, 8, 9, 12, 13, 15, 16, 20, 21, 22];

/// Load official TPC-H queries (`1.sql`..`22.sql`) from `tpc_root/resources/sql/tpch/`.
fn load_official_tpch_queries(tpc_root: &Path) -> Result<Vec<DiffCase>, SqlEngineError> {
    let dir = tpc_root.join("resources/sql/tpch");
    let mut queries = Vec::with_capacity(22);
    for idx in 1..=22_u32 {
        let path = dir.join(format!("{idx}.sql"));
        let sql = std::fs::read_to_string(&path)?;
        let name = format!("Q{idx}");
        let case = if ORDERED_TPCH_QUERIES.contains(&idx) {
            DiffCase::ordered(name, sql)
        } else {
            DiffCase::new(name, sql)
        };
        queries.push(case);
    }
    Ok(queries)
}

/// Run the TPC-H suite (either the 8 smoke queries when `smoke_only == true` or all 22 official
/// queries from `tpc_root/resources/sql/tpch/{1..22}.sql`) on `engine`, executing each query's
/// baseline once and checking both `opt-diff` (when supported) and `rewrite_and_query(Equiv)`.
#[allow(clippy::too_many_lines)]
pub fn run_tpch_suite<E: SqlEngine>(
    engine: &mut E,
    tpc_root: &Path,
    smoke_only: bool,
    fuel: u64,
) -> Result<TpchReport, SqlEngineError> {
    engine.load_tpch_fixture()?;
    let features = engine.features();
    let queries = if smoke_only {
        tpch_smoke_queries()
    } else {
        load_official_tpch_queries(tpc_root)?
    };

    let mut report = TpchReport {
        opt_diff: OptDiffReport {
            total: queries.len(),
            ..OptDiffReport::default()
        },
        ..TpchReport::default()
    };

    for case in &queries {
        let base_res = if features.supports_unoptimized() {
            engine.query_unoptimized(&case.query)?
        } else {
            engine.query(&case.query)?
        };

        if matches!(base_res, EngineOutcome::Error(_) | EngineOutcome::Panic(_)) {
            report.sqlemma_failures.push(ThreeWayFailure {
                case_name: case.name.clone(),
                sql: case.query.clone(),
                check: "tpch(baseline)".to_owned(),
                detail: format!("baseline failed: {}", base_res.short_summary()),
            });
        }

        let mut opt_diff_ok = true;
        if features.supports_unoptimized() {
            let def_res = engine.query(&case.query)?;
            if matches!(
                (&base_res, &def_res),
                (EngineOutcome::Error(_), EngineOutcome::Error(_))
            ) {
                report.opt_diff.plan_skipped += 1;
            } else {
                report.opt_diff.checked += 1;
                match classify_opt_diff(&base_res, &def_res, case.ordered) {
                    None => {
                        report.opt_diff.matches += 1;
                    }
                    Some(OptDiffKind::ErrorRemoved) => {
                        report.opt_diff.error_removed += 1;
                        report.opt_diff.error_removed_cases.push(OptDiffFinding {
                            case_name: case.name.clone(),
                            sql: case.query.clone(),
                            kind: OptDiffKind::ErrorRemoved,
                            baseline_outcome: base_res.short_summary(),
                            default_outcome: def_res.short_summary(),
                            bisection: None,
                        });
                    }
                    Some(kind) => {
                        opt_diff_ok = false;
                        let bisection = if features.supports_bisect()
                            && !matches!(base_res, EngineOutcome::Panic(_))
                        {
                            Some(engine.bisect_rules(&case.query, &base_res, case.ordered)?)
                        } else {
                            None
                        };
                        report.opt_diff.findings.push(OptDiffFinding {
                            case_name: case.name.clone(),
                            sql: case.query.clone(),
                            kind,
                            baseline_outcome: base_res.short_summary(),
                            default_outcome: def_res.short_summary(),
                            bisection,
                        });
                    }
                }
            }
        }

        let rows = base_res.row_count().unwrap_or(0);
        let trace_len = match engine.rewrite_and_query(&case.query, GuaranteeLevel::Equiv, fuel) {
            Ok(RewriteCheckOutcome::Checked {
                outcome,
                trace_len,
                rebuilt_plan_debug,
                ..
            }) => {
                if let Some(detail) = compare_rewrite_outcome(
                    &base_res,
                    &outcome,
                    GuaranteeLevel::Equiv,
                    case.ordered,
                    "tpch(sqlemma)",
                    rebuilt_plan_debug.as_deref(),
                ) {
                    report.sqlemma_failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.query.clone(),
                        check: "tpch(sqlemma)".to_owned(),
                        detail,
                    });
                }
                trace_len
            }
            Ok(RewriteCheckOutcome::Unsupported(_))
            | Err(SqlEngineError::UnsupportedOperation(_)) => 0,
            Err(err) => {
                report.sqlemma_failures.push(ThreeWayFailure {
                    case_name: case.name.clone(),
                    sql: case.query.clone(),
                    check: "tpch(sqlemma)".to_owned(),
                    detail: format!("rewrite_and_query failed: {err}"),
                });
                0
            }
        };

        report.queries.push(TpchQueryResult {
            name: case.name.clone(),
            rows,
            trace_len,
            opt_diff_ok,
        });
    }

    Ok(report)
}

/// Format a [`TpchReport`] as a concise human-readable summary.
pub fn format_tpch_report(label: &str, report: &TpchReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[{label}] queries={} sqlemma_failures={} opt_diff_findings={}",
        report.queries.len(),
        report.sqlemma_failures.len(),
        report.opt_diff.findings.len()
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
    for f in &report.opt_diff.findings {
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

/// Which unified differential suite to run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuiteKind {
    Boundary,
    Fuzz,
    Chaos,
    ErrorFree,
    OptDiff,
    Probes,
    Falsify,
    Validate,
    Tpch,
    Slt,
    All,
}

impl SuiteKind {
    /// Whether this suite requires a live `sqlemma-api` backend.
    pub const fn needs_sqlemma_api(self) -> bool {
        matches!(
            self,
            Self::Boundary
                | Self::Fuzz
                | Self::Chaos
                | Self::ErrorFree
                | Self::Falsify
                | Self::Validate
                | Self::Tpch
                | Self::Slt
                | Self::All
        )
    }
}

/// Parameters for [`execute_suite`].
pub struct SuiteConfig<'a> {
    pub seed: u64,
    pub count: usize,
    pub slt_max_per_file: Option<usize>,
    pub fuel: u64,
    pub crate_dir: &'a Path,
    pub tpc_root: &'a Path,
    pub slt_root: &'a Path,
}

fn ensure_standard_fixture<E: SqlEngine>(engine: &mut E) -> Result<(), SqlEngineError> {
    if engine.features().supports_standard_fixture() {
        engine.load_standard_fixture()?;
    }
    Ok(())
}

fn execute_all_suites<E: SqlEngine>(
    engine: &mut E,
    cfg: &SuiteConfig<'_>,
) -> Result<bool, SqlEngineError> {
    let features = engine.features();
    let mut ok = true;
    if features.supports_sqlemma_exec() || features.supports_rewrite() {
        for sub in [
            SuiteKind::Boundary,
            SuiteKind::Fuzz,
            SuiteKind::Chaos,
            SuiteKind::ErrorFree,
        ] {
            ok &= execute_suite(engine, sub, cfg)?;
        }
    }
    if features.supports_unoptimized() {
        ok &= execute_suite(engine, SuiteKind::OptDiff, cfg)?;
        ok &= execute_suite(engine, SuiteKind::Probes, cfg)?;
    }
    if features.supports_rule_falsify() {
        ok &= execute_suite(engine, SuiteKind::Falsify, cfg)?;
    }
    if features.supports_validate_builtin() {
        ok &= execute_suite(engine, SuiteKind::Validate, cfg)?;
    }
    if features.supports_tpch_fixture() {
        ok &= execute_suite(engine, SuiteKind::Tpch, cfg)?;
    }
    if features.supports_unoptimized() || features.supports_rewrite() {
        ok &= execute_suite(engine, SuiteKind::Slt, cfg)?;
    }
    Ok(ok)
}

/// Execute one unified differential suite (printing its report to stdout) and return whether it
/// passed with zero failures/findings.
pub fn execute_suite<E: SqlEngine>(
    engine: &mut E,
    suite: SuiteKind,
    cfg: &SuiteConfig<'_>,
) -> Result<bool, SqlEngineError> {
    let caps = engine.capabilities();
    match suite {
        SuiteKind::Boundary => {
            ensure_standard_fixture(engine)?;
            let cases = boundary_cases(caps);
            let report = run_three_way_suite(engine, &cases, cfg.fuel)?;
            print!("{}", format_three_way_report("boundary", &report));
            Ok(report.failures.is_empty())
        }
        SuiteKind::Fuzz => {
            ensure_standard_fixture(engine)?;
            let cases = generate_fuzz_cases(caps, cfg.seed, cfg.count);
            let report = run_three_way_suite(engine, &cases, cfg.fuel)?;
            print!(
                "{}",
                format_three_way_report(
                    &format!("fuzz(seed={},n={})", cfg.seed, cfg.count),
                    &report
                )
            );
            Ok(report.failures.is_empty())
        }
        SuiteKind::Chaos => {
            ensure_standard_fixture(engine)?;
            let cases = generate_chaos_cases(caps, cfg.seed, cfg.count);
            let report = run_three_way_suite(engine, &cases, cfg.fuel)?;
            print!(
                "{}",
                format_three_way_report(
                    &format!("chaos(seed={},n={})", cfg.seed, cfg.count),
                    &report
                )
            );
            Ok(report.failures.is_empty())
        }
        SuiteKind::ErrorFree => {
            ensure_standard_fixture(engine)?;
            let cases = generate_error_free_cases(caps, cfg.seed, cfg.count);
            let report = run_three_way_suite(engine, &cases, cfg.fuel)?;
            print!(
                "{}",
                format_three_way_report(
                    &format!("error-free(seed={},n={})", cfg.seed, cfg.count),
                    &report
                )
            );
            Ok(report.failures.is_empty())
        }
        SuiteKind::OptDiff => {
            ensure_standard_fixture(engine)?;
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, cfg.seed, cfg.count));
            cases.extend(generate_chaos_cases(caps, cfg.seed, cfg.count / 2));
            let report = run_opt_diff_suite(engine, &cases)?;
            print!("{}", format_opt_diff_report("opt-diff", &report));
            Ok(report.findings.is_empty())
        }
        SuiteKind::Probes => {
            ensure_standard_fixture(engine)?;
            let cases = targeted_optimizer_bug_probes(caps);
            let report = run_opt_diff_suite(engine, &cases)?;
            print!("{}", format_opt_diff_report("probes", &report));
            Ok(report.findings.is_empty())
        }
        SuiteKind::Falsify => {
            ensure_standard_fixture(engine)?;
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, cfg.seed, cfg.count));
            let report = run_rule_falsify_suite(engine, &cases)?;
            print!("{}", format_rule_falsify_report("falsify", &report));
            Ok(report.failures.is_empty())
        }
        SuiteKind::Validate => {
            ensure_standard_fixture(engine)?;
            let mut cases = boundary_cases(caps);
            cases.extend(generate_fuzz_cases(caps, cfg.seed, cfg.count));
            let report = run_validate_suite(engine, &cases, cfg.fuel)?;
            print!("{}", format_validator_report("validate", &report));
            Ok(report.errors.is_empty())
        }
        SuiteKind::Tpch => {
            let report = run_tpch_suite(engine, cfg.tpc_root, false, cfg.fuel)?;
            print!("{}", format_tpch_report("tpch-22", &report));
            Ok(report.sqlemma_failures.is_empty() && report.opt_diff.findings.is_empty())
        }
        SuiteKind::Slt => {
            let files = list_file(&cfg.crate_dir.join("smoke.txt"))
                .map_err(|e| SqlEngineError::Engine(e.to_string()))?;
            let report =
                run_slt_suite(engine, cfg.slt_root, &files, cfg.slt_max_per_file, cfg.fuel)?;
            print!("{}", format_slt_report(&report));
            Ok(report.sqlemma_failures.is_empty() && report.opt_diff_findings.is_empty())
        }
        SuiteKind::All => execute_all_suites(engine, cfg),
    }
}

#[cfg(test)]
mod tests {
    use super::super::engine::{BisectStage, DialectCapabilities, EngineFeatures};
    use super::*;

    struct MockEngine {
        engine_name: &'static str,
        rows: Vec<Vec<Option<String>>>,
        base_rows: Vec<Vec<Option<String>>>,
        features: EngineFeatures,
    }

    impl SqlEngine for MockEngine {
        fn name(&self) -> &'static str {
            self.engine_name
        }

        fn dialect(&self) -> &'static str {
            self.engine_name
        }

        fn capabilities(&self) -> DialectCapabilities {
            DialectCapabilities {
                slt_engine_tag: "postgresql",
                ..DialectCapabilities::default()
            }
        }

        fn features(&self) -> EngineFeatures {
            self.features
        }

        fn reset(&mut self) -> Result<(), SqlEngineError> {
            Ok(())
        }

        fn apply_ddl(&mut self, _sql: &str) -> Result<(), SqlEngineError> {
            Ok(())
        }

        fn query(&mut self, _sql: &str) -> Result<EngineOutcome, SqlEngineError> {
            Ok(EngineOutcome::Rows {
                rows: self.rows.clone(),
                types: vec!["int32".to_owned()],
            })
        }

        fn query_unoptimized(&mut self, _sql: &str) -> Result<EngineOutcome, SqlEngineError> {
            Ok(EngineOutcome::Rows {
                rows: self.base_rows.clone(),
                types: vec!["int32".to_owned()],
            })
        }

        fn bisect_rules(
            &mut self,
            _sql: &str,
            _baseline_outcome: &EngineOutcome,
            _ordered: bool,
        ) -> Result<BisectResult, SqlEngineError> {
            Ok(BisectResult {
                stage: BisectStage::Logical,
                culprit_rules: vec!["mock_rule".to_owned()],
                detail: "stage=Logical culprit_rules=[mock_rule]".to_owned(),
            })
        }
    }

    #[test]
    fn opt_diff_detects_mismatch() {
        let mut eng_a = MockEngine {
            engine_name: "eng_a",
            rows: vec![vec![Some("1".to_owned())]],
            base_rows: vec![vec![Some("2".to_owned())]],
            features: EngineFeatures::UNOPTIMIZED.with(EngineFeatures::BISECT),
        };
        let cases = vec![DiffCase::new("c1", "SELECT 1")];

        let opt_report = run_opt_diff_suite(&mut eng_a, &cases);
        assert!(opt_report.is_ok());
        if let Ok(r) = opt_report {
            assert_eq!(r.findings.len(), 1);
            assert_eq!(
                r.findings.first().map(|f| f.kind),
                Some(OptDiffKind::WrongResult)
            );
        }
    }

    #[test]
    fn baseline_panic_is_flagged_in_opt_diff_and_rewrite() {
        let panic = EngineOutcome::Panic("boom".to_owned());
        let ok = EngineOutcome::Rows {
            rows: vec![vec![Some("1".to_owned())]],
            types: vec!["int32".to_owned()],
        };
        let err = EngineOutcome::Error("div0".to_owned());

        assert_eq!(
            classify_opt_diff(&panic, &ok, false),
            Some(OptDiffKind::Panic)
        );
        assert_eq!(
            classify_opt_diff(&panic, &err, false),
            Some(OptDiffKind::Panic)
        );
        assert_eq!(
            classify_opt_diff(&panic, &panic, false),
            Some(OptDiffKind::Panic)
        );

        let msg = compare_rewrite_outcome(&panic, &ok, GuaranteeLevel::Equiv, false, "equiv", None);
        assert!(msg.is_some());
        assert!(
            msg.as_deref()
                .is_some_and(|m| m.contains("baseline panicked: boom"))
        );
    }

    #[test]
    fn guarantee_refines_flags_error_removal() {
        let err = EngineOutcome::Error("division by zero".to_owned());
        let ok = EngineOutcome::Rows {
            rows: vec![vec![Some("1".to_owned())]],
            types: vec!["int32".to_owned()],
        };

        assert!(
            compare_rewrite_outcome(&err, &ok, GuaranteeLevel::Equiv, false, "equiv", None)
                .is_some()
        );
        assert!(
            compare_rewrite_outcome(&err, &ok, GuaranteeLevel::Refines, false, "refines", None)
                .is_some()
        );
        assert!(
            compare_rewrite_outcome(
                &err,
                &ok,
                GuaranteeLevel::RefinesRemoveErr,
                false,
                "refinesRemoveErr",
                None
            )
            .is_none()
        );
    }

    #[test]
    fn slt_classifier_extracts_target_idents_across_ddl_forms() {
        assert_eq!(
            classify_slt_statement("CREATE TABLE t1(a INT)"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("CREATE TABLE IF NOT EXISTS t1 (a INT)"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("CREATE TEMP TABLE t1 (a INT)"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("DROP TABLE IF EXISTS t1, t2"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned(), "t2".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("INSERT INTO t1(a,b) VALUES (1,2)"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("-- setup comment\nCREATE TABLE \"T1\" (a INT)"),
            SltStmtAction::ApplyDdl(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("/* block */ ALTER TABLE t1 ADD COLUMN b INT"),
            SltStmtAction::Poison(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("CREATE OR REPLACE VIEW v1 AS SELECT 1"),
            SltStmtAction::Poison(vec!["v1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("UPDATE t1 SET a = 1"),
            SltStmtAction::Poison(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("DELETE FROM t1 WHERE a = 1"),
            SltStmtAction::Poison(vec!["t1".to_owned()])
        );
        assert_eq!(
            classify_slt_statement("CREATE UNIQUE INDEX idx1 ON t1(a)"),
            SltStmtAction::Skip
        );
    }

    #[test]
    fn sql_has_top_level_order_by_distinguishes_root_from_subquery() {
        assert!(sql_has_top_level_order_by("SELECT a FROM t ORDER BY a"));
        assert!(sql_has_top_level_order_by(
            "SELECT a FROM t UNION ALL SELECT b FROM u ORDER BY 1"
        ));
        assert!(!sql_has_top_level_order_by("SELECT a FROM t"));
        assert!(!sql_has_top_level_order_by(
            "SELECT * FROM (SELECT a FROM t ORDER BY a) sub"
        ));
        assert!(!sql_has_top_level_order_by(
            "WITH c AS (SELECT a FROM t ORDER BY a) SELECT * FROM c"
        ));
    }

    #[test]
    fn unsupported_engines_fail_fast_instead_of_vacuous_pass() {
        let mut bare = MockEngine {
            engine_name: "bare",
            rows: vec![],
            base_rows: vec![],
            features: EngineFeatures::NONE,
        };
        let cases = vec![DiffCase::new("c1", "SELECT 1")];

        assert!(matches!(
            run_three_way_suite(&mut bare, &cases, 60),
            Err(SqlEngineError::UnsupportedOperation(_))
        ));
        assert!(matches!(
            run_slt_suite(&mut bare, Path::new("."), &[], None, 60),
            Err(SqlEngineError::UnsupportedOperation(_))
        ));
    }

    #[test]
    fn ordered_comparison_catches_reversed_row_order() {
        let asc = EngineOutcome::Rows {
            rows: vec![vec![Some("1".to_owned())], vec![Some("2".to_owned())]],
            types: vec!["int32".to_owned()],
        };
        let desc = EngineOutcome::Rows {
            rows: vec![vec![Some("2".to_owned())], vec![Some("1".to_owned())]],
            types: vec!["int32".to_owned()],
        };

        assert_eq!(classify_opt_diff(&asc, &desc, false), None);
        assert_eq!(
            classify_opt_diff(&asc, &desc, true),
            Some(OptDiffKind::WrongResult)
        );
        assert!(
            compare_rewrite_outcome(&asc, &desc, GuaranteeLevel::Equiv, false, "equiv", None)
                .is_none()
        );
        assert!(
            compare_rewrite_outcome(&asc, &desc, GuaranteeLevel::Equiv, true, "equiv", None)
                .is_some()
        );
    }

    #[test]
    fn panic_after_unsupported_baseline_is_reported() {
        let unsup = EngineOutcome::Unsupported("not supported".to_owned());
        let panic = EngineOutcome::Panic("boom".to_owned());

        assert_eq!(
            classify_opt_diff(&unsup, &panic, false),
            Some(OptDiffKind::Panic)
        );
        assert!(is_opt_diff_bug(&unsup, &panic, false));
        assert!(
            compare_rewrite_outcome(&unsup, &panic, GuaranteeLevel::Equiv, false, "equiv", None)
                .is_some_and(|msg| msg.contains("panicked"))
        );
    }
}
