//! Per-rule 1-step falsification (`expand`) against live `DataFusion` execution.
//!
//! For each query, lowers the unoptimized `LogicalPlan` to `PlanJson`, walks every valid [`Path`],
//! calls `sqlemma-api` `expand` to enumerate all 1-step catalog moves, reconstructs each move back
//! into a `DataFusion` `LogicalPlan`, executes it in live `DataFusion`, and checks its certified
//! [`Guarantee`] (`Equiv` or `RefinesRemoveErr`) against the original plan.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path as FsPath;

use serde_json::Value;
use sqlemma_client::{Client, Guarantee, Path, PlanJson, Step};

use crate::error::AdapterError;
use crate::translate::{TranslationContext, arrow_to_wire_ty, lower_plan, reconstruct_plan};

use super::{DiffCase, ThreeWayFailure, build_fuzz_fixture, canonical_sorted_bag, execute_df_plan};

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
    /// Total 1-step moves checked in live `DataFusion`.
    pub moves_checked: usize,
    /// Per `(rule_name, guarantee)` breakdown.
    pub per_rule: BTreeMap<(String, String), RuleFalsifyStats>,
    /// Soundness violations (must be empty).
    pub failures: Vec<ThreeWayFailure>,
}

fn guarantee_label(g: Guarantee) -> &'static str {
    match g {
        Guarantee::Equiv => "equiv",
        Guarantee::Refines => "refines",
        Guarantee::RefinesRemoveErr => "refinesRemoveErr",
    }
}

fn walk_value_paths(v: &Value, prefix: &mut Path, out: &mut Vec<Path>) {
    out.push(prefix.clone());
    let Value::Object(map) = v else {
        return;
    };

    if let Some(child) = map.get("distinct") {
        prefix.push(Step::Input);
        walk_value_paths(child, prefix, out);
        prefix.pop();
        return;
    }

    for unary_key in ["filter", "project", "limit", "aggregate", "window"] {
        if let Some(Value::Object(body)) = map.get(unary_key)
            && let Some(input) = body.get("input")
        {
            prefix.push(Step::Input);
            walk_value_paths(input, prefix, out);
            prefix.pop();
            return;
        }
    }

    for binary_key in ["join", "setOp", "depJoin"] {
        if let Some(Value::Object(body)) = map.get(binary_key) {
            if let Some(left) = body.get("left") {
                prefix.push(Step::Left);
                walk_value_paths(left, prefix, out);
                prefix.pop();
            }
            if let Some(right) = body.get("right") {
                prefix.push(Step::Right);
                walk_value_paths(right, prefix, out);
                prefix.pop();
            }
            return;
        }
    }

    if let Some(Value::Object(body)) = map.get("letRel") {
        if let Some(bound) = body.get("bound") {
            prefix.push(Step::Bound);
            walk_value_paths(bound, prefix, out);
            prefix.pop();
        }
        if let Some(inner) = body.get("body") {
            prefix.push(Step::Body);
            walk_value_paths(inner, prefix, out);
            prefix.pop();
        }
        return;
    }

    if let Some(Value::Object(body)) = map.get("letRec") {
        if let Some(base) = body.get("base") {
            prefix.push(Step::Bound);
            walk_value_paths(base, prefix, out);
            prefix.pop();
        }
        if let Some(step) = body.get("step") {
            prefix.push(Step::Step);
            walk_value_paths(step, prefix, out);
            prefix.pop();
        }
        if let Some(inner) = body.get("body") {
            prefix.push(Step::Body);
            walk_value_paths(inner, prefix, out);
            prefix.pop();
        }
        return;
    }

    if let Some(Value::Object(body)) = map.get("opaquePlan")
        && let Some(Value::Array(inputs)) = body.get("inputs")
    {
        for (idx, child) in inputs.iter().enumerate() {
            prefix.push(Step::Child(idx));
            walk_value_paths(child, prefix, out);
            prefix.pop();
        }
    }
}

/// Collect every valid sub-plan [`Path`] in `plan` (root-first pre-order).
pub fn walk_plan_paths(plan: &PlanJson) -> Vec<Path> {
    let mut out = Vec::new();
    let mut prefix = Vec::new();
    walk_value_paths(plan.as_value(), &mut prefix, &mut out);
    out
}

/// Run per-rule 1-step falsification over `cases` against live `DataFusion` execution.
pub async fn run_rule_falsify_suite(
    api_bin: &FsPath,
    cases: &[DiffCase],
) -> Result<RuleFalsifyReport, AdapterError> {
    let fixture = build_fuzz_fixture()?;
    let mut client = Client::spawn_with_dialect(api_bin, "datafusion")?;
    let mut report = RuleFalsifyReport {
        total_cases: cases.len(),
        ..RuleFalsifyReport::default()
    };

    for case in cases {
        let Ok(unoptimized) = fixture.raw_ctx.state().create_logical_plan(&case.sql).await else {
            continue;
        };
        let Ok(wire_schema) = unoptimized
            .schema()
            .fields()
            .iter()
            .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };

        let mut ctx = TranslationContext::new();
        let Ok((plan_json, constraints)) = lower_plan(&mut ctx, &unoptimized) else {
            continue;
        };
        report.planned += 1;

        let df_orig = execute_df_plan(&fixture.exec_ctx, unoptimized.clone()).await;
        let paths = walk_plan_paths(&plan_json);

        for path in &paths {
            report.paths_expanded += 1;
            let moves = client.expand(&constraints, &plan_json, path, &[])?;
            for mv in moves {
                let rebuilt = match reconstruct_plan(&ctx, &mv.plan, unoptimized.schema().as_ref())
                {
                    Ok(p) => p,
                    Err(err) => {
                        let key = (mv.rule.clone(), guarantee_label(mv.guarantee).to_owned());
                        let entry = report.per_rule.entry(key).or_default();
                        entry.checked += 1;
                        entry.violations += 1;
                        report.moves_checked += 1;
                        report.failures.push(ThreeWayFailure {
                            case_name: case.name.clone(),
                            sql: case.sql.clone(),
                            check: format!("falsify({}, reconstruct)", mv.rule),
                            detail: format!("reconstruct_plan failed: {err}"),
                        });
                        continue;
                    }
                };

                let df_moved = execute_df_plan(&fixture.exec_ctx, rebuilt).await;
                let key = (mv.rule.clone(), guarantee_label(mv.guarantee).to_owned());
                let entry = report.per_rule.entry(key).or_default();
                entry.checked += 1;
                report.moves_checked += 1;

                let violation = match (&df_orig, &df_moved) {
                    (Ok(orig_rows), Ok(moved_rows)) => {
                        let orig_bag = canonical_sorted_bag(orig_rows, &wire_schema);
                        let moved_bag = canonical_sorted_bag(moved_rows, &wire_schema);
                        if orig_bag == moved_bag {
                            None
                        } else {
                            Some(format!(
                                "bag mismatch after {} ({}):\n  orig:  {orig_bag:?}\n  moved: {moved_bag:?}",
                                mv.rule,
                                guarantee_label(mv.guarantee)
                            ))
                        }
                    }
                    (Ok(orig_rows), Err(err)) => Some(format!(
                        "orig succeeded ({} rows), but {} ({}) errored: {err}",
                        orig_rows.len(),
                        mv.rule,
                        guarantee_label(mv.guarantee)
                    )),
                    (Err(err), Ok(moved_rows)) if mv.guarantee == Guarantee::Equiv => {
                        Some(format!(
                            "orig errored ({err}), but Equiv rule {} succeeded ({} rows)",
                            mv.rule,
                            moved_rows.len()
                        ))
                    }
                    (Err(_), Err(_) | Ok(_)) => None,
                };

                if let Some(detail) = violation {
                    entry.violations += 1;
                    report.failures.push(ThreeWayFailure {
                        case_name: case.name.clone(),
                        sql: case.sql.clone(),
                        check: format!("falsify({}, {})", mv.rule, guarantee_label(mv.guarantee)),
                        detail,
                    });
                }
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
