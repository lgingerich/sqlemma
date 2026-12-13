//! Lightweight `sqllogictest` (`.test`) smoke runner on live `DataFusion`.
//!
//! Reads the file list from `../conformance/smoke.txt` and replays `CREATE TABLE` / `INSERT`
//! statements and `query` records from `../testdata/sqllogictest/` through both `opt-diff`
//! (baseline vs default `DataFusion`) and [`SqlemmaOptimizerRule`] (`Guarantee::Equiv`).

use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use datafusion::execution::SessionStateBuilder;
use datafusion::prelude::SessionContext;
use sqlemma_client::Guarantee;

use crate::error::AdapterError;
use crate::optimizer::SqlemmaOptimizerRule;

use super::ThreeWayFailure;
use super::opt_diff::{
    ExecResult, OptDiffFinding, OptDiffKind, baseline_logical_rules, bisect_df_rules,
    clone_context_with_rules, execute_sql_catch_panic, safe_physical_rules,
};

#[derive(Clone, Debug)]
struct Condition {
    only: bool,
    engine: String,
}

#[derive(Clone, Debug)]
enum SltRecordKind {
    Statement { sql: String, expect_ok: bool },
    Query { sql: String },
    Halt,
}

#[derive(Clone, Debug)]
struct SltRecord {
    line: usize,
    conditions: Vec<Condition>,
    kind: SltRecordKind,
}

/// Summary report from [`run_slt_smoke_suite`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SltReport {
    /// Number of `.test` files processed.
    pub files: usize,
    /// Total queries executed through both `opt-diff` and `SqlemmaOptimizerRule`.
    pub queries_checked: usize,
    /// Queries skipped (poisoned table, unsupported by `DataFusion` planning, or per-file cap).
    pub queries_skipped: usize,
    /// Queries where `SqlemmaOptimizerRule` (`Equiv`) rewrote the plan.
    pub sqlemma_rewritten: usize,
    /// Soundness failures from `SqlemmaOptimizerRule` (`Equiv`).
    pub sqlemma_failures: Vec<ThreeWayFailure>,
    /// Discrepancy findings from `opt-diff` (baseline vs default `DataFusion`).
    pub opt_diff_findings: Vec<OptDiffFinding>,
    /// Informational `ErrorRemoved` count from `opt-diff`.
    pub opt_diff_error_removed: usize,
}

fn applies_to_postgresql(conditions: &[Condition]) -> bool {
    conditions.iter().all(|c| {
        let matches = c.engine.eq_ignore_ascii_case("postgresql");
        if c.only { matches } else { !matches }
    })
}

#[allow(clippy::too_many_lines)]
fn parse_slt_file(content: &str) -> Vec<SltRecord> {
    let lines: Vec<&str> = content.lines().collect();
    let mut records = Vec::new();
    let mut idx = 0_usize;

    while idx < lines.len() {
        let Some(raw_line) = lines.get(idx) else {
            break;
        };
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            idx += 1;
            continue;
        }

        let mut conditions = Vec::new();
        while let Some(line) = lines.get(idx) {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix("skipif ") {
                conditions.push(Condition {
                    only: false,
                    engine: rest.trim().to_owned(),
                });
                idx += 1;
            } else if let Some(rest) = t.strip_prefix("onlyif ") {
                conditions.push(Condition {
                    only: true,
                    engine: rest.trim().to_owned(),
                });
                idx += 1;
            } else {
                break;
            }
        }

        let Some(header_line) = lines.get(idx) else {
            break;
        };
        let header = header_line.trim();
        let start_line = idx + 1;
        idx += 1;

        if header == "halt" {
            records.push(SltRecord {
                line: start_line,
                conditions,
                kind: SltRecordKind::Halt,
            });
            continue;
        }

        if header.starts_with("hash-threshold") {
            continue;
        }

        if header.starts_with("statement ") {
            let expect_ok = header
                .split_whitespace()
                .nth(1)
                .is_some_and(|tok| tok.eq_ignore_ascii_case("ok"));
            let mut sql_lines = Vec::new();
            while let Some(line) = lines.get(idx) {
                if line.trim().is_empty() {
                    idx += 1;
                    break;
                }
                sql_lines.push(*line);
                idx += 1;
            }
            records.push(SltRecord {
                line: start_line,
                conditions,
                kind: SltRecordKind::Statement {
                    sql: sql_lines.join("\n"),
                    expect_ok,
                },
            });
            continue;
        }

        if header.starts_with("query ") {
            let mut sql_lines = Vec::new();
            let mut saw_sep = false;
            while let Some(line) = lines.get(idx) {
                let t = line.trim();
                if t == "----" {
                    saw_sep = true;
                    idx += 1;
                    break;
                }
                if t.is_empty() {
                    idx += 1;
                    break;
                }
                sql_lines.push(*line);
                idx += 1;
            }
            if saw_sep {
                while let Some(line) = lines.get(idx) {
                    if line.trim().is_empty() {
                        idx += 1;
                        break;
                    }
                    idx += 1;
                }
            }
            records.push(SltRecord {
                line: start_line,
                conditions,
                kind: SltRecordKind::Query {
                    sql: sql_lines.join("\n"),
                },
            });
        }
    }

    records
}

fn extract_target_ident(tokens: &[&str], pos: usize) -> Option<String> {
    let tok = tokens.get(pos)?;
    let cleaned = tok
        .trim_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .to_ascii_lowercase();
    if cleaned.is_empty() {
        None
    } else {
        Some(cleaned)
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

fn default_smoke_list_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../conformance/smoke.txt")
}

fn default_slt_root_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/sqllogictest")
}

fn read_smoke_files() -> Result<Vec<String>, AdapterError> {
    let path = default_smoke_list_path();
    let content = std::fs::read_to_string(&path).map_err(|e| {
        AdapterError::SchemaMismatch(format!("failed to read {}: {e}", path.display()))
    })?;
    Ok(content
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect())
}

/// Replay the `conformance/smoke.txt` `sqllogictest` files through both `opt-diff` (baseline vs
/// default `DataFusion`) and [`SqlemmaOptimizerRule`] (`Guarantee::Equiv`).
///
/// `max_per_file` caps the number of executed queries per `.test` file (`None` = unlimited).
#[allow(clippy::too_many_lines)]
pub async fn run_slt_smoke_suite(
    api_bin: &Path,
    fuel: u64,
    max_per_file: Option<usize>,
) -> Result<SltReport, AdapterError> {
    let smoke_files = read_smoke_files()?;
    let slt_root = default_slt_root_path();
    let rule = Arc::new(SqlemmaOptimizerRule::spawn(
        api_bin,
        Guarantee::Equiv,
        fuel,
    )?);

    let mut report = SltReport::default();

    for rel_path in &smoke_files {
        let full_path = slt_root.join(rel_path);
        let Ok(content) = std::fs::read_to_string(&full_path) else {
            continue;
        };
        report.files += 1;

        let records = parse_slt_file(&content);
        let stmt_ctx = SessionContext::new();
        let mut poisoned: HashSet<String> = HashSet::new();
        let mut file_checked = 0_usize;
        let mut contexts_dirty = true;
        let mut base_ctx: Option<SessionContext> = None;
        let mut default_ctx: Option<SessionContext> = None;
        let mut opt_ctx: Option<SessionContext> = None;

        for rec in records {
            if !applies_to_postgresql(&rec.conditions) {
                continue;
            }
            match rec.kind {
                SltRecordKind::Halt => break,
                SltRecordKind::Statement {
                    sql,
                    expect_ok: false,
                } => {
                    let _ = sql;
                }
                SltRecordKind::Statement {
                    sql,
                    expect_ok: true,
                } => {
                    let tokens: Vec<&str> = sql.split_whitespace().collect();
                    let kw0 = tokens.first().map_or_default(|s| s.to_ascii_uppercase());
                    let kw1 = tokens.get(1).map_or_default(|s| s.to_ascii_uppercase());

                    match (kw0.as_str(), kw1.as_str()) {
                        ("CREATE" | "DROP", "TABLE") | ("INSERT", _) => {
                            let exec_ok = match stmt_ctx.sql(&sql).await {
                                Ok(df) => df.collect().await.is_ok(),
                                Err(_) => false,
                            };
                            if exec_ok {
                                contexts_dirty = true;
                            } else if let Some(tbl) = extract_target_ident(&tokens, 2) {
                                poisoned.insert(tbl);
                            }
                        }
                        ("CREATE", "INDEX" | "UNIQUE") | ("DROP", "INDEX") => {
                            // Indexes do not modify table contents; safe to skip.
                        }
                        ("UPDATE", _) => {
                            if let Some(tbl) = extract_target_ident(&tokens, 1) {
                                poisoned.insert(tbl);
                            }
                        }
                        ("DELETE", _) => {
                            let pos = if kw1 == "FROM" { 2 } else { 1 };
                            if let Some(tbl) = extract_target_ident(&tokens, pos) {
                                poisoned.insert(tbl);
                            }
                        }
                        _ => {
                            if let Some(tbl) = extract_target_ident(&tokens, 2) {
                                poisoned.insert(tbl);
                            }
                        }
                    }
                }
                SltRecordKind::Query { sql } => {
                    if let Some(cap) = max_per_file
                        && file_checked >= cap
                    {
                        report.queries_skipped += 1;
                        continue;
                    }
                    if query_mentions_any(&sql, &poisoned) {
                        report.queries_skipped += 1;
                        continue;
                    }

                    if contexts_dirty {
                        let b = clone_context_with_rules(
                            &stmt_ctx,
                            baseline_logical_rules(),
                            safe_physical_rules(),
                        )
                        .await?;
                        let default_state =
                            SessionStateBuilder::new().with_default_features().build();
                        let d = clone_context_with_rules(
                            &stmt_ctx,
                            default_state.optimizers().to_vec(),
                            default_state.physical_optimizers().to_vec(),
                        )
                        .await?;
                        let mut sqlemma_rules = baseline_logical_rules();
                        sqlemma_rules.push(Arc::clone(&rule) as _);
                        let o = clone_context_with_rules(
                            &stmt_ctx,
                            sqlemma_rules,
                            safe_physical_rules(),
                        )
                        .await?;
                        base_ctx = Some(b);
                        default_ctx = Some(d);
                        opt_ctx = Some(o);
                        contexts_dirty = false;
                    }

                    let (Some(b_ctx), Some(d_ctx), Some(o_ctx)) =
                        (base_ctx.as_ref(), default_ctx.as_ref(), opt_ctx.as_ref())
                    else {
                        continue;
                    };

                    let base_res = execute_sql_catch_panic(b_ctx, &sql).await;
                    let def_res = execute_sql_catch_panic(d_ctx, &sql).await;

                    if matches!(
                        (&base_res, &def_res),
                        (ExecResult::Err(_), ExecResult::Err(_))
                    ) {
                        report.queries_skipped += 1;
                        continue;
                    }

                    let case_name = format!("{rel_path}:{}", rec.line);
                    file_checked += 1;
                    report.queries_checked += 1;

                    // Check 1: opt-diff (baseline vs default DataFusion)
                    match (&base_res, &def_res) {
                        (ExecResult::Ok(b), ExecResult::Ok(d)) if b != d => {
                            let bisection = bisect_df_rules(&stmt_ctx, &sql, &base_res).await?;
                            report.opt_diff_findings.push(OptDiffFinding {
                                case_name: case_name.clone(),
                                sql: sql.clone(),
                                kind: OptDiffKind::WrongResult,
                                baseline_outcome: format!("Ok({} rows)", b.len()),
                                default_outcome: format!("Ok({} rows)", d.len()),
                                bisection: Some(bisection),
                            });
                        }
                        (ExecResult::Ok(b), ExecResult::Err(err)) => {
                            let bisection = bisect_df_rules(&stmt_ctx, &sql, &base_res).await?;
                            report.opt_diff_findings.push(OptDiffFinding {
                                case_name: case_name.clone(),
                                sql: sql.clone(),
                                kind: OptDiffKind::SpuriousError,
                                baseline_outcome: format!("Ok({} rows)", b.len()),
                                default_outcome: format!("Err({err})"),
                                bisection: Some(bisection),
                            });
                        }
                        (ExecResult::Ok(_) | ExecResult::Err(_), ExecResult::Panic(msg)) => {
                            let bisection = bisect_df_rules(&stmt_ctx, &sql, &base_res).await?;
                            report.opt_diff_findings.push(OptDiffFinding {
                                case_name: case_name.clone(),
                                sql: sql.clone(),
                                kind: OptDiffKind::Panic,
                                baseline_outcome: format!("{base_res:?}"),
                                default_outcome: format!("Panic({msg})"),
                                bisection: Some(bisection),
                            });
                        }
                        (ExecResult::Err(_), ExecResult::Ok(_)) => {
                            report.opt_diff_error_removed += 1;
                        }
                        (ExecResult::Ok(_), ExecResult::Ok(_))
                        | (ExecResult::Err(_), ExecResult::Err(_))
                        | (ExecResult::Panic(_), _) => {}
                    }

                    // Check 2: SqlemmaOptimizerRule (Equiv)
                    let opt_res = execute_sql_catch_panic(o_ctx, &sql).await;
                    if let Ok(plan) = b_ctx.state().create_logical_plan(&sql).await
                        && let Ok(Some((_, norm))) = rule.optimize_with_report(&plan)
                        && !norm.trace.is_empty()
                    {
                        report.sqlemma_rewritten += 1;
                    }
                    match (&base_res, &opt_res) {
                        (ExecResult::Ok(b), ExecResult::Ok(o)) if b != o => {
                            report.sqlemma_failures.push(ThreeWayFailure {
                                case_name,
                                sql,
                                check: "slt(sqlemma)".to_owned(),
                                detail: format!("bag mismatch:\n  base: {b:?}\n  opt:  {o:?}"),
                            });
                        }
                        (ExecResult::Ok(b), ExecResult::Err(err)) => {
                            report.sqlemma_failures.push(ThreeWayFailure {
                                case_name,
                                sql,
                                check: "slt(sqlemma)".to_owned(),
                                detail: format!(
                                    "base succeeded ({} rows), but SqlemmaOptimizerRule errored: {err}",
                                    b.len()
                                ),
                            });
                        }
                        (ExecResult::Err(err), ExecResult::Ok(o)) => {
                            report.sqlemma_failures.push(ThreeWayFailure {
                                case_name,
                                sql,
                                check: "slt(sqlemma)".to_owned(),
                                detail: format!(
                                    "base errored ({err}), but Equiv SqlemmaOptimizerRule succeeded ({} rows)",
                                    o.len()
                                ),
                            });
                        }
                        (ExecResult::Ok(_) | ExecResult::Err(_), ExecResult::Panic(msg)) => {
                            report.sqlemma_failures.push(ThreeWayFailure {
                                case_name,
                                sql,
                                check: "slt(sqlemma)".to_owned(),
                                detail: format!("SqlemmaOptimizerRule panicked: {msg}"),
                            });
                        }
                        (ExecResult::Ok(_), ExecResult::Ok(_))
                        | (ExecResult::Err(_), ExecResult::Err(_))
                        | (ExecResult::Panic(_), _) => {}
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
