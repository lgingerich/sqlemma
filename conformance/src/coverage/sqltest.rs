//! SQL:2016 standard-feature coverage report over `testdata/sqltest` (`SPEC.md` §9.1, §12).
//!
//! `elliotchance/sqltest` ships pre-generated multi-document YAML test files under
//! `standards/2016/*/*.tests.yml` and feature descriptions in `standards/2016/features.yml`.
//! Unlike `sqllogictest`, `sqltest` carries no expected result rows — each test case checks
//! whether a sequence of standard SQL statements for a named ISO/IEC 9075 feature ID (e.g.
//! `E051-02`) is accepted and executes cleanly. This module runs every test case in isolation
//! through the front end and `sqlemma-run` and prints a per-feature coverage report without
//! touching `baseline.toml`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use crate::frontend::{Action, Catalog, Reject, parse_statements, plan_statement};
use crate::runner::{Engine, EngineError};

/// One test case from a `*.tests.yml` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlTestCase {
    pub feature: String,
    pub id: String,
    pub sql: Vec<String>,
}

/// How one test case finished.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaseOutcome {
    /// Every statement parsed, translated, and executed cleanly.
    Accepted,
    /// A statement used SQL:2016 syntax outside `sqlparser`'s PostgreSQL dialect.
    ParseUnsupported(String),
    /// A statement used a construct outside `sqlemma`'s current stage.
    Unsupported(String),
    /// A supported construct failed during planning or execution.
    Fail(String),
}

/// Per-feature aggregated coverage counts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FeatureSummary {
    pub accepted: usize,
    pub parse_unsupported: usize,
    pub unsupported: usize,
    pub fail: usize,
}

impl FeatureSummary {
    pub fn total(&self) -> usize {
        self.accepted + self.parse_unsupported + self.unsupported + self.fail
    }
}

/// Full report of a `conformance sqltest` run.
#[derive(Clone, Debug, Default)]
pub struct CoverageReport {
    pub features: BTreeMap<String, FeatureSummary>,
    pub descriptions: BTreeMap<String, String>,
    pub unsupported_reasons: BTreeMap<String, usize>,
    pub failures: Vec<(String, String, String)>,
}

/// Unquotes a YAML scalar string (`'...'` with `''` escapes, or `"..."`), returning plain
/// scalars trimmed.
fn unquote_yaml(raw: &str) -> String {
    let s = raw.trim();
    if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
        s[1..s.len() - 1].replace("''", "'").trim().to_owned()
    } else if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        s[1..s.len() - 1]
            .replace("\\\"", "\"")
            .replace("\\\\", "\\")
            .trim()
            .to_owned()
    } else {
        s.to_owned()
    }
}

/// Parses `standards/2016/features.yml` into a map from feature ID to description.
pub fn parse_features_yml(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') || !line.starts_with("  ") {
            continue;
        }
        if let Some((key, val)) = trimmed.split_once(':') {
            let val = val.trim();
            if !val.is_empty() {
                out.insert(key.trim().to_owned(), unquote_yaml(val));
            }
        }
    }
    out
}

/// Parses one `*.tests.yml` multi-document YAML file into its test cases.
pub fn parse_tests_yml(text: &str) -> Result<Vec<SqlTestCase>> {
    let mut cases = Vec::new();
    let mut feature: Option<String> = None;
    let mut id: Option<String> = None;
    let mut sql_items: Vec<String> = Vec::new();
    let mut in_sql_list = false;
    let mut in_inline_sql = false;

    let flush = |feature: &mut Option<String>,
                 id: &mut Option<String>,
                 sql_items: &mut Vec<String>,
                 in_sql_list: &mut bool,
                 in_inline_sql: &mut bool,
                 cases: &mut Vec<SqlTestCase>|
     -> Result<()> {
        if feature.is_none() && id.is_none() && sql_items.is_empty() {
            return Ok(());
        }
        let Some(f) = feature.take() else {
            bail!("sqltest document missing `feature`");
        };
        let Some(i) = id.take() else {
            bail!("sqltest document for {f} missing `id`");
        };
        let sql: Vec<String> = sql_items.drain(..).map(|s| unquote_yaml(&s)).collect();
        if sql.is_empty() {
            bail!("sqltest document {i} missing `sql`");
        }
        cases.push(SqlTestCase {
            feature: f,
            id: i,
            sql,
        });
        *in_sql_list = false;
        *in_inline_sql = false;
        Ok(())
    };

    for line in text.lines() {
        if line == "---" {
            flush(
                &mut feature,
                &mut id,
                &mut sql_items,
                &mut in_sql_list,
                &mut in_inline_sql,
                &mut cases,
            )?;
            continue;
        }
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(rest) = line.strip_prefix("feature:") {
            feature = Some(unquote_yaml(rest));
            in_sql_list = false;
            in_inline_sql = false;
        } else if let Some(rest) = line.strip_prefix("id:") {
            id = Some(unquote_yaml(rest));
            in_sql_list = false;
            in_inline_sql = false;
        } else if let Some(rest) = line.strip_prefix("sql:") {
            let trimmed = rest.trim();
            if trimmed.is_empty() {
                in_sql_list = true;
                in_inline_sql = false;
            } else {
                sql_items.push(trimmed.to_owned());
                in_sql_list = false;
                in_inline_sql = true;
            }
        } else if let Some(rest) = line.strip_prefix("- ") {
            if !in_sql_list {
                bail!("unexpected list item outside `sql:` block: {line}");
            }
            sql_items.push(rest.trim().to_owned());
        } else if line.starts_with("  ") {
            if !(in_sql_list || in_inline_sql) {
                bail!("unexpected continuation line: {line}");
            }
            let Some(last) = sql_items.last_mut() else {
                bail!("continuation line with no preceding sql entry: {line}");
            };
            last.push(' ');
            last.push_str(line.trim());
        } else {
            bail!("unexpected line in sqltest YAML: {line}");
        }
    }
    flush(
        &mut feature,
        &mut id,
        &mut sql_items,
        &mut in_sql_list,
        &mut in_inline_sql,
        &mut cases,
    )?;
    Ok(cases)
}

/// Collects all `*.tests.yml` files under `standards_dir`, sorted by path.
fn collect_test_files(standards_dir: &Path) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    for entry in fs::read_dir(standards_dir)
        .with_context(|| format!("reading {}", standards_dir.display()))?
    {
        let entry = entry?;
        let path = entry.path();
        if path.is_dir() {
            for sub in fs::read_dir(&path)? {
                let sub_path = sub?.path();
                if sub_path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".tests.yml"))
                {
                    files.push(sub_path);
                }
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Loads all SQL:2016 feature descriptions and test cases from `suite_root` (`testdata/sqltest`).
pub fn load_suite(suite_root: &Path) -> Result<(BTreeMap<String, String>, Vec<SqlTestCase>)> {
    let standards = suite_root.join("standards/2016");
    if !standards.is_dir() {
        bail!(
            "sqltest standards directory not found at {}",
            standards.display()
        );
    }
    let features_text = fs::read_to_string(standards.join("features.yml"))
        .with_context(|| format!("reading {}/features.yml", standards.display()))?;
    let descriptions = parse_features_yml(&features_text);
    let mut cases = Vec::new();
    for file in collect_test_files(&standards)? {
        let text =
            fs::read_to_string(&file).with_context(|| format!("reading {}", file.display()))?;
        let mut file_cases =
            parse_tests_yml(&text).with_context(|| format!("parsing {}", file.display()))?;
        cases.append(&mut file_cases);
    }
    Ok((descriptions, cases))
}

/// Runs a single `SqlTestCase` against an empty catalog and `engine`.
fn run_case<E: Engine>(case: &SqlTestCase, engine: &mut E, dirty: &mut bool) -> CaseOutcome {
    if *dirty {
        if let Err(e) = engine.reset() {
            return CaseOutcome::Fail(format!("runner reset failed: {e}"));
        }
        *dirty = false;
    }
    let mut catalog = Catalog::default();
    for sql in &case.sql {
        let statements = match parse_statements(sql) {
            Ok(s) => s,
            Err(Reject::Fail(msg)) if msg.starts_with("parse error:") => {
                return CaseOutcome::ParseUnsupported(msg);
            }
            Err(Reject::Unsupported(r)) => return CaseOutcome::Unsupported(r),
            Err(Reject::Fail(m)) => return CaseOutcome::Fail(m),
        };
        for stmt in &statements {
            let plan = plan_statement(&catalog, stmt);
            match plan.action {
                Action::Apply { change, edit } => {
                    if let Some(ch) = change {
                        *dirty = true;
                        if let Err(e) = engine.apply(&ch) {
                            return classify_engine_error(e);
                        }
                    }
                    catalog.apply(edit);
                }
                Action::Query(raw) => {
                    if let Err(e) = engine.query(&raw) {
                        return classify_engine_error(e);
                    }
                }
                Action::Skip { reject, .. } => match reject {
                    Reject::Unsupported(r) => return CaseOutcome::Unsupported(r),
                    Reject::Fail(m) => return CaseOutcome::Fail(m),
                },
            }
        }
    }
    CaseOutcome::Accepted
}

fn classify_engine_error(err: EngineError) -> CaseOutcome {
    match err {
        EngineError::Unsupported(r) => CaseOutcome::Unsupported(r),
        EngineError::RuntimeError
        | EngineError::TooLarge
        | EngineError::Fail(_)
        | EngineError::Timeout
        | EngineError::Crashed(_)
        | EngineError::Malformed(_)
        | EngineError::Spawn(_) => CaseOutcome::Fail(err.to_string()),
    }
}

/// Runs all `cases` and aggregates a [`CoverageReport`].
pub fn run_suite<E: Engine>(
    descriptions: BTreeMap<String, String>,
    cases: &[SqlTestCase],
    engine: &mut E,
) -> CoverageReport {
    let mut report = CoverageReport {
        descriptions,
        ..CoverageReport::default()
    };
    let mut dirty = false;
    for case in cases {
        let outcome = run_case(case, engine, &mut dirty);
        let summary = report.features.entry(case.feature.clone()).or_default();
        match outcome {
            CaseOutcome::Accepted => summary.accepted += 1,
            CaseOutcome::ParseUnsupported(_) => {
                summary.parse_unsupported += 1;
                *report
                    .unsupported_reasons
                    .entry("sqlparser parse error".to_owned())
                    .or_default() += 1;
            }
            CaseOutcome::Unsupported(reason) => {
                summary.unsupported += 1;
                *report.unsupported_reasons.entry(reason).or_default() += 1;
            }
            CaseOutcome::Fail(msg) => {
                summary.fail += 1;
                report
                    .failures
                    .push((case.feature.clone(), case.id.clone(), msg));
            }
        }
    }
    report
}

/// Renders a human-readable SQL:2016 standard-feature coverage report.
pub fn render(report: &CoverageReport) -> String {
    let mut out = String::new();
    let total_features = report.features.len();
    let full_features = report
        .features
        .values()
        .filter(|s| s.total() > 0 && s.accepted == s.total())
        .count();
    let partial_features = report
        .features
        .values()
        .filter(|s| s.accepted > 0 && s.accepted < s.total())
        .count();
    let total_cases: usize = report.features.values().map(FeatureSummary::total).sum();
    let accepted_cases: usize = report.features.values().map(|s| s.accepted).sum();
    let parse_unsup_cases: usize = report.features.values().map(|s| s.parse_unsupported).sum();
    let unsup_cases: usize = report.features.values().map(|s| s.unsupported).sum();
    let fail_cases: usize = report.features.values().map(|s| s.fail).sum();

    let _ = writeln!(out, "SQL:2016 sqltest coverage report");
    let _ = writeln!(
        out,
        "features             {total_features} ({full_features} full, {partial_features} partial, {} none)",
        total_features - full_features - partial_features
    );
    let _ = writeln!(out, "cases                {total_cases}");
    let _ = writeln!(out, "  accepted           {accepted_cases}");
    let _ = writeln!(out, "  unsupported        {unsup_cases}");
    let _ = writeln!(out, "  parse unsupported  {parse_unsup_cases}");
    let _ = writeln!(out, "  fail               {fail_cases}");

    let _ = writeln!(out, "\nCovered features (full or partial):");
    for (feat, s) in &report.features {
        if s.accepted > 0 {
            let desc = report
                .descriptions
                .get(feat)
                .map_or("", std::string::String::as_str);
            let _ = writeln!(
                out,
                "  {feat:<10} {:>3}/{:<3}  {desc}",
                s.accepted,
                s.total()
            );
        }
    }

    if !report.failures.is_empty() {
        let _ = writeln!(out, "\nFailures (first 20):");
        for (feat, id, msg) in report.failures.iter().take(20) {
            let _ = writeln!(out, "  {feat} {id}: {msg}");
        }
    }

    let mut reasons: Vec<_> = report.unsupported_reasons.iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
    let _ = writeln!(out, "\nTop unsupported reasons:");
    for (reason, count) in reasons.iter().take(15) {
        let _ = writeln!(out, "  {count:>5}  {reason}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{Change, FalsifyReport, ResultSet};
    use crate::raw::RawQuery;

    #[test]
    fn parses_inline_list_multiline_and_quoted_sql() {
        let yaml = r"---
feature: E011-01
id: e011_01_01_01
sql: SELECT 1
---
feature: E021-10
id: e021_10_01_01
sql:
- CREATE TABLE t1 ( a INT,
  b TEXT )
- INSERT INTO t1 ( a, b ) VALUES ( 1, 'hi' )
- 'DROP TABLE t1 '
---
feature: F031-19
id: f031_19_01_01
sql:
- 'SELECT ''a''
  FROM t1 '
";
        let cases = parse_tests_yml(yaml).expect("parse ok");
        assert_eq!(cases.len(), 3);
        assert_eq!(cases[0].feature, "E011-01");
        assert_eq!(cases[0].sql, vec!["SELECT 1"]);
        assert_eq!(
            cases[1].sql,
            vec![
                "CREATE TABLE t1 ( a INT, b TEXT )",
                "INSERT INTO t1 ( a, b ) VALUES ( 1, 'hi' )",
                "DROP TABLE t1",
            ]
        );
        assert_eq!(cases[2].sql, vec!["SELECT 'a' FROM t1"]);
    }

    #[test]
    fn parses_features_yml_descriptions() {
        let yml = r#"# header
mandatory:
  E011: Numeric data types
  E011-02: 'REAL, DOUBLE PRECISON, and FLOAT data types'
  E061-05: "LIKE predicate: ESCAPE clause"
"#;
        let map = parse_features_yml(yml);
        assert_eq!(
            map.get("E011").map(String::as_str),
            Some("Numeric data types")
        );
        assert_eq!(
            map.get("E011-02").map(String::as_str),
            Some("REAL, DOUBLE PRECISON, and FLOAT data types")
        );
        assert_eq!(
            map.get("E061-05").map(String::as_str),
            Some("LIKE predicate: ESCAPE clause")
        );
    }

    struct OkEngine {
        resets: usize,
        changes: usize,
        queries: usize,
    }

    impl Engine for OkEngine {
        fn reset(&mut self) -> Result<(), EngineError> {
            self.resets += 1;
            Ok(())
        }
        fn apply(&mut self, _change: &Change) -> Result<(), EngineError> {
            self.changes += 1;
            Ok(())
        }
        fn query(&mut self, _query: &RawQuery) -> Result<ResultSet, EngineError> {
            self.queries += 1;
            Ok(ResultSet {
                types: vec![],
                rows: vec![],
                error_free: true,
                rewritten: false,
            })
        }
        fn falsify(
            &mut self,
            _query: &RawQuery,
            _max_rows: u64,
            _probes: Option<&[String]>,
        ) -> Result<FalsifyReport, EngineError> {
            Err(EngineError::Unsupported("unused in test".into()))
        }
    }

    #[test]
    fn runs_cases_with_isolated_catalog_and_lazy_reset() {
        let cases = vec![
            SqlTestCase {
                feature: "E011-01".into(),
                id: "c1".into(),
                sql: vec!["SELECT 1".into()],
            },
            SqlTestCase {
                feature: "E011-01".into(),
                id: "c2".into(),
                sql: vec!["CREATE TABLE t (a INT)".into(), "SELECT a FROM t".into()],
            },
            SqlTestCase {
                feature: "E011-01".into(),
                id: "c3".into(),
                sql: vec!["SELECT 2".into()],
            },
        ];
        let mut engine = OkEngine {
            resets: 0,
            changes: 0,
            queries: 0,
        };
        let report = run_suite(BTreeMap::new(), &cases, &mut engine);
        assert_eq!(report.features["E011-01"].accepted, 3);
        assert_eq!(engine.resets, 1); // only after c2 mutated state
        assert_eq!(engine.changes, 1);
        assert_eq!(engine.queries, 3);
    }
}
