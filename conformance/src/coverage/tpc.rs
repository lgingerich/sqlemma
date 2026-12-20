//! TPC-H and TPC-DS front-end coverage report over `testdata/lingo-db` (`SPEC.md` §9.1).
//!
//! The pinned `lingo-db` repository holds each benchmark's queries as one file per query under
//! `resources/sql/<benchmark>/` (`1.sql`, ..., with TPC-DS's two-part queries 14, 23, 24 and 39
//! as `14a.sql` and `14b.sql` and so on) next to an `initialize.sql` that creates the tables and
//! loads their data. Like `sqltest`, this report runs every query through the front end and
//! `sqlemma-run` and counts how many are representable, with the `unsupported` reasons of the
//! rest. It loads no data and compares no answers: of `initialize.sql` only the `CREATE TABLE`
//! statements are run, and each query is evaluated over the empty tables, which checks that its
//! plan is accepted and runs. It never reads or writes `baseline.toml`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use sqlparser::ast::Statement;
use thiserror::Error;

use crate::frontend::{Action, Catalog, Reject, parse_statements, plan_statement};
use crate::protocol::Change;
use crate::runner::{Engine, EngineError};
use crate::util::variant_name;

/// The benchmarks the report covers: display name and directory under the source root.
pub const BENCHMARKS: [(&str, &str); 2] = [
    ("TPC-H", "resources/sql/tpch"),
    ("TPC-DS", "resources/sql/tpcds"),
];

/// The setup script of a benchmark directory: it creates the tables and loads their data.
const SETUP_FILE: &str = "initialize.sql";

#[derive(Debug, Error)]
pub enum TpcError {
    #[error("cannot read {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
    #[error("{0}: no query files")]
    NoQueries(String),
    #[error("{path}: setup script does not parse: {message}")]
    Setup { path: String, message: String },
}

fn io_error(path: &Path) -> impl FnOnce(std::io::Error) -> TpcError {
    let path = path.display().to_string();
    move |source| TpcError::Io { path, source }
}

/// One benchmark's setup script and queries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workload {
    pub name: String,
    /// The statements of `initialize.sql`.
    pub setup: Vec<Statement>,
    /// Each query file's name without `.sql`, and its SQL, in query order.
    pub queries: Vec<(String, String)>,
}

/// The order of query file names: by leading number, then by the rest (`14a` before `14b`
/// before `15`); names without a number last, by name.
fn query_order(name: &str) -> (u64, String) {
    let digits: String = name.chars().take_while(char::is_ascii_digit).collect();
    let number = digits.parse().unwrap_or(u64::MAX);
    (number, name.to_owned())
}

/// Loads the benchmark `name` from `dir`: its setup script, parsed, and its query files.
pub fn load(name: &str, dir: &Path) -> Result<Workload, TpcError> {
    let setup_path = dir.join(SETUP_FILE);
    let setup_sql = fs::read_to_string(&setup_path).map_err(io_error(&setup_path))?;
    let setup = parse_statements(&setup_sql).map_err(|reject| TpcError::Setup {
        path: setup_path.display().to_string(),
        message: reject_message(&reject),
    })?;
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    for entry in fs::read_dir(dir).map_err(io_error(dir))? {
        let path = entry.map_err(io_error(dir))?.path();
        let Some(file_name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if file_name == SETUP_FILE {
            continue;
        }
        if let Some(stem) = file_name.strip_suffix(".sql") {
            files.push((stem.to_owned(), path.clone()));
        }
    }
    if files.is_empty() {
        return Err(TpcError::NoQueries(dir.display().to_string()));
    }
    files.sort_by_cached_key(|(stem, _)| query_order(stem));
    let mut queries = Vec::with_capacity(files.len());
    for (stem, path) in files {
        let sql = fs::read_to_string(&path).map_err(io_error(&path))?;
        queries.push((stem, sql));
    }
    Ok(Workload {
        name: name.to_owned(),
        setup,
        queries,
    })
}

fn reject_message(reject: &Reject) -> String {
    match reject {
        Reject::Unsupported(reason) => format!("unsupported: {reason}"),
        Reject::Fail(message) => message.clone(),
    }
}

/// How one query finished.
#[derive(Clone, Debug, PartialEq, Eq)]
enum QueryOutcome {
    /// Parsed, translated, and evaluated cleanly over the empty tables.
    Representable,
    /// Parsed, translated, and executed, raising a SQL runtime error on empty tables
    /// (e.g. `count(*) / count(*)` dividing `0 / 0`). Kept distinct from `Representable`
    /// so empty-table runtime errors are visible in coverage reports.
    RuntimeError,
    /// `sqlparser`'s PostgreSQL dialect does not parse it.
    ParseUnsupported(String),
    /// It uses a construct outside `sqlemma`'s current stage, or reads a table that does.
    Unsupported(String),
    /// A supported construct failed in the front end or the runner: a finding.
    Fail(String),
}

/// One benchmark's coverage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BenchmarkReport {
    name: String,
    /// Each table the setup script creates, and why it is not representable, if it is not.
    tables: Vec<(String, Option<String>)>,
    /// Setup statements not run, by statement kind: data loading and engine settings.
    setup_skipped: BTreeMap<String, usize>,
    /// Each query's outcome, in query order.
    queries: Vec<(String, QueryOutcome)>,
}

impl BenchmarkReport {
    fn count(&self, pred: impl Fn(&QueryOutcome) -> bool) -> usize {
        self.queries.iter().filter(|(_, o)| pred(o)).count()
    }

    fn representable(&self) -> usize {
        self.count(|o| matches!(o, QueryOutcome::Representable))
    }

    fn runtime_errors(&self) -> usize {
        self.count(|o| matches!(o, QueryOutcome::RuntimeError))
    }

    pub fn fails(&self) -> usize {
        self.count(|o| matches!(o, QueryOutcome::Fail(_)))
    }

    /// The `unsupported` reasons, parse errors as one, with their query counts.
    fn reasons(&self) -> BTreeMap<String, usize> {
        let mut out = BTreeMap::new();
        for (_, outcome) in &self.queries {
            let reason = match outcome {
                QueryOutcome::ParseUnsupported(_) => "sqlparser parse error".to_owned(),
                QueryOutcome::Unsupported(reason) => reason.clone(),
                QueryOutcome::Representable
                | QueryOutcome::RuntimeError
                | QueryOutcome::Fail(_) => continue,
            };
            *out.entry(reason).or_default() += 1;
        }
        out
    }
}

fn classify_engine_error(err: EngineError) -> QueryOutcome {
    match err {
        EngineError::RuntimeError => QueryOutcome::RuntimeError,
        EngineError::Unsupported(r) => QueryOutcome::Unsupported(r),
        EngineError::TooLarge
        | EngineError::Fail(_)
        | EngineError::Timeout
        | EngineError::Crashed(_)
        | EngineError::Malformed(_)
        | EngineError::Spawn(_) => QueryOutcome::Fail(err.to_string()),
    }
}

fn reject_outcome(reject: Reject) -> QueryOutcome {
    match reject {
        Reject::Unsupported(reason) => QueryOutcome::Unsupported(reason),
        Reject::Fail(message) => QueryOutcome::Fail(message),
    }
}

/// Creates the tables of `setup` in `engine` and `catalog`, and returns the changes sent. A
/// table whose `CREATE TABLE` is not representable is poisoned in the catalog with the reason, so
/// that every query reading it is `unsupported` with that reason. Every other statement is
/// skipped and counted.
fn create_tables<E: Engine>(
    setup: &[Statement],
    engine: &mut E,
    catalog: &mut Catalog,
    report: &mut BenchmarkReport,
) -> Vec<Change> {
    let mut sent = Vec::new();
    for statement in setup {
        let Statement::CreateTable(create) = statement else {
            *report
                .setup_skipped
                .entry(variant_name(statement))
                .or_default() += 1;
            continue;
        };
        let name = create.name.to_string();
        let plan = plan_statement(catalog, statement);
        let problem = match plan.action {
            Action::Apply { change, edit } => {
                let applied = match change {
                    None => Ok(()),
                    Some(ch) => engine.apply(&ch).map(|()| sent.push(ch)),
                };
                match applied {
                    Ok(()) => {
                        catalog.apply(edit);
                        None
                    }
                    Err(err) => Some(err.to_string()),
                }
            }
            Action::Query(_) => Some("planned as a query".to_owned()),
            Action::Skip { reject, edit } => {
                catalog.apply(edit);
                Some(reject_message(&reject))
            }
        };
        if let Some(reason) = &problem {
            catalog.poison(&plan.changes, &format!("CREATE TABLE ({reason})"));
        }
        report.tables.push((name, problem));
    }
    sent
}

/// Runs one query file: every statement must be a query that the front end translates and the
/// runner evaluates. Also whether the runner lost its tables.
fn run_query<E: Engine>(sql: &str, catalog: &Catalog, engine: &mut E) -> (QueryOutcome, bool) {
    let statements = match parse_statements(sql) {
        Ok(s) => s,
        Err(Reject::Fail(msg)) if msg.starts_with("parse error:") => {
            return (QueryOutcome::ParseUnsupported(msg), false);
        }
        Err(reject) => return (reject_outcome(reject), false),
    };
    for statement in &statements {
        match plan_statement(catalog, statement).action {
            Action::Query(raw) => {
                if let Err(e) = engine.query(&raw) {
                    let lost = e.loses_state();
                    return (classify_engine_error(e), lost);
                }
            }
            Action::Apply { .. } => {
                let message = format!(
                    "query file holds a statement {} that changes tables",
                    variant_name(statement)
                );
                return (QueryOutcome::Fail(message), false);
            }
            Action::Skip { reject, .. } => return (reject_outcome(reject), false),
        }
    }
    (QueryOutcome::Representable, false)
}

/// Resets `engine` and sends `changes` again, after an error that lost the runner's tables.
fn restore<E: Engine>(engine: &mut E, changes: &[Change]) -> Result<(), EngineError> {
    engine.reset()?;
    changes.iter().try_for_each(|ch| engine.apply(ch))
}

/// Runs one benchmark: creates its tables in a reset `engine`, then runs each query.
pub fn run_benchmark<E: Engine>(workload: &Workload, engine: &mut E) -> BenchmarkReport {
    let mut report = BenchmarkReport {
        name: workload.name.clone(),
        ..BenchmarkReport::default()
    };
    if let Err(e) = engine.reset() {
        report.queries = workload
            .queries
            .iter()
            .map(|(q, _)| {
                (
                    q.clone(),
                    QueryOutcome::Fail(format!("runner reset failed: {e}")),
                )
            })
            .collect();
        return report;
    }
    let mut catalog = Catalog::default();
    let created = create_tables(&workload.setup, engine, &mut catalog, &mut report);
    let mut broken: Option<String> = None;
    for (query, sql) in &workload.queries {
        if let Some(cause) = &broken {
            let message = format!("runner could not be restored: {cause}");
            report
                .queries
                .push((query.clone(), QueryOutcome::Fail(message)));
            continue;
        }
        let (outcome, lost) = run_query(sql, &catalog, engine);
        report.queries.push((query.clone(), outcome));
        if lost && let Err(e) = restore(engine, &created) {
            broken = Some(e.to_string());
        }
    }
    report
}

/// Renders the coverage report of every benchmark.
pub fn render(reports: &[BenchmarkReport], source: &str) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "TPC coverage report ({source})");
    for report in reports {
        let total = report.queries.len();
        let parse = report.count(|o| matches!(o, QueryOutcome::ParseUnsupported(_)));
        let unsupported = report.count(|o| matches!(o, QueryOutcome::Unsupported(_)));
        let _ = writeln!(out, "\n{}", report.name);
        let _ = writeln!(out, "  queries              {total}");
        let _ = writeln!(out, "    representable      {}", report.representable());
        let _ = writeln!(out, "    runtime error      {}", report.runtime_errors());
        let _ = writeln!(out, "    unsupported        {unsupported}");
        let _ = writeln!(out, "    parse unsupported  {parse}");
        let _ = writeln!(out, "    fail               {}", report.fails());
        let usable = report.tables.iter().filter(|(_, p)| p.is_none()).count();
        let _ = writeln!(
            out,
            "  tables               {} ({usable} representable)",
            report.tables.len()
        );
        for (table, problem) in &report.tables {
            if let Some(reason) = problem {
                let _ = writeln!(out, "    {table:<24} {reason}");
            }
        }
        for (kind, count) in &report.setup_skipped {
            let _ = writeln!(
                out,
                "  setup not run        {count} {kind} (no data is loaded, no option set)"
            );
        }
        let mut reasons: Vec<_> = report.reasons().into_iter().collect();
        reasons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let _ = writeln!(out, "  unsupported by reason:");
        for (reason, count) in &reasons {
            let _ = writeln!(out, "    {count:>5}  {reason}");
        }
        let representable: Vec<&str> = report
            .queries
            .iter()
            .filter(|(_, o)| matches!(o, QueryOutcome::Representable))
            .map(|(q, _)| q.as_str())
            .collect();
        if !representable.is_empty() {
            let _ = writeln!(out, "  representable: {}", representable.join(" "));
        }
        let runtime_errors: Vec<&str> = report
            .queries
            .iter()
            .filter(|(_, o)| matches!(o, QueryOutcome::RuntimeError))
            .map(|(q, _)| q.as_str())
            .collect();
        if !runtime_errors.is_empty() {
            let _ = writeln!(out, "  runtime error: {}", runtime_errors.join(" "));
        }
        for (query, outcome) in &report.queries {
            if let QueryOutcome::Fail(message) = outcome {
                let _ = writeln!(out, "  FAIL {query}: {message}");
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{FalsifyReport, ResultSet};
    use crate::raw::RawQuery;

    #[test]
    fn orders_query_files_by_number_then_part() {
        let mut names = vec!["10", "2", "14b", "1", "14a", "x"];
        names.sort_by_cached_key(|n| query_order(n));
        assert_eq!(names, vec!["1", "2", "10", "14a", "14b", "x"]);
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

    fn workload(setup: &str, queries: &[(&str, &str)]) -> Workload {
        Workload {
            name: "T".into(),
            setup: parse_statements(setup).unwrap_or_default(),
            queries: queries
                .iter()
                .map(|(q, s)| ((*q).to_owned(), (*s).to_owned()))
                .collect(),
        }
    }

    #[test]
    fn creates_tables_skips_loading_and_poisons_unrepresentable_tables() {
        let w = workload(
            "create table a (x integer not null);\n\
             create table b (y bytea);\n\
             copy a from 'a.tbl' delimiter '|';",
            &[
                ("1", "select x from a"),
                ("2", "select y from b"),
                ("3", "select x from a where"),
                ("4", "select z from a"),
            ],
        );
        let mut engine = OkEngine {
            resets: 0,
            changes: 0,
            queries: 0,
        };
        let report = run_benchmark(&w, &mut engine);
        assert_eq!(engine.resets, 1);
        assert_eq!(engine.changes, 1, "only the representable table is created");
        assert_eq!(engine.queries, 1, "only the representable query is run");
        assert_eq!(report.tables.len(), 2);
        assert!(report.tables.first().is_some_and(|(_, p)| p.is_none()));
        assert!(report.tables.get(1).is_some_and(|(_, p)| p.is_some()));
        assert_eq!(report.setup_skipped.get("Copy"), Some(&1));
        let outcomes: Vec<&QueryOutcome> = report.queries.iter().map(|(_, o)| o).collect();
        assert!(matches!(
            outcomes.first(),
            Some(QueryOutcome::Representable)
        ));
        assert!(
            matches!(outcomes.get(1), Some(QueryOutcome::Unsupported(r)) if r.contains("CREATE TABLE")),
            "{outcomes:?}"
        );
        assert!(matches!(
            outcomes.get(2),
            Some(QueryOutcome::ParseUnsupported(_))
        ));
        assert!(matches!(outcomes.get(3), Some(QueryOutcome::Fail(_))));
        assert_eq!(report.representable(), 1);
        assert_eq!(report.fails(), 1);
        assert_eq!(report.reasons().values().sum::<usize>(), 2);
    }

    #[test]
    fn runtime_error_on_empty_tables_is_reported_separately_from_representable() {
        assert_eq!(
            classify_engine_error(EngineError::RuntimeError),
            QueryOutcome::RuntimeError
        );
        let report = BenchmarkReport {
            name: "T".into(),
            tables: vec![("a".into(), None)],
            setup_skipped: BTreeMap::new(),
            queries: vec![
                ("1".into(), QueryOutcome::Representable),
                ("2".into(), QueryOutcome::RuntimeError),
            ],
        };
        assert_eq!(report.representable(), 1);
        assert_eq!(report.runtime_errors(), 1);
        assert_eq!(report.fails(), 0);
        let rendered = render(&[report], "test");
        assert!(
            rendered.contains("    representable      1\n"),
            "{rendered}"
        );
        assert!(
            rendered.contains("    runtime error      1\n"),
            "{rendered}"
        );
        assert!(rendered.contains("  runtime error: 2\n"), "{rendered}");
    }
}
