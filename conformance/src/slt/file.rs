//! The statement pass of one test file (`SPEC.md` §9.2, §9.3).
//!
//! A file runs in two passes. [`run_statements`] reads its records in order on one engine: it
//! interprets the statements, keeping the catalog and the log of changes the runner accepted,
//! and decides every record it can without the runner. What is left is a [`QueryJob`] per query
//! to run, each at its point of the log; what is done with one is the run's mode
//! (`super::schedule::QueryMode`), and `super::schedule` spreads the jobs of many files over several engines.

use std::collections::{BTreeMap, HashSet};

use sqlparser::ast::Statement;

use super::cursor::Cursor;
use super::report::{Excluded, FileResult, Status};
use super::suite::{Condition, QueryRecord, Record, RecordKind};
use crate::frontend::{
    Action, Catalog, Changes, StatementPlan, parse_statement, parse_statements, plan_statement,
    query_of,
};
use crate::protocol::Change;
use crate::raw::RawQuery;
use crate::runner::Engine;
use crate::util::variant_name;

/// The `sqllogictest` engine name this harness validates (`SPEC.md` §5, §9.2).
const ENGINE: &str = "postgresql";

/// The hash threshold when a file sets none, as in SQLite's `sqllogictest.c`.
const DEFAULT_HASH_THRESHOLD: u64 = 8;

/// A query record left to run once the file's statements have run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryJob {
    pub line: u32,
    pub record: QueryRecord,
    /// The hash threshold in force at the record.
    pub threshold: u64,
    pub query: RawQuery,
    /// The length of the file's log when the record was reached: the query sees the tables
    /// after that many changes.
    pub log_len: usize,
}

/// A file after its statements ran.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FilePass {
    /// The statuses of every record decided so far: all but the jobs.
    pub result: FileResult,
    /// The changes the runner accepted, in order.
    pub log: Vec<Change>,
    pub jobs: Vec<QueryJob>,
}

/// Whether a record guarded by `conditions` runs on [`ENGINE`], following `sqllogictest.c`.
fn applies_to_engine(conditions: &[Condition]) -> bool {
    conditions.iter().all(|c| {
        let matches = c.engine.eq_ignore_ascii_case(ENGINE);
        if c.only { matches } else { !matches }
    })
}

/// A file's work as counted before it runs, without a runner: its query records and its
/// statement records that apply to PostgreSQL. A progress estimate and the order of a
/// falsification run are computed from it; no result depends on it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    pub queries: u64,
    pub statements: u64,
}

impl Work {
    /// The work of a file's records (an applicable `halt` is not followed: an estimate).
    pub fn of(records: &[Record]) -> Work {
        let mut work = Work::default();
        for record in records.iter().filter(|r| applies_to_engine(&r.conditions)) {
            match record.kind {
                RecordKind::Query(_) => work.queries += 1,
                RecordKind::Statement { .. } => work.statements += 1,
                RecordKind::HashThreshold(_) | RecordKind::Halt => {}
            }
        }
        work
    }

    /// A deterministic guess at the cost of falsifying the file, for ordering only: its queries
    /// times its statements, which are mostly the inserts that size its tables.
    pub fn cost(self) -> u64 {
        self.queries
            .saturating_mul(self.statements.saturating_add(1))
    }
}

/// What to do with a record, decided from the record alone.
enum Disposition {
    SetThreshold(u64),
    /// A `halt` that applies to [`ENGINE`]: the file ends here.
    Stop,
    /// A directive (`hash-threshold` or `halt`) skipped for [`ENGINE`].
    Ignore,
    /// A statement or query skipped for [`ENGINE`] by `skipif`/`onlyif`. Because [`ENGINE`]
    /// itself skips it, a skipped statement does not poison any table.
    OtherEngine,
    /// An applicable record listed in `exclusions.toml`, with the reason given there. An
    /// excluded statement is not applied, so it poisons what it may change.
    Excluded {
        statement: Option<String>,
        reason: String,
    },
    Statement {
        sql: String,
        expect_ok: bool,
    },
    Query(QueryRecord),
}

/// The disposition of `record`; `excluded` is the reason `exclusions.toml` gives for it, if it
/// lists the record.
fn disposition(record: Record, excluded: Option<&String>) -> Disposition {
    let applies = applies_to_engine(&record.conditions);
    match (record.kind, excluded) {
        (RecordKind::HashThreshold(_) | RecordKind::Halt, _) if !applies => Disposition::Ignore,
        (RecordKind::HashThreshold(threshold), _) => Disposition::SetThreshold(threshold),
        (RecordKind::Halt, _) => Disposition::Stop,
        (RecordKind::Statement { .. } | RecordKind::Query(_), _) if !applies => {
            Disposition::OtherEngine
        }
        (RecordKind::Statement { sql, .. }, Some(reason)) => Disposition::Excluded {
            statement: Some(sql),
            reason: reason.clone(),
        },
        (RecordKind::Query(_), Some(reason)) => Disposition::Excluded {
            statement: None,
            reason: reason.clone(),
        },
        (RecordKind::Statement { sql, expect_ok }, None) => {
            Disposition::Statement { sql, expect_ok }
        }
        (RecordKind::Query(query), None) => Disposition::Query(query),
    }
}

/// The state of a file while its statements run.
struct Session<'a, E> {
    cursor: &'a mut Cursor<E>,
    file: usize,
    catalog: Catalog,
    threshold: u64,
    pass: FilePass,
}

/// Runs the statements of a file's records in order, on `cursor`'s engine; `file` identifies the
/// file to the cursor, and `exclusions` maps the lines of its excluded records to reasons.
pub fn run_statements<E: Engine>(
    records: Vec<Record>,
    cursor: &mut Cursor<E>,
    file: usize,
    exclusions: &BTreeMap<u32, String>,
) -> FilePass {
    let mut matched_exclusions = HashSet::new();
    let mut session = Session {
        cursor,
        file,
        catalog: Catalog::default(),
        threshold: DEFAULT_HASH_THRESHOLD,
        pass: FilePass::default(),
    };
    for record in records {
        let line = record.line;
        match disposition(record, exclusions.get(&line)) {
            Disposition::SetThreshold(threshold) => session.threshold = threshold,
            Disposition::Stop => break,
            Disposition::Ignore => {}
            Disposition::OtherEngine => session.pass.result.other_engine += 1,
            Disposition::Excluded { statement, reason } => {
                matched_exclusions.insert(line);
                session.pass.result.excluded.push(Excluded { line, reason });
                if let Some(sql) = statement {
                    session.poison_excluded(&sql);
                }
            }
            Disposition::Statement {
                sql,
                expect_ok: true,
            } => {
                let status = session.statement_record(&sql);
                let expected = ["statement ok".to_owned()];
                session.pass.result.tally(line, &sql, &expected, status);
            }
            // The reference engine rejected it, so its state is unchanged.
            Disposition::Statement {
                sql,
                expect_ok: false,
            } => {
                let status = Status::Unsupported("statement expected to fail".into());
                let expected = ["statement error".to_owned()];
                session.pass.result.tally(line, &sql, &expected, status);
            }
            Disposition::Query(record) => session.query(line, record),
        }
    }
    let unmatched: Vec<String> = exclusions
        .keys()
        .filter(|line| !matched_exclusions.contains(line))
        .map(u32::to_string)
        .collect();
    if !unmatched.is_empty() {
        session.pass.result.error = Some(format!(
            "exclusions match no applicable record: lines {}",
            unmatched.join(", ")
        ));
    }
    session.pass
}

impl<E: Engine> Session<'_, E> {
    /// Poisons the tables an excluded statement, which is not applied, may change in the
    /// reference engine.
    fn poison_excluded(&mut self, sql: &str) {
        match parse_statements(sql) {
            Ok(statements) => {
                for statement in &statements {
                    let StatementPlan { changes, .. } = plan_statement(&self.catalog, statement);
                    let cause = format!("excluded statement {}", variant_name(statement));
                    self.catalog.poison(&changes, &cause);
                }
            }
            Err(_) => self
                .catalog
                .poison(&Changes::Unknown, "excluded statement (unparsed)"),
        }
    }

    /// Interprets a `statement ok` record: each of its statements, in order.
    fn statement_record(&mut self, sql: &str) -> Status {
        match parse_statements(sql) {
            Ok(statements) => statements
                .iter()
                .map(|s| self.statement(s))
                .fold(Status::Pass, Status::worse),
            Err(reject) => {
                // The reference engine applied it, and what it changed is unknown.
                self.catalog
                    .poison(&Changes::Unknown, "failed statement (unparsed)");
                Status::from(reject)
            }
        }
    }

    /// Interprets one statement. A statement that is not applied poisons the tables it may
    /// change, since the reference engine applied it.
    fn statement(&mut self, statement: &Statement) -> Status {
        let StatementPlan { action, changes } = plan_statement(&self.catalog, statement);
        match action {
            Action::Apply { change, edit } => {
                if let Some(change) = change
                    && let Err(e) = self.cursor.apply(self.file, &mut self.pass.log, change)
                {
                    let status = Status::from(e);
                    self.poison(&changes, &status, statement);
                    return status;
                }
                self.catalog.apply(edit);
                Status::Pass
            }
            Action::Query(query) => {
                match self
                    .cursor
                    .request(self.file, &self.pass.log, |e| e.query(&query))
                {
                    Ok(_) => Status::Pass,
                    Err(e) => Status::from(e),
                }
            }
            Action::Skip { reject, edit } => {
                let status = Status::from(reject);
                self.poison(&changes, &status, statement);
                self.catalog.apply(edit);
                status
            }
        }
    }

    /// Poisons what a statement that ended in `status` may have changed.
    fn poison(&mut self, changes: &Changes, status: &Status, statement: &Statement) {
        let how = match status {
            Status::Pass => return,
            Status::Unsupported(_) => "unsupported",
            Status::ResourceLimit => "resource-limited",
            Status::Fail { .. } => "failed",
        };
        let cause = format!("{how} statement {}", variant_name(statement));
        self.catalog.poison(changes, &cause);
    }

    /// Translates a query record: a job to run, or its status if that is already decided.
    fn query(&mut self, line: u32, record: QueryRecord) {
        let query = parse_statement(&record.sql).and_then(|s| query_of(&self.catalog, &s));
        match query {
            Ok(query) => self.pass.jobs.push(QueryJob {
                line,
                record,
                threshold: self.threshold,
                query,
                log_len: self.pass.log.len(),
            }),
            Err(reject) => {
                let result = &mut self.pass.result;
                result.tally(line, &record.sql, &record.expected, Status::from(reject));
            }
        }
    }
}

impl QueryJob {
    /// The part of the file's log `log` the job's query sees.
    pub fn log<'a>(&self, log: &'a [Change]) -> &'a [Change] {
        log.get(..self.log_len).unwrap_or(log)
    }
}

#[cfg(test)]
mod tests {
    use super::super::report::FailKind;
    use super::super::suite::parse;
    use super::super::testing::{Fake, check_file};
    use super::*;

    fn run_with(text: &str, exclusions: &BTreeMap<u32, String>) -> (FileResult, Vec<String>) {
        let records = parse(text).unwrap();
        let mut cursor = Cursor::new(Fake::default());
        let result = check_file(records, &mut cursor, 0, exclusions);
        (result, cursor.into_engine().sent)
    }

    fn run(text: &str) -> (FileResult, Vec<String>) {
        run_with(text, &BTreeMap::new())
    }

    fn reasons(result: &FileResult) -> Vec<(&str, u64)> {
        result
            .unsupported
            .iter()
            .map(|(r, n)| (r.as_str(), *n))
            .collect()
    }

    fn fails(result: &FileResult) -> Vec<(u32, &str)> {
        result
            .fails
            .iter()
            .map(|f| (f.line, f.reason.as_str()))
            .collect()
    }

    const TABLES: &str = "statement ok\nCREATE TABLE t1(a INTEGER)\n\n\
                          statement ok\nCREATE TABLE t2(a INTEGER)\n\n\
                          statement ok\nINSERT INTO t1 VALUES (1)\n\n";

    #[test]
    fn interpreted_statements_and_queries_pass() {
        let (result, sent) = run(&format!(
            "{TABLES}query I nosort\nSELECT a FROM t1\n----\n1\n\nstatement ok\nCREATE INDEX i ON t1(a)\n\n\
             statement ok\nDROP TABLE t2\n"
        ));
        assert_eq!(result.pass, 6, "{result:?}");
        assert_eq!(result.fails, vec![]);
        assert_eq!(
            sent,
            [
                "reset",
                "create t1",
                "create t2",
                "insert t1",
                "drop t2",
                "reset",
                "create t1",
                "create t2",
                "insert t1",
                "query t1"
            ],
            "statements run first, then the query at its point of the log, before the drop"
        );
    }

    #[test]
    fn a_query_sees_the_tables_as_of_its_record() {
        let (result, sent) = run(&format!(
            "{TABLES}query I nosort\nSELECT a FROM t1\n----\n1\n\n\
             statement ok\nINSERT INTO t1 VALUES (2)\n\n\
             query I nosort\nSELECT a FROM t1\n----\n1\n2\n"
        ));
        assert_eq!((result.pass, fails(&result)), (6, vec![]), "{result:?}");
        assert_eq!(
            sent,
            [
                "reset",
                "create t1",
                "create t2",
                "insert t1",
                "insert t1",
                "reset",
                "create t1",
                "create t2",
                "insert t1",
                "query t1",
                "insert t1",
                "query t1"
            ]
        );
    }

    #[test]
    fn an_unsupported_statement_poisons_its_table() {
        let (result, _) = run(&format!(
            "{TABLES}statement ok\nUPDATE t1 SET a = 2\n\n\
             query I nosort\nSELECT a FROM t1\n----\n2\n\n\
             query I nosort\nSELECT a FROM t2\n----\n"
        ));
        assert_eq!(
            reasons(&result),
            vec![
                ("statement Update", 1),
                ("table changed by unsupported statement Update", 1)
            ]
        );
        assert_eq!(result.pass, 4);
    }

    #[test]
    fn a_runner_unsupported_create_poisons_its_table() {
        let (result, sent) = run("statement ok\nCREATE TABLE real1(a FLOAT)\n\n\
             statement ok\nINSERT INTO real1 VALUES (1)\n\n\
             query I nosort\nSELECT a FROM real1\n----\n1\n");
        assert_eq!(
            reasons(&result),
            vec![
                ("table changed by unsupported statement CreateTable", 2),
                ("type real", 1)
            ]
        );
        assert_eq!(sent, ["reset", "create real1"], "only the create is sent");
    }

    #[test]
    fn postgresql_conditions_select_records_and_skipped_statements_do_not_poison() {
        let (result, _) = run(&format!(
            "{TABLES}onlyif mysql\nstatement ok\nINSERT INTO t1 VALUES (2)\n\n\
             skipif postgresql\nstatement ok\nINSERT INTO t1 VALUES (3)\n\n\
             skipif mysql\nquery I nosort\nSELECT a FROM t1\n----\n1\n\n\
             onlyif postgresql\nquery I nosort\nSELECT a FROM t2\n----\n\n\
             skipif sqlite\nquery I nosort\nSELECT a FROM t1\n----\n1\n\n\
             onlyif sqlite\nquery I nosort\nSELECT a FROM t1\n----\n99\n"
        ));
        assert_eq!(
            (result.pass, result.other_engine, fails(&result)),
            (6, 3, vec![]),
            "{result:?}"
        );
        assert_eq!(reasons(&result), vec![]);
    }

    #[test]
    fn excluded_records_keep_their_reason_and_an_unmatched_exclusion_is_an_error() {
        let text = format!("{TABLES}query I nosort\nSELECT a FROM t1\n----\n1\n");
        let excluded = BTreeMap::from([(10, "why".to_owned())]);
        let (result, _) = run_with(&text, &excluded);
        let why = Excluded {
            line: 10,
            reason: "why".into(),
        };
        assert_eq!(
            (result.pass, result.excluded, result.error),
            (3, vec![why], None)
        );
        let excluded = BTreeMap::from([(11, "why".to_owned())]);
        let (result, _) = run_with(&text, &excluded);
        assert_eq!(
            result.error.as_deref(),
            Some("exclusions match no applicable record: lines 11")
        );
    }

    #[test]
    fn statement_error_is_never_applied() {
        let (result, sent) = run("statement error\nCREATE TABLE t1(a INTEGER)\n\n");
        assert_eq!(reasons(&result), vec![("statement expected to fail", 1)]);
        assert_eq!(sent, Vec::<String>::new());
    }

    #[test]
    fn an_unconditional_halt_ends_the_file() {
        let (result, _) = run("query I nosort\nSELECT 1\n----\n1\n\nhalt\n\n\
             query I nosort\nSELECT 1\n----\n1\n");
        assert_eq!((result.pass, result.other_engine), (1, 0));
    }

    #[test]
    fn conditional_halt_is_evaluated_for_postgresql() {
        // `onlyif mssql` + `halt` is skipped for PostgreSQL; `skipif sqlite` + `halt` fires.
        let (result, sent) = run(&format!(
            "{TABLES}onlyif mssql\nhalt\n\nquery I nosort\nSELECT a FROM t1\n----\n1\n\n\
             statement ok\nINSERT INTO t1 VALUES (2)\n\n\
             skipif sqlite\nhalt\n\nquery I nosort\nSELECT a FROM t2\n----\n99\n"
        ));
        assert_eq!(
            (result.pass, result.other_engine, fails(&result)),
            (5, 0, vec![]),
            "{result:?}"
        );
        assert!(
            !sent.iter().any(|r| r == "query t2"),
            "the query after `skipif sqlite; halt` never runs: {sent:?}"
        );
    }

    #[test]
    fn wrong_results_and_unknown_names_fail() {
        let (result, _) = run(&format!(
            "{TABLES}query I nosort\nSELECT a FROM t1\n----\n2\n\n\
             query I nosort\nSELECT z FROM t1\n----\n1\n"
        ));
        assert_eq!(
            fails(&result),
            vec![(10, "wrong result"), (15, "unknown column z")]
        );
        assert_eq!(
            result.fails.first().map(|f| f.actual.clone()),
            Some(vec!["1".to_owned()])
        );
    }

    #[test]
    fn a_statement_record_runs_each_of_its_statements_in_order() {
        let (result, sent) = run("statement ok\nCREATE TABLE t1(a INTEGER);\n\
             INSERT INTO t1 VALUES (1);\nCREATE INDEX i ON t1(a)\n\n\
             query I nosort\nSELECT a FROM t1\n----\n1\n");
        assert_eq!((result.pass, result.fails.clone()), (2, vec![]));
        assert_eq!(sent, ["reset", "create t1", "insert t1", "query t1"]);
    }

    #[test]
    fn a_failed_statement_poisons_its_table() {
        let (result, _) = run(&format!(
            "{TABLES}statement ok\nINSERT INTO t1 SELECT z FROM t1\n\n\
             query I nosort\nSELECT a FROM t1\n----\n1\n"
        ));
        assert_eq!(fails(&result), vec![(10, "unknown column z")]);
        assert_eq!(
            reasons(&result),
            vec![("table changed by failed statement Insert", 1)]
        );
    }

    #[test]
    fn a_statement_the_runner_fails_is_reported_and_poisons() {
        let (result, _) = run("statement ok\nCREATE TABLE bad(a INTEGER)\n\n\
             query I nosort\nSELECT a FROM bad\n----\n");
        assert_eq!(fails(&result), vec![(1, "the fake fails bad")]);
        assert_eq!(
            reasons(&result),
            vec![("table changed by failed statement CreateTable", 1)]
        );
    }

    #[test]
    fn resource_limit_is_counted_apart_from_fails_and_poisons_statements() {
        let (result, _) = run("statement ok\nCREATE TABLE huge(a INTEGER)\n\n\
             query I nosort\nSELECT a FROM huge\n----\n\n\
             statement ok\nINSERT INTO huge VALUES (1)\n\n\
             query I nosort\nSELECT a FROM huge\n----\n1\n");
        assert_eq!(
            (result.pass, result.resource_limit, fails(&result)),
            (1, 2, vec![])
        );
        assert_eq!(
            reasons(&result),
            vec![("table changed by resource-limited statement Insert", 1)]
        );
    }

    #[test]
    fn a_timed_out_query_fails_and_the_next_one_replays_the_log() {
        let (result, sent) = run("statement ok\nCREATE TABLE slow(a INTEGER)\n\n\
             statement ok\nCREATE TABLE t1(a INTEGER)\n\n\
             query I nosort\nSELECT a FROM slow\n----\n\n\
             query I nosort\nSELECT a FROM t1\n----\n");
        assert_eq!(fails(&result), vec![(7, "timeout")]);
        assert_eq!(
            result.fails.first().map(|f| f.kind),
            Some(FailKind::Timeout)
        );
        assert_eq!(result.pass, 3);
        assert_eq!(
            sent,
            [
                "reset",
                "create slow",
                "create t1",
                "query slow",
                "reset",
                "create slow",
                "create t1",
                "query t1"
            ]
        );
    }

    #[test]
    fn a_statement_record_reports_its_worst_statement() {
        let (result, _) = run(
            "statement ok\nCREATE TABLE t1(a INTEGER);\nUPDATE t1 SET a = 2\n\n\
             statement ok\nUPDATE t1 SET a = 3;\nINSERT INTO t9 VALUES (1)\n\n\
             query I nosort\nSELECT a FROM t1\n----\n3\n",
        );
        assert_eq!(
            reasons(&result),
            vec![
                ("statement Update", 1),
                ("table changed by unsupported statement Update", 1)
            ]
        );
        let lines: Vec<_> = result.fails.iter().map(|f| f.line).collect();
        assert_eq!(
            lines,
            vec![5],
            "a fail is not hidden by an unsupported: {result:?}"
        );
    }

    #[test]
    fn hash_threshold_applies_to_later_queries() {
        let (result, _) = run("hash-threshold 0\n\nquery I nosort\nSELECT 1\n----\n1\n\n\
             hash-threshold 1\n\nquery I nosort\nSELECT 1\n----\n1\n");
        assert_eq!(result.pass, 2);
    }

    /// A short `INSERT` fills the trailing columns with `NULL` only because no table the runner
    /// holds has a `DEFAULT`: one that has is never created, and every insert into it is
    /// `unsupported`.
    #[test]
    fn a_short_insert_is_applied_unless_its_table_has_a_default() {
        let (result, sent) = run("statement ok\nCREATE TABLE t1(a INTEGER, b INTEGER)\n\n\
             statement ok\nINSERT INTO t1 VALUES (1)\n\n\
             statement ok\nCREATE TABLE d(a INTEGER, b INTEGER DEFAULT 5)\n\n\
             statement ok\nINSERT INTO d VALUES (1)\n");
        assert_eq!(result.pass, 2, "{result:?}");
        assert_eq!(
            reasons(&result),
            vec![
                ("column option Default", 1),
                ("table changed by unsupported statement CreateTable", 1)
            ]
        );
        assert_eq!(sent, ["reset", "create t1", "insert t1"]);
    }
}
