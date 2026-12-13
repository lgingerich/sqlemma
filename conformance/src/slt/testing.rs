//! A stand-in engine for the crate's tests, and a whole file run on one engine.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::check::Check;
use super::cursor::Cursor;
use super::file::{FilePass, run_statements};
use super::report::FileResult;
use super::schedule::{QueryMode, run_job};
use super::suite::Record;
use crate::protocol::{
    Change, FalsifyReport, Outcome, ProbeTally, Relation, ResultSet, Value, Violation,
};
use crate::raw::{Literal, RawExpr, RawPlan, RawQuery, TypeName};
use crate::runner::{Engine, EngineError};

/// Runs a whole file on one engine as `check` does, without a schedule: its statements, then
/// its queries in order. The schedule must give the same result with any number of engines.
pub fn check_file<E: Engine>(
    records: Vec<Record>,
    cursor: &mut Cursor<E>,
    file: usize,
    exclusions: &BTreeMap<u32, String>,
) -> FileResult {
    let FilePass {
        mut result,
        log,
        jobs,
    } = run_statements(records, cursor, file, exclusions);
    for job in &jobs {
        let answer = run_job(&Check, cursor, file, &log, job);
        Check.tally(&mut result, &mut (), job, answer);
    }
    result
}

/// Holds tables of integers and logs what it is sent, as `reset`, `create t`, `drop t`,
/// `insert t` and `query t` (or `query` without a table).
///
/// An insert stores the first value of each `VALUES` row; a query of a scanned table answers its
/// values as one integer column, and any other query one row holding `1`. A table named `real*`
/// is unsupported, `bad` fails to be created, `huge` exceeds the resource guard on queries and
/// inserts, and a query of `slow` times out and loses every table, as a killed runner does.
///
/// A falsification is logged as `falsify t` (or `falsify`) and reports two probes: `never`,
/// which does not fire, and `fires`, which fires once: skipped on `huge`, violated on `wrong`,
/// and holding anywhere else. `slow` times out and an unknown table fails, as for a query. A
/// request naming probes reports only those, and fails on a name that is neither, as the
/// runner does.
#[derive(Default)]
pub struct Fake {
    pub sent: Vec<String>,
    tables: BTreeMap<String, Vec<Value>>,
}

/// A [`Fake`] that counts, in `.1`, the queries and falsifications all its copies answered, so
/// that a test can stop a run after some of them.
pub struct Counting<'c>(pub Fake, pub &'c AtomicUsize);

impl Engine for Counting<'_> {
    fn reset(&mut self) -> Result<(), EngineError> {
        self.0.reset()
    }
    fn apply(&mut self, change: &Change) -> Result<(), EngineError> {
        self.0.apply(change)
    }
    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError> {
        self.1.fetch_add(1, Ordering::SeqCst);
        self.0.query(query)
    }
    fn falsify(
        &mut self,
        query: &RawQuery,
        max_rows: u64,
        probes: Option<&[String]>,
    ) -> Result<FalsifyReport, EngineError> {
        self.1.fetch_add(1, Ordering::SeqCst);
        self.0.falsify(query, max_rows, probes)
    }
}

/// The probes [`Fake`] knows, in its registry order.
pub const FAKE_PROBES: [&str; 2] = ["never", "fires"];

/// The table a plan scans, through the operators that keep it.
fn scanned(plan: &RawPlan) -> Option<&str> {
    match plan {
        RawPlan::Scan(table) => Some(table),
        RawPlan::Filter { input, .. }
        | RawPlan::Project { input, .. }
        | RawPlan::Distinct(input)
        | RawPlan::Limit { input, .. }
        | RawPlan::Aggregate { input, .. }
        | RawPlan::Window { input, .. } => scanned(input),
        RawPlan::Values { .. }
        | RawPlan::Join { .. }
        | RawPlan::DepJoin { .. }
        | RawPlan::SetOp { .. }
        | RawPlan::LetRel { .. }
        | RawPlan::LetRec { .. }
        | RawPlan::RelRef { .. } => None,
    }
}

impl Engine for Fake {
    fn reset(&mut self) -> Result<(), EngineError> {
        self.sent.push("reset".into());
        self.tables.clear();
        Ok(())
    }

    fn apply(&mut self, change: &Change) -> Result<(), EngineError> {
        match change {
            Change::CreateTable { name, .. } => {
                self.sent.push(format!("create {name}"));
                if name.starts_with("real") {
                    return Err(EngineError::Unsupported("type real".into()));
                }
                if name == "bad" || self.tables.contains_key(name) {
                    return Err(EngineError::Fail(format!("the fake fails {name}")));
                }
                self.tables.insert(name.clone(), Vec::new());
            }
            Change::DropTable { name } => {
                self.sent.push(format!("drop {name}"));
                self.tables.remove(name);
            }
            Change::Insert { table, query, .. } => {
                self.sent.push(format!("insert {table}"));
                if table == "huge" {
                    return Err(EngineError::TooLarge);
                }
                let Some(rows) = self.tables.get_mut(table) else {
                    return Err(EngineError::Fail(format!("unknown table {table}")));
                };
                if let RawPlan::Values { rows: values, .. } = &query.plan {
                    for row in values {
                        match row.first() {
                            Some(RawExpr::Lit(Literal::Int(n))) => rows.push(Value::Int(*n)),
                            Some(RawExpr::Lit(Literal::Int4(n))) => {
                                rows.push(Value::Int(i64::from(*n)));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn query(&mut self, query: &RawQuery) -> Result<ResultSet, EngineError> {
        let Some(table) = scanned(&query.plan) else {
            self.sent.push("query".into());
            return Ok(ResultSet {
                types: vec![TypeName::Int],
                rows: vec![vec![Value::Int(1)]],
                error_free: true,
                rewritten: false,
            });
        };
        self.sent.push(format!("query {table}"));
        if table == "slow" {
            self.tables.clear();
            return Err(EngineError::Timeout);
        }
        if table == "huge" {
            return Err(EngineError::TooLarge);
        }
        let Some(values) = self.tables.get(table) else {
            return Err(EngineError::Fail(format!("unknown table {table}")));
        };
        let rows = values.iter().map(|v| vec![v.clone()]).collect();
        Ok(ResultSet {
            types: vec![TypeName::Int],
            rows,
            error_free: true,
            rewritten: false,
        })
    }

    fn falsify(
        &mut self,
        query: &RawQuery,
        _: u64,
        probes: Option<&[String]>,
    ) -> Result<FalsifyReport, EngineError> {
        let table = scanned(&query.plan);
        self.sent
            .push(table.map_or_else(|| "falsify".to_owned(), |t| format!("falsify {t}")));
        if let Some(name) = probes
            .into_iter()
            .flatten()
            .find(|n| !FAKE_PROBES.contains(&n.as_str()))
        {
            return Err(EngineError::Fail(format!("unknown probe {name}")));
        }
        if let Some(table) = table {
            if table == "slow" {
                self.tables.clear();
                return Err(EngineError::Timeout);
            }
            if table != "huge" && !self.tables.contains_key(table) {
                return Err(EngineError::Fail(format!("unknown table {table}")));
            }
        }
        let tally = |name: &str, relation, (checked, skipped, violated)| ProbeTally {
            name: name.into(),
            relation,
            checked,
            skipped,
            violated,
        };
        let fires = match table {
            Some("huge") => (0, 1, 0),
            Some("wrong") => (1, 0, 1),
            Some(_) | None => (1, 0, 0),
        };
        let selected = |name: &str| probes.is_none_or(|names| names.iter().any(|n| n == name));
        let violations = if fires.2 > 0 && selected("fires") {
            vec![Violation {
                probe: "fires".into(),
                relation: Relation::RefinesRemoveErr,
                node: 1,
                original: Outcome::Rows {
                    count: 1,
                    sample: vec![vec![Value::Int(1)]],
                },
                rewritten: Outcome::Error(()),
            }]
        } else {
            vec![]
        };
        let all = [
            tally("never", Relation::Equiv, (0, 0, 0)),
            tally("fires", Relation::RefinesRemoveErr, fires),
        ];
        Ok(FalsifyReport {
            probes: all.into_iter().filter(|t| selected(&t.name)).collect(),
            violations,
        })
    }
}
