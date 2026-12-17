//! The wire contract with the real runner: every request, plan, expression, operator, literal
//! and type name this crate can serialize is sent to the built `.lake/build/bin/sqlemma-run`,
//! and its decoded answer is checked exactly, except a falsification report, whose probes are
//! the runner's own registry and are checked for structure only. A shape the two sides disagree
//! on would come back as a `malformed request` fail, which no assertion here accepts, and a
//! runner of another protocol version is refused before any request.
//!
//! The runner must be built first (`lake build`); without it these tests fail.

#![cfg(test)]

use std::time::Duration;

use conformance::protocol::{Change, FalsifyReport, RawConstraint, Relation, ResultSet, Value};
use conformance::raw::{
    AggOp, DepJoinKind, IntervalParts, JoinKind, Literal, Operator, Quant, RawAggCall, RawExpr,
    RawPlan, RawQuery, ScalarMode, SetOpKind, SortKey, TypeName,
};
use conformance::runner::{Engine, EngineError, EquivOutcome, Runner, default_program};

/// A client of the built runner, with the given row bound.
fn runner_with(max_rows: Option<u64>) -> Runner {
    let program = default_program();
    assert!(
        program.is_file(),
        "{} is missing: build it with `lake build sqlemma-run` before `cargo test`",
        program.display()
    );
    Runner::new(program, Duration::from_secs(30), max_rows)
}

/// A runner holding `t(int, text, bool)` with rows `(1, 'a', TRUE)` and `(2, NULL, NULL)`,
/// inserted through a permuted column list.
fn runner_with_t() -> Runner {
    let mut runner = runner_with(None);
    runner
        .apply(&Change::CreateTable {
            name: "t".into(),
            columns: vec![TypeName::Int, TypeName::Text, TypeName::Bool],
        })
        .unwrap();
    runner
        .apply(&Change::Insert {
            table: "t".into(),
            columns: vec![2, 0, 1],
            query: query(
                RawPlan::Values {
                    arity: 3,
                    rows: vec![
                        vec![boolean(true), int(1), text("a")],
                        vec![NULL, int(2), NULL],
                    ],
                },
                3,
            ),
        })
        .unwrap();
    runner
}

fn bx<T>(x: T) -> Box<T> {
    Box::new(x)
}

fn int(n: i64) -> RawExpr {
    RawExpr::Lit(Literal::Int(n))
}

fn text(s: &str) -> RawExpr {
    RawExpr::Lit(Literal::Text(s.into()))
}

fn boolean(b: bool) -> RawExpr {
    RawExpr::Lit(Literal::Bool(b))
}

const NULL: RawExpr = RawExpr::Null(());

fn op(name: Operator, args: Vec<RawExpr>) -> RawExpr {
    RawExpr::op(name, args)
}

fn scan_t() -> RawPlan {
    RawPlan::Scan("t".into())
}

/// `SELECT exprs`, with no `FROM`.
fn select(exprs: Vec<RawExpr>) -> RawPlan {
    RawPlan::Project {
        input: bx(RawPlan::Values {
            arity: 0,
            rows: vec![vec![]],
        }),
        exprs,
    }
}

fn query(plan: RawPlan, width: usize) -> RawQuery {
    RawQuery::new(plan, width)
}

fn result(types: &[TypeName], rows: Vec<Vec<Value>>) -> ResultSet {
    ResultSet {
        types: types.to_vec(),
        rows,
        error_free: true,
        rewritten: false,
    }
}

fn result_fallible(types: &[TypeName], rows: Vec<Vec<Value>>) -> ResultSet {
    ResultSet {
        types: types.to_vec(),
        rows,
        error_free: false,
        rewritten: false,
    }
}

fn unsupported(reason: &str) -> Result<ResultSet, EngineError> {
    Err(EngineError::Unsupported(reason.into()))
}

/// Each expression form over `t`, its result type, and its value on `t`'s two rows.
fn expression_cases() -> Vec<(RawExpr, TypeName, [Value; 2])> {
    use TypeName::{Bool, Int, Text};
    use Value::Null;
    let c = RawExpr::col;
    let num = Value::Int;
    let truth = Value::Bool;
    let txt = |s: &str| Value::Text(s.into());
    let mut cases = vec![
        (op(Operator::Pos, vec![c(0)]), Int, [num(1), num(2)]),
        (op(Operator::Neg, vec![c(0)]), Int, [num(-1), num(-2)]),
        (op(Operator::Add, vec![c(0), int(1)]), Int, [num(2), num(3)]),
        (op(Operator::Sub, vec![c(0), int(1)]), Int, [num(0), num(1)]),
        (op(Operator::Mul, vec![c(0), int(3)]), Int, [num(3), num(6)]),
        (op(Operator::Div, vec![int(7), c(0)]), Int, [num(7), num(3)]),
        (op(Operator::Mod, vec![int(7), c(0)]), Int, [num(0), num(1)]),
        (
            op(Operator::Concat, vec![c(1), text("z")]),
            Text,
            [txt("az"), Null],
        ),
        (
            op(Operator::Lt, vec![c(0), int(2)]),
            Bool,
            [truth(true), truth(false)],
        ),
        (
            op(Operator::Le, vec![c(0), int(2)]),
            Bool,
            [truth(true), truth(true)],
        ),
        (
            op(Operator::Gt, vec![c(0), int(1)]),
            Bool,
            [truth(false), truth(true)],
        ),
        (
            op(Operator::Ge, vec![c(0), int(2)]),
            Bool,
            [truth(false), truth(true)],
        ),
        (
            op(Operator::Ne, vec![c(0), int(1)]),
            Bool,
            [truth(false), truth(true)],
        ),
        (
            RawExpr::And(bx(c(2)), bx(boolean(true))),
            Bool,
            [truth(true), Null],
        ),
        (
            RawExpr::Or(bx(c(2)), bx(boolean(false))),
            Bool,
            [truth(true), Null],
        ),
        (RawExpr::Not(bx(c(2))), Bool, [truth(false), Null]),
        (
            RawExpr::Ite(bx(c(2)), bx(text("y")), bx(text("n"))),
            Text,
            [txt("y"), txt("n")],
        ),
        (
            RawExpr::Coalesce(bx(c(1)), bx(text("d"))),
            Text,
            [txt("a"), txt("d")],
        ),
        (RawExpr::IsNull(bx(c(1))), Bool, [truth(false), truth(true)]),
        (
            RawExpr::Eq(bx(c(0)), bx(int(1))),
            Bool,
            [truth(true), truth(false)],
        ),
        (
            RawExpr::NotDistinct(bx(c(1)), bx(NULL)),
            Bool,
            [truth(false), truth(true)],
        ),
        (
            RawExpr::InList {
                expr: bx(c(0)),
                list: vec![int(2), NULL],
            },
            Bool,
            [Null, truth(true)],
        ),
    ];
    cases.extend(subquery_cases());
    cases.extend(like_and_substring_cases());
    cases
}

/// `LIKE`, `LIKE ... ESCAPE`, and `SUBSTRING` cases over `t`.
fn like_and_substring_cases() -> Vec<(RawExpr, TypeName, [Value; 2])> {
    use TypeName::{Bool, Text};
    use Value::Null;
    let c = RawExpr::col;
    let truth = Value::Bool;
    let txt = |s: &str| Value::Text(s.into());
    let i4 = |n: i32| RawExpr::Lit(Literal::Int4(n));
    vec![
        (
            op(Operator::Like, vec![c(1), text("a%")]),
            Bool,
            [truth(true), Null],
        ),
        (
            op(Operator::LikeEscape, vec![c(1), text("!a"), text("!")]),
            Bool,
            [truth(true), Null],
        ),
        (
            op(Operator::SubstringFrom, vec![c(1), i4(1)]),
            Text,
            [txt("a"), Null],
        ),
        (
            op(Operator::SubstringFromFor, vec![c(1), i4(1), i4(1)]),
            Text,
            [txt("a"), Null],
        ),
    ]
}

/// The subquery expressions over `t`, as `expression_cases`. Correlated: inside a node of the
/// subquery's plan, and in a quantifier's predicate, `t`'s row is depth 1; a `VALUES` row reads
/// it at depth 0.
fn subquery_cases() -> Vec<(RawExpr, TypeName, [Value; 2])> {
    use TypeName::{Bool, Int, Text};
    use Value::Null;
    let c = RawExpr::col;
    let num = Value::Int;
    let truth = Value::Bool;
    let txt = |s: &str| Value::Text(s.into());
    vec![
        (
            RawExpr::Scalar {
                mode: ScalarMode::ErrorOnMany,
                plan: bx(RawPlan::Project {
                    input: bx(RawPlan::Filter {
                        input: bx(scan_t()),
                        pred: RawExpr::Eq(bx(c(0)), bx(RawExpr::Col { depth: 1, index: 0 })),
                    }),
                    exprs: vec![c(1)],
                }),
            },
            Text,
            [txt("a"), Null],
        ),
        (
            RawExpr::Scalar {
                mode: ScalarMode::AnyRow,
                plan: bx(RawPlan::Values {
                    arity: 1,
                    rows: vec![vec![c(0)]],
                }),
            },
            Int,
            [num(1), num(2)],
        ),
        (
            RawExpr::Quant {
                quant: Quant::All,
                plan: bx(scan_t()),
                pred: bx(op(
                    Operator::Ge,
                    vec![RawExpr::Col { depth: 1, index: 0 }, c(0)],
                )),
            },
            Bool,
            [truth(false), truth(true)],
        ),
        (
            RawExpr::Quant {
                quant: Quant::Any,
                plan: bx(scan_t()),
                pred: bx(c(2)),
            },
            Bool,
            [truth(true), truth(true)],
        ),
    ]
}

/// The client asks a runner for its protocol version when it starts it, and refuses one that is
/// not `PROTOCOL_VERSION` (`tests/runner.rs`): the built runner is accepted.
#[test]
fn the_built_runner_speaks_this_protocol_version() {
    let mut runner = runner_with(None);
    assert_eq!(runner.start(), Ok(()));
    assert_eq!(
        runner.query(&query(select(vec![int(1)]), 1)),
        Ok(result(&[TypeName::Int], vec![vec![Value::Int(1)]]))
    );
}

#[test]
fn state_requests_and_type_names() {
    let mut runner = runner_with_t();
    assert_eq!(
        runner.query(&query(RawPlan::Scan("t".into()), 3)),
        Ok(result(
            &[TypeName::Int, TypeName::Text, TypeName::Bool],
            vec![
                vec![Value::Int(1), Value::Text("a".into()), Value::Bool(true)],
                vec![Value::Int(2), Value::Null, Value::Null],
            ]
        ))
    );
    runner
        .apply(&Change::CreateTable {
            name: "r".into(),
            columns: vec![
                TypeName::Int4,
                TypeName::Real,
                TypeName::Bpchar,
                TypeName::Numeric,
                TypeName::Date,
                TypeName::Time,
                TypeName::Timestamp,
                TypeName::Timestamptz,
                TypeName::Interval,
            ],
        })
        .unwrap();
    runner
        .apply(&Change::Insert {
            table: "r".into(),
            columns: vec![0, 1, 2, 3, 4, 5, 6, 7, 8],
            query: query(
                RawPlan::Values {
                    arity: 9,
                    rows: vec![vec![
                        RawExpr::Lit(Literal::Int4(7)),
                        RawExpr::Lit(Literal::Real("1.5".into())),
                        RawExpr::Lit(Literal::Bpchar("ab  ".into())),
                        RawExpr::Lit(Literal::Numeric("12.30".into())),
                        RawExpr::Lit(Literal::Date("1998-09-02".into())),
                        RawExpr::Lit(Literal::Time("24:00:00".into())),
                        RawExpr::Lit(Literal::Timestamp("2024-01-31 12:30:00".into())),
                        RawExpr::Lit(Literal::Timestamptz("2024-01-31 14:30:00+02".into())),
                        RawExpr::Lit(Literal::Interval(IntervalParts {
                            months: 0,
                            days: 90,
                            usec: 0,
                        })),
                    ]],
                },
                9,
            ),
        })
        .unwrap();
    assert_eq!(
        runner.query(&query(RawPlan::Scan("r".into()), 9)),
        Ok(result(
            &[
                TypeName::Int4,
                TypeName::Real,
                TypeName::Bpchar,
                TypeName::Numeric,
                TypeName::Date,
                TypeName::Time,
                TypeName::Timestamp,
                TypeName::Timestamptz,
                TypeName::Interval,
            ],
            vec![vec![
                Value::Int(7),
                Value::real(1.5),
                Value::Text("ab  ".into()),
                Value::numeric("12.30"),
                Value::date("1998-09-02"),
                Value::time("24:00:00"),
                Value::timestamp("2024-01-31 12:30:00"),
                Value::timestamptz("2024-01-31 12:30:00+00"),
                Value::interval(0, 90, 0),
            ]]
        ))
    );
    runner
        .apply(&Change::DropTable { name: "t".into() })
        .unwrap();
    assert_eq!(
        runner.query(&query(RawPlan::Scan("t".into()), 0)),
        Err(EngineError::Fail("unknown table t".into()))
    );
    runner
        .apply(&Change::CreateTable {
            name: "u".into(),
            columns: vec![TypeName::Int],
        })
        .unwrap();
    // A reset of a running runner is sent as a request.
    runner.reset().unwrap();
    assert_eq!(
        runner.query(&query(RawPlan::Scan("u".into()), 1)),
        Err(EngineError::Fail("unknown table u".into()))
    );
}

/// An `INSERT` without a column list into a wider table lists only the source's columns
/// (`frontend::statement`), relying on the runner to store `NULL` in the others.
#[test]
fn an_insert_stores_null_in_every_unlisted_column() {
    let mut runner = runner_with(None);
    runner
        .apply(&Change::CreateTable {
            name: "u".into(),
            columns: vec![TypeName::Int, TypeName::Text, TypeName::Bool],
        })
        .unwrap();
    let five = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(5)]],
    };
    runner
        .apply(&Change::Insert {
            table: "u".into(),
            columns: vec![0],
            query: query(five, 1),
        })
        .unwrap();
    assert_eq!(
        runner.query(&query(RawPlan::Scan("u".into()), 3)),
        Ok(result(
            &[TypeName::Int, TypeName::Text, TypeName::Bool],
            vec![vec![Value::Int(5), Value::Null, Value::Null]]
        ))
    );
}

#[test]
fn every_expression_form_and_operator() {
    let mut runner = runner_with_t();
    let cases = expression_cases();
    let types: Vec<TypeName> = cases.iter().map(|(_, ty, _)| *ty).collect();
    let rows = (0..2)
        .map(|row| {
            cases
                .iter()
                .map(|(_, _, values)| values.get(row).cloned().unwrap_or(Value::Null))
                .collect()
        })
        .collect();
    let exprs: Vec<RawExpr> = cases.into_iter().map(|(e, _, _)| e).collect();
    let width = exprs.len();
    assert_eq!(
        runner.query(&query(
            RawPlan::Project {
                input: bx(scan_t()),
                exprs
            },
            width
        )),
        Ok(result_fallible(&types, rows))
    );
}

#[test]
fn refusals_name_what_is_refused() {
    let mut runner = runner_with(None);
    let one = |e| query(select(vec![e]), 1);
    assert_eq!(
        runner.query(&one(RawExpr::Call {
            func: "add".into(),
            args: vec![int(1), int(2)],
        })),
        unsupported("function add/2")
    );
    assert_eq!(
        runner.query(&one(RawExpr::Cast {
            expr: bx(RawExpr::Lit(Literal::Real("1.5".into()))),
            ty: TypeName::Int4,
        })),
        Ok(result_fallible(
            &[TypeName::Int4],
            vec![vec![Value::Int(2)]]
        ))
    );
    assert_eq!(
        runner.query(&one(RawExpr::Cast {
            expr: bx(int(1)),
            ty: TypeName::Text,
        })),
        unsupported("cast int to text")
    );
    assert_eq!(
        runner.query(&one(op(Operator::Div, vec![int(1), int(0)]))),
        Err(EngineError::RuntimeError)
    );
    assert_eq!(
        runner.query(&one(op(Operator::Add, vec![int(i64::MAX), int(1)]))),
        Err(EngineError::RuntimeError)
    );
}

#[test]
fn every_plan_form_with_order_window_and_width() {
    let mut runner = runner_with_t();
    let c = RawExpr::col;
    let plan = RawPlan::SetOp {
        op: SetOpKind::Union,
        all: true,
        left: bx(RawPlan::Distinct(bx(RawPlan::Filter {
            input: bx(RawPlan::Join {
                kind: JoinKind::Inner,
                left: bx(scan_t()),
                right: bx(RawPlan::Values {
                    arity: 1,
                    rows: vec![vec![int(10)]],
                }),
                on: boolean(true),
            }),
            pred: op(Operator::Gt, vec![c(0), int(0)]),
        }))),
        right: bx(RawPlan::Project {
            input: bx(scan_t()),
            exprs: vec![c(0), c(1), c(2), int(20)],
        }),
    };
    let key = |col, desc, nulls_first| SortKey {
        col,
        desc,
        nulls_first,
    };
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan,
            order: vec![key(3, true, false), key(0, false, true)],
            fetch: Some(2),
            offset: 1,
            width: 1,
        }),
        Ok(result(
            &[TypeName::Int],
            vec![vec![Value::Int(2)], vec![Value::Int(1)]]
        ))
    );
}

#[test]
fn aggregate_plan_scalar_and_grouped() {
    let mut runner = runner_with_t();
    let agg_scalar = RawPlan::Aggregate {
        input: bx(scan_t()),
        group: None,
        calls: vec![
            RawAggCall {
                op: AggOp::CountStar,
                args: vec![],
                distinct: false,
                filter: None,
                order: vec![],
            },
            RawAggCall {
                op: AggOp::Count,
                args: vec![1],
                distinct: false,
                filter: None,
                order: vec![],
            },
            RawAggCall {
                op: AggOp::Min,
                args: vec![0],
                distinct: false,
                filter: None,
                order: vec![],
            },
        ],
    };
    assert_eq!(
        runner.query(&query(agg_scalar, 3)),
        Ok(result(
            &[TypeName::Int, TypeName::Int, TypeName::Int],
            vec![vec![Value::Int(2), Value::Int(1), Value::Int(1)]]
        ))
    );
    let agg_grouped = RawPlan::Aggregate {
        input: bx(scan_t()),
        group: Some(vec![0]),
        calls: vec![RawAggCall {
            op: AggOp::CountStar,
            args: vec![],
            distinct: false,
            filter: Some(2),
            order: vec![],
        }],
    };
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan: agg_grouped,
            order: vec![SortKey {
                col: 0,
                desc: false,
                nulls_first: false,
            }],
            fetch: None,
            offset: 0,
            width: 2,
        }),
        Ok(result(
            &[TypeName::Int, TypeName::Int],
            vec![
                vec![Value::Int(1), Value::Int(1)],
                vec![Value::Int(2), Value::Int(0)],
            ]
        ))
    );
}

#[test]
fn the_resource_guard_answers_too_large() {
    let mut runner = runner_with(Some(1));
    let two = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(1)], vec![int(2)]],
    };
    assert_eq!(runner.query(&query(two, 1)), Err(EngineError::TooLarge));
}

/// The `(probe, relation)` keys of a report, in its order.
fn probe_keys(report: &FalsifyReport) -> Vec<(&str, Relation)> {
    report
        .probes
        .iter()
        .map(|t| (t.name.as_str(), t.relation))
        .collect()
}

/// The registry is the runner's (`Runner/Falsify/Registry.lean`, pinned by `Tests/Falsify.lean`),
/// so this checks only the structure of what it reports, which the falsification report relies on.
#[test]
fn falsify_requests_report_every_probe() {
    let mut runner = runner_with_t();
    let c = RawExpr::col;
    // `(t ⋈ t) ⋈ t` filtered on a conjunction: the filter splits, moves into the outer join's
    // condition and below its left input, both joins commute, and the left-nested join
    // reassociates to the right.
    let plan = RawPlan::Filter {
        input: bx(RawPlan::Join {
            kind: JoinKind::Inner,
            left: bx(RawPlan::Join {
                kind: JoinKind::Inner,
                left: bx(scan_t()),
                right: bx(scan_t()),
                on: RawExpr::Eq(bx(c(0)), bx(c(3))),
            }),
            right: bx(scan_t()),
            on: boolean(true),
        }),
        pred: RawExpr::And(
            bx(op(Operator::Gt, vec![c(0), int(0)])),
            bx(RawExpr::IsNull(bx(c(1)))),
        ),
    };
    let query = query(plan, 1);
    // Every intermediate result is within 100 rows (the joins have 8), so nothing is skipped.
    let report = runner.falsify(&query, 100, None).unwrap();
    let keys = probe_keys(&report);
    let mut unique = keys.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(
        unique.len(),
        keys.len(),
        "(probe, relation) keys are unique: {keys:?}"
    );
    assert!(report.probes.iter().any(|t| t.checked > 0), "{report:?}");
    assert!(report.probes.iter().all(|t| t.skipped == 0), "{report:?}");
    assert!(report.probes.iter().all(|t| t.violated == 0), "{report:?}");
    assert_eq!(report.violations, vec![]);
    // Under a limit of 7, the comparisons at the joins are skipped, never violations; every
    // probe is still reported, in the same order.
    let limited = runner.falsify(&query, 7, None).unwrap();
    assert_eq!(probe_keys(&limited), keys);
    assert!(limited.probes.iter().any(|t| t.skipped > 0), "{limited:?}");
    assert!(
        limited.probes.iter().all(|t| t.violated == 0),
        "{limited:?}"
    );
    // A query that does not elaborate is answered as a `query` request is.
    let unknown = RawQuery {
        plan: RawPlan::Scan("nope".into()),
        ..query.clone()
    };
    assert_eq!(
        runner.falsify(&unknown, 100, None),
        Err(EngineError::Fail("unknown table nope".into()))
    );
    let function = RawQuery {
        plan: select(vec![RawExpr::Call {
            func: "ceil".into(),
            args: vec![int(1)],
        }]),
        ..query
    };
    assert_eq!(
        runner.falsify(&function, 100, None),
        Err(EngineError::Unsupported("function ceil/1".into()))
    );
}

/// `probeNames` lists the registry, whose `(probe, relation)` keys are what an unfiltered
/// report holds; a request naming some probes reports exactly those, in registry order, and one
/// naming an unknown probe is a fail (protocol 8, `falsify --probes`).
#[test]
fn falsify_requests_run_only_the_probes_they_name() {
    let mut runner = runner_with_t();
    let names = runner.probe_names().unwrap();
    for expected in ["joinComm", "filterSplit", "decorrelate", "decorrelate@lhs"] {
        assert!(names.iter().any(|n| n == expected), "{expected}: {names:?}");
    }
    let mut unique = names.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(unique.len(), names.len(), "probe names are unique");
    let c = RawExpr::col;
    let query = query(
        RawPlan::Filter {
            input: bx(RawPlan::Join {
                kind: JoinKind::Inner,
                left: bx(scan_t()),
                right: bx(scan_t()),
                on: RawExpr::Eq(bx(c(0)), bx(c(3))),
            }),
            pred: RawExpr::And(
                bx(op(Operator::Gt, vec![c(0), int(0)])),
                bx(RawExpr::IsNull(bx(c(1)))),
            ),
        },
        1,
    );
    let all = runner.falsify(&query, 100, None).unwrap();
    let mut reported: Vec<&str> = all.probes.iter().map(|t| t.name.as_str()).collect();
    reported.dedup();
    assert_eq!(
        reported, names,
        "an unfiltered report covers the registry, in order"
    );
    let selected = ["joinComm".to_owned(), "filterSplit".to_owned()];
    let some = runner.falsify(&query, 100, Some(&selected)).unwrap();
    let in_all: Vec<_> = all
        .probes
        .iter()
        .filter(|t| selected.contains(&t.name))
        .cloned()
        .collect();
    assert!(in_all.iter().any(|t| t.checked > 0), "{in_all:?}");
    assert_eq!(some.probes, in_all, "the same tallies, and no other");
    assert_eq!(
        runner.falsify(&query, 100, Some(&["joinCom".to_owned()])),
        Err(EngineError::Fail("unknown probe joinCom".into()))
    );
    let none = runner.falsify(&query, 100, Some(&[])).unwrap();
    assert_eq!(none.probes, vec![]);
}

#[test]
fn outer_joins_wire_contract() {
    let mut runner = runner_with_t();
    let c = RawExpr::col;
    let right_vals = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(1)], vec![int(3)]],
    };
    let left_join = RawPlan::Join {
        kind: JoinKind::Left,
        left: bx(scan_t()),
        right: bx(right_vals.clone()),
        on: RawExpr::Eq(bx(c(0)), bx(c(3))),
    };
    let asc0 = vec![SortKey {
        col: 0,
        desc: false,
        nulls_first: false,
    }];
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan: left_join,
            order: asc0.clone(),
            fetch: None,
            offset: 0,
            width: 4,
        }),
        Ok(result(
            &[TypeName::Int, TypeName::Text, TypeName::Bool, TypeName::Int],
            vec![
                vec![
                    Value::Int(1),
                    Value::Text("a".into()),
                    Value::Bool(true),
                    Value::Int(1),
                ],
                vec![Value::Int(2), Value::Null, Value::Null, Value::Null],
            ]
        ))
    );
    let full_join = RawPlan::Join {
        kind: JoinKind::Full,
        left: bx(scan_t()),
        right: bx(right_vals),
        on: RawExpr::Eq(bx(c(0)), bx(c(3))),
    };
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan: full_join,
            order: asc0,
            fetch: None,
            offset: 0,
            width: 4,
        }),
        Ok(result(
            &[TypeName::Int, TypeName::Text, TypeName::Bool, TypeName::Int],
            vec![
                vec![
                    Value::Int(1),
                    Value::Text("a".into()),
                    Value::Bool(true),
                    Value::Int(1),
                ],
                vec![Value::Int(2), Value::Null, Value::Null, Value::Null],
                vec![Value::Null, Value::Null, Value::Null, Value::Int(3)],
            ]
        ))
    );
}

#[test]
fn set_ops_and_inner_limit_wire_contract() {
    let mut runner = runner_with_t();
    let a = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(1)], vec![int(1)], vec![int(2)]],
    };
    let b = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(1)], vec![int(3)]],
    };
    let inter_all = RawPlan::SetOp {
        op: SetOpKind::Intersect,
        all: true,
        left: bx(a.clone()),
        right: bx(b.clone()),
    };
    assert_eq!(
        runner.query(&query(inter_all, 1)),
        Ok(result(&[TypeName::Int], vec![vec![Value::Int(1)]]))
    );
    let exc_all = RawPlan::SetOp {
        op: SetOpKind::Except,
        all: true,
        left: bx(a),
        right: bx(b),
    };
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan: exc_all,
            order: vec![SortKey {
                col: 0,
                desc: false,
                nulls_first: false,
            }],
            fetch: None,
            offset: 0,
            width: 1,
        }),
        Ok(result(
            &[TypeName::Int],
            vec![vec![Value::Int(1)], vec![Value::Int(2)]]
        ))
    );
    let inner_lim = RawPlan::Limit {
        input: bx(scan_t()),
        order: vec![SortKey {
            col: 0,
            desc: true,
            nulls_first: true,
        }],
        fetch: Some(1),
        offset: 0,
    };
    assert_eq!(
        runner.query(&query(inner_lim, 1)),
        Ok(result(&[TypeName::Int], vec![vec![Value::Int(2)]]))
    );
}

#[test]
fn let_rel_and_rel_ref_wire_contract() {
    let mut runner = runner_with_t();
    let c = RawExpr::col;
    // `WITH cte AS (SELECT a FROM t) SELECT a FROM cte WHERE a = (SELECT MAX(a) FROM cte)`
    let cte_plan = RawPlan::LetRel {
        bound: bx(RawPlan::Project {
            input: bx(scan_t()),
            exprs: vec![c(0)],
        }),
        body: bx(RawPlan::Filter {
            input: bx(RawPlan::RelRef { depth: 0 }),
            pred: RawExpr::Eq(
                bx(c(0)),
                bx(RawExpr::Scalar {
                    mode: ScalarMode::ErrorOnMany,
                    plan: bx(RawPlan::Aggregate {
                        input: bx(RawPlan::RelRef { depth: 0 }),
                        group: None,
                        calls: vec![RawAggCall {
                            op: AggOp::Max,
                            args: vec![0],
                            distinct: false,
                            filter: None,
                            order: vec![],
                        }],
                    }),
                }),
            ),
        }),
    };
    assert_eq!(
        runner.query(&query(cte_plan, 1)),
        Ok(result(&[TypeName::Int], vec![vec![Value::Int(2)]]))
    );
    // Out-of-range `relRef` fails.
    assert_eq!(
        runner.query(&query(RawPlan::RelRef { depth: 0 }, 0)),
        Err(EngineError::Fail("relation 0 is out of range".into()))
    );
}

#[test]
fn statistical_aggregates_wire_contract() {
    let mut runner = runner_with(None);
    // Dataset `[2, 4, 4, 4, 5, 5, 7, 9]`: var_pop = 4.0, stddev_pop = 2.0,
    // var_samp = 256/56 = 32/7, stddev_samp = sqrt(32/7).
    let vals = RawPlan::Values {
        arity: 1,
        rows: [2, 4, 4, 4, 5, 5, 7, 9]
            .into_iter()
            .map(|n| vec![int(n)])
            .collect(),
    };
    let agg_call = |op| RawAggCall {
        op,
        args: vec![0],
        distinct: false,
        filter: None,
        order: vec![],
    };
    let agg_plan = RawPlan::Aggregate {
        input: bx(vals),
        group: None,
        calls: vec![
            agg_call(AggOp::VarPop),
            agg_call(AggOp::StddevPop),
            agg_call(AggOp::VarSamp),
            agg_call(AggOp::StddevSamp),
        ],
    };
    assert_eq!(
        runner.query(&query(agg_plan, 4)),
        Ok(result(
            &[
                TypeName::Numeric,
                TypeName::Numeric,
                TypeName::Numeric,
                TypeName::Numeric,
            ],
            vec![vec![
                Value::numeric("4.0000000000000000"),
                Value::numeric("2.0000000000000000"),
                Value::numeric("4.5714285714285714"),
                Value::numeric("2.1380899352993951"),
            ]]
        ))
    );
}

#[test]
fn rollup_and_grouping_sets_end_to_end() {
    use conformance::frontend::{Catalog, Column, Edit, parse_statement, query_of};

    let mut runner = runner_with(None);
    runner
        .apply(&Change::CreateTable {
            name: "g".into(),
            columns: vec![TypeName::Int4, TypeName::Text, TypeName::Int4],
        })
        .unwrap();
    let mut cat = Catalog::default();
    cat.apply(Edit::CreateTable(
        "g".into(),
        ["a", "b", "c"]
            .into_iter()
            .map(|n| Column {
                name: n.into(),
                ty: TypeName::Int4,
                char_limit: None,
                numeric_mod: None,
            })
            .collect(),
    ));

    let rollup_sql = "SELECT a, b, GROUPING(a), GROUPING(b), GROUPING(a, b), sum(c), count(*) \
                      FROM g GROUP BY ROLLUP(a, b) ORDER BY a, b";
    let rollup_q = query_of(&cat, &parse_statement(rollup_sql).unwrap()).unwrap();

    let rollup_types = [
        TypeName::Int4,
        TypeName::Text,
        TypeName::Int4,
        TypeName::Int4,
        TypeName::Int4,
        TypeName::Int,
        TypeName::Int,
    ];
    let rollup_row = |a: Option<i64>, b: Option<&str>, ga, gb, gab, s: Option<i64>, cnt| {
        vec![
            a.map_or(Value::Null, Value::Int),
            b.map_or(Value::Null, |t| Value::Text(t.into())),
            Value::Int(ga),
            Value::Int(gb),
            Value::Int(gab),
            s.map_or(Value::Null, Value::Int),
            Value::Int(cnt),
        ]
    };

    // Empty table: only the grand-total row with NULL keys and GROUPING masks 1, 1, 3.
    assert_eq!(
        runner.query(&rollup_q),
        Ok(result_fallible(
            &rollup_types,
            vec![rollup_row(None, None, 1, 1, 3, None, 0)]
        ))
    );

    // Populate table with 3 rows and verify detail rows, subtotals, and grand total.
    let int4 = |n| RawExpr::Lit(Literal::Int4(n));
    runner
        .apply(&Change::Insert {
            table: "g".into(),
            columns: vec![0, 1, 2],
            query: query(
                RawPlan::Values {
                    arity: 3,
                    rows: vec![
                        vec![int4(1), text("x"), int4(10)],
                        vec![int4(1), text("y"), int4(20)],
                        vec![int4(2), text("x"), int4(30)],
                    ],
                },
                3,
            ),
        })
        .unwrap();

    assert_eq!(
        runner.query(&rollup_q),
        Ok(result_fallible(
            &rollup_types,
            vec![
                rollup_row(Some(1), Some("x"), 0, 0, 0, Some(10), 1),
                rollup_row(Some(1), Some("y"), 0, 0, 0, Some(20), 1),
                rollup_row(Some(1), None, 0, 1, 1, Some(30), 2),
                rollup_row(Some(2), Some("x"), 0, 0, 0, Some(30), 1),
                rollup_row(Some(2), None, 0, 1, 1, Some(30), 1),
                rollup_row(None, None, 1, 1, 3, Some(60), 3),
            ]
        ))
    );
}

#[test]
fn grouping_sets_complementary_nulls_end_to_end() {
    use conformance::frontend::{Catalog, Column, Edit, parse_statement, query_of};

    let mut runner = runner_with(None);
    runner
        .apply(&Change::CreateTable {
            name: "g".into(),
            columns: vec![TypeName::Int4, TypeName::Text, TypeName::Int4],
        })
        .unwrap();
    let int4 = |n| RawExpr::Lit(Literal::Int4(n));
    runner
        .apply(&Change::Insert {
            table: "g".into(),
            columns: vec![0, 1, 2],
            query: query(
                RawPlan::Values {
                    arity: 3,
                    rows: vec![
                        vec![int4(1), text("x"), int4(10)],
                        vec![int4(1), text("y"), int4(20)],
                        vec![int4(2), text("x"), int4(30)],
                    ],
                },
                3,
            ),
        })
        .unwrap();
    let mut cat = Catalog::default();
    cat.apply(Edit::CreateTable(
        "g".into(),
        ["a", "b", "c"]
            .into_iter()
            .map(|n| Column {
                name: n.into(),
                ty: TypeName::Int4,
                char_limit: None,
                numeric_mod: None,
            })
            .collect(),
    ));

    let gsets_sql = "SELECT a, b, GROUPING(a, b), sum(c) \
                     FROM g GROUP BY GROUPING SETS ((a), (b)) ORDER BY a, b";
    let gsets_q = query_of(&cat, &parse_statement(gsets_sql).unwrap()).unwrap();
    let gsets_row = |a: Option<i64>, b: Option<&str>, mask, s| {
        vec![
            a.map_or(Value::Null, Value::Int),
            b.map_or(Value::Null, |t| Value::Text(t.into())),
            Value::Int(mask),
            Value::Int(s),
        ]
    };
    assert_eq!(
        runner.query(&gsets_q),
        Ok(result_fallible(
            &[
                TypeName::Int4,
                TypeName::Text,
                TypeName::Int4,
                TypeName::Int
            ],
            vec![
                gsets_row(Some(1), None, 1, 30),
                gsets_row(Some(2), None, 1, 30),
                gsets_row(None, Some("x"), 2, 40),
                gsets_row(None, Some("y"), 2, 20),
            ]
        ))
    );
}

fn runner_with_w() -> (Runner, conformance::frontend::Catalog) {
    use conformance::frontend::{Catalog, Column, Edit};

    let mut runner = runner_with(None);
    runner
        .apply(&Change::CreateTable {
            name: "w".into(),
            columns: vec![TypeName::Text, TypeName::Int4, TypeName::Int4],
        })
        .unwrap();
    let int4 = |n| RawExpr::Lit(Literal::Int4(n));
    runner
        .apply(&Change::Insert {
            table: "w".into(),
            columns: vec![0, 1, 2],
            query: query(
                RawPlan::Values {
                    arity: 3,
                    rows: vec![
                        vec![text("a"), int4(1), int4(10)],
                        vec![text("a"), int4(1), int4(20)],
                        vec![text("a"), int4(2), int4(30)],
                        vec![text("b"), int4(1), int4(5)],
                    ],
                },
                3,
            ),
        })
        .unwrap();
    let mut cat = Catalog::default();
    cat.apply(Edit::CreateTable(
        "w".into(),
        ["grp", "ord", "val"]
            .into_iter()
            .map(|n| Column {
                name: n.into(),
                ty: TypeName::Int4,
                char_limit: None,
                numeric_mod: None,
            })
            .collect(),
    ));
    (runner, cat)
}

#[test]
fn window_functions_end_to_end() {
    use conformance::frontend::{parse_statement, query_of};

    let (mut runner, cat) = runner_with_w();
    let sql = "SELECT grp, ord, val, \
               row_number() OVER (PARTITION BY grp ORDER BY ord, val), \
               rank() OVER (PARTITION BY grp ORDER BY ord), \
               dense_rank() OVER (PARTITION BY grp ORDER BY ord), \
               sum(val) OVER (PARTITION BY grp ORDER BY ord ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW), \
               sum(val) OVER (PARTITION BY grp ORDER BY ord), \
               avg(val) OVER (PARTITION BY grp) \
               FROM w ORDER BY grp, ord, val";
    let q = query_of(&cat, &parse_statement(sql).unwrap()).unwrap();
    let row = |g: &str, o, v, rn, r, dr, s_rows, s_range, avg: &str| {
        vec![
            Value::Text(g.into()),
            Value::Int(o),
            Value::Int(v),
            Value::Int(rn),
            Value::Int(r),
            Value::Int(dr),
            Value::Int(s_rows),
            Value::Int(s_range),
            Value::numeric(avg),
        ]
    };
    assert_eq!(
        runner.query(&q),
        Ok(result_fallible(
            &[
                TypeName::Text,
                TypeName::Int4,
                TypeName::Int4,
                TypeName::Int,
                TypeName::Int,
                TypeName::Int,
                TypeName::Int,
                TypeName::Int,
                TypeName::Numeric,
            ],
            vec![
                row("a", 1, 10, 1, 1, 1, 10, 30, "20.0000000000000000"),
                row("a", 1, 20, 2, 1, 1, 30, 30, "20.0000000000000000"),
                row("a", 2, 30, 3, 3, 2, 60, 60, "20.0000000000000000"),
                row("b", 1, 5, 1, 1, 1, 5, 5, "5.0000000000000000"),
            ]
        ))
    );
}

#[test]
fn window_rollup_end_to_end() {
    use conformance::frontend::{parse_statement, query_of};

    let (mut runner, cat) = runner_with_w();
    let rollup_sql = "SELECT grp, ord, grouping(grp) + grouping(ord) AS lvl, sum(val), \
                      rank() OVER (PARTITION BY grouping(grp) + grouping(ord) ORDER BY sum(val) DESC) AS rnk \
                      FROM w GROUP BY ROLLUP(grp, ord) \
                      ORDER BY lvl, rnk, grp, ord";
    let rq = query_of(&cat, &parse_statement(rollup_sql).unwrap()).unwrap();
    let row = |g: Option<&str>, o: Option<i64>, lvl, s, rnk| {
        vec![
            g.map_or(Value::Null, |t| Value::Text(t.into())),
            o.map_or(Value::Null, Value::Int),
            Value::Int(lvl),
            Value::Int(s),
            Value::Int(rnk),
        ]
    };
    assert_eq!(
        runner.query(&rq),
        Ok(result_fallible(
            &[
                TypeName::Text,
                TypeName::Int4,
                TypeName::Int4,
                TypeName::Int,
                TypeName::Int,
            ],
            vec![
                row(Some("a"), Some(1), 0, 30, 1),
                row(Some("a"), Some(2), 0, 30, 1),
                row(Some("b"), Some(1), 0, 5, 3),
                row(Some("a"), None, 1, 60, 1),
                row(Some("b"), None, 1, 5, 2),
                row(None, None, 2, 65, 1),
            ]
        ))
    );
}

#[test]
fn diff_pg_boundary_and_error_free_suites_run_cleanly_on_sqlemma() {
    let mut runner = runner_with(None);
    for c in conformance::diff::postgres::boundary_cases() {
        let out = conformance::diff::postgres::eval_sqlemma(&mut runner, &c)
            .unwrap_or_else(|e| panic!("{}: runner error: {e}", c.name));
        assert!(
            !matches!(
                out,
                conformance::diff::postgres::SqlemmaOutcome::Unsupported(_)
            ),
            "{}: boundary case unexpectedly unsupported: {out:?}",
            c.name
        );
    }
    for c in conformance::diff::postgres::error_free_cases() {
        let out = conformance::diff::postgres::eval_sqlemma(&mut runner, &c)
            .unwrap_or_else(|e| panic!("{}: runner error: {e}", c.name));
        assert!(
            matches!(
                out,
                conformance::diff::postgres::SqlemmaOutcome::Rows {
                    error_free: true,
                    ..
                }
            ),
            "{}: error-free case did not return error_free=true Rows on sqlemma: {out:?}",
            c.name
        );
    }
}

#[test]
fn query_normalized_wire_contract() {
    let mut runner = runner_with_t();
    // Unchanged plan (`SELECT * FROM t`): `rewritten == false`.
    let unchanged = runner
        .query_normalized(&query(scan_t(), 3))
        .expect("normalized scan");
    assert!(!unchanged.rewritten);
    assert!(unchanged.error_free);
    assert_eq!(unchanged.rows.len(), 2);

    // Simplified plan (`SELECT * FROM t WHERE TRUE`): `rewritten == true`, same rows.
    let simplified = runner
        .query_normalized(&query(
            RawPlan::Filter {
                input: bx(scan_t()),
                pred: boolean(true),
            },
            3,
        ))
        .expect("normalized filter true");
    assert!(simplified.rewritten);
    assert!(simplified.error_free);
    assert_eq!(simplified.rows, unchanged.rows);
    assert_eq!(simplified.types, unchanged.types);
}

#[test]
fn dep_join_wire_contract() {
    let mut runner = runner_with_t();
    let c = RawExpr::col;
    let right_filtered = RawPlan::Filter {
        input: bx(scan_t()),
        pred: RawExpr::And(
            bx(RawExpr::Eq(
                bx(c(0)),
                bx(RawExpr::Col { depth: 1, index: 0 }),
            )),
            bx(op(Operator::Gt, vec![c(0), int(1)])),
        ),
    };
    let inner_dep = RawPlan::DepJoin {
        kind: DepJoinKind::Inner,
        left: bx(scan_t()),
        right: bx(right_filtered.clone()),
        on: boolean(true),
    };
    assert_eq!(
        runner.query(&query(inner_dep, 6)),
        Ok(result(
            &[
                TypeName::Int,
                TypeName::Text,
                TypeName::Bool,
                TypeName::Int,
                TypeName::Text,
                TypeName::Bool,
            ],
            vec![vec![
                Value::Int(2),
                Value::Null,
                Value::Null,
                Value::Int(2),
                Value::Null,
                Value::Null,
            ]]
        ))
    );
    let left_dep = RawPlan::DepJoin {
        kind: DepJoinKind::Left,
        left: bx(scan_t()),
        right: bx(right_filtered),
        on: boolean(true),
    };
    assert_eq!(
        runner.query(&RawQuery {
            params: Vec::new(),
            plan: left_dep,
            order: vec![SortKey {
                col: 0,
                desc: false,
                nulls_first: false,
            }],
            fetch: None,
            offset: 0,
            width: 6,
        }),
        Ok(result(
            &[
                TypeName::Int,
                TypeName::Text,
                TypeName::Bool,
                TypeName::Int,
                TypeName::Text,
                TypeName::Bool,
            ],
            vec![
                vec![
                    Value::Int(1),
                    Value::Text("a".into()),
                    Value::Bool(true),
                    Value::Null,
                    Value::Null,
                    Value::Null,
                ],
                vec![
                    Value::Int(2),
                    Value::Null,
                    Value::Null,
                    Value::Int(2),
                    Value::Null,
                    Value::Null,
                ],
            ]
        ))
    );
}

#[test]
fn statement_parameters_wire_contract() {
    let mut runner = runner_with_t();
    let p0 = RawExpr::Col { depth: 1, index: 0 };
    let p1 = RawExpr::Col { depth: 1, index: 1 };
    let q = RawQuery {
        params: vec![TypeName::Int, TypeName::Text],
        plan: RawPlan::Filter {
            input: bx(scan_t()),
            pred: RawExpr::And(
                bx(RawExpr::Or(
                    bx(RawExpr::Eq(bx(RawExpr::col(0)), bx(p0))),
                    bx(RawExpr::Eq(bx(RawExpr::col(1)), bx(p1))),
                )),
                bx(boolean(true)),
            ),
        },
        order: vec![SortKey {
            col: 0,
            desc: false,
            nulls_first: false,
        }],
        fetch: None,
        offset: 0,
        width: 2,
    };
    let args = [serde_json::json!(2), serde_json::json!("a")];
    assert_eq!(
        runner.query_with_args(&q, &args, false),
        Ok(result(
            &[TypeName::Int, TypeName::Text],
            vec![
                vec![Value::Int(1), Value::Text("a".into())],
                vec![Value::Int(2), Value::Null],
            ]
        ))
    );
    // `normalize: true` simplifies `AND TRUE` on a parameterized plan.
    let norm = runner.query_with_args(&q, &args, true).unwrap();
    assert!(norm.rewritten);
    assert_eq!(
        norm.rows,
        vec![
            vec![Value::Int(1), Value::Text("a".into())],
            vec![Value::Int(2), Value::Null],
        ]
    );
    // `NULL` parameter argument
    assert_eq!(
        runner.query_with_args(
            &q,
            &[serde_json::Value::Null, serde_json::json!("a")],
            false
        ),
        Ok(result(
            &[TypeName::Int, TypeName::Text],
            vec![vec![Value::Int(1), Value::Text("a".into())]]
        ))
    );
    // Wrong argument arity fails
    assert_eq!(
        runner.query_with_args(&q, &[serde_json::json!(1)], false),
        Err(EngineError::Fail("too few parameter arguments".into()))
    );
    // Falsifying a parameterized query returns unsupported
    assert_eq!(
        runner.falsify(&q, 100, None),
        Err(EngineError::Unsupported(
            "falsify parameterized query".into()
        ))
    );
}

#[test]
fn let_rec_wire_contract() {
    let mut runner = runner_with(None);
    let c0 = RawExpr::col(0);

    // `UNION ALL` counting 1..5
    let count_plan = RawPlan::LetRec {
        all: true,
        base: bx(select(vec![int(1)])),
        step: bx(RawPlan::Project {
            input: bx(RawPlan::Filter {
                input: bx(RawPlan::RelRef { depth: 0 }),
                pred: RawExpr::And(
                    bx(op(Operator::Lt, vec![c0.clone(), int(5)])),
                    bx(boolean(true)),
                ),
            }),
            exprs: vec![op(Operator::Add, vec![c0.clone(), int(1)])],
        }),
        body: bx(RawPlan::RelRef { depth: 0 }),
    };
    let count_q = query(count_plan, 1);
    assert_eq!(
        runner.query(&count_q),
        Ok(result_fallible(
            &[TypeName::Int],
            vec![
                vec![Value::Int(1)],
                vec![Value::Int(2)],
                vec![Value::Int(3)],
                vec![Value::Int(4)],
                vec![Value::Int(5)],
            ]
        ))
    );
    // `normalize: true` simplifies `AND TRUE` inside `step`
    let norm = runner.query_with_args(&count_q, &[], true).unwrap();
    assert!(norm.rewritten);
    assert_eq!(norm.rows.len(), 5);

    // `UNION` (distinct) cycle termination: `1 -> 2 -> 3 -> 1`
    let cycle_plan = RawPlan::LetRec {
        all: false,
        base: bx(select(vec![int(1)])),
        step: bx(RawPlan::Project {
            input: bx(RawPlan::RelRef { depth: 0 }),
            exprs: vec![RawExpr::Ite(
                bx(RawExpr::Eq(bx(c0.clone()), bx(int(3)))),
                bx(int(1)),
                bx(op(Operator::Add, vec![c0, int(1)])),
            )],
        }),
        body: bx(RawPlan::RelRef { depth: 0 }),
    };
    assert_eq!(
        runner.query(&query(cycle_plan, 1)),
        Ok(result_fallible(
            &[TypeName::Int],
            vec![
                vec![Value::Int(1)],
                vec![Value::Int(2)],
                vec![Value::Int(3)],
            ]
        ))
    );
}

#[test]
fn check_equiv_wire_contract() {
    let mut runner = runner_with_t();
    let base = query(scan_t(), 3);
    let with_true = query(
        RawPlan::Filter {
            input: bx(scan_t()),
            pred: boolean(true),
        },
        3,
    );
    let with_false = query(
        RawPlan::Filter {
            input: bx(scan_t()),
            pred: boolean(false),
        },
        3,
    );
    let narrow = query(
        RawPlan::Project {
            input: bx(scan_t()),
            exprs: vec![RawExpr::col(0)],
        },
        1,
    );
    let constraints = [RawConstraint::NotNull {
        table: "t".into(),
        col: 0,
    }];

    let eq = runner
        .check_equiv(&base, &with_true, &constraints, 50)
        .unwrap();
    assert!(matches!(eq, EquivOutcome::Equal { .. }));

    let unk = runner
        .check_equiv(&base, &with_false, &constraints, 50)
        .unwrap();
    assert!(matches!(unk, EquivOutcome::Unknown { .. }));

    let mismatch = runner.check_equiv(&base, &narrow, &[], 50).unwrap();
    assert!(matches!(mismatch, EquivOutcome::SchemaMismatch(_)));
}

#[test]
fn distinct_on_end_to_end() {
    use conformance::frontend::{parse_statement, query_of};

    let (mut runner, cat) = runner_with_w();
    let sql = "SELECT DISTINCT ON (grp) grp, ord, val FROM w ORDER BY grp, ord DESC, val DESC";
    let q = query_of(&cat, &parse_statement(sql).unwrap()).unwrap();
    assert_eq!(
        runner.query(&q),
        Ok(result(
            &[TypeName::Text, TypeName::Int4, TypeName::Int4],
            vec![
                vec![Value::Text("a".into()), Value::Int(2), Value::Int(30)],
                vec![Value::Text("b".into()), Value::Int(1), Value::Int(5)],
            ]
        ))
    );
}

#[test]
fn opaque_scalar_fn_and_regexp_replace_check_equiv() {
    use conformance::frontend::{parse_statement, query_of};

    let (mut runner, cat) = runner_with_w();

    // `regexp_replace/3` (ClickBench Q29 shape) translates via `Expr.opaqueOp` in `checkEquiv`.
    let qa = query_of(
        &cat,
        &parse_statement(
            "SELECT REGEXP_REPLACE(grp, '^a', 'z') AS k, COUNT(*) FROM w WHERE grp <> '' GROUP BY k",
        )
        .unwrap(),
    )
    .unwrap();
    let qb = query_of(
        &cat,
        &parse_statement(
            "SELECT REGEXP_REPLACE(grp, '^a', 'z') AS k, COUNT(*) FROM w WHERE NOT (grp = '') GROUP BY k",
        )
        .unwrap(),
    )
    .unwrap();
    let eq = runner.check_equiv(&qa, &qb, &[], 50).unwrap();
    assert!(matches!(eq, EquivOutcome::Equal { .. }));

    // Arbitrary unknown scalar UDF translates via `Expr.opaqueOp` with conservative flags.
    let ua = query_of(
        &cat,
        &parse_statement("SELECT my_dbt_udf(grp) FROM w WHERE TRUE").unwrap(),
    )
    .unwrap();
    let ub = query_of(
        &cat,
        &parse_statement("SELECT my_dbt_udf(grp) FROM w").unwrap(),
    )
    .unwrap();
    let ueq = runner.check_equiv(&ua, &ub, &[], 50).unwrap();
    assert!(matches!(ueq, EquivOutcome::Equal { .. }));
}
