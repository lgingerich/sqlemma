//! The wire contract with the real runner: every request, plan, expression, operator, literal
//! and type name this crate can serialize is sent to the built `.lake/build/bin/sqlemma-run`,
//! and its decoded answer is checked exactly. A shape the two sides disagree on would come back
//! as a `malformed request` fail, which no assertion here accepts.
//!
//! The runner must be built first (`lake build`); without it these tests fail.

use std::path::PathBuf;
use std::time::Duration;

use conformance::raw::{
    Change, FalsifyReport, JoinKind, Literal, Operator, ProbeTally, RawExpr, RawPlan, RawQuery,
    Relation, ResultSet, SetOpKind, SortKey, TypeName, Value,
};
use conformance::runner::{Engine, EngineError, Runner};

/// A client of the built runner, with the given row bound.
fn runner_with(max_rows: Option<u64>) -> Runner {
    let program = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.lake/build/bin/sqlemma-run");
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
    RawQuery {
        plan,
        order: vec![],
        fetch: None,
        offset: 0,
        width,
    }
}

fn result(types: &[TypeName], rows: Vec<Vec<Value>>) -> ResultSet {
    ResultSet {
        types: types.to_vec(),
        rows,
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
    vec![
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
    ]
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
    assert_eq!(
        runner.apply(&Change::CreateTable {
            name: "r".into(),
            columns: vec![TypeName::Real],
        }),
        Err(EngineError::Unsupported("type real".into()))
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
        Ok(result(&types, rows))
    );
}

#[test]
fn refusals_name_what_is_refused() {
    let mut runner = runner_with(None);
    let one = |e| query(select(vec![e]), 1);
    assert_eq!(
        runner.query(&one(op(Operator::In, vec![int(1), int(2)]))),
        unsupported("operator in/2")
    );
    assert_eq!(
        runner.query(&one(RawExpr::Call {
            func: "add".into(),
            args: vec![int(1), int(2)],
        })),
        unsupported("function add/2")
    );
    assert_eq!(
        runner.query(&one(RawExpr::Lit(Literal::Real("1.5".into())))),
        unsupported("type real")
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
fn the_resource_guard_answers_too_large() {
    let mut runner = runner_with(Some(1));
    let two = RawPlan::Values {
        arity: 1,
        rows: vec![vec![int(1)], vec![int(2)]],
    };
    assert_eq!(runner.query(&query(two, 1)), Err(EngineError::TooLarge));
}

/// Every registered probe with its relation, in the runner's registry order.
const PROBES: [(&str, Relation); 102] = [
    ("filterSplit", Relation::RefinesRemoveErr),
    ("filterSplitEquiv", Relation::Equiv),
    ("filterMerge", Relation::Equiv),
    ("filterComm", Relation::RefinesRemoveErr),
    ("filterCommEquiv", Relation::Equiv),
    ("filterTrue", Relation::Equiv),
    ("filterFalse", Relation::RefinesRemoveErr),
    ("filterFalseEquiv", Relation::Equiv),
    ("filterPushUnion", Relation::Equiv),
    ("filterIntoJoin", Relation::Equiv),
    ("filterPushJoinLeft", Relation::RefinesRemoveErr),
    ("filterPushJoinLeftEquiv", Relation::Equiv),
    ("filterPushJoinRight", Relation::RefinesRemoveErr),
    ("filterPushJoinRightEquiv", Relation::Equiv),
    ("filterPushDistinct", Relation::Refines),
    ("filterPushDistinctEquiv", Relation::Equiv),
    ("filterPushProject", Relation::RefinesRemoveErr),
    ("filterPushProjectEquiv", Relation::Equiv),
    ("joinComm", Relation::Equiv),
    ("joinAssocRight", Relation::RefinesRemoveErr),
    ("joinAssocRightEquiv", Relation::Equiv),
    ("joinAssocLeft", Relation::RefinesRemoveErr),
    ("joinAssocLeftEquiv", Relation::Equiv),
    ("joinFalse", Relation::RefinesRemoveErr),
    ("joinFalseEquiv", Relation::Equiv),
    ("joinCondSplit", Relation::RefinesRemoveErr),
    ("joinCondSplitEquiv", Relation::Equiv),
    ("unionComm", Relation::Equiv),
    ("unionAssoc", Relation::Equiv),
    ("unionEmpty", Relation::Equiv),
    ("distinctIdem", Relation::Equiv),
    ("distinctValues", Relation::Equiv),
    ("projectId", Relation::Equiv),
    ("projectFuse", Relation::RefinesRemoveErr),
    ("projectFuseEquiv", Relation::Equiv),
    ("projectPruneEquiv", Relation::Equiv),
    ("projectPushUnion", Relation::Equiv),
    ("andComm", Relation::Equiv),
    ("orComm", Relation::Equiv),
    ("andAssoc", Relation::Equiv),
    ("orAssoc", Relation::Equiv),
    ("notAnd", Relation::Equiv),
    ("notOr", Relation::Equiv),
    ("notNot", Relation::Equiv),
    ("andTrue", Relation::Equiv),
    ("orFalse", Relation::Equiv),
    ("andFalse", Relation::RefinesRemoveErr),
    ("andFalseEquiv", Relation::Equiv),
    ("orTrue", Relation::RefinesRemoveErr),
    ("orTrueEquiv", Relation::Equiv),
    ("iteLit", Relation::Equiv),
    ("coalesceNull", Relation::Equiv),
    ("coalesceAssoc", Relation::Equiv),
    ("coalesceNotNull", Relation::Equiv),
    ("isNullNotNull", Relation::RefinesRemoveErr),
    ("isNullNotNullEquiv", Relation::Equiv),
    ("and_self", Relation::Equiv),
    ("or_self", Relation::Equiv),
    ("coalesce_self", Relation::Equiv),
    ("ite_self", Relation::RefinesRemoveErr),
    ("ite_self_equiv", Relation::Equiv),
    ("and_true", Relation::Equiv),
    ("or_false", Relation::Equiv),
    ("and_false", Relation::RefinesRemoveErr),
    ("and_false_equiv", Relation::Equiv),
    ("or_true", Relation::RefinesRemoveErr),
    ("or_true_equiv", Relation::Equiv),
    ("not_or", Relation::Equiv),
    ("ite_lit", Relation::Equiv),
    ("coalesce_null", Relation::Equiv),
    ("coalesce_assoc", Relation::Equiv),
    ("filter_comm", Relation::RefinesRemoveErr),
    ("filter_comm_equiv", Relation::Equiv),
    ("filter_true", Relation::Equiv),
    ("filter_false", Relation::RefinesRemoveErr),
    ("filter_false_equiv", Relation::Equiv),
    ("filter_union", Relation::Equiv),
    ("filter_join", Relation::Equiv),
    ("filter_join_left", Relation::RefinesRemoveErr),
    ("filter_join_left_equiv", Relation::Equiv),
    ("filter_join_right", Relation::RefinesRemoveErr),
    ("filter_join_right_equiv", Relation::Equiv),
    ("filter_distinct", Relation::Refines),
    ("filter_distinct_equiv", Relation::Equiv),
    ("filter_project", Relation::RefinesRemoveErr),
    ("filter_project_equiv", Relation::Equiv),
    ("filter_partition", Relation::RefinesRemoveErr),
    ("filter_partition_refines", Relation::Refines),
    ("project_id", Relation::Equiv),
    ("project_fuse", Relation::RefinesRemoveErr),
    ("project_fuse_equiv", Relation::Equiv),
    ("project_prune_equiv", Relation::Equiv),
    ("project_union", Relation::Equiv),
    ("join_false", Relation::RefinesRemoveErr),
    ("join_false_equiv", Relation::Equiv),
    ("join_cond_split", Relation::RefinesRemoveErr),
    ("join_cond_split_equiv", Relation::Equiv),
    ("union_comm", Relation::Equiv),
    ("union_assoc", Relation::Equiv),
    ("union_empty", Relation::Equiv),
    ("distinct_idem", Relation::Equiv),
    ("distinct_values", Relation::Equiv),
];

/// The report of a falsification in which no probe found a violation: every registered probe
/// is listed in registry order, those named in `counts` with the given (checked, skipped)
/// counts and every other with none.
fn falsified(counts: &[(&str, u64, u64)]) -> FalsifyReport {
    for (name, _, _) in counts {
        assert!(
            PROBES.iter().any(|(probe, _)| probe == name),
            "unknown probe {name}"
        );
    }
    FalsifyReport {
        probes: PROBES
            .into_iter()
            .map(|(name, relation)| {
                let (checked, skipped) = counts
                    .iter()
                    .find(|(n, _, _)| *n == name)
                    .map_or((0, 0), |&(_, c, s)| (c, s));
                ProbeTally {
                    name: name.into(),
                    relation,
                    checked,
                    skipped,
                    violated: 0,
                }
            })
            .collect(),
        violations: vec![],
    }
}

/// The comparisons each law probe makes per predicate it instantiates (`Runner/Falsify.lean`).
const LAW_PAIRS: [(&str, u64); 15] = [
    ("and_self", 1),
    ("or_self", 1),
    ("coalesce_self", 1),
    ("ite_self", 1),
    ("ite_self_equiv", 1),
    ("and_true", 2),
    ("or_false", 2),
    ("and_false", 2),
    ("and_false_equiv", 2),
    ("or_true", 2),
    ("or_true_equiv", 2),
    ("not_or", 1),
    ("ite_lit", 3),
    ("coalesce_null", 2),
    ("coalesce_assoc", 1),
];

/// The (checked, skipped) counts of the probes other than `LAW_PAIRS` on the plan of
/// `falsify_requests_report_every_probe`, with no row limit to speak of.
///
/// Every predicate is error-free, so each law probe instantiates its law, `Equiv` forms
/// included, at the filter's predicate and both join conditions; the conjunction commutes.
/// The filter law probes: `σ[TRUE]` and `σ[FALSE]` (or `σ[NULL]`) at each of the six nodes,
/// commutation (two conjunct orders, two with `IS NOT NULL`), the union, the pushdown below
/// `distinct` (the predicate respects keys) and the partition at the filter, and the join
/// probes at both joins, two predicates per input. The identity projection applies at each
/// of the six nodes. At each join, the condition probes replace the condition by `FALSE`
/// and by `NULL`, and conjoin it with itself and with its `IS NULL`, in both orders. The
/// `UNION ALL` probes build `p ∪ ∅`, `∅ ∪ p`, `p ∪ p` and `(p ∪ ∅) ∪ p` at each node, and one
/// more union and one more left-nested union at the filter; the empty identity fires on two.
/// `distinct` idempotence applies at each node.
const WITHIN_LIMIT: [(&str, u64, u64); 33] = [
    ("filterSplit", 1, 0),
    ("filterSplitEquiv", 1, 0),
    ("filterIntoJoin", 1, 0),
    ("filterPushJoinLeft", 1, 0),
    ("filterPushJoinLeftEquiv", 1, 0),
    ("joinComm", 2, 0),
    ("joinAssocRight", 1, 0),
    ("joinAssocRightEquiv", 1, 0),
    ("andComm", 1, 0),
    ("filter_comm", 4, 0),
    ("filter_comm_equiv", 4, 0),
    ("filter_true", 6, 0),
    ("filter_false", 12, 0),
    ("filter_false_equiv", 12, 0),
    ("filter_union", 2, 0),
    ("filter_join", 8, 0),
    ("filter_join_left", 4, 0),
    ("filter_join_left_equiv", 4, 0),
    ("filter_join_right", 4, 0),
    ("filter_join_right_equiv", 4, 0),
    ("filter_distinct", 1, 0),
    ("filter_distinct_equiv", 1, 0),
    ("filter_partition", 1, 0),
    ("filter_partition_refines", 1, 0),
    ("project_id", 6, 0),
    ("join_false", 4, 0),
    ("join_false_equiv", 4, 0),
    ("join_cond_split", 8, 0),
    ("join_cond_split_equiv", 8, 0),
    ("union_comm", 19, 0),
    ("union_assoc", 7, 0),
    ("union_empty", 12, 0),
    ("distinct_idem", 6, 0),
];

/// The counts of `WITHIN_LIMIT` under a row limit of 7. The joins' bound is 8, so
/// comparisons are skipped, never violations: only the inner join (bound 4) and the scans
/// (bound 2) are within it, and of the unions built at the inner join only those with `∅`.
const OVER_LIMIT: [(&str, u64, u64); 33] = [
    ("filterSplit", 0, 1),
    ("filterSplitEquiv", 0, 1),
    ("filterIntoJoin", 0, 1),
    ("filterPushJoinLeft", 0, 1),
    ("filterPushJoinLeftEquiv", 0, 1),
    ("joinComm", 1, 1),
    ("joinAssocRight", 0, 1),
    ("joinAssocRightEquiv", 0, 1),
    ("andComm", 0, 1),
    ("filter_comm", 0, 4),
    ("filter_comm_equiv", 0, 4),
    ("filter_true", 4, 2),
    ("filter_false", 8, 4),
    ("filter_false_equiv", 8, 4),
    ("filter_union", 0, 2),
    ("filter_join", 4, 4),
    ("filter_join_left", 2, 2),
    ("filter_join_left_equiv", 2, 2),
    ("filter_join_right", 2, 2),
    ("filter_join_right_equiv", 2, 2),
    ("filter_distinct", 0, 1),
    ("filter_distinct_equiv", 0, 1),
    ("filter_partition", 0, 1),
    ("filter_partition_refines", 0, 1),
    ("project_id", 4, 2),
    ("join_false", 2, 2),
    ("join_false_equiv", 2, 2),
    ("join_cond_split", 4, 4),
    ("join_cond_split_equiv", 4, 4),
    ("union_comm", 11, 8),
    ("union_assoc", 3, 4),
    ("union_empty", 8, 4),
    ("distinct_idem", 4, 2),
];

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
    let mut counts = WITHIN_LIMIT.to_vec();
    counts.extend(LAW_PAIRS.iter().map(|&(name, k)| (name, 3 * k, 0)));
    assert_eq!(runner.falsify(&query, 100), Ok(falsified(&counts)));
    let mut counts = OVER_LIMIT.to_vec();
    counts.extend(LAW_PAIRS.iter().map(|&(name, k)| (name, k, 2 * k)));
    assert_eq!(runner.falsify(&query, 7), Ok(falsified(&counts)));
    // A query that does not elaborate is answered as a `query` request is.
    let unknown = RawQuery {
        plan: RawPlan::Scan("nope".into()),
        ..query.clone()
    };
    assert_eq!(
        runner.falsify(&unknown, 100),
        Err(EngineError::Fail("unknown table nope".into()))
    );
    let function = RawQuery {
        plan: select(vec![RawExpr::Call {
            func: "abs".into(),
            args: vec![int(1)],
        }]),
        ..query
    };
    assert_eq!(
        runner.falsify(&function, 100),
        Err(EngineError::Unsupported("function abs/1".into()))
    );
}
