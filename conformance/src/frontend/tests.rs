//! Front-end tests: one per supported construct and desugaring, comparing the translated
//! `RawPlan`/`RawExpr` values, and one per `unsupported` reason family. The JSON shape of these
//! values is checked against the runner by `tests/contract.rs`.

use super::*;
use crate::protocol::Change;
use crate::raw::{
    JoinKind, Literal, Operator, Quant, RawExpr, RawPlan, RawQuery, ScalarMode, SetOpKind, SortKey,
    TypeName,
};

/// Columns of the given names, with no length limit.
fn columns(names: &[&str]) -> Vec<Column> {
    names
        .iter()
        .map(|n| Column {
            name: (*n).to_owned(),
            ty: TypeName::Int,
            char_limit: None,
            numeric_mod: None,
        })
        .collect()
}

/// A catalog with `t1(a, b, c)`, `t2(a, d)`, a view `v` and a poisoned table `p`.
fn catalog() -> Catalog {
    let mut cat = Catalog::default();
    cat.apply(Edit::CreateTable("t1".into(), columns(&["a", "b", "c"])));
    cat.apply(Edit::CreateTable("t2".into(), columns(&["a", "d"])));
    cat.apply(Edit::RegisterView("v".into()));
    cat.poison(
        &Changes::Tables(vec!["p".into()]),
        "unsupported statement Update",
    );
    cat
}

fn query(sql: &str) -> std::result::Result<RawQuery, Reject> {
    query_of(&catalog(), &parse_statement(sql)?)
}

fn plan_of(sql: &str) -> RawPlan {
    query(sql).unwrap().plan
}

fn unsupported_reason(sql: &str) -> String {
    match query(sql) {
        Err(Reject::Unsupported(reason)) => reason,
        other => panic!("{sql}: {other:?}"),
    }
}

fn fails(sql: &str) -> String {
    match query(sql) {
        Err(Reject::Fail(message)) => message,
        other => panic!("{sql}: {other:?}"),
    }
}

/// The single select-list expression of `SELECT <e> FROM t1`.
fn expr_of(e: &str) -> RawExpr {
    let q = query(&format!("SELECT {e} FROM t1")).unwrap();
    let RawPlan::Project { mut exprs, .. } = q.plan else {
        panic!("not a projection: {q:?}")
    };
    assert_eq!(exprs.len(), 1);
    exprs.remove(0)
}

fn c(i: usize) -> RawExpr {
    RawExpr::col(i)
}

fn int(n: i32) -> RawExpr {
    RawExpr::Lit(Literal::Int4(n))
}

fn int8(n: i64) -> RawExpr {
    RawExpr::Lit(Literal::Int(n))
}

fn op(name: Operator, args: Vec<RawExpr>) -> RawExpr {
    RawExpr::op(name, args)
}

#[expect(
    clippy::unnecessary_box_returns,
    reason = "builds the boxed operands of expected values"
)]
fn b(e: RawExpr) -> Box<RawExpr> {
    Box::new(e)
}

fn eq(x: RawExpr, y: RawExpr) -> RawExpr {
    RawExpr::Eq(b(x), b(y))
}

fn not(x: RawExpr) -> RawExpr {
    RawExpr::Not(b(x))
}

const NULL: RawExpr = RawExpr::Null(());
const TRUE: RawExpr = RawExpr::Lit(Literal::Bool(true));

#[expect(
    clippy::unnecessary_box_returns,
    reason = "builds the boxed inputs of expected plans"
)]
fn scan(t: &str) -> Box<RawPlan> {
    Box::new(RawPlan::Scan(t.into()))
}

fn project(input: Box<RawPlan>, exprs: Vec<RawExpr>) -> RawPlan {
    RawPlan::Project { input, exprs }
}

#[expect(
    clippy::unnecessary_box_returns,
    reason = "builds the boxed inputs of expected plans"
)]
fn join(left: Box<RawPlan>, right: Box<RawPlan>, on: RawExpr) -> Box<RawPlan> {
    Box::new(RawPlan::Join {
        kind: JoinKind::Inner,
        left,
        right,
        on,
    })
}

fn root(plan: RawPlan, width: usize) -> RawQuery {
    RawQuery::new(plan, width)
}

#[test]
fn select_from_table() {
    assert_eq!(
        query("SELECT a, c FROM t1").unwrap(),
        root(project(scan("t1"), vec![c(0), c(2)]), 2)
    );
}

#[test]
fn select_without_from_projects_one_empty_row() {
    let one_empty_row = Box::new(RawPlan::Values {
        arity: 0,
        rows: vec![vec![]],
    });
    assert_eq!(
        query("SELECT 1").unwrap(),
        root(project(one_empty_row, vec![int(1)]), 1)
    );
}

#[test]
fn literals() {
    assert_eq!(expr_of("'x'"), RawExpr::Lit(Literal::Text("x".into())));
    assert_eq!(expr_of("TRUE"), TRUE);
    assert_eq!(expr_of("NULL"), NULL);
    assert_eq!(
        expr_of("1.50"),
        RawExpr::Lit(Literal::Numeric("1.50".into()))
    );
    assert_eq!(expr_of("+7"), op(Operator::Pos, vec![int(7)]));
    assert_eq!(expr_of("-7"), op(Operator::Neg, vec![int(7)]));
    assert_eq!(expr_of("3000000000"), int8(3_000_000_000));
    assert_eq!(expr_of("-2147483648"), int(i32::MIN));
    assert_eq!(expr_of("-9223372036854775808"), int8(i64::MIN));
    assert_eq!(
        expr_of("CAST(a AS INTEGER)"),
        RawExpr::Cast {
            expr: b(c(0)),
            ty: TypeName::Int4,
        }
    );
    assert_eq!(
        expr_of("a::REAL"),
        RawExpr::Cast {
            expr: b(c(0)),
            ty: TypeName::Real,
        }
    );
}

#[test]
fn operators() {
    assert_eq!(expr_of("+a"), op(Operator::Pos, vec![c(0)]));
    assert_eq!(expr_of("-a"), op(Operator::Neg, vec![c(0)]));
    for (sql, name) in [
        ("a + b", Operator::Add),
        ("a - b", Operator::Sub),
        ("a * b", Operator::Mul),
        ("a / b", Operator::Div),
        ("a % b", Operator::Mod),
        ("a < b", Operator::Lt),
        ("a <= b", Operator::Le),
        ("a > b", Operator::Gt),
        ("a >= b", Operator::Ge),
        ("a <> b", Operator::Ne),
        ("a || b", Operator::Concat),
    ] {
        assert_eq!(expr_of(sql), op(name, vec![c(0), c(1)]), "{sql}");
    }
    assert_eq!(expr_of("a = b"), eq(c(0), c(1)));
    assert_eq!(expr_of("(a)"), c(0));
}

#[test]
fn a_function_call_is_a_call_whatever_its_name() {
    let call = |name: &str, args| RawExpr::Call {
        func: name.into(),
        args,
    };
    assert_eq!(expr_of("abs(a)"), call("abs", vec![c(0)]));
    // `add` is the name of an operator on the wire, but in SQL it is only a function name.
    assert_eq!(expr_of("add(a, b)"), call("add", vec![c(0), c(1)]));
}

#[test]
fn chained_comparisons_are_unsupported_unless_parenthesized() {
    for sql in [
        "SELECT a = b < c FROM t1",
        "SELECT a < b = c FROM t1",
        "SELECT a = b = c FROM t1",
    ] {
        assert_eq!(unsupported_reason(sql), "chained comparison", "{sql}");
    }
    assert_eq!(
        expr_of("(a = b) < c"),
        op(Operator::Lt, vec![eq(c(0), c(1)), c(2)])
    );
    assert_eq!(
        expr_of("a + b < c"),
        op(
            Operator::Lt,
            vec![op(Operator::Add, vec![c(0), c(1)]), c(2)]
        )
    );
}

#[test]
fn deep_predicates_translate() {
    // A deep left-leaning chain of `AND`s, as the corpus's generated predicates have.
    // The harness parses on threads with `PARSER_STACK`, as here.
    let sql = format!(
        "SELECT a FROM t1 WHERE {}",
        vec!["a = 1"; 400].join(" AND ")
    );
    let translated = std::thread::Builder::new()
        .stack_size(PARSER_STACK)
        .spawn(move || query(&sql).is_ok())
        .unwrap()
        .join()
        .unwrap();
    assert!(translated);
}

#[test]
fn boolean_connectives_and_null_tests() {
    assert_eq!(
        expr_of("a = 1 AND NOT b = 2 OR c IS NULL"),
        RawExpr::Or(
            b(RawExpr::And(b(eq(c(0), int(1))), b(not(eq(c(1), int(2)))))),
            b(RawExpr::IsNull(b(c(2))))
        )
    );
    assert_eq!(expr_of("a IS NOT NULL"), not(RawExpr::IsNull(b(c(0)))));
    assert_eq!(
        expr_of("a IS NOT DISTINCT FROM b"),
        RawExpr::NotDistinct(b(c(0)), b(c(1)))
    );
    assert_eq!(
        expr_of("a IS DISTINCT FROM b"),
        not(RawExpr::NotDistinct(b(c(0)), b(c(1))))
    );
}

#[test]
fn case_desugars_to_nested_ite() {
    assert_eq!(
        expr_of("CASE WHEN a THEN 1 WHEN b THEN 2 END"),
        RawExpr::Ite(
            b(c(0)),
            b(int(1)),
            b(RawExpr::Ite(b(c(1)), b(int(2)), b(NULL)))
        )
    );
    assert_eq!(
        expr_of("CASE a WHEN 1 THEN b ELSE c END"),
        RawExpr::SimpleCase {
            operand: b(c(0)),
            whens: vec![(int(1), c(1))],
            else_result: b(c(2)),
        }
    );
    assert_eq!(
        expr_of("CASE a WHEN 1 THEN b WHEN 2 THEN c END"),
        RawExpr::SimpleCase {
            operand: b(c(0)),
            whens: vec![(int(1), c(1)), (int(2), c(2))],
            else_result: b(NULL),
        }
    );
}

#[test]
fn coalesce_nullif_between_in() {
    assert_eq!(
        expr_of("COALESCE(a, b, c)"),
        RawExpr::Coalesce(b(c(0)), b(RawExpr::Coalesce(b(c(1)), b(c(2)))))
    );
    assert_eq!(
        expr_of("NULLIF(a, b)"),
        RawExpr::NullIf {
            left: b(c(0)),
            right: b(c(1)),
        }
    );
    let between = RawExpr::And(
        b(op(Operator::Ge, vec![c(0), c(1)])),
        b(op(Operator::Le, vec![c(0), c(2)])),
    );
    assert_eq!(expr_of("a BETWEEN b AND c"), between);
    assert_eq!(expr_of("a NOT BETWEEN b AND c"), not(between));
    assert_eq!(
        expr_of("a IN (1, b)"),
        RawExpr::InList {
            expr: b(c(0)),
            list: vec![int(1), c(1)]
        }
    );
    assert_eq!(
        expr_of("a NOT IN (1)"),
        not(RawExpr::InList {
            expr: b(c(0)),
            list: vec![int(1)]
        })
    );
    assert_eq!(
        unsupported_reason("SELECT COALESCE(a) FROM t1"),
        "function coalesce/1"
    );
}

#[test]
fn joins_and_where() {
    assert_eq!(
        plan_of("SELECT d FROM t1, t2 WHERE t1.a = t2.a"),
        project(
            Box::new(RawPlan::Filter {
                input: join(scan("t1"), scan("t2"), TRUE),
                pred: eq(c(0), c(3)),
            }),
            vec![c(4)]
        )
    );
    assert_eq!(
        plan_of("SELECT * FROM t1 x JOIN t2 ON x.a = t2.a"),
        project(
            join(scan("t1"), scan("t2"), eq(c(0), c(3))),
            (0..5).map(c).collect()
        )
    );
    assert_eq!(
        plan_of("SELECT * FROM t1 CROSS JOIN t2"),
        plan_of("SELECT * FROM t1, t2")
    );
    assert_eq!(
        plan_of("SELECT * FROM t1 INNER JOIN t2 ON TRUE"),
        plan_of("SELECT * FROM t1, t2")
    );
}

#[test]
fn outer_joins_and_right_join_desugaring() {
    assert_eq!(
        plan_of("SELECT * FROM t1 LEFT JOIN t2 ON t1.a = t2.a"),
        project(
            Box::new(RawPlan::Join {
                kind: JoinKind::Left,
                left: scan("t1"),
                right: scan("t2"),
                on: eq(c(0), c(3)),
            }),
            (0..5).map(c).collect()
        )
    );
    assert_eq!(
        plan_of("SELECT * FROM t1 FULL OUTER JOIN t2 ON t1.a = t2.a"),
        project(
            Box::new(RawPlan::Join {
                kind: JoinKind::Full,
                left: scan("t1"),
                right: scan("t2"),
                on: eq(c(0), c(3)),
            }),
            (0..5).map(c).collect()
        )
    );
    // t1(a,b,c) RIGHT JOIN t2(a,d) ON t1.a = t2.a -> Project([2,3,4,0,1], LeftJoin(t2, t1, c(2) = c(0)))
    assert_eq!(
        plan_of("SELECT * FROM t1 RIGHT JOIN t2 ON t1.a = t2.a"),
        project(
            Box::new(project(
                Box::new(RawPlan::Join {
                    kind: JoinKind::Left,
                    left: scan("t2"),
                    right: scan("t1"),
                    on: eq(c(2), c(0)),
                }),
                vec![c(2), c(3), c(4), c(0), c(1)]
            )),
            (0..5).map(c).collect()
        )
    );
}

#[test]
fn set_operations_all_and_distinct() {
    for (sql, op, all) in [
        (
            "SELECT a FROM t1 UNION SELECT d FROM t2",
            SetOpKind::Union,
            false,
        ),
        (
            "SELECT a FROM t1 UNION DISTINCT SELECT d FROM t2",
            SetOpKind::Union,
            false,
        ),
        (
            "SELECT a FROM t1 UNION ALL SELECT d FROM t2",
            SetOpKind::Union,
            true,
        ),
        (
            "SELECT a FROM t1 INTERSECT SELECT d FROM t2",
            SetOpKind::Intersect,
            false,
        ),
        (
            "SELECT a FROM t1 INTERSECT ALL SELECT d FROM t2",
            SetOpKind::Intersect,
            true,
        ),
        (
            "SELECT a FROM t1 EXCEPT SELECT d FROM t2",
            SetOpKind::Except,
            false,
        ),
        (
            "SELECT a FROM t1 EXCEPT ALL SELECT d FROM t2",
            SetOpKind::Except,
            true,
        ),
    ] {
        assert_eq!(
            plan_of(sql),
            RawPlan::SetOp {
                op,
                all,
                left: Box::new(project(scan("t1"), vec![c(0)])),
                right: Box::new(project(scan("t2"), vec![c(1)])),
            },
            "{sql}"
        );
    }
}

#[test]
fn stars_and_aliases_resolve_names() {
    assert_eq!(
        plan_of("SELECT t2.* FROM t1, t2"),
        project(join(scan("t1"), scan("t2"), TRUE), vec![c(3), c(4)])
    );
    assert_eq!(expr_of("t1.b"), c(1), "a table name qualifies its columns");
    assert_eq!(fails("SELECT t1.a FROM t1 AS x"), "unknown table in t1.a");
    assert_eq!(fails("SELECT a FROM t1, t2"), "ambiguous column a");
    assert_eq!(fails("SELECT z FROM t1"), "unknown column z");
    assert_eq!(fails("SELECT * FROM nope"), "unknown table nope");
    assert_eq!(fails("SELECT *"), "* without FROM");
    assert_eq!(fails("SELECT x.* FROM t1"), "unknown table x");
    assert_eq!(expr_of("A"), c(0), "unquoted names fold to lower case");
    assert_eq!(fails(r#"SELECT "A" FROM t1"#), "unknown column A");
}

#[test]
fn derived_tables_rename_and_scope() {
    assert_eq!(
        plan_of("SELECT y.k FROM (SELECT b AS k, c FROM t1) AS y"),
        project(Box::new(project(scan("t1"), vec![c(1), c(2)])), vec![c(0)])
    );
    assert!(query("SELECT q FROM (SELECT a, b FROM t1) AS y(p, q)").is_ok());
    assert_eq!(
        plan_of("SELECT * FROM (SELECT a FROM t1 ORDER BY a LIMIT 2 OFFSET 1) AS y"),
        project(
            Box::new(RawPlan::Limit {
                input: Box::new(project(scan("t1"), vec![c(0)])),
                order: vec![SortKey {
                    col: 0,
                    desc: false,
                    nulls_first: false,
                }],
                fetch: Some(2),
                offset: 1,
            }),
            vec![c(0)]
        )
    );
    // An inner ORDER BY on a non-output column adds an extra column and projects it off after Limit.
    assert_eq!(
        plan_of("SELECT * FROM (SELECT a FROM t1 ORDER BY b LIMIT 1) AS y"),
        project(
            Box::new(project(
                Box::new(RawPlan::Limit {
                    input: Box::new(project(scan("t1"), vec![c(0), c(1)])),
                    order: vec![SortKey {
                        col: 1,
                        desc: false,
                        nulls_first: false,
                    }],
                    fetch: Some(1),
                    offset: 0,
                }),
                vec![c(0)]
            )),
            vec![c(0)]
        )
    );
}

#[test]
fn distinct_union_all_and_values() {
    assert_eq!(
        plan_of("SELECT DISTINCT a FROM t1"),
        RawPlan::Distinct(Box::new(project(scan("t1"), vec![c(0)])))
    );
    assert_eq!(plan_of("SELECT ALL a FROM t1"), plan_of("SELECT a FROM t1"));
    assert_eq!(
        query("VALUES (1, NULL), (2, 3)").unwrap(),
        root(
            RawPlan::Values {
                arity: 2,
                rows: vec![vec![int(1), NULL], vec![int(2), int(3)]]
            },
            2
        )
    );
    assert_eq!(
        plan_of("SELECT a FROM t1 UNION ALL SELECT d FROM t2"),
        RawPlan::SetOp {
            op: SetOpKind::Union,
            all: true,
            left: Box::new(project(scan("t1"), vec![c(0)])),
            right: Box::new(project(scan("t2"), vec![c(1)])),
        }
    );
    assert_eq!(
        fails("SELECT a, b FROM t1 UNION ALL SELECT d FROM t2"),
        "set operation sides differ in arity"
    );
}

#[test]
fn order_by_alias_ordinal_and_hidden_expression() {
    let key = |col, desc, nulls_first| SortKey {
        col,
        desc,
        nulls_first,
    };
    assert_eq!(
        query("SELECT a AS x, b FROM t1 ORDER BY x DESC, 2, c NULLS FIRST LIMIT 5 OFFSET 2")
            .unwrap(),
        RawQuery {
            params: Vec::new(),
            plan: project(scan("t1"), vec![c(0), c(1), c(2)]),
            order: vec![
                key(0, true, true),
                key(1, false, false),
                key(2, false, true)
            ],
            fetch: Some(5),
            offset: 2,
            width: 2,
        }
    );
    // An ORDER BY expression equal to a select-list expression reuses its column.
    assert_eq!(
        query("SELECT a + 1 FROM t1 ORDER BY a + 1").unwrap().width,
        1
    );
    assert_eq!(
        fails("SELECT a FROM t1 ORDER BY 2"),
        "order by ordinal 2 out of range"
    );
    assert_eq!(
        unsupported_reason("SELECT DISTINCT a FROM t1 ORDER BY b"),
        "order by non-output column with distinct"
    );
    assert!(query("SELECT DISTINCT a FROM t1 ORDER BY a").is_ok());
    assert_eq!(
        query("SELECT a FROM t1 UNION ALL SELECT d FROM t2 ORDER BY a DESC")
            .unwrap()
            .order,
        vec![key(0, true, true)]
    );
    assert_eq!(
        unsupported_reason("SELECT a FROM t1 UNION ALL SELECT d FROM t2 ORDER BY d"),
        "order by non-output column with set operation"
    );
}

#[test]
fn a_parenthesized_ordinal_is_an_ordinal() {
    let by_two = query("SELECT a, b FROM t1 ORDER BY (2)").unwrap();
    assert_eq!(
        (by_two.order.first().map(|k| k.col), by_two.width),
        (Some(1), 2)
    );
    assert_eq!(
        fails("SELECT a FROM t1 ORDER BY ((3))"),
        "order by ordinal 3 out of range"
    );
    assert_eq!(
        query("SELECT a FROM t1 UNION ALL SELECT d FROM t2 ORDER BY (1)")
            .unwrap()
            .order
            .len(),
        1
    );
}

/// PostgreSQL folds a minus sign into an integer constant, so `ORDER BY -1` is an ordinal and
/// fails as an out-of-range one does ("ORDER BY position -1 is not in select list"), where it
/// used to sort by a constant.
#[test]
fn a_negated_integer_in_order_by_is_an_ordinal() {
    for (sql, k) in [
        ("SELECT a FROM t1 ORDER BY -1", -1),
        ("SELECT a FROM t1 ORDER BY - 1", -1),
        ("SELECT a FROM t1 ORDER BY -(1)", -1),
        ("SELECT a FROM t1 ORDER BY (-0)", 0),
        (
            "SELECT a FROM t1 UNION ALL SELECT d FROM t2 ORDER BY -1",
            -1,
        ),
    ] {
        assert_eq!(
            fails(sql),
            format!("order by ordinal {k} out of range"),
            "{sql}"
        );
    }
    // Two minus signs fold to the ordinal 1.
    let by_one = query("SELECT a, b FROM t1 ORDER BY - -1").unwrap();
    assert_eq!(by_one.order.first().map(|k| k.col), Some(0));
    // A unary plus is an operator, not part of the constant: a constant sort key.
    let by_plus = query("SELECT a FROM t1 ORDER BY +1").unwrap();
    assert_eq!(
        (by_plus.order.first().map(|k| k.col), by_plus.width),
        (Some(1), 1)
    );
}

/// PostgreSQL rejects every non-integer constant in `ORDER BY` (`'x'`, `NULL`, `TRUE`, `1.5`,
/// `-1.5`), while expressions built with operators (`+1.5`, `1 + 1`, `NOT TRUE`) stay sort keys.
#[test]
fn non_integer_constants_in_order_by_fail() {
    for sql in [
        "SELECT a FROM t1 ORDER BY 'x'",
        "SELECT a FROM t1 ORDER BY ('x')",
        "SELECT a FROM t1 ORDER BY NULL",
        "SELECT a FROM t1 ORDER BY (NULL)",
        "SELECT a FROM t1 ORDER BY TRUE",
        "SELECT a FROM t1 ORDER BY FALSE",
        "SELECT a FROM t1 ORDER BY 1.5",
        "SELECT a FROM t1 ORDER BY -1.5",
        "SELECT a FROM t1 ORDER BY -(1.5)",
        "SELECT a FROM t1 ORDER BY - -1.5",
        "SELECT a FROM t1 UNION ALL SELECT d FROM t2 ORDER BY 'x'",
    ] {
        assert_eq!(fails(sql), "non-integer constant in order by", "{sql}");
    }
    for sql in [
        "SELECT a FROM t1 ORDER BY +1.5",
        "SELECT a FROM t1 ORDER BY 1 + 1",
        "SELECT a FROM t1 ORDER BY NOT TRUE",
    ] {
        assert!(query(sql).is_ok(), "{sql}");
    }
}

/// PostgreSQL raises an error for negative `LIMIT` and `OFFSET` counts; non-constant
/// expressions remain `unsupported`.
#[test]
fn negative_limit_and_offset_fail() {
    for (sql, msg) in [
        ("SELECT a FROM t1 LIMIT -1", "limit must not be negative"),
        ("SELECT a FROM t1 LIMIT (-1)", "limit must not be negative"),
        ("SELECT a FROM t1 OFFSET -1", "offset must not be negative"),
        (
            "SELECT a FROM t1 OFFSET (-1)",
            "offset must not be negative",
        ),
    ] {
        assert_eq!(fails(sql), msg, "{sql}");
    }
    assert_eq!(query("SELECT a FROM t1 LIMIT - -2").unwrap().fetch, Some(2));
    assert_eq!(
        query("SELECT a FROM t1 FETCH FIRST 2 ROWS ONLY")
            .unwrap()
            .fetch,
        Some(2)
    );
    assert_eq!(
        unsupported_reason("SELECT a FROM t1 LIMIT NULL"),
        "limit expression"
    );
    assert_eq!(
        unsupported_reason("SELECT a FROM t1 OFFSET a"),
        "offset expression"
    );
}

#[test]
fn a_table_name_or_alias_given_twice_in_from_fails() {
    for (sql, name) in [
        ("SELECT * FROM t1, t1", "t1"),
        ("SELECT * FROM t1 JOIN t1 ON TRUE", "t1"),
        ("SELECT * FROM t1 AS x, t2 AS x", "x"),
        ("SELECT * FROM t1, t2 AS t1", "t1"),
        ("SELECT * FROM t1, (SELECT a FROM t2) AS t1", "t1"),
        ("SELECT * FROM (t1 JOIN t2 ON TRUE) CROSS JOIN t2", "t2"),
    ] {
        assert_eq!(
            fails(sql),
            format!("table name {name} specified more than once"),
            "{sql}"
        );
    }
    assert!(query("SELECT * FROM t1, t1 AS x").is_ok());
    assert!(query("SELECT * FROM (SELECT a FROM t1), (SELECT a FROM t1)").is_ok());
}

#[test]
fn unsupported_constructs_name_the_construct() {
    let cases = [
        ("SELECT total(a) FROM t1", "aggregate"),
        ("SELECT string_agg(a, ',') FROM t1", "aggregate"),
        (
            "SELECT a FROM t1 GROUP BY CUBE(a, b, c, a, b, c, a)",
            "too many grouping sets",
        ),
        ("SELECT a FROM t1 GROUP BY ALL", "group by all"),
        (
            "WITH RECURSIVE w(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM w LIMIT 3) SELECT * FROM w",
            "order by or limit in recursive cte",
        ),
        (
            "SELECT (SELECT max(t1.a) FROM t2) FROM t1",
            "outer aggregate",
        ),
        (
            "SELECT a FROM t1 WHERE a = ANY (ARRAY[1, 2])",
            "quantified comparison with an array",
        ),
        ("SELECT * FROM t1 JOIN t2 USING (a)", "join USING"),
        ("SELECT * FROM t1 NATURAL JOIN t2", "natural join"),
        (
            "SELECT CAST(a AS VARCHAR(5)) FROM t1",
            "cast with length limit",
        ),
        ("SELECT TRY_CAST(a AS INT) FROM t1", "cast TryCast"),
        ("SELECT a ILIKE 'x' FROM t1", "expression ILike"),
        ("SELECT ~a FROM t1", "unary operator BitwiseNot"),
        ("SELECT a & b FROM t1", "binary operator BitwiseAnd"),
        ("SELECT lag(a) OVER () FROM t1", "window function"),
        ("SELECT a FROM t1 LIMIT a", "limit expression"),
        ("SELECT * FROM v", "view"),
        (
            "SELECT * FROM p",
            "table changed by unsupported statement Update",
        ),
    ];
    for (sql, reason) in cases {
        assert_eq!(unsupported_reason(sql), reason, "{sql}");
    }
}

#[test]
fn parse_errors_and_non_queries_fail() {
    assert!(matches!(query("SELEC 1"), Err(Reject::Fail(_))));
    assert!(matches!(query("SELECT 1; SELECT 2"), Err(Reject::Fail(_))));
    assert!(matches!(query("DROP TABLE t1"), Err(Reject::Fail(_))));
}

fn plan(cat: &Catalog, sql: &str) -> StatementPlan {
    plan_statement(cat, &parse_statement(sql).unwrap())
}

fn skipped(reject: Reject) -> Action {
    Action::Skip {
        reject,
        edit: Edit::Nothing,
    }
}

#[test]
fn create_table_and_insert() {
    let cat = catalog();
    let mut t3 = columns(&["x", "y", "z", "w"]);
    t3[0].ty = TypeName::Int4;
    t3[1].ty = TypeName::Text;
    t3[2].ty = TypeName::Text;
    t3[2].char_limit = Some(CharLimit::Varchar(10));
    t3[3].ty = TypeName::Bool;
    assert_eq!(
        plan(
            &cat,
            "CREATE TABLE t3(x INTEGER PRIMARY KEY, y TEXT NOT NULL, z VARCHAR(10), w BOOLEAN)"
        ),
        StatementPlan {
            action: Action::Apply {
                change: Some(Change::CreateTable {
                    name: "t3".into(),
                    columns: vec![
                        TypeName::Int4,
                        TypeName::Text,
                        TypeName::Text,
                        TypeName::Bool
                    ],
                }),
                edit: Edit::CreateTable("t3".into(), t3),
            },
            changes: Changes::Tables(vec!["t3".into()]),
        }
    );
    assert!(matches!(
        plan(&cat, "CREATE TABLE t4(x FLOAT)").action,
        Action::Apply {
            change: Some(Change::CreateTable { .. }),
            ..
        }
    ));
    let p = plan(&cat, "INSERT INTO t1(c, a) VALUES (1, 2)");
    assert_eq!(
        p.action,
        Action::Apply {
            change: Some(Change::Insert {
                table: "t1".into(),
                columns: vec![2, 0],
                query: root(
                    RawPlan::Values {
                        arity: 2,
                        rows: vec![vec![int(1), int(2)]]
                    },
                    2
                ),
            }),
            edit: Edit::Nothing,
        }
    );
    assert_eq!(p.changes, Changes::Tables(vec!["t1".into()]));
    assert!(matches!(
        plan(&cat, "INSERT INTO t2 SELECT a, b FROM t1").action,
        Action::Apply { change: Some(Change::Insert { columns, .. }), .. } if columns == vec![0, 1]
    ));
    for (sql, reject) in [
        (
            "INSERT INTO t1(z) VALUES (1)",
            Reject::Fail("unknown column z in t1".into()),
        ),
        (
            "INSERT INTO t1(a, a) VALUES (1, 2)",
            Reject::Fail("duplicate column a".into()),
        ),
        (
            "INSERT INTO t1(a, b) VALUES (1)",
            Reject::Fail("insert source arity differs from the column list".into()),
        ),
        (
            "INSERT INTO t1 VALUES (1, 2, 3, 4)",
            Reject::Fail("insert has more expressions than target columns".into()),
        ),
        (
            "CREATE TABLE t5(x INTEGER DEFAULT 1)",
            Reject::Unsupported("column option Default".into()),
        ),
        (
            "CREATE TABLE t5(x BYTEA)",
            Reject::Unsupported("type Bytea".into()),
        ),
        (
            "CREATE TABLE t5 AS SELECT 1",
            Reject::Unsupported("create table as".into()),
        ),
        (
            "CREATE TABLE IF NOT EXISTS t5(x INT)",
            Reject::Unsupported("create table options".into()),
        ),
        (
            "CREATE TABLE t5(x INT, x INT)",
            Reject::Fail("duplicate column x".into()),
        ),
    ] {
        assert_eq!(plan(&cat, sql).action, skipped(reject), "{sql}");
    }
}

/// The type of the one column of `CREATE TABLE t5(x <ty>)`, or why it has none.
fn column_type_of(ty: &str) -> std::result::Result<TypeName, Reject> {
    match plan(&catalog(), &format!("CREATE TABLE t5(x {ty})")).action {
        Action::Apply {
            change: Some(Change::CreateTable { columns, .. }),
            ..
        } => match columns.as_slice() {
            [ty] => Ok(*ty),
            other => panic!("{other:?}"),
        },
        Action::Skip { reject, .. } => Err(reject),
        other @ (Action::Apply { .. } | Action::Query(_)) => panic!("{other:?}"),
    }
}

#[test]
fn int4_and_int8_map_to_distinct_wire_types() {
    for ty in ["SMALLINT", "INT2"] {
        assert_eq!(column_type_of(ty), Ok(TypeName::Int2), "{ty}");
    }
    for ty in ["INT", "INTEGER", "INT4"] {
        assert_eq!(column_type_of(ty), Ok(TypeName::Int4), "{ty}");
    }
    for ty in ["INT8", "BIGINT"] {
        assert_eq!(column_type_of(ty), Ok(TypeName::Int), "{ty}");
    }
    for ty in ["SMALLINT(4)", "INT2(4)", "INT(4)", "INT4(4)", "INT8(4)"] {
        assert_eq!(
            column_type_of(ty),
            Err(Reject::Unsupported("type with display width".into())),
            "{ty}"
        );
    }
}

/// A catalog with `s(x, y VARCHAR(3))`, as `CREATE TABLE` records it.
fn varchar_catalog() -> Catalog {
    let mut cat = catalog();
    let StatementPlan {
        action: Action::Apply { edit, .. },
        ..
    } = plan(&cat, "CREATE TABLE s(x INTEGER, y VARCHAR(3))")
    else {
        panic!("not applied")
    };
    cat.apply(edit);
    cat
}

#[test]
fn a_string_literal_longer_than_its_varchar_column_is_unsupported() {
    let cat = varchar_catalog();
    let over = skipped(Reject::Unsupported(
        "string longer than its varchar(n) column".into(),
    ));
    // PostgreSQL truncates `'abc   '` to `abc`, and rejects `'abcd'`: neither is modelled.
    for sql in [
        "INSERT INTO s VALUES (1, 'abcd')",
        "INSERT INTO s VALUES (1, 'abc   ')",
        "INSERT INTO s VALUES (1, 'ab'), (2, ('abcd'))",
        "INSERT INTO s(y, x) VALUES ('abcd', 1)",
    ] {
        assert_eq!(plan(&cat, sql).action, over, "{sql}");
    }
    // Characters are counted, not bytes; a value that fits, and a computed value, are sent.
    for sql in [
        "INSERT INTO s VALUES (1, 'abc')",
        "INSERT INTO s VALUES (1, 'é€x')",
        "INSERT INTO s VALUES (1, NULL)",
        "INSERT INTO s VALUES (1, 'ab' || 'cd')",
        "INSERT INTO s SELECT 1, 'abcd'",
    ] {
        assert!(
            matches!(
                plan(&cat, sql).action,
                Action::Apply {
                    change: Some(Change::Insert { .. }),
                    ..
                }
            ),
            "{sql}"
        );
    }
    assert_eq!(
        column_type_of("VARCHAR(MAX)"),
        Err(Reject::Unsupported("varchar(max)".into()))
    );
}

#[test]
fn char_columns_map_to_bpchar_and_pad_insert_literals() {
    for ty in ["CHAR", "CHAR(1)", "CHAR(25)", "CHARACTER", "CHARACTER(10)"] {
        assert_eq!(column_type_of(ty), Ok(TypeName::Bpchar), "{ty}");
    }
    assert_eq!(
        column_type_of("CHAR(MAX)"),
        Err(Reject::Unsupported("char(max)".into()))
    );
    assert_eq!(
        column_type_of("CHAR(4 OCTETS)"),
        Err(Reject::Unsupported("char length in octets".into()))
    );
    let mut cat = catalog();
    let StatementPlan {
        action: Action::Apply { edit, .. },
        ..
    } = plan(&cat, "CREATE TABLE c(id INTEGER, code CHAR(4), flag CHAR)")
    else {
        panic!("not applied")
    };
    cat.apply(edit);
    // Shorter literals, trailing spaces, and over-length strings are wrapped in `PadBpchar`
    // so runtime evaluation pads or raises a SQL runtime error uniformly across `VALUES`,
    // `INSERT ... SELECT`, and `ORDER BY` / `LIMIT` sources.
    let pad = |s: &str, len: u32| RawExpr::PadBpchar {
        expr: Box::new(RawExpr::Cast {
            expr: Box::new(RawExpr::Lit(Literal::Text(s.into()))),
            ty: TypeName::Bpchar,
        }),
        len,
    };
    assert_eq!(
        plan(
            &cat,
            "INSERT INTO c VALUES (1, 'ab', 'x'), (2, 'ab    ', 'y  ')"
        )
        .action,
        Action::Apply {
            change: Some(Change::Insert {
                table: "c".into(),
                columns: vec![0, 1, 2],
                query: root(
                    RawPlan::Values {
                        arity: 3,
                        rows: vec![
                            vec![int(1), pad("ab", 4), pad("x", 1)],
                            vec![int(2), pad("ab    ", 4), pad("y  ", 1)],
                        ],
                    },
                    3
                ),
            }),
            edit: Edit::Nothing,
        }
    );
    // Over-length strings are lowered to `PadBpchar` so `exec` raises a SQL runtime error
    // rather than skipping as `unsupported`.
    assert_eq!(
        plan(&cat, "INSERT INTO c VALUES (1, 'abcde', 'x')").action,
        Action::Apply {
            change: Some(Change::Insert {
                table: "c".into(),
                columns: vec![0, 1, 2],
                query: root(
                    RawPlan::Values {
                        arity: 3,
                        rows: vec![vec![int(1), pad("abcde", 4), pad("x", 1)]],
                    },
                    3
                ),
            }),
            edit: Edit::Nothing,
        }
    );
    // Explicit cast to `CHAR(n)` / `CHAR` stays unsupported ("cast with length limit").
    assert_eq!(
        query_of(
            &cat,
            &parse_statement("SELECT CAST('ab' AS CHAR(4))").unwrap()
        ),
        Err(Reject::Unsupported("cast with length limit".into()))
    );
}

#[test]
fn char_columns_wrap_select_and_limit_inserts_with_pad_bpchar() {
    let mut cat = catalog();
    let StatementPlan {
        action: Action::Apply { edit, .. },
        ..
    } = plan(&cat, "CREATE TABLE c(id INTEGER, code CHAR(4), flag CHAR)")
    else {
        panic!("not applied")
    };
    cat.apply(edit);
    let StatementPlan {
        action:
            Action::Apply {
                change: Some(Change::Insert { query: sel_q, .. }),
                ..
            },
        ..
    } = plan(&cat, "INSERT INTO c SELECT a, 'z', 'q' FROM t1")
    else {
        panic!("expected Apply Insert for INSERT ... SELECT into CHAR(n)");
    };
    let RawPlan::Project { exprs, .. } = &sel_q.plan else {
        panic!("expected Project, got {:?}", sel_q.plan);
    };
    assert!(matches!(exprs[1], RawExpr::PadBpchar { len: 4, .. }));
    assert!(matches!(exprs[2], RawExpr::PadBpchar { len: 1, .. }));

    let StatementPlan {
        action:
            Action::Apply {
                change: Some(Change::Insert { query: lim_q, .. }),
                ..
            },
        ..
    } = plan(&cat, "INSERT INTO c VALUES (1, 'ab', 'x') LIMIT 1")
    else {
        panic!("expected Apply Insert for INSERT ... VALUES ... LIMIT into CHAR(n)");
    };
    let RawPlan::Project { input, exprs } = &lim_q.plan else {
        panic!("expected Project above Limit, got {:?}", lim_q.plan);
    };
    assert!(matches!(input.as_ref(), RawPlan::Limit { .. }));
    assert!(matches!(exprs[1], RawExpr::PadBpchar { len: 4, .. }));
    assert!(matches!(exprs[2], RawExpr::PadBpchar { len: 1, .. }));
}

/// PostgreSQL fills the trailing columns an `INSERT` without a column list leaves out with their
/// defaults, `NULL` here.
#[test]
fn an_insert_without_a_column_list_may_leave_trailing_columns_null() {
    let cat = catalog();
    assert_eq!(
        plan(&cat, "INSERT INTO t1 VALUES (1)").action,
        Action::Apply {
            change: Some(Change::Insert {
                table: "t1".into(),
                columns: vec![0],
                query: root(
                    RawPlan::Values {
                        arity: 1,
                        rows: vec![vec![int(1)]]
                    },
                    1
                ),
            }),
            edit: Edit::Nothing,
        }
    );
    assert!(matches!(
        plan(&cat, "INSERT INTO t1 SELECT a, d FROM t2").action,
        Action::Apply { change: Some(Change::Insert { columns, .. }), .. } if columns == vec![0, 1]
    ));
}

#[test]
fn statements_classify_and_name_what_they_change() {
    let cat = catalog();
    let accept = Action::Apply {
        change: None,
        edit: Edit::Nothing,
    };
    assert_eq!(
        plan(&cat, "UPDATE t1 SET a = 1"),
        StatementPlan {
            action: skipped(Reject::Unsupported("statement Update".into())),
            changes: Changes::Tables(vec!["t1".into()]),
        }
    );
    assert_eq!(
        plan(&cat, "DELETE FROM t2").changes,
        Changes::Tables(vec!["t2".into()])
    );
    assert_eq!(plan(&cat, "BEGIN TRANSACTION").changes, Changes::Nothing);
    assert_eq!(plan(&cat, "ROLLBACK").changes, Changes::Unknown);
    assert_eq!(plan(&cat, "CREATE INDEX i ON t1(a)").action, accept);
    assert_eq!(plan(&cat, "DROP INDEX i").action, accept);
    assert_eq!(
        plan(&cat, "DROP TABLE t1").action,
        Action::Apply {
            change: Some(Change::DropTable { name: "t1".into() }),
            edit: Edit::Remove("t1".into()),
        }
    );
    assert_eq!(plan(&cat, "DROP TABLE IF EXISTS t9").action, accept);
    assert_eq!(
        plan(&cat, "DROP TABLE t9").action,
        skipped(Reject::Fail("unknown relation t9".into()))
    );
    assert_eq!(
        plan(&cat, "CREATE VIEW w AS SELECT a FROM t1").action,
        Action::Skip {
            reject: Reject::Unsupported("statement CreateView".into()),
            edit: Edit::RegisterView("w".into()),
        }
    );
    assert_eq!(
        plan(&cat, "DROP VIEW v").action,
        Action::Skip {
            reject: Reject::Unsupported("view".into()),
            edit: Edit::Remove("v".into()),
        }
    );
    assert_eq!(
        plan(&cat, "INSERT INTO p VALUES (1)").action,
        skipped(Reject::Unsupported(
            "table changed by unsupported statement Update".into()
        ))
    );
    assert_eq!(
        plan(&cat, "SELECT a FROM t1").action,
        Action::Query(root(project(scan("t1"), vec![c(0)]), 1))
    );
}

#[test]
fn poisoning_unknown_changes_poisons_every_table() {
    let mut cat = catalog();
    cat.poison(&Changes::Unknown, "unsupported statement Rollback");
    let poisoned = Err(Reject::Unsupported(
        "table changed by unsupported statement Rollback".into(),
    ));
    assert_eq!(cat.table("t1"), poisoned);
    assert_eq!(cat.table("new"), poisoned);
}

#[test]
fn plain_create_table_matches_the_builder() {
    // `create_table` refuses anything that differs from the builder's plain table; this checks
    // that the parser's plain table is the builder's.
    let cat = Catalog::default();
    assert!(matches!(
        plan(
            &cat,
            "CREATE TABLE t(a INTEGER, b TEXT, PRIMARY KEY (a), UNIQUE (b))"
        )
        .action,
        Action::Apply {
            change: Some(_),
            ..
        }
    ));
}

#[test]
fn aggregates_group_by_and_having() {
    use crate::raw::{AggOp, RawAggCall};

    // Scalar aggregate: COUNT(*), SUM(DISTINCT a) FILTER (WHERE b > 0)
    let scalar = plan_of("SELECT COUNT(*), SUM(DISTINCT a) FILTER (WHERE b > 0) FROM t1");
    assert_eq!(
        scalar,
        project(
            Box::new(RawPlan::Aggregate {
                input: Box::new(project(
                    scan("t1"),
                    vec![op(Operator::Gt, vec![c(1), int(0)]), c(0)],
                )),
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
                        op: AggOp::Sum,
                        args: vec![1],
                        distinct: true,
                        filter: Some(0),
                        order: vec![],
                    },
                ],
            }),
            vec![c(0), c(1)],
        )
    );

    // Grouped aggregate with HAVING, GROUP BY ordinal and alias, and aggregate in ORDER BY.
    assert!(query("SELECT a, COUNT(*) FROM t1 GROUP BY a HAVING SUM(b) > 10").is_ok());
    assert!(query("SELECT a AS k, COUNT(b) FROM t1 GROUP BY 1 ORDER BY COUNT(b) DESC").is_ok());
    assert!(query("SELECT a + 1 AS k, AVG(b) FROM t1 GROUP BY k").is_ok());
    assert!(query("SELECT COUNT(*) FROM t1 GROUP BY ()").is_ok());
    assert!(query("SELECT MIN(a), MAX(b) FROM t1").is_ok());

    // Invalid aggregate queries fail.
    assert!(fails("SELECT a, COUNT(*) FROM t1").contains("GROUP BY"));
    assert_eq!(
        fails("SELECT SUM(COUNT(a)) FROM t1"),
        "aggregate functions are not allowed here"
    );
    assert_eq!(
        fails("SELECT a FROM t1 WHERE COUNT(*) > 1"),
        "aggregate functions are not allowed here"
    );
    assert_eq!(
        fails("SELECT a FROM t1 GROUP BY COUNT(*)"),
        "aggregate functions are not allowed here"
    );
    assert!(fails("SELECT a FROM t1 GROUP BY 5").contains("out of range"));
}

fn outer(depth: usize, index: usize) -> RawExpr {
    RawExpr::Col { depth, index }
}

#[expect(
    clippy::unnecessary_box_returns,
    reason = "builds the boxed inputs of expected plans"
)]
fn filter(input: Box<RawPlan>, pred: RawExpr) -> Box<RawPlan> {
    Box::new(RawPlan::Filter { input, pred })
}

fn quant(quant: Quant, plan: RawPlan, pred: RawExpr) -> RawExpr {
    RawExpr::Quant {
        quant,
        plan: Box::new(plan),
        pred: b(pred),
    }
}

/// `t2.d` of every row of `t2`.
fn t2_d() -> RawPlan {
    project(scan("t2"), vec![c(1)])
}

#[test]
fn exists_in_any_all_and_scalar_subqueries() {
    // `EXISTS` is `any` of `TRUE`; the subquery's `t1.a` is one frame out.
    assert_eq!(
        plan_of("SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a)"),
        project(
            filter(
                scan("t1"),
                quant(
                    Quant::Any,
                    project(filter(scan("t2"), eq(c(0), outer(1, 0))), vec![int(1)]),
                    TRUE,
                ),
            ),
            vec![c(0)],
        )
    );
    assert_eq!(
        expr_of("NOT EXISTS (SELECT a, d FROM t2)"),
        not(quant(
            Quant::Any,
            project(scan("t2"), vec![c(0), c(1)]),
            TRUE
        ))
    );
    // `x IN (q)` is `x = ANY (q)`: in the predicate the subquery's row is depth 0 and `x`
    // moves one frame out.
    let a_in = quant(Quant::Any, t2_d(), eq(outer(1, 0), c(0)));
    assert_eq!(expr_of("a IN (SELECT d FROM t2)"), a_in);
    assert_eq!(expr_of("a = ANY (SELECT d FROM t2)"), a_in);
    assert_eq!(expr_of("a NOT IN (SELECT d FROM t2)"), not(a_in));
    assert_eq!(
        expr_of("a < SOME (SELECT d FROM t2)"),
        quant(
            Quant::Any,
            t2_d(),
            op(Operator::Lt, vec![outer(1, 0), c(0)])
        )
    );
    assert_eq!(
        expr_of("b + 1 >= ALL (SELECT d FROM t2)"),
        quant(
            Quant::All,
            t2_d(),
            op(
                Operator::Ge,
                vec![op(Operator::Add, vec![outer(1, 1), int(1)]), c(0)]
            )
        )
    );
    assert_eq!(
        expr_of("(SELECT d FROM t2 WHERE t2.a = t1.b)"),
        RawExpr::Scalar {
            mode: ScalarMode::ErrorOnMany,
            plan: Box::new(project(
                filter(scan("t2"), eq(c(0), outer(1, 1))),
                vec![c(1)]
            )),
        }
    );
}

#[test]
fn correlated_names_resolve_outward() {
    let scalar = |plan| RawExpr::Scalar {
        mode: ScalarMode::ErrorOnMany,
        plan: Box::new(plan),
    };
    // The innermost level with the name wins: `a` is `t2.a`, `c` is `t1.c`.
    assert_eq!(
        expr_of("(SELECT a + c FROM t2)"),
        scalar(project(
            scan("t2"),
            vec![op(Operator::Add, vec![c(0), outer(1, 2)])]
        ))
    );
    // Two levels out.
    assert_eq!(
        expr_of("(SELECT (SELECT t1.c FROM t2 AS x) FROM t2)"),
        scalar(project(
            scan("t2"),
            vec![scalar(project(scan("t2"), vec![outer(2, 2)]))]
        ))
    );
    // A `VALUES` row has no row of its own: depth 0 is the enclosing level's row.
    assert_eq!(
        expr_of("a IN (VALUES (b), (1))"),
        quant(
            Quant::Any,
            RawPlan::Values {
                arity: 1,
                rows: vec![vec![c(1)], vec![int(1)]],
            },
            eq(outer(1, 0), c(0)),
        )
    );
    // A derived table of a subquery sees the enclosing level, not its siblings.
    assert!(query("SELECT (SELECT x FROM (SELECT t1.a AS x) AS s) FROM t1").is_ok());
    // A qualifier that names a relation of a level stops the search there.
    assert_eq!(
        fails("SELECT (SELECT t2.b FROM t2) FROM t1"),
        "unknown column t2.b"
    );
    assert_eq!(
        fails("SELECT (SELECT z FROM t2) FROM t1"),
        "unknown column z"
    );
    assert_eq!(
        fails("SELECT (SELECT a FROM t2, t2 AS y) FROM t1"),
        "ambiguous column a"
    );
    assert_eq!(
        fails("SELECT a FROM t1 WHERE a IN (SELECT a, d FROM t2)"),
        "subquery returns 2 columns"
    );
    assert_eq!(
        fails("SELECT (SELECT a, d FROM t2) FROM t1"),
        "subquery returns 2 columns"
    );
}

#[test]
fn subqueries_of_aggregated_queries_read_grouping_keys() {
    // After aggregation the enclosing row is the `Aggregate`'s: `t1.a` is its key column 0.
    let RawPlan::Project { exprs, .. } =
        plan_of("SELECT a FROM t1 GROUP BY a HAVING EXISTS (SELECT 1 FROM t2 WHERE t2.d = t1.a)")
    else {
        panic!("not a projection")
    };
    assert_eq!(exprs, vec![c(0)]);
    assert!(
        fails("SELECT a FROM t1 GROUP BY a HAVING EXISTS (SELECT 1 FROM t2 WHERE t2.d = t1.b)")
            .contains("ungrouped column t1.b")
    );
    assert!(fails("SELECT count(*), (SELECT t1.a) FROM t1").contains("ungrouped column t1.a"));
    // In `WHERE` the enclosing row is the `FROM` row.
    assert!(
        query("SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE t2.d = t1.b) GROUP BY a")
            .is_ok()
    );
    // A column of an enclosing level is a constant of the subquery's groups, and an aggregate
    // that also reads the subquery's own columns is the subquery's.
    assert!(query("SELECT (SELECT count(*) + t1.a FROM t2) FROM t1").is_ok());
    assert!(query("SELECT (SELECT sum(d + t1.a) FROM t2) FROM t1").is_ok());
    assert_eq!(
        unsupported_reason("SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE d = max(t1.b))"),
        "outer aggregate"
    );
}

/// The plans of the M3.4 end-to-end targets (`SPEC.md` §12), which the Lean side states
/// as `Examples.countPlan` and `Examples.existsExceptPlan` in `Rewrite/Decorrelate.lean`.
#[test]
fn m3_4_target_plans() {
    use crate::raw::{AggOp, RawAggCall};

    let mut cat = Catalog::default();
    cat.apply(Edit::CreateTable("l".into(), columns(&["k"])));
    cat.apply(Edit::CreateTable("r".into(), columns(&["k", "v"])));
    let plan = |sql: &str| query_of(&cat, &parse_statement(sql).unwrap()).unwrap().plan;
    let correlated = filter(scan("r"), eq(c(0), outer(1, 0)));
    // Target 2: `COUNT(*)` over an empty argument projection, under a projection to its
    // one column, as an `errorOnMany` scalar subquery.
    assert_eq!(
        plan("SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k = l.k)"),
        project(
            filter(
                scan("l"),
                eq(
                    c(0),
                    RawExpr::Scalar {
                        mode: ScalarMode::ErrorOnMany,
                        plan: Box::new(project(
                            Box::new(RawPlan::Aggregate {
                                input: Box::new(project(correlated.clone(), vec![])),
                                group: None,
                                calls: vec![RawAggCall {
                                    op: AggOp::CountStar,
                                    args: vec![],
                                    distinct: false,
                                    filter: None,
                                    order: vec![],
                                }],
                            }),
                            vec![c(0)],
                        )),
                    },
                ),
            ),
            vec![c(0)],
        )
    );
    // Target 1: `EXISTS` of a distinct `EXCEPT` whose right side is `SELECT 10`.
    assert_eq!(
        plan("SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k EXCEPT SELECT 10)"),
        project(
            filter(
                scan("l"),
                quant(
                    Quant::Any,
                    RawPlan::SetOp {
                        op: SetOpKind::Except,
                        all: false,
                        left: Box::new(project(correlated, vec![c(1)])),
                        right: Box::new(project(
                            Box::new(RawPlan::Values {
                                arity: 0,
                                rows: vec![vec![]],
                            }),
                            vec![int(10)],
                        )),
                    },
                    TRUE,
                ),
            ),
            vec![c(0)],
        )
    );
}

#[test]
fn numeric_types_and_literals() {
    let cat = catalog();
    let mut expected_cols = columns(&["a", "b", "c", "d"]);
    for col in &mut expected_cols {
        col.ty = TypeName::Numeric;
    }
    expected_cols[1].numeric_mod = Some((12, 2));
    expected_cols[2].numeric_mod = Some((10, 0));
    assert_eq!(
        plan(
            &cat,
            "CREATE TABLE tn(a DECIMAL, b DECIMAL(12, 2), c NUMERIC(10), d DEC)"
        ),
        StatementPlan {
            action: Action::Apply {
                change: Some(Change::CreateTable {
                    name: "tn".into(),
                    columns: vec![
                        TypeName::Numeric,
                        TypeName::Numeric,
                        TypeName::Numeric,
                        TypeName::Numeric,
                    ],
                }),
                edit: Edit::CreateTable("tn".into(), expected_cols),
            },
            changes: Changes::Tables(vec!["tn".into()]),
        }
    );
    assert_eq!(
        expr_of("0.06"),
        RawExpr::Lit(Literal::Numeric("0.06".into()))
    );
    assert_eq!(expr_of("1e5"), RawExpr::Lit(Literal::Numeric("1e5".into())));
    assert_eq!(
        expr_of("CAST(1 AS DECIMAL(10, 2))"),
        RawExpr::CastNumeric {
            expr: Box::new(RawExpr::Cast {
                expr: Box::new(int(1)),
                ty: TypeName::Numeric,
            }),
            precision: 10,
            scale: 2,
        }
    );
    assert_eq!(
        expr_of("CAST(1 AS NUMERIC)"),
        RawExpr::Cast {
            expr: Box::new(int(1)),
            ty: TypeName::Numeric,
        }
    );
}

#[test]
fn type_modifier_and_aggregate_regressions() {
    // TIMESTAMP(p) precision and INTERVAL qualifiers/precision are refused as unsupported
    assert!(matches!(
        column_type_of("TIMESTAMP(0)"),
        Err(Reject::Unsupported(_))
    ));
    assert!(matches!(
        column_type_of("INTERVAL YEAR TO MONTH"),
        Err(Reject::Unsupported(_))
    ));
    assert!(matches!(
        column_type_of("INTERVAL(3)"),
        Err(Reject::Unsupported(_))
    ));
    // CHAR(n) above PostgreSQL MaxAttrSize fails rather than risking OOM on INSERT padding
    assert!(matches!(
        column_type_of("CHAR(1000000000000)"),
        Err(Reject::Fail(_))
    ));
    // Disallowed statistical aggregate in WHERE fails (not unsupported)
    assert_eq!(
        fails("SELECT a FROM t1 WHERE stddev_samp(a) > 0"),
        "aggregate functions are not allowed here"
    );
    // Wildcard in non-COUNT window aggregate fails consistently with GROUP BY aggregates
    assert_eq!(
        fails("SELECT sum(*) OVER () FROM t1"),
        "wildcard argument not allowed in sum"
    );
    // FLOAT(p) / DOUBLE(p, s) precision modifiers are refused rather than silently dropped
    assert!(matches!(
        column_type_of("FLOAT(24)"),
        Err(Reject::Unsupported(_))
    ));
    // CAST(a AS T) inherits implicit output column name `a`, making `ORDER BY a` ambiguous
    assert!(
        fails("SELECT a, CAST(a AS NUMERIC(5, 2)) FROM t1 ORDER BY a").contains("ambiguous"),
        "expected ambiguous ORDER BY error"
    );
}

#[test]
fn accepted_data_type_arms_never_discard_modifiers() {
    let src = include_str!("types.rs");
    let fn_start = src
        .find("pub(crate) fn column_type")
        .expect("column_type present");
    let body = &src[fn_start..];
    let fn_end = body
        .find("\n/// Validate `NUMERIC(p, s)`")
        .expect("column_type end");
    let block = &body[..fn_end];
    // Split into match arms by `=>`, checking every arm whose RHS starts with `Ok(`.
    let mut prev_pat = "";
    for (i, segment) in block.split("=>").enumerate() {
        if i > 0 {
            let rhs = segment.trim_start();
            if rhs.starts_with("Ok(") {
                // Only look at the pattern lines belonging to this arm (after the previous arm's
                // terminating `,` or `{`).
                let pat = prev_pat
                    .rsplit_once(['{', ','])
                    .map_or(prev_pat, |(_, tail)| tail);
                assert!(
                    !pat.contains("(_)") && !pat.contains("(..)") && !pat.contains(".. }"),
                    "accepted DataType arm silently discards a modifier payload:\n{pat}"
                );
            }
        }
        prev_pat = segment;
    }
}

#[test]
fn like_and_substring() {
    let s = |v: &str| RawExpr::Lit(Literal::Text(v.into()));
    assert_eq!(
        expr_of("a LIKE '%foo%'"),
        op(Operator::Like, vec![c(0), s("%foo%")])
    );
    assert_eq!(
        expr_of("a NOT LIKE '%foo%'"),
        not(op(Operator::Like, vec![c(0), s("%foo%")]))
    );
    assert_eq!(
        expr_of("a LIKE '%!%%' ESCAPE '!'"),
        op(Operator::LikeEscape, vec![c(0), s("%!%%"), s("!")])
    );
    assert_eq!(
        expr_of("a NOT LIKE '%!%%' ESCAPE '!'"),
        not(op(Operator::LikeEscape, vec![c(0), s("%!%%"), s("!")]))
    );
    assert_eq!(
        expr_of("SUBSTRING(a FROM 2)"),
        op(Operator::SubstringFrom, vec![c(0), int(2)])
    );
    assert_eq!(
        expr_of("SUBSTRING(a FROM 1 FOR 2)"),
        op(Operator::SubstringFromFor, vec![c(0), int(1), int(2)])
    );
    assert_eq!(
        expr_of("SUBSTRING(a FOR 3)"),
        op(Operator::SubstringFromFor, vec![c(0), int(1), int(3)])
    );
    assert_eq!(
        expr_of("SUBSTRING(a, 1, 2)"),
        op(Operator::SubstringFromFor, vec![c(0), int(1), int(2)])
    );
    assert_eq!(
        expr_of("SUBSTRING(a, 2)"),
        op(Operator::SubstringFrom, vec![c(0), int(2)])
    );
}

#[test]
fn non_recursive_with_ctes() {
    let cat = catalog();
    let bx = Box::new;
    // Single CTE referenced twice (self-join) with table aliases.
    let self_join = query_of(
        &cat,
        &parse_statement("WITH c AS (SELECT a FROM t1) SELECT x.a, y.a FROM c x, c y").unwrap(),
    )
    .unwrap();
    assert_eq!(
        self_join,
        root(
            RawPlan::LetRel {
                bound: bx(RawPlan::Project {
                    input: scan("t1"),
                    exprs: vec![c(0)],
                }),
                body: bx(RawPlan::Project {
                    input: bx(RawPlan::Join {
                        kind: JoinKind::Inner,
                        left: bx(RawPlan::RelRef { depth: 0 }),
                        right: bx(RawPlan::RelRef { depth: 0 }),
                        on: RawExpr::Lit(Literal::Bool(true)),
                    }),
                    exprs: vec![c(0), c(1)],
                }),
            },
            2
        )
    );

    // Chained CTEs: second CTE sees first (`depth: 0`); body sees second (`depth: 0`) and first (`depth: 1`).
    let chained = query_of(
        &cat,
        &parse_statement(
            "WITH c1 AS (SELECT a FROM t1), c2 AS (SELECT a FROM c1) \
             SELECT c1.a, c2.a FROM c1, c2",
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(
        chained,
        root(
            RawPlan::LetRel {
                bound: bx(RawPlan::Project {
                    input: scan("t1"),
                    exprs: vec![c(0)],
                }),
                body: bx(RawPlan::LetRel {
                    bound: bx(RawPlan::Project {
                        input: bx(RawPlan::RelRef { depth: 0 }),
                        exprs: vec![c(0)],
                    }),
                    body: bx(RawPlan::Project {
                        input: bx(RawPlan::Join {
                            kind: JoinKind::Inner,
                            left: bx(RawPlan::RelRef { depth: 1 }),
                            right: bx(RawPlan::RelRef { depth: 0 }),
                            on: RawExpr::Lit(Literal::Bool(true)),
                        }),
                        exprs: vec![c(0), c(1)],
                    }),
                }),
            },
            2
        )
    );

    // CTE column aliases (partial prefix override, matching PostgreSQL) and scalar subquery reference.
}

#[test]
fn with_cte_aliases_shadowing_subqueries_and_errors() {
    let cat = catalog();
    let aliased_and_subq = query_of(
        &cat,
        &parse_statement(
            "WITH rev(x) AS (SELECT a, b FROM t1) \
             SELECT rev.x, rev.b FROM rev WHERE rev.x = (SELECT MAX(x) FROM rev) ORDER BY rev.x",
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(aliased_and_subq.width, 2);
    assert_eq!(aliased_and_subq.order.len(), 1);
    assert!(matches!(aliased_and_subq.plan, RawPlan::LetRel { .. }));

    // CTE shadows a base table of the same name (`t1`).
    let shadow = query_of(
        &cat,
        &parse_statement("WITH t1(k) AS (SELECT 1) SELECT k FROM t1").unwrap(),
    )
    .unwrap();
    assert!(matches!(
        shadow.plan,
        RawPlan::LetRel {
            body: ref b,
            ..
        } if matches!(
            b.as_ref(),
            RawPlan::Project { input, .. } if matches!(input.as_ref(), RawPlan::RelRef { depth: 0 })
        )
    ));

    // CTE inside a derived table / correlated subquery.
    let nested_with = query_of(
        &cat,
        &parse_statement(
            "SELECT a FROM t1 WHERE EXISTS \
             (WITH inner_c AS (SELECT d FROM t2 WHERE t2.a = t1.a) SELECT d FROM inner_c)",
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(nested_with.width, 1);

    // Duplicate CTE name in the same `WITH` clause fails.
    assert_eq!(
        query_of(
            &cat,
            &parse_statement("WITH c AS (SELECT 1), c AS (SELECT 2) SELECT * FROM c").unwrap()
        ),
        Err(Reject::Fail(
            "WITH query name c specified more than once".into()
        ))
    );

    // More column aliases than CTE output columns fails.
    assert_eq!(
        query_of(
            &cat,
            &parse_statement("WITH c(x, y) AS (SELECT 1) SELECT * FROM c").unwrap()
        ),
        Err(Reject::Fail(
            "WITH query c has 1 columns available but 2 columns specified".into()
        ))
    );

    // Non-recursive CTE inside `WITH RECURSIVE` translates as `LetRel` (matching PostgreSQL).
    assert!(matches!(
        query_of(
            &cat,
            &parse_statement("WITH RECURSIVE c AS (SELECT 1) SELECT * FROM c").unwrap()
        )
        .unwrap()
        .plan,
        RawPlan::LetRel { .. }
    ));
}

#[test]
fn unsupported_aggregate_does_not_fail_as_ungrouped_column() {
    let cat = catalog();
    let res = query_of(
        &cat,
        &parse_statement("SELECT a, string_agg(b, ',') FROM t1 GROUP BY a").unwrap(),
    );
    assert_eq!(res, Err(Reject::Unsupported("aggregate".into())));
}

#[test]
fn statistical_aggregates_and_aliases() {
    use crate::raw::{AggOp, RawAggCall};

    let stat_plan = plan_of(
        "SELECT stddev_samp(a), stddev(b), stddev_pop(a), var_samp(a), variance(b), var_pop(a) FROM t1",
    );
    let call = |op, col| RawAggCall {
        op,
        args: vec![col],
        distinct: false,
        filter: None,
        order: vec![],
    };
    assert_eq!(
        stat_plan,
        project(
            Box::new(RawPlan::Aggregate {
                input: Box::new(project(scan("t1"), vec![c(0), c(1)])),
                group: None,
                calls: vec![
                    call(AggOp::StddevSamp, 0),
                    call(AggOp::StddevSamp, 1),
                    call(AggOp::StddevPop, 0),
                    call(AggOp::VarSamp, 0),
                    call(AggOp::VarSamp, 1),
                    call(AggOp::VarPop, 0),
                ],
            }),
            vec![c(0), c(1), c(2), c(3), c(4), c(5)],
        )
    );
    // Grouped statistical aggregate (TPC-DS Q17 / Q39 / Q74 pattern).
    assert!(query("SELECT a, stddev_samp(b) FROM t1 GROUP BY a").is_ok());
    assert!(query("SELECT stddev_samp(DISTINCT a) FILTER (WHERE b > 0) FROM t1").is_ok());
    // Wildcard rejected, matching `sum`/`avg`.
    assert!(fails("SELECT stddev_samp(*) FROM t1").contains("wildcard"));
    assert_eq!(
        unsupported_reason("SELECT stddev_samp(a, b) FROM t1"),
        "aggregate"
    );
}

#[test]
fn grouping_sets_rollup_cube_and_grouping_fn() {
    use crate::raw::{AggOp, RawAggCall};

    let sum_c = RawAggCall {
        op: AggOp::Sum,
        args: vec![2],
        distinct: false,
        filter: None,
        order: vec![],
    };
    let branch = |group: Option<Vec<usize>>, exprs: Vec<RawExpr>| {
        Box::new(project(
            Box::new(RawPlan::Aggregate {
                input: Box::new(RawPlan::RelRef { depth: 0 }),
                group,
                calls: vec![sum_c.clone()],
            }),
            exprs,
        ))
    };
    let union_all = |left: Box<RawPlan>, right: Box<RawPlan>| {
        Box::new(RawPlan::SetOp {
            op: SetOpKind::Union,
            all: true,
            left,
            right,
        })
    };

    // `GROUP BY ROLLUP(a, b)` with `GROUPING(a)`, `GROUPING(b)`, `GROUPING(a, b)`.
    let rollup = plan_of(
        "SELECT a, b, GROUPING(a), GROUPING(b), GROUPING(a, b), sum(c) \
         FROM t1 GROUP BY ROLLUP(a, b)",
    );
    let expected_rollup = project(
        Box::new(RawPlan::LetRel {
            bound: Box::new(project(scan("t1"), vec![c(0), c(1), c(2)])),
            body: union_all(
                union_all(
                    branch(
                        Some(vec![0, 1]),
                        vec![c(0), c(1), int(0), int(0), int(0), c(2)],
                    ),
                    branch(
                        Some(vec![0]),
                        vec![c(0), NULL, int(0), int(1), int(1), c(1)],
                    ),
                ),
                branch(None, vec![NULL, NULL, int(1), int(1), int(3), c(0)]),
            ),
        }),
        vec![c(0), c(1), c(2), c(3), c(4), c(5)],
    );
    assert_eq!(rollup, expected_rollup);

    // `GROUP BY CUBE(a, b)` produces 4 branches: (a, b), (a), (b), ().
    let cube = plan_of("SELECT a, b, GROUPING(a, b), sum(c) FROM t1 GROUP BY CUBE(a, b)");
    let expected_cube = project(
        Box::new(RawPlan::LetRel {
            bound: Box::new(project(scan("t1"), vec![c(0), c(1), c(2)])),
            body: union_all(
                union_all(
                    union_all(
                        branch(Some(vec![0, 1]), vec![c(0), c(1), int(0), c(2)]),
                        branch(Some(vec![0]), vec![c(0), NULL, int(1), c(1)]),
                    ),
                    branch(Some(vec![1]), vec![NULL, c(0), int(2), c(1)]),
                ),
                branch(None, vec![NULL, NULL, int(3), c(0)]),
            ),
        }),
        vec![c(0), c(1), c(2), c(3)],
    );
    assert_eq!(cube, expected_cube);

    // `GROUP BY GROUPING SETS ((a), (b), ())` produces 3 branches with complementary NULLs.
    let gsets = plan_of(
        "SELECT a, b, GROUPING(a, b), sum(c) FROM t1 GROUP BY GROUPING SETS ((a), (b), ())",
    );
    let expected_gsets = project(
        Box::new(RawPlan::LetRel {
            bound: Box::new(project(scan("t1"), vec![c(0), c(1), c(2)])),
            body: union_all(
                union_all(
                    branch(Some(vec![0]), vec![c(0), NULL, int(1), c(1)]),
                    branch(Some(vec![1]), vec![NULL, c(0), int(2), c(1)]),
                ),
                branch(None, vec![NULL, NULL, int(3), c(0)]),
            ),
        }),
        vec![c(0), c(1), c(2), c(3)],
    );
    assert_eq!(gsets, expected_gsets);
}

#[test]
fn grouping_sets_mixed_single_and_errors() {
    // Mixed `GROUP BY a, ROLLUP(b, c)` takes Cartesian product: (a, b, c), (a, b), (a).
    let mixed =
        query("SELECT a, b, c, GROUPING(a, b, c), count(*) FROM t1 GROUP BY a, ROLLUP(b, c)");
    assert!(mixed.is_ok());

    // Single grouping set with `GROUPING(a)` stays a plain single `Aggregate` with constant 0.
    let single = plan_of("SELECT a, GROUPING(a) FROM t1 GROUP BY a");
    assert_eq!(
        single,
        project(
            Box::new(RawPlan::Aggregate {
                input: Box::new(project(scan("t1"), vec![c(0)])),
                group: Some(vec![0]),
                calls: vec![],
            }),
            vec![c(0), int(0)],
        )
    );

    // Error cases for `GROUPING(...)`.
    assert!(fails("SELECT GROUPING(c) FROM t1 GROUP BY ROLLUP(a, b)").contains("GROUPING"));
    assert!(fails("SELECT GROUPING(a) FROM t1").contains("GROUPING"));
    assert!(fails("SELECT a FROM t1 WHERE GROUPING(a) = 0 GROUP BY a").contains("GROUPING"));
    assert!(fails("SELECT GROUPING() FROM t1 GROUP BY a").contains("GROUPING"));
}

#[test]
fn window_functions_lowering_and_errors() {
    // Ranking and aggregate window functions over plain and aggregated/ROLLUP queries.
    let w1 = query(
        "SELECT a, row_number() OVER (PARTITION BY b ORDER BY c), \
         rank() OVER (ORDER BY a DESC), dense_rank() OVER () FROM t1",
    )
    .unwrap();
    assert_eq!(w1.width, 4);
    assert!(matches!(w1.plan, RawPlan::Project { .. }));

    let w2 = query(
        "SELECT b, sum(a) OVER (PARTITION BY b ORDER BY c \
         ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM t1",
    )
    .unwrap();
    assert_eq!(w2.width, 2);

    // Aggregate inside window aggregate (TPC-DS Q12/Q51/Q53 pattern).
    let w3 = query("SELECT b, avg(sum(a)) OVER (PARTITION BY b) FROM t1 GROUP BY b").unwrap();
    assert_eq!(w3.width, 2);

    // ROLLUP + rank() OVER + standalone SELECT alias in ORDER BY succeeds, while referencing
    // a SELECT alias inside a compound ORDER BY expression fails (PostgreSQL SQL92 rule).
    let w4 = query(
        "SELECT a, b, grouping(a) + grouping(b) AS lochierarchy, \
         rank() OVER (PARTITION BY grouping(a) + grouping(b), \
           CASE WHEN grouping(b) = 0 THEN a END ORDER BY sum(c) DESC) AS rnk \
         FROM t1 GROUP BY ROLLUP(a, b) \
         ORDER BY lochierarchy DESC, CASE WHEN grouping(a) + grouping(b) = 0 THEN a END, rnk",
    )
    .unwrap();
    assert_eq!(w4.width, 4);
    assert!(
        matches!(
            query(
                "SELECT a, b, grouping(a) + grouping(b) AS lochierarchy \
                 FROM t1 GROUP BY ROLLUP(a, b) \
                 ORDER BY lochierarchy DESC, CASE WHEN lochierarchy = 0 THEN a END"
            ),
            Err(Reject::Fail(_))
        ),
        "compound ORDER BY expression must not resolve SELECT alias"
    );

    // Unsupported window features report stable reasons.
    assert_eq!(
        unsupported_reason("SELECT sum(a) OVER w FROM t1 WINDOW w AS (PARTITION BY b)"),
        "window clause"
    );
    assert_eq!(
        unsupported_reason(
            "SELECT sum(a) OVER (ORDER BY b GROUPS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM t1"
        ),
        "window frame groups"
    );
    assert_eq!(
        unsupported_reason(
            "SELECT sum(a) OVER (ORDER BY b RANGE BETWEEN 1 PRECEDING AND CURRENT ROW) FROM t1"
        ),
        "range frame with offset"
    );
    assert_eq!(
        unsupported_reason("SELECT sum(DISTINCT a) OVER () FROM t1"),
        "window aggregate distinct"
    );

    // Disallowed placements & invalid frame bounds fail.
    assert!(fails("SELECT a FROM t1 WHERE row_number() OVER () = 1").contains("window"));
    assert!(fails("SELECT a FROM t1 GROUP BY row_number() OVER ()").contains("window"));
    assert!(fails("SELECT a FROM t1 GROUP BY a HAVING rank() OVER () = 1").contains("window"));
    assert!(fails("SELECT sum(rank() OVER ()) OVER () FROM t1").contains("window"));
    assert!(
        fails("SELECT sum(a) OVER (ROWS BETWEEN UNBOUNDED FOLLOWING AND CURRENT ROW) FROM t1")
            .contains("UNBOUNDED FOLLOWING")
    );
    assert!(
        fails("SELECT sum(a) OVER (ROWS BETWEEN CURRENT ROW AND UNBOUNDED PRECEDING) FROM t1")
            .contains("UNBOUNDED PRECEDING")
    );
}

#[test]
fn float4_maps_to_float4_while_real_remains_real() {
    assert_eq!(
        expr_of("CAST(1 AS float4)"),
        RawExpr::Cast {
            expr: b(int(1)),
            ty: TypeName::Float4,
        }
    );
    assert_eq!(
        expr_of("CAST(1 AS real)"),
        RawExpr::Cast {
            expr: b(int(1)),
            ty: TypeName::Real,
        }
    );
    assert_eq!(
        expr_of("CAST(1 AS float8)"),
        RawExpr::Cast {
            expr: b(int(1)),
            ty: TypeName::Real,
        }
    );
}

#[test]
fn grouping_sets_nested_rollup_and_cube() {
    fn count_union_branches(p: &RawPlan) -> usize {
        if let RawPlan::SetOp {
            op: SetOpKind::Union,
            all: true,
            left,
            right,
        } = p
        {
            count_union_branches(left) + count_union_branches(right)
        } else {
            1
        }
    }

    // `GROUPING SETS (ROLLUP(a, b), a)` expands to 4 grouping sets: (a, b), (a), (), (a).
    let rollup_nested =
        plan_of("SELECT a, b, sum(c), count(*) FROM t1 GROUP BY GROUPING SETS (ROLLUP(a, b), a)");
    let RawPlan::Project { input, .. } = rollup_nested else {
        panic!("expected outer Project");
    };
    let RawPlan::LetRel { body, .. } = *input else {
        panic!("expected LetRel for multi-branch grouping sets");
    };
    assert_eq!(count_union_branches(&body), 4);

    // `GROUPING SETS (CUBE(a, b), ())` expands to 5 grouping sets: (a, b), (a), (b), (), ().
    let cube_nested = plan_of(
        "SELECT a, b, GROUPING(a, b), sum(c) FROM t1 GROUP BY GROUPING SETS (CUBE(a, b), ())",
    );
    let RawPlan::Project { input, .. } = cube_nested else {
        panic!("expected outer Project");
    };
    let RawPlan::LetRel { body, .. } = *input else {
        panic!("expected LetRel for multi-branch grouping sets");
    };
    assert_eq!(count_union_branches(&body), 5);

    // Quoted `"cube"(a)` and `"rollup"(a)` are regular function calls, NOT grouping sets.
    for fn_name in ["cube", "rollup"] {
        let sql = format!("SELECT count(*) FROM t1 GROUP BY \"{fn_name}\"(a)");
        let plan = plan_of(&sql);
        assert!(
            matches!(
                &plan,
                RawPlan::Project { input, .. }
                    if matches!(
                        input.as_ref(),
                        RawPlan::Aggregate {
                            input: agg_in,
                            group: Some(g),
                            ..
                        } if g.as_slice() == [0]
                            && matches!(
                                agg_in.as_ref(),
                                RawPlan::Project { exprs, .. }
                                    if matches!(
                                        exprs.as_slice(),
                                        [RawExpr::Call { func, .. }] if func == fn_name
                                    )
                            )
                    )
            ),
            "quoted \"{fn_name}\"(a) must stay a function call, got {plan:?}"
        );
    }
}

#[test]
fn unsupported_pg_aggregates_report_unsupported_not_group_by_error() {
    assert_eq!(
        query("SELECT count(*), regr_sxx(a, b) FROM t1"),
        Err(Reject::Unsupported("aggregate".into()))
    );
    assert_eq!(
        query("SELECT covar_pop(a, b) FROM t1"),
        Err(Reject::Unsupported("aggregate".into()))
    );
    assert_eq!(
        query("SELECT count(*), bool_and(a > 0) FROM t1"),
        Err(Reject::Unsupported("aggregate".into()))
    );
}

#[test]
fn bare_values_assigns_default_column_names() {
    let q1 = query("SELECT column1, column2 FROM (VALUES (1, 2)) AS v").unwrap();
    assert_eq!(q1.width, 2);
    let q2 = query("SELECT v.column2, v.column1 FROM (VALUES (1, 2)) AS v").unwrap();
    assert_eq!(q2.width, 2);
    let q3 = query("SELECT x, y FROM (VALUES (1, 2)) AS v(x, y)").unwrap();
    assert_eq!(q3.width, 2);
    assert!(fails("SELECT column1 FROM (VALUES (1, 2)) AS v(x, y)").contains("unknown column"));
}

#[test]
fn trailing_junk_after_numeric_literal_fails() {
    for sql in [
        "SELECT 123abc",
        "SELECT 0.a",
        "SELECT 0.0a",
        "SELECT .0a",
        "SELECT 0.0e1a",
        "SELECT 0.0e",
        "SELECT 1b",
        "SELECT 1o",
        "SELECT 1x",
        "SELECT 123L",
    ] {
        assert_eq!(fails(sql), "trailing junk after numeric literal", "{sql}");
    }
    for sql in [
        "SELECT 1e5",
        "SELECT 1::int",
        "SELECT 1 a",
        r#"SELECT 1"a""#,
        "SELECT 1 + a FROM t1",
        "SELECT 1, a FROM t1",
        "SELECT 1.5e-2",
    ] {
        assert!(parse_statement(sql).is_ok(), "{sql}");
    }
    assert!(query(r#"SELECT 1"a" ORDER BY "a""#).is_ok());
}

#[test]
fn partial_table_column_alias_list_renames_leading_columns() {
    // `t2` has 2 columns `(a, d)`; aliasing only the first keeps `d`.
    assert_eq!(
        plan_of("SELECT x, d FROM t2 AS a(x)"),
        project(scan("t2"), vec![c(0), c(1)])
    );
    assert_eq!(
        plan_of("SELECT a.x, a.d FROM t2 AS a(x)"),
        project(scan("t2"), vec![c(0), c(1)])
    );
    assert!(fails("SELECT a.a FROM t2 AS a(x)").contains("unknown column"));
    assert!(fails("SELECT x FROM t2 AS a(x, y, z)").contains("column alias count"));
}

#[test]
fn pg16_non_decimal_and_underscored_numeric_literals() {
    assert_eq!(expr_of("0b_10_0101"), int(37));
    assert_eq!(expr_of("0o_7_7"), int(63));
    assert_eq!(expr_of("0o77"), int(63));
    assert_eq!(expr_of("0x1f"), int(31));
    assert_eq!(expr_of("0x1_0000_0000"), int8(4_294_967_296));
    assert_eq!(
        expr_of("0x8000000000000000"),
        RawExpr::Lit(Literal::Numeric("9223372036854775808".into()))
    );
    assert_eq!(expr_of("-0x80000000"), int(i32::MIN));
    assert_eq!(expr_of("-0x8000000000000000"), int8(i64::MIN));
    assert_eq!(
        expr_of("1_000.2_5e1_0"),
        RawExpr::Lit(Literal::Numeric("1000.25e10".into()))
    );
    assert_eq!(
        expr_of("1_000e1_0"),
        RawExpr::Lit(Literal::Numeric("1000e10".into()))
    );
    assert_eq!(
        expr_of("9223372036854775808"),
        RawExpr::Lit(Literal::Numeric("9223372036854775808".into()))
    );

    for bad in [
        "SELECT 1__0",
        "SELECT 1_",
        "SELECT 1_.0",
        "SELECT 1._0",
        "SELECT 1_e5",
        "SELECT 1e_5",
        "SELECT 1e+_5",
        "SELECT 0x_",
        "SELECT 0x",
        "SELECT 0b2",
        "SELECT 0o8",
        "SELECT 0xg",
    ] {
        assert!(
            matches!(query(bad), Err(Reject::Fail(_))),
            "{bad}: {:?}",
            query(bad)
        );
    }
}

#[test]
fn correlated_grouping_row_constructor_and_whole_row_agg_are_unsupported() {
    assert_eq!(
        unsupported_reason("SELECT (SELECT GROUPING(t1.a) FROM t2) FROM t1 GROUP BY t1.a"),
        "outer grouping"
    );
    assert_eq!(
        unsupported_reason(
            "SELECT (SELECT GROUPING(t1.a) FROM t2 GROUP BY t2.d) FROM t1 GROUP BY t1.a"
        ),
        "outer grouping"
    );
    assert_eq!(
        unsupported_reason("SELECT ROW(1, 2) = (SELECT a, d FROM t2)"),
        "row constructor"
    );
    assert_eq!(
        unsupported_reason("SELECT count(t1.*) FROM t1"),
        "whole-row aggregate argument"
    );
}

#[test]
fn whole_row_refs_system_columns_and_niladic_session_functions_are_unsupported() {
    assert_eq!(
        unsupported_reason("SELECT t1 FROM t1"),
        "whole-row reference"
    );
    assert_eq!(
        unsupported_reason("SELECT s FROM (SELECT 1 AS a) s"),
        "whole-row reference"
    );
    assert_eq!(
        unsupported_reason("SELECT (SELECT t1 FROM t2) FROM t1"),
        "whole-row reference"
    );
    assert_eq!(
        unsupported_reason("SELECT ctid FROM t1"),
        "system column ctid"
    );
    assert_eq!(
        unsupported_reason("SELECT t1.tableoid FROM t1"),
        "system column tableoid"
    );
    assert_eq!(
        fails("SELECT ctid FROM (SELECT 1 AS a) s"),
        "unknown column ctid"
    );
    assert_eq!(
        fails("SELECT s.tableoid FROM (SELECT 1 AS a) s"),
        "unknown column s.tableoid"
    );
    assert_eq!(
        fails("WITH w AS (SELECT 1 AS a) SELECT ctid FROM w"),
        "unknown column ctid"
    );
    assert_eq!(
        unsupported_reason("SELECT current_schema"),
        "niladic session function current_schema"
    );
    assert_eq!(
        unsupported_reason("SELECT CURRENT_SCHEMA FROM t1"),
        "niladic session function current_schema"
    );
    assert_eq!(
        fails(r#"SELECT "current_schema" FROM t1"#),
        "unknown column current_schema"
    );
}

#[test]
fn lateral_derived_tables_translate_to_dep_join() {
    use crate::raw::DepJoinKind;

    // Comma-join `FROM t1, LATERAL (SELECT t1.a) AS l(x)` -> `DepJoin(Inner, Scan(t1), Project(Values 0, [Col(1, 0)]), TRUE)`.
    let q = query("SELECT t1.a, l.x FROM t1, LATERAL (SELECT t1.a) AS l(x)").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { input, .. }
            if matches!(
                input.as_ref(),
                RawPlan::DepJoin {
                    kind: DepJoinKind::Inner,
                    left,
                    right,
                    on: RawExpr::Lit(Literal::Bool(true)),
                } if matches!(left.as_ref(), RawPlan::Scan(t) if t == "t1")
                    && matches!(
                        right.as_ref(),
                        RawPlan::Project { exprs, .. }
                            if exprs == &[RawExpr::Col { depth: 1, index: 0 }]
                    )
            )
    ));

    // `CROSS JOIN LATERAL` -> `DepJoin(Inner, ..., TRUE)`.
    let q =
        query("SELECT t1.a, l.x FROM t1 CROSS JOIN LATERAL (SELECT t1.a + 1 AS x) AS l").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { input, .. }
            if matches!(
                input.as_ref(),
                RawPlan::DepJoin {
                    kind: DepJoinKind::Inner,
                    on: RawExpr::Lit(Literal::Bool(true)),
                    ..
                }
            )
    ));

    // `LEFT JOIN LATERAL ... ON ...` -> `DepJoin(Left, ..., on)`.
    let q = query(
        "SELECT t1.a, l.d FROM t1 LEFT JOIN LATERAL (SELECT t2.d FROM t2 WHERE t2.a = t1.a) AS l ON l.d > 0",
    )
    .unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { input, .. }
            if matches!(
                input.as_ref(),
                RawPlan::DepJoin {
                    kind: DepJoinKind::Left,
                    ..
                }
            )
    ));

    // First FROM item `FROM LATERAL (...)` translates as a normal derived table (no `DepJoin`).
    let q = query("SELECT l.a FROM LATERAL (SELECT a FROM t1) AS l").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { input, .. } if matches!(input.as_ref(), RawPlan::Project { .. })
    ));
}

#[test]
fn lateral_nested_and_outer_join_rules() {
    use crate::raw::DepJoinKind;

    // Nested `LATERAL`: inner `l2` reads `t2.d` at depth 1 and `t1.a` at depth 2.
    let q = query(
        "SELECT t1.a, l1.x, l1.y FROM t1, LATERAL (SELECT l2.x, l2.y FROM t2, LATERAL (SELECT t1.a AS x, t2.d AS y) AS l2) AS l1",
    )
    .unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { input, .. }
            if matches!(
                input.as_ref(),
                RawPlan::DepJoin {
                    kind: DepJoinKind::Inner,
                    right,
                    ..
                } if matches!(
                    right.as_ref(),
                    RawPlan::Project { input: inner, .. }
                        if matches!(
                            inner.as_ref(),
                            RawPlan::DepJoin {
                                kind: DepJoinKind::Inner,
                                right: l2,
                                ..
                            } if matches!(
                                l2.as_ref(),
                                RawPlan::Project { exprs, .. }
                                    if exprs == &[
                                        RawExpr::Col { depth: 2, index: 0 },
                                        RawExpr::Col { depth: 1, index: 1 },
                                    ]
                            )
                        )
                )
            )
    ));

    // `RIGHT JOIN LATERAL` and `FULL JOIN LATERAL` referencing left -> `Fail`.
    assert_eq!(
        fails("SELECT * FROM t1 RIGHT JOIN LATERAL (SELECT t1.a) AS l(x) ON true"),
        "the combining JOIN type must be INNER or LEFT for a LATERAL reference"
    );
    assert_eq!(
        fails("SELECT * FROM t1 FULL JOIN LATERAL (SELECT t1.a) AS l(x) ON true"),
        "the combining JOIN type must be INNER or LEFT for a LATERAL reference"
    );

    // `RIGHT JOIN LATERAL` and `FULL JOIN LATERAL` NOT referencing left -> accepted as normal `Join`.
    assert!(
        query("SELECT * FROM t1 RIGHT JOIN LATERAL (SELECT 1 AS x) AS l ON t1.a = l.x").is_ok()
    );
    assert!(query("SELECT * FROM t1 FULL JOIN LATERAL (SELECT 1 AS x) AS l ON t1.a = l.x").is_ok());

    // Comma-join followed by explicit join: `FROM t1, LATERAL (SELECT t1.a AS x) l JOIN t2 ON l.x = t2.a`.
    assert!(
        query("SELECT t1.a, l.x, t2.d FROM t1, LATERAL (SELECT t1.a AS x) l JOIN t2 ON l.x = t2.a")
            .is_ok()
    );
}

#[test]
fn time_type_and_typed_literals() {
    use crate::frontend::types::column_type;
    use sqlparser::ast::{DataType, TimezoneInfo};

    // Plain `TIME` and `TIME WITHOUT TIME ZONE` map to `TypeName::Time`.
    assert_eq!(
        column_type(&DataType::Time(None, TimezoneInfo::None))
            .unwrap()
            .ty,
        TypeName::Time
    );
    assert_eq!(
        column_type(&DataType::Time(None, TimezoneInfo::WithoutTimeZone))
            .unwrap()
            .ty,
        TypeName::Time
    );
    // `TIME(p)` with explicit precision and `TIME WITH TIME ZONE` remain unsupported.
    assert!(matches!(
        column_type(&DataType::Time(Some(2), TimezoneInfo::None)),
        Err(Reject::Unsupported(ref r)) if r == "time with precision"
    ));
    assert!(matches!(
        column_type(&DataType::Time(None, TimezoneInfo::WithTimeZone)),
        Err(Reject::Unsupported(ref r)) if r == "type Time with time zone"
    ));

    // `TIME '24:00:00'` produces `Literal::Time("24:00:00")`.
    let q = query("SELECT TIME '24:00:00'").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { exprs, .. }
            if exprs.as_slice() == [RawExpr::Lit(Literal::Time("24:00:00".into()))]
    ));

    // `CAST(TIMESTAMP '2024-01-01 12:34:56' AS TIME)` produces `Cast { ty: TypeName::Time }`.
    let q = query("SELECT CAST(TIMESTAMP '2024-01-01 12:34:56' AS TIME)").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { exprs, .. }
            if exprs.len() == 1
                && matches!(&exprs[0], RawExpr::Cast { ty: TypeName::Time, .. })
    ));

    // `TIME(2)` in `CREATE TABLE` is rejected as `unsupported`.
    let mut cat = Catalog::default();
    let stmt = parse_statement("CREATE TABLE tm (f1 time(2))").unwrap();
    let planned = plan_statement(&cat, &stmt);
    assert!(matches!(
        planned.action,
        Action::Skip {
            reject: Reject::Unsupported(ref r),
            ..
        } if r == "time with precision"
    ));

    // Plain `TIME` in `CREATE TABLE` succeeds.
    let stmt = parse_statement("CREATE TABLE tm (f1 time, f2 time without time zone)").unwrap();
    let planned = plan_statement(&cat, &stmt);
    assert!(matches!(
        planned.action,
        Action::Apply {
            change: Some(Change::CreateTable { ref columns, .. }),
            ..
        } if columns == &[TypeName::Time, TypeName::Time]
    ));
    if let Action::Apply { edit, .. } = planned.action {
        cat.apply(edit);
    }
    let q_stmt = parse_statement("SELECT f1 + INTERVAL '1 hour', f1 - f2 FROM tm").unwrap();
    assert!(query_of(&cat, &q_stmt).is_ok());
}

#[test]
fn timestamptz_type_and_typed_literals() {
    use crate::frontend::types::column_type;
    use sqlparser::ast::{DataType, TimezoneInfo};

    // Plain `TIMESTAMPTZ` and `TIMESTAMP WITH TIME ZONE` map to `TypeName::Timestamptz`.
    assert_eq!(
        column_type(&DataType::Timestamp(None, TimezoneInfo::WithTimeZone))
            .unwrap()
            .ty,
        TypeName::Timestamptz
    );
    assert_eq!(
        column_type(&DataType::Timestamp(None, TimezoneInfo::Tz))
            .unwrap()
            .ty,
        TypeName::Timestamptz
    );
    // `TIMESTAMPTZ(p)` with explicit precision remains unsupported.
    assert!(matches!(
        column_type(&DataType::Timestamp(Some(3), TimezoneInfo::WithTimeZone)),
        Err(Reject::Unsupported(ref r)) if r == "timestamptz with precision"
    ));
    assert!(matches!(
        column_type(&DataType::Timestamp(Some(3), TimezoneInfo::Tz)),
        Err(Reject::Unsupported(ref r)) if r == "timestamptz with precision"
    ));

    // `TIMESTAMPTZ '...'` and `TIMESTAMP WITH TIME ZONE '...'` produce `Literal::Timestamptz`.
    let q = query("SELECT TIMESTAMPTZ '2024-01-01 00:00:00+02'").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { exprs, .. }
            if exprs.as_slice() == [RawExpr::Lit(Literal::Timestamptz("2024-01-01 00:00:00+02".into()))]
    ));
    let q = query("SELECT TIMESTAMP WITH TIME ZONE '2024-01-01 00:00:00Z'").unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Project { exprs, .. }
            if exprs.as_slice() == [RawExpr::Lit(Literal::Timestamptz("2024-01-01 00:00:00Z".into()))]
    ));

    // `CREATE TABLE` with `timestamptz` and `timestamp with time zone` succeeds.
    let mut cat = Catalog::default();
    let stmt =
        parse_statement("CREATE TABLE tz (f1 timestamptz, f2 timestamp with time zone)").unwrap();
    let planned = plan_statement(&cat, &stmt);
    assert!(matches!(
        planned.action,
        Action::Apply {
            change: Some(Change::CreateTable { ref columns, .. }),
            ..
        } if columns == &[TypeName::Timestamptz, TypeName::Timestamptz]
    ));
    if let Action::Apply { edit, .. } = planned.action {
        cat.apply(edit);
    }
    let q_stmt = parse_statement(
        "SELECT f1 + INTERVAL '1 hour', f1 - f2, CAST(f1 AS TIME), EXTRACT(HOUR FROM f1) FROM tz",
    )
    .unwrap();
    assert!(query_of(&cat, &q_stmt).is_ok());
}

#[test]
fn statement_parameters_depth_and_prepare() {
    use super::prepared_query_of;
    use super::query_of_params;

    let cat = catalog();
    let parse_params = |sql: &str, params: &[TypeName]| {
        query_of_params(&cat, &parse_statement(sql).unwrap(), params)
    };

    // `$1` and `$2` in SELECT (depth 1: behind Project's input row)
    let q = parse_params("SELECT $1, $2", &[TypeName::Int4, TypeName::Text]).unwrap();
    assert_eq!(q.params, vec![TypeName::Int4, TypeName::Text]);
    assert!(matches!(
        &q.plan,
        RawPlan::Project { exprs, .. }
            if exprs.as_slice() == [
                RawExpr::Col { depth: 1, index: 0 },
                RawExpr::Col { depth: 1, index: 1 },
            ]
    ));

    // Top-level VALUES ($1, $2) has no row frame of its own -> depth 0!
    let q = parse_params("VALUES ($1, $2)", &[TypeName::Int4, TypeName::Text]).unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Values { rows, .. }
            if rows.as_slice() == [vec![
                RawExpr::Col { depth: 0, index: 0 },
                RawExpr::Col { depth: 0, index: 1 },
            ]]
    ));

    // VALUES ((SELECT $1)) -> scalar subquery's Project pushes 1 frame above values_root -> depth 1
    let q = parse_params("VALUES ((SELECT $1))", &[TypeName::Int4]).unwrap();
    assert!(matches!(
        &q.plan,
        RawPlan::Values { rows, .. }
            if matches!(rows.as_slice(), [row] if matches!(row.as_slice(),
                [RawExpr::Scalar { plan, .. }]
                    if matches!(plan.as_ref(), RawPlan::Project { exprs, .. }
                        if exprs.as_slice() == [RawExpr::Col { depth: 1, index: 0 }])))
    ));

    // WHERE, JOIN ON, HAVING, ORDER BY, correlated subquery, LATERAL, and WITH CTE all translate
    for sql in [
        "SELECT a FROM t1 WHERE a = $1",
        "SELECT t1.a FROM t1 JOIN t2 ON t1.a = t2.a AND t1.b = $2",
        "SELECT a, count(*) FROM t1 GROUP BY a HAVING count(*) > $1",
        "SELECT a FROM t1 ORDER BY a + $1",
        "SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t2 WHERE t2.a = t1.a AND t1.b = $2)",
        "SELECT t1.a, l.x FROM t1, LATERAL (SELECT t1.a + $1 AS x) AS l",
        "WITH c AS (SELECT a FROM t1 WHERE a = $1) SELECT a FROM c WHERE a > $1",
    ] {
        let res = parse_params(sql, &[TypeName::Int4, TypeName::Text]);
        assert!(res.is_ok(), "failed to translate `{sql}`: {res:?}");
    }

    // Out-of-range `$k` and `$1` with no parameters fail matching PostgreSQL
    assert!(matches!(
        parse_params("SELECT $0", &[TypeName::Int4]),
        Err(Reject::Fail(ref msg)) if msg == "there is no parameter $0"
    ));
    assert!(matches!(
        parse_params("SELECT $2", &[TypeName::Int4]),
        Err(Reject::Fail(ref msg)) if msg == "there is no parameter $2"
    ));
    assert!(matches!(
        query("SELECT $1"),
        Err(Reject::Fail(ref msg)) if msg == "there is no parameter $1"
    ));

    // Typed PREPARE succeeds; untyped PREPARE is unsupported
    let (name, pq) = prepared_query_of(
        &cat,
        &parse_statement("PREPARE p(int4, text) AS SELECT a FROM t1 WHERE a = $1 AND b = $2")
            .unwrap(),
    )
    .unwrap();
    assert_eq!(name, "p");
    assert_eq!(pq.params, vec![TypeName::Int4, TypeName::Text]);
    assert!(matches!(
        prepared_query_of(
            &cat,
            &parse_statement("PREPARE p AS SELECT a FROM t1").unwrap()
        ),
        Err(Reject::Unsupported(ref r)) if r == "untyped PREPARE"
    ));
}

#[test]
fn with_recursive_cte_translation_and_validation() {
    let cat = catalog();

    // `UNION ALL` counting 1..5 emits `LetRec { all: true, .. }`
    let q = query_of(
        &cat,
        &parse_statement(
            "WITH RECURSIVE cnt(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM cnt WHERE n < 5) \
             SELECT n FROM cnt",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(matches!(q.plan, RawPlan::LetRec { all: true, .. }));

    // `UNION` (distinct) emits `LetRec { all: false, .. }`
    let q = query_of(
        &cat,
        &parse_statement(
            "WITH RECURSIVE r(n) AS (SELECT 1 UNION SELECT n + 1 FROM r WHERE n < 3) \
             SELECT n FROM r",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(matches!(q.plan, RawPlan::LetRec { all: false, .. }));

    // Partial column alias list works (matching PostgreSQL)
    let q = query_of(
        &cat,
        &parse_statement(
            "WITH RECURSIVE r(x) AS (SELECT 1, 2 AS y UNION ALL SELECT x + 1, y FROM r WHERE x < 3) \
             SELECT x, y FROM r",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(matches!(q.plan, RawPlan::LetRec { all: true, .. }));

    // Non-recursive CTE followed by recursive CTE referencing it
    let q = query_of(
        &cat,
        &parse_statement(
            "WITH RECURSIVE seed(n) AS (SELECT 1), \
             cnt(n) AS (SELECT n FROM seed UNION ALL SELECT n + 1 FROM cnt WHERE n < 3) \
             SELECT n FROM cnt",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(matches!(
        q.plan,
        RawPlan::LetRel {
            body,
            ..
        } if matches!(*body, RawPlan::LetRec { all: true, .. })
    ));

    // Ill-formed recursive CTEs fail (matching PostgreSQL §7.8.2)
    for bad in [
        "WITH RECURSIVE t(n) AS (SELECT n FROM t) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 INTERSECT SELECT n FROM t) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 EXCEPT SELECT n FROM t) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT n FROM t UNION ALL SELECT 1) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT a.n FROM t a JOIN t b ON a.n = b.n) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT n FROM t GROUP BY n) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT DISTINCT n FROM t) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT t1.a FROM t1 LEFT JOIN t ON t1.a = t.n) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT a FROM t1 WHERE EXISTS (SELECT 1 FROM t)) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT x.n FROM (SELECT n FROM t) x) SELECT * FROM t",
        "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT n, n FROM t) SELECT * FROM t",
    ] {
        let res = query_of(&cat, &parse_statement(bad).unwrap());
        assert!(
            matches!(res, Err(Reject::Fail(_))),
            "expected Fail for `{bad}`, got {res:?}"
        );
    }

    // Forward / mutually recursive CTEs and ORDER BY / LIMIT on recursive CTE wrapper are unsupported
    assert!(matches!(
        query_of(
            &cat,
            &parse_statement(
                "WITH RECURSIVE a(n) AS (SELECT n FROM b), b(n) AS (SELECT 1 UNION ALL SELECT n FROM a) SELECT * FROM a"
            )
            .unwrap()
        ),
        Err(Reject::Unsupported(_))
    ));
    assert!(matches!(
        query_of(
            &cat,
            &parse_statement(
                "WITH RECURSIVE t(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM t WHERE n < 5 LIMIT 3) SELECT * FROM t"
            )
            .unwrap()
        ),
        Err(Reject::Unsupported(_))
    ));
}

#[test]
fn statement_param_in_aggregate_is_not_an_outer_aggregate() {
    let cat = catalog();
    // `SUM($1)` and `COUNT(*) FILTER (WHERE $1 > 0)` read the parameter frame, not an outer query.
    let q1 = query_of_params(
        &cat,
        &parse_statement("SELECT SUM($1) FROM t1").unwrap(),
        &[TypeName::Int4],
    );
    assert!(q1.is_ok(), "expected Ok, got {q1:?}");

    let q2 = query_of_params(
        &cat,
        &parse_statement("SELECT COUNT(*) FILTER (WHERE $1 > 0) FROM t1").unwrap(),
        &[TypeName::Int4],
    );
    assert!(q2.is_ok(), "expected Ok, got {q2:?}");

    // Aggregate in `WHERE` referencing `$1` must fail (not return `unsupported("outer aggregate")`).
    let q3 = query_of_params(
        &cat,
        &parse_statement("SELECT 1 FROM t1 WHERE SUM($1) > 0").unwrap(),
        &[TypeName::Int4],
    );
    assert!(
        matches!(q3, Err(Reject::Fail(_))),
        "expected Fail, got {q3:?}"
    );
}

#[test]
fn insert_enforces_numeric_mod_on_select_and_wrapped_values() {
    let mut cat = Catalog::default();
    let create = parse_statement("CREATE TABLE n (x NUMERIC(5, 2), c CHAR(3))").unwrap();
    if let Action::Apply { edit, .. } = plan_statement(&cat, &create).action {
        cat.apply(edit);
    }

    // `INSERT ... SELECT` wraps the `NUMERIC(5, 2)` column in `cast_numeric:5:2`.
    let ins_sel = parse_statement("INSERT INTO n (x) SELECT 1.2345").unwrap();
    let Action::Apply {
        change: Some(Change::Insert { query, .. }),
        ..
    } = plan_statement(&cat, &ins_sel).action
    else {
        panic!("expected Insert change");
    };
    assert!(
        matches!(
            &query.plan,
            RawPlan::Project { exprs, .. }
                if matches!(
                    &exprs[0],
                    RawExpr::CastNumeric {
                        precision: 5,
                        scale: 2,
                        ..
                    }
                )
        ),
        "expected CastNumeric(5, 2) in INSERT ... SELECT, got {:?}",
        query.plan
    );

    // `INSERT ... VALUES (...) LIMIT 1` wraps `Limit(Values)` in `Project` with `cast_numeric:5:2`
    // so `ORDER BY` / `LIMIT` runs before `NUMERIC(5, 2)` typmod casts.
    let ins_lim = parse_statement("INSERT INTO n VALUES (1.2345, 'a') LIMIT 1").unwrap();
    let Action::Apply {
        change: Some(Change::Insert { query, .. }),
        ..
    } = plan_statement(&cat, &ins_lim).action
    else {
        panic!("expected Insert change");
    };
    let RawPlan::Project { input, exprs } = &query.plan else {
        panic!("expected Project above Limit, got {:?}", query.plan);
    };
    assert!(
        matches!(
            input.as_ref(),
            RawPlan::Limit {
                input: inner,
                fetch: Some(1),
                ..
            } if matches!(inner.as_ref(), RawPlan::Values { .. })
        ),
        "expected Limit(Values) under Project, got {input:?}"
    );
    assert!(
        matches!(
            &exprs[0],
            RawExpr::CastNumeric {
                precision: 5,
                scale: 2,
                ..
            }
        ),
        "expected CastNumeric(5, 2) above Limit, got {:?}",
        exprs[0]
    );

    // `INSERT ... WITH ... VALUES (...)` also descends through `LetRel` to enforce both.
    let ins_with =
        parse_statement("INSERT INTO n (x, c) WITH w AS (SELECT 1) VALUES (1.2345, 'b')").unwrap();
    let Action::Apply {
        change: Some(Change::Insert { query, .. }),
        ..
    } = plan_statement(&cat, &ins_with).action
    else {
        panic!("expected Insert change");
    };
    let RawPlan::LetRel { body, .. } = &query.plan else {
        panic!("expected LetRel plan, got {:?}", query.plan);
    };
    let RawPlan::Values { rows, .. } = body.as_ref() else {
        panic!("expected Values inside LetRel, got {body:?}");
    };
    assert!(
        matches!(
            &rows[0][0],
            RawExpr::CastNumeric {
                precision: 5,
                scale: 2,
                ..
            }
        ),
        "expected CastNumeric(5, 2), got {:?}",
        rows[0][0]
    );
    assert_eq!(
        rows[0][1],
        RawExpr::PadBpchar {
            expr: Box::new(RawExpr::Cast {
                expr: Box::new(RawExpr::Lit(Literal::Text("b".into()))),
                ty: TypeName::Bpchar,
            }),
            len: 3,
        }
    );
}

#[test]
fn outer_aggregate_inspects_order_by_clause() {
    // Only outer column `t1.a` is referenced (in `ORDER BY`) -> outer aggregate.
    assert_eq!(
        unsupported_reason("SELECT (SELECT COUNT(1 ORDER BY t1.a) FROM t2) FROM t1"),
        "outer aggregate"
    );
    // Inner column `t2.d` in `ORDER BY` makes it an inner aggregate despite `t1.a` in args.
    assert!(
        query("SELECT (SELECT COUNT(t1.a ORDER BY t2.d) FROM t2) FROM t1").is_ok(),
        "expected inner aggregate when ORDER BY references inner column"
    );
}

#[test]
fn substring_with_string_literal_bounds_rejected_as_regex() {
    assert_eq!(
        unsupported_reason("SELECT SUBSTRING('abcdef' FROM '2')"),
        "regex substring"
    );
    assert_eq!(
        unsupported_reason("SELECT SUBSTRING('abcdef' FROM '2' FOR '3')"),
        "regex substring"
    );
    assert_eq!(
        expr_of("SUBSTRING('abcdef' FROM 2 FOR 3)"),
        op(
            Operator::SubstringFromFor,
            vec![RawExpr::Lit(Literal::Text("abcdef".into())), int(2), int(3)],
        )
    );
}

#[test]
fn insert_values_with_order_by_limit_applies_numeric_mod_after_limit() {
    let mut cat = Catalog::default();
    let create = parse_statement("CREATE TABLE n (x NUMERIC(3, 0))").unwrap();
    if let Action::Apply { edit, .. } = plan_statement(&cat, &create).action {
        cat.apply(edit);
    }

    let ins = parse_statement("INSERT INTO n VALUES (1), (9999) ORDER BY 1 LIMIT 1").unwrap();
    let Action::Apply {
        change: Some(Change::Insert { query, .. }),
        ..
    } = plan_statement(&cat, &ins).action
    else {
        panic!("expected Insert change");
    };
    assert!(query.order.is_empty() && query.fetch.is_none() && query.offset == 0);
    let RawPlan::Project { input, exprs } = &query.plan else {
        panic!("expected Project above Limit, got {:?}", query.plan);
    };
    let RawPlan::Limit {
        input: inner,
        order,
        fetch,
        offset,
    } = input.as_ref()
    else {
        panic!("expected Limit under Project, got {input:?}");
    };
    assert_eq!(order.len(), 1);
    assert_eq!(*fetch, Some(1));
    assert_eq!(*offset, 0);
    assert!(
        matches!(inner.as_ref(), RawPlan::Values { rows, .. } if rows.len() == 2),
        "expected raw Values under Limit, got {inner:?}"
    );
    assert!(
        matches!(
            &exprs[0],
            RawExpr::CastNumeric {
                precision: 3,
                scale: 0,
                ..
            }
        ),
        "expected CastNumeric(3, 0) above Limit, got {:?}",
        exprs[0]
    );
}

#[test]
fn order_by_aggregate_triggers_scalar_aggregation() {
    let q = query("SELECT 1 FROM t1 ORDER BY COUNT(*)").unwrap();
    assert_eq!(q.width, 1);
    assert_eq!(q.order.len(), 1);
    let RawPlan::Project { input, exprs } = q.plan else {
        panic!("expected Project, got {:?}", q.plan);
    };
    assert_eq!(exprs, vec![int(1), c(0)]);
    assert!(
        matches!(
            input.as_ref(),
            RawPlan::Aggregate { group: None, calls, .. } if calls.len() == 1
        ),
        "expected scalar Aggregate under Project, got {input:?}"
    );
}

#[test]
fn group_by_rejects_non_integer_constants() {
    for sql in [
        "SELECT 1 FROM t1 GROUP BY 'a'",
        "SELECT 1 FROM t1 GROUP BY 1.5",
        "SELECT 1 FROM t1 GROUP BY TRUE",
        "SELECT 1 FROM t1 GROUP BY NULL",
    ] {
        assert_eq!(fails(sql), "non-integer constant in GROUP BY", "{sql}");
    }
}

#[test]
fn group_by_propagates_ambiguous_and_system_column_errors_over_alias() {
    assert_eq!(
        fails("SELECT 1 AS a, COUNT(*) FROM t1, t2 GROUP BY a"),
        "ambiguous column a"
    );
    assert_eq!(
        unsupported_reason("SELECT 1 AS ctid, COUNT(*) FROM t1 GROUP BY ctid"),
        "system column ctid"
    );
}

#[test]
fn varchar_and_char_reject_zero_and_excessive_lengths() {
    let cat = Catalog::default();
    for sql in [
        "CREATE TABLE t (x VARCHAR(0))",
        "CREATE TABLE t (x CHAR(0))",
        "CREATE TABLE t (x VARCHAR(20000000))",
    ] {
        let stmt = parse_statement(sql).unwrap();
        assert!(
            matches!(
                plan_statement(&cat, &stmt).action,
                Action::Skip {
                    reject: Reject::Fail(_),
                    ..
                }
            ),
            "expected Fail for {sql}"
        );
    }
}

#[test]
fn drop_index_refuses_unmodeled_modifiers() {
    let cat = catalog();
    for sql in ["DROP INDEX idx CASCADE", "DROP INDEX idx RESTRICT"] {
        let stmt = parse_statement(sql).unwrap();
        let planned = plan_statement(&cat, &stmt);
        assert!(
            matches!(
                planned.action,
                Action::Skip {
                    reject: Reject::Unsupported(ref r),
                    ..
                } if r == "drop index options"
            ),
            "expected drop index options unsupported for {sql}, got {:?}",
            planned.action
        );
    }
    let plain = parse_statement("DROP INDEX IF EXISTS idx").unwrap();
    assert!(matches!(
        plan_statement(&cat, &plain).action,
        Action::Apply {
            edit: Edit::Nothing,
            ..
        }
    ));
}

#[test]
fn order_by_and_distinct_on_aliases_are_standalone_only() {
    // Bare standalone SELECT alias in ORDER BY and DISTINCT ON works.
    assert!(query("SELECT a + 1 AS k FROM t1 ORDER BY k").is_ok());
    assert!(query("SELECT DISTINCT ON (k) a + 1 AS k, b FROM t1 ORDER BY k, b").is_ok());
    // SELECT alias inside a compound expression in ORDER BY or DISTINCT ON fails (PostgreSQL).
    assert!(matches!(
        query("SELECT a + 1 AS k FROM t1 ORDER BY k + 1"),
        Err(Reject::Fail(_))
    ));
    assert!(matches!(
        query("SELECT DISTINCT ON (k + 1) a + 1 AS k, b FROM t1"),
        Err(Reject::Fail(_))
    ));
}

#[test]
fn distinct_on_validates_initial_order_by_prefix() {
    // Valid: no ORDER BY, exact prefix, reordered prefix, shorter prefix.
    assert!(query("SELECT DISTINCT ON (a) a, b FROM t1").is_ok());
    assert!(query("SELECT DISTINCT ON (a, b) a, b, c FROM t1 ORDER BY b, a, c").is_ok());
    assert!(query("SELECT DISTINCT ON (a, b) a, b, c FROM t1 ORDER BY a").is_ok());
    // Invalid: ORDER BY starts with a non-DISTINCT-ON expression before matching all DISTINCT ONs.
    assert!(matches!(
        query("SELECT DISTINCT ON (a) a, b FROM t1 ORDER BY b"),
        Err(Reject::Fail(ref msg)) if msg.contains("DISTINCT ON")
    ));
    assert!(matches!(
        query("SELECT DISTINCT ON (a, b) a, b, c FROM t1 ORDER BY a, c, b"),
        Err(Reject::Fail(ref msg)) if msg.contains("DISTINCT ON")
    ));
}

#[test]
fn group_by_resolves_outer_scope_before_select_alias() {
    // `t1` has `(a, b, c)` and `t2` has `(d, e)`. In the correlated subquery, `GROUP BY a`
    // must bind to outer `t1.a` (col depth 1) rather than the inner SELECT alias `d AS a`,
    // making inner `d` ungrouped (matching PostgreSQL `colNameToVar`).
    assert!(matches!(
        query("SELECT (SELECT d AS a FROM t2 GROUP BY a) FROM t1"),
        Err(Reject::Fail(ref msg)) if msg.contains("GROUP BY")
    ));
    // And when the SELECT list only aggregates inner columns, `GROUP BY a` groups by outer `t1.a`.
    assert!(query("SELECT (SELECT COUNT(d) AS a FROM t2 GROUP BY a) FROM t1").is_ok());
}

mod proptest_frontend {
    use super::*;
    use proptest::prelude::*;

    fn arb_expr() -> impl Strategy<Value = String> {
        let leaf = prop_oneof![
            Just("t1.a".to_owned()),
            Just("t1.b".to_owned()),
            Just("0".to_owned()),
            Just("1".to_owned()),
            Just("NULL".to_owned()),
        ];
        leaf.prop_recursive(2, 8, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} + {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("COALESCE({l}, {r})")),
                (inner.clone(), inner.clone())
                    .prop_map(|(l, r)| format!("CASE WHEN {l} IS NULL THEN {r} ELSE {l} END")),
            ]
        })
    }

    fn arb_pred() -> impl Strategy<Value = String> {
        let leaf = prop_oneof![
            Just("TRUE".to_owned()),
            Just("FALSE".to_owned()),
            Just("NULL".to_owned()),
            (arb_expr(), arb_expr()).prop_map(|(l, r)| format!("({l} = {r})")),
            arb_expr().prop_map(|e| format!("({e} IS NULL)")),
        ];
        leaf.prop_recursive(2, 8, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} AND {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} OR {r})")),
                inner.prop_map(|e| format!("(NOT {e})")),
            ]
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn frontend_never_panics_and_shift_unshift_roundtrips(
            proj in arb_expr(),
            pred in arb_pred(),
            use_exists in any::<bool>(),
            use_lateral_sibling in any::<bool>(),
            shift_delta in 1usize..4,
        ) {
            let sql = if use_lateral_sibling {
                format!(
                    "SELECT {proj}, sub.x FROM t1, LATERAL (SELECT t1.a AS x) AS sub WHERE {pred}"
                )
            } else if use_exists {
                format!(
                    "SELECT {proj} FROM t1 WHERE {pred} AND EXISTS (SELECT 1 FROM (SELECT t1.a) AS sub)"
                )
            } else {
                format!("SELECT {proj} FROM t1 WHERE {pred}")
            };
            let rq = query(&sql).unwrap_or_else(|e| panic!("expected Ok for `{sql}`, got {e:?}"));
            let orig = rq.plan.clone();
            let mut shifted = rq.plan;
            shifted.shift_by(0, shift_delta);
            for _ in 0..shift_delta {
                shifted.unshift(0);
            }
            prop_assert_eq!(orig, shifted, "shift_by/unshift must roundtrip for `{}`", sql);
        }
    }
}
