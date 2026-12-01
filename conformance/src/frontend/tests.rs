//! Front-end tests: one per supported construct and desugaring, comparing the translated
//! `RawPlan`/`RawExpr` values, and one per `unsupported` reason family. The JSON shape of these
//! values is checked against the runner by `tests/contract.rs`.

use super::*;
use crate::raw::{
    Change, JoinKind, Literal, Operator, RawExpr, RawPlan, RawQuery, SetOpKind, SortKey, TypeName,
};

/// A catalog with `t1(a, b, c)`, `t2(a, d)`, a view `v` and a poisoned table `p`.
fn catalog() -> Catalog {
    let mut cat = Catalog::default();
    let names = |ns: &[&str]| ns.iter().map(|n| (*n).to_owned()).collect();
    cat.apply(Edit::CreateTable("t1".into(), names(&["a", "b", "c"])));
    cat.apply(Edit::CreateTable("t2".into(), names(&["a", "d"])));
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

fn int(n: i64) -> RawExpr {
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
    RawQuery {
        plan,
        order: vec![],
        fetch: None,
        offset: 0,
        width,
    }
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
    assert_eq!(expr_of("1.50"), RawExpr::Lit(Literal::Real("1.50".into())));
    assert_eq!(expr_of("+7"), op(Operator::Pos, vec![int(7)]));
    assert_eq!(expr_of("-7"), op(Operator::Neg, vec![int(7)]));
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
        RawExpr::Ite(b(eq(c(0), int(1))), b(c(1)), b(c(2)))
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
        RawExpr::Ite(b(eq(c(0), c(1))), b(NULL), b(c(0)))
    );
    let between = RawExpr::And(
        b(op(Operator::Ge, vec![c(0), c(1)])),
        b(op(Operator::Le, vec![c(0), c(2)])),
    );
    assert_eq!(expr_of("a BETWEEN b AND c"), between);
    assert_eq!(expr_of("a NOT BETWEEN b AND c"), not(between));
    assert_eq!(
        expr_of("a IN (1, b)"),
        op(Operator::In, vec![c(0), int(1), c(1)])
    );
    assert_eq!(
        expr_of("a NOT IN (1)"),
        not(op(Operator::In, vec![c(0), int(1)]))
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
        unsupported_reason("SELECT * FROM (SELECT a FROM t1 ORDER BY a) AS y"),
        "order by in subquery"
    );
    assert_eq!(
        unsupported_reason("SELECT * FROM (SELECT a FROM t1 LIMIT 1) AS y"),
        "limit in subquery"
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

#[test]
fn unsupported_constructs_name_the_construct() {
    let cases = [
        ("SELECT count(*) FROM t1", "aggregate"),
        ("SELECT min(a) FROM t1", "aggregate"),
        ("SELECT a FROM t1 GROUP BY a", "group by"),
        ("SELECT a FROM t1 HAVING a > 1", "having"),
        ("SELECT * FROM t1 LEFT JOIN t2 ON TRUE", "join left"),
        ("SELECT * FROM t1 RIGHT JOIN t2 ON TRUE", "join right"),
        ("SELECT * FROM t1 FULL OUTER JOIN t2 ON TRUE", "join full"),
        ("SELECT a FROM t1 UNION SELECT a FROM t2", "union distinct"),
        (
            "SELECT a FROM t1 INTERSECT SELECT a FROM t2",
            "intersect distinct",
        ),
        ("SELECT a FROM t1 EXCEPT ALL SELECT a FROM t2", "except all"),
        ("SELECT (SELECT 1) FROM t1", "scalar subquery"),
        ("SELECT a FROM t1 WHERE EXISTS (SELECT 1)", "exists"),
        (
            "SELECT a FROM t1 WHERE a IN (SELECT a FROM t2)",
            "in subquery",
        ),
        ("WITH w AS (SELECT 1) SELECT * FROM w", "with"),
        ("SELECT * FROM t1 JOIN t2 USING (a)", "join USING"),
        ("SELECT * FROM t1 NATURAL JOIN t2", "natural join"),
        ("SELECT CAST(a AS TEXT) FROM t1", "expression Cast"),
        ("SELECT a LIKE 'x' FROM t1", "expression Like"),
        ("SELECT ~a FROM t1", "unary operator BitwiseNot"),
        ("SELECT a & b FROM t1", "binary operator BitwiseAnd"),
        ("SELECT row_number() OVER () FROM t1", "window function"),
        ("SELECT a FROM t1 LIMIT a", "limit expression"),
        ("SELECT * FROM v", "view"),
        (
            "SELECT * FROM p",
            "table changed by unsupported statement Update",
        ),
        ("SELECT 9223372036854775808", "integer literal out of range"),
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

fn plan(cat: &Catalog, sql: &str) -> Plan {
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
    assert_eq!(
        plan(
            &cat,
            "CREATE TABLE t3(x INTEGER PRIMARY KEY, y TEXT NOT NULL, z VARCHAR(10), w BOOLEAN)"
        ),
        Plan {
            action: Action::Apply {
                change: Some(Change::CreateTable {
                    name: "t3".into(),
                    columns: vec![
                        TypeName::Int,
                        TypeName::Text,
                        TypeName::Text,
                        TypeName::Bool
                    ],
                }),
                edit: Edit::CreateTable(
                    "t3".into(),
                    vec!["x".into(), "y".into(), "z".into(), "w".into()]
                ),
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
            "INSERT INTO t1 VALUES (1)",
            Reject::Fail("insert source arity differs from the column list".into()),
        ),
        (
            "CREATE TABLE t5(x INTEGER DEFAULT 1)",
            Reject::Unsupported("column option Default".into()),
        ),
        (
            "CREATE TABLE t5(x DECIMAL)",
            Reject::Unsupported("type Decimal".into()),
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

#[test]
fn statements_classify_and_name_what_they_change() {
    let cat = catalog();
    let accept = Action::Apply {
        change: None,
        edit: Edit::Nothing,
    };
    assert_eq!(
        plan(&cat, "UPDATE t1 SET a = 1"),
        Plan {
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
