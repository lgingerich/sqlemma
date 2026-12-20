//! Statements: which are interpreted, the requests they become, and which tables the others
//! may change (`SPEC.md` §9.2).

use std::collections::HashSet;

use sqlparser::ast::helpers::stmt_create_table::CreateTableBuilder;
use sqlparser::ast::{
    ColumnDef, ColumnOption, ColumnOptionDef, CreateIndex, CreateTable, Delete, FromTable, Insert,
    ObjectName, ObjectType, Query, SetExpr, Statement, TableConstraint, TableFactor, TableObject,
    TableWithJoins, Truncate, Update,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser::tokenizer::{Token, TokenWithSpan, Tokenizer};

use super::expr::string_literal;
use super::query::{root, root_with_params};
use super::types::column_type;
use super::{
    Catalog, CatalogEntry, CharLimit, Column, Name, Reject, Result, fail, ident_name, object_name,
    refuse, unsupported,
};
use crate::protocol::Change;
use crate::raw::{Literal, RawExpr, RawPlan, RawQuery, TypeName};
use crate::util::variant_name;

/// The tables a statement may change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Changes {
    Nothing,
    Tables(Vec<Name>),
    /// The tables cannot be determined.
    Unknown,
}

/// What a statement does to the catalog once it takes effect.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Edit {
    Nothing,
    CreateTable(Name, Vec<Column>),
    Remove(Name),
    RegisterView(Name),
}

/// What the harness does with a statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// Interpreted: the change, if any, is sent, and once the runner accepts it the statement
    /// takes effect in the catalog (`edit`).
    Apply { change: Option<Change>, edit: Edit },
    /// A query in a `statement` record: it is run, and changes nothing.
    Query(RawQuery),
    /// Not interpreted: `reject` is its status. The tables it may change are poisoned, then
    /// `edit` applies; it is not [`Edit::Nothing`] only for views, whose names are still
    /// registered or removed, so that a later use of the name is reported as a view.
    Skip { reject: Reject, edit: Edit },
}

/// How the harness handles one statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatementPlan {
    pub action: Action,
    /// The tables to poison if the statement is not applied as written.
    pub changes: Changes,
}

impl StatementPlan {
    /// A statement that is not interpreted and leaves the catalog alone.
    fn skip(changes: Changes, reject: Reject) -> StatementPlan {
        StatementPlan {
            action: skip(reject),
            changes,
        }
    }

    /// The plan of a statement on the relations `names`, which are what it may change; every
    /// table may change when they are not plain names.
    fn on(names: Result<Vec<Name>>, plan: impl FnOnce(&[Name]) -> Result<Action>) -> StatementPlan {
        match names {
            Ok(names) => StatementPlan {
                action: plan(&names).unwrap_or_else(skip),
                changes: Changes::Tables(names),
            },
            Err(reject) => StatementPlan::skip(Changes::Unknown, reject),
        }
    }

    /// [`StatementPlan::on`] for a statement on one relation.
    fn on_one(name: Result<Name>, plan: impl FnOnce(&Name) -> Result<Action>) -> StatementPlan {
        match name {
            Ok(name) => StatementPlan {
                action: plan(&name).unwrap_or_else(skip),
                changes: Changes::Tables(vec![name]),
            },
            Err(reject) => StatementPlan::skip(Changes::Unknown, reject),
        }
    }
}

/// A statement that is interpreted and needs no request.
fn accept(edit: Edit) -> Action {
    Action::Apply { change: None, edit }
}

/// A statement that is interpreted by sending `change`.
fn send(change: Change, edit: Edit) -> Action {
    Action::Apply {
        change: Some(change),
        edit,
    }
}

/// A statement that is not interpreted and leaves the catalog alone.
fn skip(reject: Reject) -> Action {
    Action::Skip {
        reject,
        edit: Edit::Nothing,
    }
}

/// The parser's nesting limit. The default (50) rejects valid queries of the corpus, whose
/// generated predicates nest parentheses deeply; parsing that deep needs a large stack, which
/// the harness's worker threads have ([`PARSER_STACK`]).
const RECURSION_LIMIT: usize = 1000;

/// The stack size a thread parsing corpus SQL needs at [`RECURSION_LIMIT`].
pub const PARSER_STACK: usize = 256 << 20;

/// Rejects trailing identifier characters immediately following a numeric literal (e.g. `123abc`,
/// `0.a`, `0.0e`, `123L`), which PostgreSQL rejects as a syntax error but `sqlparser` splits into
/// `Token::Number` followed immediately by `Token::Word` (or parses as a Hive/Spark `L` suffix).
fn reject_trailing_numeric_junk(tokens: &[TokenWithSpan]) -> std::result::Result<(), Reject> {
    let mut prev_was_number = false;
    for tws in tokens {
        if matches!(tws.token, Token::Number(_, true))
            || (prev_was_number && matches!(&tws.token, Token::Word(w) if w.quote_style.is_none()))
        {
            return Err(Reject::Fail("trailing junk after numeric literal".into()));
        }
        prev_was_number = matches!(tws.token, Token::Number(_, _));
    }
    Ok(())
}

/// Parses the SQL statements of a record with the PostgreSQL dialect. A `statement` record may
/// hold several, separated by `;`, which the reference engine runs in order.
pub fn parse_statements(sql: &str) -> std::result::Result<Vec<Statement>, Reject> {
    let dialect = PostgreSqlDialect {};
    let tokens = Tokenizer::new(&dialect, sql)
        .tokenize_with_location()
        .map_err(|e| Reject::Fail(format!("parse error: {e}")))?;
    reject_trailing_numeric_junk(&tokens)?;
    let statements = Parser::new(&dialect)
        .with_recursion_limit(RECURSION_LIMIT)
        .with_tokens_with_locations(tokens)
        .parse_statements()
        .map_err(|e| Reject::Fail(format!("parse error: {e}")))?;
    if statements.is_empty() {
        return Err(Reject::Fail("no statement".into()));
    }
    Ok(statements)
}

/// Parses the one SQL statement of a `query` record.
pub fn parse_statement(sql: &str) -> std::result::Result<Statement, Reject> {
    let mut statements = parse_statements(sql)?;
    match (statements.pop(), statements.is_empty()) {
        (Some(statement), true) => Ok(statement),
        _ => Err(Reject::Fail("expected exactly one statement".into())),
    }
}

/// Translates the statement of a `query` record, which must be a query.
pub fn query_of(cat: &Catalog, statement: &Statement) -> Result<RawQuery> {
    query_of_params(cat, statement, &[])
}

/// Translates a query statement with explicit statement parameter types `params` (`$1..$N`).
pub fn query_of_params(
    cat: &Catalog,
    statement: &Statement,
    params: &[TypeName],
) -> Result<RawQuery> {
    let Statement::Query(q) = statement else {
        return fail("a query record holds a statement that is not a query");
    };
    root_with_params(cat, q, params)
}

/// Translates a typed `PREPARE name(t1, ...) AS <query>` statement into `(name, RawQuery)`.
/// Untyped `PREPARE` (empty `data_types`) and non-query bodies are rejected as `unsupported`.
pub fn prepared_query_of(cat: &Catalog, statement: &Statement) -> Result<(Name, RawQuery)> {
    let Statement::Prepare {
        name,
        data_types,
        statement: inner,
    } = statement
    else {
        return fail("expected a PREPARE statement");
    };
    if data_types.is_empty() {
        return unsupported("untyped PREPARE");
    }
    let mut params = Vec::with_capacity(data_types.len());
    for dt in data_types {
        let ct = column_type(dt)?;
        refuse(
            ct.char_limit.is_some() || ct.numeric_mod.is_some(),
            "parameter type with length/precision limit",
        )?;
        params.push(ct.ty);
    }
    let Statement::Query(q) = inner.as_ref() else {
        return unsupported("PREPARE of non-query statement");
    };
    Ok((ident_name(name), root_with_params(cat, q, &params)?))
}

/// Plans a statement against the file's catalog.
#[expect(
    clippy::too_many_lines,
    reason = "the exhaustive list of uninterpreted variants"
)]
pub fn plan_statement(cat: &Catalog, statement: &Statement) -> StatementPlan {
    let uninterpreted = || Reject::Unsupported(format!("statement {}", variant_name(statement)));
    match statement {
        Statement::Query(q) => StatementPlan {
            action: root(cat, q).map_or_else(skip, Action::Query),
            changes: Changes::Nothing,
        },
        Statement::CreateTable(ct) => {
            StatementPlan::on_one(object_name(&ct.name), |name| create_table(cat, name, ct))
        }
        Statement::Insert(insert) => {
            StatementPlan::on_one(insert_target(insert), |name| insert_rows(cat, name, insert))
        }
        Statement::Drop {
            object_type,
            if_exists,
            names,
            cascade,
            restrict,
            purge,
            temporary,
            table,
        } => match object_type {
            ObjectType::Index => {
                if table.is_some() {
                    StatementPlan::skip(
                        Changes::Nothing,
                        Reject::Unsupported("drop index on table".to_owned()),
                    )
                } else if *cascade || *restrict || *purge || *temporary {
                    StatementPlan::skip(
                        Changes::Unknown,
                        Reject::Unsupported("drop index options".to_owned()),
                    )
                } else {
                    StatementPlan {
                        action: accept(Edit::Nothing),
                        changes: Changes::Nothing,
                    }
                }
            }
            ObjectType::Table | ObjectType::View => StatementPlan::on(names_of(names), |names| {
                refuse(table.is_some(), "drop on table")?;
                refuse(
                    *cascade || *restrict || *purge || *temporary,
                    "drop options",
                )?;
                drop(cat, *object_type == ObjectType::Table, *if_exists, names)
            }),
            ObjectType::Collation
            | ObjectType::ForeignTable
            | ObjectType::MaterializedView
            | ObjectType::Schema
            | ObjectType::Database
            | ObjectType::Role
            | ObjectType::Group
            | ObjectType::Sequence
            | ObjectType::Stage
            | ObjectType::Type
            | ObjectType::User
            | ObjectType::Stream
            | ObjectType::Warehouse => StatementPlan::skip(
                Changes::Unknown,
                Reject::Unsupported(format!("drop {}", variant_name(object_type).to_lowercase())),
            ),
        },
        Statement::CreateIndex(ci) => StatementPlan {
            action: create_index(cat, ci).unwrap_or_else(skip),
            changes: Changes::Nothing,
        },
        Statement::CreateView(cv) => {
            StatementPlan::on_one(object_name(&cv.name), |name| create_view(cat, name))
        }
        Statement::Update(Update { table, .. }) => {
            StatementPlan::skip(changed_by_dml(std::slice::from_ref(table)), uninterpreted())
        }
        Statement::Delete(Delete { tables, from, .. }) => {
            let changes = match from {
                FromTable::WithFromKeyword(from) | FromTable::WithoutKeyword(from)
                    if tables.is_empty() =>
                {
                    changed_by_dml(from)
                }
                FromTable::WithFromKeyword(_) | FromTable::WithoutKeyword(_) => Changes::Unknown,
            };
            StatementPlan::skip(changes, uninterpreted())
        }
        Statement::AlterTable(alter) => StatementPlan::skip(
            names_of(std::slice::from_ref(&alter.name)).map_or(Changes::Unknown, Changes::Tables),
            uninterpreted(),
        ),
        Statement::Truncate(Truncate {
            table_names,
            cascade,
            ..
        }) => {
            let names: Vec<ObjectName> = table_names.iter().map(|t| t.name.clone()).collect();
            let changes = match cascade {
                None => names_of(&names).map_or(Changes::Unknown, Changes::Tables),
                Some(_) => Changes::Unknown,
            };
            StatementPlan::skip(changes, uninterpreted())
        }
        Statement::StartTransaction { .. }
        | Statement::Commit { .. }
        | Statement::Analyze(..)
        | Statement::Explain { .. }
        | Statement::ExplainTable { .. }
        | Statement::ShowFunctions { .. }
        | Statement::ShowVariable { .. }
        | Statement::ShowStatus { .. }
        | Statement::ShowVariables { .. }
        | Statement::ShowCreate { .. }
        | Statement::ShowColumns { .. }
        | Statement::ShowCatalogs { .. }
        | Statement::ShowDatabases { .. }
        | Statement::ShowProcessList { .. }
        | Statement::ShowSchemas { .. }
        | Statement::ShowCharset(..)
        | Statement::ShowObjects(..)
        | Statement::ShowTables { .. }
        | Statement::ShowViews { .. }
        | Statement::ShowCollation { .. } => StatementPlan::skip(Changes::Nothing, uninterpreted()),
        Statement::Set(..)
        | Statement::Msck(..)
        | Statement::Install { .. }
        | Statement::Load { .. }
        | Statement::Directory { .. }
        | Statement::Case(..)
        | Statement::If(..)
        | Statement::While(..)
        | Statement::Raise(..)
        | Statement::Call(..)
        | Statement::Copy { .. }
        | Statement::CopyIntoSnowflake { .. }
        | Statement::Open(..)
        | Statement::Close { .. }
        | Statement::CreateVirtualTable { .. }
        | Statement::CreateRole(..)
        | Statement::CreateSecret { .. }
        | Statement::CreateServer(..)
        | Statement::CreateForeignTable(..)
        | Statement::CreateForeignDataWrapper(..)
        | Statement::CreateUserMapping(..)
        | Statement::CreatePolicy(..)
        | Statement::CreateRule(..)
        | Statement::CreateConnector(..)
        | Statement::CreateOperator(..)
        | Statement::CreateOperatorFamily(..)
        | Statement::CreateOperatorClass(..)
        | Statement::CreateTextSearch(..)
        | Statement::CreateAggregate(..)
        | Statement::AlterSchema(..)
        | Statement::AlterIndex { .. }
        | Statement::AlterView(..)
        | Statement::AlterFunction(..)
        | Statement::AlterType(..)
        | Statement::AlterCollation(..)
        | Statement::AlterOperator(..)
        | Statement::AlterOperatorFamily(..)
        | Statement::AlterOperatorClass(..)
        | Statement::AlterTextSearch(..)
        | Statement::AlterRole { .. }
        | Statement::AlterPolicy(..)
        | Statement::AlterTrigger(..)
        | Statement::AlterConnector { .. }
        | Statement::AlterSession { .. }
        | Statement::AttachDatabase { .. }
        | Statement::AttachDuckDBDatabase { .. }
        | Statement::DetachDuckDBDatabase { .. }
        | Statement::DropFunction(..)
        | Statement::DropDomain(..)
        | Statement::DropProcedure { .. }
        | Statement::DropSecret { .. }
        | Statement::DropPolicy(..)
        | Statement::DropRule(..)
        | Statement::DropConnector { .. }
        | Statement::Declare { .. }
        | Statement::CreateExtension(..)
        | Statement::CreateCollation(..)
        | Statement::DropExtension(..)
        | Statement::DropOperator(..)
        | Statement::DropOperatorFamily(..)
        | Statement::DropOperatorClass(..)
        | Statement::Fetch { .. }
        | Statement::Flush { .. }
        | Statement::Discard { .. }
        | Statement::Use(..)
        | Statement::Comment { .. }
        | Statement::Rollback { .. }
        | Statement::CreateSchema { .. }
        | Statement::CreateDatabase { .. }
        | Statement::CreateFunction(..)
        | Statement::CreateTrigger(..)
        | Statement::DropTrigger(..)
        | Statement::CreateProcedure { .. }
        | Statement::CreateMacro { .. }
        | Statement::CreateStage { .. }
        | Statement::CreateFileFormat { .. }
        | Statement::CreateWarehouse(..)
        | Statement::Assert { .. }
        | Statement::Grant(..)
        | Statement::GrantRole(..)
        | Statement::Deny(..)
        | Statement::Revoke(..)
        | Statement::RevokeRole(..)
        | Statement::AlterDefaultPrivileges(..)
        | Statement::Deallocate { .. }
        | Statement::Execute { .. }
        | Statement::Prepare { .. }
        | Statement::Kill { .. }
        | Statement::Savepoint { .. }
        | Statement::ReleaseSavepoint { .. }
        | Statement::Merge(..)
        | Statement::Cache { .. }
        | Statement::UNCache { .. }
        | Statement::CreateSequence { .. }
        | Statement::CreateDomain(..)
        | Statement::CreateType { .. }
        | Statement::Pragma { .. }
        | Statement::Lock(..)
        | Statement::LockTables { .. }
        | Statement::UnlockTables
        | Statement::Unload { .. }
        | Statement::OptimizeTable { .. }
        | Statement::LISTEN { .. }
        | Statement::UNLISTEN { .. }
        | Statement::NOTIFY { .. }
        | Statement::LoadData { .. }
        | Statement::RenameTable(..)
        | Statement::List(..)
        | Statement::Put { .. }
        | Statement::Remove(..)
        | Statement::RaisError { .. }
        | Statement::Throw(..)
        | Statement::Print(..)
        | Statement::WaitFor(..)
        | Statement::Return(..)
        | Statement::ExportData(..)
        | Statement::CreateUser(..)
        | Statement::AlterUser(..)
        | Statement::Vacuum(..)
        | Statement::Reset(..)
        | Statement::RefreshMaterializedView(..) => {
            StatementPlan::skip(Changes::Unknown, uninterpreted())
        }
    }
}

/// The names of single-identifier relations, or why they are not.
fn names_of(names: &[ObjectName]) -> Result<Vec<Name>> {
    names.iter().map(object_name).collect()
}

/// The tables an `UPDATE` or `DELETE` changes: its targets, if they are plain tables.
fn changed_by_dml(from: &[TableWithJoins]) -> Changes {
    let mut names = Vec::new();
    for item in from {
        match (&item.relation, item.joins.is_empty()) {
            (TableFactor::Table { name, .. }, true) => match object_name(name) {
                Ok(name) => names.push(name),
                Err(_) => return Changes::Unknown,
            },
            _ => return Changes::Unknown,
        }
    }
    Changes::Tables(names)
}

/// Validates that `ct` is a plain `CREATE TABLE` (no `AS query`, no extra table options)
/// and parses its deduplicated [`Column`] definitions.
pub(super) fn parse_create_table_columns(ct: &CreateTable) -> Result<Vec<Column>> {
    refuse(ct.query.is_some(), "create table as")?;
    let plain = CreateTableBuilder::new(ct.name.clone())
        .columns(ct.columns.clone())
        .constraints(ct.constraints.clone())
        .build();
    refuse(plain != *ct, "create table options")?;
    let mut columns: Vec<Column> = Vec::with_capacity(ct.columns.len());
    for ColumnDef {
        name: column,
        data_type,
        options: _,
    } in &ct.columns
    {
        let column = ident_name(column);
        if columns.iter().any(|c| c.name == column) {
            return fail(format!("duplicate column {column}"));
        }
        let ct = column_type(data_type)?;
        columns.push(Column {
            name: column,
            ty: ct.ty,
            char_limit: ct.char_limit,
            numeric_mod: ct.numeric_mod,
        });
    }
    Ok(columns)
}

/// Column and table constraints are accepted and not checked. They are assumed only to make the
/// reference engine reject statements, which the corpus marks `statement error` and the harness
/// never applies.
fn create_table(cat: &Catalog, name: &Name, ct: &CreateTable) -> Result<Action> {
    let columns = parse_create_table_columns(ct)?;
    for constraint in &ct.constraints {
        match constraint {
            // Accepted and not checked; see above.
            TableConstraint::Unique(..)
            | TableConstraint::PrimaryKey(..)
            | TableConstraint::ForeignKey(..)
            | TableConstraint::Check(..) => {}
            TableConstraint::Index(..)
            | TableConstraint::FulltextOrSpatial(..)
            | TableConstraint::PrimaryKeyUsingIndex(..)
            | TableConstraint::UniqueUsingIndex(..)
            | TableConstraint::Exclude(..) => {
                return unsupported(format!("table constraint {}", variant_name(constraint)));
            }
        }
    }
    for ColumnDef {
        name: _,
        data_type: _,
        options,
    } in &ct.columns
    {
        for ColumnOptionDef { name: _, option } in options {
            column_option(option)?;
        }
    }
    let types = columns.iter().map(|c| c.ty).collect();
    match cat.get(name) {
        Some(CatalogEntry::Poisoned(reason)) => return unsupported(reason.as_str()),
        Some(CatalogEntry::View) => return fail(format!("relation {name} exists")),
        Some(CatalogEntry::Table(_)) | None => {}
    }
    Ok(send(
        Change::CreateTable {
            name: name.clone(),
            columns: types,
        },
        Edit::CreateTable(name.clone(), columns),
    ))
}

/// A column option is accepted and not checked unless it changes what the table holds. A
/// `DEFAULT` is refused, so every column of a table the runner holds defaults to `NULL`, which
/// `insert_rows` relies on.
fn column_option(option: &ColumnOption) -> Result<()> {
    match option {
        // Accepted and not checked; see `create_table`.
        ColumnOption::Null
        | ColumnOption::NotNull
        | ColumnOption::PrimaryKey(..)
        | ColumnOption::Unique(..)
        | ColumnOption::ForeignKey(..)
        | ColumnOption::Check(..) => Ok(()),
        ColumnOption::Default(..)
        | ColumnOption::Materialized(..)
        | ColumnOption::Ephemeral(..)
        | ColumnOption::Alias(..)
        | ColumnOption::DialectSpecific(..)
        | ColumnOption::CharacterSet(..)
        | ColumnOption::Collation(..)
        | ColumnOption::Comment(..)
        | ColumnOption::OnUpdate(..)
        | ColumnOption::Generated { .. }
        | ColumnOption::Options(..)
        | ColumnOption::GenericOptions(..)
        | ColumnOption::Identity(..)
        | ColumnOption::OnConflict(..)
        | ColumnOption::Policy(..)
        | ColumnOption::Tags(..)
        | ColumnOption::Srid(..)
        | ColumnOption::Invisible => unsupported(format!("column option {}", variant_name(option))),
    }
}

fn insert_target(insert: &Insert) -> Result<Name> {
    match &insert.table {
        TableObject::TableName(name) => object_name(name),
        TableObject::TableFunction(_) | TableObject::TableQuery(_) => {
            unsupported(format!("insert into {}", variant_name(&insert.table)))
        }
    }
}

/// An `INSERT` into `table`. Its rows' column `i` goes to the `i`th listed column or, without a
/// column list, to the table's `i`th column: PostgreSQL then targets the table's first `n`
/// columns, `n` the width of the source, and gives the rest their defaults (PostgreSQL manual,
/// `INSERT`), which are `NULL` here since a column with a `DEFAULT` makes its `CREATE TABLE`
/// unsupported. A string literal of a `VALUES` row longer than its `VARCHAR(n)` column is
/// `unsupported`, since PostgreSQL rejects it or truncates trailing spaces (`types.rs`).
fn insert_rows(cat: &Catalog, table: &Name, insert: &Insert) -> Result<Action> {
    let Insert {
        insert_token: _,
        optimizer_hints,
        or,
        ignore,
        into: _,
        table: _,
        table_alias,
        columns,
        by_name,
        overwrite,
        source,
        assignments,
        partitioned,
        after_columns,
        overriding,
        has_table_keyword,
        on,
        returning,
        output,
        replace_into,
        priority,
        insert_alias,
        settings,
        format_clause,
        multi_table_insert_type,
        multi_table_into_clauses,
        multi_table_when_clauses,
        multi_table_else_clause,
    } = insert;
    refuse(or.is_some() || *replace_into, "insert or replace")?;
    refuse(*ignore, "insert ignore")?;
    refuse(on.is_some(), "insert on conflict")?;
    refuse(returning.is_some() || output.is_some(), "insert returning")?;
    refuse(
        !optimizer_hints.is_empty()
            || table_alias.is_some()
            || *by_name
            || *overwrite
            || !assignments.is_empty()
            || partitioned.is_some()
            || !after_columns.is_empty()
            || overriding.is_some()
            || *has_table_keyword
            || priority.is_some()
            || insert_alias.is_some()
            || settings.is_some()
            || format_clause.is_some()
            || multi_table_insert_type.is_some()
            || !multi_table_into_clauses.is_empty()
            || !multi_table_when_clauses.is_empty()
            || multi_table_else_clause.is_some(),
        "insert options",
    )?;
    let Some(source) = source else {
        return unsupported("insert without source");
    };
    let table_columns = cat.table(table)?;
    // The column list is resolved before the source is translated, so that a fail in it is
    // never hidden behind an `unsupported` source.
    let listed = listed_columns(table, table_columns, columns)?;
    let mut query = root(cat, source)?;
    let positions = if columns.is_empty() {
        if query.width > table_columns.len() {
            return fail("insert has more expressions than target columns");
        }
        (0..query.width).collect()
    } else {
        if query.width != listed.len() {
            return fail("insert source arity differs from the column list");
        }
        listed
    };
    check_lengths(source, &mut query, table_columns, &positions)?;
    Ok(send(
        Change::Insert {
            table: table.clone(),
            columns: positions,
            query,
        },
        Edit::Nothing,
    ))
}

/// The positions in `table`, whose columns are `table_columns`, of the columns an `INSERT`
/// lists, in order.
fn listed_columns(
    table: &Name,
    table_columns: &[Column],
    columns: &[ObjectName],
) -> Result<Vec<usize>> {
    let mut listed = Vec::with_capacity(columns.len());
    let mut seen = HashSet::new();
    for column in columns {
        let column = object_name(column)?;
        let Some(position) = table_columns.iter().position(|c| c.name == column) else {
            return fail(format!("unknown column {column} in {table}"));
        };
        if !seen.insert(position) {
            return fail(format!("duplicate column {column}"));
        }
        listed.push(position);
    }
    Ok(listed)
}

/// Wrap an expression in `CastNumeric(CAST(expr AS numeric), p, s)` for a `NUMERIC(p, s)` column.
fn wrap_numeric_mod(expr: RawExpr, p: u64, s: u64) -> Result<RawExpr> {
    let precision =
        u32::try_from(p).map_err(|_| Reject::Unsupported("numeric precision too large".into()))?;
    let scale =
        u32::try_from(s).map_err(|_| Reject::Unsupported("numeric scale too large".into()))?;
    Ok(RawExpr::CastNumeric {
        expr: Box::new(RawExpr::Cast {
            expr: Box::new(expr),
            ty: TypeName::Numeric,
        }),
        precision,
        scale,
    })
}

/// Descend through `LetRel` / `LetRec` wrappers to reach an underlying `RawPlan::Values`.
/// Does not descend through `RawPlan::Limit`, because `ORDER BY` / `LIMIT` / `OFFSET` must run
/// before target-column `NUMERIC(p, s)` typmod casts or `CHAR`/`VARCHAR` literal checks.
fn unwrap_values_mut(plan: &mut RawPlan) -> Option<&mut Vec<Vec<RawExpr>>> {
    match plan {
        RawPlan::Values { rows, .. } => Some(rows),
        RawPlan::LetRel { body, .. } | RawPlan::LetRec { body, .. } => unwrap_values_mut(body),
        RawPlan::Limit { .. }
        | RawPlan::Scan(_)
        | RawPlan::Filter { .. }
        | RawPlan::Project { .. }
        | RawPlan::Distinct(_)
        | RawPlan::Join { .. }
        | RawPlan::DepJoin { .. }
        | RawPlan::SetOp { .. }
        | RawPlan::Aggregate { .. }
        | RawPlan::Window { .. }
        | RawPlan::RelRef { .. } => None,
    }
}

/// Unwrap parenthesized `SetExpr::Query` around `SetExpr::Values`.
fn unwrap_ast_values(mut body: &SetExpr) -> Option<&sqlparser::ast::Values> {
    loop {
        match body {
            SetExpr::Values(v) => return Some(v),
            SetExpr::Query(q) => body = q.body.as_ref(),
            SetExpr::Select(_)
            | SetExpr::SetOperation { .. }
            | SetExpr::Insert(_)
            | SetExpr::Update(_)
            | SetExpr::Delete(_)
            | SetExpr::Merge(_)
            | SetExpr::Table(_) => return None,
        }
    }
}

/// Checks string literals in `INSERT ... VALUES` against `VARCHAR(n)` and `CHAR(n)` column
/// limits, and enforces `NUMERIC(p, s)` precision/scale typmods on every `INSERT` source
/// (`VALUES`, `SELECT`, `LIMIT`, `WITH`), column `i` going to `table_columns[positions[i]]`.
///
/// * `VARCHAR(n)`: refuses a string literal longer than `n` characters (`types.rs`).
/// * `CHAR(n)`: strips trailing ASCII spaces; refuses if the remaining length exceeds `n`, else
///   right-pads with ASCII spaces to `n` characters and rewrites the literal as `Literal::Bpchar`.
/// * `NUMERIC(p, s)`: wraps target column `i` in `cast_numeric:p:s(CAST(... AS numeric))`.
///
/// Only literals of a `VALUES` source are checked/padded for `CHAR(n)`/`VARCHAR(n)`; a computed
/// value is not (`types.rs`).
fn check_lengths(
    source: &Query,
    query: &mut RawQuery,
    table_columns: &[Column],
    positions: &[usize],
) -> Result<()> {
    let has_tail = !query.order.is_empty() || query.fetch.is_some() || query.offset != 0;
    let mut numeric_handled_in_values = false;
    if !has_tail
        && let (Some(values), Some(raw_rows)) = (
            unwrap_ast_values(source.body.as_ref()),
            unwrap_values_mut(&mut query.plan),
        )
    {
        numeric_handled_in_values = true;
        for (row, raw_row) in values.rows.iter().zip(raw_rows.iter_mut()) {
            for ((e, raw_e), position) in row.content.iter().zip(raw_row.iter_mut()).zip(positions)
            {
                if let Some((p, s)) = table_columns.get(*position).and_then(|c| c.numeric_mod) {
                    let inner = std::mem::replace(raw_e, RawExpr::Null(()));
                    *raw_e = wrap_numeric_mod(inner, p, s)?;
                }
                let limit = table_columns.get(*position).and_then(|c| c.char_limit);
                let Some(text) = string_literal(e) else {
                    continue;
                };
                match limit {
                    Some(CharLimit::Varchar(n)) => {
                        if usize::try_from(n).is_ok_and(|n| text.chars().count() > n) {
                            return unsupported("string longer than its varchar(n) column");
                        }
                    }
                    Some(CharLimit::Bpchar(n)) => {
                        let Ok(n) = usize::try_from(n) else {
                            return unsupported("char length too large");
                        };
                        let trimmed = text.trim_end_matches(' ');
                        let len = trimmed.chars().count();
                        if len > n {
                            return unsupported("string longer than its char(n) column");
                        }
                        let mut padded = String::with_capacity(trimmed.len() + (n - len));
                        padded.push_str(trimmed);
                        for _ in 0..(n - len) {
                            padded.push(' ');
                        }
                        *raw_e = RawExpr::Lit(Literal::Bpchar(padded));
                    }
                    None => {}
                }
            }
        }
    }
    let has_numeric_mod = positions.iter().any(|pos| {
        table_columns
            .get(*pos)
            .and_then(|c| c.numeric_mod)
            .is_some()
    });
    if has_numeric_mod && !numeric_handled_in_values {
        if !has_tail && let RawPlan::Project { exprs, .. } = &mut query.plan {
            for (i, pos) in positions.iter().enumerate() {
                if let Some((p, s)) = table_columns.get(*pos).and_then(|c| c.numeric_mod)
                    && let Some(e) = exprs.get_mut(i)
                {
                    let inner = std::mem::replace(e, RawExpr::Null(()));
                    *e = wrap_numeric_mod(inner, p, s)?;
                }
            }
        } else {
            let base = std::mem::replace(
                &mut query.plan,
                RawPlan::Values {
                    arity: 0,
                    rows: Vec::new(),
                },
            );
            let input = if has_tail {
                RawPlan::Limit {
                    input: Box::new(base),
                    order: std::mem::take(&mut query.order),
                    fetch: query.fetch.take(),
                    offset: std::mem::take(&mut query.offset),
                }
            } else {
                base
            };
            let exprs = positions
                .iter()
                .enumerate()
                .map(|(i, pos)| {
                    let col = RawExpr::col(i);
                    if let Some((p, s)) = table_columns.get(*pos).and_then(|c| c.numeric_mod) {
                        wrap_numeric_mod(col, p, s)
                    } else {
                        Ok(col)
                    }
                })
                .collect::<Result<Vec<_>>>()?;
            query.plan = RawPlan::Project {
                input: Box::new(input),
                exprs,
            };
        }
    }
    Ok(())
}

fn drop(cat: &Catalog, table: bool, if_exists: bool, names: &[Name]) -> Result<Action> {
    let [name] = names else {
        return unsupported("drop several");
    };
    match (cat.get(name), table) {
        (Some(CatalogEntry::Poisoned(reason)), _) => unsupported(reason.as_str()),
        (Some(CatalogEntry::Table(_)), true) => Ok(send(
            Change::DropTable { name: name.clone() },
            Edit::Remove(name.clone()),
        )),
        (Some(CatalogEntry::View), false) => Ok(Action::Skip {
            reject: Reject::Unsupported("view".into()),
            edit: Edit::Remove(name.clone()),
        }),
        (Some(CatalogEntry::View), true) => fail(format!("{name} is a view")),
        (Some(CatalogEntry::Table(_)), false) => fail(format!("{name} is a table")),
        (None, _) if if_exists => Ok(accept(Edit::Nothing)),
        (None, _) => fail(format!("unknown relation {name}")),
    }
}

fn create_index(cat: &Catalog, ci: &CreateIndex) -> Result<Action> {
    let table = object_name(&ci.table_name)?;
    cat.table(&table)?;
    Ok(accept(Edit::Nothing))
}

fn create_view(cat: &Catalog, name: &Name) -> Result<Action> {
    match cat.get(name) {
        Some(CatalogEntry::Poisoned(reason)) => unsupported(reason.as_str()),
        Some(CatalogEntry::Table(_) | CatalogEntry::View) => {
            fail(format!("relation {name} exists"))
        }
        None => Ok(Action::Skip {
            reject: Reject::Unsupported("statement CreateView".into()),
            edit: Edit::RegisterView(name.clone()),
        }),
    }
}
