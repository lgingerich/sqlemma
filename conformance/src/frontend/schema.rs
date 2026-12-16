//! Schema DDL extraction for equivalence checking (`checkEquiv`).
//!
//! Unlike [`super::plan_statement`] (which is for `sqllogictest` execution and ignores constraints),
//! [`extract_schema`] parses a sequence of `CREATE TABLE` statements, populates a [`Catalog`],
//! records each table's columns in canonical wire-type form, and extracts `NOT NULL`,
//! `PRIMARY KEY`, `UNIQUE` (including `NULLS NOT DISTINCT`), and `FOREIGN KEY` constraints into
//! [`RawConstraint`] values.

use std::collections::{HashMap, HashSet};

use sqlparser::ast::{
    ColumnDef, ColumnOption, ColumnOptionDef, ConstraintCharacteristics,
    ConstraintReferenceMatchKind, CreateTable, Expr, ForeignKeyConstraint, Ident, IndexColumn,
    KeyOrIndexDisplay, NullsDistinctOption, OrderByExpr, OrderByOptions, PrimaryKeyConstraint,
    Statement, TableConstraint, UniqueConstraint,
};

use super::statement::{parse_create_table_columns, parse_statements};
use super::{
    Catalog, Column, Edit, Name, Reject, Result, fail, ident_name, object_name, refuse, unsupported,
};
use crate::protocol::RawConstraint;
use crate::util::variant_name;

/// One table's name and typed columns as extracted from a schema DDL script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableSchema {
    pub name: Name,
    pub columns: Vec<Column>,
}

/// The catalog, tables, and integrity constraints extracted from a schema DDL script.
#[derive(Clone, Debug)]
pub struct ExtractedSchema {
    pub catalog: Catalog,
    pub tables: Vec<TableSchema>,
    pub constraints: Vec<RawConstraint>,
}

/// A parsed `CREATE TABLE` kept across the two extraction passes so forward-referenced
/// `FOREIGN KEY` constraints resolve against the complete catalog.
struct ParsedTable<'a> {
    name: Name,
    ct: &'a CreateTable,
}

/// Parses a schema DDL script of `CREATE TABLE` statements into a populated [`Catalog`],
/// wire-typed [`TableSchema`] entries, and [`RawConstraint`]s.
///
/// The returned [`Catalog`] can be passed directly to [`super::query_of`].
pub fn extract_schema(sql: &str) -> std::result::Result<ExtractedSchema, Reject> {
    let statements = parse_statements(sql)?;
    let mut catalog = Catalog::default();
    let mut tables = Vec::with_capacity(statements.len());
    let mut parsed = Vec::with_capacity(statements.len());

    // Pass 1: validate every statement is a plain `CREATE TABLE` and populate the catalog.
    for stmt in &statements {
        let Statement::CreateTable(ct) = stmt else {
            return unsupported(format!("statement {}", variant_name(stmt)));
        };
        let (name, columns) = parse_table_def(&catalog, ct)?;
        catalog.apply(Edit::CreateTable(name.clone(), columns.clone()));
        tables.push(TableSchema {
            name: name.clone(),
            columns,
        });
        parsed.push(ParsedTable { name, ct });
    }

    // Pass 2a: extract local constraints (`NOT NULL`, `PRIMARY KEY`, `UNIQUE`) and collect each
    // table's primary key so `FOREIGN KEY ... REFERENCES t` without an explicit column list can
    // resolve to `t`'s primary key.
    let mut constraints = Vec::new();
    let mut primary_keys: HashMap<Name, Vec<usize>> = HashMap::new();
    let mut pending_fks: Vec<PendingFk<'_>> = Vec::new();

    for entry in &parsed {
        let table_cols = catalog.table(&entry.name)?;
        extract_column_constraints(
            &entry.name,
            entry.ct,
            &mut constraints,
            &mut primary_keys,
            &mut pending_fks,
        )?;
        extract_table_constraints(
            &entry.name,
            table_cols,
            entry.ct,
            &mut constraints,
            &mut primary_keys,
            &mut pending_fks,
        )?;
    }

    // Pass 2b: resolve `FOREIGN KEY` constraints now that all tables and primary keys are known.
    for fk in pending_fks {
        let resolved = resolve_foreign_key(&catalog, &primary_keys, fk)?;
        constraints.push(resolved);
    }

    Ok(ExtractedSchema {
        catalog,
        tables,
        constraints,
    })
}

/// Deferred `FOREIGN KEY` constraint awaiting Pass 2b resolution against the full catalog.
struct PendingFk<'a> {
    table: Name,
    local_cols: Vec<usize>,
    fk: &'a ForeignKeyConstraint,
}

fn parse_table_def(cat: &Catalog, ct: &CreateTable) -> Result<(Name, Vec<Column>)> {
    let columns = parse_create_table_columns(ct)?;
    let name = object_name(&ct.name)?;
    if cat.get(&name).is_some() {
        return fail(format!("duplicate table {name}"));
    }
    Ok((name, columns))
}

fn check_characteristics(characteristics: Option<&ConstraintCharacteristics>) -> Result<()> {
    let Some(ConstraintCharacteristics {
        deferrable: _,
        initially: _,
        enforced,
    }) = characteristics
    else {
        return Ok(());
    };
    refuse(*enforced == Some(false), "not enforced constraint")
}

fn nulls_not_distinct(opt: NullsDistinctOption) -> bool {
    match opt {
        NullsDistinctOption::None | NullsDistinctOption::Distinct => false,
        NullsDistinctOption::NotDistinct => true,
    }
}

fn resolve_col_ident(table: &str, table_cols: &[Column], ident: &Ident) -> Result<usize> {
    let col_name = ident_name(ident);
    let Some(pos) = table_cols.iter().position(|c| c.name == col_name) else {
        return fail(format!("unknown column {col_name} in {table}"));
    };
    Ok(pos)
}

fn resolve_index_columns(
    table: &str,
    table_cols: &[Column],
    columns: &[IndexColumn],
) -> Result<Vec<usize>> {
    if columns.is_empty() {
        return fail(format!("empty key column list in {table}"));
    }
    let mut cols = Vec::with_capacity(columns.len());
    let mut seen = HashSet::new();
    for IndexColumn {
        column:
            OrderByExpr {
                expr,
                options:
                    OrderByOptions {
                        sort: _,
                        nulls_first: _,
                    },
                with_fill,
            },
        operator_class,
    } in columns
    {
        refuse(
            operator_class.is_some() || with_fill.is_some(),
            "key column options",
        )?;
        let Expr::Identifier(ident) = expr else {
            return unsupported("expression in key constraint");
        };
        let pos = resolve_col_ident(table, table_cols, ident)?;
        if !seen.insert(pos) {
            return fail(format!(
                "duplicate column {} in key on {table}",
                ident_name(ident)
            ));
        }
        cols.push(pos);
    }
    Ok(cols)
}

fn resolve_ident_columns(
    table: &str,
    table_cols: &[Column],
    columns: &[Ident],
) -> Result<Vec<usize>> {
    let mut cols = Vec::with_capacity(columns.len());
    let mut seen = HashSet::new();
    for ident in columns {
        let pos = resolve_col_ident(table, table_cols, ident)?;
        if !seen.insert(pos) {
            return fail(format!(
                "duplicate column {} in foreign key on {table}",
                ident_name(ident)
            ));
        }
        cols.push(pos);
    }
    Ok(cols)
}

fn record_primary_key(
    table: &Name,
    cols: Vec<usize>,
    constraints: &mut Vec<RawConstraint>,
    primary_keys: &mut HashMap<Name, Vec<usize>>,
) -> Result<()> {
    if primary_keys.contains_key(table) {
        return fail(format!("multiple primary keys on {table}"));
    }
    primary_keys.insert(table.clone(), cols.clone());
    constraints.push(RawConstraint::PrimaryKey {
        table: table.clone(),
        cols,
    });
    Ok(())
}

fn extract_column_constraints<'a>(
    table: &Name,
    ct: &'a CreateTable,
    constraints: &mut Vec<RawConstraint>,
    primary_keys: &mut HashMap<Name, Vec<usize>>,
    pending_fks: &mut Vec<PendingFk<'a>>,
) -> Result<()> {
    for (
        col_idx,
        ColumnDef {
            name: _,
            data_type: _,
            options,
        },
    ) in ct.columns.iter().enumerate()
    {
        for ColumnOptionDef { name: _, option } in options {
            extract_column_option(
                table,
                col_idx,
                option,
                constraints,
                primary_keys,
                pending_fks,
            )?;
        }
    }
    Ok(())
}

fn extract_column_option<'a>(
    table: &Name,
    col_idx: usize,
    option: &'a ColumnOption,
    constraints: &mut Vec<RawConstraint>,
    primary_keys: &mut HashMap<Name, Vec<usize>>,
    pending_fks: &mut Vec<PendingFk<'a>>,
) -> Result<()> {
    match option {
        ColumnOption::Null | ColumnOption::Default(_) => {}
        ColumnOption::Check(_) => return unsupported("check constraint"),
        ColumnOption::NotNull => {
            constraints.push(RawConstraint::NotNull {
                table: table.clone(),
                col: col_idx,
            });
        }
        ColumnOption::PrimaryKey(PrimaryKeyConstraint {
            name: _,
            index_name,
            index_type,
            columns,
            include,
            index_options,
            characteristics,
        }) => {
            refuse(
                index_name.is_some()
                    || index_type.is_some()
                    || !columns.is_empty()
                    || !include.is_empty()
                    || !index_options.is_empty(),
                "primary key options",
            )?;
            check_characteristics(characteristics.as_ref())?;
            record_primary_key(table, vec![col_idx], constraints, primary_keys)?;
        }
        ColumnOption::Unique(UniqueConstraint {
            name: _,
            index_name,
            index_type_display,
            index_type,
            columns,
            include,
            index_options,
            characteristics,
            nulls_distinct,
        }) => {
            match index_type_display {
                KeyOrIndexDisplay::None | KeyOrIndexDisplay::Key | KeyOrIndexDisplay::Index => {}
            }
            refuse(
                index_name.is_some()
                    || index_type.is_some()
                    || !columns.is_empty()
                    || !include.is_empty()
                    || !index_options.is_empty(),
                "unique constraint options",
            )?;
            check_characteristics(characteristics.as_ref())?;
            constraints.push(RawConstraint::Unique {
                table: table.clone(),
                cols: vec![col_idx],
                nulls_not_distinct: nulls_not_distinct(*nulls_distinct),
            });
        }
        ColumnOption::ForeignKey(fk) => {
            refuse(!fk.columns.is_empty(), "column foreign key column list")?;
            pending_fks.push(PendingFk {
                table: table.clone(),
                local_cols: vec![col_idx],
                fk,
            });
        }
        ColumnOption::Materialized(..)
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
        | ColumnOption::Invisible => {
            return unsupported(format!("column option {}", variant_name(option)));
        }
    }
    Ok(())
}

fn extract_table_constraints<'a>(
    table: &Name,
    table_cols: &[Column],
    ct: &'a CreateTable,
    constraints: &mut Vec<RawConstraint>,
    primary_keys: &mut HashMap<Name, Vec<usize>>,
    pending_fks: &mut Vec<PendingFk<'a>>,
) -> Result<()> {
    for constraint in &ct.constraints {
        match constraint {
            TableConstraint::Check(_) => return unsupported("check constraint"),
            TableConstraint::PrimaryKey(PrimaryKeyConstraint {
                name: _,
                index_name,
                index_type,
                columns,
                include,
                index_options,
                characteristics,
            }) => {
                refuse(
                    index_name.is_some()
                        || index_type.is_some()
                        || !include.is_empty()
                        || !index_options.is_empty(),
                    "primary key options",
                )?;
                check_characteristics(characteristics.as_ref())?;
                let cols = resolve_index_columns(table, table_cols, columns)?;
                record_primary_key(table, cols, constraints, primary_keys)?;
            }
            TableConstraint::Unique(UniqueConstraint {
                name: _,
                index_name,
                index_type_display,
                index_type,
                columns,
                include,
                index_options,
                characteristics,
                nulls_distinct,
            }) => {
                match index_type_display {
                    KeyOrIndexDisplay::None | KeyOrIndexDisplay::Key | KeyOrIndexDisplay::Index => {
                    }
                }
                refuse(
                    index_name.is_some()
                        || index_type.is_some()
                        || !include.is_empty()
                        || !index_options.is_empty(),
                    "unique constraint options",
                )?;
                check_characteristics(characteristics.as_ref())?;
                let cols = resolve_index_columns(table, table_cols, columns)?;
                constraints.push(RawConstraint::Unique {
                    table: table.clone(),
                    cols,
                    nulls_not_distinct: nulls_not_distinct(*nulls_distinct),
                });
            }
            TableConstraint::ForeignKey(fk) => {
                if fk.columns.is_empty() {
                    return fail(format!("empty foreign key column list in {table}"));
                }
                let local_cols = resolve_ident_columns(table, table_cols, &fk.columns)?;
                pending_fks.push(PendingFk {
                    table: table.clone(),
                    local_cols,
                    fk,
                });
            }
            TableConstraint::Index(..)
            | TableConstraint::FulltextOrSpatial(..)
            | TableConstraint::PrimaryKeyUsingIndex(..)
            | TableConstraint::UniqueUsingIndex(..)
            | TableConstraint::Exclude(..) => {
                return unsupported(format!("table constraint {}", variant_name(constraint)));
            }
        }
    }
    Ok(())
}

fn resolve_foreign_key(
    catalog: &Catalog,
    primary_keys: &HashMap<Name, Vec<usize>>,
    pending: PendingFk<'_>,
) -> Result<RawConstraint> {
    let ForeignKeyConstraint {
        name: _,
        index_name,
        columns: _,
        foreign_table,
        referred_columns,
        on_delete: _,
        on_update: _,
        match_kind,
        characteristics,
    } = pending.fk;
    refuse(index_name.is_some(), "foreign key index name")?;
    match match_kind {
        None | Some(ConstraintReferenceMatchKind::Simple) => {}
        Some(ConstraintReferenceMatchKind::Full | ConstraintReferenceMatchKind::Partial) => {
            return unsupported("foreign key match kind");
        }
    }
    check_characteristics(characteristics.as_ref())?;
    let ref_table = object_name(foreign_table)?;
    let ref_table_cols = catalog.table(&ref_table)?;
    let ref_cols = if referred_columns.is_empty() {
        let Some(pk) = primary_keys.get(&ref_table) else {
            return fail(format!(
                "foreign key on {} references {ref_table} without columns and {ref_table} has no primary key",
                pending.table
            ));
        };
        pk.clone()
    } else {
        resolve_ident_columns(&ref_table, ref_table_cols, referred_columns)?
    };
    if pending.local_cols.len() != ref_cols.len() {
        return fail(format!(
            "foreign key on {} has {} columns but references {} columns of {ref_table}",
            pending.table,
            pending.local_cols.len(),
            ref_cols.len()
        ));
    }
    let local_table_cols = catalog.table(&pending.table)?;
    for (&local_idx, &ref_idx) in pending.local_cols.iter().zip(ref_cols.iter()) {
        let local_ty = local_table_cols.get(local_idx).map(|c| c.ty);
        let ref_ty = ref_table_cols.get(ref_idx).map(|c| c.ty);
        if local_ty != ref_ty {
            return unsupported("foreign key column type mismatch");
        }
    }
    Ok(RawConstraint::ForeignKey {
        table: pending.table,
        cols: pending.local_cols,
        ref_table,
        ref_cols,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::{parse_statement, query_of};
    use crate::raw::TypeName;

    fn col(name: &str, ty: TypeName) -> Column {
        Column {
            name: name.into(),
            ty,
            char_limit: None,
            numeric_mod: None,
        }
    }

    #[test]
    fn extracts_column_constraints_and_populates_catalog() {
        let sql = r"
            CREATE TABLE orgs (
                id INT PRIMARY KEY,
                slug TEXT NOT NULL
            );
            CREATE TABLE users (
                id INT PRIMARY KEY,
                email TEXT NOT NULL UNIQUE,
                code TEXT UNIQUE NULLS NOT DISTINCT,
                org_id INT REFERENCES orgs(id)
            );
        ";
        let schema = extract_schema(sql).unwrap();

        assert_eq!(
            schema.tables,
            vec![
                TableSchema {
                    name: "orgs".into(),
                    columns: vec![col("id", TypeName::Int4), col("slug", TypeName::Text)],
                },
                TableSchema {
                    name: "users".into(),
                    columns: vec![
                        col("id", TypeName::Int4),
                        col("email", TypeName::Text),
                        col("code", TypeName::Text),
                        col("org_id", TypeName::Int4),
                    ],
                },
            ]
        );
        assert_eq!(
            schema.constraints,
            vec![
                RawConstraint::PrimaryKey {
                    table: "orgs".into(),
                    cols: vec![0],
                },
                RawConstraint::NotNull {
                    table: "orgs".into(),
                    col: 1,
                },
                RawConstraint::PrimaryKey {
                    table: "users".into(),
                    cols: vec![0],
                },
                RawConstraint::NotNull {
                    table: "users".into(),
                    col: 1,
                },
                RawConstraint::Unique {
                    table: "users".into(),
                    cols: vec![1],
                    nulls_not_distinct: false,
                },
                RawConstraint::Unique {
                    table: "users".into(),
                    cols: vec![2],
                    nulls_not_distinct: true,
                },
                RawConstraint::ForeignKey {
                    table: "users".into(),
                    cols: vec![3],
                    ref_table: "orgs".into(),
                    ref_cols: vec![0],
                },
            ]
        );

        // `query_of` works directly on the returned catalog.
        let stmt =
            parse_statement("SELECT u.email, o.slug FROM users u JOIN orgs o ON u.org_id = o.id")
                .unwrap();
        let raw_q = query_of(&schema.catalog, &stmt).unwrap();
        assert_eq!(raw_q.width, 2);
    }

    #[test]
    fn extracts_table_constraints_and_forward_fks() {
        let sql = r"
            CREATE TABLE memberships (
                user_id INT NOT NULL,
                org_id INT NOT NULL,
                role TEXT DEFAULT 'member',
                PRIMARY KEY (user_id, org_id),
                FOREIGN KEY (user_id) REFERENCES users ON DELETE CASCADE,
                FOREIGN KEY (org_id) REFERENCES orgs(id) ON UPDATE RESTRICT
            );
            CREATE TABLE users (id INT PRIMARY KEY);
            CREATE TABLE orgs (
                id INT,
                slug TEXT,
                region TEXT,
                PRIMARY KEY (id),
                UNIQUE (slug, region),
                UNIQUE NULLS NOT DISTINCT (region)
            );
        ";
        let schema = extract_schema(sql).unwrap();
        assert_eq!(
            schema.constraints,
            vec![
                RawConstraint::NotNull {
                    table: "memberships".into(),
                    col: 0,
                },
                RawConstraint::NotNull {
                    table: "memberships".into(),
                    col: 1,
                },
                RawConstraint::PrimaryKey {
                    table: "memberships".into(),
                    cols: vec![0, 1],
                },
                RawConstraint::PrimaryKey {
                    table: "users".into(),
                    cols: vec![0],
                },
                RawConstraint::PrimaryKey {
                    table: "orgs".into(),
                    cols: vec![0],
                },
                RawConstraint::Unique {
                    table: "orgs".into(),
                    cols: vec![1, 2],
                    nulls_not_distinct: false,
                },
                RawConstraint::Unique {
                    table: "orgs".into(),
                    cols: vec![2],
                    nulls_not_distinct: true,
                },
                RawConstraint::ForeignKey {
                    table: "memberships".into(),
                    cols: vec![0],
                    ref_table: "users".into(),
                    ref_cols: vec![0],
                },
                RawConstraint::ForeignKey {
                    table: "memberships".into(),
                    cols: vec![1],
                    ref_table: "orgs".into(),
                    ref_cols: vec![0],
                },
            ]
        );
    }

    #[test]
    fn composite_foreign_key_and_case_folding() {
        let sql = r#"
            CREATE TABLE Parent (
                "A" BIGINT,
                B TEXT,
                PRIMARY KEY ("A", b)
            );
            CREATE TABLE Child (
                pa BIGINT,
                pb TEXT,
                FOREIGN KEY (pa, pb) REFERENCES parent ("A", B)
            );
        "#;
        let schema = extract_schema(sql).unwrap();
        assert_eq!(
            schema.tables[0].columns,
            vec![col("A", TypeName::Int), col("b", TypeName::Text)]
        );
        assert_eq!(
            schema.constraints,
            vec![
                RawConstraint::PrimaryKey {
                    table: "parent".into(),
                    cols: vec![0, 1],
                },
                RawConstraint::ForeignKey {
                    table: "child".into(),
                    cols: vec![0, 1],
                    ref_table: "parent".into(),
                    ref_cols: vec![0, 1],
                },
            ]
        );
    }

    #[test]
    fn rejects_invalid_and_unsupported_schema_constructs() {
        assert!(matches!(
            extract_schema("SELECT 1"),
            Err(Reject::Unsupported(_))
        ));
        assert!(matches!(
            extract_schema("CREATE TABLE t (a INT PRIMARY KEY NOT ENFORCED)"),
            Err(Reject::Unsupported(_))
        ));
        assert!(matches!(
            extract_schema(
                "CREATE TABLE p (id INT PRIMARY KEY);
                 CREATE TABLE c (pid INT REFERENCES p(id) MATCH FULL)"
            ),
            Err(Reject::Unsupported(_))
        ));
        assert!(matches!(
            extract_schema("CREATE TABLE t (a INT); CREATE TABLE t (b INT)"),
            Err(Reject::Fail(_))
        ));
        assert!(matches!(
            extract_schema("CREATE TABLE t (a INT, PRIMARY KEY (missing))"),
            Err(Reject::Fail(_))
        ));
        assert!(matches!(
            extract_schema("CREATE TABLE t (a INT REFERENCES missing(id))"),
            Err(Reject::Fail(_))
        ));
        assert!(matches!(
            extract_schema(
                "CREATE TABLE p (id INT);
                 CREATE TABLE c (pid INT REFERENCES p)"
            ),
            Err(Reject::Fail(_))
        ));
        assert!(matches!(
            extract_schema(
                "CREATE TABLE p (a INT, b INT, PRIMARY KEY (a, b));
                 CREATE TABLE c (x INT, FOREIGN KEY (x) REFERENCES p(a, b))"
            ),
            Err(Reject::Fail(_))
        ));
        assert_eq!(
            extract_schema("CREATE TABLE t (a INT NOT NULL CHECK (a > 0))").unwrap_err(),
            Reject::Unsupported("check constraint".into())
        );
        assert_eq!(
            extract_schema("CREATE TABLE t (a INT, CHECK (a > 0))").unwrap_err(),
            Reject::Unsupported("check constraint".into())
        );
        assert_eq!(
            extract_schema(
                "CREATE TABLE p (id BIGINT PRIMARY KEY);
                 CREATE TABLE c (pid INT REFERENCES p(id))"
            )
            .unwrap_err(),
            Reject::Unsupported("foreign key column type mismatch".into())
        );
    }
}
