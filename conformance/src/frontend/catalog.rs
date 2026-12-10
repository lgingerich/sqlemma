//! What the front end knows about a test file's relations: each table's columns, which names are
//! views, and which tables an unsupported statement may have changed.

use std::collections::HashMap;

use super::{Changes, Edit, Name, Result, fail, unsupported};
use crate::raw::TypeName;

/// Character length constraint on a string column (`VARCHAR(n)` or `CHAR(n)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CharLimit {
    /// `VARCHAR(n)`: at most `n` characters; no padding.
    Varchar(u64),
    /// `CHAR(n)` (or `CHAR`, defaulting to `n = 1`): fixed width `n` characters,
    /// right-padded with ASCII spaces on `INSERT ... VALUES`.
    Bpchar(u64),
}

/// A column of a table the runner holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Column {
    pub name: Name,
    /// The canonical wire type of this column.
    pub ty: TypeName,
    /// For a `VARCHAR(n)` or `CHAR(n)` column, its length limit and padding rule.
    pub char_limit: Option<CharLimit>,
    /// For a `NUMERIC(p, s)` / `DECIMAL(p, s)` column, its `(precision, scale)` modifier.
    pub numeric_mod: Option<(u64, u64)>,
}

/// The front end's knowledge of one relation name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatalogEntry {
    /// A table the runner holds, with its columns in order.
    Table(Vec<Column>),
    /// A view: unsupported on use.
    View,
    /// A table whose contents or definition an unsupported statement may have changed. The
    /// string is the `unsupported` reason of every later record that uses it.
    Poisoned(String),
}

/// The relations of one test file.
#[derive(Clone, Debug, Default)]
pub struct Catalog {
    relations: HashMap<Name, CatalogEntry>,
    /// Set once a statement changed tables that cannot be determined: a
    /// [`CatalogEntry::Poisoned`] that every name stands for.
    all_poisoned: Option<CatalogEntry>,
}

impl Catalog {
    /// What `name` is, if anything.
    pub fn get(&self, name: &str) -> Option<&CatalogEntry> {
        self.all_poisoned
            .as_ref()
            .or_else(|| self.relations.get(name))
    }

    /// The columns of the table `name`, or why it cannot be read.
    pub fn table(&self, name: &str) -> Result<&[Column]> {
        match self.get(name) {
            Some(CatalogEntry::Table(columns)) => Ok(columns),
            Some(CatalogEntry::View) => unsupported("view"),
            Some(CatalogEntry::Poisoned(reason)) => unsupported(reason.as_str()),
            None => fail(format!("unknown table {name}")),
        }
    }

    /// Records that a statement took effect.
    pub fn apply(&mut self, edit: Edit) {
        match edit {
            Edit::Nothing => {}
            Edit::CreateTable(name, columns) => {
                self.relations.insert(name, CatalogEntry::Table(columns));
            }
            Edit::Remove(name) => {
                self.relations.remove(&name);
            }
            Edit::RegisterView(name) => {
                self.relations.insert(name, CatalogEntry::View);
            }
        }
    }

    /// Marks the tables in `changes` as changed by a statement that was not applied as the
    /// reference engines applied it; `cause` says why, for example `unsupported statement
    /// Update`. Poison is permanent for the file.
    pub fn poison(&mut self, changes: &Changes, cause: &str) {
        let reason = || format!("table changed by {cause}");
        match changes {
            Changes::Nothing => {}
            Changes::Unknown => {
                if self.all_poisoned.is_none() {
                    self.all_poisoned = Some(CatalogEntry::Poisoned(reason()));
                }
            }
            Changes::Tables(names) => {
                for name in names {
                    if !matches!(self.relations.get(name), Some(CatalogEntry::Poisoned(_))) {
                        self.relations
                            .insert(name.clone(), CatalogEntry::Poisoned(reason()));
                    }
                }
            }
        }
    }
}
