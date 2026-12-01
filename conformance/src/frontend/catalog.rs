//! What the front end knows about a test file's relations: each table's column names, which
//! names are views, and which tables an unsupported statement may have changed.

use std::collections::HashMap;

use super::{Changes, Edit, Name, Result, fail, unsupported};

/// The front end's knowledge of one relation name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Relation {
    /// A table the runner holds, with its column names in order.
    Table(Vec<Name>),
    /// A view: unsupported on use.
    View,
    /// A table whose contents or definition an unsupported statement may have changed. The
    /// string is the `unsupported` reason of every later record that uses it.
    Poisoned(String),
}

/// The relations of one test file.
#[derive(Clone, Debug, Default)]
pub struct Catalog {
    relations: HashMap<Name, Relation>,
    /// Set once a statement changed tables that cannot be determined: a
    /// [`Relation::Poisoned`] that every name stands for.
    all_poisoned: Option<Relation>,
}

impl Catalog {
    /// What `name` is, if anything.
    pub fn get(&self, name: &str) -> Option<&Relation> {
        self.all_poisoned
            .as_ref()
            .or_else(|| self.relations.get(name))
    }

    /// The columns of the table `name`, or why it cannot be read.
    pub fn table(&self, name: &str) -> Result<&[Name]> {
        match self.get(name) {
            Some(Relation::Table(columns)) => Ok(columns),
            Some(Relation::View) => unsupported("view"),
            Some(Relation::Poisoned(reason)) => unsupported(reason.as_str()),
            None => fail(format!("unknown table {name}")),
        }
    }

    /// Records that a statement took effect.
    pub fn apply(&mut self, edit: Edit) {
        match edit {
            Edit::Nothing => {}
            Edit::CreateTable(name, columns) => {
                self.relations.insert(name, Relation::Table(columns));
            }
            Edit::Remove(name) => {
                self.relations.remove(&name);
            }
            Edit::RegisterView(name) => {
                self.relations.insert(name, Relation::View);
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
                    self.all_poisoned = Some(Relation::Poisoned(reason()));
                }
            }
            Changes::Tables(names) => {
                for name in names {
                    if !matches!(self.relations.get(name), Some(Relation::Poisoned(_))) {
                        self.relations
                            .insert(name.clone(), Relation::Poisoned(reason()));
                    }
                }
            }
        }
    }
}
