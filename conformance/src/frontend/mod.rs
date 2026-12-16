//! The front end: SQL text to the runner's requests.
//!
//! It parses with `sqlparser`'s `PostgreSqlDialect`, resolves names against the per-file
//! [`Catalog`], expands `*`, and desugars exactly the derived forms of `SPEC.md` §4.2. It never
//! simplifies, reorders or optimizes. Anything outside the Core stage is [`Reject::Unsupported`]
//! with a short, stable reason naming the construct; a supported construct that cannot be
//! translated (an unknown name, a wrong arity) is [`Reject::Fail`].

mod agg;
mod catalog;
mod cte;
mod expr;
mod query;
mod schema;
mod scope;
mod statement;
#[cfg(test)]
mod tests;
mod types;
mod win;

use sqlparser::ast::{Ident, ObjectName, ObjectNamePart};

pub use catalog::{Catalog, CatalogEntry, CharLimit, Column};
pub use schema::{ExtractedSchema, TableSchema, extract_schema};
pub use statement::{
    Action, Changes, Edit, PARSER_STACK, StatementPlan, parse_statement, parse_statements,
    plan_statement, prepared_query_of, query_of, query_of_params,
};

/// Why a record cannot be translated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reject {
    /// A construct outside the current stage. The reason is a histogram key.
    Unsupported(String),
    /// Anything else: the record is wrong for this front end.
    Fail(String),
}

pub(crate) type Result<T> = std::result::Result<T, Reject>;

pub(crate) fn unsupported<T>(reason: impl Into<String>) -> Result<T> {
    Err(Reject::Unsupported(reason.into()))
}

pub(crate) fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(Reject::Fail(message.into()))
}

/// `Err(unsupported(reason))` when `present`.
pub(crate) fn refuse(present: bool, reason: &str) -> Result<()> {
    if present { unsupported(reason) } else { Ok(()) }
}

/// A table or column name as the catalog stores it: unquoted identifiers fold to lower case,
/// quoted ones are kept as written.
pub type Name = String;

pub(crate) fn ident_name(ident: &Ident) -> Name {
    match ident.quote_style {
        None => ident.value.to_lowercase(),
        Some(_) => ident.value.clone(),
    }
}

/// The name of a relation, which must be a single identifier.
pub(crate) fn object_name(name: &ObjectName) -> Result<Name> {
    match name.0.as_slice() {
        [ObjectNamePart::Identifier(ident)] => Ok(ident_name(ident)),
        [_] => unsupported("function in object name"),
        _ => unsupported("qualified object name"),
    }
}
