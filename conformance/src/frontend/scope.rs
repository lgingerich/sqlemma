//! Name resolution: the relations a `FROM` clause brings into scope and the positions of their
//! columns in the concatenated row, and the scopes of the enclosing query levels that a
//! correlated subquery reads.

use std::rc::Rc;

use super::{Name, Reject, Result, fail};
use crate::raw::RawExpr;

/// One non-recursive CTE in scope: its name and its output column names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CteBinding {
    pub(crate) name: Name,
    pub(crate) columns: Vec<Option<Name>>,
}

/// PostgreSQL system columns present on every base table (`pg_attribute`, PG manual §5.5).
const SYSTEM_COLUMNS: &[&str] = &["ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"];

fn is_system_column(name: &str) -> bool {
    SYSTEM_COLUMNS.contains(&name)
}

/// One relation in a `FROM` clause.
#[derive(Clone, Debug)]
struct Rel {
    /// The name that qualifies its columns: the alias, else the table name. A derived table
    /// without an alias has none.
    qualifier: Option<Name>,
    /// Its column names; `None` for an unnamed derived column, which cannot be referenced.
    columns: Vec<Option<Name>>,
    /// `true` for a base table (`RawPlan::Scan`), `false` for CTEs, derived tables, and `VALUES`.
    is_table: bool,
}

/// The relations in scope, in `FROM` order; their columns are concatenated left to right. No
/// two of them have the same qualifier ([`Scope::concat`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    rels: Vec<Rel>,
    /// Set when the row this scope names is an `Aggregate`'s output rather than the `FROM` row:
    /// the group key column of each `FROM` position that is a grouping key on its own. A
    /// correlated subquery in a `SELECT` list, `HAVING` or `ORDER BY` of an aggregated query
    /// sees the query's row this way.
    grouped: Option<Rc<[Option<usize>]>>,
    /// The scope of the enclosing query level, whose row is one frame further out: a name not
    /// found here is looked up there (ISO 9075-2, 6.6 <identifier chain>).
    outer: Option<Rc<Scope>>,
    /// The non-recursive CTEs in scope (outermost first), propagated into expression subqueries.
    ctes: Rc<[CteBinding]>,
    /// Number of statement parameters (`$1..$N`) bound in the query's outermost row frame.
    param_count: usize,
    /// `true` only for a top-level `VALUES` plan (no enclosing row frame of its own), so
    /// statement parameters live at depth 0 rather than depth 1.
    is_values_root: bool,
}

/// The columns of one scope that a name matches, and whether its qualifier names a relation
/// of the scope.
struct Lookup {
    found: Vec<usize>,
    qualifier_seen: bool,
}

/// The columns brought in by `*` or `t.*`: their positions and names.
pub(crate) type Expanded<'a> = Vec<(usize, Option<&'a Name>)>;

impl Rel {
    /// The relation's columns, numbered from `start`.
    fn columns_from(&self, start: usize) -> impl Iterator<Item = (usize, Option<&Name>)> {
        self.columns
            .iter()
            .enumerate()
            .map(move |(i, name)| (start + i, name.as_ref()))
    }
}

impl Scope {
    /// A scope holding one non-table relation (CTE or derived table).
    pub(crate) fn single(qualifier: Option<Name>, columns: Vec<Option<Name>>) -> Scope {
        Self::one(qualifier, columns, false)
    }

    /// A scope holding one base table relation (which exposes PostgreSQL system columns).
    pub(crate) fn table(qualifier: Option<Name>, columns: Vec<Option<Name>>) -> Scope {
        Self::one(qualifier, columns, true)
    }

    fn one(qualifier: Option<Name>, columns: Vec<Option<Name>>, is_table: bool) -> Scope {
        Scope {
            rels: vec![Rel {
                qualifier,
                columns,
                is_table,
            }],
            grouped: None,
            outer: None,
            ctes: Rc::default(),
            param_count: 0,
            is_values_root: false,
        }
    }

    /// An empty scope (no `FROM` row) under `outer`.
    pub(crate) fn empty(outer: Option<Rc<Scope>>) -> Scope {
        Scope {
            rels: Vec::new(),
            grouped: None,
            outer,
            ctes: Rc::default(),
            param_count: 0,
            is_values_root: false,
        }
    }

    /// A scope for a top-level `VALUES` plan (no row frame of its own; statement parameters
    /// live directly at depth 0).
    pub(crate) fn values_root(param_count: usize) -> Scope {
        Scope {
            rels: Vec::new(),
            grouped: None,
            outer: None,
            ctes: Rc::default(),
            param_count,
            is_values_root: true,
        }
    }

    /// The scope with `outer` as its enclosing query level.
    pub(crate) fn with_outer(mut self, outer: Option<Rc<Scope>>) -> Scope {
        self.outer = outer;
        self
    }

    /// The scope with `ctes` as its enclosing CTE bindings (outermost first).
    pub(crate) fn with_ctes(mut self, ctes: Rc<[CteBinding]>) -> Scope {
        self.ctes = ctes;
        self
    }

    /// The scope with `param_count` statement parameters in the query's outermost row frame.
    pub(crate) fn with_params(mut self, param_count: usize) -> Scope {
        self.param_count = param_count;
        self
    }

    /// Number of statement parameters (`$1..$N`) in scope.
    pub(crate) fn param_count(&self) -> usize {
        self.param_count
    }

    /// Row-frame depth of the query's outermost statement-parameter frame from this scope.
    pub(crate) fn param_depth(&self) -> usize {
        if self.is_values_root {
            0
        } else {
            1 + self.outer.as_deref().map_or(0, Scope::param_depth)
        }
    }

    /// The CTE bindings in scope (outermost first).
    pub(crate) fn ctes(&self) -> &[CteBinding] {
        &self.ctes
    }

    /// The scope as an `Aggregate`'s output row sees it: position `p` of the `FROM` row is group
    /// key column `group[p]`, and a position that is not a grouping key cannot be read.
    pub(crate) fn grouped(mut self, group: Vec<Option<usize>>) -> Scope {
        self.grouped = Some(group.into());
        self
    }

    /// The scope of a join: `self`'s columns, then `right`'s. PostgreSQL rejects a `FROM` clause
    /// in which two items have the same name, a table's name or its alias ("table name ...
    /// specified more than once", `checkNameSpaceConflicts`), so this fails on a qualifier of
    /// `right` that `self` has. A derived table without an alias has no name and never
    /// conflicts.
    pub(crate) fn concat(mut self, right: Scope) -> Result<Scope> {
        for rel in &right.rels {
            if let Some(q) = &rel.qualifier
                && self.rels.iter().any(|r| r.qualifier.as_ref() == Some(q))
            {
                return fail(format!("table name {q} specified more than once"));
            }
        }
        self.rels.extend(right.rels);
        Ok(self)
    }

    /// The relations with their first column's position.
    fn positioned(&self) -> impl Iterator<Item = (usize, &Rel)> {
        self.rels.iter().scan(0, |offset, rel| {
            let start = *offset;
            *offset += rel.columns.len();
            Some((start, rel))
        })
    }

    /// The columns of this scope alone that the name matches.
    fn lookup(&self, qualifier: Option<&str>, column: &str) -> Lookup {
        let mut found = Vec::new();
        let mut qualifier_seen = false;
        for (start, rel) in self.positioned() {
            if let Some(q) = qualifier {
                if rel.qualifier.as_deref() != Some(q) {
                    continue;
                }
                qualifier_seen = true;
            }
            found.extend(
                rel.columns_from(start)
                    .filter(|(_, name)| name.is_some_and(|n| n == column))
                    .map(|(position, _)| position),
            );
        }
        Lookup {
            found,
            qualifier_seen,
        }
    }

    /// Whether this scope has a base table (`is_table = true`), matching `qualifier` if given.
    fn has_base_table(&self, qualifier: Option<&str>) -> bool {
        self.rels.iter().any(|rel| {
            rel.is_table
                && match qualifier {
                    Some(q) => rel.qualifier.as_deref() == Some(q),
                    None => true,
                }
        })
    }

    /// Whether `self` or any enclosing scope has a base table.
    fn has_base_table_in_chain(&self) -> bool {
        let mut scope = Some(self);
        while let Some(s) = scope {
            if s.has_base_table(None) {
                return true;
            }
            scope = s.outer.as_deref();
        }
        false
    }

    /// Whether `self` or any enclosing scope has a relation whose qualifier is `name`.
    fn has_qualifier_in_chain(&self, name: &str) -> bool {
        let mut scope = Some(self);
        while let Some(s) = scope {
            if s.rels.iter().any(|r| r.qualifier.as_deref() == Some(name)) {
                return true;
            }
            scope = s.outer.as_deref();
        }
        false
    }

    /// The position of column `column` in this scope's own row, qualified by `qualifier` if
    /// given; enclosing query levels are not searched.
    #[cfg(test)]
    pub(crate) fn resolve(&self, qualifier: Option<&str>, column: &str) -> Result<usize> {
        let lookup = self.lookup(qualifier, column);
        match lookup.found.as_slice() {
            [position] => Ok(*position),
            [] if is_system_column(column) && self.has_base_table(qualifier) => {
                Err(Reject::Unsupported(format!("system column {column}")))
            }
            _ => Err(not_found(qualifier, column, &lookup)),
        }
    }

    /// Resolve an unqualified column in this scope or any enclosing query level (matching
    /// PostgreSQL `colNameToVar`), returning `Ok(None)` when no column matches in any level,
    /// `Ok(Some(raw))` when one matches at the innermost matching level, or `Err` on ambiguity,
    /// an ungrouped outer column, a system column, or a whole-row reference.
    pub(crate) fn try_resolve_in_chain(&self, column: &str) -> Result<Option<RawExpr>> {
        let mut scope = self;
        let mut depth = 0;
        loop {
            let lookup = scope.lookup(None, column);
            match (lookup.found.as_slice(), &scope.outer) {
                ([position], _) => return scope.column(depth, *position, None, column).map(Some),
                ([], Some(outer)) => {
                    scope = outer;
                    depth += 1;
                }
                ([], None) => {
                    if is_system_column(column) && self.has_base_table_in_chain() {
                        return Err(Reject::Unsupported(format!("system column {column}")));
                    }
                    if self.has_qualifier_in_chain(column) {
                        return Err(Reject::Unsupported("whole-row reference".into()));
                    }
                    return Ok(None);
                }
                _ => return Err(not_found(None, column, &lookup)),
            }
        }
    }

    /// The column a name denotes, searching this scope and then each enclosing query level
    /// outward; the column's depth is the number of levels crossed. As in PostgreSQL
    /// (`colNameToVar`, `refnameNamespaceItem`), the innermost level with a match wins, a name
    /// two columns of one level match is ambiguous there, and a qualifier that names a relation
    /// of a level stops the search at that level even if the relation lacks the column.
    pub(crate) fn resolve_column(&self, qualifier: Option<&str>, column: &str) -> Result<RawExpr> {
        let mut scope = self;
        let mut depth = 0;
        loop {
            let lookup = scope.lookup(qualifier, column);
            match (lookup.found.as_slice(), &scope.outer) {
                ([position], _) => return scope.column(depth, *position, qualifier, column),
                ([], Some(outer)) if qualifier.is_none() || !lookup.qualifier_seen => {
                    scope = outer;
                    depth += 1;
                }
                ([], _) => {
                    if is_system_column(column)
                        && match qualifier {
                            Some(_) => scope.has_base_table(qualifier),
                            None => self.has_base_table_in_chain(),
                        }
                    {
                        return Err(Reject::Unsupported(format!("system column {column}")));
                    }
                    if qualifier.is_none() && self.has_qualifier_in_chain(column) {
                        return Err(Reject::Unsupported("whole-row reference".into()));
                    }
                    return Err(not_found(qualifier, column, &lookup));
                }
                _ => return Err(not_found(qualifier, column, &lookup)),
            }
        }
    }

    /// Position `position` of this scope's row, read from `depth` frames inward.
    fn column(
        &self,
        depth: usize,
        position: usize,
        qualifier: Option<&str>,
        column: &str,
    ) -> Result<RawExpr> {
        let index = match &self.grouped {
            None => position,
            Some(group) => match group.get(position) {
                Some(Some(key)) => *key,
                _ => {
                    // PostgreSQL: "subquery uses ungrouped column ... from outer query"
                    // (`check_ungrouped_columns_walker`).
                    return fail(format!(
                        "subquery uses ungrouped column {} from outer query",
                        shown(qualifier, column)
                    ));
                }
            },
        };
        Ok(RawExpr::Col { depth, index })
    }

    /// The total number of columns in scope.
    pub(crate) fn len(&self) -> usize {
        self.rels.iter().map(|r| r.columns.len()).sum()
    }

    /// The columns of `*`: every column in order.
    pub(crate) fn all(&self) -> Expanded<'_> {
        self.positioned()
            .flat_map(|(start, rel)| rel.columns_from(start))
            .collect()
    }

    /// The columns of `qualifier.*`.
    pub(crate) fn qualified_all(&self, qualifier: &str) -> Result<Expanded<'_>> {
        match self
            .positioned()
            .find(|(_, rel)| rel.qualifier.as_deref() == Some(qualifier))
        {
            Some((start, rel)) => Ok(rel.columns_from(start).collect()),
            None => fail(format!("unknown table {qualifier}")),
        }
    }
}

fn shown(qualifier: Option<&str>, column: &str) -> String {
    match qualifier {
        Some(q) => format!("{q}.{column}"),
        None => column.to_owned(),
    }
}

/// Why a name matched no column of a scope, or several.
fn not_found(qualifier: Option<&str>, column: &str, lookup: &Lookup) -> Reject {
    let shown = shown(qualifier, column);
    Reject::Fail(match lookup.found.as_slice() {
        [] if qualifier.is_some() && !lookup.qualifier_seen => format!("unknown table in {shown}"),
        [] => format!("unknown column {shown}"),
        _ => format!("ambiguous column {shown}"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend::Reject;

    fn names(names: &[&str]) -> Vec<Option<Name>> {
        names.iter().map(|n| Some((*n).to_owned())).collect()
    }

    fn scope() -> Scope {
        Scope::single(Some("t1".into()), names(&["a", "b"]))
            .concat(Scope::single(Some("x".into()), names(&["b", "c"])))
            .and_then(|s| s.concat(Scope::single(None, vec![None, Some("d".into())])))
            .unwrap()
    }

    #[test]
    fn resolves_unqualified_and_qualified_names() {
        let s = scope();
        assert_eq!(s.resolve(None, "a"), Ok(0));
        assert_eq!(s.resolve(None, "c"), Ok(3));
        assert_eq!(s.resolve(None, "d"), Ok(5));
        assert_eq!(s.resolve(Some("t1"), "b"), Ok(1));
        assert_eq!(s.resolve(Some("x"), "b"), Ok(2));
    }

    #[test]
    fn reports_unknown_and_ambiguous_names() {
        let s = scope();
        assert_eq!(
            s.resolve(None, "b"),
            Err(Reject::Fail("ambiguous column b".into()))
        );
        assert_eq!(
            s.resolve(None, "z"),
            Err(Reject::Fail("unknown column z".into()))
        );
        assert_eq!(
            s.resolve(Some("t2"), "a"),
            Err(Reject::Fail("unknown table in t2.a".into()))
        );
        assert_eq!(
            s.resolve(Some("x"), "a"),
            Err(Reject::Fail("unknown column x.a".into()))
        );
    }

    #[test]
    fn a_name_given_to_two_relations_is_refused() {
        let named = |q: &str| Scope::single(Some(q.into()), names(&["a"]));
        assert_eq!(
            named("t").concat(named("t")).map(|_| ()),
            Err(Reject::Fail("table name t specified more than once".into()))
        );
        assert_eq!(
            scope().concat(named("x")).map(|_| ()),
            Err(Reject::Fail("table name x specified more than once".into())),
            "with any relation already in scope"
        );
        let unnamed = || Scope::single(None, names(&["a"]));
        assert!(
            unnamed().concat(unnamed()).is_ok(),
            "unnamed relations never conflict"
        );
    }

    #[test]
    fn expands_stars() {
        let s = scope();
        assert_eq!(
            s.all().iter().map(|(i, _)| *i).collect::<Vec<_>>(),
            vec![0, 1, 2, 3, 4, 5]
        );
        let (b, c) = ("b".to_owned(), "c".to_owned());
        assert_eq!(s.qualified_all("x"), Ok(vec![(2, Some(&b)), (3, Some(&c))]));
    }
}
