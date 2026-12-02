//! Name resolution: the relations a `FROM` clause brings into scope and the positions of their
//! columns in the concatenated row.

use super::{Name, Result, fail};

/// One relation in a `FROM` clause.
#[derive(Clone, Debug)]
struct Rel {
    /// The name that qualifies its columns: the alias, else the table name. A derived table
    /// without an alias has none.
    qualifier: Option<Name>,
    /// Its column names; `None` for an unnamed derived column, which cannot be referenced.
    columns: Vec<Option<Name>>,
}

/// The relations in scope, in `FROM` order; their columns are concatenated left to right. No
/// two of them have the same qualifier ([`Scope::concat`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    rels: Vec<Rel>,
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
    /// A scope holding one relation.
    pub(crate) fn single(qualifier: Option<Name>, columns: Vec<Option<Name>>) -> Scope {
        Scope {
            rels: vec![Rel { qualifier, columns }],
        }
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

    /// The position of column `column`, qualified by `qualifier` if given.
    pub(crate) fn resolve(&self, qualifier: Option<&str>, column: &str) -> Result<usize> {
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
        let shown = || match qualifier {
            Some(q) => format!("{q}.{column}"),
            None => column.to_owned(),
        };
        match found.as_slice() {
            [position] => Ok(*position),
            [] if qualifier.is_some() && !qualifier_seen => {
                fail(format!("unknown table in {}", shown()))
            }
            [] => fail(format!("unknown column {}", shown())),
            _ => fail(format!("ambiguous column {}", shown())),
        }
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
