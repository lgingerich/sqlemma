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

/// The relations in scope, in `FROM` order; their columns are concatenated left to right.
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

    /// The scope of a join: `self`'s columns, then `right`'s.
    pub(crate) fn concat(mut self, right: Scope) -> Scope {
        self.rels.extend(right.rels);
        self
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
        let mut qualifier_seen = 0;
        for (start, rel) in self.positioned() {
            if let Some(q) = qualifier {
                if rel.qualifier.as_deref() != Some(q) {
                    continue;
                }
                qualifier_seen += 1;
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
        if qualifier.is_some() && qualifier_seen > 1 {
            return fail(format!("ambiguous table in {}", shown()));
        }
        match found.as_slice() {
            [position] => Ok(*position),
            [] if qualifier.is_some() && qualifier_seen == 0 => {
                fail(format!("unknown table in {}", shown()))
            }
            [] => fail(format!("unknown column {}", shown())),
            _ => fail(format!("ambiguous column {}", shown())),
        }
    }

    /// The columns of `*`: every column in order.
    pub(crate) fn all(&self) -> Expanded<'_> {
        self.positioned()
            .flat_map(|(start, rel)| rel.columns_from(start))
            .collect()
    }

    /// The columns of `qualifier.*`.
    pub(crate) fn qualified_all(&self, qualifier: &str) -> Result<Expanded<'_>> {
        let mut matching = self
            .positioned()
            .filter(|(_, rel)| rel.qualifier.as_deref() == Some(qualifier));
        match (matching.next(), matching.next()) {
            (Some((start, rel)), None) => Ok(rel.columns_from(start).collect()),
            (None, _) => fail(format!("unknown table {qualifier}")),
            (Some(_), Some(_)) => fail(format!("ambiguous table {qualifier}")),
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
            .concat(Scope::single(None, vec![None, Some("d".into())]))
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
        let twice = Scope::single(Some("t".into()), names(&["a"]))
            .concat(Scope::single(Some("t".into()), names(&["a"])));
        assert_eq!(
            twice.resolve(Some("t"), "a"),
            Err(Reject::Fail("ambiguous table in t.a".into()))
        );
        assert!(twice.qualified_all("t").is_err());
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
