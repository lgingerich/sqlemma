//! `exclusions.toml`: records excluded from the run by hand, each with a reason (`SPEC.md`
//! §9.3). An entry must name a record header of its file; `crate::file::run_statements` reports
//! one that does not as an error of the file.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use serde::Deserialize;
use thiserror::Error;

use crate::util::{TomlFileError, read_toml};

/// Excluded records: file, then record line, to reason.
pub type Exclusions = HashMap<String, BTreeMap<u32, String>>;

#[derive(Debug, Error)]
pub enum ExclusionsError {
    #[error(transparent)]
    File(#[from] TomlFileError),
    #[error("{path}: exclusion of {file}:{line} has no reason")]
    NoReason {
        path: String,
        file: String,
        line: u32,
    },
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExclusionsFile {
    #[serde(default)]
    exclusion: Vec<Exclusion>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Exclusion {
    file: String,
    line: u32,
    reason: String,
}

/// Reads `exclusions.toml`. Every entry needs a reason.
pub fn load(path: &Path) -> Result<Exclusions, ExclusionsError> {
    collect(read_toml(path)?, path)
}

/// The exclusions of the parsed file `path`; an entry whose reason is blank is refused.
fn collect(parsed: ExclusionsFile, path: &Path) -> Result<Exclusions, ExclusionsError> {
    let mut out = Exclusions::new();
    for Exclusion { file, line, reason } in parsed.exclusion {
        if reason.trim().is_empty() {
            return Err(ExclusionsError::NoReason {
                path: path.display().to_string(),
                file,
                line,
            });
        }
        out.entry(file).or_default().insert(line, reason);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exclusions(toml: &str) -> Result<Exclusions, ExclusionsError> {
        collect(toml::from_str(toml).unwrap(), Path::new("x.toml"))
    }

    #[test]
    fn an_exclusion_with_a_blank_reason_is_refused() {
        let entry = |reason: &str| {
            format!("[[exclusion]]\nfile = \"a.test\"\nline = 3\nreason = \"{reason}\"\n")
        };
        let loaded = exclusions(&entry("why")).unwrap();
        assert_eq!(
            loaded.get("a.test"),
            Some(&BTreeMap::from([(3, "why".to_owned())]))
        );
        let refused = exclusions(&entry("  ")).unwrap_err();
        assert!(
            matches!(&refused, ExclusionsError::NoReason { file, line: 3, .. } if file == "a.test"),
            "{refused}"
        );
        assert_eq!(
            refused.to_string(),
            "x.toml: exclusion of a.test:3 has no reason"
        );
    }

    #[test]
    fn an_exclusion_without_a_reason_does_not_parse() {
        assert!(
            toml::from_str::<ExclusionsFile>("[[exclusion]]\nfile = \"a.test\"\nline = 3\n")
                .is_err()
        );
    }
}
