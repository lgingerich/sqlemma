//! `baseline.toml`: the pass count per test file below which a run fails (`SPEC.md` §9.3).
//! Keys are paths relative to the suite root, with `/` separators and no `.` components.

use std::collections::BTreeMap;
use std::path::Path;

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::result::FileRun;
use crate::util::{TomlFileError, read_toml};

#[derive(Debug, Error)]
pub enum BaselineError {
    #[error(transparent)]
    File(#[from] TomlFileError),
    #[error("refusing to lower the baseline:\n{}", .0.join("\n"))]
    Lowered(Vec<String>),
}

const HEADER: &str = "\
# Pass count per test file of the conformance corpus, keyed by path relative to the suite root
# (testdata/sqllogictest). `cargo run --release -- check` fails if a file passes fewer records.
# `--update-baseline` raises counts and never lowers one. See SPEC.md §9.3.
";

/// The pass count per test file below which a run fails.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Baseline {
    #[serde(default)]
    pub pass: BTreeMap<String, u64>,
}

impl Baseline {
    pub fn load(path: &Path) -> Result<Baseline, BaselineError> {
        Ok(read_toml(path)?)
    }

    pub fn save(&self, path: &Path) -> Result<(), BaselineError> {
        let shown = || path.display().to_string();
        let body = toml::to_string(self).map_err(|source| TomlFileError::Serialize {
            path: shown(),
            source,
        })?;
        std::fs::write(path, format!("{HEADER}\n{body}"))
            .map_err(|source| TomlFileError::Io {
                path: shown(),
                source,
            })
            .map_err(BaselineError::from)
    }

    /// Why `runs` fall short of the baseline: each file that passes fewer records than its count
    /// and, when the run is `complete` (the whole corpus), each baselined file it did not run.
    pub fn regressions<F>(&self, runs: &[FileRun<F>], complete: bool) -> Vec<String> {
        let mut out: Vec<String> = runs
            .iter()
            .filter_map(|FileRun { file, result, .. }| {
                let floor = self.pass.get(file).copied().unwrap_or(0);
                (result.pass < floor)
                    .then(|| format!("{file}: {} pass, baseline {floor}", result.pass))
            })
            .collect();
        if complete {
            out.extend(
                self.pass
                    .keys()
                    .filter(|file| !runs.iter().any(|r| r.file == **file))
                    .map(|file| format!("{file}: in the baseline, not in the run")),
            );
        }
        out
    }

    /// The baseline raised to `runs`. Refuses if any file would go down.
    pub fn raised<F>(
        &self,
        runs: &[FileRun<F>],
        complete: bool,
    ) -> Result<Baseline, BaselineError> {
        let regressions = self.regressions(runs, complete);
        if !regressions.is_empty() {
            return Err(BaselineError::Lowered(regressions));
        }
        let mut raised = self.clone();
        for FileRun { file, result, .. } in runs {
            if result.pass > 0 {
                raised.pass.insert(file.clone(), result.pass);
            }
        }
        Ok(raised)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::result::FileResult;

    fn result(file: &str, pass: u64) -> FileRun<()> {
        FileRun {
            file: file.into(),
            result: FileResult {
                pass,
                ..FileResult::default()
            },
            found: (),
        }
    }

    #[test]
    fn baseline_ratchet_raises_and_refuses_to_lower() {
        let base = Baseline {
            pass: BTreeMap::from([("a.test".to_owned(), 5), ("b.test".to_owned(), 2)]),
        };
        let up = vec![result("a.test", 7), result("c.test", 1)];
        assert_eq!(base.regressions(&up, false), Vec::<String>::new());
        let raised = base.raised(&up, false).unwrap();
        assert_eq!(
            raised.pass,
            BTreeMap::from([
                ("a.test".to_owned(), 7),
                ("b.test".to_owned(), 2),
                ("c.test".to_owned(), 1)
            ])
        );
        let down = vec![result("a.test", 4)];
        assert_eq!(
            base.regressions(&down, false),
            vec!["a.test: 4 pass, baseline 5"]
        );
        assert!(matches!(
            base.raised(&down, false),
            Err(BaselineError::Lowered(_))
        ));
    }

    #[test]
    fn a_complete_run_must_run_every_baselined_file() {
        let base = Baseline {
            pass: BTreeMap::from([("a.test".to_owned(), 1), ("b.test".to_owned(), 1)]),
        };
        let run = vec![result("a.test", 1)];
        assert_eq!(base.regressions(&run, false), Vec::<String>::new());
        assert_eq!(
            base.regressions(&run, true),
            vec!["b.test: in the baseline, not in the run"]
        );
    }

    #[test]
    fn baseline_round_trips_through_toml() {
        let base = Baseline {
            pass: BTreeMap::from([("test/select1.test".to_owned(), 3)]),
        };
        let text = format!("{HEADER}\n{}", toml::to_string(&base).unwrap());
        assert_eq!(toml::from_str::<Baseline>(&text).unwrap(), base);
        assert_eq!(
            toml::from_str::<Baseline>(HEADER).unwrap(),
            Baseline::default()
        );
    }
}
