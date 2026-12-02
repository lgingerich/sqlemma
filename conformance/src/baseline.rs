//! `baseline.toml`: per-file conformance floors and ceilings (`SPEC.md` §9.3).
//! Keys are paths relative to the suite root, with `/` separators and no `.` components.

use std::collections::BTreeMap;
use std::path::Path;

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::result::{FileResult, FileRun};
use crate::util::{TomlFileError, read_toml};

#[derive(Debug, Error)]
pub enum BaselineError {
    #[error(transparent)]
    File(#[from] TomlFileError),
    #[error("refusing to lower the baseline:\n{}", .0.join("\n"))]
    Lowered(Vec<String>),
}

const HEADER: &str = "\
# Per-file conformance baseline, keyed by path relative to the suite root (testdata/sqllogictest).
# `cargo run --release -- check` fails if a file passes fewer records, hits more resource limits,
# or grows any `unsupported` reason count. `--update-baseline` updates counts and never regresses
# (pass `--allow-reason-shift` when a change reclassifies unsupported records between reasons
# without increasing the file's total unsupported count). See SPEC.md §9.3.
";

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde `skip_serializing_if` requires `&T`"
)]
fn is_zero(n: &u64) -> bool {
    *n == 0
}

/// The baselined counts of one test file: a floor on `pass`, and ceilings on `resource_limit`
/// and each `unsupported` reason.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileBaseline {
    #[serde(default)]
    pub pass: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub resource_limit: u64,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub unsupported: BTreeMap<String, u64>,
}

impl FileBaseline {
    /// The baseline entry recorded from a file's run result.
    pub fn of(result: &FileResult) -> FileBaseline {
        FileBaseline {
            pass: result.pass,
            resource_limit: result.resource_limit,
            unsupported: result
                .unsupported
                .iter()
                .filter(|(_, count)| **count > 0)
                .map(|(reason, count)| (reason.clone(), *count))
                .collect(),
        }
    }

    /// Whether every count is zero, so no baseline entry is needed.
    fn is_empty(&self) -> bool {
        self.pass == 0 && self.resource_limit == 0 && self.unsupported.is_empty()
    }
}

/// Per-file floors and ceilings below/above which a `check` run fails.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Baseline {
    #[serde(default)]
    pub files: BTreeMap<String, FileBaseline>,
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

    /// Why `runs` regress against the baseline: for each baselined file, a lower `pass` count, a
    /// higher `resource_limit` count, or a higher `unsupported` count for any reason (or, when
    /// `allow_reason_shift` is set, a higher total `unsupported` count); and when `complete` is
    /// set, each baselined file not present in `runs`.
    pub fn regressions_with<F>(
        &self,
        runs: &[FileRun<F>],
        complete: bool,
        allow_reason_shift: bool,
    ) -> Vec<String> {
        let mut out = Vec::new();
        for FileRun { file, result, .. } in runs {
            let Some(base) = self.files.get(file) else {
                continue;
            };
            if result.pass < base.pass {
                out.push(format!(
                    "{file}: {} pass, baseline {}",
                    result.pass, base.pass
                ));
            }
            if result.resource_limit > base.resource_limit {
                out.push(format!(
                    "{file}: {} resource_limit, baseline {}",
                    result.resource_limit, base.resource_limit
                ));
            }
            if allow_reason_shift {
                let got: u64 = result.unsupported.values().sum();
                let ceiling: u64 = base.unsupported.values().sum();
                if got > ceiling {
                    out.push(format!(
                        "{file}: {got} unsupported total, baseline {ceiling}"
                    ));
                }
            } else {
                for (reason, &count) in &result.unsupported {
                    let ceiling = base.unsupported.get(reason).copied().unwrap_or(0);
                    if count > ceiling {
                        out.push(format!(
                            "{file}: {count} unsupported ({reason}), baseline {ceiling}"
                        ));
                    }
                }
            }
        }
        if complete {
            out.extend(
                self.files
                    .keys()
                    .filter(|file| !runs.iter().any(|r| r.file == **file))
                    .map(|file| format!("{file}: in the baseline, not in the run")),
            );
        }
        out
    }

    /// Regressions without allowing `unsupported` counts to shift between reasons.
    pub fn regressions<F>(&self, runs: &[FileRun<F>], complete: bool) -> Vec<String> {
        self.regressions_with(runs, complete, false)
    }

    /// The baseline updated to `runs`. Refuses if any file regresses.
    pub fn raised<F>(
        &self,
        runs: &[FileRun<F>],
        complete: bool,
        allow_reason_shift: bool,
    ) -> Result<Baseline, BaselineError> {
        let regressions = self.regressions_with(runs, complete, allow_reason_shift);
        if !regressions.is_empty() {
            return Err(BaselineError::Lowered(regressions));
        }
        let mut raised = self.clone();
        for FileRun { file, result, .. } in runs {
            let entry = FileBaseline::of(result);
            if entry.is_empty() {
                raised.files.remove(file);
            } else {
                raised.files.insert(file.clone(), entry);
            }
        }
        Ok(raised)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file_run(
        file: &str,
        pass: u64,
        resource_limit: u64,
        unsupported: &[(&str, u64)],
    ) -> FileRun<()> {
        FileRun {
            file: file.into(),
            result: FileResult {
                pass,
                resource_limit,
                unsupported: unsupported
                    .iter()
                    .map(|(k, v)| ((*k).to_owned(), *v))
                    .collect(),
                ..FileResult::default()
            },
            found: (),
        }
    }

    fn entry(pass: u64, resource_limit: u64, unsupported: &[(&str, u64)]) -> FileBaseline {
        FileBaseline {
            pass,
            resource_limit,
            unsupported: unsupported
                .iter()
                .map(|(k, v)| ((*k).to_owned(), *v))
                .collect(),
        }
    }

    #[test]
    fn baseline_ratchet_raises_and_refuses_pass_or_resource_limit_regression() {
        let base = Baseline {
            files: BTreeMap::from([
                ("a.test".to_owned(), entry(5, 1, &[("aggregate", 3)])),
                ("b.test".to_owned(), entry(2, 0, &[])),
            ]),
        };
        let up = vec![
            file_run("a.test", 7, 1, &[("aggregate", 1)]),
            file_run("c.test", 1, 0, &[("group by", 2)]),
        ];
        assert_eq!(base.regressions(&up, false), Vec::<String>::new());
        let raised = base.raised(&up, false, false).unwrap();
        assert_eq!(
            raised.files,
            BTreeMap::from([
                ("a.test".to_owned(), entry(7, 1, &[("aggregate", 1)])),
                ("b.test".to_owned(), entry(2, 0, &[])),
                ("c.test".to_owned(), entry(1, 0, &[("group by", 2)])),
            ])
        );

        let down_pass = vec![file_run("a.test", 4, 1, &[("aggregate", 3)])];
        assert_eq!(
            base.regressions(&down_pass, false),
            vec!["a.test: 4 pass, baseline 5"]
        );
        assert!(matches!(
            base.raised(&down_pass, false, false),
            Err(BaselineError::Lowered(_))
        ));

        let up_limit = vec![file_run("a.test", 5, 2, &[("aggregate", 2)])];
        assert_eq!(
            base.regressions(&up_limit, false),
            vec!["a.test: 2 resource_limit, baseline 1"]
        );
    }

    #[test]
    fn per_reason_unsupported_catches_hidden_regression_and_allow_reason_shift_handles_reclassification()
     {
        let base = Baseline {
            files: BTreeMap::from([(
                "a.test".to_owned(),
                entry(10, 0, &[("aggregate", 5), ("group by", 2)]),
            )]),
        };
        // One record moved from `aggregate` to `pass`, while another regressed from `pass` to a
        // new `unsupported` reason (`join left`): total pass is unchanged, but the new reason
        // exceeds its ceiling of 0.
        let hidden = vec![file_run(
            "a.test",
            10,
            0,
            &[("aggregate", 4), ("group by", 2), ("join left", 1)],
        )];
        assert_eq!(
            base.regressions(&hidden, false),
            vec!["a.test: 1 unsupported (join left), baseline 0"]
        );
        // With `allow_reason_shift`, moving counts between reasons without raising the file's
        // total unsupported count is allowed, while raising the total is still refused.
        assert_eq!(
            base.regressions_with(&hidden, false, true),
            Vec::<String>::new()
        );
        let shifted = base.raised(&hidden, false, true).unwrap();
        assert_eq!(
            shifted.files["a.test"].unsupported.get("join left"),
            Some(&1)
        );
        let grew_total = vec![file_run(
            "a.test",
            10,
            0,
            &[("aggregate", 5), ("group by", 2), ("join left", 1)],
        )];
        assert_eq!(
            base.regressions_with(&grew_total, false, true),
            vec!["a.test: 8 unsupported total, baseline 7"]
        );
    }

    #[test]
    fn a_complete_run_must_run_every_baselined_file() {
        let base = Baseline {
            files: BTreeMap::from([
                ("a.test".to_owned(), entry(1, 0, &[])),
                ("b.test".to_owned(), entry(1, 0, &[])),
            ]),
        };
        let run = vec![file_run("a.test", 1, 0, &[])];
        assert_eq!(base.regressions(&run, false), Vec::<String>::new());
        assert_eq!(
            base.regressions(&run, true),
            vec!["b.test: in the baseline, not in the run"]
        );
    }

    #[test]
    fn baseline_round_trips_through_toml() {
        let base = Baseline {
            files: BTreeMap::from([(
                "test/select1.test".to_owned(),
                entry(3, 1, &[("aggregate", 2)]),
            )]),
        };
        let text = format!("{HEADER}\n{}", toml::to_string(&base).unwrap());
        assert_eq!(toml::from_str::<Baseline>(&text).unwrap(), base);
        assert_eq!(
            toml::from_str::<Baseline>(HEADER).unwrap(),
            Baseline::default()
        );
    }
}
