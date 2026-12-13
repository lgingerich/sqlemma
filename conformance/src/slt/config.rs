//! Configuration and file selection for `sqllogictest` runs (`SPEC.md` §9.3):
//! - `baseline.toml`: per-file conformance floors and ceilings.
//! - `exclusions.toml`: records excluded from the run by hand, each with a reason.
//! - File selection: paths relative to the suite root (`/`-separated, no `.` components),
//!   file lists (`smoke.txt`, `falsify.txt`), and whole-corpus discovery.

use std::collections::{BTreeMap, HashMap};
use std::path::{Component, Path};

use serde::{Deserialize, Serialize};
use thiserror::Error;

use super::report::{FileResult, FileRun};
use crate::util::{TomlFileError, read_toml};

// ---------------------------------------------------------------------------
// Baseline (`baseline.toml`)
// ---------------------------------------------------------------------------

#[derive(Debug, Error)]
pub enum BaselineError {
    #[error(transparent)]
    File(#[from] TomlFileError),
    #[error("refusing to lower the baseline:\n{}", .0.join("\n"))]
    Lowered(Vec<String>),
}

const BASELINE_HEADER: &str = "\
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
        std::fs::write(path, format!("{BASELINE_HEADER}\n{body}"))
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

// ---------------------------------------------------------------------------
// Exclusions (`exclusions.toml`)
// ---------------------------------------------------------------------------

/// Excluded records: file, then record line, to reason.
/// An entry must name a record header of its file; `super::file::run_statements` reports
/// one that does not as an error of the file.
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
pub fn load_exclusions(path: &Path) -> Result<Exclusions, ExclusionsError> {
    collect_exclusions(read_toml(path)?, path)
}

/// The exclusions of the parsed file `path`; an entry whose reason is blank is refused.
fn collect_exclusions(parsed: ExclusionsFile, path: &Path) -> Result<Exclusions, ExclusionsError> {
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

// ---------------------------------------------------------------------------
// File selection
// ---------------------------------------------------------------------------

#[derive(Debug, Error)]
pub enum SelectionError {
    #[error("{0}: test files are named relative to the suite root, without `..`")]
    NotRelative(String),
    #[error("cannot read {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
}

fn io_error(path: &Path) -> impl FnOnce(std::io::Error) -> SelectionError {
    let path = path.display().to_string();
    move |source| SelectionError::Io { path, source }
}

/// A test file path as the baseline keys it: relative to the suite root, `/`-separated, without
/// `.` components. A path that could leave the suite root is refused.
pub fn normalize(file: &str) -> Result<String, SelectionError> {
    let mut parts = Vec::new();
    for component in Path::new(file).components() {
        match component {
            Component::Normal(part) => parts.push(part.to_string_lossy().into_owned()),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(SelectionError::NotRelative(file.to_owned()));
            }
        }
    }
    Ok(parts.join("/"))
}

/// The files of a list in `smoke.txt`'s format: one path per line; blank lines and `#` comments
/// are skipped.
pub fn list(text: &str) -> Result<Vec<String>, SelectionError> {
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(normalize)
        .collect()
}

/// A file list in `smoke.txt` / `falsify.txt` format, read from `path`.
pub fn list_file(path: &Path) -> Result<Vec<String>, SelectionError> {
    list(&std::fs::read_to_string(path).map_err(io_error(path))?)
}

/// Every `*.test` file under the `test` directory of the suite root `suite`, sorted.
pub fn corpus_files(suite: &Path) -> Result<Vec<String>, SelectionError> {
    let mut files = Vec::new();
    let mut dirs = vec![suite.join("test")];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).map_err(io_error(&dir))? {
            let path = entry.map_err(io_error(&dir))?.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "test") {
                let relative = path
                    .strip_prefix(suite)
                    .map_err(|_| SelectionError::NotRelative(path.display().to_string()))?;
                files.push(normalize(&relative.to_string_lossy())?);
            }
        }
    }
    files.sort();
    Ok(files)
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
        let text = format!("{BASELINE_HEADER}\n{}", toml::to_string(&base).unwrap());
        assert_eq!(toml::from_str::<Baseline>(&text).unwrap(), base);
        assert_eq!(
            toml::from_str::<Baseline>(BASELINE_HEADER).unwrap(),
            Baseline::default()
        );
    }

    fn exclusions(toml: &str) -> Result<Exclusions, ExclusionsError> {
        collect_exclusions(toml::from_str(toml).unwrap(), Path::new("x.toml"))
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

    #[test]
    fn paths_are_normalized_and_may_not_leave_the_suite_root() {
        assert_eq!(
            normalize("./test//select1.test").unwrap(),
            "test/select1.test"
        );
        for path in ["../x.test", "test/../../x.test", "/abs/x.test"] {
            assert!(
                matches!(normalize(path), Err(SelectionError::NotRelative(p)) if p == path),
                "{path}"
            );
        }
    }

    #[test]
    fn a_list_skips_blank_lines_and_comments() {
        let text = "# a comment\n\n  test/a.test  \n./test/b.test\n# test/c.test\n";
        assert_eq!(list(text).unwrap(), ["test/a.test", "test/b.test"]);
        assert!(list("../escape.test\n").is_err());
    }

    #[test]
    fn the_corpus_is_every_test_file_under_test_sorted() {
        let suite = std::env::temp_dir().join(format!(
            "sqlemma-conformance-selection-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&suite);
        std::fs::create_dir_all(suite.join("test/sub")).unwrap();
        for file in [
            "test/b.test",
            "test/sub/a.test",
            "test/notes.txt",
            "other.test",
        ] {
            std::fs::write(suite.join(file), "").unwrap();
        }
        let files = corpus_files(&suite);
        std::fs::remove_dir_all(&suite).unwrap();
        assert_eq!(files.unwrap(), ["test/b.test", "test/sub/a.test"]);
        assert!(matches!(
            corpus_files(Path::new("/nonexistent/suite")),
            Err(SelectionError::Io { .. })
        ));
    }
}
