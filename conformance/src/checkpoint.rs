//! The results file of `falsify --results` (`SPEC.md` §9.4): what a falsification run found in
//! each file, kept as the run goes, so that a stopped run loses only the queries that were
//! running and a later run continues where it stopped.
//!
//! **Format.** JSON lines. The first line is the header, `{"sqlemmaFalsifyResults": F}`, where
//! `F` is the [`Fingerprint`] of everything that decides the results. Each other line is one
//! file's state, `{"file", "progress", "result", "found"}`: its statuses and findings over the
//! query jobs `progress` counts (`crate::schedule::Progressed`), complete once every job is
//! counted. A file may have several lines; the last one holds, and must count at least the jobs
//! of the one before it. Opening a results file rewrites it with one line per file.
//!
//! **Crash safety.** Each line is written whole with one `write`, then synced, so a run killed
//! at any moment leaves at most a truncated last line, which is reported and dropped; any other
//! line that does not decode is an error, never skipped. The rewrite on opening goes to a
//! temporary file that is synced and then renamed over the results file.
//!
//! **Staleness.** A results file whose fingerprint differs from the run's is refused with every
//! difference named, never reused and never overwritten: delete it, or name another file.

use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use md5::{Digest, Md5};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::result::FileResult;
use crate::schedule::{FileState, Partial, Progressed};

/// The version of the results file's format.
pub const FORMAT: u64 = 1;

/// Everything that decides what a falsification run finds, as a results file records it. Two
/// runs with equal fingerprints give the same result for every file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Fingerprint {
    /// [`FORMAT`].
    pub format: u64,
    /// The wire protocol (`crate::protocol::PROTOCOL_VERSION`).
    pub protocol: u64,
    /// The MD5 of the `sqlemma-run` binary: the semantics, the rules and the registry.
    pub runner: String,
    /// The MD5 of the harness binary: the suite reader and the front end.
    pub harness: String,
    /// The MD5 of the registry's probe names, in order, and how many there are.
    pub registry: String,
    pub registry_size: usize,
    /// The probes `--probes` selected, or `None` for every probe.
    pub probes: Option<Vec<String>>,
    /// `--falsify-rows`, `--max-rows` and `--timeout`.
    pub falsify_rows: u64,
    pub max_rows: Option<u64>,
    pub timeout: u64,
    /// The MD5 of `exclusions.toml`.
    pub exclusions: String,
    /// The MD5 of the selected files' names, in order, and how many there are.
    pub selection: String,
    pub files: usize,
}

impl Fingerprint {
    /// Every field that differs from `other`'s, as `name: recorded …, this run …`.
    fn differences(&self, now: &Fingerprint) -> Vec<String> {
        let (Ok(serde_json::Value::Object(a)), Ok(serde_json::Value::Object(b))) =
            (serde_json::to_value(self), serde_json::to_value(now))
        else {
            return vec!["the fingerprints do not serialize".to_owned()];
        };
        a.iter()
            .filter_map(|(key, value)| {
                let other = b.get(key).unwrap_or(&serde_json::Value::Null);
                (value != other).then(|| format!("{key}: recorded {value}, this run {other}"))
            })
            .collect()
    }
}

/// The MD5 of some bytes, in lower-case hex.
pub fn md5_hex(bytes: &[u8]) -> String {
    format!("{:x}", Md5::digest(bytes))
}

/// The MD5 of a list of names, each followed by a newline.
pub fn md5_of_names(names: &[String]) -> String {
    let mut md5 = Md5::new();
    for name in names {
        md5.update(name.as_bytes());
        md5.update(b"\n");
    }
    format!("{:x}", md5.finalize())
}

#[derive(Debug, Error)]
pub enum CheckpointError {
    #[error("cannot access the results file {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
    #[error(
        "the results file {path} was written by another configuration, so its results cannot be \
         combined with this run's; delete it or pass another --results path. Differences:\n  {}",
        .differences.join("\n  ")
    )]
    Mismatch {
        path: String,
        differences: Vec<String>,
    },
    #[error("the results file {path} is not a falsify results file: line 1: {reason}")]
    NotResults { path: String, reason: String },
    #[error("the results file {path} is corrupt at line {line}: {reason}")]
    Corrupt {
        path: String,
        line: usize,
        reason: String,
    },
}

/// The header line.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Header {
    sqlemma_falsify_results: Fingerprint,
}

/// A file's line, as written.
#[derive(Serialize)]
struct LineOut<'r, F> {
    file: &'r str,
    progress: &'r Progressed,
    result: &'r FileResult,
    found: &'r F,
}

/// A file's line, as read.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LineIn<F> {
    file: String,
    progress: Progressed,
    result: FileResult,
    found: F,
}

/// An open results file: what it held when opened, and the file to append to.
pub struct Results<F> {
    path: PathBuf,
    out: Mutex<File>,
    /// The last state recorded of each file when the file was opened.
    pub recorded: BTreeMap<String, Partial<F>>,
    /// What opening it found worth saying, such as a dropped truncated line.
    pub notes: Vec<String>,
}

impl<F: Serialize + DeserializeOwned + Clone + PartialEq> Results<F> {
    /// Opens the results file `path` for a run of fingerprint `now`, creating it if it does not
    /// exist (or is empty), and reads what it holds. A file of another fingerprint is refused.
    pub fn open(path: &Path, now: &Fingerprint) -> Result<Results<F>, CheckpointError> {
        let shown = || path.display().to_string();
        let io = |source| CheckpointError::Io {
            path: shown(),
            source,
        };
        let text = match std::fs::read(path) {
            Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(io(e)),
        };
        let mut notes = Vec::new();
        let mut lines: Vec<&str> = text.split('\n').collect();
        // The text after the last newline is a line cut short by a killed run (or nothing).
        if let Some(tail) = lines.pop()
            && !tail.is_empty()
        {
            notes.push(format!(
                "{}: dropped a truncated last line of {} bytes (a run was stopped while \
                 writing it); its file is run again from its last complete line",
                shown(),
                tail.len()
            ));
        }
        let mut recorded: BTreeMap<String, Partial<F>> = BTreeMap::new();
        if let Some(first) = lines.first() {
            let header: Header =
                serde_json::from_str(first).map_err(|e| CheckpointError::NotResults {
                    path: shown(),
                    reason: e.to_string(),
                })?;
            let differences = header.sqlemma_falsify_results.differences(now);
            if !differences.is_empty() {
                return Err(CheckpointError::Mismatch {
                    path: shown(),
                    differences,
                });
            }
        }
        for (at, line) in lines.iter().enumerate().skip(1) {
            let corrupt = |reason: String| CheckpointError::Corrupt {
                path: shown(),
                line: at + 1,
                reason,
            };
            let LineIn {
                file,
                progress,
                result,
                found,
            } = serde_json::from_str::<LineIn<F>>(line).map_err(|e| corrupt(e.to_string()))?;
            let partial = Partial {
                result,
                found,
                progress,
            };
            if let Some(before) = recorded.get(&file) {
                if before.progress.complete() && *before != partial {
                    return Err(corrupt(format!(
                        "{file} is recorded complete twice, with different results"
                    )));
                }
                if partial.progress.counted() < before.progress.counted() {
                    return Err(corrupt(format!(
                        "{file} counts {} jobs, fewer than the {} of its line before",
                        partial.progress.counted(),
                        before.progress.counted()
                    )));
                }
            }
            recorded.insert(file, partial);
        }
        Self::rewrite(path, now, &recorded).map_err(io)?;
        let out = OpenOptions::new().append(true).open(path).map_err(io)?;
        Ok(Results {
            path: path.to_owned(),
            out: Mutex::new(out),
            recorded,
            notes,
        })
    }

    /// Writes the header and one line per file to a temporary file, syncs it and renames it
    /// over `path`, so the file is at all times either the old one or the new one.
    fn rewrite(
        path: &Path,
        now: &Fingerprint,
        recorded: &BTreeMap<String, Partial<F>>,
    ) -> std::io::Result<()> {
        let mut text = Self::header_line(now)?;
        for (file, p) in recorded {
            text.push_str(&Self::line(file, &p.progress, &p.result, &p.found)?);
        }
        if let Some(dir) = path.parent()
            && !dir.as_os_str().is_empty()
        {
            std::fs::create_dir_all(dir)?;
        }
        let mut temporary = path.as_os_str().to_owned();
        temporary.push(".tmp");
        let temporary = PathBuf::from(temporary);
        let mut file = File::create(&temporary)?;
        file.write_all(text.as_bytes())?;
        file.sync_all()?;
        drop(file);
        std::fs::rename(&temporary, path)
    }

    fn header_line(now: &Fingerprint) -> std::io::Result<String> {
        let header = Header {
            sqlemma_falsify_results: now.clone(),
        };
        Ok(serde_json::to_string(&header)? + "\n")
    }

    fn line(
        file: &str,
        progress: &Progressed,
        result: &FileResult,
        found: &F,
    ) -> std::io::Result<String> {
        let line = LineOut {
            file,
            progress,
            result,
            found,
        };
        Ok(serde_json::to_string(&line)? + "\n")
    }

    /// Appends a file's state as one line, written whole and synced.
    pub fn append(&self, state: &FileState<'_, F>) -> Result<(), CheckpointError> {
        let io = |source| CheckpointError::Io {
            path: self.path.display().to_string(),
            source,
        };
        let line =
            Self::line(state.file, &state.progress, state.result, state.found).map_err(io)?;
        let mut out = self
            .out
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        out.write_all(line.as_bytes()).map_err(io)?;
        out.sync_data().map_err(io)
    }

    /// The results file's path.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::falsify::{Falsified, Found};
    use crate::protocol::{Outcome, ProbeTally, Relation, Value, Violation};
    use crate::result::{Excluded, Failure};
    use crate::status::FailKind;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "sqlemma-conformance-checkpoint-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        let _ = std::fs::remove_file(&path);
        path
    }

    fn fingerprint() -> Fingerprint {
        Fingerprint {
            format: FORMAT,
            protocol: 8,
            runner: "r".into(),
            harness: "h".into(),
            registry: "g".into(),
            registry_size: 2,
            probes: None,
            falsify_rows: 100,
            max_rows: None,
            timeout: 20,
            exclusions: "e".into(),
            selection: "s".into(),
            files: 2,
        }
    }

    /// A file's state with a violation, a fail of each kind, an exclusion, an error and a real
    /// value: everything a line carries.
    fn state(counted: usize) -> Partial<Falsified> {
        let result = FileResult {
            pass: 3,
            unsupported: BTreeMap::from([("x".to_owned(), 2)]),
            resource_limit: 1,
            excluded: vec![Excluded {
                line: 4,
                reason: "why".into(),
            }],
            fails: vec![
                Failure {
                    line: 5,
                    sql: "SELECT 1".into(),
                    expected: vec![],
                    actual: vec![],
                    kind: FailKind::Timeout,
                    reason: "timeout".into(),
                },
                Failure {
                    line: 6,
                    sql: "SELECT\n2".into(),
                    expected: vec!["2".into()],
                    actual: vec!["3".into()],
                    kind: FailKind::Other,
                    reason: "wrong".into(),
                },
            ],
            other_engine: 7,
            error: Some("exclusions match no applicable record: lines 9".into()),
        };
        let found = Falsified {
            queries: 2,
            probes: vec![ProbeTally {
                name: "p@lhs".into(),
                relation: Relation::Refines,
                checked: 5,
                skipped: 1,
                violated: 1,
            }],
            violations: vec![Found {
                line: 8,
                sql: "SELECT 'é'".into(),
                violation: Violation {
                    probe: "p@lhs".into(),
                    relation: Relation::Refines,
                    node: 2,
                    original: Outcome::Rows {
                        count: 1,
                        sample: vec![vec![
                            Value::Null,
                            Value::real(-0.0),
                            Value::Text("a".into()),
                        ]],
                    },
                    rewritten: Outcome::Error(()),
                },
            }],
        };
        Partial {
            result,
            found,
            progress: Progressed {
                jobs: 4,
                signature: "sig".into(),
                done: vec![(0, counted)],
                seconds: 1.5,
            },
        }
    }

    fn append(results: &Results<Falsified>, file: &str, p: &Partial<Falsified>) {
        results
            .append(&FileState {
                file,
                result: &p.result,
                found: &p.found,
                progress: p.progress.clone(),
            })
            .unwrap();
    }

    #[test]
    fn what_is_appended_reads_back_unchanged_and_the_last_line_holds() {
        let path = scratch("round-trip.jsonl");
        let results = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        assert!(results.recorded.is_empty());
        append(&results, "a.test", &state(2));
        append(&results, "b.test", &state(4));
        append(&results, "a.test", &state(3));
        drop(results);
        let again = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        assert_eq!(again.notes, Vec::<String>::new());
        assert_eq!(again.recorded.len(), 2);
        assert_eq!(again.recorded["a.test"], state(3));
        assert_eq!(again.recorded["b.test"], state(4));
        // Opening rewrote the file with one line per file.
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count(), 3, "{text}");
    }

    #[test]
    fn a_truncated_last_line_is_reported_and_dropped() {
        let path = scratch("truncated.jsonl");
        let results = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        append(&results, "a.test", &state(4));
        append(&results, "b.test", &state(2));
        drop(results);
        // A run killed while writing b.test's next line leaves part of it.
        let mut text = std::fs::read_to_string(&path).unwrap();
        text.push_str(r#"{"file":"b.test","progress":{"jobs":4,"sig"#);
        std::fs::write(&path, &text).unwrap();
        let again = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        assert_eq!(again.notes.len(), 1, "{:?}", again.notes);
        assert!(
            again.notes[0].contains("dropped a truncated last line of 42 bytes"),
            "{:?}",
            again.notes
        );
        assert_eq!(again.recorded["a.test"], state(4));
        assert_eq!(again.recorded["b.test"], state(2));
        // What follows is appended after a complete line.
        append(&again, "b.test", &state(4));
        drop(again);
        let third = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        assert_eq!(third.notes, Vec::<String>::new());
        assert_eq!(third.recorded["b.test"], state(4));
    }

    #[test]
    fn a_damaged_line_before_the_last_is_an_error_not_skipped() {
        let path = scratch("corrupt.jsonl");
        let results = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        append(&results, "a.test", &state(4));
        drop(results);
        let mut text = std::fs::read_to_string(&path).unwrap();
        text.push_str("{\"file\":\"b.test\"}\n");
        std::fs::write(&path, &text).unwrap();
        let error = Results::<Falsified>::open(&path, &fingerprint())
            .err()
            .unwrap();
        assert!(
            matches!(error, CheckpointError::Corrupt { line: 3, .. }),
            "{error}"
        );
        // A line counting fewer jobs than the one before is refused too.
        let path = scratch("backwards.jsonl");
        let results = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        append(&results, "a.test", &state(3));
        append(&results, "a.test", &state(2));
        drop(results);
        let error = Results::<Falsified>::open(&path, &fingerprint())
            .err()
            .unwrap();
        assert!(error.to_string().contains("fewer than the 3"), "{error}");
    }

    /// Another binary, registry, filter or flag is refused, naming both values; the file is left
    /// as it was.
    #[test]
    fn a_results_file_of_another_fingerprint_is_refused_naming_both() {
        let path = scratch("mismatch.jsonl");
        let results = Results::<Falsified>::open(&path, &fingerprint()).unwrap();
        append(&results, "a.test", &state(4));
        drop(results);
        let before = std::fs::read_to_string(&path).unwrap();
        let filtered = Fingerprint {
            probes: Some(vec!["p".into()]),
            runner: "r2".into(),
            ..fingerprint()
        };
        let error = Results::<Falsified>::open(&path, &filtered).err().unwrap();
        let text = error.to_string();
        assert!(
            text.contains("runner: recorded \"r\", this run \"r2\""),
            "{text}"
        );
        assert!(
            text.contains("probes: recorded null, this run [\"p\"]"),
            "{text}"
        );
        assert!(!text.contains("timeout"), "{text}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        // And the other way round: a filtered run's file is never taken for an unfiltered one.
        let path = scratch("filtered.jsonl");
        drop(Results::<Falsified>::open(&path, &filtered).unwrap());
        let error = Results::<Falsified>::open(&path, &fingerprint())
            .err()
            .unwrap();
        assert!(
            error
                .to_string()
                .contains("probes: recorded [\"p\"], this run null"),
            "{error}"
        );
        std::fs::write(&path, "not json\n").unwrap();
        assert!(matches!(
            Results::<Falsified>::open(&path, &fingerprint()),
            Err(CheckpointError::NotResults { .. })
        ));
    }
}
