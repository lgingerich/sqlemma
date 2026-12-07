//! Which test files a run reads: the files named on the command line, the smoke set
//! (`smoke.txt`), or the whole corpus (`SPEC.md` §9.3). A file is named by its path relative to
//! the suite root, `/`-separated and without `.` components, as `baseline.toml` and
//! `exclusions.toml` key it.

use std::path::{Component, Path};

use thiserror::Error;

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

/// The smoke set, listed in the file `path`.
pub fn smoke_files(path: &Path) -> Result<Vec<String>, SelectionError> {
    list_file(path)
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
