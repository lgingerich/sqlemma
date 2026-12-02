//! Small helpers shared by the crate's modules.

use std::fmt;
use std::path::Path;

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Writes a unit enum value's wire name, as serde writes it, so that the name is spelled once,
/// in the `rename` attributes; a value that does not serialize to a string is a format error.
pub fn write_wire_name<T: Serialize>(value: &T, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match serde_json::to_value(value) {
        Ok(serde_json::Value::String(name)) => f.write_str(&name),
        Ok(_) | Err(_) => Err(fmt::Error),
    }
}

/// The name of an enum value's variant, read from its `Debug` output. This names unhandled
/// `sqlparser` variants in `unsupported` reasons without a catch-all arm.
pub fn variant_name<T: fmt::Debug>(value: &T) -> String {
    /// Collects the leading identifier of the output and stops formatting after it.
    struct Head(String);
    impl fmt::Write for Head {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            for c in s.chars() {
                if c.is_ascii_alphanumeric() || c == '_' {
                    self.0.push(c);
                } else {
                    return Err(fmt::Error);
                }
            }
            Ok(())
        }
    }
    let mut head = Head(String::new());
    // The error only signals that the identifier ended.
    let _ = fmt::write(&mut head, format_args!("{value:?}"));
    head.0
}

/// Why one of the crate's TOML files could not be read or written.
#[derive(Debug, Error)]
pub enum TomlFileError {
    #[error("cannot access {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
    #[error("cannot parse {path}: {source}")]
    Parse {
        path: String,
        source: toml::de::Error,
    },
    #[error("cannot write {path}: {source}")]
    Serialize {
        path: String,
        source: toml::ser::Error,
    },
}

/// Reads and parses a TOML file.
pub fn read_toml<T: for<'de> Deserialize<'de>>(path: &Path) -> Result<T, TomlFileError> {
    let shown = || path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|source| TomlFileError::Io {
        path: shown(),
        source,
    })?;
    toml::from_str(&text).map_err(|source| TomlFileError::Parse {
        path: shown(),
        source,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug)]
    enum Sample {
        Unit,
        Tuple(#[expect(dead_code, reason = "only its Debug output is read")] u8),
        Struct {
            #[expect(dead_code, reason = "only its Debug output is read")]
            x: u8,
        },
    }

    #[test]
    fn variant_names_stop_at_the_payload() {
        assert_eq!(variant_name(&Sample::Unit), "Unit");
        assert_eq!(variant_name(&Sample::Tuple(1)), "Tuple");
        assert_eq!(variant_name(&Sample::Struct { x: 1 }), "Struct");
    }
}
