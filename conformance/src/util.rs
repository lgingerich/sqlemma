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

/// Deterministic xorshift64 pseudo-random number generator (zero external dependencies).
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    /// Create a new PRNG from `seed`, falling back to a non-zero constant if `seed == 0`.
    pub fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        })
    }

    /// Advance the state and return the next 64-bit word.
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// Return a uniform index in `0..bound` (or `0` when `bound <= 1`).
    pub fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            return 0;
        }
        let Ok(bound_u64) = u64::try_from(bound) else {
            return 0;
        };
        usize::try_from(self.next_u64() % bound_u64).unwrap_or(0)
    }

    /// Return `true` with probability `1/2`.
    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    /// Return `true` with probability `num / den`.
    pub fn gen_ratio(&mut self, num: usize, den: usize) -> bool {
        self.gen_range(den) < num
    }

    /// Return `true` with probability `pct / 100`.
    pub fn chance(&mut self, pct: u64) -> bool {
        (self.next_u64() % 100) < pct
    }

    /// Choose a random element from `items`, or `None` if empty.
    pub fn choose<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() {
            None
        } else {
            items.get(self.gen_range(items.len()))
        }
    }

    /// Pick a random `&str` from `items`, or `""` if empty.
    pub fn pick<'a>(&mut self, items: &'a [&'a str]) -> &'a str {
        let idx = self.gen_range(items.len());
        items.get(idx).copied().unwrap_or("")
    }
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
