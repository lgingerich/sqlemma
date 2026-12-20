//! The wire protocol between this crate and `sqlemma-run`: one JSON object per line in each
//! direction, a [`Request`] from the harness and a [`Response`] from the runner. This module
//! mirrors `Runner/Protocol.lean`; the plans the messages carry are [`crate::raw`]'s, which
//! mirror `Runner/RawPlan.lean`. `tests/contract.rs` sends every request shape to the built
//! runner and checks its answers, and `Tests/Runner.lean` pins the Lean half. Both sides name the
//! protocol by [`PROTOCOL_VERSION`], which the client checks when it starts a runner.

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::raw::{IntervalParts, RawQuery, TypeName};
use crate::util::write_wire_name;

/// The version of the protocol this crate speaks: the runner's answer to [`Request::Hello`] must
/// be this (`protocolVersion` in `Runner/Protocol.lean`). A change to any message shape bumps it
/// on both sides.
pub const PROTOCOL_VERSION: u64 = 23;

/// A schema integrity constraint sent with a [`Request::CheckEquiv`] request.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RawConstraint {
    NotNull {
        table: String,
        col: usize,
    },
    PrimaryKey {
        table: String,
        cols: Vec<usize>,
    },
    Unique {
        table: String,
        cols: Vec<usize>,
        #[serde(rename = "nullsNotDistinct")]
        nulls_not_distinct: bool,
    },
    ForeignKey {
        table: String,
        cols: Vec<usize>,
        #[serde(rename = "refTable")]
        ref_table: String,
        #[serde(rename = "refCols")]
        ref_cols: Vec<usize>,
    },
}

/// A request that changes the runner's tables: what a file's applied statements are logged as.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum Change {
    CreateTable {
        name: String,
        columns: Vec<TypeName>,
    },
    DropTable {
        name: String,
    },
    /// Append the rows of `query`; column `i` of the query goes to position `columns[i]`, and
    /// every position not listed gets `NULL`.
    Insert {
        table: String,
        columns: Vec<usize>,
        query: RawQuery,
    },
}

/// One request line, as `Runner/Protocol.lean`'s `Request` decodes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum Request<'a> {
    /// Ask for the protocol version.
    Hello,
    /// Drop every table.
    Reset,
    Query {
        query: &'a RawQuery,
        #[serde(skip_serializing_if = "std::ops::Not::not")]
        normalize: bool,
        #[serde(skip_serializing_if = "<[_]>::is_empty")]
        args: &'a [serde_json::Value],
    },
    /// Falsify the registered rule and law probes at every node of the query's plan
    /// (`SPEC.md` §9.4), skipping a comparison when either side's intermediate row bound
    /// exceeds `max_rows`: every probe when `probes` is `None` (`null` on the wire), else only
    /// the probes of those names, any other name being a `fail`.
    Falsify {
        query: &'a RawQuery,
        #[serde(rename = "maxRows")]
        max_rows: u64,
        probes: Option<&'a [String]>,
    },
    /// Ask for the name of every registered probe, in registry order.
    ProbeNames,
    /// Check whether `query_a` and `query_b` are equivalent under `constraints` with `fuel`
    /// normalization steps.
    CheckEquiv {
        #[serde(rename = "queryA")]
        query_a: &'a RawQuery,
        #[serde(rename = "queryB")]
        query_b: &'a RawQuery,
        constraints: &'a [RawConstraint],
        fuel: u64,
    },
    /// A change, written as [`Change`] writes it: its own `op` names it.
    #[serde(untagged)]
    Change(&'a Change),
}

/// An IEEE-754 binary32 value on the wire, carrying its exact 32-bit representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Float4Bits {
    pub float4: u32,
}

/// An IEEE-754 binary64 value on the wire, carrying its exact 64-bit representation.
///
/// The types of a falsification report also serialize, exactly as the runner writes them, so
/// that `falsify --results` can keep them (`crate::slt::checkpoint`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealBits {
    pub real: u64,
}

/// An exact decimal value on the wire, carrying its scale-preserving decimal text.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NumericText {
    pub numeric: String,
}

/// A `DATE` value on the wire, formatted as `YYYY-MM-DD`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DateText {
    pub date: String,
}

/// A `TIME` value on the wire, formatted as `HH:MM:SS[.ffffff]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TimeText {
    pub time: String,
}

/// A `TIMESTAMP` value on the wire, formatted as `YYYY-MM-DD HH:MM:SS[.ffffff]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TimestampText {
    pub timestamp: String,
}

/// A `TIMESTAMPTZ` value on the wire, formatted in UTC as `YYYY-MM-DD HH:MM:SS[.ffffff]+00[ BC]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TimestamptzText {
    pub timestamptz: String,
}

/// An `INTERVAL` value on the wire, carrying its three components.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntervalValue {
    pub interval: IntervalParts,
}

/// A result value. Floating-point values carry their exact IEEE-754 bit pattern as
/// `{"real": <u64>}`, exact decimals carry their scale-preserving text as
/// `{"numeric": "<text>"}`, dates as `{"date": "YYYY-MM-DD"}`, timestamps as
/// `{"timestamp": "YYYY-MM-DD HH:MM:SS[.ffffff]"}`, and intervals as
/// `{"interval": {"months": ..., "days": ..., "usec": ...}}` so every value round-trips
/// losslessly and injectively.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Text(String),
    Float4(Float4Bits),
    Real(RealBits),
    Numeric(NumericText),
    Date(DateText),
    Time(TimeText),
    Timestamp(TimestampText),
    Timestamptz(TimestamptzText),
    Interval(IntervalValue),
}

impl Value {
    /// A 32-bit floating-point result value from an `f32`.
    pub fn float4(x: f32) -> Value {
        Value::Float4(Float4Bits {
            float4: x.to_bits(),
        })
    }

    /// A floating-point result value from an `f64`.
    pub fn real(x: f64) -> Value {
        Value::Real(RealBits { real: x.to_bits() })
    }

    /// An exact decimal result value from its scale-preserving text.
    pub fn numeric(s: impl Into<String>) -> Value {
        Value::Numeric(NumericText { numeric: s.into() })
    }

    /// A `DATE` result value from its `YYYY-MM-DD` text.
    pub fn date(s: impl Into<String>) -> Value {
        Value::Date(DateText { date: s.into() })
    }

    /// A `TIME` result value from its `HH:MM:SS[.ffffff]` text.
    pub fn time(s: impl Into<String>) -> Value {
        Value::Time(TimeText { time: s.into() })
    }

    /// A `TIMESTAMP` result value from its `YYYY-MM-DD HH:MM:SS[.ffffff]` text.
    pub fn timestamp(s: impl Into<String>) -> Value {
        Value::Timestamp(TimestampText {
            timestamp: s.into(),
        })
    }

    /// A `TIMESTAMPTZ` result value from its `YYYY-MM-DD HH:MM:SS[.ffffff]+00[ BC]` text.
    pub fn timestamptz(s: impl Into<String>) -> Value {
        Value::Timestamptz(TimestamptzText {
            timestamptz: s.into(),
        })
    }

    /// An `INTERVAL` result value from its `(months, days, usec)` components.
    pub fn interval(months: i64, days: i64, usec: i64) -> Value {
        Value::Interval(IntervalValue {
            interval: IntervalParts { months, days, usec },
        })
    }
}

/// The typed rows of a query, plus whether Lean's static analysis proved the plan error-free
/// and (when `normalize: true` was requested) whether normalization rewrote the plan.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct ResultSet {
    pub types: Vec<TypeName>,
    pub rows: Vec<Vec<Value>>,
    #[serde(rename = "errorFree")]
    pub error_free: bool,
    #[serde(default)]
    pub rewritten: bool,
}

/// The relation a probe claims between the original and the rewritten plan (`SPEC.md` §6.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Relation {
    Equiv,
    Refines,
    RefinesRemoveErr,
}

/// The wire name, as serde writes it, so that it is spelled in one place.
impl fmt::Display for Relation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_wire_name(self, f)
    }
}

/// What one `(probe, relation)` pair did over one query: comparisons made, comparisons skipped
/// by the row limit, and comparisons that violated the guarantee (a subset of those made).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProbeTally {
    pub name: String,
    pub relation: Relation,
    pub checked: u64,
    pub skipped: u64,
    pub violated: u64,
}

/// One side of a violation: the SQL runtime error, recursive-CTE fuel exhaustion, or the row count
/// and a few rows. When both sides are results, each side's sample is rows it has and the other
/// lacks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Outcome {
    Error(()),
    OutOfFuel(()),
    Rows { count: u64, sample: Vec<Vec<Value>> },
}

/// A comparison that violated its probe's relation, at the node of the given pre-order index
/// of the query's plan (the root is 0).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Violation {
    pub probe: String,
    pub relation: Relation,
    pub node: u64,
    pub original: Outcome,
    pub rewritten: Outcome,
}

/// What falsifying one query found: a tally for every registered `(probe, relation)` pair, in
/// registry order, and the first few violations (every violation is counted in the tallies).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FalsifyReport {
    pub probes: Vec<ProbeTally>,
    pub violations: Vec<Violation>,
}

/// The verdict of a `checkEquiv` request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EquivVerdict {
    Equal,
    Unknown,
    SchemaMismatch,
}

/// One rewrite step in a `checkEquiv` normalization trace.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceStep {
    pub rule: String,
    pub path: Vec<serde_json::Value>,
    pub guarantee: String,
}

/// The runner's answer to one request: an object with one key, distinct for each kind of
/// response, so the client never infers one from the request it sent.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Response {
    /// The runner's protocol version, the answer to [`Request::Hello`].
    Hello {
        protocol: u64,
    },
    /// A reset or a change succeeded.
    Ok(()),
    /// A query's result.
    Rows(ResultSet),
    Unsupported(String),
    /// `exec` returned the SQL runtime error.
    Error(()),
    /// The bound on intermediate row counts exceeded the runner's limit; nothing was evaluated.
    /// The bound is a natural number of any size (a product of table sizes), so it is kept as
    /// a JSON number rather than a fixed-width integer.
    TooLarge(serde_json::Number),
    Fail(String),
    /// What a `falsify` request found.
    Falsified(FalsifyReport),
    /// The name of every registered probe, the answer to [`Request::ProbeNames`].
    ProbeNames(Vec<String>),
    /// What a `checkEquiv` request found.
    Equiv {
        result: EquivVerdict,
        #[serde(rename = "traceA")]
        trace_a: Vec<TraceStep>,
        #[serde(rename = "traceB")]
        trace_b: Vec<TraceStep>,
        detail: String,
    },
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::raw::RawPlan;

    /// What the runner never writes, which `tests/contract.rs` therefore cannot cover.
    #[test]
    fn malformed_responses_are_rejected() {
        let parse = |s: &str| serde_json::from_str::<Response>(s);
        assert!(matches!(
            parse(r#"{"tooLarge":100000000000000000000000000000000000000000}"#),
            Ok(Response::TooLarge(_))
        ));
        assert!(parse(r#"{"ok":null,"fail":"x"}"#).is_err());
        assert!(parse(r#"{"rows":{"types":["int"],"rows":[[1.5]]}}"#).is_err());
        assert!(parse(r#"{"rows":{"types":["real"],"rows":[[{"real":0,"extra":1}]]}}"#).is_err());
        assert!(parse(r#"{"ok":{"types":[],"rows":[]}}"#).is_err());
    }

    /// A falsification report serializes back to the line the runner wrote, so that a results
    /// file (`crate::slt::checkpoint`) keeps exactly what was reported.
    #[test]
    fn falsify_reports_round_trip() {
        let line = r#"{"probes":[{"name":"p","relation":"refinesRemoveErr","checked":2,"skipped":1,"violated":1}],"violations":[{"probe":"p","relation":"refinesRemoveErr","node":3,"original":{"rows":{"count":2,"sample":[[null,true,-4,"x",{"real":9221120237041090560}]]}},"rewritten":{"error":null}}]}"#;
        let report: FalsifyReport = serde_json::from_str(line).unwrap();
        assert_eq!(serde_json::to_string(&report).unwrap(), line);
    }

    #[test]
    fn result_set_deserializes_rewritten_flag() {
        let omitted: Response =
            serde_json::from_str(r#"{"rows":{"errorFree":true,"rows":[],"types":[]}}"#).unwrap();
        assert_eq!(
            omitted,
            Response::Rows(ResultSet {
                types: vec![],
                rows: vec![],
                error_free: true,
                rewritten: false,
            })
        );
        let rewritten_false: Response = serde_json::from_str(
            r#"{"rows":{"errorFree":true,"rewritten":false,"rows":[],"types":[]}}"#,
        )
        .unwrap();
        assert_eq!(
            rewritten_false,
            Response::Rows(ResultSet {
                types: vec![],
                rows: vec![],
                error_free: true,
                rewritten: false,
            })
        );
        let rewritten_true: Response = serde_json::from_str(
            r#"{"rows":{"errorFree":true,"rewritten":true,"rows":[],"types":[]}}"#,
        )
        .unwrap();
        assert_eq!(
            rewritten_true,
            Response::Rows(ResultSet {
                types: vec![],
                rows: vec![],
                error_free: true,
                rewritten: true,
            })
        );
    }

    #[test]
    fn relations_display_as_on_the_wire() {
        assert_eq!(Relation::RefinesRemoveErr.to_string(), "refinesRemoveErr");
    }

    /// Every request line, byte for byte as `Tests/Runner.lean` writes them: a change is written
    /// by its own `op`, with no wrapper.
    #[test]
    fn requests_are_written_as_the_runner_decodes_them() {
        let query = RawQuery::new(RawPlan::Scan("t".into()), 1);
        let change = Change::DropTable { name: "t".into() };
        let line = |r: Request<'_>| serde_json::to_string(&r).unwrap();
        assert_eq!(line(Request::Hello), r#"{"op":"hello"}"#);
        assert_eq!(line(Request::Reset), r#"{"op":"reset"}"#);
        assert_eq!(
            line(Request::Change(&change)),
            r#"{"op":"dropTable","name":"t"}"#
        );
        let query_line = r#"{"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":1}"#;
        assert_eq!(
            line(Request::Query {
                query: &query,
                normalize: false,
                args: &[],
            }),
            format!(r#"{{"op":"query","query":{query_line}}}"#)
        );
        assert_eq!(
            line(Request::Query {
                query: &query,
                normalize: true,
                args: &[],
            }),
            format!(r#"{{"op":"query","query":{query_line},"normalize":true}}"#)
        );
        let param_query = RawQuery {
            params: vec![TypeName::Int4, TypeName::Text],
            ..query.clone()
        };
        let args = [serde_json::json!(42), serde_json::json!("hi")];
        assert_eq!(
            line(Request::Query {
                query: &param_query,
                normalize: false,
                args: &args,
            }),
            r#"{"op":"query","query":{"params":["int4","text"],"plan":{"scan":"t"},"order":[],"fetch":null,"offset":0,"width":1},"args":[42,"hi"]}"#
        );
        assert_eq!(
            line(Request::Falsify {
                query: &query,
                max_rows: 7,
                probes: None
            }),
            format!(r#"{{"op":"falsify","query":{query_line},"maxRows":7,"probes":null}}"#)
        );
        let names = ["joinComm".to_owned(), "decorrelate@lhs".to_owned()];
        assert_eq!(
            line(Request::Falsify {
                query: &query,
                max_rows: 7,
                probes: Some(&names)
            }),
            format!(
                r#"{{"op":"falsify","query":{query_line},"maxRows":7,"probes":["joinComm","decorrelate@lhs"]}}"#
            )
        );
        assert_eq!(line(Request::ProbeNames), r#"{"op":"probeNames"}"#);
        let constraints = [
            RawConstraint::NotNull {
                table: "t".into(),
                col: 0,
            },
            RawConstraint::PrimaryKey {
                table: "t".into(),
                cols: vec![0, 1],
            },
            RawConstraint::Unique {
                table: "t".into(),
                cols: vec![2],
                nulls_not_distinct: true,
            },
            RawConstraint::ForeignKey {
                table: "t".into(),
                cols: vec![1],
                ref_table: "u".into(),
                ref_cols: vec![0],
            },
        ];
        assert_eq!(
            line(Request::CheckEquiv {
                query_a: &query,
                query_b: &query,
                constraints: &constraints,
                fuel: 50,
            }),
            format!(
                r#"{{"op":"checkEquiv","queryA":{query_line},"queryB":{query_line},"constraints":[{{"notNull":{{"table":"t","col":0}}}},{{"primaryKey":{{"table":"t","cols":[0,1]}}}},{{"unique":{{"table":"t","cols":[2],"nullsNotDistinct":true}}}},{{"foreignKey":{{"table":"t","cols":[1],"refTable":"u","refCols":[0]}}}}],"fuel":50}}"#
            )
        );
    }

    #[test]
    fn equiv_responses_deserialize_all_verdicts() {
        let eq: Response = serde_json::from_str(
            r#"{"equiv":{"result":"equal","traceA":[{"rule":"filterTrue","path":[0,"input"],"guarantee":"equiv"}],"traceB":[],"detail":"normalized plans match"}}"#,
        )
        .unwrap();
        assert_eq!(
            eq,
            Response::Equiv {
                result: EquivVerdict::Equal,
                trace_a: vec![TraceStep {
                    rule: "filterTrue".into(),
                    path: vec![serde_json::json!(0), serde_json::json!("input")],
                    guarantee: "equiv".into(),
                }],
                trace_b: vec![],
                detail: "normalized plans match".into(),
            }
        );
        let unk: Response = serde_json::from_str(
            r#"{"equiv":{"result":"unknown","traceA":[],"traceB":[],"detail":"plans differ"}}"#,
        )
        .unwrap();
        assert_eq!(
            unk,
            Response::Equiv {
                result: EquivVerdict::Unknown,
                trace_a: vec![],
                trace_b: vec![],
                detail: "plans differ".into(),
            }
        );
        let mismatch: Response = serde_json::from_str(
            r#"{"equiv":{"result":"schemaMismatch","traceA":[],"traceB":[],"detail":"width 1 != 2"}}"#,
        )
        .unwrap();
        assert_eq!(
            mismatch,
            Response::Equiv {
                result: EquivVerdict::SchemaMismatch,
                trace_a: vec![],
                trace_b: vec![],
                detail: "width 1 != 2".into(),
            }
        );
    }

    /// The values pinned as raw strings (`r#"…"#`) in a Lean test file that start with `prefix`,
    /// each decoded as a `T`.
    fn pinned<T: for<'de> Deserialize<'de>>(lean: &str, prefix: &str) -> Vec<T> {
        lean.split("r#\"")
            .skip(1)
            .filter_map(|s| s.split_once("\"#").map(|(value, _)| value))
            .filter(|value| value.starts_with(prefix))
            .map(|line| serde_json::from_str(line).unwrap_or_else(|e| panic!("{line}: {e}")))
            .collect()
    }

    /// The real runner reports no violation for a proved rule, so `tests/contract.rs` cannot make
    /// it write one. The Lean tests pin the lines the runner writes for the probes of their own
    /// false rules; this decodes every one of them, read from the Lean sources, so the two sides
    /// share one copy of each line.
    #[test]
    fn falsify_reports_decode_as_the_lean_tests_pin_them() {
        let responses: Vec<Response> =
            pinned(include_str!("../../Tests/Runner.lean"), "{\"falsified\"");
        assert!(responses.len() >= 4, "{responses:?}");
        let rows = |count, sample| Outcome::Rows { count, sample };
        let tally = |name: &str, checked, violated| ProbeTally {
            name: name.into(),
            relation: Relation::Equiv,
            checked,
            skipped: 0,
            violated,
        };
        let dropped_filter = Response::Falsified(FalsifyReport {
            probes: vec![tally("joinComm", 0, 0), tally("dropFilter", 1, 1)],
            violations: vec![Violation {
                probe: "dropFilter".into(),
                relation: Relation::Equiv,
                node: 0,
                original: rows(2, vec![]),
                rewritten: rows(
                    4,
                    vec![
                        vec![Value::Int(3), Value::Null],
                        vec![Value::Null, Value::Text("b".into())],
                    ],
                ),
            }],
        });
        assert!(responses.contains(&dropped_filter), "{responses:?}");
        let violations: Vec<Violation> =
            pinned(include_str!("../../Tests/Falsify.lean"), "{\"node\"");
        assert!(
            violations.iter().any(|v| v.original == Outcome::Error(())),
            "{violations:?}"
        );
        assert!(
            violations.iter().any(|v| v.rewritten == Outcome::Error(())),
            "{violations:?}"
        );
    }
}
