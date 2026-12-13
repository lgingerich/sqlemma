//! Rust client for the `sqlemma-api` JSON-lines optimization and verification server.
//!
//! `sqlemma-client` spawns a `sqlemma-api` subprocess, verifies the wire protocol version
//! (`API_VERSION = 1`), and exposes typed methods for all eight endpoints:
//!
//! - [`Client::hello`] — server metadata and verified rule count.
//! - [`Client::catalog`] — all verified rewrite rules and their [`RuleGroup`]s.
//! - [`Client::normalize`] — multi-phase guarantee-filtered normalization with trace and analyses.
//! - [`Client::check_equiv`] — syntactic equivalence checking via `.equiv` normalization.
//! - [`Client::apply_at`] — targeted application of a single catalog rule at a [`Path`].
//! - [`Client::verify_trace`] — certified translation validation of a `(Path, rule)` trace.
//! - [`Client::expand`] — 1-step move generation filtered by [`RuleGroup`].
//! - [`Client::exec`] — concrete execution of a closed plan against table datasets.

mod client;
mod error;
mod types;

pub use client::Client;
pub use error::ClientError;
pub use types::{
    API_VERSION, Analyses, ApplyOutcome, CatalogRule, CheckEquivResult, Constraint, EquivResult,
    ExecOutcome, Guarantee, HelloInfo, Move, NormalizeResult, OpaqueOpDesc, OpaquePlanDesc, Path,
    PlanJson, RuleGroup, Step, Table, TableData, TraceStep, VerifyVerdict, expr,
};
