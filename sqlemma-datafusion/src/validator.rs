use std::path::Path;

use datafusion::logical_expr::LogicalPlan;
use sqlemma_client::{Client, EquivResult, TraceStep};

use crate::error::AdapterError;
use crate::translate::{TranslationContext, lower_plan};

/// Result of validating equivalence between two `DataFusion` [`LogicalPlan`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationReport {
    /// Equivalence verdict (`EquivResult::Equal` or `EquivResult::Unknown`).
    pub result: EquivResult,
    /// Normalization trace applied to the `before` plan.
    pub trace_before: Vec<TraceStep>,
    /// Normalization trace applied to the `after` plan.
    pub trace_after: Vec<TraceStep>,
}

/// Translation validator (Pattern B) for `DataFusion` logical plan rewrites.
///
/// Given a `(before, after)` pair of `DataFusion` [`LogicalPlan`]s, lowers both under a shared
/// [`TranslationContext`] (so identical table scans and opaque nodes receive matching IR keys)
/// and asks `sqlemma-api --dialect datafusion` to certify bag equivalence via `checkEquiv`.
pub struct TranslationValidator {
    client: Client,
    fuel: u64,
}

impl TranslationValidator {
    /// Wrap an existing `sqlemma-client` [`Client`] (spawned with `--dialect datafusion`).
    pub fn new(client: Client, fuel: u64) -> Self {
        Self { client, fuel }
    }

    /// Spawn `sqlemma-api --dialect datafusion` at `api_bin` and build a translation validator.
    pub fn spawn(api_bin: impl AsRef<Path>, fuel: u64) -> Result<Self, AdapterError> {
        let client = Client::spawn_with_dialect(api_bin, "datafusion")?;
        Ok(Self::new(client, fuel))
    }

    /// Check whether `before` and `after` are certified bag-equivalent under `DataFusion`
    /// semantics using a caller-owned [`Client`].
    pub fn check_equiv_with_client(
        client: &mut Client,
        before: &LogicalPlan,
        after: &LogicalPlan,
        fuel: u64,
    ) -> Result<ValidationReport, AdapterError> {
        let mut ctx = TranslationContext::new();
        let (before_json, mut constraints) = lower_plan(&mut ctx, before)?;
        let (after_json, after_constraints) = lower_plan(&mut ctx, after)?;
        for c in after_constraints {
            if !constraints.contains(&c) {
                constraints.push(c);
            }
        }

        let res = client.check_equiv(&constraints, &before_json, &after_json, fuel)?;
        Ok(ValidationReport {
            result: res.result,
            trace_before: res.trace_a,
            trace_after: res.trace_b,
        })
    }

    /// Check whether `before` and `after` are certified bag-equivalent under `DataFusion`
    /// semantics.
    pub fn check_equiv(
        &mut self,
        before: &LogicalPlan,
        after: &LogicalPlan,
    ) -> Result<ValidationReport, AdapterError> {
        Self::check_equiv_with_client(&mut self.client, before, after, self.fuel)
    }
}
