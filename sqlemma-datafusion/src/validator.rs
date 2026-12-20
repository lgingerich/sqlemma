use std::path::Path;

use datafusion::common::DFSchema;
use datafusion::logical_expr::{LogicalPlan, Sort};
use sqlemma_client::{Client, ClientError, EquivResult, TraceStep};

use crate::error::AdapterError;
use crate::translate::{TranslationContext, lower_plan};

pub(crate) fn schemas_have_matching_arrow_types(before: &DFSchema, after: &DFSchema) -> bool {
    let before_fields = before.fields();
    let after_fields = after.fields();
    before_fields.len() == after_fields.len()
        && before_fields
            .iter()
            .zip(after_fields.iter())
            .all(|(bf, af)| bf.data_type() == af.data_type())
}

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
        if client.hello().dialect != "datafusion" {
            return Err(AdapterError::Client(ClientError::DialectMismatch {
                expected: "datafusion".to_owned(),
                got: client.hello().dialect.clone(),
            }));
        }
        // Wire types erase Arrow type parameters such as `Decimal128(p, s)`, `Timestamp(u, tz)`,
        // and `LargeUtf8`/`Utf8View`; require exact Arrow `DataType` equality before certifying.
        if !schemas_have_matching_arrow_types(before.schema().as_ref(), after.schema().as_ref()) {
            return Ok(ValidationReport {
                result: EquivResult::Unknown,
                trace_before: Vec::new(),
                trace_after: Vec::new(),
            });
        }

        // A top-level `Sort` (without `fetch`) defines observable output order in DataFusion
        // (`Query.order` in `SPEC.md` §4.2), even when wrapped in order-preserving root nodes
        // such as `Projection`, `SubqueryAlias`, or `Limit(fetch = None)`, whereas `Plan` IR has
        // bag semantics where `limitNoneZero` drops `Sort(fetch = None)`.
        let Some((before_bag, after_bag)) = peel_observable_root_order(before, after) else {
            return Ok(ValidationReport {
                result: EquivResult::Unknown,
                trace_before: Vec::new(),
                trace_after: Vec::new(),
            });
        };

        let mut ctx = TranslationContext::new();
        let (before_json, constraints) = lower_plan(&mut ctx, before_bag)?;
        // Never trust constraints extracted from `after`: an unverified optimizer could corrupt
        // schema nullability or table constraints on `after` and self-certify an invalid rewrite.
        let (after_json, _after_constraints) = lower_plan(&mut ctx, after_bag)?;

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

/// Strip transparent `SubqueryAlias` wrappers at the root of a plan.
fn strip_root_aliases(mut plan: &LogicalPlan) -> &LogicalPlan {
    while let LogicalPlan::SubqueryAlias(alias) = plan {
        plan = alias.input.as_ref();
    }
    plan
}

/// Return any observable top-level `Sort(fetch = None)` reachable through order-preserving
/// root wrappers (`SubqueryAlias`, `Projection`, `Limit(fetch = None)`).
#[allow(clippy::wildcard_enum_match_arm)]
fn find_observable_root_sort(plan: &LogicalPlan) -> Option<&Sort> {
    match strip_root_aliases(plan) {
        LogicalPlan::Sort(s) if s.fetch.is_none() => Some(s),
        LogicalPlan::Projection(p) => find_observable_root_sort(p.input.as_ref()),
        LogicalPlan::Limit(l) if l.fetch.is_none() => find_observable_root_sort(l.input.as_ref()),
        _ => None,
    }
}

/// Match and peel observable top-level `Sort(fetch = None)` wrappers from `(before, after)`.
/// Returns `None` if either side has an observable top-level `Sort` that cannot be matched
/// identically on the other side, preventing bag-level `limitNoneZero` from dropping or altering
/// observable query order.
fn peel_observable_root_order<'a>(
    before: &'a LogicalPlan,
    after: &'a LogicalPlan,
) -> Option<(&'a LogicalPlan, &'a LogicalPlan)> {
    let b = strip_root_aliases(before);
    let a = strip_root_aliases(after);
    match (b, a) {
        (LogicalPlan::Sort(sb), LogicalPlan::Sort(sa))
            if sb.fetch.is_none() && sa.fetch.is_none() =>
        {
            if sb.expr != sa.expr {
                return None;
            }
            peel_observable_root_order(sb.input.as_ref(), sa.input.as_ref())
        }
        (LogicalPlan::Projection(pb), LogicalPlan::Projection(pa))
            if find_observable_root_sort(pb.input.as_ref()).is_some()
                || find_observable_root_sort(pa.input.as_ref()).is_some() =>
        {
            if pb.expr != pa.expr {
                return None;
            }
            peel_observable_root_order(pb.input.as_ref(), pa.input.as_ref())
        }
        (LogicalPlan::Limit(lb), LogicalPlan::Limit(la))
            if lb.fetch.is_none()
                && la.fetch.is_none()
                && (find_observable_root_sort(lb.input.as_ref()).is_some()
                    || find_observable_root_sort(la.input.as_ref()).is_some()) =>
        {
            if lb.skip != la.skip {
                return None;
            }
            peel_observable_root_order(lb.input.as_ref(), la.input.as_ref())
        }
        _ => {
            if find_observable_root_sort(b).is_some() || find_observable_root_sort(a).is_some() {
                None
            } else {
                Some((b, a))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::Arc;

    use datafusion::arrow::datatypes::{DataType, Field};
    use datafusion::common::DFSchema;

    use super::schemas_have_matching_arrow_types;

    #[test]
    fn validator_rejects_distinct_decimal_arrow_types() -> Result<(), Box<dyn std::error::Error>> {
        let dec_10_2 = DFSchema::new_with_metadata(
            vec![(
                None,
                Arc::new(Field::new("x", DataType::Decimal128(10, 2), true)),
            )],
            HashMap::new(),
        )?;
        let dec_38_0 = DFSchema::new_with_metadata(
            vec![(
                None,
                Arc::new(Field::new("x", DataType::Decimal128(38, 0), true)),
            )],
            HashMap::new(),
        )?;
        let dec_10_2_other_name = DFSchema::new_with_metadata(
            vec![(
                None,
                Arc::new(Field::new("y", DataType::Decimal128(10, 2), true)),
            )],
            HashMap::new(),
        )?;

        assert!(!schemas_have_matching_arrow_types(&dec_10_2, &dec_38_0));
        assert!(schemas_have_matching_arrow_types(
            &dec_10_2,
            &dec_10_2_other_name
        ));
        Ok(())
    }
}
