use std::fmt;
use std::path::Path;
use std::sync::Mutex;

use datafusion::common::tree_node::Transformed;
use datafusion::error::{DataFusionError, Result as DfResult};
use datafusion::logical_expr::LogicalPlan;
use datafusion::optimizer::{OptimizerConfig, OptimizerRule};
use sqlemma_client::{Client, ClientError, Guarantee, NormalizeResult};

use crate::error::AdapterError;
use crate::translate::{TranslationContext, lower_plan, reconstruct_plan};

/// Verified Apache `DataFusion` [`OptimizerRule`] backed by `sqlemma-api --dialect datafusion`.
///
/// Lowers a `DataFusion` `LogicalPlan` to `sqlemma`'s typed IR (wrapping unmodeled nodes and UDFs
/// as `opaquePlan`/`opaqueOp`), runs `sqlemma`'s mechanically verified normalizer at the
/// configured [`Guarantee`] level, and reconstructs the rewritten `LogicalPlan`.
///
/// Plans containing Arrow data types outside `sqlemma`'s `DataFusion` dialect (such as `Struct`
/// or `List`) are left unchanged (`Transformed::no`) without failing optimization.
pub struct SqlemmaOptimizerRule {
    client: Mutex<Client>,
    level: Guarantee,
    fuel: u64,
}

impl fmt::Debug for SqlemmaOptimizerRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SqlemmaOptimizerRule")
            .field("level", &self.level)
            .field("fuel", &self.fuel)
            .finish_non_exhaustive()
    }
}

/// Verify that `client` is connected to a `sqlemma-api --dialect datafusion` server.
pub(crate) fn ensure_datafusion_dialect(client: &Client) -> Result<(), AdapterError> {
    if client.hello().dialect != "datafusion" {
        return Err(AdapterError::Client(ClientError::DialectMismatch {
            expected: "datafusion".to_owned(),
            got: client.hello().dialect.clone(),
        }));
    }
    Ok(())
}

/// Explicit outcome of running `sqlemma` normalization on a `DataFusion` [`LogicalPlan`].
#[derive(Debug)]
pub enum OptimizeOutcome {
    /// Plan contains an unsupported Arrow type, expression, or unrepresentable rewritten shape.
    Skipped,
    /// Plan lowered cleanly, but no rewrite changed it.
    Unchanged(NormalizeResult),
    /// Plan was rewritten and reconstructed into a new [`LogicalPlan`].
    Rewritten {
        plan: LogicalPlan,
        report: NormalizeResult,
    },
}

impl SqlemmaOptimizerRule {
    /// Wrap an existing `sqlemma-client` [`Client`] (spawned with `--dialect datafusion`).
    pub fn new(client: Client, level: Guarantee, fuel: u64) -> Self {
        Self {
            client: Mutex::new(client),
            level,
            fuel,
        }
    }

    /// Spawn `sqlemma-api --dialect datafusion` at `api_bin` and build an optimizer rule.
    pub fn spawn(
        api_bin: impl AsRef<Path>,
        level: Guarantee,
        fuel: u64,
    ) -> Result<Self, AdapterError> {
        let client = Client::spawn_with_dialect(api_bin, "datafusion")?;
        Ok(Self::new(client, level, fuel))
    }

    /// The guarantee level requested from `sqlemma`'s normalizer.
    pub fn level(&self) -> Guarantee {
        self.level
    }

    /// The normalization fuel budget per rule invocation.
    pub fn fuel(&self) -> u64 {
        self.fuel
    }

    /// Shared optimization pipeline using a caller-owned [`Client`].
    pub fn optimize_with_client(
        client: &mut Client,
        plan: &LogicalPlan,
        level: Guarantee,
        fuel: u64,
    ) -> Result<OptimizeOutcome, AdapterError> {
        ensure_datafusion_dialect(client)?;
        let mut ctx = TranslationContext::new();
        let (plan_json, constraints) = match lower_plan(&mut ctx, plan) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(_) | AdapterError::UnsupportedExpr(_)) => {
                return Ok(OptimizeOutcome::Skipped);
            }
            Err(err) => return Err(err),
        };

        let norm = client.normalize(&constraints, &plan_json, level, fuel)?;

        if norm.trace.is_empty() || norm.plan == plan_json {
            return Ok(OptimizeOutcome::Unchanged(norm));
        }

        let rebuilt = match reconstruct_plan(&ctx, &norm.plan, plan.schema().as_ref()) {
            Ok(p) => p,
            Err(AdapterError::UnrepresentablePlan(_)) => return Ok(OptimizeOutcome::Skipped),
            Err(err) => return Err(err),
        };
        Ok(OptimizeOutcome::Rewritten {
            plan: rebuilt,
            report: norm,
        })
    }

    fn optimize_core(&self, plan: &LogicalPlan) -> Result<OptimizeOutcome, AdapterError> {
        let mut client = self.client.lock().map_err(|_| {
            AdapterError::DataFusion(DataFusionError::Internal(
                "sqlemma client mutex poisoned".to_owned(),
            ))
        })?;
        Self::optimize_with_client(&mut client, plan, self.level, self.fuel)
    }

    /// Normalize `plan` via `sqlemma-api` and return the rewritten [`LogicalPlan`] together with
    /// the full [`NormalizeResult`] (trace, certified guarantee, and static analyses).
    ///
    /// Returns `Ok(None)` when the plan contains an unsupported Arrow type or correlated
    /// expression.
    pub fn optimize_with_report(
        &self,
        plan: &LogicalPlan,
    ) -> Result<Option<(LogicalPlan, NormalizeResult)>, AdapterError> {
        match self.optimize_core(plan)? {
            OptimizeOutcome::Skipped => Ok(None),
            OptimizeOutcome::Unchanged(norm) => Ok(Some((plan.clone(), norm))),
            OptimizeOutcome::Rewritten {
                plan: rebuilt,
                report,
            } => Ok(Some((rebuilt, report))),
        }
    }
}

impl OptimizerRule for SqlemmaOptimizerRule {
    #[expect(
        clippy::unnecessary_literal_bound,
        reason = "OptimizerRule::name trait signature returns &str"
    )]
    fn name(&self) -> &str {
        "sqlemma_verified_optimizer"
    }

    fn rewrite(
        &self,
        plan: LogicalPlan,
        _config: &dyn OptimizerConfig,
    ) -> DfResult<Transformed<LogicalPlan>> {
        match self.optimize_core(&plan) {
            Ok(OptimizeOutcome::Rewritten { plan: rebuilt, .. }) => Ok(Transformed::yes(rebuilt)),
            Ok(OptimizeOutcome::Unchanged(_) | OptimizeOutcome::Skipped) => {
                Ok(Transformed::no(plan))
            }
            Err(AdapterError::DataFusion(err)) => Err(err),
            Err(err) => Err(DataFusionError::External(Box::new(err))),
        }
    }
}
