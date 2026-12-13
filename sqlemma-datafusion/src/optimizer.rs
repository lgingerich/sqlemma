use std::fmt;
use std::path::Path;
use std::sync::Mutex;

use datafusion::common::tree_node::Transformed;
use datafusion::error::{DataFusionError, Result as DfResult};
use datafusion::logical_expr::LogicalPlan;
use datafusion::optimizer::{OptimizerConfig, OptimizerRule};
use sqlemma_client::{Client, Guarantee, NormalizeResult};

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

    /// Normalize `plan` via `sqlemma-api` and return the rewritten [`LogicalPlan`] together with
    /// the full [`NormalizeResult`] (trace, certified guarantee, and static analyses).
    ///
    /// Returns `Ok(None)` when the plan contains an unsupported Arrow type.
    pub fn optimize_with_report(
        &self,
        plan: &LogicalPlan,
    ) -> Result<Option<(LogicalPlan, NormalizeResult)>, AdapterError> {
        let mut ctx = TranslationContext::new();
        let (plan_json, constraints) = match lower_plan(&mut ctx, plan) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(_)) => return Ok(None),
            Err(err) => return Err(err),
        };

        let norm = {
            let mut client = self.client.lock().map_err(|_| {
                AdapterError::DataFusion(DataFusionError::Internal(
                    "sqlemma client mutex poisoned".to_owned(),
                ))
            })?;
            client.normalize(&constraints, &plan_json, self.level, self.fuel)?
        };

        if norm.trace.is_empty() || norm.plan == plan_json {
            return Ok(Some((plan.clone(), norm)));
        }

        let rebuilt = reconstruct_plan(&ctx, &norm.plan)?;
        Ok(Some((rebuilt, norm)))
    }
}

impl OptimizerRule for SqlemmaOptimizerRule {
    #[allow(clippy::unnecessary_literal_bound)]
    fn name(&self) -> &str {
        "sqlemma_verified_optimizer"
    }

    fn supports_rewrite(&self) -> bool {
        true
    }

    fn rewrite(
        &self,
        plan: LogicalPlan,
        _config: &dyn OptimizerConfig,
    ) -> DfResult<Transformed<LogicalPlan>> {
        let mut ctx = TranslationContext::new();
        let (plan_json, constraints) = match lower_plan(&mut ctx, &plan) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(_)) => return Ok(Transformed::no(plan)),
            Err(err) => return Err(DataFusionError::External(Box::new(err))),
        };

        let norm = {
            let mut client = self.client.lock().map_err(|_| {
                DataFusionError::Internal("sqlemma client mutex poisoned".to_owned())
            })?;
            client
                .normalize(&constraints, &plan_json, self.level, self.fuel)
                .map_err(|err| DataFusionError::External(Box::new(AdapterError::from(err))))?
        };

        if norm.trace.is_empty() || norm.plan == plan_json {
            return Ok(Transformed::no(plan));
        }

        let rebuilt = reconstruct_plan(&ctx, &norm.plan)
            .map_err(|err| DataFusionError::External(Box::new(err)))?;
        Ok(Transformed::yes(rebuilt))
    }
}
