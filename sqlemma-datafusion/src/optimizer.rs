use std::fmt;
use std::path::Path;
use std::sync::{Arc, Mutex};

use datafusion::common::tree_node::Transformed;
use datafusion::error::{DataFusionError, Result as DfResult};
use datafusion::logical_expr::{LogicalPlan, Sort};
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
    ///
    /// Returns `Ok(None)` when the plan contains an unsupported Arrow type or correlated
    /// expression, or `Ok(Some((plan, norm, changed)))` otherwise.
    pub fn optimize_with_client(
        client: &mut Client,
        plan: &LogicalPlan,
        level: Guarantee,
        fuel: u64,
    ) -> Result<Option<(LogicalPlan, NormalizeResult, bool)>, AdapterError> {
        if client.hello().dialect != "datafusion" {
            return Err(AdapterError::Client(ClientError::DialectMismatch {
                expected: "datafusion".to_owned(),
                got: client.hello().dialect.clone(),
            }));
        }
        // `sqlemma`'s `Plan` IR has bag semantics (so `limitNoneZero` drops `Sort` with
        // `fetch = None`), whereas a root `LogicalPlan::Sort` in DataFusion defines the query's
        // observable output order (`Query.order` in `SPEC.md` §4.2). Preserve a root `Sort`
        // (without `fetch`) outside the bag-valued plan and optimize its input.
        let (root_sort, target_plan) = if let LogicalPlan::Sort(sort) = plan
            && sort.fetch.is_none()
        {
            (Some(sort), sort.input.as_ref())
        } else {
            (None, plan)
        };

        let mut ctx = TranslationContext::new();
        let (plan_json, constraints) = match lower_plan(&mut ctx, target_plan) {
            Ok(pair) => pair,
            Err(AdapterError::UnsupportedType(_) | AdapterError::UnsupportedExpr(_)) => {
                return Ok(None);
            }
            Err(err) => return Err(err),
        };

        let norm = client.normalize(&constraints, &plan_json, level, fuel)?;

        if norm.trace.is_empty() || norm.plan == plan_json {
            return Ok(Some((plan.clone(), norm, false)));
        }

        let rebuilt_inner = match reconstruct_plan(&ctx, &norm.plan, target_plan.schema().as_ref())
        {
            Ok(p) => p,
            Err(AdapterError::UnrepresentablePlan(_)) => return Ok(None),
            Err(err) => return Err(err),
        };
        let rebuilt = match root_sort {
            Some(sort) => LogicalPlan::Sort(Sort {
                expr: sort.expr.clone(),
                input: Arc::new(rebuilt_inner),
                fetch: sort.fetch,
            }),
            None => rebuilt_inner,
        };
        Ok(Some((rebuilt, norm, true)))
    }

    /// Shared optimization pipeline returning `Ok(None)` when the plan contains an unsupported
    /// Arrow type or correlated expression, or `Ok(Some((plan, norm, changed)))` otherwise.
    fn optimize_core(
        &self,
        plan: &LogicalPlan,
    ) -> Result<Option<(LogicalPlan, NormalizeResult, bool)>, AdapterError> {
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
        Ok(self
            .optimize_core(plan)?
            .map(|(rebuilt, norm, _changed)| (rebuilt, norm)))
    }
}

impl OptimizerRule for SqlemmaOptimizerRule {
    #[allow(clippy::unnecessary_literal_bound)]
    fn name(&self) -> &str {
        "sqlemma_verified_optimizer"
    }

    fn rewrite(
        &self,
        plan: LogicalPlan,
        _config: &dyn OptimizerConfig,
    ) -> DfResult<Transformed<LogicalPlan>> {
        match self.optimize_core(&plan) {
            Ok(Some((rebuilt, _norm, true))) => Ok(Transformed::yes(rebuilt)),
            Ok(Some((_, _, false)) | None) => Ok(Transformed::no(plan)),
            Err(AdapterError::DataFusion(err)) => Err(err),
            Err(err) => Err(DataFusionError::External(Box::new(err))),
        }
    }
}
