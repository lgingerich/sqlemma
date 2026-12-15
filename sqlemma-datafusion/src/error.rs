use thiserror::Error;

/// Errors returned by the `sqlemma-datafusion` translator, optimizer rule, and validator.
#[derive(Debug, Error)]
pub enum AdapterError {
    /// An Arrow `DataType` is not modeled in `sqlemma`'s `DataFusion` dialect.
    #[error("unsupported Arrow data type: {0}")]
    UnsupportedType(String),

    /// A `DataFusion` `Expr` construct cannot be lowered or reconstructed.
    #[error("unsupported expression construct: {0}")]
    UnsupportedExpr(String),

    /// `sqlemma` emitted a valid IR node that `DataFusion`'s `LogicalPlan` cannot represent
    /// directly (for example an un-decorrelated `depJoin` or `single` join).
    #[error("unrepresentable sqlemma plan in DataFusion: {0}")]
    UnrepresentablePlan(String),

    /// A schema mismatch occurred during lowering or reconstruction.
    #[error("schema mismatch: {0}")]
    SchemaMismatch(String),

    /// Failed to reconstruct a `DataFusion` `LogicalPlan` from `sqlemma`'s `PlanJson`.
    #[error("plan reconstruction error: {0}")]
    Reconstruction(String),

    /// Error communicating with `sqlemma-api` via `sqlemma-client`.
    #[error(transparent)]
    Client(#[from] sqlemma_client::ClientError),

    /// Error returned by Apache `DataFusion`.
    #[error(transparent)]
    DataFusion(#[from] datafusion::error::DataFusionError),
}
