//! Apache `DataFusion` adapter for `sqlemma`'s verified SQL optimizer and equivalence checker.
//!
//! This crate bridges `DataFusion`'s [`LogicalPlan`](datafusion::logical_expr::LogicalPlan) and
//! [`Expr`](datafusion::logical_expr::Expr) to `sqlemma-api --dialect datafusion` via
//! [`sqlemma_client`]:
//!
//! - [`lower_plan`] / [`reconstruct_plan`] / [`TranslationContext`] — bidirectional translator
//!   preserving `DataFusion` table sources, schemas, qualifiers, and wrapping unmodeled operators
//!   and UDFs as `opaquePlan` / `opaqueOp` barriers.
//! - [`SqlemmaOptimizerRule`] — an implementation of `DataFusion`'s
//!   [`OptimizerRule`](datafusion::optimizer::OptimizerRule) backed by `sqlemma`'s verified
//!   normalizer.
//! - [`TranslationValidator`] — Pattern B translation validation certifying equivalence of
//!   `(before, after)` `DataFusion` logical plans via `checkEquiv`.

mod error;
#[cfg(any(test, feature = "fuzz"))]
pub mod fuzz;
mod optimizer;
mod translate;
mod validator;

pub use error::AdapterError;
pub use optimizer::SqlemmaOptimizerRule;
pub use sqlemma_client::{EquivResult, Guarantee, NormalizeResult, TraceStep};
pub use translate::{TranslationContext, arrow_to_wire_ty, lower_plan, reconstruct_plan};
pub use validator::{TranslationValidator, ValidationReport};
