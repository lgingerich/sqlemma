use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

fn obj(entries: impl IntoIterator<Item = (&'static str, Value)>) -> Value {
    let mut map = Map::new();
    for (k, v) in entries {
        map.insert(k.to_owned(), v);
    }
    Value::Object(map)
}

/// Wire protocol version spoken by `sqlemma-api` (`Api/Protocol.lean`).
pub const API_VERSION: u64 = 1;

/// Semantic guarantee certified by a rewrite rule or normalizer pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Guarantee {
    /// Full bag equivalence across all databases and valuations.
    Equiv,
    /// Refinement of nondeterministic outcomes.
    Refines,
    /// Refinement that may also eliminate runtime errors.
    RefinesRemoveErr,
}

/// Functional category of a catalog rewrite rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum RuleGroup {
    /// Always-beneficial simplifications (Boolean, dead code, identity).
    AlwaysWin,
    /// Join commutation and association.
    JoinReorder,
    /// Filter splitting, merging, and pushdown.
    FilterPlacement,
    /// Subquery and dependent-join decorrelation.
    Decorrelate,
    /// Outer-to-inner join conversion and join elimination.
    OuterToInner,
    /// Set-operation algebra (`UNION`, `INTERSECT`, `EXCEPT`).
    SetOp,
    /// Aggregate and `DISTINCT` simplifications.
    Aggregate,
    /// `LIMIT` / `OFFSET` pushdown and simplification.
    Limit,
}

/// One step down from a plan node to one of its child plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Step {
    /// Single input of `filter`, `project`, `distinct`, `limit`, `aggregate`, or `window`.
    Input,
    /// Left input of `join`, `setOp`, or `depJoin`.
    Left,
    /// Right input of `join`, `setOp`, or `depJoin`.
    Right,
    /// Bound plan of `letRel` or base plan of `letRec`.
    Bound,
    /// Recursive step plan of `letRec`.
    Step,
    /// Body plan of `letRel` or `letRec`.
    Body,
    /// Zero-based child input `N` of an `opaquePlan`.
    Child(usize),
}

/// Path from the root of a plan to a target sub-plan node.
pub type Path = Vec<Step>;

/// A base table descriptor (`name` + column type names).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Table {
    /// Table name.
    pub name: String,
    /// Ordered column type names (canonical type names for the active dialect).
    pub schema: Vec<String>,
}

impl Table {
    /// Construct a `Table` from string slices.
    pub fn new(name: impl Into<String>, schema: &[&str]) -> Self {
        Self {
            name: name.into(),
            schema: schema.iter().map(|s| (*s).to_owned()).collect(),
        }
    }
}

/// Schema constraint asserted on the database (`M ⊨ C`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Constraint {
    /// Column `col` of `table` is never `NULL`.
    NotNull {
        /// Target table.
        table: Table,
        /// Zero-based column index.
        col: usize,
    },
    /// Columns `cols` of `table` are unique.
    #[serde(rename_all = "camelCase")]
    Unique {
        /// Target table.
        table: Table,
        /// Zero-based column indices.
        cols: Vec<usize>,
        /// Whether `NULL` values are treated as equal (`NULLS NOT DISTINCT`).
        nulls_not_distinct: bool,
    },
    /// Columns `cols` of `table` form a primary key (unique and non-`NULL`).
    PrimaryKey {
        /// Target table.
        table: Table,
        /// Zero-based column indices.
        cols: Vec<usize>,
    },
    /// Foreign key from `child(child_cols)` to `parent(parent_cols)`.
    #[serde(rename_all = "camelCase")]
    ForeignKey {
        /// Referencing table.
        child: Table,
        /// Referenced table.
        parent: Table,
        /// Zero-based column indices in `child`.
        child_cols: Vec<usize>,
        /// Zero-based column indices in `parent`.
        parent_cols: Vec<usize>,
    },
}

/// Descriptor for an opaque scalar operator (`Expr.opaqueOp`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpaqueOpDesc {
    /// Operator name preserved losslessly by `sqlemma`.
    pub name: String,
    /// Opaque engine metadata payload preserved losslessly.
    pub payload: String,
    /// Canonical argument types for the active dialect.
    pub args: Vec<String>,
    /// Canonical return type for the active dialect.
    pub ret: String,
    /// True if the operator never raises a runtime error.
    pub error_free: bool,
    /// True if any `NULL` argument forces a `NULL` result.
    pub strict: bool,
    /// True if equal inputs always yield the same output.
    pub deterministic: bool,
}

/// Descriptor for an opaque relational operator (`Plan.opaquePlan`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpaquePlanDesc {
    /// Operator name preserved losslessly by `sqlemma`.
    pub name: String,
    /// Opaque engine metadata payload preserved losslessly.
    pub payload: String,
    /// Expected input schemas (one per child plan).
    pub ins: Vec<Vec<String>>,
    /// Output schema.
    pub out: Vec<String>,
    /// True if the operator never raises a runtime error when its inputs do not.
    pub error_free: bool,
    /// True if equal input bags always yield the same output bag.
    pub deterministic: bool,
}

/// A serialized typed IR plan (`Api/Codec.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct PlanJson(pub Value);

impl PlanJson {
    /// Wrap a raw JSON value as a `PlanJson`.
    pub fn new(value: Value) -> Self {
        Self(value)
    }

    /// Borrow the underlying JSON value.
    pub fn as_value(&self) -> &Value {
        &self.0
    }

    /// Unwrap the underlying JSON value.
    pub fn into_value(self) -> Value {
        self.0
    }

    /// Build a `scan` plan node.
    pub fn scan(table: &Table) -> Self {
        Self(json!({ "scan": table }))
    }

    /// Build a `filter` plan node.
    pub fn filter(input: Self, pred: Value) -> Self {
        Self(obj([("filter", obj([("input", input.0), ("pred", pred)]))]))
    }

    /// Build a `project` plan node.
    pub fn project(input: Self, exprs: Vec<Value>) -> Self {
        Self(obj([(
            "project",
            obj([("input", input.0), ("exprs", Value::Array(exprs))]),
        )]))
    }

    /// Build a `distinct` plan node.
    pub fn distinct(input: Self) -> Self {
        Self(obj([("distinct", input.0)]))
    }

    /// Build a `join` plan node (`kind`: `"inner"`, `"left"`, `"full"`, etc.).
    pub fn join(kind: &str, left: Self, right: Self, cond: Value) -> Self {
        Self(obj([(
            "join",
            obj([
                ("kind", Value::String(kind.to_owned())),
                ("left", left.0),
                ("right", right.0),
                ("cond", cond),
            ]),
        )]))
    }

    /// Build an `opaquePlan` node wrapping zero or more child plans.
    pub fn opaque_plan(op: &OpaquePlanDesc, inputs: Vec<Self>) -> Self {
        let raw_inputs: Vec<Value> = inputs.into_iter().map(Self::into_value).collect();
        Self(obj([(
            "opaquePlan",
            obj([("op", json!(op)), ("inputs", Value::Array(raw_inputs))]),
        )]))
    }
}

/// Expression JSON builders matching `Api/Codec.lean`.
pub mod expr {
    use serde_json::{Value, json};

    use super::{OpaqueOpDesc, obj};

    /// Reference a column at binding `depth` and zero-based column index `col`.
    pub fn var(depth: usize, col: usize) -> Value {
        json!({ "var": { "depth": depth, "col": col } })
    }

    /// Dialect-polymorphic typed literal (`Value::Null` encodes SQL `NULL`).
    pub fn lit(ty: &str, value: Value) -> Value {
        obj([(
            "lit",
            obj([("ty", Value::String(ty.to_owned())), ("value", value)]),
        )])
    }

    /// Boolean literal (`None` encodes SQL `NULL`).
    pub fn lit_bool(value: Option<bool>) -> Value {
        json!({ "lit": { "ty": "bool", "value": value } })
    }

    /// 64-bit integer (`int`) literal (`None` encodes SQL `NULL`).
    pub fn lit_int(value: Option<i64>) -> Value {
        json!({ "lit": { "ty": "int", "value": value } })
    }

    /// 32-bit integer (`int4`) literal (`None` encodes SQL `NULL`).
    pub fn lit_int4(value: Option<i32>) -> Value {
        json!({ "lit": { "ty": "int4", "value": value } })
    }

    /// Text literal (`None` encodes SQL `NULL`).
    pub fn lit_text(value: Option<&str>) -> Value {
        json!({ "lit": { "ty": "text", "value": value } })
    }

    /// Three-valued logical conjunction (`left AND right`).
    pub fn and(left: Value, right: Value) -> Value {
        obj([("and", obj([("left", left), ("right", right)]))])
    }

    /// Three-valued logical disjunction (`left OR right`).
    pub fn or(left: Value, right: Value) -> Value {
        obj([("or", obj([("left", left), ("right", right)]))])
    }

    /// Three-valued logical negation (`NOT inner`).
    pub fn not(inner: Value) -> Value {
        obj([("not", inner)])
    }

    /// SQL equality (`left = right`).
    pub fn eq(left: Value, right: Value) -> Value {
        obj([("eq", obj([("left", left), ("right", right)]))])
    }

    /// `inner IS NULL`.
    pub fn is_null(inner: Value) -> Value {
        obj([("isNull", inner)])
    }

    /// Dialect scalar operator call (`Expr.call`).
    pub fn call(op: Value, args: Vec<Value>) -> Value {
        obj([("call", obj([("op", op), ("args", Value::Array(args))]))])
    }

    /// Opaque scalar operator call (`Expr.opaqueOp`).
    pub fn opaque_op(op: &OpaqueOpDesc, args: Vec<Value>) -> Value {
        obj([(
            "opaqueOp",
            obj([("op", json!(op)), ("args", Value::Array(args))]),
        )])
    }
}

/// One recorded rewrite step emitted by `normalize` or `checkEquiv`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    /// Catalog rule name.
    pub rule: String,
    /// Path where the rule fired.
    pub path: Path,
    /// Guarantee certified by this step.
    pub guarantee: Guarantee,
}

/// One rule entry returned by `catalog`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CatalogRule {
    /// Rule name.
    pub name: String,
    /// Rule group.
    pub group: RuleGroup,
}

/// Static analyses reported alongside a normalized plan.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Analyses {
    /// True if the normalized plan is statically proved error-free.
    pub error_free: bool,
    /// True if the normalized plan is statically proved deterministic.
    pub deterministic: bool,
}

/// One candidate 1-step rewrite returned by `expand`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Move {
    /// Catalog rule name.
    pub rule: String,
    /// Rule group.
    pub group: RuleGroup,
    /// Path where the rule fired.
    pub path: Path,
    /// Rewritten plan.
    pub plan: PlanJson,
    /// Guarantee certified by this move.
    pub guarantee: Guarantee,
}

/// Verdict returned by `verifyTrace`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "camelCase")]
pub enum VerifyVerdict {
    /// Every step replayed cleanly and reached `after`.
    Certified {
        /// Combined guarantee across all trace steps.
        guarantee: Guarantee,
    },
    /// Replay failed at `step` (0-based; `trace.len()` if final plans differ).
    Failed {
        /// Step index where verification failed.
        step: usize,
        /// Diagnostic reason from `sqlemma-api`.
        reason: String,
    },
}

/// Outcome returned by `applyAt`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "camelCase")]
pub enum ApplyOutcome {
    /// Rule matched and produced a rewritten plan.
    Applied {
        /// Rewritten plan.
        plan: PlanJson,
        /// Guarantee certified by the rule.
        guarantee: Guarantee,
    },
    /// Rule did not match at the target node.
    NoMatch,
    /// Path did not address a valid sub-plan node.
    BadPath,
}

/// Outcome of syntactic equivalence checking (`checkEquiv`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EquivResult {
    /// Both plans normalized to the same plan under `.equiv`.
    Equal,
    /// Plans did not normalize to the same plan (may still be equivalent).
    Unknown,
}

/// Server metadata returned by `hello`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct HelloInfo {
    /// Wire protocol version.
    pub api_version: u64,
    /// SQL dialect name (e.g. `"postgres"` or `"datafusion"`).
    pub dialect: String,
    /// Number of verified rules in the catalog.
    pub rule_count: usize,
}

/// Result returned by `normalize`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalizeResult {
    /// Normalized plan.
    pub plan: PlanJson,
    /// Combined guarantee certified across the trace.
    pub guarantee: Guarantee,
    /// Sequence of verified rewrite steps applied.
    pub trace: Vec<TraceStep>,
    /// Static analyses on the normalized plan.
    pub analyses: Analyses,
}

/// Result returned by `checkEquiv`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CheckEquivResult {
    /// Equivalence verdict (`Equal` or `Unknown`).
    pub result: EquivResult,
    /// Normalization trace applied to `planA`.
    pub trace_a: Vec<TraceStep>,
    /// Normalization trace applied to `planB`.
    pub trace_b: Vec<TraceStep>,
}

/// A base table together with its concrete rows for execution (`exec`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableData {
    /// Table name.
    pub name: String,
    /// Ordered column type names (canonical type names for the active dialect).
    pub schema: Vec<String>,
    /// Concrete rows, each encoded as a JSON array of dialect values matching `schema`.
    pub rows: Vec<Vec<Value>>,
}

/// Outcome returned by `exec`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "camelCase")]
pub enum ExecOutcome {
    /// Execution succeeded and produced `rows`.
    #[serde(rename_all = "camelCase")]
    Ok {
        /// Output rows, each encoded as a JSON array of dialect values.
        rows: Vec<Vec<Value>>,
        /// True if the executed plan is statically proved error-free.
        error_free: bool,
    },
    /// Execution raised a SQL runtime error (`ExecErr.sql`).
    #[serde(rename_all = "camelCase")]
    RuntimeError {
        /// True if the executed plan is statically proved error-free.
        error_free: bool,
    },
    /// Execution exhausted the recursive CTE iteration budget (`ExecErr.outOfFuel`).
    #[serde(rename_all = "camelCase")]
    OutOfFuel {
        /// True if the executed plan is statically proved error-free.
        error_free: bool,
    },
    /// Execution encountered an uninterpreted opaque operator (`ExecErr.opaqueOp`).
    #[serde(rename_all = "camelCase")]
    OpaqueOp {
        /// True if the executed plan is statically proved error-free.
        error_free: bool,
    },
}
