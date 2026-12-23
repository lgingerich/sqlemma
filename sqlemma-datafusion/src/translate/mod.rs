mod lower_expr;
mod lower_plan;
mod reconstruct;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use datafusion::arrow::datatypes::{DataType, TimeUnit};
use datafusion::common::{Column, DFSchema, TableReference};
use datafusion::logical_expr::{Cast, EmptyRelation, Expr, LogicalPlan, Projection, TableScan};
use serde_json::{Map, Value, json};
use sqlemma_client::{Constraint, PlanJson};

use crate::error::AdapterError;

pub(crate) const PLACEHOLDER_PREFIX: &str = "__sqlemma_arg_";

/// Stored template for an opaque scalar expression (`Expr.opaqueOp`).
#[derive(Clone, Debug)]
pub(crate) struct OpaqueExprEntry {
    pub(crate) template: Expr,
}

/// Stored template for an opaque relational plan (`Plan.opaquePlan`).
#[derive(Clone, Debug)]
pub(crate) struct OpaquePlanEntry {
    pub(crate) template: LogicalPlan,
}

/// Side table preserving `DataFusion` metadata across a `LogicalPlan` ↔ `PlanJson` round-trip.
///
/// A single `TranslationContext` can also be shared across two `lower_plan` calls (for example in
/// [`crate::TranslationValidator`]) so identical table scans and opaque nodes receive identical
/// identifiers in `sqlemma`'s IR.
#[derive(Clone, Debug, Default)]
pub struct TranslationContext {
    pub(crate) table_scans: HashMap<String, TableScan>,
    pub(crate) opaque_plans: Vec<OpaquePlanEntry>,
    opaque_plan_index: HashMap<String, usize>,
    pub(crate) opaque_exprs: Vec<OpaqueExprEntry>,
    opaque_expr_index: HashMap<String, usize>,
}

impl TranslationContext {
    /// Create an empty translation context.
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn register_table_scan(
        &mut self,
        scan: &TableScan,
        schema_types: &[String],
    ) -> Result<String, AdapterError> {
        let key = table_scan_key(scan);
        if let Some(existing) = self.table_scans.get(&key) {
            let existing_types = df_schema_to_wire(existing.projected_schema.as_ref())?;
            let arrow_types_match = existing.projected_schema.fields().len()
                == scan.projected_schema.fields().len()
                && existing
                    .projected_schema
                    .fields()
                    .iter()
                    .zip(scan.projected_schema.fields().iter())
                    .all(|(ef, sf)| {
                        ef.data_type() == sf.data_type() && ef.is_nullable() == sf.is_nullable()
                    })
                && existing.source.constraints() == scan.source.constraints();
            if existing_types != schema_types || !arrow_types_match {
                return Err(AdapterError::SchemaMismatch(format!(
                    "table scan `{key}` registered with conflicting schemas"
                )));
            }
        } else {
            self.table_scans.insert(key.clone(), scan.clone());
        }
        Ok(key)
    }

    pub(crate) fn register_opaque_plan(
        &mut self,
        dedup_key: String,
        template: LogicalPlan,
    ) -> usize {
        if let Some(&id) = self.opaque_plan_index.get(&dedup_key) {
            return id;
        }
        let id = self.opaque_plans.len();
        self.opaque_plans.push(OpaquePlanEntry { template });
        self.opaque_plan_index.insert(dedup_key, id);
        id
    }

    pub(crate) fn register_opaque_expr(&mut self, dedup_key: String, template: Expr) -> usize {
        if let Some(&id) = self.opaque_expr_index.get(&dedup_key) {
            return id;
        }
        let id = self.opaque_exprs.len();
        self.opaque_exprs.push(OpaqueExprEntry { template });
        self.opaque_expr_index.insert(dedup_key, id);
        id
    }
}

/// A single binding frame in `sqlemma`'s `Ctx D` during lowering.
#[derive(Clone, Debug)]
pub(crate) enum ScopeEntry {
    /// A row frame bound by `Filter`, `Project`, `Join`, `Quant`, or `DepJoin`.
    Row { schema: DFSchema, col_offset: usize },
    /// A materialized CTE bound by `letRel`.
    MaterializedCte { id: u64 },
    /// A recursive CTE worktable bound by `letRec`.
    RecursiveCte { name: String },
}

#[derive(Clone, Debug)]
struct ScopeFrame {
    entry: ScopeEntry,
    prev_min_outer_depth: usize,
}

/// Active binding stack mirroring `sqlemma`'s `Ctx D` (`Binding.row` / `Binding.rel`).
#[derive(Clone, Debug)]
pub(crate) struct LoweringScope {
    frames: Vec<ScopeFrame>,
    /// Minimum depth at which `OuterReferenceColumn` is resolved (`1` when a local row frame is
    /// pushed at depth 0; `0` inside `Plan.values`, which evaluates in `Γ` without pushing a row).
    min_outer_depth: usize,
}

impl Default for LoweringScope {
    fn default() -> Self {
        Self {
            frames: Vec::new(),
            min_outer_depth: 1,
        }
    }
}

impl LoweringScope {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn push_row(&mut self, schema: DFSchema, col_offset: usize) {
        self.frames.push(ScopeFrame {
            entry: ScopeEntry::Row { schema, col_offset },
            prev_min_outer_depth: self.min_outer_depth,
        });
        self.min_outer_depth = 1;
    }

    pub(crate) fn push_mat_cte(&mut self, id: u64) {
        self.frames.push(ScopeFrame {
            entry: ScopeEntry::MaterializedCte { id },
            prev_min_outer_depth: self.min_outer_depth,
        });
    }

    pub(crate) fn push_rec_cte(&mut self, name: String) {
        self.frames.push(ScopeFrame {
            entry: ScopeEntry::RecursiveCte { name },
            prev_min_outer_depth: self.min_outer_depth,
        });
    }

    pub(crate) fn pop(&mut self) {
        let popped = self.frames.pop();
        debug_assert!(popped.is_some(), "LoweringScope push/pop imbalance");
        if let Some(frame) = popped {
            self.min_outer_depth = frame.prev_min_outer_depth;
        }
    }

    /// Override `min_outer_depth` (e.g. `0` for `Plan.values`) and return the previous value.
    pub(crate) fn set_min_outer_depth(&mut self, depth: usize) -> usize {
        std::mem::replace(&mut self.min_outer_depth, depth)
    }

    /// Resolve an `OuterReferenceColumn` against enclosing row frames (starting at
    /// `self.min_outer_depth`), returning `(depth, col_idx)`.
    pub(crate) fn resolve_outer_col(&self, col: &Column) -> Option<(usize, usize)> {
        let len = self.frames.len();
        if len <= self.min_outer_depth {
            return None;
        }
        for pos in (0..len - self.min_outer_depth).rev() {
            if let Some(ScopeFrame {
                entry: ScopeEntry::Row { schema, col_offset },
                ..
            }) = self.frames.get(pos)
                && let Ok(idx) = schema.index_of_column(col)
            {
                let depth = (len - 1) - pos;
                return Some((depth, col_offset + idx));
            }
        }
        None
    }

    /// Resolve a `MaterializedCteScan` id to its `relRef` depth.
    pub(crate) fn resolve_mat_cte(&self, target_id: u64) -> Option<usize> {
        let len = self.frames.len();
        for pos in (0..len).rev() {
            if let Some(ScopeFrame {
                entry: ScopeEntry::MaterializedCte { id },
                ..
            }) = self.frames.get(pos)
                && *id == target_id
            {
                return Some((len - 1) - pos);
            }
        }
        None
    }

    /// Resolve a `CteWorkTable` name to its `relRef` depth.
    pub(crate) fn resolve_rec_cte(&self, target_name: &str) -> Option<usize> {
        let len = self.frames.len();
        for pos in (0..len).rev() {
            if let Some(ScopeFrame {
                entry: ScopeEntry::RecursiveCte { name },
                ..
            }) = self.frames.get(pos)
                && name == target_name
            {
                return Some((len - 1) - pos);
            }
        }
        None
    }
}

/// Shift all free `var.depth` and `relRef` indices `>= cutoff` in an IR JSON value by `+delta`.
#[allow(clippy::too_many_lines)]
pub(crate) fn shift_ir_depth(v: &Value, cutoff: usize, delta: usize) -> Value {
    if delta == 0 {
        return v.clone();
    }
    let Some(obj) = v.as_object() else {
        return v.clone();
    };
    if obj.len() != 1 {
        return v.clone();
    }
    let Some((tag, body)) = obj.iter().next() else {
        return v.clone();
    };
    match tag.as_str() {
        "var" => {
            if let Some(m) = body.as_object()
                && let Some(d) = m.get("depth").and_then(Value::as_u64)
                && let Ok(du) = usize::try_from(d)
                && let Some(c) = m.get("col")
            {
                let new_d = if du >= cutoff { du + delta } else { du };
                return json!({ "var": { "depth": new_d, "col": c } });
            }
            v.clone()
        }
        "relRef" => {
            if let Some(d) = body.as_u64()
                && let Ok(du) = usize::try_from(d)
            {
                let new_d = if du >= cutoff { du + delta } else { du };
                return json!({ "relRef": new_d });
            }
            v.clone()
        }
        "not" | "isNull" | "distinct" => {
            json!({ tag: shift_ir_depth(body, cutoff, delta) })
        }
        "and" | "or" | "eq" | "notDistinct" => {
            if let Some(m) = body.as_object()
                && let (Some(l), Some(r)) = (m.get("left"), m.get("right"))
            {
                return json!({ tag: {
                    "left": shift_ir_depth(l, cutoff, delta),
                    "right": shift_ir_depth(r, cutoff, delta),
                }});
            }
            v.clone()
        }
        "ite" => {
            if let Some(m) = body.as_object()
                && let (Some(c), Some(t), Some(e)) = (m.get("cond"), m.get("then"), m.get("else"))
            {
                return json!({ "ite": {
                    "cond": shift_ir_depth(c, cutoff, delta),
                    "then": shift_ir_depth(t, cutoff, delta),
                    "else": shift_ir_depth(e, cutoff, delta),
                }});
            }
            v.clone()
        }
        "coalesce" => {
            if let Some(m) = body.as_object()
                && let (Some(f), Some(s)) = (m.get("first"), m.get("second"))
            {
                return json!({ "coalesce": {
                    "first": shift_ir_depth(f, cutoff, delta),
                    "second": shift_ir_depth(s, cutoff, delta),
                }});
            }
            v.clone()
        }
        "call" | "opaqueOp" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(args)) =
                    (m.get("op"), m.get("args").and_then(Value::as_array))
            {
                let new_args: Vec<Value> = args
                    .iter()
                    .map(|a| shift_ir_depth(a, cutoff, delta))
                    .collect();
                return json!({ tag: { "op": op, "args": new_args } });
            }
            v.clone()
        }
        "scalar" => {
            if let Some(m) = body.as_object()
                && let (Some(mode), Some(plan)) = (m.get("mode"), m.get("plan"))
            {
                return json!({ "scalar": {
                    "mode": mode,
                    "plan": shift_ir_depth(plan, cutoff, delta),
                }});
            }
            v.clone()
        }
        "quant" => {
            if let Some(m) = body.as_object()
                && let (Some(q), Some(plan), Some(pred)) =
                    (m.get("quant"), m.get("plan"), m.get("pred"))
            {
                return json!({ "quant": {
                    "quant": q,
                    "plan": shift_ir_depth(plan, cutoff, delta),
                    "pred": shift_ir_depth(pred, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "filter" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(pred)) = (m.get("input"), m.get("pred"))
            {
                return json!({ "filter": {
                    "input": shift_ir_depth(input, cutoff, delta),
                    "pred": shift_ir_depth(pred, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "project" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(exprs)) =
                    (m.get("input"), m.get("exprs").and_then(Value::as_array))
            {
                let new_exprs: Vec<Value> = exprs
                    .iter()
                    .map(|e| shift_ir_depth(e, cutoff + 1, delta))
                    .collect();
                return json!({ "project": {
                    "input": shift_ir_depth(input, cutoff, delta),
                    "exprs": new_exprs,
                }});
            }
            v.clone()
        }
        "join" => {
            if let Some(m) = body.as_object()
                && let (Some(kind), Some(l), Some(r), Some(c)) =
                    (m.get("kind"), m.get("left"), m.get("right"), m.get("cond"))
            {
                return json!({ "join": {
                    "kind": kind,
                    "left": shift_ir_depth(l, cutoff, delta),
                    "right": shift_ir_depth(r, cutoff, delta),
                    "cond": shift_ir_depth(c, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "depJoin" => {
            if let Some(m) = body.as_object()
                && let (Some(kind), Some(l), Some(r), Some(c)) =
                    (m.get("kind"), m.get("left"), m.get("right"), m.get("cond"))
            {
                return json!({ "depJoin": {
                    "kind": kind,
                    "left": shift_ir_depth(l, cutoff, delta),
                    "right": shift_ir_depth(r, cutoff + 1, delta),
                    "cond": shift_ir_depth(c, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "setOp" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(all), Some(l), Some(r)) =
                    (m.get("op"), m.get("all"), m.get("left"), m.get("right"))
            {
                return json!({ "setOp": {
                    "op": op,
                    "all": all,
                    "left": shift_ir_depth(l, cutoff, delta),
                    "right": shift_ir_depth(r, cutoff, delta),
                }});
            }
            v.clone()
        }
        "limit" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(order), Some(fetch), Some(offset)) = (
                    m.get("input"),
                    m.get("order"),
                    m.get("fetch"),
                    m.get("offset"),
                )
            {
                return json!({ "limit": {
                    "input": shift_ir_depth(input, cutoff, delta),
                    "order": order,
                    "fetch": fetch,
                    "offset": offset,
                }});
            }
            v.clone()
        }
        "aggregate" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(group), Some(aggs)) =
                    (m.get("input"), m.get("group"), m.get("aggs"))
            {
                return json!({ "aggregate": {
                    "input": shift_ir_depth(input, cutoff, delta),
                    "group": group,
                    "aggs": aggs,
                }});
            }
            v.clone()
        }
        "window" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(calls)) = (m.get("input"), m.get("calls"))
            {
                return json!({ "window": {
                    "input": shift_ir_depth(input, cutoff, delta),
                    "calls": calls,
                }});
            }
            v.clone()
        }
        "values" => {
            if let Some(m) = body.as_object()
                && let (Some(schema), Some(rows)) =
                    (m.get("schema"), m.get("rows").and_then(Value::as_array))
            {
                let new_rows: Vec<Value> = rows
                    .iter()
                    .map(|r| {
                        r.as_array().map_or_else(
                            || r.clone(),
                            |cells| {
                                Value::Array(
                                    cells
                                        .iter()
                                        .map(|c| shift_ir_depth(c, cutoff, delta))
                                        .collect(),
                                )
                            },
                        )
                    })
                    .collect();
                return json!({ "values": { "schema": schema, "rows": new_rows } });
            }
            v.clone()
        }
        "letRel" => {
            if let Some(m) = body.as_object()
                && let (Some(bound), Some(b)) = (m.get("bound"), m.get("body"))
            {
                return json!({ "letRel": {
                    "bound": shift_ir_depth(bound, cutoff, delta),
                    "body": shift_ir_depth(b, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "letRec" => {
            if let Some(m) = body.as_object()
                && let (Some(all), Some(base), Some(step), Some(b)) =
                    (m.get("all"), m.get("base"), m.get("step"), m.get("body"))
            {
                return json!({ "letRec": {
                    "all": all,
                    "base": shift_ir_depth(base, cutoff, delta),
                    "step": shift_ir_depth(step, cutoff + 1, delta),
                    "body": shift_ir_depth(b, cutoff + 1, delta),
                }});
            }
            v.clone()
        }
        "opaquePlan" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(inputs)) =
                    (m.get("op"), m.get("inputs").and_then(Value::as_array))
            {
                let new_inputs: Vec<Value> = inputs
                    .iter()
                    .map(|p| shift_ir_depth(p, cutoff, delta))
                    .collect();
                return json!({ "opaquePlan": { "op": op, "inputs": new_inputs } });
            }
            v.clone()
        }
        _ => v.clone(),
    }
}

/// Unshift all free `var.depth` and `relRef` indices `> cutoff` in an IR JSON value by `-1`.
///
/// Returns `None` if any free `var.depth` or `relRef` equals `cutoff` (i.e. references the frame
/// being removed, such as a quantified subquery's own columns).
#[allow(clippy::too_many_lines)]
pub(crate) fn unshift_ir_depth(v: &Value, cutoff: usize) -> Option<Value> {
    let Some(obj) = v.as_object() else {
        return Some(v.clone());
    };
    if obj.len() != 1 {
        return Some(v.clone());
    }
    let Some((tag, body)) = obj.iter().next() else {
        return Some(v.clone());
    };
    match tag.as_str() {
        "var" => {
            if let Some(m) = body.as_object()
                && let Some(d) = m.get("depth").and_then(Value::as_u64)
                && let Ok(du) = usize::try_from(d)
                && let Some(c) = m.get("col")
            {
                if du == cutoff {
                    return None;
                }
                let new_d = if du > cutoff { du - 1 } else { du };
                return Some(json!({ "var": { "depth": new_d, "col": c } }));
            }
            Some(v.clone())
        }
        "relRef" => {
            if let Some(d) = body.as_u64()
                && let Ok(du) = usize::try_from(d)
            {
                if du == cutoff {
                    return None;
                }
                let new_d = if du > cutoff { du - 1 } else { du };
                return Some(json!({ "relRef": new_d }));
            }
            Some(v.clone())
        }
        "not" | "isNull" | "distinct" => Some(json!({ tag: unshift_ir_depth(body, cutoff)? })),
        "and" | "or" | "eq" | "notDistinct" => {
            if let Some(m) = body.as_object()
                && let (Some(l), Some(r)) = (m.get("left"), m.get("right"))
            {
                return Some(json!({ tag: {
                    "left": unshift_ir_depth(l, cutoff)?,
                    "right": unshift_ir_depth(r, cutoff)?,
                }}));
            }
            Some(v.clone())
        }
        "ite" => {
            if let Some(m) = body.as_object()
                && let (Some(c), Some(t), Some(e)) = (m.get("cond"), m.get("then"), m.get("else"))
            {
                return Some(json!({ "ite": {
                    "cond": unshift_ir_depth(c, cutoff)?,
                    "then": unshift_ir_depth(t, cutoff)?,
                    "else": unshift_ir_depth(e, cutoff)?,
                }}));
            }
            Some(v.clone())
        }
        "coalesce" => {
            if let Some(m) = body.as_object()
                && let (Some(f), Some(s)) = (m.get("first"), m.get("second"))
            {
                return Some(json!({ "coalesce": {
                    "first": unshift_ir_depth(f, cutoff)?,
                    "second": unshift_ir_depth(s, cutoff)?,
                }}));
            }
            Some(v.clone())
        }
        "call" | "opaqueOp" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(args)) =
                    (m.get("op"), m.get("args").and_then(Value::as_array))
            {
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    new_args.push(unshift_ir_depth(a, cutoff)?);
                }
                return Some(json!({ tag: { "op": op, "args": new_args } }));
            }
            Some(v.clone())
        }
        "scalar" => {
            if let Some(m) = body.as_object()
                && let (Some(mode), Some(plan)) = (m.get("mode"), m.get("plan"))
            {
                return Some(json!({ "scalar": {
                    "mode": mode,
                    "plan": unshift_ir_depth(plan, cutoff)?,
                }}));
            }
            Some(v.clone())
        }
        "quant" => {
            if let Some(m) = body.as_object()
                && let (Some(q), Some(plan), Some(pred)) =
                    (m.get("quant"), m.get("plan"), m.get("pred"))
            {
                return Some(json!({ "quant": {
                    "quant": q,
                    "plan": unshift_ir_depth(plan, cutoff)?,
                    "pred": unshift_ir_depth(pred, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "filter" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(pred)) = (m.get("input"), m.get("pred"))
            {
                return Some(json!({ "filter": {
                    "input": unshift_ir_depth(input, cutoff)?,
                    "pred": unshift_ir_depth(pred, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "project" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(exprs)) =
                    (m.get("input"), m.get("exprs").and_then(Value::as_array))
            {
                let mut new_exprs = Vec::with_capacity(exprs.len());
                for e in exprs {
                    new_exprs.push(unshift_ir_depth(e, cutoff + 1)?);
                }
                return Some(json!({ "project": {
                    "input": unshift_ir_depth(input, cutoff)?,
                    "exprs": new_exprs,
                }}));
            }
            Some(v.clone())
        }
        "join" => {
            if let Some(m) = body.as_object()
                && let (Some(kind), Some(l), Some(r), Some(c)) =
                    (m.get("kind"), m.get("left"), m.get("right"), m.get("cond"))
            {
                return Some(json!({ "join": {
                    "kind": kind,
                    "left": unshift_ir_depth(l, cutoff)?,
                    "right": unshift_ir_depth(r, cutoff)?,
                    "cond": unshift_ir_depth(c, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "depJoin" => {
            if let Some(m) = body.as_object()
                && let (Some(kind), Some(l), Some(r), Some(c)) =
                    (m.get("kind"), m.get("left"), m.get("right"), m.get("cond"))
            {
                return Some(json!({ "depJoin": {
                    "kind": kind,
                    "left": unshift_ir_depth(l, cutoff)?,
                    "right": unshift_ir_depth(r, cutoff + 1)?,
                    "cond": unshift_ir_depth(c, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "setOp" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(all), Some(l), Some(r)) =
                    (m.get("op"), m.get("all"), m.get("left"), m.get("right"))
            {
                return Some(json!({ "setOp": {
                    "op": op,
                    "all": all,
                    "left": unshift_ir_depth(l, cutoff)?,
                    "right": unshift_ir_depth(r, cutoff)?,
                }}));
            }
            Some(v.clone())
        }
        "limit" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(order), Some(fetch), Some(offset)) = (
                    m.get("input"),
                    m.get("order"),
                    m.get("fetch"),
                    m.get("offset"),
                )
            {
                return Some(json!({ "limit": {
                    "input": unshift_ir_depth(input, cutoff)?,
                    "order": order,
                    "fetch": fetch,
                    "offset": offset,
                }}));
            }
            Some(v.clone())
        }
        "aggregate" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(group), Some(aggs)) =
                    (m.get("input"), m.get("group"), m.get("aggs"))
            {
                return Some(json!({ "aggregate": {
                    "input": unshift_ir_depth(input, cutoff)?,
                    "group": group,
                    "aggs": aggs,
                }}));
            }
            Some(v.clone())
        }
        "window" => {
            if let Some(m) = body.as_object()
                && let (Some(input), Some(calls)) = (m.get("input"), m.get("calls"))
            {
                return Some(json!({ "window": {
                    "input": unshift_ir_depth(input, cutoff)?,
                    "calls": calls,
                }}));
            }
            Some(v.clone())
        }
        "values" => {
            if let Some(m) = body.as_object()
                && let (Some(schema), Some(rows)) =
                    (m.get("schema"), m.get("rows").and_then(Value::as_array))
            {
                let mut new_rows = Vec::with_capacity(rows.len());
                for r in rows {
                    if let Some(cells) = r.as_array() {
                        let mut new_cells = Vec::with_capacity(cells.len());
                        for c in cells {
                            new_cells.push(unshift_ir_depth(c, cutoff)?);
                        }
                        new_rows.push(Value::Array(new_cells));
                    } else {
                        new_rows.push(r.clone());
                    }
                }
                return Some(json!({ "values": { "schema": schema, "rows": new_rows } }));
            }
            Some(v.clone())
        }
        "letRel" => {
            if let Some(m) = body.as_object()
                && let (Some(bound), Some(b)) = (m.get("bound"), m.get("body"))
            {
                return Some(json!({ "letRel": {
                    "bound": unshift_ir_depth(bound, cutoff)?,
                    "body": unshift_ir_depth(b, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "letRec" => {
            if let Some(m) = body.as_object()
                && let (Some(all), Some(base), Some(step), Some(b)) =
                    (m.get("all"), m.get("base"), m.get("step"), m.get("body"))
            {
                return Some(json!({ "letRec": {
                    "all": all,
                    "base": unshift_ir_depth(base, cutoff)?,
                    "step": unshift_ir_depth(step, cutoff + 1)?,
                    "body": unshift_ir_depth(b, cutoff + 1)?,
                }}));
            }
            Some(v.clone())
        }
        "opaquePlan" => {
            if let Some(m) = body.as_object()
                && let (Some(op), Some(inputs)) =
                    (m.get("op"), m.get("inputs").and_then(Value::as_array))
            {
                let mut new_inputs = Vec::with_capacity(inputs.len());
                for p in inputs {
                    new_inputs.push(unshift_ir_depth(p, cutoff)?);
                }
                return Some(json!({ "opaquePlan": { "op": op, "inputs": new_inputs } }));
            }
            Some(v.clone())
        }
        _ => Some(v.clone()),
    }
}

pub(crate) fn is_identity_projection(scan: &TableScan) -> bool {
    let Some(proj) = &scan.projection else {
        return true;
    };
    let n = scan.source.schema().fields().len();
    proj.len() == n && proj.iter().enumerate().all(|(i, &p)| i == p)
}

fn table_scan_key(scan: &TableScan) -> String {
    if is_identity_projection(scan) && scan.filters.is_empty() && scan.fetch.is_none() {
        scan.table_name.to_string()
    } else {
        format!(
            "{}#proj={:?}#flt={:?}#fetch={:?}",
            scan.table_name, scan.projection, scan.filters, scan.fetch
        )
    }
}

/// Map an Arrow `DataType` to its canonical `sqlemma` `DataFusion` dialect type name.
#[allow(clippy::wildcard_enum_match_arm)]
pub fn arrow_to_wire_ty(dt: &DataType) -> Result<&'static str, AdapterError> {
    match dt {
        DataType::Boolean => Ok("bool"),
        DataType::Int8 => Ok("int8"),
        DataType::Int16 => Ok("int16"),
        DataType::Int32 => Ok("int32"),
        DataType::Int64 => Ok("int64"),
        DataType::UInt8 => Ok("uint8"),
        DataType::UInt16 => Ok("uint16"),
        DataType::UInt32 => Ok("uint32"),
        DataType::UInt64 => Ok("uint64"),
        DataType::Float32 => Ok("float32"),
        DataType::Float64 => Ok("float64"),
        DataType::Utf8 | DataType::LargeUtf8 | DataType::Utf8View => Ok("utf8"),
        DataType::Decimal128(_, _) => Ok("decimal128"),
        DataType::Date32 => Ok("date32"),
        DataType::Timestamp(_, _) => Ok("timestamp"),
        other => Err(AdapterError::UnsupportedType(other.to_string())),
    }
}

pub(crate) fn wire_ty_to_arrow(ty: &str) -> Result<DataType, AdapterError> {
    match ty {
        "bool" => Ok(DataType::Boolean),
        "int8" => Ok(DataType::Int8),
        "int16" => Ok(DataType::Int16),
        "int32" => Ok(DataType::Int32),
        "int64" => Ok(DataType::Int64),
        "uint8" => Ok(DataType::UInt8),
        "uint16" => Ok(DataType::UInt16),
        "uint32" => Ok(DataType::UInt32),
        "uint64" => Ok(DataType::UInt64),
        "float32" => Ok(DataType::Float32),
        "float64" => Ok(DataType::Float64),
        "utf8" => Ok(DataType::Utf8),
        "decimal128" => Ok(DataType::Decimal128(38, 0)),
        "date32" => Ok(DataType::Date32),
        "timestamp" => Ok(DataType::Timestamp(TimeUnit::Nanosecond, None)),
        other => Err(AdapterError::Reconstruction(format!(
            "unknown DataFusion wire type `{other}`"
        ))),
    }
}

pub(crate) fn df_schema_to_wire(schema: &DFSchema) -> Result<Vec<String>, AdapterError> {
    schema
        .fields()
        .iter()
        .map(|f| arrow_to_wire_ty(f.data_type()).map(str::to_owned))
        .collect()
}

pub(crate) fn is_int_wire_ty(ty: &str) -> bool {
    matches!(
        ty,
        "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32" | "uint64"
    )
}

pub(crate) fn is_signed_int_wire_ty(ty: &str) -> bool {
    matches!(ty, "int8" | "int16" | "int32" | "int64")
}

pub(crate) fn is_float_wire_ty(ty: &str) -> bool {
    matches!(ty, "float32" | "float64")
}

/// Lower a `DataFusion` [`LogicalPlan`] into `sqlemma`'s `PlanJson` and schema [`Constraint`]s.
///
/// Unmodeled relational operators are wrapped in `opaquePlan` (with their children recursively
/// lowered so `sqlemma` can optimize above and below them), and unmodeled scalar expressions are
/// wrapped in `opaqueOp` with their column references captured in `args[]`.
pub fn lower_plan(
    ctx: &mut TranslationContext,
    plan: &LogicalPlan,
) -> Result<(PlanJson, Vec<Constraint>), AdapterError> {
    let mut constraints = Vec::new();
    let mut scope = LoweringScope::new();
    let json = lower_plan::lower_plan_inner(ctx, plan, &mut scope, &mut constraints)?;
    Ok((json, constraints))
}

/// Reconstruct a `DataFusion` [`LogicalPlan`] from `sqlemma`'s `PlanJson` using the metadata
/// captured in `ctx` during [`lower_plan`], aligning the output schema to `target_schema`.
pub fn reconstruct_plan(
    ctx: &TranslationContext,
    plan_json: &PlanJson,
    target_schema: &DFSchema,
) -> Result<LogicalPlan, AdapterError> {
    let plan = reconstruct::reconstruct_plan_root(ctx, plan_json.as_value())?;
    align_plan_schema(plan, target_schema)
}

pub(crate) fn not_distinct_json(left: &Value, right: &Value) -> Value {
    json!({ "notDistinct": { "left": left, "right": right } })
}

pub(crate) fn ite_json(cond: &Value, then_e: &Value, else_e: &Value) -> Value {
    json!({ "ite": { "cond": cond, "then": then_e, "else": else_e } })
}

pub(crate) fn coalesce_json(first: &Value, second: &Value) -> Value {
    json!({ "coalesce": { "first": first, "second": second } })
}

pub(crate) fn lit_null_json(ty: &str) -> Value {
    json!({ "lit": { "ty": ty, "value": Value::Null } })
}

pub(crate) fn set_op_json(op: &str, all: bool, left: PlanJson, right: PlanJson) -> PlanJson {
    PlanJson::new(json!({
        "setOp": {
            "op": op,
            "all": all,
            "left": left.into_value(),
            "right": right.into_value(),
        }
    }))
}

pub(crate) fn limit_json(
    input: PlanJson,
    order: &[Value],
    fetch: Option<usize>,
    offset: usize,
) -> PlanJson {
    PlanJson::new(json!({
        "limit": {
            "input": input.into_value(),
            "order": order,
            "fetch": fetch,
            "offset": offset,
        }
    }))
}

pub(crate) fn concat_df_schemas(
    left: &DFSchema,
    right: &DFSchema,
) -> Result<DFSchema, AdapterError> {
    let mut fields = Vec::with_capacity(left.fields().len() + right.fields().len());
    for (qual, field) in left.iter() {
        fields.push((qual.cloned(), Arc::clone(field)));
    }
    for (qual, field) in right.iter() {
        fields.push((qual.cloned(), Arc::clone(field)));
    }
    Ok(DFSchema::new_with_metadata(fields, HashMap::new())?)
}

pub(crate) fn fields_collide(
    q1: Option<&TableReference>,
    name1: &str,
    q2: Option<&TableReference>,
    name2: &str,
) -> bool {
    name1 == name2 && (q1 == q2 || q1.is_none() || q2.is_none())
}

pub(crate) fn schemas_have_field_collision(left: &DFSchema, right: &DFSchema) -> bool {
    left.iter().any(|(q1, f1)| {
        right
            .iter()
            .any(|(q2, f2)| fields_collide(q1, f1.name(), q2, f2.name()))
    })
}

pub(crate) fn schema_has_duplicate_field_names(schema: &DFSchema) -> bool {
    let mut names = HashSet::with_capacity(schema.fields().len());
    schema
        .fields()
        .iter()
        .any(|f| !names.insert(f.name().as_str()))
}

pub(crate) fn align_plan_schema(
    plan: LogicalPlan,
    target: &DFSchema,
) -> Result<LogicalPlan, AdapterError> {
    let cur = plan.schema();
    if cur.fields().len() != target.fields().len() {
        return Err(AdapterError::SchemaMismatch(format!(
            "cannot align plan schema of {} columns to target of {} columns",
            cur.fields().len(),
            target.fields().len()
        )));
    }

    let already_matches = cur.iter().zip(target.iter()).all(|((cq, cf), (tq, tf))| {
        cq == tq && cf.name() == tf.name() && cf.data_type() == tf.data_type()
    });
    if already_matches {
        return Ok(plan);
    }

    if let LogicalPlan::EmptyRelation(empty) = plan {
        return Ok(LogicalPlan::EmptyRelation(EmptyRelation {
            produce_one_row: empty.produce_one_row,
            schema: Arc::new(target.clone()),
        }));
    }

    let exprs: Vec<Expr> = cur
        .iter()
        .zip(target.iter())
        .map(|((cq, cf), (tq, tf))| {
            let col_expr = Expr::Column(Column::from((cq, cf.as_ref())));
            let typed_expr = if cf.data_type() == tf.data_type() {
                col_expr
            } else {
                Expr::Cast(Cast::new(Box::new(col_expr), tf.data_type().clone()))
            };
            typed_expr.alias_qualified(tq.cloned(), tf.name())
        })
        .collect();
    Ok(LogicalPlan::Projection(Projection::try_new(
        exprs,
        Arc::new(plan),
    )?))
}

pub(crate) fn single_entry(v: &Value) -> Result<(&str, &Value), AdapterError> {
    let obj = v
        .as_object()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected JSON object, got: {v}")))?;
    if obj.len() != 1 {
        return Err(AdapterError::Reconstruction(format!(
            "expected single-key JSON object, got {} keys",
            obj.len()
        )));
    }
    let (k, val) = obj
        .iter()
        .next()
        .ok_or_else(|| AdapterError::Reconstruction("empty JSON object".to_owned()))?;
    Ok((k.as_str(), val))
}

pub(crate) fn req_field<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
) -> Result<&'a Value, AdapterError> {
    obj.get(key)
        .ok_or_else(|| AdapterError::Reconstruction(format!("missing required field `{key}`")))
}

pub(crate) fn req_obj<'a>(
    v: &'a Value,
    what: &str,
) -> Result<&'a Map<String, Value>, AdapterError> {
    v.as_object()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected JSON object for {what}")))
}

pub(crate) fn req_str<'a>(obj: &'a Map<String, Value>, key: &str) -> Result<&'a str, AdapterError> {
    req_field(obj, key)?
        .as_str()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected string for field `{key}`")))
}

pub(crate) fn req_bool(obj: &Map<String, Value>, key: &str) -> Result<bool, AdapterError> {
    req_field(obj, key)?
        .as_bool()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected bool for field `{key}`")))
}

pub(crate) fn req_usize(obj: &Map<String, Value>, key: &str) -> Result<usize, AdapterError> {
    let n = req_field(obj, key)?.as_u64().ok_or_else(|| {
        AdapterError::Reconstruction(format!("expected non-negative integer for field `{key}`"))
    })?;
    usize::try_from(n).map_err(|_| {
        AdapterError::Reconstruction(format!("integer {n} for field `{key}` overflows usize"))
    })
}

pub(crate) fn req_arr<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
) -> Result<&'a Vec<Value>, AdapterError> {
    req_field(obj, key)?
        .as_array()
        .ok_or_else(|| AdapterError::Reconstruction(format!("expected array for field `{key}`")))
}
