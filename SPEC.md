# `sqlemma` — Project Specification & Architecture

> **Machine-checked SQL rewrite laws in Lean 4, proved against a semantics checked by SQL conformance suites.**

Workflow and coding rules for contributors and agents live in [`AGENTS.md`](AGENTS.md).

---

## 1. Purpose and guarantees

Query optimizers are built from dozens of plan-rewriting rules. Rules that hold for sets and two-valued logic silently break under SQL's bags, `NULL`s, runtime errors and implementation-defined choice, and rules that move expressions around break scoping.

`sqlemma` is a library of rewrite laws with proofs:

1. **A typed IR in which ill-scoped and ill-typed plans cannot be written.** Plans are indexed by their context and output schema.
2. **A formal SQL semantics** covering bags, three-valued logic, runtime errors and implementation-defined choice, validated against SQL conformance suites (§9).
3. **Rewrite rules as ordinary functions on plans, each returning its certified guarantee with a machine-checked soundness proof** against that semantics.
4. Later, built from those rules: **a verified normalizer and an equivalence checker**.

The project grows by SQL feature, core first (§2). How the result is exposed to engines is deliberately undecided (§10).

### 1.1 What is proved

For every rule: *the output plan is related to the input plan by the guarantee the rule emits — one of the three relations of §6.5 — for every model (database and statement environment) satisfying the stated integrity constraints.*

### 1.2 Trusted base

The proofs are relative to the following, which are trusted and not proved:

| Trusted component | How it is checked instead |
|---|---|
| Lean kernel | Replayed per module by `leanchecker` in `lake test` (§13) |
| The semantics (`Core/Semantics.lean`), `Core/Lawful.lean`, `Guarantee` (`Core/Guarantee.lean`), and the compute helpers `eval`/`evalQ` directly call (`truthOf`, `ofTruth`, `kleeneAnd`, `kleeneOr`, `Row.key`, `Row.keyEqVal`, `Row.append` in `Core/Dialect.lean`; `SortKey.cmpVal`, `cmpRows`, `sliceRows`, `JoinKind.out`, `outerJoinRows`, `DepKind.toJoin`, `DepKind.joinRows`, `ScalarMode.ofRows`, `Quant.truth`, `enumRows`, `groupPeerRuns`, `winFrameRange`, `evalWinFn`, `evalWinPartition`, `attachWinCol` in `Core/Plan.lean`; `Valuation.lookup`, `Valuation.lookupRel`, `Row.get`, `Row.select`, `Row.allNotNull` in `Core/Ctx.lean`) | Conformance suites (§9); concrete examples pinned as tests |
| The dialect instance's model of each built-in function | Conformance suites |
| The statement of each theorem | Human review; every law carries a prose docstring to compare against |

Integrity constraints are hypotheses of the laws that use them, not assumptions of the project.

The conformance harness (§9) is not trusted by any proof. It is the evidence that the trusted semantics is the right one.

### 1.3 Prior art to consult

- HoTTSQL / Cosette (Coq) — K-relation bag semantics
- SQLCert / DataCert (Coq); Benzaken & Contejean — SQL semantics with `NULL`s and nested queries
- Ricciotti & Cheney — formal semantics of SQL `NULL`s
- Neumann & Kemper (2015), *Unnesting Arbitrary Queries* — dependent-join decorrelation
- Galindo-Legaria & Joshi (2001), *Orthogonal Optimization of Subqueries and Aggregation* — apply-removal rules

---

## 2. Scope and staging

Features arrive in stages. Each stage is complete — semantics, executable evaluator, conformance results, analyses and laws — before the next begins.

| Stage | Plan constructs | Expression constructs | New semantic content |
|---|---|---|---|
| **Core** (M1) | `scan`, `values`, `filter`, `project`, inner `join`, `UNION ALL`, `distinct`; the `Query` root with `ORDER BY`, `LIMIT`, `OFFSET` | `var`, `lit`, `call`, `and`, `or`, `not`, `ite`, `coalesce`, `isNull`, `eq`, `notDistinct` | Bags, three-valued logic, errors, grouping equality, ordering |
| **Extended** (M2) | left and full outer joins; `INTERSECT`/`EXCEPT` and the `DISTINCT` set operations; `aggregate`; `limit` inside a plan | — | Implementation-defined choice; integrity constraints; keys and functional dependencies |
| **Subqueries** (M3) | `semi`, `anti`, `antiNA`, `mark`, `mark2`, `single` joins; `depJoin`; `letRel`, `relRef` | `scalar`, `quant` | Correlation; decorrelation |
| **PostgreSQL Read Queries** (M5) | non-recursive `WITH`, `LATERAL`, window functions, grouping sets, recursive CTEs (prioritized by conformance histogram) | `CHAR(n)`, `NUMERIC`/`DECIMAL`, `DATE`/`TIME`/`TIMESTAMP`/`INTERVAL` and their operators | Blank-padded text, exact decimal arithmetic & scale, temporal types, windows, recursion |

M3.1 adds the expression constructors `scalar` and `quant` (with the enumerations `ScalarMode` and `Quant`); M3.2 adds the six join kinds, `DepKind`, `depJoin`, `letRel` and `relRef`, which only decorrelation produces, so the front end never emits them (§12). M4 builds the rule catalog, verified normalizer and equivalence checker over M1–M3 before M5 expands SQL coverage.

**Staging rule.** A stage adds constructors and enumeration members. It never changes the shape of an existing constructor or the type of an index, so the IR of §4 is the target and each stage implements a subset of it. Where an existing constructor already admits a later stage's case — `setOp` with `all = false` is the `DISTINCT` form of M2 — `exec` defines it from the start, since every plan must evaluate, but the conformance front end reports it `unsupported` and no law covers it until its stage.

**What comes next is chosen by data.** The conformance harness reports, for every query it cannot yet represent, the construct that stopped it (§9.3). Within a stage and in M5, the most frequent reasons are built first.

**Not planned until the stages above are done** (§10): DML (`UPDATE`, `DELETE`, etc. — the project focuses on read queries for now), volatile and uninterpreted functions, opaque operators, lambdas, a wire format, a C ABI, and engine adapters.

**Never in the verified core:** parsing, name resolution, `*` expansion, overload resolution and implicit casts. The conformance front end does these as unverified test tooling (§9.2).

**Never in scope:** cost-based optimization, physical planning.

---

## 3. Design decisions

| # | Decision | Why |
|---|---|---|
| 1 | **Intrinsically typed IR**: `Plan D Γ s`, indexed by dialect, context and output schema | Scope and type errors are unrepresentable |
| 2 | **Schemas are type-only** (`List Ty`); columns are positional | Nullability changes under valid rewrites; names carry no meaning |
| 3 | **One context of tagged bindings**: each entry is a row frame or a relation variable | One renaming and substitution infrastructure covers correlation and shared subplans |
| 4 | **Every rule preserves the output schema and emits its guarantee**: `Plan D Γ s → Option (Plan D Γ s × Guarantee)` | Congruence stays simple; a rule can be applied at any node without touching its ancestors, and one rule certifies the strongest guarantee that holds on the input |
| 5 | **Scalar functions are deterministic functions of their arguments and a statement environment** | Expression semantics is a function |
| 6 | **Errors are a single indistinguishable outcome**; `AND`/`OR` are error-strict and symmetric; only `ite` and `coalesce` are lazy | Every engine's evaluation order is then a refinement of the specification, except plan-time constant folding (§6.3) |
| 7 | **Three nested relations**: `Equiv` ⊂ `Refines` ⊂ `RefinesRemoveErr` | Each is transitive and congruent, so rules compose freely |
| 8 | **Grouping equality is a per-type key function**, separate from value identity and from `=` | Some dialects group values that remain distinguishable (`-0.0`, `numeric` scale, collations) |
| 9 | **Dialect differences live in the dialect's types and functions, or in explicit IR variants** — the core semantics has no dialect flags | Laws are proved once per IR variant |
| 10 | **Definitions that compute are kept apart from proofs**: syntax, rules, analyses and the evaluator import no Mathlib | The evaluator must run to be tested; keeping rules computable too leaves every option of §10 open |
| 11 | **First dialect: PostgreSQL**, parsed by the Rust `sqlparser` crate's `PostgreSqlDialect`, checked against PostgreSQL-applicable conformance records | One concrete, real-world SQL specification backed by ISO SQL and PostgreSQL's own semantics (§5) |

---

## 4. Core IR

### 4.1 Contexts and variables

```lean
abbrev Schema (D : Dialect) := List D.Ty

inductive Binding (D : Dialect)
  | row (s : Schema D)   -- a frame binding one row: the current input row, or an outer query's row
  | rel (s : Schema D)   -- a relation variable bound by `letRel` (unused before M3)
abbrev Ctx (D : Dialect) := List (Binding D)

inductive Col : Schema D → D.Ty → Type          -- a typed position in a schema
  | here : Col (t :: s) t
  | there : Col s t → Col (u :: s) t
inductive Var : Ctx D → D.Ty → Type             -- a column of some enclosing row frame
  | here : Col s t → Var (.row s :: Γ) t
  | there : Var Γ t → Var (b :: Γ) t
inductive RelVar : Ctx D → Schema D → Type      -- a reference to a bound relation
  | here : RelVar (.rel s :: Γ) s
  | there : RelVar Γ s → RelVar (b :: Γ) s
```

- An expression inside `filter p pred` lives in context `.row s :: Γ`: the head frame is the current row of `p`.
- The right side of a `depJoin` lives in `.row a :: Γ`, where `a` is the left schema.
- Statement parameters (`$1`, `$2`, …; M5.15) live in the outermost row frame `[.row params]` of `Query D params out`.

**Renaming and substitution.** `Ren Γ Γ'` maps variables to variables and relation variables to relation variables. `Sub Γ Γ'` maps variables to expressions and relation variables to relation variables. Both act on the whole mutual family, with proved identity and composition laws. `strengthen : Plan D (b :: Γ) s → Option (Plan D Γ s)` succeeds when a plan does not mention the head binding. `Ren` is defined with the contexts; `Sub`, the actions on the mutual family and `strengthen` follow the syntax, in `Core/Subst.lean`. `Sub.ofExprs es` reads an expression over the output row of `project p es` as one over its input row (column `c` becomes `es.get c`); a filter pushed below a `project` is substituted by it. Its semantic counterpart (`SubAgrees`, `evalE_subst` and the rest of the family) is in `Laws/Subst.lean`.

### 4.2 The mutual family

This is the target IR; the stage that introduces each constructor is in §2. The block type-checks on Lean 4.36 with no imports. Binders are elided here for readability; the repository turns `autoImplicit` off and writes them out.

```lean
mutual
inductive Expr (D : Dialect) : Ctx D → D.Ty → Type
  | var : Var Γ t → Expr D Γ t
  | lit : Option (D.Val t) → Expr D Γ t
  | call : D.Op ts t → Exprs D Γ ts → Expr D Γ t
  | and : Expr D Γ D.boolTy → Expr D Γ D.boolTy → Expr D Γ D.boolTy
  | or : Expr D Γ D.boolTy → Expr D Γ D.boolTy → Expr D Γ D.boolTy
  | not : Expr D Γ D.boolTy → Expr D Γ D.boolTy
  | ite : Expr D Γ D.boolTy → Expr D Γ t → Expr D Γ t → Expr D Γ t
  | coalesce : Expr D Γ t → Expr D Γ t → Expr D Γ t
  | isNull : Expr D Γ t → Expr D Γ D.boolTy
  | eq : Expr D Γ t → Expr D Γ t → Expr D Γ D.boolTy
  | notDistinct : Expr D Γ t → Expr D Γ t → Expr D Γ D.boolTy
  | scalar : ScalarMode → Plan D Γ [t] → Expr D Γ t
  | quant : Quant → Plan D Γ s → Expr D (.row s :: Γ) D.boolTy → Expr D Γ D.boolTy
  | opaqueOp : OpaqueOp D ts t → Exprs D Γ ts → Expr D Γ t
inductive Exprs (D : Dialect) : Ctx D → Schema D → Type
  | nil : Exprs D Γ []
  | cons : Expr D Γ t → Exprs D Γ ts → Exprs D Γ (t :: ts)
inductive Plan (D : Dialect) : Ctx D → Schema D → Type
  | scan : (t : Table D) → Plan D Γ t.schema
  | values : Rows D Γ s → Plan D Γ s
  | filter : Plan D Γ s → Expr D (.row s :: Γ) D.boolTy → Plan D Γ s
  | project : Plan D Γ s → Exprs D (.row s :: Γ) s' → Plan D Γ s'
  | distinct : Plan D Γ s → Plan D Γ s
  | aggregate : Plan D Γ s → Group s ks → AggCalls s as → Plan D Γ (ks ++ as)
  | window : Plan D Γ s → WinCalls D s ws → Plan D Γ (s ++ ws)
  | join : (k : JoinKind) → Plan D Γ a → Plan D Γ b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.out D a b)
  | depJoin : (k : DepKind) → Plan D Γ a → Plan D (.row a :: Γ) b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.toJoin.out D a b)
  | setOp : SetOp → (all : Bool) → Plan D Γ s → Plan D Γ s → Plan D Γ s
  | limit : Plan D Γ s → List (SortKey s) → (fetch : Option Nat) → (offset : Nat) → Plan D Γ s
  | letRel : Plan D Γ a → Plan D (.rel a :: Γ) s → Plan D Γ s
  | letRec : (all : Bool) → Plan D Γ a → Plan D (.rel a :: Γ) a → Plan D (.rel a :: Γ) s → Plan D Γ s
  | relRef : RelVar Γ s → Plan D Γ s
  | opaquePlan : OpaquePlan D ins out → Plans D Γ ins → Plan D Γ out
inductive Plans (D : Dialect) : Ctx D → List (Schema D) → Type
  | nil : Plans D Γ []
  | cons : Plan D Γ s → Plans D Γ ss → Plans D Γ (s :: ss)
inductive Rows (D : Dialect) : Ctx D → Schema D → Type
  | nil : Rows D Γ s
  | cons : Exprs D Γ s → Rows D Γ s → Rows D Γ s
end

structure Query (D : Dialect) (params out : Schema D) where
  full   : Schema D
  plan   : Plan D [.row params] full
  order  : List (SortKey full)
  fetch  : Option Nat
  offset : Nat
  output : Cols full out        -- final column selection, after sorting
```

**Supporting definitions**

- `SortKey s` is a column of `s` with `desc` and `nullsFirst`. Sorting and grouping take **columns, not expressions**; a `project` underneath computes anything more complex.
- `AggCall s ret` holds an aggregate function, its argument columns, `distinct`, an optional Boolean filter column, and a list of sort keys.
- `WinCall D s ret` holds a window function (`WinFn`: `rowNumber`, `rank`, `denseRank`, or an aggregate over argument columns and an optional Boolean filter column), partition columns (`Cols s partSchema`), sort keys (`List (SortKey s)`), and a `WinFrame` (`rows startBound endBound` over `FrameBound`, or `range startBound endBound` over `RangeBound` — `unboundedPreceding | currentRow | unboundedFollowing`, so unsupported value-offset `RANGE` bounds are unrepresentable rather than silently treated as peer-group boundaries). Like `AggCalls`, `WinCalls` takes columns only (a `project` underneath computes expressions) and lives outside the mutual `Expr`/`Plan` block.
- `Group s ks` is either `scalar` (no keys; always exactly one output row) or `keys cols` (one row per non-empty group).
- `JoinKind` grows to `inner | left | full | semi | anti | antiNA | mark | mark2 | single`. `k.out` gives `a ++ b` for `inner`, `left`, `full` and `single`; `a` for `semi`, `anti` and `antiNA`; `a ++ [boolTy]` for the mark kinds.
- `DepKind` is `JoinKind` without `full` (`inner | left | semi | anti | antiNA | mark | mark2 | single`), with `DepKind.toJoin : DepKind → JoinKind`. A dependent `full` join is unrepresentable rather than given a meaning: its unmatched right rows would have to exist independently of the left row they were computed for, PostgreSQL rejects it (`FULL JOIN LATERAL` with a reference to the left side: "the combining JOIN type must be INNER or LEFT for a LATERAL reference"), and no suite could validate a semantics invented for it.
- `SetOp` is `union | intersect | except`. `ScalarMode` is `errorOnMany | anyRow`. `Quant` is `any | all`.
- `OpaqueOp D args ret` (`name`, `payload`, `errorFree`, `strict`, `deterministic`, all flags defaulting to `false`) describes an uninterpreted scalar operator / UDF, and `OpaquePlan D ins out` (`name`, `payload`, `errorFree`, `deterministic`, defaulting to `false`) describes an uninterpreted relational operator (M7.1). The constructors are named `Expr.opaqueOp` and `Plan.opaquePlan` (rather than `opaque`) because `opaque` is both a Lean 4 keyword and a forbidden escape-hatch token (§13). Volatile functions live in `Expr.opaqueOp` with `deterministic := false`.

**Derived forms** (helper definitions, not constructors)

| SQL | Encoding |
|---|---|
| `CASE WHEN … END` | nested `ite` |
| `NULLIF`, `BETWEEN` | `ite` and `and` over dialect comparisons |
| `x IN (a, b, …)` | `or` over `x = a`, `x = b`, … (PostgreSQL manual §9.25.1: "a shorthand notation for `x = a OR x = b OR …`"), typed as PostgreSQL's `transformAExprIn` types it: when at least two items read no column of the current row, those items and `x` are compared at their common type, and every other item is compared with `x` at the pair's own common type (`Runner/Elaborate.lean`, `inList`). `NOT IN` is its `not` |
| `LIKE`, `CAST` | dialect functions |
| Cross join | inner `join` on `lit true` |
| Right outer join | `left` with inputs swapped, under a `project` |
| `EXISTS (q)` | `quant .any q (lit true)` |
| `x IN (q)` / `x NOT IN (q)` | `quant .any q (eq x↑ col₀)`, and its `not` |
| `x < ALL (q)` | `quant .all q (lt x↑ col₀)` |
| A non-root `ORDER BY` with no limit | `limit` with `fetch = none`, `offset = 0` |
| `GROUP BY ROLLUP` / `CUBE` / `GROUPING SETS`, `GROUPING(...)` | `letRel` binding the pre-aggregation `project` over a `UNION ALL` of per-grouping-set `aggregate` + `project` branches (`NULL` for rolled-up keys, `int4` bitmask constants for `GROUPING(...)`) |

### 4.3 Encoding rules

These follow from how Lean's kernel and pattern matcher behave and are binding on all core code:

1. **List-shaped children are explicit members of the mutual block** (`Exprs`, `Plans`, `Rows`). `List (Expr …)` and `HList (Expr …)` are rejected by the kernel because the context is an index.
2. **No function takes a plan whose schema index is a compound term.** Functions take `Plan D Γ s` for a variable `s` and learn its shape by matching. Matching on `Plan D Γ (a ++ b)` fails.
3. **No casts in theorem statements.** `(a ++ b) ++ c` and `a ++ (b ++ c)` are not definitionally equal; a rule that reassociates or permutes columns restores the original schema with a `project`, and never states an equation between schemas.
4. **Structural recursion only** in rules, analyses and the evaluator, with an explicit `fuel : Nat` where a fixed point is needed.

---

## 5. Dialect

A dialect is data. Its lawfulness is a separate proposition proved in a proof module.

```lean
structure Dialect where
  Ty        : Type
  tyDecEq   : DecidableEq Ty
  boolTy    : Ty
  Val       : Ty → Type                       -- non-null values; a column value is `Option (Val t)`
  valDecEq  : ∀ t, DecidableEq (Val t)
  ofBool    : Bool → Val boolTy
  toBool    : Val boolTy → Bool

  GKey      : Ty → Type                       -- grouping key
  keyDecEq  : ∀ t, DecidableEq (GKey t)
  gkey      : (t : Ty) → Val t → GKey t
  cmp       : (t : Ty) → Val t → Val t → Ordering
  evalEq    : (t : Ty) → Val t → Val t → Except Unit (Option Bool)
  eqIsKeyEq : Ty → Bool                       -- `=` coincides with key equality at this type
  keyIsId   : Ty → Bool                       -- `gkey` is injective at this type

  Env       : Type                            -- statement environment: current time, time zone, settings
  Op        : List Ty → Ty → Type
  evalOp    : Env → Op args ret → Row args → Except Unit (Option (Val ret))
  opStrict    : Op args ret → Bool
  opErrorFree : Op args ret → Bool
  opErrorFreeArgs : Op args ret → HList (fun t => Option (Option (Val t))) args → Bool := fun _ _ => false
  constFoldOp : Op args ret → Row args → Option (Option (Val ret)) := fun _ _ => none
  isNotEqOp   : Op [t, t] boolTy → Bool := fun _ => false

  AggOp     : List Ty → Ty → Type                                       -- M2, with the fields below
  evalAgg   : Env → AggOp args ret → List (Row args) → Except Unit (Option (Val ret))
  aggOnEmpty        : AggOp args ret → Option (Val ret)
  aggPermInvariant  : AggOp args ret → Bool
  aggDupInsensitive : AggOp args ret → Bool
  aggErrorFree      : AggOp args ret → Bool

  rankTy    : Ty                                                        -- M5.9: ranking window functions
  ofRank    : Nat → Val rankTy
```

`LawfulDialect D` states:

- `ofBool` and `toBool` are inverse.
- `cmp t` is a total preorder for every `t`.
- Each Boolean flag implies its property: `opStrict f` means a `NULL` argument gives `NULL`; `opErrorFree f` means `evalOp` never returns an error; `eqIsKeyEq t` means `evalEq t a b = ok (some (gkey a == gkey b))`; `keyIsId t` means `gkey t` is injective; and likewise for the aggregate flags.
- `constFoldOp f xs = some v` implies `evalOp env f xs = ok v` for every `env`.
- `opErrorFreeArgs f lits = true` implies `evalOp env f xs ≠ error ()` for every `env` and every `xs` agreeing with the known literals in `lits`.
- `isNotEqOp f = true` implies `evalOp env f [x, y]` is `ok none` when either argument is `NULL` and `(evalEq t a b).map (fun r => ofTruth (r.map (! ·)))` when both are non-`NULL`.
- `evalAgg env f [] = ok (aggOnEmpty f)`.

A flag may always be `false`; laws that need a property take it as a checked precondition.

**The first instance, `Postgres`,** models PostgreSQL as parsed by the `sqlparser` crate's `PostgreSqlDialect`: 64-bit integers (`bigint`/`int8`), text (`C` collation) and Booleans in M1; 32-bit `int4`, a real type and the aggregates `count`, `sum`, `avg`, `min`, `max` in M2.

**`int4` and `real` in `Postgres` (M2).** M2 removes M1's `INTEGER`-as-`int8` simplification: `INTEGER`, `INT` and `INT4` map to 32-bit signed `int4` (raising `SQLSTATE 22003` outside `±2³¹`), while `BIGINT` and `INT8` remain 64-bit `int` (`int8`), and integer literals follow PostgreSQL manual §4.1.2.6 (32-bit `int4` when in range, else 64-bit `int`). Floating-point values are modelled as 64-bit IEEE-754 binary64 (`real`, matching PostgreSQL `float8` in manual §8.1.3 and `float.c`): `NaN = NaN` and `-0.0 = +0.0` are `TRUE`, `-Infinity < finite < +Infinity < NaN`, grouping equality (`gkey`) maps both `-0.0` and `+0.0` to `0` and all `NaN`s to `2⁶⁴` (`eqIsKeyEq .real = true`, `keyIsId .real = false`), arithmetic checks overflow/underflow/division-by-zero, and `real → int4`/`int` casts round half to even (`rint`). Implicit widening follows PostgreSQL's numeric hierarchy `int4 < int < real`; explicit `CAST` and `INSERT` assignment casts also allow checked narrowing (`int → int4`, `real → int4`, `real → int`).

**`FLOAT4` (`float4`) in `Postgres` (M5.12), while `REAL` stays `float8`.** Explicit `FLOAT4` is modelled by `.float4` (`Val .float4 := Float32`, 32-bit IEEE-754 binary32, PostgreSQL manual §8.1.3 and `float.c`), with `float4OrderKey` (`-Infinity < finite < +Infinity < NaN`, `-0.0 = +0.0`, `NaN = NaN`, `eqIsKeyEq .float4 = true`, `keyIsId .float4 = false`), checked arithmetic (`addF4`/`subF4`/`mulF4`/`divF4` checking overflow/underflow/division-by-zero), error-free unary `+`/`-`/`abs` and widening casts (`int2`/`int4`/`int → float4`, `float4 → real`, `float4 → numeric` at `FLT_DIG = 6` significant digits), checked narrowing casts (`real → float4`, `numeric → float4`, `float4 → int2`/`int4`/`int`), and aggregates (`sumF4 → float4`, `avgF4 → real`, `statF4 → real` via `float4_accum` widening into `float8`, all `aggErrorFree = false`, `aggPermInvariant = false`). `COALESCE`/`UNION` promote `int2 < int4 < int < numeric < float4 < real`, while binary operators and comparisons mixing `float4` with another numeric type resolve to `real` (`float8`), matching PostgreSQL. The SQL keyword `REAL` remains mapped to `.real` (`float8`) in the front end as a deliberate M2 simplification to preserve `sqllogictest` (`conformance/baseline.toml`) compatibility. *Ceiling:* queries spelling `REAL` instead of `FLOAT4` do not reproduce 32-bit rounding or overflows between `±3.4e38` and `±1.8e308`. *Upgrade path:* map `REAL` to `.float4` once `sqllogictest` baseline expectations are updated.

**`bpchar` (`CHAR(n)`) in `Postgres` (M5.1).** Blank-padded character strings (`CHAR(n)` / `CHARACTER(n)`, defaulting to `CHAR(1)` when `(n)` is omitted; PostgreSQL manual §8.3, `varchar.c`) are modelled by `.bpchar` with `Val .bpchar := String`. Comparison (`cmp`), SQL `=`, and grouping (`gkey`) strip trailing ASCII spaces (`' '`, `0x20`) before comparing by Unicode scalar value (`C` collation), while `Val .bpchar` preserves the padded string (`eqIsKeyEq .bpchar = true`, `keyIsId .bpchar = false`). Implicit widening promotes `.bpchar` to `.text` via `bpcharToText` (stripping trailing ASCII spaces, matching PostgreSQL `bpchar_text` / `rtrim1`), so `||`, `CASE`/`COALESCE`, and set operations mixing `bpchar` and `text` yield `text`. `textToBpchar` preserves a string as unbounded `bpchar` (explicit/assignment cast), and `padBpchar n` models `CHAR(n)` assignment (stripping trailing spaces, erroring with `SQLSTATE 22001` if non-space length exceeds `n`, else right-padding with `' '` to `n`). `min`/`max` on `.bpchar` have `aggPermInvariant = false` and `aggDupInsensitive = false` (as on `.real`, since `keyIsId .bpchar = false`). Deliberate M5.1 ceiling:

- **Length checking and padding apply only to `INSERT ... VALUES` string literals.** `INSERT ... SELECT` and computed expressions are not length-checked or padded, and `CAST(e AS CHAR(n))` stays `unsupported("cast with length limit")` (matching `VARCHAR(n)`). *Upgrade path:* carry column typmods into `Handler.lean` and length parameters on `RawExpr.cast`.

**`numeric` (`NUMERIC` / `DECIMAL`) in `Postgres` (M5.2).** Exact arbitrary-precision decimal numbers (`NUMERIC`, `DECIMAL`, `DEC`; PostgreSQL manual §8.1.2, `numeric.c`) are modelled by `.numeric` with `Val .numeric := Numeric` (`inductive Numeric | finite (coeff : Int) (scale : Nat) | posInf | negInf | nan`). Finite `Val .numeric` preserves scale so `1.0` (`.finite 10 1`) and `1.00` (`.finite 100 2`) remain distinct values, while grouping (`gkey` via `Numeric.normalize`) strips trailing fractional zeros, maps any zero to `.finite 0 0`, and fixes `±Infinity`/`NaN` (`eqIsKeyEq .numeric = true`, `keyIsId .numeric = false`). Comparison (`cmp`) orders `-Infinity < finite < +Infinity < NaN` with `NaN = NaN` and finite values compared by `a * 10^sb` vs `b * 10^sa`, coinciding with `gkey` equality. Scalar operators cover unary `+`/`-`/`abs` (`opErrorFree = true`), exact `+`/`-` (scale `max sa sb`), exact `*` (scale `sa + sb`), and `round(numeric)` enforcing PostgreSQL's `NUMERIC` bounds (`scale ≤ 16383`, at most `131072` integer digits; `opErrorFree = false`), `/` (`NaN / x = x / NaN = NaN`, error on zero divisor otherwise, PostgreSQL `select_div_scale` with round half away from zero), `%` (`NaN % x = x % NaN = NaN`, error on zero divisor otherwise, `finite % ±Infinity = finite`, truncated remainder at scale `max sa sb`), widening casts (`int4 → numeric`, `int → numeric`, `real → numeric` via `DBL_DIG = 15` significant digits with round-half-to-even preserving `NaN`/`±Infinity` (matching PostgreSQL `float8_numeric`), all error-free; `numeric → real` preserving `NaN`/`±Infinity` and checked for finite `float8` overflow/underflow), narrowing casts (`numeric → int4`, `numeric → int` rounding half away from zero with range check, erroring on `NaN`/`±Infinity`), and `castNumeric p s` (preserving `NaN`, erroring on `±Infinity` or overflow, enforced on `CAST(e AS NUMERIC(p, s))` and `INSERT` into `NUMERIC(p, s)` columns). Implicit numeric promotion follows PostgreSQL's hierarchy `int4 < int < numeric < real`; decimal, scientific, and `NUMERIC 'NaN'`/`'Infinity'`/`'-Infinity'` literals in SQL are typed as `numeric` (PostgreSQL manual §4.1.2.6). Aggregates `sum8`, `avg4`, and `avg8` accumulate exact integer sums with `aggPermInvariant = true` and `aggErrorFree = true`; `sumN` and `avgN` enforce PostgreSQL's `NUMERIC` bounds with `aggPermInvariant = true` and `aggErrorFree = false`; `min`/`max` on `.numeric` have `aggPermInvariant = false` and `aggDupInsensitive = false` (since `keyIsId .numeric = false`). Deliberate M5.2 ceiling:

- **Negative scale (`DECIMAL(p, -s)`) is `unsupported`.** Precision/scale typmods (`NUMERIC(p)` / `NUMERIC(p, s)` with `0 ≤ s ≤ p ≤ 1000`) are enforced via `castNumeric p s` on `CAST` and `INSERT`.

- **Temporal types (`date`, `time`, `timestamp`, `timestamptz`, `interval`) and `EXTRACT` in `Postgres` (M5.3 / M5.13 / M5.14).** Proleptic Gregorian dates (`DATE`), time of day without time zone (`TIME` / `TIME WITHOUT TIME ZONE`), timestamps without time zone (`TIMESTAMP` / `TIMESTAMP WITHOUT TIME ZONE`), timestamps with time zone (`TIMESTAMPTZ` / `TIMESTAMP WITH TIME ZONE`), intervals (`INTERVAL`), and `EXTRACT` (PostgreSQL manual §8.5, §9.9.1) are modelled by `.date`, `.time`, `.timestamp`, `.timestamptz`, and `.interval`:

- `Val .date := Int` (days since `2000-01-01`, PostgreSQL `DateADT` epoch; `keyIsId .date = true`, `eqIsKeyEq .date = true`). Range: `4714-11-24 BC` .. `5874897-12-31 AD` (`DATE_MIN_JULIAN = 0`, which is `4713-01-01 BC` in the Julian calendar = `4714-11-24 BC` proleptic Gregorian).
- `Val .time := Int` (microseconds since `00:00:00`, PostgreSQL `TimeADT`, M5.13; `keyIsId .time = true`, `eqIsKeyEq .time = true`). Range: `00:00:00` (`0`) .. `24:00:00` (`86400000000` µs; `24:00:00 > 00:00:00`, `EXTRACT(HOUR FROM TIME '24:00:00') = 24`). Supports `timestampToTime` (`ts mod 24h`, `opErrorFree = true`), `timeToInterval` (`⟨0, 0, t⟩`, `opErrorFree = true`), `intervalToTime` (`iv.usec mod 24h`, `opErrorFree = true`), commutative `date + time` / `time + date → timestamp` (`dateAddTime`/`timeAddDate`, range-checked, `opErrorFree = false`), `time - time → interval` (`timeSubTime`, `opErrorFree = true`), `time ± interval` and commutative `interval + time → time` (`timeAddInterval`/`intervalAddTime`/`timeSubInterval`, wrapping 64-bit signed microsecond arithmetic mod `usecPerDay` matching PostgreSQL `date.c`, `opErrorFree = true`), `EXTRACT(hour/minute/second FROM time)` (`opErrorFree = true`; date parts error, `opErrorFree = false`), and `unknown` string-literal coercion (`coerceLit`). `TIME(p)` with explicit precision and `TIME WITH TIME ZONE` (`TIMETZ`) remain `unsupported`.
- `Val .timestamp := Int` (microseconds since `2000-01-01 00:00:00`, PostgreSQL `Timestamp`; `keyIsId .timestamp = true`, `eqIsKeyEq .timestamp = true`). Range: `4714-11-24 00:00:00 BC` .. `294276-12-31 23:59:59.999999 AD`.
- `Val .interval := Interval` (`structure Interval where months : Int; days : Int; usec : Int`), with `months`/`days` in signed 32-bit range and `usec` in signed 64-bit range, and `intervalKey i = i.months * (30 * 86400000000) + i.days * 86400000000 + i.usec` (PostgreSQL `interval_cmp_internal`: 1 month = 30 days, 1 day = 24 hours). `1 day` (`⟨0, 1, 0⟩`) and `24 hours` (`⟨0, 0, 86400000000⟩`) share a grouping key yet remain distinct values (`eqIsKeyEq .interval = true`, `keyIsId .interval = false`).
- `Val .timestamptz := Int` (UTC microseconds since `2000-01-01 00:00:00+00`, PostgreSQL `TimestampTz`, M5.14; `keyIsId .timestamptz = true`, `eqIsKeyEq .timestamptz = true`). `Postgres.Env` carries `tzOffsetSec : Int := 0` (session time zone offset east of UTC in seconds; default UTC, PostgreSQL manual §8.5.3). Supports ISO literals with optional `Z`/`z`/`±HH[:MM[:SS]]`/`±HHMM[SS]` offsets, `24:00:00`, `BC`/`AD`, and `'epoch'`; implicit widening `date → timestamptz` and `timestamp → timestamptz` (`opErrorFree = false`); explicit casts `timestamptz → timestamp` / `date` (`opErrorFree = false`) and `timestamptz → time` (`opErrorFree = true`); `timestamptz ± interval` and commutative `interval + timestamptz` in session wall-clock time (`opErrorFree = false`); `timestamptz - timestamptz → interval` (range-checked int64 difference justified to days + µs matching PostgreSQL `timestamp_mi`, `opErrorFree = false`); `EXTRACT(field FROM timestamptz)` in session time zone (`opErrorFree = true`); and `unknown` string-literal coercion (`coerceLit`). `TIMESTAMPTZ(p)` with explicit precision remains `unsupported`.
- Implicit widening promotes `.date` to `.timestamp` (midnight `00:00:00`, range-checked, `opErrorFree = false`), and `.date` / `.timestamp` to `.timestamptz` (`dateToTimestamptz` / `timestampToTimestamptz`, range-checked, `opErrorFree = false`), so `date <= date - interval` comparisons (e.g. TPC-H Q1, Q12) and mixed `date`/`timestamp`/`timestamptz` comparisons typecheck identically to PostgreSQL; explicit casts cover `date ↔ timestamp`, `date ↔ timestamptz`, `timestamp ↔ timestamptz`, `timestamp → time`, `timestamptz → time`, and `time ↔ interval`.
- Calendar arithmetic uses Howard Hinnant's proleptic Gregorian civil-date formulas with PostgreSQL BC/AD formatting (`YYYY-MM-DD BC` / `YYYY-MM-DD HH:MM:SS[.ffffff] BC`, skipping year 0). `date ± interval` and `timestamp ± interval` add months with end-of-month clamping (e.g. `2024-01-31 + 1 month = 2024-02-29`), then days, then microseconds, returning `.timestamp` (`opErrorFree = false`). `date ± int4` adds/subtracts days returning `.date` (`opErrorFree = false`); `date - date` returns `.int4` checked for 32-bit range (`opErrorFree = false`); `interval` unary `-`, `+`, `-` act componentwise with range checking (`opErrorFree = false`).
- `EXTRACT(field FROM date/time/timestamp)` supports `year`, `month`, `day`, `quarter`, `dow`, `doy`, `hour`, `minute`, `second` and returns exact `.numeric` (PostgreSQL 14+ §9.9.1; `year` skips year 0 so `1 BC` returns `-1`; `extractTimestamp` is error-free, `extractDate` raises an error on `hour`/`minute`/`second`, and `extractTime` raises an error on date parts matching PostgreSQL 14+).

Deliberate M5.3 / M5.13 / M5.14 ceilings:
- **`TIMETZ` (`TIME WITH TIME ZONE`), `TIME(p)`/`TIMESTAMP(p)`/`TIMESTAMPTZ(p)` with precision, IANA named DST time zones, and `DATE`/`TIMESTAMP`/`TIMESTAMPTZ` `Infinity` are deferred.** They remain `unsupported`. *Upgrade path:* add `.timetz`, DST-aware time zone tables in `Env`, precision typmods, and special values.
- **Single-unit `INTERVAL` literals only in the front end.** `INTERVAL '90' DAY`, `INTERVAL '1' YEAR`, `INTERVAL '90 days'` (integer counts for `year`/`month`/`day`/`hour`/`minute`/`second`) are supported; compound, fractional, and precision/range intervals remain `unsupported`. *Upgrade path:* extend the Rust interval literal parser.

**`LIKE` / `NOT LIKE` and `SUBSTRING` in `Postgres` (M5.4).** Pattern matching (`LIKE` / `NOT LIKE` with optional `ESCAPE`; PostgreSQL manual §9.7.1, `C` collation) and character substrings (`SUBSTRING(s FROM start [FOR len])`, `SUBSTRING(s FOR len)`, `SUBSTRING(s, start[, len])`; PostgreSQL manual §9.4, 1-based character indexing) are modelled by strict scalar operators on `.text`:

- `Op.like : Op [.text, .text] .bool` and `Op.likeBpchar : Op [.bpchar, .text] .bool` (`opErrorFree = false`) match under PostgreSQL's default escape `'\\'` (`%` → any sequence, `_` → any single character, trailing escape → `SQLSTATE 22025` error only when reached with input remaining, matching `like_match.c`) in `O(|s| * |pat|)` time via a structurally recursive NFA step. `Op.likeBpchar` preserves trailing spaces on `CHAR(n)` targets (matching PostgreSQL `bpcharlike`), while patterns widen to `.text`. `NOT LIKE` desugars to `NOT (s LIKE pat)` in the front end.
- `Op.likeEscape : Op [.text, .text, .text] .bool` and `Op.likeBpcharEscape : Op [.bpchar, .text, .text] .bool` (`opErrorFree = false`) take an explicit escape string: `""` disables escaping, a single character sets the escape, and length `> 1` raises `invalid_escape_character` (`SQLSTATE 22019`).
- `Op.substringFrom : Op [.text, .int4] .text` (`opErrorFree = true`) clamps `lo := max 1 start` and drops `lo - 1` characters.
- `Op.substringFromFor : Op [.text, .int4, .int4] .text` (`opErrorFree = false`) raises `substring error: negative substring length not allowed` (`SQLSTATE 22011`) when `len < 0`, else returns the characters in `[max 1 start, start + len - 1]`. `SUBSTRING(s FOR len)` desugars to `start = 1`.
- Because `.bpchar` implicitly widens to `.text` via `bpcharToText` (stripping trailing ASCII spaces), `SUBSTRING` on `CHAR(n)` columns matches PostgreSQL automatically, while `LIKE` uses `Op.likeBpchar` / `Op.likeBpcharEscape` to preserve trailing spaces on the target.

Deliberate M5.4 ceilings:
- **`ILIKE`, `SIMILAR TO`, `LIKE ANY`, and regex `SUBSTRING(s FROM pattern)` are deferred.** `ILIKE`, `SIMILAR TO`, and `LIKE ANY` remain `unsupported` in the front end; regex `SUBSTRING(s FROM text)` is rejected at elaboration as `unsupported("implicit cast text to int4")`. *Upgrade path:* add case-folding / regex operators.

**`text → date`, date-string literal comparisons, `ROUND`, and `UPPER`/`LOWER` in `Postgres` (M5.6).**
- **`text → date` (`Op.textToDate : Op [.text] .date`, `opErrorFree = false`):** parses ISO `YYYY-M-D` / `YYYY-MM-DD` strings (4+-digit positive year, 1-or-2-digit month and day, optional trailing `BC`/`AD`, optional leading/trailing ASCII whitespace) and `'epoch'` (`1970-01-01`) via the shared `parseDate` helper, validating calendar days and PostgreSQL `DATE` bounds, and raising `invalid_datetime_format` (`SQLSTATE 22007`) on invalid input (including year `0` and 2-digit years). Wired as an explicit/assignment cast (`CAST(e AS DATE)`, `e::date`, `INSERT`).
- **String-literal `unknown` resolution (`FrontEnd.coerceLit`):** in `Runner/Elaborate.lean`, untyped string literals (`text` literals, modelling PostgreSQL's `unknown` literal resolution in manual §10.1–§10.5) coerce to `.bpchar`, `.date`, or `.timestamp` when compared with or paired against a `.bpchar`/`.date`/`.timestamp` expression (`=`, `<`, `<=`, `>`, `>=`, `<>`, `BETWEEN`, `IN`, `CASE`, `COALESCE`). Non-literal `text` columns are not implicitly cast to `date`/`timestamp`.
- **`ROUND` (PostgreSQL manual §9.3):** `Op.roundN1 : Op [.numeric] .numeric` (`opErrorFree = false`, rounds half away from zero to scale `0` and checks PostgreSQL `NUMERIC` bounds), `Op.roundN2 : Op [.numeric, .int4] .numeric` (`opErrorFree = false`, rounds half away from zero to `s` decimal places with positive `s` clamped to `16383`, `s < -131072` returning `0`, and checking PostgreSQL `NUMERIC` bounds on the result), and `Op.roundR1 : Op [.real] .real` (`opErrorFree = true`, rounds half to even matching PostgreSQL `dround`). `int4`/`int` arguments widen implicitly to `numeric` via `promote`.
- **`UPPER` / `LOWER` (PostgreSQL manual §9.4, `C` collation):** `Op.upper : Op [.text] .text` and `Op.lower : Op [.text] .text` (both `opErrorFree = true`) map ASCII `'a'..'z' ↔ 'A'..'Z'`; `bpchar` columns widen implicitly via `bpcharToText`.

Deliberate M5.6 ceilings:
- **String-literal `unknown` resolution applies to `.bpchar`, `.date`, and `.timestamp` only** (not `interval`). *Upgrade path:* add a dedicated `unknown` literal form to the wire protocol.

**Aggregates in `Postgres` (M2 / M5).** `Postgres` implements `countStar` (`COUNT(*)` → `int`), `count t` (`COUNT(x)` → `int`, ignoring `NULL`), `sum` (`int4 → int`, `int → numeric`, `numeric → numeric`, `real → real`, `NULL` on empty / all-`NULL`), `avg` (`int4 → numeric`, `int → numeric`, `numeric → numeric`, `real → real`, `NULL` on empty / all-`NULL`), and `min`/`max` (`t → t`, `NULL` on empty / all-`NULL`; `min`/`max` on `bool` is rejected at elaboration, matching PostgreSQL). `sum4`, `sum8`, `avg4`, `avg8` accumulate exact unbounded `Int` sums (`sum8`, `avg4`, `avg8` return exact `.numeric`, so `aggPermInvariant = true` and `aggErrorFree = true` hold unconditionally); `sumR`/`avgR` use left-to-right IEEE-754 addition with overflow checking (`aggPermInvariant = false`, `aggErrorFree = false`). `min`/`max` on `int`, `int4`, `text`, `bool` have `aggPermInvariant = true` and `aggDupInsensitive = true`; `min`/`max` on `.real`, `.bpchar`, `.numeric`, `.interval` have both flags `false` (`keyIsId = false`). Deliberate M2 simplification:

- **`count` wraps via `Int64.ofInt`.** This gives `aggErrorFree = true` for `countStar` and `count`. *Ceiling:* groups of `≥ 2⁶³` rows cannot occur in memory.

**Statistical aggregates in `Postgres` (M5.7).** `Postgres` adds `StatKind` (`stddevSamp`, `stddevPop`, `varSamp`, `varPop`) and `AggOp` constructors `stat4`, `stat8`, `statN`, `statR` for `stddev_samp` (alias `stddev`), `stddev_pop`, `var_samp` (alias `variance`), and `var_pop` (PostgreSQL manual §9.21, Table 9.60). `var_samp`/`stddev_samp` return `NULL` when non-null count `n < 2`, else `(n·S₂ - S₁²) / (n·(n - 1))` (and `sqrt`); `var_pop`/`stddev_pop` return `NULL` when `n = 0`, `0` when `n = 1` (or `NaN` on `real`/`numeric` `NaN`/`±Inf`), else `(n·S₂ - S₁²) / n²` (and `sqrt`). `stat4`, `stat8`, and `statN` return exact `.numeric` (matching PostgreSQL) using `divNumericNonZero` (`selectDivScale`) and `sqrtNumeric`, with `aggPermInvariant = true` (`stat4`/`stat8` have `aggErrorFree = true`, while `statN` checks PostgreSQL `NUMERIC` bounds and has `aggErrorFree = false`); `statR` accumulates left-to-right in checked `float8` (`aggPermInvariant = false`, `aggErrorFree = false`). All four have `aggOnEmpty = none` and `aggDupInsensitive = false`.

**`SMALLINT` (`int2`) in `Postgres` (M5.11).** 16-bit signed integers (`SMALLINT` / `INT2`, PostgreSQL manual §8.1.1) are modelled by `.int2` with `Val .int2 := Int16`, `GKey .int2 := Int16`, `keyIsId .int2 = true`, `eqIsKeyEq .int2 = true`, and `cmp .int2 := compare (Int16.toInt x) (Int16.toInt y)`. Scalar operators cover unary `+` (`pos2`, `opErrorFree = true`), unary `-`/`abs` (`neg2`/`abs2`, `opErrorFree = false`), checked 16-bit `+`/`-`/`*`/`/`/`%` (`add2`/`sub2`/`mul2`/`div2`/`mod2`, `opErrorFree = false`; `-32768 / -1` overflows while `-32768 % -1 = 0`), widening casts `int2 → int4`/`int`/`numeric`/`real` (`opErrorFree = true`), and checked narrowing casts `int4`/`int`/`numeric`/`real → int2` (`opErrorFree = false`). Implicit numeric promotion follows `int2 < int4 < int < numeric < real` (and `date ± int2`, `round(numeric, int2)`, `substring(text FROM int2 [FOR int2])` widen `int2` to `int4`). Aggregates add `sum2 : [.int2] → .int` (`aggErrorFree = false`), `avg2 : [.int2] → .numeric` (`aggErrorFree = true`), and `stat2 k : [.int2] → .numeric` (`aggErrorFree = true`). Untyped SQL integer literals remain `int4`/`int`/`numeric`, matching PostgreSQL.

**Precedence.** A dialect's semantics comes from **its engine specification and ISO/IEC 9075 (the SQL standard)** first — for `Postgres`, integer overflow (`SQLSTATE 22003`) and division or remainder by zero (`SQLSTATE 22012`) are errors, `/` truncates toward zero, `%` has the sign of the dividend, text compares by code point (`C` collation), and `NULL` sorts largest by default (`NULLS LAST` for `ASC`, `NULLS FIRST` for `DESC`). The conformance corpus (§9) validates this model and settles implementation-defined points where the specification leaves a choice. A dialect's semantics is never bent away from PostgreSQL / ISO SQL to absorb optimizer short-circuiting in a test suite (§6.3, §9.3).

Every rewrite law and the `Dialect` interface remain polymorphic over any `LawfulDialect D`.

### 5.1 Three equalities

| Notion | Defined by | Used by |
|---|---|---|
| Identity | `DecidableEq (Val t)` | Substitution of equals, constant propagation |
| Grouping equality | `gkey a = gkey b`, with `NULL` equal to `NULL` | `distinct`, grouping, set operations, `notDistinct` |
| SQL `=` | `evalEq`, `NULL` if either side is `NULL` | `eq`, join conditions |

When `gkey` is not injective, `distinct`, grouping and the set operations return **some** member of each key class, which is implementation-defined choice (§6.2). Rules that move an expression across such an operator require the expression to respect key equality, which holds automatically when `keyIsId` is true for the types involved.

### 5.2 Where each dialect difference lives

| Difference | Home |
|---|---|
| Integer overflow, division, casts, string and date functions | `evalOp` |
| `NaN`, `-0.0`, `numeric` scale, collations | `gkey`, `cmp`, `evalEq`; collation is part of `Ty` |
| Empty string equals `NULL` | `Val` (the empty string is not a value) |
| Default `NULL` ordering | `nullsFirst` is explicit on every sort key |
| Scalar subquery returning several rows | `ScalarMode` on the `scalar` constructor |
| `UNIQUE` with `NULLS [NOT] DISTINCT` | A field of each unique constraint |
| Current time, time zone, session settings | `Env` |

---

## 6. Semantics

### 6.1 Shape

```lean
structure Model (D : Dialect) where
  db  : DB D            -- a finite bag of rows for each table
  env : D.Env
  interpOp   : ∀ {ts : Schema D} {t : D.Ty},
                 OpaqueOp D ts t → Row D ts → Outcomes (Option (D.Val t)) := ...
  interpPlan : ∀ {ins : List (Schema D)} {out : Schema D},
                 OpaquePlan D ins out → HList (Bag D) ins → Outcomes (Bag D out) := ...
  -- plus totality (`*_nonempty`) and flag obligations (`*_errorFree`, `interpOp_strict`, `*_deterministic`),
  -- all with default values so existing `Model` constructions need not supply them.

abbrev Bag (s : Schema D) := Multiset (Row D s)
inductive Outcome (α : Type) where | ok (val : α) | err | diverge
abbrev Outcomes (α : Type) := Set (Outcome α)

noncomputable def eval  (M : Model D) : Plan D Γ s → Valuation Γ → Outcomes (Bag s)
noncomputable def evalE (M : Model D) : Expr D Γ t → Valuation Γ → Outcomes (Option (D.Val t))
noncomputable def evalQ (M : Model D) : Query D params out → Row D params → Outcomes (List (Row D out))
```

- `Valuation Γ` assigns a row to each row frame and a bag to each relation variable. Both `DB` and the relation frames of `Valuation` hold lists, read as bags (a `Multiset` is a quotient of `List`), so `exec` and `eval` share one database and one valuation type.
- `M ⊨ C` says the database satisfies a list of constraints (not-null, unique, primary key, foreign key).
- Each outcome is `Outcome.ok val` (a successful result), `Outcome.err` (a SQL runtime error such as division by zero or cardinality violation), or `Outcome.diverge` (non-termination of a recursive `letRec` fixpoint). Separating `diverge` from `err` ensures that `RefinesRemoveErr` (§6.5) permits removing SQL runtime errors without licensing the replacement of a non-terminating query by an arbitrary terminating one. A set with more than one element means implementation-defined choice.
- `eval` is set-valued from M1 so its type never changes, although every Core plan has exactly one outcome when `gkey` is injective. A Core query can have several: ties in its ordering.
- **Totality** is a theorem: `eval` is never empty.
- `Model` is a structure with default-valued `interpOp` and `interpPlan` fields (M7.1), so interpretations of uninterpreted pure (side-effect-free) scalar and relational operators extend `Model` without changing any law signature. Every `Model` satisfies totality (`interpOp_nonempty`, `interpPlan_nonempty`), unconditional termination (`interpOp_terminates`, `interpPlan_terminates` — opaque operators are total terminating SQL operators, never diverging recursive queries), and the declared flags on `OpaqueOp`/`OpaquePlan` (`errorFree` → `.err ∉ ...`; `strict` → `Row.hasNull xs = true → interpOp op xs = Outcomes.pure none`; `deterministic` → `∃ r, ... = {r}`). Because `Outcomes` models pure non-deterministic choice rather than mutable state, I/O, or probability distributions — and even `.equiv` rules (`andComm`, `joinComm`, `unionComm`, `filterPushUnion`, `projectPushUnion`, etc.) reorder or change the evaluation order of subtrees — stateful, side-effectful, or DML operators must be kept outside `sqlemma` (never wrapped as `OpaqueOp`/`OpaquePlan`). Pure volatile functions (e.g. `random()`) may be modeled with `deterministic = false`, and rules that collapse duplicate evaluations (`andSelf`, `orSelf`, `coalesceSelf`) require `a.deterministic`. In `exec`, encountering an opaque operator returns `.error .opaqueOp` (mapped to `unsupported "opaque operator"` in `Runner/Handler.lean` and skipped by the falsifier).

### 6.2 Sources of choice

Expressions are deterministic except through the subqueries and non-deterministic `OpaqueOp`s (`deterministic = false`) they contain. Choice arises only from:

- the representative returned for a key class when `gkey` is not injective
- `limit`, and the ordering at the query root, when the sort keys do not totally order the input
- order-sensitive aggregates without a total order on their input
- window functions (`window`) when a partition's `orderBy` keys do not totally order the partition
- `scalar` in `anyRow` mode
- non-deterministic `OpaqueOp` and `OpaquePlan` nodes (`deterministic = false`)

### 6.3 Errors and divergence

There is one SQL runtime error value (`Outcome.err`) and one non-termination value (`Outcome.diverge`).

- **Operators absorb errors and divergence.** A plan operator evaluates all its children and all its expressions on all the rows they apply to: in sequential composition (`Outcomes.bind`), `.err` yields `.err` and `.diverge` yields `.diverge`; in simultaneous binary composition (`Outcomes.both`), `.err` paired with `.ok`/`.err` yields `.err`, `.diverge` paired with `.ok`/`.diverge` yields `.diverge`, and `.err` paired with `.diverge` (in either order) yields `{.err, .diverge}` so binary operators (`and`, `or`, `join`, `setOp`, `evalBagMap`, `evalBagFilter`) remain symmetric and never let one operand's error erase another operand's divergence.
- **`and`, `or` evaluate both operands**; the result is `.err` if either errors, `.diverge` if either diverges (both `{.err, .diverge}` if one errors and the other diverges), and otherwise the Kleene value. Operand order is irrelevant.
- **`ite c a b`** evaluates `c`, then `a` if `c` is true and `b` otherwise (including `NULL`).
- **`coalesce a b`** evaluates `a`, and `b` only if `a` is `NULL`.
- **`call`** evaluates every argument.
- **`quant`** evaluates its predicate on every row of the subquery.
- **A subquery expression** (`scalar`, `quant`) evaluates its plan every time the expression is evaluated: once per row of the operator that holds it, so not at all over an empty input, and any error or divergence of its plan is the expression's. (`execQ` computes a subquery that does not read its row once, which gives the same result; §12.)
- **Joins** evaluate the condition on every pair, including for `semi` and `anti`.
- **A `depJoin`** evaluates its right side once per left row, so not at all when the left is empty. A `join` of any kind evaluates its right side once, even when the left is empty.
- **`letRel b body`** evaluates `b` once, even when `body` never reads it, and any error or divergence of `b` is the plan's.
- **`letRec all base step body`** evaluates `base` (deduplicating when `all = false`), iterates `step` over the working table until empty (yielding `Outcome.diverge` whenever an infinite non-empty working-table trace `Diverges` exists, with `exec` returning `.outOfFuel` → `tooLarge` if recursion fuel is exhausted), and evaluates `body` with the accumulated bag; any error or divergence in `base`, a reached `step` iteration, or `body` is the plan's.

This is the most error-prone reading SQL permits at run time. An engine that short-circuits `AND`, stops a semi-join at the first match, or skips dead rows is an error-removing refinement of it. A query that needs a guaranteed guard uses `CASE`.

**Exception: plan-time constant folding.** PostgreSQL evaluates a constant subexpression (one that reads no column) when it plans the query, before any row is read (PostgreSQL manual §4.2.14, §9.18.1). An error there is raised even where `eval` never evaluates the subexpression: in a `CASE` branch or a later `COALESCE` argument that no row reaches, or over an empty input. With `u` holding one row `x = 0` and `e` empty:

| Query | PostgreSQL | `eval` / `exec` |
|---|---|---|
| `SELECT CASE WHEN x > 0 THEN 1/0 ELSE 1 END FROM u` | division by zero | `1` |
| `SELECT COALESCE(x, 1/0) FROM u` | division by zero | `0` |
| `SELECT 1/0 FROM e` | division by zero | no rows |
| `SELECT 1 FROM e WHERE 1/0 = 1` | division by zero | no rows |

On a query with a constant subexpression that can fail, PostgreSQL is therefore not a refinement of `eval`: it can fail where `eval` cannot. `eval` keeps the run-time reading above. **Consequence:** a certificate at any relation of §6.5, `Equiv` included, does not promise PostgreSQL's error behaviour on such a query; either side may fail in PostgreSQL at plan time where `eval` gives results.

### 6.4 Semantics by operator

| Construct | Meaning |
|---|---|
| `filter p e` | Rows of `p` on which `e` is `TRUE` |
| `project p es` | One output row per input row |
| `distinct p` | One member of each key class of `p` |
| `join inner/left/full` | Pairs on which the condition is `TRUE`; unmatched rows padded with `NULL` on the outer sides |
| `setOp` | Per key class with multiplicities `m`, `n`: `UNION ALL` gives `m + n` (distinct: `1` if `m + n > 0`); `INTERSECT ALL` gives `min m n` as a sub-bag `out ≤ bl + br` (distinct: `1` if `m > 0 ∧ n > 0`); `EXCEPT ALL` gives `m − n` floored at zero as a sub-bag `out ≤ bl` (distinct: `1` if `m > 0 ∧ n = 0`, never keeping a key present on the right) |
| `aggregate p g aggs` | For `keys`: one row per non-empty key class. For `scalar`: exactly one row. Each call filters, projects its arguments, deduplicates by key if `distinct`, takes any permutation consistent with its sort keys, and applies `evalAgg` |
| `window p calls` | For any list presentation of `p`, each call partitions by `partitionBy`, takes any permutation of each partition consistent with `orderBy`, evaluates `rowNumber`/`rank`/`denseRank` or framed `evalAgg` (`rows` or `range` peer groups), and appends the computed columns to each input row |
| `limit p keys fetch offset` | Any ordering of `p` consistent with `keys`; drop `offset` rows, keep `fetch` |
| `join semi` / `anti` | Left rows with some / no right row making the condition `TRUE` |
| `join antiNA` | Left rows for which the condition is `FALSE` on every right row |
| `join mark` | Left row plus a flag: `TRUE` if some pair is `TRUE`, else `NULL` if some pair is `NULL`, else `FALSE` |
| `join mark2` | Left row plus a flag: `TRUE` if some pair is `TRUE`, else `FALSE` |
| `join single` | As `left`, but an error if any left row has more than one match |
| `depJoin k` | As `join k`, with the right side evaluated separately for each left row |
| `letRel b body` | Evaluate `b` once; evaluate `body` with the relation variable bound to that bag |
| `letRec all base step body` | Evaluate `base` (deduplicating when `all = false`), iterate `step` over the working table (bound at `relRef .here`) until empty (`UNION ALL` appends; `UNION` keeps only rows with unseen keys), and evaluate `body` with the accumulated bag |
| `relRef v` | The bag bound to `v` by the enclosing `letRel` or `letRec` |
| `scalar q` | `NULL` for no rows, the value for one row; for more, an error or any row's value, by mode |
| `quant any q e` | Kleene `OR` of `e` over the rows of `q`; `FALSE` when empty |
| `quant all q e` | Kleene `AND` of `e` over the rows of `q`; `TRUE` when empty |
| `notDistinct a b` | Key equality with `NULL` equal to `NULL`; never `NULL`, never an error of its own |

### 6.5 Relations

All three are stated for plans of the same context and schema, under constraints `C`, for all models `M ⊨ C` and all valuations. Write `O₁`, `O₂` for the outcome sets of the original and rewritten plan.

| Relation | Definition | Meaning |
|---|---|---|
| `Equiv` | `O₂ = O₁` | Indistinguishable |
| `Refines` | `O₂ ⊆ O₁` | The rewrite may narrow implementation-defined choice |
| `RefinesRemoveErr` | `.err ∉ O₁ → O₂ ⊆ O₁` | If the original cannot raise a SQL runtime error, the rewrite cannot error and returns one of its outcomes (preserving `.diverge` — a diverging query without `.err` cannot be replaced by a terminating one). If the original can raise `.err`, the rewrite is unconstrained |

Each relation implies the next, each is reflexive and transitive, and each is a congruence for every constructor (`Laws/Congruence.lean`). A chain of rules therefore satisfies the weakest relation used in it.

**Every law is stated at the strongest relation that holds.** A law that is `Equiv` only under a side condition is stated twice: once with the condition at `Equiv`, once without it at the weaker relation. Laws that drop an operand or subplan (such as `filter_false`, `limit_zero`, `join_false`, `and_false`, `or_true`, `ite_self`, `isNull_notNull`, `letRel_unused`, `letRec_unused`, `except_self`, `intersect_empty`, `except_empty_left`), or that move a potentially diverging computation past a potentially erroring one, require `Terminates` on the dropped/reordered operand even at `RefinesRemoveErr` so non-terminating `letRec` queries are never silently discarded or turned into different outcomes (counterexample `divergingPlan_not_refinesRemoveErr_empty` in `Tests/M6Rewrite.lean`). Every law that relies on expression determinism states `Expr.Deterministic` or `Exprs.Deterministic` explicitly, and its rule discharges it with the `deterministic` analysis on expressions (§7): since M3.1 an expression can hold a subquery, and `scalar .anyRow` over two rows has two outcomes.

**Expected classification of common rewrites.** These are predictions to be confirmed or corrected by proof. `ErrorFree` is the analysis of §7.

| Rewrite | Relation |
|---|---|
| `a AND b` ↔ `b AND a`; join commutation | `Equiv` |
| Commutativity and associativity of `AND`/`OR`; De Morgan; `NOT NOT a → a`; dropping a `TRUE` from `AND` or a `FALSE` from `OR`; `CASE` on a literal condition; `COALESCE` with `NULL`, reassociated, or with a non-`NULL` first operand; idempotence of `AND`/`OR`/`COALESCE` (requires `Expr.Deterministic a`) | `Equiv` (proved, `Laws/Boolean.lean`) |
| `a AND FALSE → FALSE`, `a OR TRUE → TRUE` (either side) | Needs `Terminates a`; then `Equiv` if `ErrorFree a`, else `RefinesRemoveErr` (proved) |
| `CASE WHEN c THEN a ELSE a END → a` | Needs `Terminates c`; then `Equiv` if `ErrorFree c`, else `RefinesRemoveErr` (proved) |
| `x IS NULL → FALSE` for `x` never `NULL` | Needs `Terminates x`; then `Equiv` if `ErrorFree x`, else `RefinesRemoveErr` (proved) |
| Split `σ[a ∧ b](P)` into `σ[b](σ[a](P))` | Needs `Terminates b` (for `RefinesRemoveErr`, or `ErrorFree b ∧ Terminates b` for `Equiv`, and `ErrorFree a ∨ Terminates b` / symmetric no-mix); `Equiv` if `ErrorFree b ∧ Terminates b`, else `RefinesRemoveErr` given `Terminates b` (proved) |
| Merge `σ[b](σ[a](P))` into `σ[a ∧ b](P)` | `Equiv` if `ErrorFree b ∧ Terminates b`; otherwise not a law (proved) |
| Commute `σ[b](σ[a](P))` into `σ[a](σ[b](P))` | Needs `ErrorFree b ∧ Terminates b` (the predicate that moves inward); then `Equiv` if `ErrorFree a ∧ Terminates a`, else `RefinesRemoveErr` given `Terminates a` (proved) |
| Drop `σ[true](P)` | `Equiv` (proved) |
| Push a filter through `UNION ALL` into both inputs | `Equiv` when `ErrorFree e` or `(ErrorFree l ∧ ErrorFree r)` or `(Terminates l ∧ Terminates r ∧ Terminates e)` (proved) |
| Push a filter below `distinct` | `Refines`; `Equiv` if the filter respects keys and `keyIsId boolTy` (proved) |
| Push a filter below a `project` (the predicate reads each projected column as its expression) | `RefinesRemoveErr` given `Exprs.Deterministic` and `Exprs.Terminates`; `Equiv` if also `Exprs.ErrorFree` (proved) |
| Move a filter into an inner join's condition | `Equiv` if the filter is `ErrorFree` and `Terminates`; otherwise not a law (proved) |
| Push a filter below one side of an inner join | Needs the filter `ErrorFree` and `Terminates` (and deterministic for `Equiv`); then `Equiv` if the join condition is `ErrorFree` and `Terminates`, else `RefinesRemoveErr` given `Terminates c` (proved) |
| Ternary partition: `(σ[e](P) ∪ σ[¬e](P)) ∪ σ[e IS NULL](P)` into `P` | `RefinesRemoveErr` given `Terminates e`; `Refines` if `ErrorFree e ∧ Terminates e`; `Equiv` if also `Expr.Deterministic e` and `Plan.Deterministic P`, since the left side evaluates `P` and `e` three times (proved) |
| Join association | Needs the condition that moves inward `ErrorFree` and `Terminates` (and conditions deterministic); then as above |
| Prune an unused projected expression: `π[cs](π[es](P))` into `π[es.select cs](P)` for a column list `cs` | `Equiv` if `Exprs.Deterministic es`, `Exprs.Terminates es`, and every expression `cs` drops is `ErrorFree`, else `RefinesRemoveErr` given `Exprs.Deterministic es` and `Exprs.Terminates es` (proved) |
| Fuse `π[es₂](π[es₁](P))` into `π[es₂[es₁]](P)` (each inner column read as its expression) | `Equiv` if `Exprs.Deterministic es₁`, `Exprs.Terminates es₁`, and `ErrorFree es₁`, else `RefinesRemoveErr` given `Exprs.Deterministic es₁` and `Exprs.Terminates es₁`: the fused form skips inner expressions the outer list does not read, or reads only lazily (proved) |
| Drop an identity projection `π[c₀, …, cₙ](P)` | `Equiv` (proved) |
| Push a projection through `UNION ALL` into both inputs | `Equiv` when `ErrorFree es` or `(ErrorFree l ∧ ErrorFree r)` or `(Terminates l ∧ Terminates r ∧ Terminates es)` (proved) |
| Replace `σ[false](P)` or `σ[NULL](P)` by an empty `values` | Needs `Terminates P`; then `Equiv` if `P` is `ErrorFree`, else `RefinesRemoveErr` (proved) |
| Replace `l ⋈[false] r` or `l ⋈[NULL] r` by an empty `values` | Needs `Terminates l ∧ Terminates r`; then `Equiv` if `l` and `r` are `ErrorFree`, else `RefinesRemoveErr` (proved) |
| Split a conjunct off an inner join's condition: `l ⋈[c ∧ e] r` into `σ[e](l ⋈[c] r)` | Needs `Terminates e`; then `Equiv` if `ErrorFree e`, else `RefinesRemoveErr` (proved) |
| `UNION ALL` commutativity, associativity, and dropping an empty `values` input on either side; `δ(δ(P))` into `δ(P)`, for any dialect; `δ` over a `values` of zero rows or one row | `Equiv` (proved) |
| Remove `distinct` over a unique key | `Equiv` (proved, `Laws/Distinct.lean`) |
| Outer join to inner (`LEFT → INNER`) or left (`FULL → LEFT`) under a null-rejecting filter | `Equiv` if the filter is `ErrorFree`, else `RefinesRemoveErr` (proved, `Laws/OuterJoin.lean`) |
| Eliminate a `LEFT JOIN` over a unique / at-most-one-row right side when output reads only left columns | Needs `Terminates r ∧ Terminates c`; then `Equiv` if the right side and condition are `ErrorFree`, else `RefinesRemoveErr` (proved, `Laws/JoinElim.lean`) |
| Eliminate an `INNER JOIN` over a `NOT NULL` foreign key targeting a unique key when output reads only left columns | `Equiv` given `eqIsKeyEq` on the key types (proved, `Laws/JoinElim.lean`) |
| Push a grouping-key filter below `aggregate` | Needs `RespectsKeys` and `keyIsId boolTy`; `Equiv` if `aggs` is `ErrorFree`, else `RefinesRemoveErr` (proved, `Laws/Aggregate.lean`) |
| Eliminate key-only `aggregate` (`γ[cols; []](P) → π[cols](P)`) or drop call `DISTINCT`/`ORDER BY` over a unique key; drop `DISTINCT`/`ORDER BY` on `aggDupInsensitive` calls with injective argument keys | `Equiv` (proved, `Laws/Aggregate.lean`) |
| `UNION DISTINCT` / `INTERSECT` commutativity, associativity, empty identity (`UNION DISTINCT`); `EXCEPT DISTINCT` empty right (`→ distinct`) | `Equiv` (proved, `Laws/SetOp.lean`) |
| `INTERSECT` empty annihilator; `EXCEPT` empty left annihilator | Needs `Terminates` on the remaining side; then `Equiv` if it is `ErrorFree`, else `RefinesRemoveErr` (proved, `Laws/SetOp.lean`) |
| `EXCEPT ALL` empty right (`P \ ∅ → P`) | `Equiv` if every output column has `keyIsId`, else `Refines` (proved, `Laws/SetOp.lean`) |
| `UNION DISTINCT` / `INTERSECT DISTINCT` self-idempotence (`P ∪_d P`, `P ∩_d P → δ(P)`) | `Refines`; `Equiv` if `Plan.Deterministic P` (proved, `Laws/SetOp.lean`) |
| `EXCEPT` (`ALL` or `DISTINCT`) self-cancellation (`P \ P → ∅`) | Needs `Terminates P`; then `RefinesRemoveErr`, or `Equiv` if `ErrorFree P` and `Deterministic P` (proved, `Laws/SetOp.lean`) |
| Drop `limit` with `fetch = some 0` | Needs `Terminates` on input; then `Equiv` if input is `ErrorFree`, else `RefinesRemoveErr` (proved, `Laws/Limit.lean`) |
| Drop vacuous `limit` (`fetch = none`, `offset = 0`); push `LIMIT n OFFSET k` into `UNION ALL` as `LIMIT (n + k) OFFSET 0` | `Equiv` (proved, `Laws/Limit.lean`) |
| Push `limit` below `project` when every sort key pulls through a column projection | `RefinesRemoveErr` given `Exprs.Deterministic` and `Exprs.Terminates`; `Equiv` if also `Exprs.ErrorFree` (proved, `Laws/Limit.lean`) |
| Add a tie-breaking key to a `limit` | `Refines` (proved, `Laws/Limit.lean`) |
| A filter on `quant any`, `quant all` or the negation of either to a `semi` or `antiNA` `depJoin` (`NOT q ALL e` is `semi` on `NOT e`, `q ALL e` is `antiNA` on `NOT e`) | `Equiv` (proved, `Laws/Subquery.lean`) |
| The first subquery in a strict position of a `project` list or `filter` predicate to a column computed by a `mark` (`quant`) or `single`-on-`TRUE` (`scalar errorOnMany`) `depJoin` below the node; never from a lazy position (§8.1) | `Equiv` when the extracted subquery `Terminates` and either the residual expression `Terminates` or the subquery is `ErrorFree` (proved, `Laws/Subquery.lean`) |
| `depJoin` with an uncorrelated right side to `join`, every kind | Needs the right side `ErrorFree` and `Terminates` (a `join` evaluates it even when the left is empty; counterexample in `Tests/Decorrelate.lean`); then `Refines`, since a `depJoin` may resolve the right side's choice differently for each left row; `Equiv` if the right side is also `Plan.Deterministic` (proved, `Laws/DepJoin.lean`) |
| `single` join (dependent or not) to `left` join | `Equiv` given `Plan.AtMostOneRow` of the right side, else `RefinesRemoveErr` (proved, `Laws/DepJoin.lean`; counterexample at `Equiv`: a left row with two matches) |
| `antiNA` join (dependent or not) to `anti` join | `Equiv` if the condition is never `NULL` (`Expr.NotNull`) (proved, `Laws/DepJoin.lean`) |
| A filter at the top of a `depJoin`'s right side into its condition, as `CASE WHEN e THEN c ELSE FALSE END`, every kind | `Equiv` when `(Terminates e ∨ ErrorFree c)` and `(ErrorFree e ∨ Terminates c)` (proved, `Laws/DepJoinPush.lean`). Folding it in as `e AND c` is not a law: it evaluates `c` on the rows `e` drops (counterexample in `Tests/DepJoinPush.lean`) |
| A column projection at the top of a `depJoin`'s right side above the join (the condition reads each projected column as the column it selects), every kind | `Equiv` (proved, `Laws/DepJoinPush.lean`) |
| A `depJoin` of any kind to its domain form: bind the left input `L` with `letRel`, take the dependent join of the domain `δ(L)` with the right side, and join it back to `L` with the same kind on `CASE WHEN x IS NOT DISTINCT FROM d THEN c ELSE FALSE END`, dropping the domain row | Needs `keyIsId` on every column of `L` (counterexample with `0.0` and `-0.0` in `Tests/DepJoinPush.lean`), the right side `Plan.Deterministic` and `Plan.Terminates`, and `(Plan.ErrorFree r ∨ Expr.Terminates c)`; then `Equiv` (proved, `Laws/DepJoinPush.lean`). The `letRel` makes `L` evaluated once, so `L` needs no hypothesis |
| An `inner` `depJoin` on `TRUE` of `L` with a scalar aggregate `γ[∅; F](P)` to the general form: bind `L` with `letRel`, aggregate `P`'s dependent join with `L` grouped by `L`'s columns, left-join `L` back on `IS NOT DISTINCT FROM` every column, and substitute `aggOnEmpty` for each aggregate where the rejoin found no group (`aggregateOverDomain`) | Needs `L`'s rows unique by grouping key (`Plan.UniqueKeys` on all its columns: counterexample with a duplicate left row in `Tests/DepJoinPush.lean`, where the original gives each copy its own count and the rewrite gives both the doubled count) and `(Plan.Terminates P ∨ AggCalls.ErrorFree F)`; then `Equiv`, with no `keyIsId` (two left rows sharing a group would already break uniqueness) (proved, `depJoin_aggregate` in `Laws/DepJoinAggregate.lean`). `left` and `single` reach it through the domain form, whose domain is unique by construction |
| An `inner` `depJoin` on `TRUE` of `L` with a set operation `P₁ op P₂` (any of the six) to the set operation of the two dependent joins, `(L ⋈dep[TRUE] P₁) op (L ⋈dep[TRUE] P₂)` | Needs `L`'s rows unique by grouping key (`Plan.UniqueKeys` on all its columns: counterexample with the left row `1` twice in `Tests/DepJoinPush.lean`, where the distinct `EXCEPT` and `UNION` keep both copies' rows and the rewrite one) and `L` `Plan.Deterministic` (it is evaluated twice on the right); then `Equiv`, with no `keyIsId` (proved, `depJoin_setOp` in `Laws/DepJoinSetOp.lean`). Only `UNION ALL` would hold without uniqueness; not stated separately |
| An `inner` `depJoin` on `TRUE` of `L` with `distinct P` to `distinct (L ⋈dep[TRUE] P)` | Needs `L`'s rows unique by grouping key (counterexample with the left row `1` twice in `Tests/DepJoinPush.lean`: one row per copy in the original, one for both rewritten); then `Equiv`, with `L` evaluated once on each side, so no determinism and no `keyIsId` (proved, `depJoin_distinct` in `Laws/DepJoinSetOp.lean`, through the distinct `UNION` with no rows). Not a law for `single` (two equal right rows fail only without the `DISTINCT`, pinned) |
| An `inner` `depJoin`'s condition `c` to a filter above the same join on `TRUE`: `L ⋈dep[c] P` to `σ[c](L ⋈dep[TRUE] P)` | `Equiv` when `(Plan.Terminates P ∨ Expr.ErrorFree c)` and `(Plan.ErrorFree P ∨ Expr.Terminates c)` (proved, `depJoin_inner_filter` in `Laws/DepJoinInner.lean`). The three laws below are proved on `TRUE` and lifted through it; the rules emit no filter when `c` is the literal `TRUE` (`Plan.filterUnlessTrue`) |
| An `inner` `depJoin` with any projection `π[es](P)` (the expressions may compute, and read the left row) at the top of its right side to the projection of `L ⋈dep[TRUE] P` to `L`'s columns and `es`, the condition in a filter above | `Equiv` when `P`/`es` and `(π[es](P))`/`c` cannot mix divergence with error (proved, `depJoin_project_exprs` in `Laws/DepJoinInner.lean`). `inner` only: for `left` a computed column is `NULL` on an unmatched left row in the original and is computed on the padding when lifted (counterexample `COALESCE(y, 0)` in `Tests/DepJoinPush.lean`); the other kinds go through the domain form |
| An `inner` `depJoin` with an `inner` join `P₁ ⋈[e] P₂` on its right side, `P₂` uncorrelated (it is `P₂'` weakened), to `π[assoc]((L ⋈dep[TRUE] P₁) ⋈[e'] P₂')`, the condition in a filter above | Needs `P₂'` `ErrorFree` and `Terminates` (the join evaluates it over an empty `L`, the original does not: counterexample in `Tests/DepJoinPush.lean`), plus no error/divergence mix between `P₁`/`e` and the right join/`c`; then `Refines`, since the original may resolve `P₂`'s choice differently for each left row (as for `depJoin` to `join`); `Equiv` if `P₂'` is also `Plan.Deterministic` (proved, `depJoin_join` and `depJoin_join_equiv` in `Laws/DepJoinInner.lean`). With only `P₁` uncorrelated the join is commuted (`join_comm`) under the `depJoin`, `Equiv`. Both inputs correlated: not handled |
| An `inner` `depJoin` with a one-row `VALUES (es)` (reading the left row) to `π[L's columns, es](L)`, the condition in a filter above | `Equiv` when `(Exprs.Terminates es ∨ Expr.ErrorFree c)` and `(Exprs.ErrorFree es ∨ Expr.Terminates c)` (proved, `depJoin_values` in `Laws/DepJoinInner.lean`). Several rows: not handled (it would need `L` deterministic, evaluated once per row in a `UNION ALL`) |

Rewrites marked "not a law" would introduce errors the original could not raise. A relation that permits them is listed in §10.

### 6.6 Executable semantics

`Core/Exec.lean` is a computable, list-based evaluator that resolves every choice deterministically.

- **Agreement theorem:** the outcome `exec` returns, read as a bag, is in `eval`.
- **Concrete tests:** `#guard` tests pin `exec` on small inputs for every constructor: `NULL`s, duplicates, empty inputs, and erroring rows.
- **Conformance:** the suites of §9 run through `exec`.
- **Falsification before proof:** both sides of a candidate law are evaluated on hand-written cases and across the conformance corpus, so a false law is found in seconds instead of after a failed proof.

---

## 7. Verified analyses

Each analysis is a computable function with a soundness theorem against `eval`. None is cached.

| Analysis | Soundness statement | Stage |
|---|---|---|
| `errorFree e` / `errorFree p` | No evaluation yields `.err` (and implies `terminates`) | M1 |
| `terminates e` / `terminates p` | No evaluation yields `.diverge` (every non-recursive plan terminates; `letRec` terminates statically when `base = values .nil` or `step = values .nil` with terminating `base` and `body`) | M6.3 |
| `notNull p i` | Column `i` is never `NULL` | M1 |
| `nullRejects e i` | `e` is not `TRUE` when column `i` is `NULL` | M1 |
| `respectsKeys e` | `e` gives key-equal results on key-equal inputs | M1 |
| `deterministic e` / `deterministic p` | The outcome set is a singleton (and implies `terminates`) | M1 (extended in M2; on expressions in M3.1) |
| `uniqueKeys p ks` | No two rows of `p` agree on `ks` by key equality | M2 |
| `funcDeps p lhs rhs` | Rows agreeing on `lhs` agree on `rhs` | M2 |
| `atMostOneRow p` | `p` returns zero or one row | M2 |

`errorFree` is the analysis the laws lean on most: it turns the conditional rows of §6.5 into `Equiv`.

- **Property and analysis.** Each analysis comes with a semantic property over `eval` (`Plan.ErrorFree`, `Plan.NotNull`, `Expr.NullRejects`, `Expr.RespectsKeys`, `Plan.Deterministic`, `Plan.AtMostOneRow`, `Plan.UniqueKeys`, `Plan.FuncDep`) and a theorem that the analysis implies it. Laws take the property as a hypothesis; rules check the analysis.
- **Conservative.** `true` is a guarantee and `false` means "not shown". Each analysis documents what it gives up and how that could be recovered.
- **Only dialect flags.** The analyses know a dialect through `opStrict`, `opErrorFree`, `eqIsKeyEq` and `keyIsId` alone. So in M1 a function is never known to be non-`NULL` on non-`NULL` arguments, a function respects keys only where its argument types have injective keys, `AND`, `OR`, `NOT` and `CASE` respect keys only where `keyIsId boolTy` holds, and `Plan.deterministic` holds on `distinct` and `UNION` (non-`ALL`) when every output column type has `keyIsId`. Flags that would lift these are added to `Dialect` when a law needs them.
- **`respectsKeys` gives key-equal results, not equal ones.** A law that needs equal truth values on key-equal rows (a filter pushed below `distinct`) also takes `keyIsId boolTy`.
- **Constraints (`Core/Constraint.lean`, `Core/Semantics.lean`).** The `Constraint D` data type (`notNull`, `unique` with explicit `nullsNotDistinct`, `primaryKey`, `foreignKey`) lives in the compute layer so static analyses (`notNullWith`, `atMostOneRow`, `uniqueKeys`, `funcDeps`) and rules can inspect `C : List (Constraint D)` without importing Mathlib; its semantic meaning `Constraint.Holds` (`M ⊨ C`, including PostgreSQL `NULLS [NOT] DISTINCT` and `MATCH SIMPLE` foreign keys) lives in `Core/Semantics.lean`. `Plan.notNullWith C` reads `notNull` and `primaryKey` constraints on `scan` (`Plan.notNull := Plan.notNullWith []`). `uniqueKeys C` requires either `primaryKey`, `unique` with `nullsNotDistinct = true`, or `unique` whose columns are all guaranteed `NOT NULL` by `C`.
- **`notNull` and `nullRejects` share one abstract interpretation** of an expression's possible truth values (`NULL`, `TRUE`, `FALSE`) from what is known about its variables.
- **Subqueries (M3.1) are answered conservatively.** `errorFree`: `scalar .errorOnMany` is `false` (it fails on two rows, and no row-count analysis is consulted; *upgrade path:* `atMostOneRow` of its plan), `scalar .anyRow` and `quant` are error-free when their plan and predicate are. The truth-set interpretation reads a subquery as any truth value (*upgrade path:* `EXISTS` is never `NULL`). `respectsKeys` is `false` on a subquery, which may read the outer row through any of its nodes. `deterministic`: `scalar .errorOnMany` and `quant` are deterministic when their plan (and predicate) are, and `scalar .anyRow` is not (*upgrade path:* `atMostOneRow`). Every expression without a subquery is deterministic, so the analysis answers `true` on every M1/M2 expression, as the removed theorem `Expr.deterministic_core` did.
- **Join kinds and binders (M3.2) are answered conservatively.** `errorFree`: a `join` or `depJoin` of kind `single` is `false` (it fails on two matches; *upgrade path:* `atMostOneRow` of the right side), every other kind is error-free when its sides and condition are; `letRel` when both plans are; `relRef` always. `notNullWith`: `semi`, `anti`, `antiNA` keep the left side's columns; `mark2`'s flag is never `NULL`; `mark`, `single` and `depJoin inner` keep the left side's columns only (*upgrade path:* the right side's columns for `inner`, as `join inner` already does); `letRel` reads its body with nothing known about the bound relation, and `relRef` knows nothing (*upgrade path:* carry the bound plan's facts in the context). `atMostOneRow`: a kind that gives at most one row per left row (`semi`, `anti`, `antiNA`, `mark`, `mark2`, `single`) when the left side does, and `inner`/`left` when both sides do; `relRef` is `false`, `letRel` is its body's answer. `uniqueKeys`: `semi`, `anti`, `antiNA` keep the left side's keys. `deterministic`: a `depJoin` when its sides and condition are; `letRel` is `false` (its body is evaluated on every list presentation of the bound bag, and the proof that the body's outcomes do not depend on the presentation needs a lemma that `eval` reads a relation variable only as a bag; *upgrade path:* that lemma, after which `letRel` is deterministic when both plans are), `relRef` `true`. `funcDeps` follows `uniqueKeys`, and through `semi`, `anti`, `antiNA` and `letRel` also the left input's or body's dependencies.

---

## 8. Rules, decorrelation and the normalizer

### 8.1 Rules

```lean
abbrev Rule (D : Dialect) := ∀ {Γ : Ctx D} {s : Schema D}, Plan D Γ s → Option (Plan D Γ s × Guarantee)
```

- Rule functions live in `Rewrite/` and import no Mathlib. `Guarantee` lives in the compute layer (`Core/Guarantee.lean`), so rules return the strongest relation they certify on the input rather than duplicating every conditional rule into an `Equiv` and a weaker pair.
- For each rule `r`, `Laws/` proves `r p = some (q, g) → Rel g C p q`.
- A rule that permutes or reassociates columns wraps its result in a `project` that restores the original schema. Join commutation is `join inner l r c ↦ (project (join inner r l c′) swap, .equiv)`.
- A column-mapped form of each relation (`EquivUpTo ρ`) is used inside proofs and is not part of any rule's interface.
- **No rule moves a constant subexpression that is not `ErrorFree` out of a lazy position** (a `CASE` branch, a `COALESCE` argument after the first). There `eval` evaluates it only on rows that reach it; moved out, it is evaluated on every row and can fail where the original cannot, which no relation of §6.5 allows. That PostgreSQL may already fail on the original at plan time (§6.3) does not license the move: soundness is against `eval`. This matters for M3, whose decorrelation moves subqueries out of expressions (§8.2) and must leave those in lazy positions in place.
- **Expression rules.** `abbrev ExprRule (D : Dialect) := ∀ {Γ : Ctx D} {t : D.Ty}, Expr D Γ t → Option (Expr D Γ t × Guarantee)` (in `Rewrite/Rule.lean`). `Expr.rewriteFirst r` (with `Exprs.rewriteFirst` and `Rows.rewriteFirst`) rewrites at the first position, in pre-order (the node, then its operands left to right), where `r` fires, propagating the rule's `Guarantee`. `Plan.rewriteExpr r : Rule D` lifts an expression rule to a plan rule: it applies `rewriteFirst r` to the node's own expressions (the predicate of `filter`, the list of `project`, the condition of `join`, the rows of `values`), never descending into child plans. Expression laws therefore become plan rules through the lift; `Laws/Rule.lean` proves once, by congruence, that an expression rule satisfying `r e = some (e', g) → RelE g C e e'` gives a plan rule satisfying `Plan.rewriteExpr r p = some (q, g) → Rel g C p q` (`Expr.rewriteFirst_sound`, `Plan.rewriteExpr_sound`).
- **Join condition simplification** is the Boolean rules applied to the condition through `Plan.rewriteExpr`, plus two join rules: `joinFalse` empties a join whose condition is a literal other than `TRUE`, and `joinCondSplit` moves a conjunct of the condition into a filter above the join, from where the filter rules push it below one side.
- **Laws without a rule until the IR has decidable equality.** A law whose rule would have to compare two subexpressions for syntactic equality (`a AND a → a`, `a OR a → a`, `CASE WHEN c THEN a ELSE a END → a`, `COALESCE(a, a) → a`) is proved, but has no rule: decidable equality on `Expr` needs decidable equality on `D.Op`, a `Dialect` field that arrives when M4's `checkEquiv` needs it. Until then these laws are falsified over the corpus by law probes (§9.4).
- **The ternary partition has no rule.** `(σ[e](P) ∪ σ[¬e](P)) ∪ σ[e IS NULL](P) → P` is proved (`filter_partition`, `filter_partition_refines`, `filter_partition_equiv`), but neither direction is a rule: splitting `P` needs a predicate `e` that the plan does not supply, and merging must recognise three copies of one plan, which needs decidable equality on plans (M4). All three forms are falsified over the corpus by law probes at every `filter` (§9.4).

### 8.2 Decorrelation (M3)

1. **Subquery expressions become dependent joins.** A `quant` in a filter becomes a `depJoin` of kind `semi`, `anti` or `antiNA`; elsewhere it becomes a `mark` `depJoin` followed by a use of the flag. A `scalar` becomes a `single` `depJoin`. *Implemented in M3.3* (`Rewrite/Subquery.lean`, `Rewrite/DepJoin.lean`): `filterQuantToDepJoin` emits `semi` or `antiNA` only, and `antiNAToAnti` reaches `anti` when the condition is never `NULL`; `subqueryToDepJoin` handles the first subquery in a strict position of a `project` or `filter` node (`Expr.extractSub`), with `quant all` as `NOT` of `quant any` on `NOT e`; `scalar anyRow` is not extracted. `depJoinToJoin` makes an uncorrelated, error-free `depJoin` a `join` (item 2's last step), and `singleToLeft` a `single` join `left`.
2. **Dependent joins are pushed down** through filter, project, join, aggregate, set operation, `distinct` and `values`, until the right side no longer mentions the bound frame (`strengthen` succeeds) and the `depJoin` becomes a `join`. *Implemented in M3.4* (`Rewrite/DepJoinPush.lean`) through filter (`depJoinFilter`, the filter becoming `CASE WHEN e THEN c ELSE FALSE END` in the condition) and column projection (`depJoinProject`), every kind, the set operations (`depJoinSetOp`, `inner` on `TRUE` over a unique, deterministic left input, which the domain form provides) and `distinct` (`depJoinDistinct`, `inner` on `TRUE` over a unique left input), and, for `inner` with any condition (the condition becomes a filter above, `depJoin_inner_filter`), a computing projection (`depJoinProjectExprs`), an `inner` join with one uncorrelated input (`depJoinJoin`: the uncorrelated input is joined above, `Equiv` when it is error-free and deterministic, `Refines` when only error-free; an uncorrelated first input is commuted to second) and a one-row `values` (`depJoinValues`), proved in `Laws/DepJoinInner.lean`. *Ceilings, with their upgrade paths:* the other kinds reach a computing projection, a join or `values` only through the domain form (`depJoinDomain`), whose inner dependent join these rules then push; a join with both inputs correlated is not pushed (upgrade: the domain form on each input, which needs `L` deterministic); a `values` of several rows is not pushed (upgrade: the `UNION ALL` of the per-row projections, which needs `L` deterministic); outer, semi and anti joins on the right side are not pushed.
3. **Where the right side must be evaluated once per distinct binding** (aggregates, set operations), the general Neumann–Kemper form is used: the left input is bound with `letRel`, its distinct correlated columns form a domain `D`, the dependent join is taken against `D`, and the result is joined back on `notDistinct`. Scalar aggregates rejoin `D` with a left join and substitute `aggOnEmpty` for groups with no rows. *Implemented in M3.4* as two rules: `depJoinDomain` takes the domain of all of the left input's columns (not only the correlated ones; *upgrade path:* project to the columns the right side reads, once `Plan` has a free-column analysis), for any kind, when the left input is not already unique; `depJoinAggregate` then rewrites an `inner` dependent join of a unique left input with a scalar aggregate to the grouped aggregate left-joined back (`aggregateOverDomain`). The set operations need no rejoin: over a unique, deterministic left input `depJoinSetOp` distributes the dependent join over both operands (each output row carries its left row, so per-key counts split by left row and every set operation acts on each left row's part separately). It duplicates `L` rather than binding it with `letRel`, so that the uniqueness and determinism analyses still see `distinct (relRef …)` for the pushes that follow; the `letRel` form would not need `L` deterministic (*upgrade path* if a nondeterministic domain ever reaches it).
4. **Each subquery is decorrelated atomically.** If a `depJoin` remains, the attempt is discarded and the original subquery expression is kept. *Implemented in M3.4* (`Rewrite/Decorrelate.lean`): `decorrelate C fuel` iterates, at most `fuel` times, one step that applies the first of the M3.3 rules and the M3.4 push rules to fire at the first node in pre-order (`Rule.anywhere`), and returns `none` unless the result has no `depJoin` (`Plan.hasDepJoin`). A step is taken only where it certifies `Equiv` (`Rule.equivOnly`), so `decorrelate` certifies `.equiv` (`decorrelate_sound`, by composition of the drivers' soundness theorems in `Laws/Rule.lean`: `Rule.orElse_sound`, `equivOnly_sound`, `below_sound`, `anywhere_sound`, `iterate_sound`). It never reaches into a lazy position: `Rule.anywhere` descends only through input plans (`Rule.below`), never into an expression, and the M3.3 rules extract subqueries only from strict positions (§8.1). *Ceilings:* atomicity is per plan, not per subquery: one subquery left correlated discards the whole attempt (*upgrade path:* extract and decorrelate each subquery on its own, in M4's normalizer); a step that would certify only `Refines` (`depJoinToJoin` without determinism, `singleToLeft` without `AtMostOneRow`) is not taken; the fuel bounds both the number of steps and the depth searched, and too little of it gives `none`.

### 8.3 Catalog, normalizer and equivalence checker (M4)

- A catalog entry is a name and a `Rule` (which itself emits its certified `Guarantee`). `applyAt : Path → Rule D → Plan D Γ s → Applied q g | NoMatch | BadPath` applies a rule at one node; soundness follows from congruence. One theorem, `catalog_sound`, states that every entry satisfies the `Guarantee` it emits.
- `normalize (level : Guarantee) (fuel : Nat)` applies catalog rules whose emitted guarantee is at or above `level`, in phases: simplify; decorrelate; split and push filters; merge and prune projections; simplify. It returns the plan and a trace of rules applied.
- **Theorem (`normalize_sound`):** the output is related to the input by the chosen relation.
- `checkEquiv p q` normalizes both and compares; `checkEquivWithTrace` (`Sqlemma/EquivSearch.lean`, `Sqlemma/EquivSearchSound.lean`) extends it with a bounded bidirectional (meet-in-the-middle) search over the 24 `.equiv` reordering and algebraic rules (`filterComm`, `filterIntoJoin`, `joinComm`, `joinAssocRight`, `joinAssocLeft`, `projectPullJoinLeft`, `projectPullJoinRight`, `projectPullSemiAntiLeft`, `filterPushLeftJoinLeft`, `filterPushSemiAntiLeft`, `semiAntiPullJoinLeft`, `semiAntiPullJoinRight`, `innerJoinUniqueToSemi`, `aggInnerJoinUniqueToSemi`, `unionComm`, `unionDistinctComm`, `intersectComm`, `andComm`, `orComm`, `andSwap`, `orSwap`, `eqComm`, `notDistinctComm`, `limitPushUnionAll` — intentionally excluding `limitNoneZero` to match `normalize` and preserve inner subquery `ORDER BY` without `LIMIT`), certifying the discovered meeting plan by replaying both traces through `verifyTrace` (`checkEquivWithTrace_sound`). Both answer `Equal` or `Unknown`, never `Different`.

---

## 9. Conformance testing

The proofs say that rules preserve `eval`. Conformance testing is what says `eval` is SQL.

### 9.1 Suites

| Suite | What it contains | Role here | From |
|---|---|---|---|
| **SQLite `sqllogictest` corpus** | Millions of queries with expected results, written to compare engines against each other; records that hold for only some engines are marked `skipif` / `onlyif` | Primary: validates the semantics, measures coverage, falsifies candidate laws | M1 |
| **`sqltest`** | Statements for each feature of the SQL:2016 standard (`testdata/sqltest`, `elliotchance/sqltest`), by feature ID; checks acceptance, not results | A coverage map of the front end by standard feature (`conformance sqltest`, never touches `baseline.toml`) | M2 |
| **TPC-H and TPC-DS** | Realistic analytical queries: TPC-H's 22 and TPC-DS's 99 (103 files: 14, 23, 24 and 39 in two parts), with each benchmark's `CREATE TABLE` script (`testdata/lingo-db`, `lingo-db/lingo-db` at `640ba16`, `resources/sql/tpch` and `resources/sql/tpcds`) | A coverage map of the front end on analytical queries (`conformance tpc`, never touches `baseline.toml`, loads no data, compares no answers): per benchmark, how many queries are representable, and the `unsupported` reasons of the rest | M3 |
| **SQLancer's oracles** | Metamorphic identities such as ternary logic partitioning | Proved here as laws | M1 on |
| **PostgreSQL regression suite; DuckDB's test suite** | Engine-specific expected results | Additional dialect validation | §10 |

Suites are pinned by commit under `testdata/` as submodules and are never edited.

**The TPC source.** TPC's own kits (`dbgen`, `dsdgen`) are under the TPC end-user licence and generate queries from templates; the copies most engines carry sit inside repositories of hundreds of MB (DuckDB about 610 MB, with its TPC directories under the TPC licence; DataFusion about 283 MB), and the small licensed repositories cover one benchmark without a `CREATE TABLE` script, which the front end needs to resolve columns (`trinodb/tpch`, Apache-2.0, TPC-H only; `cloudera/impala-tpcds-kit`, Apache-2.0, TPC-DS rewritten for Impala); the other small copies have no licence. `lingo-db/lingo-db` (MIT licence, about 62 MB of history, 22 MB checked out; the existing `sqllogictest` submodule is 337 MB) holds both benchmarks' queries as plain SQL, one file each, next to an `initialize.sql` with standard `CREATE TABLE` statements, and is maintained (pinned at `640ba16eb87fb839c2a52cf454cdead866637934`, 3 December 2026). The query text is TPC's (specification query substitutions); it is read, never redistributed or edited. `conformance tpc` (`conformance/src/tpc.rs`) runs, per benchmark, the `CREATE TABLE` statements of `initialize.sql` (its `COPY` and `SET` statements, which load data and set an engine option, are skipped and counted), poisons a table whose `CREATE TABLE` is not representable with the reason (so a query reading it is `unsupported` with that reason), then runs each query file through the front end and evaluates it on the empty tables, as `sqltest` does. A query is *representable* when every statement translates and evaluates. A `fail` is a finding; the command exits nonzero on one.
### 9.2 Pipeline

```text
record ──► SQL text ──► AST ──► RawPlan ──► Query D out ──► rows ──► compare with the record
   (1)          (2)        (3)        (4)              (5)       (6)
```

| Step | Where | What |
|---|---|---|
| 1. Read records, sort modes, result hashing | Rust, the crate's own reader, following the corpus's `src/sqllogictest.c` | The suite's own format rules |
| 2. Parse | Rust, `sqlparser` with `PostgreSqlDialect` | — |
| 3. Resolve names, expand `*`, desugar into the derived forms of §4.2 | Rust | Produces a positional, untyped `RawPlan`, or `unsupported(reason)` |
| 4. Elaborate: infer types, resolve overloads, insert numeric promotions | Lean, `Runner/Elaborate.lean` | Produces the typed IR, or `unsupported(reason)` |
| 5. Evaluate | Lean, `exec` | — |
| 6. Format and compare | Rust | — |

- The Lean side is one long-running executable, `sqlemma-run`, driven over standard input and output with one JSON message per line. It holds table contents, so `CREATE TABLE` and `INSERT` in a test file are interpreted by the runner.
- **Protocol.** The messages are defined once on each side: `Runner/Protocol.lean` (requests and responses) with `Runner/RawPlan.lean` (the plans they carry), and `conformance/src/protocol.rs` with `conformance/src/raw.rs`. `Tests/Runner.lean` pins the Lean half; `conformance/tests/contract.rs` sends every shape Rust can serialize to the built runner, and the Rust tests decode the falsification reports `Tests/Runner.lean` and `Tests/Falsify.lean` pin, read from those files. Decoding is strict: a field a node or request does not define is a decoding error (`fail`), never ignored. The protocol has a version (`protocolVersion`, `PROTOCOL_VERSION`), changed with any message shape on both sides. A runner answers `{"op":"hello"}` with `{"hello":{"protocol":N}}`, and the harness sends it when it starts a runner and refuses one whose `N` is not its own, or that does not answer it, with an error naming both versions. `check` and `falsify` start one runner before they read any file, so a missing or refused runner ends the run with that one error.
- `RawPlan` and `elaborate` are test tooling with no stability promise. They are not a public API.
- Each run validates the records that **apply to PostgreSQL**, following `src/sqllogictest.c`: `skipif postgresql` and `onlyif <other>` records are skipped (and skipped statements do not poison tables, since PostgreSQL itself does not run them); an applicable `halt` ends the file.
- **Statements.** The runner interprets `CREATE TABLE` (column constraints are ignored; a column `DEFAULT` is `unsupported`), `INSERT` from `VALUES` or a query, and `DROP TABLE`; an `INSERT` without a column list fills the table's first columns, as many as its source has, and the rest with `NULL`, which is their default since no table here has another (PostgreSQL manual, `INSERT`); `CREATE INDEX` and `DROP INDEX` are accepted and do nothing. A record of several statements runs each in order. A `statement error` record is never applied, since PostgreSQL rejected it, and is `unsupported`: the harness cannot check why a statement fails. Every other statement is `unsupported`.
- **Poisoning.** An applicable statement that is not applied as PostgreSQL applied it (unsupported, resource-limited, failed, or excluded) poisons the tables it may change, or every table when they cannot be determined. A later record of the file that reads or writes a poisoned table is `unsupported`, naming the statement.
- **Numeric types.** `INTEGER`, `INT` and `INT4` columns without a display width, and integer literals in the 32-bit signed range (`-2147483648..2147483647`), get `Postgres`'s 32-bit `int4`; `BIGINT`, `INT8` and 64-bit literals outside the 32-bit range get 64-bit `int` (`int8`); `REAL`, `FLOAT4`, `FLOAT`, `DOUBLE PRECISION` and `FLOAT8` get 64-bit `real` (`float8`, see §5); `SMALLINT`, `NUMERIC`/`DECIMAL` and display widths are `unsupported`.
- **Character types.** `TEXT` and `VARCHAR` are `text`; `VARCHAR(n)` is `text` too, with `n` kept by the front end. PostgreSQL rejects a value longer than `n` characters, except that it truncates one whose excess characters are all spaces (manual §8.3); neither is modelled, so an `INSERT` of a string literal longer than `n` into the column is `unsupported`. *Ceiling:* a computed value (an expression, `INSERT … SELECT`) is not length-checked, and one longer than `n` is stored whole where PostgreSQL rejects or truncates it. *Upgrade path:* a length-limited text type in the dialect, with PostgreSQL's assignment cast.
- **Implicit widening, explicit casts, and assignment casts.** Elaboration inserts implicit numeric widening along `int4 → int → real` (`FrontEnd.promote`) in binary operators, comparisons, `CASE`, `COALESCE`, `VALUES`, and set-operation branches, and inserts explicit/assignment casts (`FrontEnd.explicitCast`, including checked narrowing `int → int4`, `real → int4`, `real → int`) for SQL `CAST` / `::` and `INSERT` targets. Non-numeric coercions (e.g. Boolean ↔ integer, text ↔ numeric), a `real` result column under `query I`, and a bare `NULL` whose type would escape with no context (`SELECT NULL`, `VALUES (NULL)`) are `unsupported`, never coerced. An integer column (`int4` or `int`) under `T` is compared as its decimal text (matching `slt_sqlite.c` / `slt_odbc3.c` and PostgreSQL). In strictly internal positions whose result cannot depend on the operand type (`IS [NOT] NULL`, `=`, `IS [NOT] DISTINCT FROM`, and strict dialect comparisons), the elaborator assigns a default type (`D.boolTy`) to untyped-`NULL` operands. Arithmetic (unary `+` and `-`, `+`, `-`, `*`, `/`, `%`) whose every operand is an untyped `NULL` gets no type and is `unsupported` wherever it appears: its type would escape, and PostgreSQL rejects it (`SELECT NULL + NULL`, `SELECT - NULL`: "operator is not unique").
- **Chained comparisons.** A comparison with an unparenthesized comparison as an operand (`a = b < c`) is `unsupported`: `sqlparser` nests it left to right, engines differ, and ISO SQL's <comparison predicate> admits no such operand.
- **Invalid queries.** A query PostgreSQL rejects when it analyses or executes its window clause is a `fail` in the front end, as a record whose SQL is wrong: an unknown or ambiguous name, two `FROM` items of one name (a table's name or its alias: "table name … specified more than once"), an `ORDER BY` ordinal out of range (including negated integer constants such as `ORDER BY -1`, which PostgreSQL folds into the constant), any non-integer constant in `ORDER BY` (`'x'`, `NULL`, `TRUE`, `1.5`, `-1.5`, matching PostgreSQL's `"non-integer constant in ORDER BY"`), and negative integer constants in `LIMIT`, `OFFSET` or `FETCH` (`"limit must not be negative"` / `"offset must not be negative"`).
- **Operators and functions.** The front end sends SQL operators (`+`, `<`, `||`, ...) and SQL function calls as different wire nodes, resolved separately, so a function name written in SQL (`add(1, 2)`) never reaches an operator.
- **`IN (list)`.** The front end sends `x IN (list)` as its own wire node (`inList`), and `NOT IN` as its `not`; the elaborator expands it into the derived form of §4.2. The common type of the items that read no column of the current row is the widest of `int4 < int < real` (PostgreSQL's `select_common_type`); this matters only where an `int` is compared as a `float8`, which rounds it. An empty list is a `fail`, as in PostgreSQL's grammar.
- **Subqueries (M3.1).** `EXISTS (q)` is `quant any` with predicate `TRUE`; `x IN (q)` and `x op ANY | SOME (q)` are `quant any` and `x op ALL (q)` is `quant all`, over `x↑ op col₀`; `NOT IN` and `NOT EXISTS` are their `not`; a scalar subquery is `scalar errorOnMany`, PostgreSQL's behaviour on several rows. The wire nodes are `{"scalar":{"mode","plan"}}` and `{"quant":{"quant","plan","pred"}}` (protocol 7). A subquery of `IN`, `ANY`, `ALL` or a scalar subquery must have one column (`fail` otherwise). `ANY`/`ALL` over an array and `LATERAL` stay `unsupported`.
- **Correlated names.** A name not found in its query level is looked up in the enclosing levels, innermost first, and becomes a column one frame further out per level crossed (PostgreSQL `colNameToVar`). A level with two matching columns is ambiguous, and a qualifier that names a relation of a level stops the search there. A derived table of a subquery sees the enclosing levels but not its sibling `FROM` items. A `VALUES` row has no row of its own (§4.3), so in a subquery its depth 0 is the enclosing level's row. Seen from a subquery in the `SELECT` list, `HAVING` or `ORDER BY` of an aggregated query, the enclosing row is the `Aggregate`'s output: a column is readable only as a grouping key of its own (`fail` "subquery uses ungrouped column … from outer query" otherwise, as PostgreSQL). An aggregate whose arguments read only enclosing levels belongs to an enclosing level (PostgreSQL manual §4.2.7) and is `unsupported` (`outer aggregate`). The elaborator types a subquery's plan in the context of its frames (`Runner/Elaborate.lean`), and the resource bound charges a subquery once per row of the operator holding it.
- **Default `NULL` ordering.** Without `NULLS FIRST` or `NULLS LAST`, the front end sorts `NULL` as larger than any non-null value (`nullsFirst = desc`), matching PostgreSQL (`SELECT` / Sorting Rows).
- **Aggregates, `GROUP BY`, `HAVING`.** A `SELECT` with `GROUP BY`, `HAVING`, or an aggregate in `SELECT` or `ORDER BY` translates to `Aggregate` (with a pre-aggregation `Project` evaluating grouping keys, aggregate arguments, and `FILTER` predicates; `GROUP BY ()` produces scalar aggregation) followed by an optional `Filter` for `HAVING`, post-aggregation `Project`, optional `Distinct`, and `ORDER BY`. `GROUP BY` supports expressions, 1-based `SELECT` ordinals, and output-alias fallback (matching PostgreSQL). Ungrouped columns outside aggregates, nested aggregates, and aggregates in `WHERE` or `GROUP BY` are rejected as `fail`. Aggregate `DISTINCT`, `FILTER (WHERE ...)`, and aggregate `ORDER BY` are passed directly into `RawAggCall`.
- **Non-recursive `WITH` CTEs (M5.5).** A `WITH` clause (at the root query, in a derived table, or in an expression subquery) translates to nested `Plan.letRel` bindings, with unqualified references to in-scope CTEs (innermost first, shadowing base tables) emitting `Plan.relRef` by relation-frame depth (skipping row frames; `varAt` likewise skips relation frames). CTE column alias lists override the prefix of output column names (matching PostgreSQL); duplicate CTE names within one `WITH` clause or more column aliases than CTE output columns are `fail`; `WITH RECURSIVE` stays `unsupported` (`recursive with`). The wire nodes are `{"letRel":{"bound","body"}}` and `{"relRef":{"depth"}}` (protocol 11).
- **Grouping sets and `GROUPING(...)` (M5.8).** `GROUP BY` expands `ROLLUP`, `CUBE`, `GROUPING SETS`, tuples, and comma-separated Cartesian products (PostgreSQL manual §7.2.4, capped at 64 grouping sets → `unsupported "too many grouping sets"`). Single-set `GROUP BY` keeps the single-`Aggregate` plan unchanged (with `GROUPING(...)` evaluating to `int4` `0`). Queries with two or more grouping sets desugar in the front end to `Plan.letRel` binding the pre-aggregation `Project` once, over a `UNION ALL` of per-grouping-set `Aggregate` + `Project` branches emitting `NULL` for rolled-up keys and `int4` bitmasks for `GROUPING(e₁, …, eₘ)` (PostgreSQL manual §9.21; ungrouped arguments, 0 or >31 arguments, or `GROUPING` outside a grouped query are `fail`). `Runner/Elaborate.lean` infers per-column types across `setOp` branches when both sides have complementary untyped `NULL` columns (such as `GROUPING SETS ((a), (b))`).

### 9.3 Record status and the ratchet

Every record ends in exactly one status:

| Status | Meaning |
|---|---|
| `pass` | `exec` produced the expected result |
| `unsupported(reason)` | The query uses a construct outside the current stage; `reason` names it |
| `resource limit` | The runner's deterministic intermediate-row bound was exceeded; nothing was evaluated |
| `excluded(reason)` | Listed by hand in `conformance/exclusions.toml`, with a justification |
| `fail` | Anything else, including a crash, a timeout, or an elaboration error on a supported construct |

- **No `fail` is ever accepted.** A failing record is a wrong semantics, a wrong front end, a suite quirk, or a record whose expected answer relies on optimizer short-circuiting of a runtime error that §6.3 evaluates strictly (a valid `RefinesRemoveErr` refinement, which belongs in `conformance/exclusions.toml` with a written reason rather than bending the dialect).
- **Plan-time folding.** A record that expects an error which comes only from PostgreSQL's plan-time constant folding (§6.3) is a `fail` too, since `exec` returns rows; it likewise needs an exclusion with a written reason, never a change to `eval`. No section of `exclusions.toml` covers this case: its section 2 excludes constant divisions by zero that PostgreSQL and `exec` both raise, and its section 3 the reverse of this case, where the planner folds a predicate to `FALSE` and skips a division that `exec` evaluates. The `sqllogictest` corpus cannot yet produce such a record, since a `query` record always expects rows and a `statement error` record is `unsupported` (§9.2); a query that PostgreSQL rejects only at plan time can instead pass.
- **Resource guard.** `exec` materializes cross products, and the corpus joins up to dozens of tables. Before evaluating, the runner bounds the largest intermediate row count (a scan its table's size, `values` its row count, a join the product, a union the sum, other operators their input), on the elaborated plan (`Runner/Bound.lean`, the one bound the runner has, which falsification uses too), and answers `tooLarge` above a limit (2,000,000 rows; `sqlemma-run --max-rows`, which `check --max-rows` passes on). Because the bound is deterministic and `exec` is a reference evaluator rather than a join-reordering optimizer, `tooLarge` is reported under its own `resource limit` status rather than as `fail`, with `baseline.toml` preventing regressions. The harness also restarts a runner whose request outlives a timeout (20 s; `check --timeout`) and replays the file's state; timeouts remain `fail` (counted apart from other fails). A file's statements run once, in order, on one runner; its queries are spread over all runners (`check --jobs`), each of which replays the file's applied changes up to the query's record, so at most `--jobs` queries are evaluated at once.
- **`conformance/baseline.toml`** records, per test file, a floor on `pass` and ceilings on `resource_limit` and each `unsupported` reason count. `check` exits nonzero on any `fail`, any file below its `pass` floor, any file above its `resource_limit` ceiling, or any file whose count for any `unsupported` reason exceeds its ceiling (catching a record that drops from `pass` to `unsupported` even when another record in the same file starts passing). `check --update-baseline` updates counts while refusing any regression; `--allow-reason-shift` (valid only with `--update-baseline`) permits counts to move between `unsupported` reasons within a file without growing the file's total `unsupported` count when a change intentionally reclassifies unsupported records. Lowering `pass` or raising `resource_limit` / total `unsupported` is allowed only with owner approval when tightening a dialect or fixing an overly permissive front end.
- **The `unsupported` histogram**, by reason, is printed on every run. It is the backlog (§2). Every excluded record is printed with the reason `exclusions.toml` gives.
- **The smoke set** (`conformance/smoke.txt`, a fixed list of files) runs on every change; the whole corpus runs before a milestone closes.

### 9.4 Rule falsification

For every query the pipeline can represent, and every node where a rule fires, the harness evaluates the plan before and after and checks the rule's emitted `Guarantee`: equal results, or an error in the original where the guarantee allows it. This runs for candidate rules before any proof is attempted, and stays on afterwards as a check that `exec`, the rules and the proofs still agree.

**Implementation** (`Runner/Falsify/`, `conformance/src/falsify.rs`, with `checkpoint.rs` and `progress.rs`): the checker (`Check.lean`), the inputs built from corpus nodes (`Inputs.lean`) and the registry (`Registry.lean`).

- **Probes.** A probe has a name and, at a node `p`, plans paired with their `Guarantee` (`Core/Guarantee.lean`) to compare with `p` itself (`rewrites`) and general `(original, rewritten, Guarantee)` triples (`pairs`), which may have another schema than `p`. `Probe.ofRule` runs a unified plan rule at every node and fills `rewrites`; `Probe.ofRuleOn` runs it on left-hand sides built from each node (`σ[TRUE](p)`, stacked filters, a filter over `UNION ALL` or over an inner join filtered on one input's columns, the outer projections over a `project` node: identity, a dropped, a kept and a duplicated column, and a lazy non-column list) and fills `pairs`, so a rule whose left-hand side the corpus rarely contains is still run, preconditions included, on the corpus's data. `Probe.ofLaw` fills `pairs` with the instances of a law that has no rule (§8.1); `Probe.ofPredicateLaw` instantiates an expression law at the predicate `e` of every `filter` and `join` (for instance `e AND e` against `e`), and the ternary partition (`filter_partition`, `filter_partition_refines`, `filter_partition_equiv`) is instantiated at every `filter p e` (checking `Expr.errorFree` and `Plan.deterministic` where required). The decorrelation rules (M3.3) are run on inputs built at every `filter` whose predicate holds a subquery in a strict position: the four quantified filters over that subquery (`quantFilters`), the subquery under `AND TRUE` and in a `project` list (`subqueryNodes`), and the dependent join of every kind of the filter's input with the subquery, on `TRUE` and on the quantifier's predicate, with the `join` of the same kind when the subquery is uncorrelated (`dependentJoins`). The push rules (M3.4) are run on the dependent join of every kind of a `filter`'s input with its subquery and with the input of a projection at the subquery's top (`pushableDepJoins`), and `depJoinAggregate` on the `inner` dependent join on `TRUE` of the distinct rows of a `filter`'s or `project`'s input with its scalar subquery, or that subquery's input below a projection (`domainDepJoins`); `depJoinSetOp` on the `inner` dependent join on `TRUE` of the distinct rows of a `filter`'s or `project`'s input with each set operation of its subquery `q` with `q`, with no rows on either side, and with `q`'s `LIMIT 1` (`setOpDepJoins`; the corpus has few correlated set operations); `depJoinDistinct` on the same dependent join with `distinct q` (`distinctDepJoins`); `decorrelate` runs at every node and at the same filter with its quantified subquery replaced by each of those set operations (`setOpQuantFilters`, queries of target 1's shape) and by `distinct q` (`distinctSubFilters`). The `inner` pushes (`depJoinProjectExprs`, `depJoinJoin`, `depJoinValues`) run on the `inner` dependent joins of a `filter`'s input `p` with a computing projection of its subquery `q`, with `q ⋈ p`, `p ⋈ q` and `q ⋈ (p LIMIT 1)` (`p` uncorrelated, deterministic or not, the join on `TRUE` or on the subquery's predicate) and with a one-row `VALUES` of the filter's predicate (`innerDepJoins`); `decorrelate` also runs at that filter with its subquery replaced by an `EXISTS` over `q ⋈ p`, a computing `IN (SELECT …)` and an `IN (VALUES …)` (`innerSubFilters`). These built nodes are closed, so they are evaluated, though the corpus's own subqueries are not visited.
- **Registry.** Each unified rule of `Rewrite/` is one `RuleEntry`: its identifier, the rule (an expression rule lifted by `Plan.rewriteExpr`), and the builders of its left-hand sides, if it has any (for an expression rule, built from every `filter` and `join` predicate). An entry stands for the probe of the rule at every node, named by the rule's identifier, and, with builders, the probe of the rule on the built inputs, named by the identifier and `@lhs`. Each law with no rule is a probe named by its theorem. `Tests/RegistrySound.lean` proves `registry_probes_sound`: every pair or rewrite emitted by any probe in `Runner.Falsify.Registry.probes` satisfies its tagged `Guarantee` against `eval`, tying the registry mechanically to the `_sound` theorems in `Laws/`. `Tests/Falsify.lean` pins every probe's name in one list and requires every probe to fire on one of its witness plans (including both `equiv` and weaker guarantees for conditional rules).
- **Local comparison.** Every node of the query's plan, the root included, is visited in pre-order. Each node of a closed query outside a subquery lives in context `[]`, so it is evaluated on its own with `exec` and the empty valuation, and the comparison is made at the node, so a parent operator cannot mask a difference. A node is evaluated at most once, only if some probe compares something with it. The nodes of a subquery expression are not visited (§12, M3: falsification visits closed nodes only); an expression rule still reaches a subquery's enclosing predicate, and the quantifier's own predicate, through `Plan.rewriteExpr`.
- **Verdict.** For outcomes `a` (original) and `b` (rewritten): both errors hold; `a` an error and `b` a result holds only for `refinesRemoveErr`; `a` a result and `b` an error is a violation; two results must be equal as bags (rendered rows, sorted, `O(n log n)`).
- **Ceiling.** `exec` resolves choice deterministically, so `refines` and `equiv` demand equal bags. That is exact when `gkey` is injective (`Postgres` in M1); with a non-injective `gkey` it can report a violation that is not one. The upgrade is the verified result checker of §10.
- **Resource skip.** A comparison is skipped, and counted as skipped, never as a violation, when the largest intermediate row bound of either side (the rule of §9.3, on the typed plan) exceeds the falsification row limit (`falsify --falsify-rows`, default 100,000), which is separate from the query guard.
- **Command.** `conformance falsify` runs the same statement pass, replay, workers and timeout as `check`, and sends every query `check` would evaluate as a `falsify` request instead. It prints a table of every `(probe, relation)` pair (comparisons checked and skipped, violations) and each violation with its file, record line, SQL, node index and both outcomes. It exits nonzero on any violation, any fail other than a timeout, and any file error; it never touches `baseline.toml`. It runs the cheapest files first (by query records times statement records, then by name: deterministic, and no result depends on the order), so a run stopped early has covered most files; `check` keeps the largest files first.
- **Selection tiers and soundness role.** Soundness of proved rules rests on the kernel-checked proofs (`Laws/`, `Tests/RegistrySound.lean`) plus `Core/ExecSound.lean` (`exec` agrees with `eval`), while `eval` itself is validated against PostgreSQL by `check --full` over all 622 files (§9.3). Falsification's job is (a) pre-proof bug-finding for new candidate laws (using `--probes <new*>` plus hand-written small-table `NULL`/duplicate/error cases), and (b) end-to-end regression checking of the runner, `@lhs` builders and registry. Running all ~91 proved probes over the 100-, 1,000- and 10,000-row `test/index/*` stress files multiplies every query by ~100× on unindexed scans for virtually no algebraic diversity. Therefore:
  - `falsify` (default) runs the smoke set (`conformance/smoke.txt`, 19 files) on every change.
  - `falsify --stratified` runs the stratified falsification corpus (`conformance/falsify.txt`, 37 files: `test/select1.test`–`test/select3.test`, every `test/evidence/*` file, three files from each `test/random/*` family, and one file from every `test/index/*` family at its smallest table size `1` or `10`, omitting `/100`, `/1000` and `/10000` index-stress duplicates, `test/select4.test`'s deep compound set-op chains and `test/select5.test`'s 64-table join-reordering benchmark, both of which time out under 91-probe falsification). This is the milestone-exit falsification check.
  - `falsify --full` (all 622 files) remains available for ad-hoc deep runs via `--time-budget` / `--results`, but is not a milestone gate.
- **Results file and resuming.** `falsify --results <path>` keeps each file's state in a results file as the run goes (`conformance/src/checkpoint.rs`): JSON lines, a header holding the run's fingerprint, then one line per file with its statuses, its per-`(probe, relation)` tallies and its violations over the query jobs the line counts, as ranges of job indices. A file's line is written when it completes, and, for each file in progress, at every progress tick (once a minute) and when the run stops, so a stopped or killed run loses only the queries that were running. A later run with the same results file does not run the files recorded complete, and runs a file recorded in part only on its other jobs, after checking that its statement pass left the same jobs (their lines and log points; otherwise the part is dropped, with a note, and the file runs from the start). Once every selected file is recorded complete, the report and the exit status are computed from the records alone and are those of one uninterrupted run: a job's answer depends only on the job, and every tally merges by addition and every list by record line. *Crash safety:* each line is written whole and synced, so a kill leaves at most a truncated last line, which the next run reports and drops; any other line that does not decode, a file whose later line counts fewer jobs, or a file recorded complete twice with different results is an error, never skipped. Opening the file rewrites it with one line per file (temporary file, sync, rename). *Fingerprint:* the header records the results file format, the protocol version, the MD5 of the `sqlemma-run` binary (the semantics, the rules, the registry) and of the harness binary (reader and front end), the MD5 and count of the registry's probe names, the probe filter, `--falsify-rows`, `--max-rows`, `--timeout`, the MD5 of `exclusions.toml`, and the MD5 and count of the selected files' names. A results file whose fingerprint differs in anything is refused with every difference named, never reused, merged or overwritten. *Ceiling:* the suite files themselves are not hashed (they are a pinned submodule), and nothing prevents two runs from appending to one results file at once.
- **Time budget and exit statuses.** `falsify --time-budget <d>` (`90s`, `30m`, `1h30m`; implies a results file, by default `target/falsify/<full|stratified|smoke|files-<hash>>[-probes-<hash>].jsonl`) starts no query once `d` has passed; the queries running finish, every file in progress is recorded as far as it got, and the run prints what the done and partly done files found so far (never as a verdict), the files partly done and not started, and the command that continues it. Exit statuses: `0`, every selected file done and nothing found; `1`, a violation, a fail other than a timeout or a file error, whether this run found it or an earlier run recorded it, and whether or not the run is finished (nothing can make it pass), or an error such as a refused results file; `3`, not finished and nothing found so far. Any large falsification run can therefore be done in slices: repeat the command with `--time-budget D` until it exits `0` or `1`.
- **Progress.** `check` and `falsify` print a progress report on standard error once a minute: files and query records done of the selection, the run's worker time, the files in flight with how long each has run and its queries done, and an estimate of the time left. Work is measured in query records (counted per file, without a runner, before the run). The estimate prices each directory's remaining records at that directory's measured worker seconds per record (files done or in progress, this run's and the results file's), divided among the workers; directories none of whose files has run yet are listed apart, outside the estimate, which then says it is a lower bound, and when the measured rates differ more than tenfold the line says the estimate is rough and gives the fastest and slowest directory. Per-record cost differs by orders of magnitude between `random/*` (tables of tens of rows) and `index/*/1000` (1,000 rows).
- **Probe filter.** `falsify --probes <patterns>` (comma-separated names or `*`/`?` globs, matched against whole probe names, so `decorrelate` selects only that probe and `decorrelate*` also `decorrelate@lhs`) runs only the matching probes; a pattern matching no probe, or none, is an error listing every probe. The harness asks the runner for its probe names (`{"op":"probeNames"}`, protocol 8) and sends the selected names in each `falsify` request (`"probes": [...]`, or `null` for all); the runner evaluates only those probes, and a name that is no probe's is a `fail` (`selectProbes`, `Runner/Handler.lean`). A filtered run's report says at its start and its end that it covers only those probes and is not a full falsification, and the filter is part of the results file's fingerprint, so a filtered run's results can never be combined with, or read as, an unfiltered run's.
- **Zero counts.** A probe with zero checked comparisons was not falsified by the corpus; its evidence is the hand-written `#guard` tests (`Tests/Falsify.lean`, where every probe fires on some witness plan and none is violated, and `Tests/` for each rule's law).

### 9.5 What the suites do not establish

- **Errors.** The corpus rarely exercises runtime errors, so §6.3 rests on PostgreSQL's specification, the SQL standard and hand-written `#guard` tests.
- **Implementation-defined choice.** A record fixes one acceptable answer; the harness can only check queries whose outcome is unique.
- **32-bit `float4` precision and `numeric` aggregates.** `REAL` / `FLOAT4` is evaluated as 64-bit `float8` and `avg(int4)`/`avg(int8)`/`sum(int8)` return `float8` instead of `numeric` (§5). `INTEGER`/`INT`/`INT4` 32-bit overflow *is* enforced in M2; together with strict §6.3 evaluation and unannotated `test/random/expr/` queries, this uncovered 219 corpus records (150 in M2.1, 69 in M2.3) documented individually in `conformance/exclusions.toml`. `IN (list)` (M3.1) uncovered 20 more of the same kind (its section 3d): each record was replayed on PostgreSQL 18, which returns the expected rows only because the planner folds `NULL = item` to `NULL` (and the predicate to `One-Time Filter: false`) or the executor stops a `WHERE` conjunction at its first `FALSE` or `NULL` conjunct, where §6.3 evaluates the erroring item.

---

## 10. Deferred

Nothing here is designed in detail, and none of it is started before M4 is complete.

- **DML (`UPDATE`, `DELETE`, etc.):** read queries are the priority; DML is deferred as a later decision.
- **An error-adding relation** (`RefinesAddErr`: the rewrite may fail where the original did not, but never returns a wrong result). Error-removing and error-adding rewrites cannot be interleaved soundly, so it comes with a phase discipline.
- **More dialects:** additional dialects (e.g. SQLite, MySQL, DuckDB) and non-deterministic collations in PostgreSQL. (`DataFusion`, the second lawful dialect, is in **M8**.)
- **A verified result checker**, so that queries with several acceptable answers can be tested.

(Opaque operators / uninterpreted functions and the public API moved out of Deferred into **M7**.)

---

## 11. Repository layout

Modules marked *compute* import no Mathlib and no proof module. Modules marked *proof* may. A module's layer is decided by the umbrella that imports it, `SqlemmaRuntime.lean` or `SqlemmaProofs.lean`, which are the only lists of the layers' modules (§13).

```text
sqlemma/
├── AGENTS.md
├── SPEC.md
├── lakefile.lean               -- libraries `Sqlemma` (locates every module under `Sqlemma/`), `SqlemmaRuntime`
│                               --   (compute) and `SqlemmaProofs` (proof), built from the umbrellas, `Runner`,
│                               --   `Api` and `Tests`; executables `sqlemma-run`, `sqlemma-api` and `sqlemma-test`
│                               --   (`lake test`, which also runs parallel per-module `leanchecker` replay)
├── SqlemmaRuntime.lean         -- umbrella: imports every compute module, and nothing else
├── SqlemmaProofs.lean          -- umbrella: imports every proof module, and nothing else
├── lean-toolchain
├── Sqlemma/
│   ├── Core/
│   │   ├── Dialect.lean        -- Dialect, Row, HList, Kleene logic        compute
│   │   ├── Ctx.lean            -- Binding, Col, Var, RelVar, Ren           compute
│   │   ├── Plan.lean           -- mutual Expr/Exprs/Plan/Plans/Rows, Query compute
│   │   ├── Eq.lean             -- DecidableEq on the IR (M4.1)             compute
│   │   ├── Constraint.lean     -- Constraint (`notNull`, `unique`, `primaryKey`, `foreignKey`) compute
│   │   ├── Guarantee.lean      -- Guarantee (`equiv`, `refines`, `refinesRemoveErr`) compute
│   │   ├── Subst.lean          -- renaming, Sub, strengthen, their laws    compute
│   │   ├── Exec.lean           -- evaluator                                compute
│   │   ├── Lawful.lean         -- LawfulDialect                            proof (trusted)
│   │   ├── Semantics.lean      -- Model, eval, relations, constraints      proof (trusted)
│   │   ├── Truth.lean          -- truth values in a lawful dialect         proof
│   │   ├── Outcomes.lean       -- outcome-set combinators and identities   proof
│   │   ├── OutcomesRel.lean    -- Outcomes.Rel preorder and congruence     proof
│   │   ├── Bag.lean            -- evalBagMap and distinctOutcomes algebra  proof
│   │   ├── BagFilter.lean      -- evalBagFilter algebra                    proof
│   │   ├── OuterJoin.lean      -- outer-join, set-op and limit combinators proof
│   │   ├── JoinRows.lean       -- the per-left-row combinator as bags      proof
│   │   ├── ExecHoist.lean      -- exec_rename; hoisting keeps exec        proof
│   │   └── ExecSound.lean      -- agreement, totality                      proof
│   ├── Dialects/
│   │   ├── Common.lean         -- shared dialect compute helpers           compute
│   │   ├── CommonLawful.lean   -- shared dialect lawfulness proofs         proof
│   │   ├── Postgres/
│   │   │   ├── Like.lean       -- LIKE / ESCAPE NFA matcher                compute
│   │   │   ├── Numeric.lean    -- exact arbitrary-precision NUMERIC        compute
│   │   │   └── Temporal.lean   -- date, time, timestamp, timestamptz, interval compute
│   │   ├── Postgres.lean       -- the first instance (PostgreSQL)          compute
│   │   ├── PostgresLawful.lean -- lawfulness; examples needing a flag      proof
│   │   ├── DataFusion.lean     -- the second instance (Apache DataFusion)  compute
│   │   └── DataFusionLawful.lean -- lawfulness; DataFusion law examples    proof
│   ├── Analyses/
│   │   ├── Static.lean         -- errorFree, notNull/notNullWith, nullRejects, respectsKeys, deterministic compute
│   │   ├── Unique.lean         -- atMostOneRow, uniqueKeys, funcDeps       compute
│   │   ├── Property.lean       -- the semantic properties laws assume      proof
│   │   ├── ErrorFreeSound.lean -- errorFree; determinism of Core exprs     proof
│   │   ├── NullSound.lean      -- truth sets, notNull/notNullWith, nullRejects proof
│   │   ├── KeysSound.lean      -- respectsKeys, Plan.deterministic         proof
│   │   └── UniqueSound.lean    -- soundness of atMostOneRow, uniqueKeys, funcDeps proof
│   ├── Rewrite/                -- one file per operator family; Rule.lean: Rule, ExprRule, the lift,  compute
│   │                           --   literal recognisers, the drivers (`orElse`, `equivOnly`, `below`,
│   │                           --   `anywhere`, `iterate`); DepJoinPush.lean: a `depJoin` through
│   │                           --   filter, projection, its domain form, a scalar aggregate, the set
│   │                           --   operations, `distinct`, and (`inner`) a computing projection, a
│   │                           --   join and a one-row `values`;
│   │                           --   Decorrelate.lean: the atomic `decorrelate`, targets 1 to 3;
│   │                           --   LetRel.lean: `letRel` rules and `countRel` (M6.1);
│   │                           --   LetRec.lean: `letRec` dead-binding, empty-base/step, filter/project push (M6.3);
│   │                           --   Window.lean: `window` rules and partition-key helpers (M6.2)
│   ├── Laws/                   -- Congruence + one file per Rewrite file (Rule.lean: the lift);     proof
│   │                           --   Eval.lean: lemmas shared by the laws;
│   │                           --   Subst.lean: semantic renaming and substitution;
│   │                           --   Filter.lean: split, merge, commutation, literals, `UNION ALL`;
│   │                           --   FilterPush.lean: every filter pushdown (into and below a join,
│   │                           --   below `distinct` and `project`); FilterPartition.lean: the
│   │                           --   ternary partition; Join.lean: commutation, condition
│   │                           --   simplification; JoinAssoc.lean: association (both split by size);
│   │                           --   OuterJoin.lean: `LEFT → INNER`, `FULL → LEFT`; JoinElim.lean:
│   │                           --   unique `LEFT JOIN` and FK `INNER JOIN` elimination;
│   │                           --   Project.lean: identity, fusion, pruning, through `UNION ALL`;
│   │                           --   Union.lean: `UNION ALL`; SetOp.lean: `UNION DISTINCT`, `INTERSECT`,
│   │                           --   `EXCEPT`; Distinct.lean: `DISTINCT` representatives, idempotence,
│   │                           --   over `values`, over unique keys; Aggregate.lean: filter pushdown,
│   │                           --   key-only/unique-key/dup-insensitive simplification; Limit.lean:
│   │                           --   zero/vacuous, through `project`, into `UNION ALL`, tie-breaking;
│   │                           --   Subquery.lean: subqueries to dependent joins; DepJoin.lean: `depJoin`
│   │                           --   to `join`, `single` to `left`, `antiNA` to `anti`; DepJoinPush.lean:
│   │                           --   a `depJoin` through filter and projection, its domain form;
│   │                           --   DepJoinAggregate.lean: a scalar aggregate over a unique left input
│   │                           --   (the count bug); DepJoinSetOp.lean: a set operation and `DISTINCT`
│   │                           --   over a unique left input; DepJoinInner.lean: an `inner` `depJoin`'s
│   │                           --   condition as a filter, and through a computing projection, a join
│   │                           --   with one uncorrelated input and a one-row `values`;
│   │                           --   Decorrelate.lean: `decorrelate_sound`, targets 1
│   │                           --   (`EXISTS … EXCEPT`), 2 (`COUNT(*)`) and 3 (`NOT IN`) end to end;
│   │                           --   LetRel.lean: `letRel` identity, dead-binding removal, inlining,
│   │                           --   associativity, and filter/project pushdown (M6.1);
│   │                           --   LetRec.lean: `letRec` dead-binding removal, empty-base/step
│   │                           --   collapse, and filter/project pushdown (M6.3);
│   │                           --   Window.lean: `window` nil/empty elimination, projection drop,
│   │                           --   and common-`PARTITION BY` filter pushdown (M6.2)
│   ├── Catalog.lean            -- Path, applyAt, RuleGroup, catalog, verifyTrace, expandAt compute
│   ├── CatalogSound.lean       -- applyAt_sound, catalog_sound, verifyTrace_sound, expandAt_sound proof
│   ├── Normalize.lean          -- multi-phase normalize, checkEquiv (M4.3) compute
│   ├── NormalizeSound.lean     -- normalize_sound, checkEquiv_sound (M4.3) proof
│   ├── EquivSearch.lean        -- verified bidirectional equivalence search  compute
│   └── EquivSearchSound.lean   -- checkEquivWithTrace_sound (via verifyTrace) proof
├── Api/                        -- Public optimization & verification API (no Mathlib, M7.2, M8.2)
│   ├── Codec.lean              -- dialect-polymorphic strict lossless JSON codec (`DialectCodec D`)
│   ├── PostgresCodec.lean      -- `DialectCodec Postgres` (`postgres`)
│   ├── DataFusionCodec.lean    -- `DialectCodec DataFusion` (`datafusion`)
│   ├── Protocol.lean           -- versioned (`apiVersion = 1`) dialect-polymorphic JSON-lines requests & responses
│   ├── Handler.lean            -- pure total `handle` / `handleLine` for all 8 endpoints (including `exec`)
│   └── Main.lean               -- `sqlemma-api`: the public JSON-lines stdio server (`--dialect postgres|datafusion`)
├── sqlemma-client/             -- Rust client crate for `sqlemma-api` (M7.3)
│   ├── src/lib.rs              -- public re-exports and crate docs
│   ├── src/error.rs            -- typed `thiserror` `ClientError`
│   ├── src/types.rs            -- wire types (`Guarantee`, `RuleGroup`, `Step`, `Constraint`, `PlanJson`, `TableData`, `ExecOutcome`, ...)
│   ├── src/client.rs           -- `Client` subprocess wrapper over JSON-lines stdio
│   └── tests/api_integration.rs -- end-to-end integration tests against `sqlemma-api`
├── sqlemma-datafusion/         -- Apache DataFusion adapter crate (M8.3, M9)
│   ├── src/lib.rs              -- public re-exports and crate docs
│   ├── src/error.rs            -- typed `thiserror` `AdapterError` (incl. `UnrepresentablePlan`)
│   ├── src/translate/          -- exhaustive bidirectional DataFusion 56 `LogicalPlan`/`Expr` ↔ `PlanJson` translator (`mod.rs`, `lower_plan.rs`, `lower_expr.rs`, `reconstruct.rs`)
│   ├── src/optimizer.rs        -- verified `SqlemmaOptimizerRule` (`datafusion::optimizer::OptimizerRule`)
│   ├── src/validator.rs        -- Pattern B `TranslationValidator` (`checkEquiv`)
│   └── tests/datafusion_integration.rs -- live DataFusion `SessionContext` end-to-end tests
├── Runner/                     -- Lean side of the conformance harness (not trusted, no Mathlib)
│   ├── RawPlan.lean            -- positional untyped plan and its JSON decoding
│   ├── Elaborate.lean          -- RawPlan → typed IR, for any dialect's `FrontEnd`
│   ├── Postgres.lean           -- `Postgres`'s front end: type names, literals, overloads, rendering
│   ├── Bound.lean              -- the resource bound on intermediate row counts (§9.3)
│   ├── Falsify/                -- rule falsification (§9.4)
│   │   ├── Check.lean          --   probes, outcomes, the local checker, reports
│   │   ├── Inputs.lean         --   left-hand sides built from corpus nodes
│   │   └── Registry.lean       --   one entry per unified rule, the laws with no rule
│   ├── Protocol.lean           -- requests, responses, their JSON, the protocol version
│   ├── Handler.lean            -- table state and the step from a request to a response
│   └── Main.lean               -- `sqlemma-run`: the JSON-lines loop
├── conformance/                -- Rust crate: suite readers, `sqlparser` front end, comparison, unified multi-engine diff
│   ├── src/lib.rs              -- crate root (8 modules: `coverage`, `diff`, `frontend`, `protocol`, `raw`, `runner`, `slt`, `util`)
│   ├── src/main.rs             -- thin CLI entrypoint (`check`, `falsify`, `sqltest`, `tpc`, `diff-pg`, `diff`)
│   ├── src/frontend/           -- SQL text → requests: names, `*`, desugaring, statements, poisoning, schema constraint extraction (`schema.rs`)
│   ├── src/coverage/           -- `sqltest` (SQL:2016) and `tpc` (TPC-H / TPC-DS) front-end coverage reports (§9.1)
│   ├── src/slt/                -- SQLite `sqllogictest` driver (`driver.rs`), reader, cursor, file pass, `check`, `falsify`, scheduler, checkpoints, baseline/exclusions
│   ├── src/diff/               -- `DiffCase`, shared `Rng`, `engine` (`SqlEngine`), `runner` (suite dispatch + 3-way/opt-diff/falsify/validate/TPC-H/SLT),
│   │                           --   `generator` (capability-aware generators), `postgres` + `pg_gen` + `pg_regress` (`diff-pg`), and `datafusion/` (`--features datafusion`)
│   ├── src/raw.rs              -- the plans of the wire protocol (`Runner/RawPlan.lean`)
│   ├── src/protocol.rs         -- requests, responses, the version (`Runner/Protocol.lean`)
│   ├── src/runner.rs           -- the `Engine` interface; `sqlemma-run` client with a timeout
│   ├── src/util.rs             -- variant and wire names, TOML file reading
│   ├── tests/contract.rs       -- every wire shape against the built `sqlemma-run`
│   ├── tests/runner.rs         -- the client against a stub runner: timeout, crash, protocol
│   ├── tests/falsify_cli.rs    -- `falsify` end to end: exit statuses, resuming, refusals
│   ├── tests/datafusion_conformance.rs -- DataFusion boundary, fuzz, chaos, opt-diff, validator, TPC-H, SLT, and regression tests (`--features datafusion`)
│   ├── baseline.toml
│   ├── exclusions.toml
│   ├── falsify.txt
│   └── smoke.txt
├── testdata/                   -- pinned suites (submodules)
│   ├── sqllogictest/           -- the SQLite corpus
│   ├── sqltest/                -- SQL:2016 standard-feature suite (`elliotchance/sqltest`)
│   └── lingo-db/               -- TPC-H and TPC-DS queries and `CREATE TABLE` scripts (`lingo-db/lingo-db`)
└── Tests/
    ├── Guards.lean             -- #guard tests of exec and of each analysis; helpers every test shares
    ├── Runner.lean             -- #guard tests of decoding, elaboration and the handler
    ├── Falsify.lean            -- #guard tests that the falsification checker finds false rules;
    │                           --   the registry pinned, and every probe fired on a witness
    ├── RegistrySound.lean      -- machine-checked proof that every registry probe satisfies its Guarantee
    ├── Boolean.lean            -- #guard tests of the Boolean laws and rules, and pinned non-laws
    ├── Support.lean            -- inputs, predicates and comparisons the law tests below share
    ├── Filter.lean             -- #guard tests of the filter laws and rules, and pinned non-laws
    ├── FilterPush.lean         -- the same for the filter pushdown below `distinct` and `project`
    ├── Project.lean            -- the same for the projection laws and rules
    ├── JoinUnionDistinct.lean  -- the same for the join, `UNION ALL` and `distinct` laws and rules
    ├── M2Rewrite.lean          -- #guard tests for M2 rewrite rules (outer joins, join elim, set ops, aggregates, limits)
    ├── JoinKinds.lean          -- #guard tests of the M3.2 join kinds, `depJoin`, `letRel`, `relRef`
    ├── Decorrelate.lean        -- #guard tests of the M3.3 rules, their counterexamples, target 3
    ├── DepJoinPush.lean        -- #guard tests of the M3.4 pushdown rules, their counterexamples
    ├── DecorrelateDriver.lean  -- #guard tests of `decorrelate`, targets 1 and 2
    ├── Normalize.lean          -- #guard tests of IR `DecidableEq`, `applyAt`, `catalog`, `normalize`, `checkEquiv` (M4)
    ├── M6Rewrite.lean          -- #guard tests and counterexamples for M6 rewrite rules (`letRel`, `window`, `letRec`)
    ├── Opaque.lean             -- #guard tests for opaque operators (`opaqueOp`, `opaquePlan`, M7.1)
    ├── Api.lean                -- #guard tests for `verifyTrace`, `expandAt`, typed IR JSON codec, and `sqlemma-api` (M7.2)
    ├── DataFusion.lean         -- #guard tests for `DataFusion` dialect semantics and rewrites (M8.1)
    ├── AxiomCheck.lean         -- the axiom check, over both umbrellas
    └── Main.lean               -- `sqlemma-test`: layering and escape-hatch scan
```

---

## 12. Milestones

### M1 — Core

Everything in the Core row of §2, in this order.

1. **IR and evaluator.** `Dialect` (Core fields) and the `Postgres` instance; `Ctx.lean`; `Plan.lean`; `Guarantee.lean`; `Subst.lean` with `Ren`, `Sub`, `strengthen` and their laws; `Exec.lean` with `#guard` tests.
2. **Conformance harness.** `Runner/`, the `conformance/` crate, the `sqllogictest` corpus pinned; first `baseline.toml` and first `unsupported` histogram.
3. **Semantics.** `Semantics.lean`, the three relations, congruence for every Core constructor; agreement and totality of `exec`; `LawfulDialect` for `Postgres`.
4. **Encoding checkpoint.** With filter split and merge, join commutation and join association proved, confirm:
   - no theorem statement contains a cast or heterogeneous equality;
   - every rule compiles as an ordinary pattern match, with no hand-written motives;
   - the renaming and substitution lemmas extend to a new constructor by adding one case each.

   If any fails, stop and raise it before writing more laws.
5. **Analyses.** `errorFree`, `notNull`, `nullRejects`, `respectsKeys`, `deterministic`, with soundness.
6. **Laws**, each falsified over the corpus first (§9.4):
   - **Boolean:** commutativity, associativity and idempotence of `and`/`or`; De Morgan; double negation; units and zeros; `ite` and `coalesce` simplification; `isNull` of a non-null expression.
   - **Filter:** split, merge, commute, `filter true`, `filter false`; through `project`, `UNION ALL` and `distinct`; into a join condition; below either side of a join; ternary partition (`P` is the union of its rows where `p` is true, false, and `NULL`).
   - **Project:** identity, fusion, pruning; through `UNION ALL`.
   - **Join:** commutation, association, condition simplification.
   - **Union:** commutativity, associativity, empty identity.
   - **Distinct:** idempotence; over `values` of one row.

**Exit.** No failing record in the whole corpus; baseline committed.

### M2 — Extended

Everything in the Extended row of §2.

- Outer joins, the remaining set operations, `aggregate`, `limit`; the remaining `Dialect` fields, the 32-bit `int4` type (mapping `INTEGER`, `INT` and `INT4` to `int4`, needed by `sum(int4) : bigint`) and the real type.
- `sqltest` wired in as a front-end coverage report.
- Constraints and `M ⊨ C`; extending `deterministic` to M2 operators, plus `uniqueKeys`, `funcDeps`, `atMostOneRow`.
- Laws: outer to inner join under a null-rejecting filter; join elimination over a foreign key; `distinct` and aggregate elimination over a unique key; filter through `aggregate` on grouping keys; set-operation algebra; `limit` through `project` and `UNION ALL`.

### M3 — Subqueries and decorrelation

Everything in the Subqueries row of §2, and §8.2.

**Design decisions for the stage.** Each is a prediction until the step that implements it confirms it; a step that finds one wrong corrects it here in the same change.

- **Per-left-row join semantics.** The six new join kinds and every `depJoin` share one combinator in `Core/Semantics.lean`: for each left row, evaluate the right side (a `join` evaluates it once and reuses the bag; a `depJoin` evaluates it under that row), evaluate the condition on every right row, and hand the left row with the right rows and their truth values to a pure, kind-specific function that returns the output rows or an error (`single`). That function is a list function in the compute layer, shared by `exec` and `eval` as `outerJoinRows` is, and joins the trusted helpers of §1.2. The existing equations of `join` for `inner`, `left` and `full` do not change. A law relating `depJoin inner` or `depJoin left` to the `join` of the same kind therefore crosses two formulations, which checks each against the other. *Confirmed in M3.2*: the combinator is `evalPerLeftRow` (with `overLists`, which reads a bag through every list presenting it) and the function is `DepKind.joinRows`; `exec` runs the same function in `execPerLeftRow`. `Core/JoinRows.lean` proves that `DepKind.joinRows` depends on its list of right rows only up to permutation, so the combinator is a function of bags (`perLeftRow_eq_bag`), which the determinism and congruence proofs use. `Tests/JoinKinds.lean` checks each kind against the M3.1 subquery form it replaces (`semi` with `quant any`, `antiNA` with `NOT` of it, `anti` with `NOT EXISTS`, `mark` with a projected `quant any`, `mark2` with a projected `EXISTS`, `single` with `scalar errorOnMany`).
- **Expression determinism becomes an analysis.** `Expr.deterministic_core` (every expression is deterministic) is false once an expression can hold a plan: `scalar anyRow` over a two-row `values` has two outcomes, and so does any subquery over a `distinct` with a non-injective `gkey`. It is replaced by a computable `Expr.deterministic` / `Exprs.deterministic` with a soundness theorem, which holds for every subquery-free expression; rules that discharged `Expr.Deterministic` by the old theorem check the analysis instead. *Confirmed in M3.1*, with three consequences recorded here. (a) Two laws had used the old theorem silently. `filter_push_aggregate*` is false without determinism and takes `Expr.Deterministic` of the grouping keys (counterexample in its docstring and `Tests/Subquery.lean`: `t(k) = {1, 1}`, `count(*)` grouped by `k`, filtered by `scalar anyRow` over `(TRUE), (FALSE)`; the original has outcomes `{[(1, 2)], []}`, the rewrite also `[(1, 1)]`). `limit_project*` holds without it and keeps its statement, with a new proof that pairs each row with one value of the projection. (b) `Expr.Deterministic` is pinned false for `scalar .anyRow` over `(TRUE), (FALSE)` in `Dialects/PostgresLawful.lean`. (c) Several Boolean, projection and filter-push laws that used determinism only through nonemptiness of `evalE` now take `[LawfulDialect D]` for `evalE_nonempty`, which is a theorem of the lawful semantics rather than of every expression.
- **Congruence needs no nonemptiness.** A subquery's outcome set is nonempty only for a lawful dialect (a `limit` sorts with `cmp`), so the congruence lemmas could no longer rely on `evalE` being nonempty. `Outcomes.Rel.both` and the bag lemmas (`evalListMap`, `evalBagMap`, `evalBagFilter`, `evalOuterJoin`) were strengthened to need no nonemptiness; `join_congr` and `setOp_congr` lost `[LawfulDialect D]`; `scalar_congr` and `quant_congr` hold for every dialect.
- **`execQ` computes an uncorrelated subquery once.** Evaluating a subquery once per outer row is the semantics (§6.3), but in `exec` it made an uncorrelated `IN (SELECT …)` over a 1000-row table inside a filter over 1000 rows evaluate the subquery's large predicate 10⁶ times: 15 records of `index/in/1000/slt_good_0.test` exceeded the 20 s timeout (all 15 pass with `--timeout 600`). `execQ` now puts the top-level plan through `Plan.hoist`, which replaces each subquery of a node's expression that does not read the node's row (`Plan.strengthen` succeeds) and evaluates without error by a `values` plan of its rows, as PostgreSQL does with an InitPlan. `exec_hoist` proves `exec` of the result is `exec` of the original, so `execQ`'s result, and its agreement with `evalQ`, are unchanged; a failing subquery is left in place so it fails only where it is evaluated. *Ceiling:* only subqueries in expressions of the top-level plan's nodes are hoisted, not those reading only frames further out or nested in other subqueries; the resource bound still charges every evaluation (an over-estimate for hoisted ones). *Upgrade path:* hoist under every valuation `exec` builds, and a bound that charges a hoisted subquery once.
- **Resource-limit ceilings raised in eight `index/*` files.** 341 records that were `unsupported` (`in subquery`) now evaluate, but their bound (a subquery nested in a subquery over 1000-row tables, charged per outer row) exceeds the row guard. In each file the `pass` count did not drop and the `resource_limit` rise equals part of the `unsupported` drop (`index/in/1000/slt_good_0`: 9,603 pass + 1,425 unsupported → 10,923 pass + 105 resource limit), so these are reclassifications, not regressions; the ceilings in `baseline.toml` were raised by hand to the observed counts, which `--update-baseline` refuses by design.
- **Expression rules descend into a quantifier's predicate, not into subqueries.** `Expr.rewriteFirst` tries the rule at a `scalar` or `quant` node, then rewrites inside the predicate of `quant`; it does not enter the subquery's plan, which would need a plan rule on an open plan. *Ceiling:* no rule rewrites inside a subquery. *Upgrade path:* a plan-level traversal that enters `scalar` and `quant` plans, with congruence already in place.
- **What validates each construct.** `quant` and `scalar errorOnMany` are reached from SQL (`EXISTS`, `IN`, `NOT IN`, `ANY`/`ALL`, scalar subqueries, correlated or not) and are validated by conformance records. The new join kinds, `depJoin`, `letRel` and `relRef` are produced only by decorrelation: their evidence is `#guard` tests and the falsification of every decorrelation rule against the record-validated subquery form it replaces (§9.4). `scalar anyRow` is not PostgreSQL's behaviour and rests on `#guard` tests alone. The front end leaves `LATERAL` and `WITH` `unsupported` in this stage.
- **Falsification visits closed nodes only.** A node under a binder (inside a subquery, or the right side of a `depJoin`) has no valuation to evaluate it with, so plan probes skip it. *Ceiling:* a rule firing only inside a subquery is not falsified by the corpus. *Upgrade path:* evaluate such a node under the rows its enclosing operator binds.
- **TPC-H and TPC-DS are a coverage report**, as `sqltest` is: their queries and schemas go through the front end and elaboration and join the `unsupported` histogram, and the report never touches `baseline.toml`. *Confirmed in M3.5* (`conformance tpc`, source and method in §9.1), with a sharper finding than predicted: no query is representable yet (TPC-H 0/22, TPC-DS 0/103 query files, 0 fail), because the tables already need types the dialect lacks: 30 of the 32 use `CHAR(n)` (blank-padded, so not `VARCHAR`) or `DECIMAL`, and both benchmarks also use `date`. The next reason is `WITH` (35 query files), which this stage leaves `unsupported`. *Ceiling:* no data is loaded and no answer compared. *Upgrade path:* `CHAR(n)`, `DECIMAL` and `date` in the dialect, then non-recursive `WITH` in the front end (not yet assigned to a stage), then generated data and reference answers.

**Steps.** Each is one change that builds, passes `lake test` and the smoke set, and updates this document.

1. **M3.1 — Subquery expressions.** First, on its own: `IN (list)` as the derived form of §4.2 (the largest reason in the histogram, and the files that test `IN (subquery)` mix the two). Then `scalar` and `quant`: IR, renaming and substitution, `eval`, `exec`, agreement and totality, congruence, the analyses (conservative on the new constructors), expression determinism as an analysis, the resource bound (a subquery is evaluated once per outer row), falsification on closed nodes, and the front end on both sides (correlated name resolution in Rust, row frames in `Runner/Elaborate.lean`). *Done* (§9.2 Subqueries, Correlated names).
2. **M3.2 — Join kinds and binders.** `semi`, `anti`, `antiNA`, `mark`, `mark2`, `single`; `DepKind` and `depJoin`; `letRel` and `relRef`: the same list as step 1 without a front end. *Done.* Decisions: the valuation's relation frames hold lists read as bags (`Valuation.lookupRel`), and both renaming agreements (`RenAgrees`, `SubAgrees`) gained a `rel` field; `Plan.rewriteExpr` reaches a `depJoin`'s condition, sound by `depJoin_congr`; the only law quantified over every `JoinKind` is `join_congr`, and every rule is kind-specific, so no existing rule fires on the new kinds; `RawPlan` decodes only `inner`, `left` and `full`; the resource bound (`Runner/Bound.lean`) charges a `depJoin`'s right side once per left row and binds `letRel`'s bound on `relRef`; falsification counts the new nodes but, as for subqueries, does not visit a `depJoin`'s right side or a `letRel` body (they are open), and the predicate probes do not instantiate a `depJoin` condition. The duplicated length and cardinality lemmas of `evalListMap`/`evalBagMap` moved to `Core/Bag.lean`.
3. **M3.3 — Subqueries to dependent joins** (§8.2 item 1), with the laws of §6.5 that make a `depJoin` a `join`: `quant` in a filter to `semi` / `anti` / `antiNA`; `quant` elsewhere to `mark`; `scalar` to `single`; an uncorrelated `depJoin` to `join`; `single` to `left`. Target 3 below, end to end. *Done.* Rules `filterQuantToDepJoin`, `subqueryToDepJoin` (`Rewrite/Subquery.lean`), `depJoinToJoin`, `singleToLeft`, `antiNAToAnti` and their composition `quantFilterToJoin` (`Rewrite/DepJoin.lean`), with `_sound` theorems in `Laws/Subquery.lean` and `Laws/DepJoin.lean`; target 3 is `notIn_decorrelates` (the rewrite, by `rfl`) and `notIn_equiv` (`Equiv`, any lawful dialect) in `Laws/Decorrelate.lean`, run on concrete tables in `Tests/Decorrelate.lean`. Decisions:
   - *`anti` is reached in two steps.* `filterQuantToDepJoin` emits `semi` and `antiNA` only, which are `Equiv` with no side condition; `antiNAToAnti` then needs the condition never `NULL`. `NOT EXISTS` (a `quant any` on `TRUE`) reaches `anti`; `NOT IN` stays `antiNA`. *Ceiling:* `Expr.notNull` is called knowing no column non-`NULL`, so `NOT IN` over `NOT NULL` keys stays `antiNA`. *Upgrade path:* pass `Plan.notNullCols` of both sides, with a proof that reads them on each side's rows.
   - *`quant all` is `NOT quant any NOT`.* Both rules treat it so (`evalE_quant_all`), which is what makes one `semi`/`antiNA` pair cover the four filter forms and one `mark` join cover both quantifiers. `mark2` is not emitted.
   - *Strict positions only, at `project` and `filter` nodes.* `subqueryToDepJoin` takes the first subquery, in pre-order, among operands evaluated whenever the expression is; a subquery in a `CASE` branch, a later `COALESCE` argument or a quantifier's predicate stays (§8.1). `scalar anyRow` is not extracted (*upgrade path:* `single` over the subquery under `LIMIT 1`). *Ceiling:* subqueries in join conditions, `values` rows or nested subqueries are not moved; M3.4's driver applies the rules at every node.
   - *`depJoinToJoin` needs the right side `ErrorFree`, for every kind.* Counterexample, pinned: `depJoin semi E errR` over an empty left input `E` has the outcome `[]`, the `join` fails. Without determinism it certifies `Refines`: a `depJoin` resolves the right side's choice once per left row, a `join` once. Every kind is covered: the six per-left-row kinds directly, `inner` through `evalBagFilter_product_eq` and `left` through `evalOuterJoin_false_eq`, which bridge the two formulations of `Core/Semantics.lean` (checking each against the other, as planned).
   - *`single` to `left` is conditioned on `Plan.AtMostOneRow` of the right side*, not on "at most one match per left row" as first written in §6.5: the latter is not a static property the rule can check. *Ceiling:* a right side with several rows but at most one match per row certifies only `RefinesRemoveErr`. Sharpening `Plan.errorFree` of a `single` join with it is left to M3.4, where the analyses meet the pushed-down plans.
   - *Composition.* `Rule.andThen` (the weaker of two guarantees, `Rule.andThen_sound`) and `Rule.atProjectInput` (a rule under a `project`, `Rule.atProjectInput_sound`) are the minimal drivers target 3 needs; the general driver is M3.4's `decorrelate`.
4. **M3.4 — Pushing dependent joins down** (§8.2 items 2 to 4): through `filter`, `project`, `join`, `distinct` and `values`; the general form with `letRel` and a domain for `aggregate` and the set operations; the atomic `decorrelate`. Targets 1 and 2 below, end to end. *Done:* the push through `filter`, `project` (columns, every kind; computing, `inner`), `join` (`inner`, one input correlated), `values` (`inner`, one row), the set operations and `distinct`, the domain form, the scalar aggregate over a domain, `decorrelate`, and targets 1 and 2; the ceilings are listed in §8.2 item 2. Rules `depJoinFilter`, `depJoinProject`, `depJoinDomain`, `depJoinAggregate`, `depJoinSetOp`, `depJoinDistinct`, `depJoinProjectExprs`, `depJoinJoin`, `depJoinValues` (`Rewrite/DepJoinPush.lean`) and `decorrelate` (`Rewrite/Decorrelate.lean`), with `_sound` theorems in `Laws/DepJoinPush.lean`, `Laws/DepJoinAggregate.lean`, `Laws/DepJoinSetOp.lean`, `Laws/DepJoinInner.lean` and `Laws/Decorrelate.lean`; target 1 is `existsExcept_decorrelates` (`decorrelate [] 20 existsExceptPlan` is `some (existsExceptJoin, .equiv)`, by `rfl`), `existsExcept_decorrelated` (by `rfl`) and `existsExcept_equiv` (`Equiv`), run on two databases with `NULL` keys and values, duplicate outer rows (kept, and removed), unmatched rows and inner values equal to `10` in `Tests/DecorrelateDriver.lean`; target 2 is `count_decorrelates` (`decorrelate [] 20 countPlan` is `some (countJoin, .equiv)`, by `rfl`), `count_decorrelated` (no subquery and no `depJoin` remain, by `rfl`) and `count_equiv` (`Equiv`, from `decorrelate_sound`), run on concrete tables with `NULL` keys and values, duplicate outer rows and unmatched rows in `Tests/DecorrelateDriver.lean` (the key `0`, with no row of `r`, is kept). Decisions:
   - *A filter on the right side becomes `CASE WHEN e THEN c ELSE FALSE END`, not `e AND c`.* `AND` evaluates `c` on rows `e` drops, which adds an error (counterexample pinned, `x = 1 / y` on a row `0` the filter drops). A column projection lifts above the join with the condition reading each projected column as the column it selects; a computing projection was first a near miss, and is now pushed for `inner` by lifting it above the join and moving the condition into a filter above (`depJoinProjectExprs`), which needs no hypothesis because the expressions are computed on the same pairs on both sides. For `left` it is not a law (a computed column on the `NULL` padding, pinned).
   - *The `inner` pushes through a computing projection, a join and `values` go through a filter.* `L ⋈dep[c] P` is `σ[c](L ⋈dep[TRUE] P)` for `inner` (`depJoin_inner_filter`), so each law is proved on `TRUE` and lifted; substituting into the condition instead would evaluate it on rows the original never forms. The join's uncorrelated input is evaluated once by the join and once per left row by the dependent join, as for `depJoin` to `join`: `ErrorFree` is needed (an empty `L`, pinned) and `Equiv` needs it deterministic, otherwise `Refines` (the proof: for each bag of the uncorrelated input the two sides agree, and the dependent join's per-left-row choices include the join's single one).
   - *The domain is all of the left input's columns, and is taken only when the left input is not already unique.* §8.2 item 3 predicted the correlated columns; with no free-column analysis on `Plan`, all columns is the form that needs none, and it costs only grouping width. The domain form needs `keyIsId` on every left column (counterexample pinned: `0.0` and `-0.0` are one domain row, so one is joined with the other's right rows) and the right side `Plan.Deterministic` (the original resolves the right side's choice once per left row, the domain form once per distinct row: two copies of a left row under a right side `LIMIT 1` over tied rows may get different rows only in the original; `exec` resolves choice deterministically, so this one is not a `#guard`). Neither was in §8.2's prediction. *Ceiling:* without determinism no rule fires; `Refines` should hold there but is not proved.
   - *The scalar aggregate's general form needs the left input unique, and no `keyIsId`.* `depJoinAggregate` groups `L ⋈dep[TRUE] P` by all of `L`'s columns, adds a `TRUE` flag to each group row, left-joins `L` back on `IS NOT DISTINCT FROM`, and substitutes `aggOnEmpty` where the flag is `NULL` (a flag, because an aggregate's own value can be `NULL`; this is the count bug's fix, pinned: `COUNT(*)` over no rows is `0`, not `NULL`, and the row is kept). With duplicate left rows the group of both copies holds both copies' rows (counterexample pinned: `[1, 1]` counts `1` each in the original, `2` each rewritten). `keyIsId`, first stated as a second hypothesis, was removed once found redundant: a left input unique by grouping key has one row per group. *Ceiling:* only `inner` on `TRUE`; `left` and `single` reach it through `depJoinDomain`, whose domain join is `inner` on `TRUE` over a unique domain.
   - *`decorrelate` is one rule, sound by composition.* The drivers `Rule.orElse`, `Rule.equivOnly`, `Rule.below`, `Rule.anywhere` and `Rule.iterate` (`Rewrite/Rule.lean`) each have a soundness theorem (`Laws/Rule.lean`), and `decorrelate_sound` composes them with the rules' own; it is registered as a probe like any rule. Ceilings in §8.2 item 4. Target 2 needs fuel 20 (fuel 3 gives `none`, pinned).
   - *Target 1 goes through one law for all six set operations, with no `keyIsId`.* `depJoin_setOp` states `L ⋈dep[TRUE] (P₁ op P₂)` `Equiv` `(L ⋈dep[TRUE] P₁) op (L ⋈dep[TRUE] P₂)` for a unique and deterministic `L`. The proof characterizes each set operation's outcomes by a per-key count rule (`SetRep`, `CountRule`), shows those outcomes add over inputs with disjoint keys and commute with prefixing a left row (whose key is injective in the prefix, `Row.key_append`), and interchanges the per-left-row `both` with the operands' (`Outcomes.both_interchange`), by induction over the left rows, which have distinct keys. The representative choice of the distinct forms therefore needed no `keyIsId`, against the upgrade path first written here. Uniqueness is necessary (counterexample pinned: the left row `1` twice; `UNION ALL`, `INTERSECT ALL` and `EXCEPT ALL` agree there, the distinct forms do not), and so is determinism of `L`, evaluated once in the original and twice rewritten (`LIMIT` over ties; `exec` is deterministic, so not a `#guard`). Target 1 needs fuel 9 (fuel 8 gives `none`, pinned). *Ceiling:* only `inner` on `TRUE`, which is what `depJoinDomain` produces; other kinds reach it through the domain form.
   - *`distinct` reuses the set-operation proof.* `DISTINCT P` is the distinct `UNION` of `P` with no rows, so `depJoin_distinct` is `evalListMap_both_join` with an empty second operand; unlike the set operations, `L` is evaluated once on each side and needs no determinism. *Ceiling:* only `inner` on `TRUE`; the other kinds but `single` held on the hand-written sweep with `left` and conditions, but are not stated (a condition other than `TRUE` would need `keyIsId` or error-freedom, since `DISTINCT` chooses which of two key-equal rows the condition sees). Pinned: a correlated `EXISTS (SELECT DISTINCT …)` decorrelates (`Tests/DecorrelateDriver.lean`).
   - *Not done: the push through `join` and `values`.* Each needs its own law (`join`: the dependent join moves to the correlated input when the other is uncorrelated, with the output columns reordered; `values`: rows that read the left row become a projection of a cross join with the left input).
5. **M3.5 — TPC-H, TPC-DS and exit.** The coverage report; `check --full` and `falsify --stratified`; `README.md`. *Done:* the coverage report (`conformance tpc`, §9.1: TPC-H 0/22 and TPC-DS 0/103 query files representable, 0 fail; the column types come first), `check --full` (622 files: 5,299,149 pass, 373,740 unsupported, 2,020 resource limit, 271 excluded, 0 fail; the same counts as M3.3, so `baseline.toml` is unchanged), `sqltest` (57 full and 13 partial of 134 features, 382 of 743 cases, 0 fail, unchanged), `falsify --stratified` (37 files covering every query family, 184,518 queries falsified, 33,812,593 comparisons checked, 990 skipped, 0 violations, 0 fail, 398.8 s on 4 workers, every M3.4 probe included, §9.4), and `README.md`. M3 is closed.

- TPC-H and TPC-DS wired in; their queries join the `unsupported` histogram.
- End-to-end proofs, and `#guard` tests with `NULL` keys, `NULL` values and duplicate outer rows, for:
  1. `SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k EXCEPT SELECT 10)`
  2. `SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k = l.k)`
  3. `SELECT k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)`

### M4 — Catalog, normalizer, equivalence checker

§8.3, with `catalog_sound`, `normalize_sound` and `checkEquiv_sound`.

**Steps.**

1. **M4.1 — Decidable IR equality and syntactic-equality rules.** Add `opDecEq` and `aggOpDecEq` to `Dialect` (`Core/Dialect.lean`), implement them for `Postgres`, and add decidable equality for `Col`, `Cols`, `Var`, `RelVar`, `SortKey`, `AggCall`, `AggCalls`, `Group`, `Expr`, `Exprs`, `Plan`, and `Rows` (`Core/Eq.lean`, compute, no casts or `HEq` in public statements). Add computable rules for the proved laws that compare subexpressions or subplans for syntactic equality (`andSelf`, `orSelf`, `coalesceSelf`, `iteSelf`, `unionDistinctSelf`, `intersectDistinctSelf`, `exceptSelf`), prove their `_sound` theorems, and register them in the falsification registry. *Done.*
2. **M4.2 — Rule catalog and path application (`Sqlemma/Catalog.lean`, `Sqlemma/CatalogSound.lean`).** Define `Path` (addressing a node through plan inputs: `here`, `input`, `left`, `right`, `bound`, `body`), `ApplyResult` (`applied q g | noMatch | badPath`), `applyAt`, `CatalogEntry` (name + constraint-parameterized `Rule`), and `catalog`. Prove `applyAt_sound` by congruence and `catalog_sound` for every catalog entry. *Done.*
3. **M4.3 — Multi-phase normalizer and equivalence checker (`Sqlemma/Normalize.lean`, `Sqlemma/NormalizeSound.lean`).** Define `Guarantee.atLeast`, `Rule.atLeast`, `TraceStep`, and `normalize (C : List (Constraint D)) (level : Guarantee) (fuel : Nat)` running the five phases of §8.3 (simplify, decorrelate, split and push filters, merge and prune projections, simplify) and returning the normalized plan and trace. Define `EquivResult` (`equal | unknown`) and `checkEquiv`. Prove `normalize_sound` and `checkEquiv_sound`. *Done.*
4. **M4.4 — Tests, falsification and exit.** Add `#guard` tests (`Tests/Normalize.lean`) covering `DecidableEq`, `applyAt`, `catalog`, `normalize` (including guarantee filtering and traces), and `checkEquiv`; register `normalize` as a probe in `Runner/Falsify/Registry.lean` (sound via `Tests/RegistrySound.lean`); run `lake build --wfail`, `lake test`, `check --full`, and `falsify --stratified`. *Done:* `lake build --wfail`, `lake test` (7,113 declarations within standard axioms, 83 files clean, 74 modules replayed by `leanchecker`), `check --full` (622 files, 0 fail, baseline unchanged), and `falsify --stratified` (37 files, 184,518 queries falsified, 29,044,095 comparisons checked — 141,610 for `normalize` — 1,994 skipped, 0 violations, 0 fail, 267.7 s). M4 is closed.

### M5 — PostgreSQL data types and read-query constructs

Data-driven expansion of PostgreSQL **read-query** coverage, prioritized by the `unsupported` histograms from `conformance tpc`, `conformance sqltest`, and `conformance check`. DML (`UPDATE`, `DELETE`, etc.) remains deferred (§10).

- **Data types and scalar operators (TPC-H / TPC-DS blockers first):** `CHAR(n)` (blank-padded text, **M5.1 — done**), `NUMERIC`/`DECIMAL` (exact decimal arithmetic, scale, non-injective `gkey`, **M5.2 — done**), `DATE`/`TIMESTAMP`/`INTERVAL` and `EXTRACT` (**M5.3 — done**), `LIKE` / `NOT LIKE` and `SUBSTRING` (**M5.4 — done**), `text → date` casts / date-string literal comparisons, `ROUND`, and `UPPER`/`LOWER` (**M5.6 — done**), statistical aggregates (`stddev_samp`/`stddev`, `stddev_pop`, `var_samp`/`variance`, `var_pop`, **M5.7 — done**), `ABS` (**M5.9 — done**), `SMALLINT` (`int2`, **M5.11 — done**), `FLOAT4` (`float4` / 32-bit IEEE-754 `Float32`, keeping `REAL` as `float8` for `sqllogictest` compatibility, **M5.12 — done**), `TIME` (`time without time zone`, **M5.13 — done**), and `TIMESTAMPTZ` (`timestamp with time zone`, **M5.14 — done**).
- **Read-query constructs:** non-recursive `WITH` (CTEs, **M5.5 — done**), grouping sets (`GROUPING SETS`/`ROLLUP`/`CUBE` and `GROUPING(...)`, front-end desugaring via `letRel` + `UNION ALL`, **M5.8 — done**), window functions (`Plan.window`: `OVER`, `PARTITION BY`, `ORDER BY`, `ROWS`/`RANGE` framing, `row_number`/`rank`/`dense_rank`/window aggregates, **M5.9 — done** — reaching **22/22 TPC-H** and **103/103 TPC-DS** representable, 0 fail), `LATERAL` derived tables (`INNER`/`LEFT`/`CROSS`/comma `JOIN LATERAL`, wired directly to proved `Plan.depJoin`, **M5.10 — done**), statement parameters (`$1`, `$2`, … bound in the outermost row frame `[.row params]` of `Query D params out`, with `evalQ`/`execQ`/`Query.Rel` quantified over `args : Row D params`, wire protocol v20 `RawQuery.params` + `Request.query.args`, and typed `PREPARE` support in the front end, **M5.15 — done**), and recursive CTEs (`WITH RECURSIVE`: `Plan.letRec` with inductive working-table fixpoint semantics, fuel-bounded `exec` with `ExecErr.outOfFuel` → `tooLarge`, `letRec_congr`, `applyAt`/normalizer descent into `base`/`step`/`body`, wire protocol v21, and PostgreSQL §7.8.2 front-end validation, **M5.16 — done**).
- **Exit.** `lake build --wfail`, `lake test` (8,710 declarations within standard axioms, 86 files clean, 77 modules replayed by `leanchecker`), `cargo fmt --check` / `cargo clippy` / `cargo test` (211 tests), `check --full` (622 files: 5,300,896 pass, 371,993 unsupported, 2,020 resource limit, 271 excluded, 0 fail), `falsify --stratified` (37 files: 186,265 queries falsified, 31,857,349 comparisons checked — 139,406 for `normalize` — 3,364 skipped, 0 violations, 0 fail), `sqltest` (66 full and 16 partial of 134 features, 431/743 cases accepted, 0 fail), and `tpc` (TPC-H 22/22, TPC-DS 103/103 representable, 0 fail). **M5 is closed.**

### M6 — Rewrite laws for M5 constructs (`letRel`, `window`, `letRec`)

Verified rewrite laws, rules, catalog/normalizer integration, and falsification coverage for the M5 query operators (`Plan.letRel`, `Plan.window`, `Plan.letRec`).

**Steps.**

1. **M6.1 — `Plan.letRel` rewrite laws and relation substitution.** Add `RelSub` and `substRel` (`Core/Subst.lean`), `RelSubAgrees` and `eval_substRel` (`Laws/Subst.lean`), `Plan.countRel` and the six `letRel` rules (`letRelId`, `letRelUnused`, `letRelInline`, `letRelAssoc`, `filterPushLetRel`, `projectPushLetRel` in `Rewrite/LetRel.lean`), their semantic laws, `_sound` theorems and non-vacuity examples (`Laws/LetRel.lean`), and `#guard` fire/near-miss and counterexample regression tests (`Tests/M6Rewrite.lean`). *Done.*
2. **M6.2 — `Plan.window` rewrite laws.** Upgrade `Plan.errorFree` on `.window` via `WinFn.errorFree`/`WinCall.errorFree`/`WinCalls.errorFree` (`Analyses/Static.lean`), semantic `WinCalls.ErrorFree` (`Analyses/Property.lean`), and `WinCalls.errorFree_sound` (`Analyses/ErrorFreeSound.lean`). Add `windowNil`, `windowEmpty`, `projectDropWindow`, and `filterPushWindow` (`Rewrite/Window.lean`), their semantic laws, `_sound` theorems and non-vacuity examples (`Laws/Window.lean`), and `#guard` fire/near-miss and counterexample regression tests (`Tests/M6Rewrite.lean`). *Done.*
3. **M6.3 — `Plan.letRec` rewrite laws.** Add `letRecUnused` (eliminates an unused recursive binding only when statically guaranteed to terminate — empty `VALUES` base or empty `VALUES` step with terminating base — certifying `.equiv` when error-free and `.refinesRemoveErr` otherwise, and refusing potentially diverging bindings because `RefinesRemoveErr` preserves `Outcome.diverge`), `letRecEmptyBase`, `letRecEmptyStep`, `filterPushLetRec`, and `projectPushLetRec` (`Rewrite/LetRec.lean`), their semantic laws, `_sound` theorems and non-vacuity examples (`Laws/LetRec.lean`), and `#guard` fire/near-miss and counterexample regression tests (`Tests/M6Rewrite.lean`). *Done.*
4. **M6.4 — Catalog, normalizer, falsification and exit.** Wire the 15 M6 rules into `Catalog.lean` (100 verified catalog rules), `CatalogSound.lean`, `Normalize.lean` (simplify, filter-push, and project phases), `Runner/Falsify/Inputs.lean`, `Runner/Falsify/Registry.lean`, `Tests/RegistrySound.lean`, `Tests/Falsify.lean`, and `Tests/Normalize.lean`. *Done:* `lake build --wfail`, `lake test` (9,303 declarations within standard axioms, 92 files clean, 83 modules replayed by `leanchecker`), `cargo fmt --check` / `cargo clippy` / `cargo test` (211 tests), `check` (19 smoke files: 90,229 pass, 0 fail), and `falsify` (19 smoke files: 90,931 queries falsified, 18,530,142 comparisons checked — every M6 `@lhs` probe exercised at all certified guarantees — 3,364 skipped, 0 violations, 0 fail). **M6 is closed.**

### M7 — Opaque operators & Public API

Opaque/uninterpreted operators so real engine plans pass through `sqlemma` with unknown expressions and relational operators intact, followed by a versioned public optimization/equivalence API.

**Steps.**

1. **M7.1 — Opaque operators and uninterpreted functions (`Expr.opaqueOp`, `Plan.opaquePlan`, `Plans`).** Add `OpaqueOp`, `OpaquePlan`, `Expr.opaqueOp`, `Plan.opaquePlan`, and mutual `Plans` (`Core/Plan.lean`); extend `Subst`, `Eq`, `Exec` (`ExecErr.opaqueOp`), `Semantics` (`Model.interpOp`, `Model.interpPlan` with default values and flag obligations, `evalPlans`), `ExecHoist`, `ExecSound`, static and uniqueness analyses and their soundness proofs, `Laws/Subst`, `Laws/Congruence` (`opaqueExpr_congr`, `opaquePlan_congr`, `evalPlans_congr`), `Rewrite/Rule` / `Laws/Rule`, `Rewrite/LetRel`, `Rewrite/Subquery` / `Laws/Subquery`, `Catalog` (`Step.child`, `applyAtPlans`) / `CatalogSound`, `Normalize` (`stepPhasePlans`) / `NormalizeSound`, `Runner/`, and `Tests/Opaque.lean`. *Done.*
2. **M7.2 — Rule groups, verified `verifyTrace` & `expandAt`, bidirectional typed IR JSON codec, and `sqlemma-api` executable.** Add `RuleGroup` (tagging all 100 catalog entries), `VerifyTraceResult` / `verifyTrace`, and `Move` / `expandAt` (`Sqlemma/Catalog.lean`) with soundness proofs `verifyTrace_sound` and `expandAt_sound` (`Sqlemma/CatalogSound.lean`); add Mathlib-free `Api/` (`Codec.lean`, `Protocol.lean`, `Handler.lean`, `Main.lean`) and `sqlemma-api` executable exposing `hello`, `catalog`, `normalize`, `checkEquiv`, `applyAt`, `verifyTrace`, and `expand` over strict, lossless typed-IR JSON lines (including round-tripping `opaqueOp`/`opaquePlan` and all `Postgres` types/ops/constraints); add `#guard` tests (`Tests/Api.lean`) and include `Api/` in `sqlemma-test`'s escape-hatch and layering scan. *Done.*
3. **M7.3 — Public API client, end-to-end integration tests, documentation, and exit.** Add the `sqlemma-client/` Rust crate (`Client`, typed `ClientError`, wire types matching `Api/Codec.lean` and `Api/Protocol.lean`, `PlanJson` / `expr` builders) with end-to-end integration tests against `sqlemma-api` covering all 7 endpoints, opaque barriers, constraints, move generation (`expand`), translation validation (`verifyTrace`), and `LEFT JOIN` → `INNER JOIN` on strict opaque predicates; update `SPEC.md`, `README.md`, and `.gitignore`. *Done.* **M7 is closed.**

### M8 — DataFusion Dialect & Engine Adapter

Second lawful dialect (`DataFusion` / Apache Arrow SQL semantics), multi-dialect support in `sqlemma-api` and `sqlemma-client`, and a real Apache DataFusion `OptimizerRule` integration crate.

**Steps.**

1. **M8.1 — `DataFusion` dialect, `LawfulDialect` proof, and tests.** Add `Sqlemma/Dialects/DataFusion.lean` (compute: Arrow 60 / DataFusion 56 types `bool`, `int8`..`int64`, `uint8`..`uint64`, `float32`, `float64`, `utf8`, `decimal128`, `date32`, `timestamp`; IEEE-754 non-trapping float arithmetic with `opErrorFree = true`; DataFusion 56 normalized `total_cmp` float equality/scalar comparison/grouping (`-0.0 = +0.0`, identical `NaN` bits equal, `-NaN ≠ +NaN`) with unnormalized `total_cmp` (`-0.0 < +0.0`) for `ORDER BY`/`MIN`/`MAX` and `eqIsKeyEq`/`keyIsId` kept conservatively `false`; wrapping integer `+`/`-`/`*`/unary `-` and checked `/`/`%` trapping on div-by-zero and `MIN / -1` / `MIN % -1` with `opErrorFree` kept conservatively `false`; checked `decimal128` arithmetic; total vs. fallible casts with `isTotalCast .decimal128 .decimal128 = false` and single-rounding `ofScientific` `decimal128 → float` casts; wrapping two's-complement `sumInt` / `sumDec` matching DataFusion 56 `add_wrapping` with `aggErrorFree = true` and `aggPermInvariant = true`), `Sqlemma/Dialects/DataFusionLawful.lean` (proof: `LawfulDialect DataFusion` and concrete `filter_split_equiv` / `normalize_sound` examples), and `Tests/DataFusion.lean`. *Done.*
2. **M8.2 — Multi-dialect `sqlemma-api` and `sqlemma-client`.** Refactor `Api/Codec.lean` around `DialectCodec D`, extract `Api/PostgresCodec.lean`, add `Api/DataFusionCodec.lean`, parameterize `Api/Protocol.lean` / `Api/Handler.lean` / `Api/Main.lean` (`--dialect postgres|datafusion`), add `Client::spawn_with_dialect` in `sqlemma-client`, and add Lean `#guard` and Rust end-to-end tests for `DataFusion`. *Done.*
3. **M8.3 — Apache DataFusion adapter crate and end-to-end validation.** Add the `sqlemma-datafusion/` Rust crate bridging DataFusion 56 `LogicalPlan` / `Expr` to `sqlemma-client` via a bidirectional `TranslationContext` side table (lowering modeled nodes/expressions and wrapping unmodeled operators and UDFs as `opaquePlan` / `opaqueOp`, with graceful `Transformed::no` fallback on unsupported Arrow types), implementing `SqlemmaOptimizerRule` (`datafusion::optimizer::OptimizerRule`) and `TranslationValidator` (Pattern B `checkEquiv`), and validating end-to-end against live DataFusion `SessionContext` execution (including boolean/filter simplification, `LEFT → INNER` join conversion, non-trapping `float64` division filter split at `Equiv`, custom `ScalarUDF` preservation, optimization below `Aggregate` opaque barriers, and translation validation). Extended with a dialect-polymorphic `exec` endpoint in `sqlemma-api` / `sqlemma-client` (`Client::exec`, bringing `sqlemma-api` to 8 endpoints) and a unified multi-engine differential/fuzz/validator/TPC-H/SLT harness in `conformance/` (`conformance/src/diff/`, `conformance diff --engine datafusion` under `--features datafusion`, and `conformance/tests/datafusion_conformance.rs`) comparing live DataFusion execution against Lean `DataFusion` `exec`, `SqlemmaOptimizerRule` at `Equiv` and `RefinesRemoveErr`, `errorFree` soundness, DataFusion's built-in optimizer via `TranslationValidator`, synthetic TPC-H smoke queries (Q1, Q3, Q5, Q6, Q10, Q12, Q14, Q19), `sqllogictest` files, and cross-engine comparison (`--cross-engine`). *Done.* **M8 is closed.**

### M9 — Full DataFusion 56 Operator Translation Coverage

Complete bidirectional translation of all read-query Apache DataFusion 56.0.0 `LogicalPlan` (all 27 variants matched exhaustively) and `Expr` (all 33 variants matched exhaustively) operators in `sqlemma-datafusion/src/translate/` (`mod.rs`, `lower_plan.rs`, `lower_expr.rs`, `reconstruct.rs`).

- **Scalar expressions, `Values`, and expression `Sort`:** Native lowering and reconstruction for `IsTrue`, `IsFalse`, `IsUnknown`, `IsNotTrue`, `IsNotFalse`, `IsNotUnknown`, searched and simple `Case` (`ite`, handling untyped `DataType::Null` branches), `Between` / `NOT BETWEEN`, `InList` / `NOT IN`, built-in `ScalarFunction`s (`coalesce`, `nvl`/`ifnull`, `nvl2`, `nullif` on non-float types — keeping float `nullif` opaque because DataFusion 56's `NULLIF(-0.0, 0.0)` returns `-0.0` instead of `NULL`, `abs`), Unicode `upper`/`lower` (`opaqueOp` with `errorFree`/`strict`/`deterministic` flags because `DataFusion.Op.upper`/`lower` are ASCII-only), `Decimal128` arithmetic guarded to precision-38 non-negative-scale non-division ops (`divDec` and `p < 38` stay `opaqueOp`), `TryCast` (`opaqueOp` with `errorFree = true, strict = true`), `LogicalPlan::Values`, expression-key `LogicalPlan::Sort` / `Limit(Sort)` (via pre-/post-sort `Project`), and `LogicalPlan::Repartition` (`opaquePlan` with `errorFree = true, deterministic = true`).
- **Full `JoinType` coverage & `JoinConstraint::Using`:** Native lowering and reconstruction for all 10 DataFusion 56 `JoinType` variants (`Inner`, `Left`, `Right` via swapped `left` + schema-restoring `Project`, `Full`, `LeftSemi`, `RightSemi`, `LeftAnti`, `RightAnti`, `LeftMark`/`RightMark` as `mark2` when `!null_aware` and `mark` when `null_aware`, and `LeftAnti`/`RightAnti` as `antiNA` when `null_aware`), plus `JoinConstraint::Using`.
- **Native `Aggregate` & `Window`:** Bidirectional translation for `LogicalPlan::Aggregate` (`count(*)`, `count`, `sum`, `avg`, `min`, `max`, `DISTINCT`, `FILTER`, `ORDER BY`, expression `GROUP BY` via pre-aggregation `Project`, keeping `GroupingSet`, `IGNORE NULLS`, and `COUNT(DISTINCT float)` (DF-BUG-004) opaque) and `LogicalPlan::Window` (`row_number`, `rank`, `dense_rank`, window aggregates, `ROWS`/`RANGE` frames, expression `PARTITION BY`/`ORDER BY` via pre-/post-window `Project`), enabling live `filterPushAggregate`, `filterPushWindow`, and `projectDropWindow` rewrites in DataFusion.
- **Native `MaterializedCte`, `RecursiveQuery`, and subqueries:** Full `LoweringScope` / `RecBinding` depth tracking for `MaterializedCtePlan::{Cte, Scan}` (`letRel`/`relRef`), `RecursiveQuery` + `CteWorkTable` (`letRec`/`relRef`), `OuterReferenceColumn`, `Exists`, `InSubquery`, `ScalarSubquery`, and `SetComparison`, enabling live verified subquery decorrelation (`EXISTS` → `LeftSemi Join`) in DataFusion while gracefully skipping IR-only intermediate nodes (`depJoin`, `single`, multi-key/residual-filter null-aware `mark`) via `AdapterError::UnrepresentablePlan`. *Done.* **M9 is closed.**

---

## 13. CI guardrails

1. **Axioms.** Every theorem depends only on `propext`, `Quot.sound` and `Classical.choice`. `Tests/AxiomCheck.lean` imports both umbrellas (item 4), so it checks every module; this rejects `sorry`, `native_decide` and `decide +native`.
2. **No escape hatches and kernel replay.** No `sorry`, `admit`, `axiom`, `native_decide`, `decide +native`, `@[implemented_by]`, `@[extern]`, `unsafe`, `partial` or `opaque` anywhere under `Sqlemma/`. No metaprograms or options either, since the axiom check cannot see a theorem the kernel never checked (`set_option debug.skipKernelTC true in run_cmd … addDecl …` proves `False` with no axiom): `sqlemma-test` rejects `set_option`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`, `elab`, `elab_rules`, the elaborator attributes `command_elab`, `term_elab` and `tactic`, `macro`, `macro_rules`, names starting `addDecl`, `addAndCompile`, `skipKernelTC`, `native`, `debug`, and every `#` command (`#eval` runs code, `#exit` hides the rest of a file). It scans `Runner/` and `Api/` by the same rules, word by word in the code, after blanking comments and the text of string and character literals. One loop it cannot see: `Runner/Main.lean` reads requests with core's `repeat`, which core defines with `partial`; it is the runner's only unbounded loop, and each step of it is the total `handleLine`. Beyond the source scan, `lake test` replays every module imported by `SqlemmaRuntime.lean` and `SqlemmaProofs.lean`, plus `Tests.RegistrySound`, through the toolchain's external kernel checker (`leanchecker`), rejecting any unchecked declaration however it was added. It runs one module per process in parallel (passing several larger modules at once crashes `leanchecker` with SIGSEGV on Lean 4.36).
3. **Warnings are errors.** `lake build --wfail`.
4. **Layers.** `SqlemmaRuntime.lean` and `SqlemmaProofs.lean` are the only lists of the compute and the proof modules: `lakefile.lean` builds the two layers from them and the axiom check imports them. `lake test` checks that every `.lean` file under `Sqlemma/` is imported by exactly one, that every module they import exists, and that they hold nothing but imports. It reads the imports of every compute, `Runner/`, and `Api/` module, which may name only core (`Init`, `Std`, `Lean`) and compute modules, and for `Runner/` / `Api/` also their own modules and `SqlemmaRuntime`: so no compute module reaches Mathlib or a proof module, even through another import, and `SqlemmaRuntime` builds on its own. Compute, `Runner/`, and `Api/` code also has no `noncomputable`, no `Classical` and no panicking `!` accessor (`get!`, `head!`, `xs[i]!`).
5. **Semantics validation.** A constructor is added to `Semantics.lean` only together with `#guard` tests for it and with the conformance records that exercise it passing.
6. **Conformance ratchet.** No record fails; no file drops below its `pass` floor or exceeds its `resource_limit` or per-reason `unsupported` ceilings in `baseline.toml`; `exclusions.toml` changes only with review.
7. **Law coverage.** Every rule in `Rewrite/` has a soundness theorem in `Laws/`, and `Tests/RegistrySound.lean` (`registry_probes_sound`) proves that every probe in `Runner/Falsify/Registry.lean` satisfies its emitted `Guarantee` against `eval`; from M4, `catalog_sound` covers the normalizer catalog.
