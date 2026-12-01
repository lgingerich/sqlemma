# `sqlemma` — Project Specification & Architecture

> **Machine-checked SQL rewrite laws in Lean 4, proved against a semantics checked by SQL conformance suites.**

Workflow and coding rules for contributors and agents live in [`AGENTS.md`](AGENTS.md).

---

## 1. Purpose and guarantees

Query optimizers are built from dozens of plan-rewriting rules. Rules that hold for sets and two-valued logic silently break under SQL's bags, `NULL`s, runtime errors and implementation-defined choice, and rules that move expressions around break scoping.

`sqlemma` is a library of rewrite laws with proofs:

1. **A typed IR in which ill-scoped and ill-typed plans cannot be written.** Plans are indexed by their context and output schema.
2. **A formal SQL semantics** covering bags, three-valued logic, runtime errors and implementation-defined choice, validated against SQL conformance suites (§9).
3. **Rewrite rules as ordinary functions on plans, each with a machine-checked soundness proof** against that semantics.
4. Later, built from those rules: **a verified normalizer and an equivalence checker**.

The project grows by SQL feature, core first (§2). How the result is exposed to engines is deliberately undecided (§10).

### 1.1 What is proved

For every rule: *the output plan is related to the input plan by one of the three relations of §6.5, for every model (database and statement environment) satisfying the stated integrity constraints.*

### 1.2 Trusted base

The proofs are relative to the following, which are trusted and not proved:

| Trusted component | How it is checked instead |
|---|---|
| Lean kernel | — |
| The semantics (`Core/Semantics.lean`) and the relation definitions | Conformance suites (§9); concrete examples pinned as tests |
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

**Staging rule.** A stage adds constructors and enumeration members. It never changes the shape of an existing constructor or the type of an index, so the IR of §4 is the target and each stage implements a subset of it. Where an existing constructor already admits a later stage's case — `setOp` with `all = false` is the `DISTINCT` form of M2 — `exec` defines it from the start, since every plan must evaluate, but the conformance front end reports it `unsupported` and no law covers it until its stage.

**What comes next is chosen by data.** The conformance harness reports, for every query it cannot yet represent, the construct that stopped it (§9.3). Within a stage and after M3, the most frequent reasons are built first.

**Not planned until the stages above are done** (§10): window functions, grouping sets, recursive CTEs, DML, volatile and uninterpreted functions, opaque operators, lambdas, a wire format, a C ABI, and engine adapters.

**Never in the verified core:** parsing, name resolution, `*` expansion, overload resolution and implicit casts. The conformance front end does these as unverified test tooling (§9.2).

**Never in scope:** cost-based optimization, physical planning.

---

## 3. Design decisions

| # | Decision | Why |
|---|---|---|
| 1 | **Intrinsically typed IR**: `Plan D Γ s`, indexed by dialect, context and output schema | Scope and type errors are unrepresentable |
| 2 | **Schemas are type-only** (`List Ty`); columns are positional | Nullability changes under valid rewrites; names carry no meaning |
| 3 | **One context of tagged bindings**: each entry is a row frame or a relation variable | One renaming and substitution infrastructure covers correlation and shared subplans |
| 4 | **Every rule preserves the output schema**: `Plan D Γ s → Option (Plan D Γ s)` | Congruence stays simple; a rule can be applied at any node without touching its ancestors |
| 5 | **Scalar functions are deterministic functions of their arguments and a statement environment** | Expression semantics is a function |
| 6 | **Errors are a single indistinguishable outcome**; `AND`/`OR` are error-strict and symmetric; only `ite` and `coalesce` are lazy | Every engine's evaluation order is then a refinement of the specification |
| 7 | **Three nested relations**: `Equiv` ⊂ `Refines` ⊂ `RefinesRemoveErr` | Each is transitive and congruent, so rules compose freely |
| 8 | **Grouping equality is a per-type key function**, separate from value identity and from `=` | Some dialects group values that remain distinguishable (`-0.0`, `numeric` scale, collations) |
| 9 | **Dialect differences live in the dialect's types and functions, or in explicit IR variants** — the core semantics has no dialect flags | Laws are proved once per IR variant |
| 10 | **Definitions that compute are kept apart from proofs**: syntax, rules, analyses and the evaluator import no Mathlib | The evaluator must run to be tested; keeping rules computable too leaves every option of §10 open |
| 11 | **First dialect: generic SQL**, parsed by the Rust `sqlparser` crate's `GenericDialect`, with behaviour pinned by conformance suites | A real, engine-neutral target; PostgreSQL is the fallback (§5) |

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
- Statement parameters, when they arrive, are the outermost row frame.

**Renaming and substitution.** `Ren Γ Γ'` maps variables to variables and relation variables to relation variables. `Sub Γ Γ'` maps variables to expressions and relation variables to relation variables. Both act on the whole mutual family, with proved identity and composition laws. `strengthen : Plan D (b :: Γ) s → Option (Plan D Γ s)` succeeds when a plan does not mention the head binding. `Ren` is defined with the contexts; `Sub`, the actions on the mutual family and `strengthen` follow the syntax, in `Core/Subst.lean`.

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
  | join : (k : JoinKind) → Plan D Γ a → Plan D Γ b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.out D a b)
  | depJoin : (k : JoinKind) → Plan D Γ a → Plan D (.row a :: Γ) b →
      Expr D (.row (a ++ b) :: Γ) D.boolTy → Plan D Γ (k.out D a b)
  | setOp : SetOp → (all : Bool) → Plan D Γ s → Plan D Γ s → Plan D Γ s
  | limit : Plan D Γ s → List (SortKey s) → (fetch : Option Nat) → (offset : Nat) → Plan D Γ s
  | letRel : Plan D Γ a → Plan D (.rel a :: Γ) s → Plan D Γ s
  | relRef : RelVar Γ s → Plan D Γ s
inductive Rows (D : Dialect) : Ctx D → Schema D → Type
  | nil : Rows D Γ s
  | cons : Exprs D Γ s → Rows D Γ s → Rows D Γ s
end

structure Query (D : Dialect) (out : Schema D) where
  full   : Schema D
  plan   : Plan D [] full
  order  : List (SortKey full)
  fetch  : Option Nat
  offset : Nat
  output : Cols full out        -- final column selection, after sorting
```

**Supporting definitions**

- `SortKey s` is a column of `s` with `desc` and `nullsFirst`. Sorting and grouping take **columns, not expressions**; a `project` underneath computes anything more complex.
- `AggCall s ret` holds an aggregate function, its argument columns, `distinct`, an optional Boolean filter column, and a list of sort keys.
- `Group s ks` is either `scalar` (no keys; always exactly one output row) or `keys cols` (one row per non-empty group).
- `JoinKind` grows to `inner | left | full | semi | anti | antiNA | mark | mark2 | single`. `k.out` gives `a ++ b` for `inner`, `left`, `full` and `single`; `a` for `semi`, `anti` and `antiNA`; `a ++ [boolTy]` for the mark kinds. `depJoin` does not admit `full`.
- `SetOp` is `union | intersect | except`. `ScalarMode` is `errorOnMany | anyRow`. `Quant` is `any | all`.

**Derived forms** (helper definitions, not constructors)

| SQL | Encoding |
|---|---|
| `CASE WHEN … END` | nested `ite` |
| `NULLIF`, `BETWEEN` | `ite` and `and` over dialect comparisons |
| `IN (list)`, `LIKE`, `CAST` | dialect functions |
| Cross join | inner `join` on `lit true` |
| Right outer join | `left` with inputs swapped, under a `project` |
| `EXISTS (q)` | `quant .any q (lit true)` |
| `x IN (q)` / `x NOT IN (q)` | `quant .any q (eq x↑ col₀)`, and its `not` |
| `x < ALL (q)` | `quant .all q (lt x↑ col₀)` |
| A non-root `ORDER BY` with no limit | `limit` with `fetch = none`, `offset = 0` |

### 4.3 Encoding rules

These follow from how Lean's kernel and pattern matcher behave and are binding on all core code:

1. **List-shaped children are explicit members of the mutual block** (`Exprs`, `Rows`). `List (Expr …)` and `HList (Expr …)` are rejected by the kernel because the context is an index.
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

  AggOp     : List Ty → Ty → Type                                       -- M2, with the fields below
  evalAgg   : Env → AggOp args ret → List (Row args) → Except Unit (Option (Val ret))
  aggOnEmpty        : AggOp args ret → Option (Val ret)
  aggPermInvariant  : AggOp args ret → Bool
  aggDupInsensitive : AggOp args ret → Bool
  aggErrorFree      : AggOp args ret → Bool
```

`LawfulDialect D` states:

- `ofBool` and `toBool` are inverse.
- `cmp t` is a total preorder for every `t`.
- Each Boolean flag implies its property: `opStrict f` means a `NULL` argument gives `NULL`; `opErrorFree f` means `evalOp` never returns an error; `eqIsKeyEq t` means `evalEq t a b = ok (some (gkey a == gkey b))`; `keyIsId t` means `gkey t` is injective; and likewise for the aggregate flags.
- `evalAgg env f [] = ok (aggOnEmpty f)`.

A flag may always be `false`; laws that need a property take it as a checked precondition.

**The first instance, `Generic`,** models portable SQL as parsed by the `sqlparser` crate's `GenericDialect`: 64-bit integers, text and Booleans in M1; a real type and the aggregates `count`, `sum`, `avg`, `min`, `max` in M2. A parser dialect fixes syntax only, so behaviour comes from two sources, in this order:

1. **The engine-independent records of the conformance corpus** (§9). Where they pin a behaviour, that is the behaviour.
2. **The SQL standard**, for whatever no record pins: integer overflow and division by zero are errors, integer division truncates, text compares by code point.

Every behaviour of the second kind is listed in `Dialects/Generic.lean` as unpinned. An engine-independent record that contradicts the standard is a decision for the project owner, not the implementer.

**Fallback.** If at the end of M1 the generic reading proves too loose — too many in-scope records are engine-specific, or too many behaviours stay unpinned — the first dialect becomes PostgreSQL: parsed with `PostgreSqlDialect` and checked against the records that apply to PostgreSQL. The `Dialect` interface and the laws, which hold for every lawful dialect, are unaffected.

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

abbrev Bag (s : Schema D) := Multiset (Row D s)
abbrev Outcomes (α : Type) := Set (Except Unit α)

noncomputable def eval  (M : Model D) : Plan D Γ s → Valuation Γ → Outcomes (Bag s)
noncomputable def evalE (M : Model D) : Expr D Γ t → Valuation Γ → Outcomes (Option (D.Val t))
noncomputable def evalQ (M : Model D) : Query D out → Outcomes (List (Row D out))
```

- `Valuation Γ` assigns a row to each row frame and a bag to each relation variable. Both `DB` and the relation frames of `Valuation` hold lists, read as bags (a `Multiset` is a quotient of `List`), so `exec` and `eval` share one database and one valuation type.
- `M ⊨ C` says the database satisfies a list of constraints (not-null, unique, primary key, foreign key).
- Each outcome is either `error ()` or a result. A set with more than one element means implementation-defined choice.
- `eval` is set-valued from M1 so its type never changes, although every Core plan has exactly one outcome when `gkey` is injective. A Core query can have several: ties in its ordering.
- **Totality** is a theorem: `eval` is never empty.
- `Model` is a structure so that later additions (interpretations of uninterpreted functions) do not change any signature.

### 6.2 Sources of choice

Expressions are deterministic except through the subqueries they contain. Choice arises only from:

- the representative returned for a key class when `gkey` is not injective
- `limit`, and the ordering at the query root, when the sort keys do not totally order the input
- order-sensitive aggregates without a total order on their input
- `scalar` in `anyRow` mode

### 6.3 Errors

There is one error value.

- **Operators absorb errors.** A plan operator evaluates all its children and all its expressions on all the rows they apply to, and yields `error ()` if any evaluation does.
- **`and`, `or` evaluate both operands**; the result is an error if either is, and otherwise the Kleene value. Operand order is irrelevant.
- **`ite c a b`** evaluates `c`, then `a` if `c` is true and `b` otherwise (including `NULL`).
- **`coalesce a b`** evaluates `a`, and `b` only if `a` is `NULL`.
- **`call`** evaluates every argument.
- **`quant`** evaluates its predicate on every row of the subquery.
- **Joins** evaluate the condition on every pair, including for `semi` and `anti`.
- **A `depJoin`** evaluates its right side once per left row, so not at all when the left is empty.

This is the most error-prone reading SQL permits. An engine that short-circuits `AND`, stops a semi-join at the first match, or skips dead rows is an error-removing refinement of it. A query that needs a guaranteed guard uses `CASE`.

### 6.4 Semantics by operator

| Construct | Meaning |
|---|---|
| `filter p e` | Rows of `p` on which `e` is `TRUE` |
| `project p es` | One output row per input row |
| `distinct p` | One member of each key class of `p` |
| `join inner/left/full` | Pairs on which the condition is `TRUE`; unmatched rows padded with `NULL` on the outer sides |
| `setOp` | Per key class with multiplicities `m`, `n`: `UNION ALL` gives `m + n`; `INTERSECT ALL` gives `min m n`; `EXCEPT ALL` gives `m − n` floored at zero; the `DISTINCT` forms give at most one |
| `aggregate p g aggs` | For `keys`: one row per non-empty key class. For `scalar`: exactly one row. Each call filters, projects its arguments, deduplicates by key if `distinct`, takes any permutation consistent with its sort keys, and applies `evalAgg` |
| `limit p keys fetch offset` | Any ordering of `p` consistent with `keys`; drop `offset` rows, keep `fetch` |
| `join semi` / `anti` | Left rows with some / no right row making the condition `TRUE` |
| `join antiNA` | Left rows for which the condition is `FALSE` on every right row |
| `join mark` | Left row plus a flag: `TRUE` if some pair is `TRUE`, else `NULL` if some pair is `NULL`, else `FALSE` |
| `join mark2` | Left row plus a flag: `TRUE` if some pair is `TRUE`, else `FALSE` |
| `join single` | As `left`, but an error if any left row has more than one match |
| `depJoin k` | As `join k`, with the right side evaluated separately for each left row |
| `letRel b body` | Evaluate `b` once; evaluate `body` with the relation variable bound to that bag |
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
| `RefinesRemoveErr` | `error ∉ O₁ → O₂ ⊆ O₁` | If the original cannot fail, the rewrite cannot fail and returns one of its results. If the original can fail, the rewrite is unconstrained |

Each relation implies the next, each is reflexive and transitive, and each is a congruence for every constructor (`Laws/Congruence.lean`). A chain of rules therefore satisfies the weakest relation used in it.

**Every law is stated at the strongest relation that holds.** A law that is `Equiv` only under a side condition is stated twice: once with the condition at `Equiv`, once without it at the weaker relation.

**Expected classification of common rewrites.** These are predictions to be confirmed or corrected by proof. `ErrorFree` is the analysis of §7.

| Rewrite | Relation |
|---|---|
| `a AND b` ↔ `b AND a`; join commutation | `Equiv` |
| Split `σ[a ∧ b](P)` into `σ[b](σ[a](P))` | `Equiv` if `ErrorFree b`, else `RefinesRemoveErr` |
| Merge `σ[b](σ[a](P))` into `σ[a ∧ b](P)` | `Equiv` if `ErrorFree b`; otherwise not a law |
| Move a filter into an inner join's condition | `Equiv` if the filter is `ErrorFree`; otherwise not a law |
| Push a filter below one side of an inner join | Needs the filter `ErrorFree`; then `Equiv` if the join condition is too, else `RefinesRemoveErr` |
| Join association | Needs the condition that moves inward `ErrorFree`; then as above |
| Prune an unused projected expression | `Equiv` if it is `ErrorFree`, else `RefinesRemoveErr` |
| Replace `σ[false](P)` by an empty `values` | `Equiv` if `P` is `ErrorFree`, else `RefinesRemoveErr` |
| Remove `distinct` over a unique key | `Equiv` |
| Outer join to inner join under a null-rejecting filter | `Equiv` |
| Subquery expression to `depJoin` (outside lazy positions) | `Equiv` |
| `depJoin` with an uncorrelated right side to `join` | `Equiv` if the right side is `ErrorFree` |
| `single` join to `left` join | `Equiv` given at most one match per row, else `RefinesRemoveErr` |
| Add a tie-breaking key to a `limit` | `Refines` |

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
| `errorFree e` / `errorFree p` | No evaluation yields `error ()` | M1 |
| `notNull p i` | Column `i` is never `NULL` | M1 |
| `nullRejects e i` | `e` is not `TRUE` when column `i` is `NULL` | M1 |
| `respectsKeys e` | `e` gives key-equal results on key-equal inputs | M1 |
| `deterministic p` | The outcome set is a singleton | M2 |
| `uniqueKeys p ks` | No two rows of `p` agree on `ks` by key equality | M2 |
| `funcDeps p lhs rhs` | Rows agreeing on `lhs` agree on `rhs` | M2 |
| `atMostOneRow p` | `p` returns zero or one row | M2 |

`errorFree` is the analysis the laws lean on most: it turns the conditional rows of §6.5 into `Equiv`.

---

## 8. Rules, decorrelation and the normalizer

### 8.1 Rules

```lean
abbrev Rule (D : Dialect) := ∀ {Γ : Ctx D} {s : Schema D}, Plan D Γ s → Option (Plan D Γ s)
```

- Rule functions live in `Rewrite/` and import no Mathlib.
- For each rule `r`, `Laws/` proves `r p = some q → Rel C p q`.
- A rule that permutes or reassociates columns wraps its result in a `project` that restores the original schema. Join commutation is `join inner l r c ↦ project (join inner r l c′) swap`.
- A column-mapped form of each relation (`EquivUpTo ρ`) is used inside proofs and is not part of any rule's interface.

### 8.2 Decorrelation (M3)

1. **Subquery expressions become dependent joins.** A `quant` in a filter becomes a `depJoin` of kind `semi`, `anti` or `antiNA`; elsewhere it becomes a `mark` `depJoin` followed by a use of the flag. A `scalar` becomes a `single` `depJoin`.
2. **Dependent joins are pushed down** through filter, project, join, aggregate, set operation, `distinct` and `values`, until the right side no longer mentions the bound frame (`strengthen` succeeds) and the `depJoin` becomes a `join`.
3. **Where the right side must be evaluated once per distinct binding** (aggregates, set operations), the general Neumann–Kemper form is used: the left input is bound with `letRel`, its distinct correlated columns form a domain `D`, the dependent join is taken against `D`, and the result is joined back on `notDistinct`. Scalar aggregates rejoin `D` with a left join and substitute `aggOnEmpty` for groups with no rows.
4. **Each subquery is decorrelated atomically.** If a `depJoin` remains, the attempt is discarded and the original subquery expression is kept.

### 8.3 Catalog, normalizer and equivalence checker (M4)

- A catalog entry is a name, a `Rule` and a relation tag. `applyAt : Path → Rule D → Plan D Γ s → Applied q | NoMatch | BadPath` applies a rule at one node; soundness follows from congruence. One theorem, `catalog_sound`, states that every entry satisfies its tag.
- `normalize (level : Guarantee) (fuel : Nat)` applies catalog rules at or above the chosen relation, in phases: simplify; decorrelate; split and push filters; merge and prune projections; simplify. It returns the plan and a trace of rules applied.
- **Theorem (`normalize_sound`):** the output is related to the input by the chosen relation.
- `checkEquiv p q` normalizes both and compares; it answers `Equal` or `Unknown`, never `Different`.

---

## 9. Conformance testing

The proofs say that rules preserve `eval`. Conformance testing is what says `eval` is SQL.

### 9.1 Suites

| Suite | What it contains | Role here | From |
|---|---|---|---|
| **SQLite `sqllogictest` corpus** | Millions of queries with expected results, written to compare engines against each other; records that hold for only some engines are marked `skipif` / `onlyif` | Primary: validates the semantics, measures coverage, falsifies candidate laws | M1 |
| **`sqltest`** | Statements for each feature of the SQL standard, by feature ID; checks acceptance, not results | A coverage map of the front end by standard feature | M2 |
| **TPC-H and TPC-DS** | Realistic analytical queries, with reference answers | Coverage; end-to-end decorrelation targets | M3 |
| **SQLancer's oracles** | Metamorphic identities such as ternary logic partitioning | Proved here as laws | M1 on |
| **PostgreSQL regression suite; DuckDB's test suite** | Engine-specific expected results | When that dialect is added | §10 |

Suites are pinned by commit under `testdata/` as submodules and are never edited.

### 9.2 Pipeline

```text
record ──► SQL text ──► AST ──► RawPlan ──► Query D out ──► rows ──► compare with the record
   (1)          (2)        (3)        (4)              (5)       (6)
```

| Step | Where | What |
|---|---|---|
| 1. Read records, sort modes, result hashing | Rust, the crate's own reader, following the corpus's `src/sqllogictest.c` | The suite's own format rules |
| 2. Parse | Rust, `sqlparser` with `GenericDialect` | — |
| 3. Resolve names, expand `*`, desugar into the derived forms of §4.2 | Rust | Produces a positional, untyped `RawPlan`, or `unsupported(reason)` |
| 4. Elaborate: infer types, resolve overloads, insert numeric promotions | Lean, `Runner/Elaborate.lean` | Produces the typed IR, or `unsupported(reason)` |
| 5. Evaluate | Lean, `exec` | — |
| 6. Format and compare | Rust | — |

- The Lean side is one long-running executable, `sqlemma-run`, driven over standard input and output with one JSON message per line. It holds table contents, so `CREATE TABLE` and `INSERT` in a test file are interpreted by the runner.
- `RawPlan` and `elaborate` are test tooling with no stability promise. They are not a public API.
- Each run reports, for the first dialect, only **engine-independent records**: those with no `skipif` or `onlyif`, and not after a conditional `halt` (the engines it names stop reading the file there, so what follows holds for some engines only).
- **Statements.** The runner interprets `CREATE TABLE` (column constraints are ignored), `INSERT` from `VALUES` or a query, and `DROP TABLE`; `CREATE INDEX` and `DROP INDEX` are accepted and do nothing. A record of several statements runs each in order. A `statement error` record is never applied, since the reference engines rejected it, and is `unsupported`: the harness cannot check why a statement fails. Every other statement is `unsupported`.
- **Poisoning.** A statement that is not applied as the reference engines applied it (unsupported, failed, engine-specific or excluded) poisons the tables it may change, or every table when they cannot be determined. A later record of the file that reads or writes a poisoned table is `unsupported`, naming the statement.
- **No implicit casts.** Elaboration inserts none in M1, since `Generic` has one numeric type and no cast functions: a bare `NULL` with no type from its context (ISO SQL types a `NULL` by its context), an operand of another type than its position requires (a Boolean where an integer is required, or the reverse), and a result column whose type does not match its record's type letter (`I`, `T`, `R`) are `unsupported`, never coerced.
- **Chained comparisons.** A comparison with an unparenthesized comparison as an operand (`a = b < c`) is `unsupported`: `sqlparser` nests it left to right, engines differ, and ISO SQL's <comparison predicate> admits no such operand.
- **Operators and functions.** The front end sends SQL operators (`+`, `<`, `||`, `IN (list)`, ...) and SQL function calls as different wire nodes, resolved separately, so a function name written in SQL (`add(1, 2)`) never reaches an operator.
- **Default `NULL` ordering.** Without `NULLS FIRST` or `NULLS LAST`, the front end sorts `NULL` as the smallest value (`nullsFirst = !desc`). The standard leaves this implementation-defined, and no engine-independent record pins it (`Dialects/Generic.lean`).

### 9.3 Record status and the ratchet

Every record ends in exactly one status:

| Status | Meaning |
|---|---|
| `pass` | `exec` produced the expected result |
| `unsupported(reason)` | The query uses a construct outside the current stage; `reason` names it |
| `excluded(reason)` | Listed by hand in `conformance/exclusions.toml`, with a justification |
| `fail` | Anything else, including a crash or an elaboration error on a supported construct |

- **No `fail` is ever accepted.** A failing record is a wrong semantics, a wrong front end, or an engine-specific record that needs an exclusion.
- **Resource guard.** `exec` materializes cross products, and the corpus joins up to dozens of tables. Before evaluating, the runner bounds the largest intermediate row count (a scan its table's size, a join the product, a union the sum, other operators their input) and answers `tooLarge` above a limit (2,000,000 rows; `sqlemma-run --max-rows`, which `check --max-rows` passes on). The harness also restarts a runner whose request outlives a timeout (20 s; `check --timeout`) and replays the file's state. A file's statements run once, in order, on one runner; its queries are spread over all runners (`check --jobs`), each of which replays the file's applied changes up to the query's record, so at most `--jobs` queries are evaluated at once. Both are reported as `fail`, with reason `resource limit` or `timeout`, counted apart from other fails. **Open decision for the project owner:** whether these become a status of their own, exclusions, or a reason to make `exec` cheaper. Until then the full corpus cannot pass.
- **`conformance/baseline.toml`** records the `pass` count per test file. A change may raise it and may not lower it. `check --update-baseline` raises it from a run even when records fail, and refuses to lower any count; `check` exits nonzero on any `fail` and on any file below its baseline.
- **The `unsupported` histogram**, by reason, is printed on every run. It is the backlog (§2).
- **The smoke set** (`conformance/smoke.txt`, a fixed list of files) runs on every change; the whole corpus runs before a milestone closes.

### 9.4 Rule falsification

For every query the pipeline can represent, and every node where a rule fires, the harness evaluates the plan before and after and checks the rule's relation: equal results, or an error in the original where the relation allows it. This runs for candidate rules before any proof is attempted, and stays on afterwards as a check that `exec`, the rules and the proofs still agree.

### 9.5 What the suites do not establish

- **Errors.** The corpus rarely exercises runtime errors, so §6.3 rests on the SQL standard and hand-written `#guard` tests.
- **Unpinned behaviours** of the dialect (§5).
- **Implementation-defined choice.** A record fixes one acceptable answer; the harness can only check queries whose outcome is unique.

---

## 10. Deferred

Nothing here is designed in detail, and none of it is started before M4 is complete.

- **Public API.** How engines consume the laws and the normalizer is undecided: candidates are a wire format with an elaborator and its inverse, a C ABI, and per-engine adapters. Decisions 2 and 10 of §3 exist so that none of these is ruled out.
- **Opaque operators and uninterpreted functions**, which let real engine plans pass through with unknown parts intact; volatile functions would live inside opaque operators.
- **More SQL:** window functions, grouping sets, statement parameters, recursive CTEs.
- **An error-adding relation** (`RefinesAddErr`: the rewrite may fail where the original did not, but never returns a wrong result). Error-removing and error-adding rewrites cannot be interleaved soundly, so it comes with a phase discipline.
- **More dialects.** PostgreSQL first; it is also the first with a non-injective `gkey`.
- **A verified result checker**, so that queries with several acceptable answers can be tested.

---

## 11. Repository layout

Modules marked *compute* import no Mathlib. Modules marked *proof* may.

```text
sqlemma/
├── AGENTS.md
├── SPEC.md
├── lakefile.lean               -- libraries `SqlemmaRuntime` (compute), `SqlemmaProofs` (proof, from M1 step 3),
│                               --   `Runner` and `Tests`; executables `sqlemma-run` and `sqlemma-test` (`lake test`)
├── lean-toolchain
├── Sqlemma/
│   ├── Core/
│   │   ├── Dialect.lean        -- Dialect, Row, HList                      compute
│   │   ├── Ctx.lean            -- Binding, Col, Var, RelVar, Ren           compute
│   │   ├── Plan.lean           -- mutual Expr/Exprs/Plan/Rows, Query       compute
│   │   ├── Subst.lean          -- renaming, Sub, strengthen, their laws    compute
│   │   ├── Exec.lean           -- evaluator                                compute
│   │   ├── Lawful.lean         -- LawfulDialect                            proof
│   │   ├── Semantics.lean      -- Model, eval, relations, constraints      proof (trusted)
│   │   └── ExecSound.lean      -- agreement, totality                      proof
│   ├── Dialects/
│   │   ├── Generic.lean        -- the first instance; lists unpinned behaviours  compute
│   │   └── GenericLawful.lean                                              proof
│   ├── Analyses/
│   │   ├── Static.lean         -- the analyses of §7                       compute
│   │   └── Sound.lean                                                      proof
│   ├── Rewrite/                -- one file per operator family             compute
│   ├── Laws/                   -- Congruence + one file per Rewrite file   proof
│   ├── Catalog.lean            -- M4                                       compute
│   ├── Normalize.lean          -- M4                                       compute
│   └── NormalizeSound.lean     -- M4                                       proof
├── Runner/                     -- Lean side of the conformance harness (not trusted, no Mathlib)
│   ├── RawPlan.lean            -- positional untyped plan, requests, JSON decoding
│   ├── Elaborate.lean          -- RawPlan → typed IR, for any dialect's `FrontEnd`
│   ├── Generic.lean            -- `Generic`'s front end: type names, literals, overloads, rendering
│   ├── Handler.lean            -- table state, requests to responses, resource guard
│   └── Main.lean               -- `sqlemma-run`: the JSON-lines loop
├── conformance/                -- Rust crate: suite readers, `sqlparser` front end, comparison
│   ├── src/main.rs             -- `check`: command line, file list, baseline ratchet
│   ├── src/suite.rs            -- the crate's own reader of SQLite `sqllogictest` files,
│   │                           --   following the corpus's `src/sqllogictest.c`
│   ├── src/frontend/           -- SQL text → requests: names, `*`, desugaring, statements, poisoning
│   ├── src/raw.rs              -- the wire protocol's types
│   ├── src/runner.rs           -- the `Engine` interface; `sqlemma-run` client with a timeout
│   ├── src/cursor.rs           -- an engine at a point of a file's log: the one replay mechanism
│   ├── src/file.rs             -- a file's statement pass and query jobs; each record's status
│   ├── src/schedule.rs         -- spreads files and query jobs over workers
│   ├── src/status.rs           -- record statuses and fail kinds
│   ├── src/compare.rs          -- result rendering, sort modes, hashing, as `sqllogictest.c`
│   ├── src/report.rs           -- the run report
│   ├── src/baseline.rs         -- `baseline.toml` and the ratchet
│   ├── src/exclusions.rs       -- `exclusions.toml`
│   ├── src/util.rs             -- variant names, TOML file reading
│   ├── tests/contract.rs       -- every wire shape against the built `sqlemma-run`
│   ├── tests/runner.rs         -- the client against a stub runner: timeout, crash, protocol
│   ├── baseline.toml
│   ├── exclusions.toml
│   └── smoke.txt
├── testdata/                   -- pinned suites (submodules)
│   └── sqllogictest/           -- the SQLite corpus
└── Tests/
    ├── Guards.lean             -- #guard tests of exec and of each rule
    ├── Runner.lean             -- #guard tests of decoding, elaboration and the handler
    ├── AxiomCheck.lean
    └── Main.lean               -- `lake test`: escape-hatch scan
```

---

## 12. Milestones

### M1 — Core

Everything in the Core row of §2, in this order.

1. **IR and evaluator.** `Dialect` (Core fields) and the `Generic` instance; `Ctx.lean`; `Plan.lean`; `Subst.lean` with `Ren`, `Sub`, `strengthen` and their laws; `Exec.lean` with `#guard` tests.
2. **Conformance harness.** `Runner/`, the `conformance/` crate, the `sqllogictest` corpus pinned; first `baseline.toml` and first `unsupported` histogram.
3. **Semantics.** `Semantics.lean`, the three relations, congruence for every Core constructor; agreement and totality of `exec`; `LawfulDialect` for `Generic`.
4. **Encoding checkpoint.** With filter split and merge, join commutation and join association proved, confirm:
   - no theorem statement contains a cast or heterogeneous equality;
   - every rule compiles as an ordinary pattern match, with no hand-written motives;
   - the renaming and substitution lemmas extend to a new constructor by adding one case each.

   If any fails, stop and raise it before writing more laws.
5. **Analyses.** `errorFree`, `notNull`, `nullRejects`, `respectsKeys`, with soundness.
6. **Laws**, each falsified over the corpus first (§9.4):
   - **Boolean:** commutativity, associativity and idempotence of `and`/`or`; De Morgan; double negation; units and zeros; `ite` and `coalesce` simplification; `isNull` of a non-null expression.
   - **Filter:** split, merge, commute, `filter true`, `filter false`; through `project`, `UNION ALL` and `distinct`; into a join condition; below either side of a join; ternary partition (`P` is the union of its rows where `p` is true, false, and `NULL`).
   - **Project:** identity, fusion, pruning; through `UNION ALL`.
   - **Join:** commutation, association, condition simplification.
   - **Union:** commutativity, associativity, empty identity.
   - **Distinct:** idempotence; over `values` of one row.

**Exit.** No failing record in the whole corpus; baseline committed. **Dialect decision:** keep `Generic` or switch to PostgreSQL (§5), from the share of in-scope records that are engine-specific and the length of the unpinned list.

### M2 — Extended

Everything in the Extended row of §2.

- Outer joins, the remaining set operations, `aggregate`, `limit`; the remaining `Dialect` fields and the real type.
- `sqltest` wired in as a front-end coverage report.
- Constraints and `M ⊨ C`; `deterministic`, `uniqueKeys`, `funcDeps`, `atMostOneRow`.
- Laws: outer to inner join under a null-rejecting filter; join elimination over a foreign key; `distinct` and aggregate elimination over a unique key; filter through `aggregate` on grouping keys; set-operation algebra; `limit` through `project` and `UNION ALL`.

### M3 — Subqueries and decorrelation

Everything in the Subqueries row of §2, and §8.2.

- TPC-H and TPC-DS wired in; their queries join the `unsupported` histogram.
- End-to-end proofs, and `#guard` tests with `NULL` keys, `NULL` values and duplicate outer rows, for:
  1. `SELECT k FROM l WHERE EXISTS (SELECT r.v FROM r WHERE r.k = l.k EXCEPT SELECT 10)`
  2. `SELECT k FROM l WHERE l.k = (SELECT count(*) FROM r WHERE r.k = l.k)`
  3. `SELECT k FROM l WHERE l.k NOT IN (SELECT r.k FROM r)`

### M4 — Catalog, normalizer, equivalence checker

§8.3, with `catalog_sound` and `normalize_sound`.

---

## 13. CI guardrails

1. **Axioms.** Every theorem depends only on `propext`, `Quot.sound` and `Classical.choice`.
2. **No escape hatches.** No `sorry`, `admit`, `axiom`, `native_decide`, `@[implemented_by]`, `@[extern]`, `unsafe` or `partial` anywhere under `Sqlemma/`. `lake test` scans `Runner/` too. One loop it cannot see: `Runner/Main.lean` reads requests with core's `repeat`, which core defines with `partial`; it is the runner's only unbounded loop, and each step of it is the total `handleLine`.
3. **Warnings are errors.** `lake build --wfail`.
4. **Compute modules import no Mathlib.** `SqlemmaRuntime` builds on its own.
5. **Semantics validation.** A constructor is added to `Semantics.lean` only together with `#guard` tests for it and with the conformance records that exercise it passing.
6. **Conformance ratchet.** No record fails; no file's `pass` count is below `baseline.toml`; `exclusions.toml` changes only with review.
7. **Law coverage.** Every rule in `Rewrite/` has a soundness theorem in `Laws/`; from M4, `catalog_sound` covers the catalog.
