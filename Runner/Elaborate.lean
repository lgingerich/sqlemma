import Runner.RawPlan
import Sqlemma.Analyses.Static

/-!
# Elaboration: raw plans to the typed IR

Step 4 of the conformance pipeline (`SPEC.md` §9.2). The elaborator infers types,
resolves overloads, inserts dialect widening casts (`FrontEnd.promote`) and
explicit `CAST` operations (`FrontEnd.explicitCast`), and builds a `Query D out`.
It translates only: the typed plan has the same operators, in the same order, as
the raw plan (with a widening `project` on a set-operation side only when the
two sides have different schemas that share a common supertype).

Typing is bidirectional. `elabExpr` infers a type and takes an optional expected
type, which only a bare `NULL` needs, and which `ite` and `coalesce` pass down to
their branches when both are untyped `NULL`s. A caller that needs a particular
type then checks or widens the inferred one with `coerce`. A conversion that is
not an implicit widening cast of the dialect is
`unsupported "implicit cast <from> to <to>"`. Any other ill-typed or ill-scoped
plan is `fail`.

Where an expression's type does not escape and cannot affect the result (`IS NULL`,
`=`, `IS NOT DISTINCT FROM`), an untyped-`NULL` operand is given `D.boolTy`, since
its only non-erroring value is `none` and none of those operators inspects the type
on `none`. Everywhere a type escapes (`SELECT NULL`, `VALUES (NULL)`), an untyped
`NULL` stays `unsupported "untyped NULL"`. "Untyped" is the error `untypedNull`,
which a position that can supply a type recovers from with `typed?`; a dialect's
overload resolution raises it too, for an operator it cannot resolve without a
typed argument (`Postgres`'s arithmetic).

Expressions and plans are elaborated together, in one mutual block, because an
expression may hold a subquery (`SPEC.md` §6.4) and a plan's nodes hold
expressions. Each is elaborated in a context `Γ` of row frames: a plan node's
expressions see its input row at depth 0 and `Γ` further out, a quantifier's
predicate sees the subquery's row at depth 0, and `VALUES` rows see `Γ` itself. A
scalar subquery's plan must have exactly one column; it is elaborated with the
scalar's expected type, which types a bare `NULL` in it.

The dialect-specific parts (type names, literals, implicit widening and explicit
casts, overload resolution, value rendering) are a `FrontEnd` record, so this
module works for every dialect.
-/

namespace Sqlemma.Runner

open Lean (Json)

/-- Why a request could not be elaborated. `unsupported` is for constructs outside
the current stage or the dialect, with a short reason naming the construct;
`fail` is everything else, including an ill-typed plan on a supported construct. -/
inductive ElabError where
  | unsupported (reason : String)
  /-- A bare `NULL`, or an expression built only from them, whose type nothing in
  its context determines. In ISO SQL a <null specification> is contextually typed,
  so a bare one is not valid there. It is answered `unsupported "untyped NULL"`,
  unless a position that can supply a type itself recovers from it (`typed?`). -/
  | untypedNull
  | fail (message : String)

/-- The elaboration monad. -/
abbrev ElabM := Except ElabError

/-- `x`'s result, or `none` if `x` fails with `untypedNull`. A position that can
type an untyped `NULL` operand itself (the other operand of a pair, a comparison,
`IS NULL`, an operator's signature) first elaborates the operand with no expected
type, and supplies a type when this is `none`. -/
def typed? {α : Type} (x : ElabM α) : ElabM (Option α) :=
  match x with
  | .ok a => pure (some a)
  | .error .untypedNull => pure none
  | .error e => throw e

/-- An overload resolver: the dialect operation named by a string for arguments of
the given types, where `none` is an untyped-`NULL` argument, whose type the
signature decides. -/
abbrev Resolver (D : Dialect) :=
  String → List (Option D.Ty) → ElabM ((args : List D.Ty) × (ret : D.Ty) × D.Op args ret)

/-- An aggregate resolver: the dialect aggregate named by a canonical wire name
for arguments of the given types. -/
abbrev AggResolver (D : Dialect) :=
  (name : String) → (args : List D.Ty) → ElabM ((ret : D.Ty) × D.AggOp args ret)

/-- The dialect-specific part of the runner.

* `ty` maps a canonical type name to a type, or answers `unsupported` for a type
  the dialect lacks; `tyName` is its inverse, used in responses and reasons.
* `lit t v` decodes the JSON value of a literal of type `t`.
* `promote t u` is the implicit widening cast from `t` to `u`, if any.
* `explicitCast t u` is the explicit (and assignment) cast from `t` to `u`, if any.
* `resolveOp` resolves an operator by its canonical wire name, and `resolveFn` a
  SQL function by the name written in the query. They are separate so that no
  function name a query can spell reaches an operator.
* `render t v` is the JSON form of a non-null value.
* `env` is the statement environment every query runs in. -/
structure FrontEnd (D : Dialect) where
  ty : String → ElabM D.Ty
  tyName : D.Ty → String
  lit : (t : D.Ty) → Json → ElabM (D.Val t)
  promote : (t u : D.Ty) → Option (D.Op [t] u)
  explicitCast : (t u : D.Ty) → Option (D.Op [t] u)
  assignCast : (t u : D.Ty) → Option (D.Op [t] u) := explicitCast
  coerceLit : (t u : D.Ty) → D.Val t → Option (ElabM (D.Val u)) := fun _ _ _ => none
  canCoerceUnknown : D.Ty → D.Ty → Bool := fun _ _ => false
  castNumeric : Nat → Nat → ElabM ((args : List D.Ty) × (ret : D.Ty) × D.Op args ret) :=
    fun _ _ => throw (.unsupported "castNumeric")
  padBpchar : Nat → ElabM ((args : List D.Ty) × (ret : D.Ty) × D.Op args ret) :=
    fun _ => throw (.unsupported "padBpchar")
  cmpCommon : D.Ty → D.Ty → Option D.Ty := fun _ _ => none
  resolveOp : Resolver D
  resolveFn : Resolver D
  resolveOpaqueFn : String → List (Option D.Ty) → Option D.Ty →
    Option ((args : List D.Ty) × (ret : D.Ty) × OpaqueOp D args ret) :=
    fun _ _ _ => none
  allowOpaqueFns : Bool := false
  resolveAgg : AggResolver D
  render : (t : D.Ty) → D.Val t → Json
  env : D.Env

variable {D : Dialect} (fe : FrontEnd D)

/-- The reason for a value of type `t` where `u` is required. -/
def castError (t u : D.Ty) : ElabError :=
  .unsupported s!"implicit cast {fe.tyName t} to {fe.tyName u}"

/-- Common supertype of two types under `fe.promote`, if one exists. -/
def commonType (a b : D.Ty) : Option D.Ty :=
  if a = b then some a
  else if (fe.promote a b).isSome then some b
  else if (fe.promote b a).isSome then some a
  else none

/-- An elaborated expression together with whether it came from an untyped
string literal (`RawExpr.lit "text"`), eligible for PostgreSQL `unknown` literal
resolution via `fe.coerceLit`. An explicit cast (`::text`) clears the flag. -/
structure TypedExpr (D : Dialect) (Γ : Ctx D) where
  ty : D.Ty
  expr : Expr D Γ ty
  isUnknownLit : Bool := false

/-- Whether `e` is an untyped non-null string literal that `fe.coerceLit` can resolve to type `u`. -/
def canCoerceLit {Γ : Ctx D} (u : D.Ty) (e : TypedExpr D Γ) : Bool :=
  if !e.isUnknownLit then false
  else match e.expr with
    | .lit (some v) => (fe.coerceLit e.ty u v).isSome
    | _ => false

/-- Use an expression of some type at type `u`, inserting an implicit widening
cast from `fe.promote` when needed, or resolving an untyped literal via `fe.coerceLit`. -/
def coerce {Γ : Ctx D} (u : D.Ty) (e : TypedExpr D Γ) : ElabM (Expr D Γ u) :=
  if h : e.ty = u then pure (h ▸ e.expr)
  else match fe.promote e.ty u with
    | some op => pure (.call op (.cons e.expr .nil))
    | none =>
      if e.isUnknownLit then
        match e.expr with
        | .lit (some v) => match fe.coerceLit e.ty u v with
          | some res => return .lit (some (← res))
          | none => throw (castError fe e.ty u)
        | _ => throw (castError fe e.ty u)
      else throw (castError fe e.ty u)

/-- Explicitly cast an expression of some type to type `u` (`CAST(e AS u)`). -/
def castExpr {Γ : Ctx D} (u : D.Ty) (e : TypedExpr D Γ) : ElabM (Expr D Γ u) :=
  if h : e.ty = u then pure (h ▸ e.expr)
  else match fe.explicitCast e.ty u with
    | some op => pure (.call op (.cons e.expr .nil))
    | none => throw (.unsupported s!"cast {fe.tyName e.ty} to {fe.tyName u}")

/-- The column of a schema at a position, with its type. -/
def colAt : (s : Schema D) → Nat → Option (Σ t, Col s t)
  | [], _ => none
  | t :: _, 0 => some ⟨t, .here⟩
  | _ :: s, n + 1 => (colAt s n).map fun ⟨t, c⟩ => ⟨t, .there c⟩

/-- The variable for column `index` of the row frame `depth` row frames out.
Relation frames are not counted, since `depth` counts row frames only. -/
def varAt : (Γ : Ctx D) → Nat → Nat → Option (Σ t, Var Γ t)
  | [], _, _ => none
  | .row s :: _, 0, i => (colAt s i).map fun ⟨t, c⟩ => ⟨t, .here c⟩
  | .row _ :: Γ, d + 1, i => (varAt Γ d i).map fun ⟨t, v⟩ => ⟨t, .there v⟩
  | .rel _ :: Γ, d, i => (varAt Γ d i).map fun ⟨t, v⟩ => ⟨t, .there v⟩

/-- The relation variable `depth` relation frames out. Row frames are not counted,
since `depth` counts relation frames only. -/
def relVarAt : (Γ : Ctx D) → Nat → Option (Σ s, RelVar Γ s)
  | [], _ => none
  | .rel s :: _, 0 => some ⟨s, .here⟩
  | .rel _ :: Γ, d + 1 => (relVarAt Γ d).map fun ⟨s, v⟩ => ⟨s, .there v⟩
  | .row _ :: Γ, d => (relVarAt Γ d).map fun ⟨s, v⟩ => ⟨s, .there v⟩

/-- The type of an elaborated operand, if it has one. -/
def typeOf? {Γ : Ctx D} : Option (TypedExpr D Γ) → Option D.Ty :=
  Option.map (·.ty)

/-- Inferred type of a column or expression slot, tracking whether every non-null
expression contributing to it so far was an untyped string literal (`isUnknown = true`). -/
structure TypeHint (D : Dialect) where
  ty : D.Ty
  isUnknown : Bool := false

/-- The `TypeHint` of an elaborated operand, if it has one. -/
def typeHint? {Γ : Ctx D} : Option (TypedExpr D Γ) → Option (TypeHint D) :=
  Option.map fun e => { ty := e.ty, isUnknown := e.isUnknownLit }

/-- Combine two `TypeHint`s, preferring a concrete type `t` over an untyped string literal
when `fe.canCoerceUnknown` allows coercing the literal to `t` (matching PostgreSQL's
`unknown` literal resolution in `select_common_type`). -/
def mergeTypeHint (a b : TypeHint D)
    (override : D.Ty → D.Ty → Option D.Ty := fun _ _ => none) : Option (TypeHint D) :=
  if a.ty = b.ty then
    some { ty := a.ty, isUnknown := a.isUnknown && b.isUnknown }
  else if !a.isUnknown && b.isUnknown && fe.canCoerceUnknown b.ty a.ty then
    some a
  else if a.isUnknown && !b.isUnknown && fe.canCoerceUnknown a.ty b.ty then
    some b
  else
    (override a.ty b.ty <|> commonType fe a.ty b.ty).map fun c => { ty := c, isUnknown := false }

/-- Resolve a `TypeHint` against an optional concrete `expected` type: if the hint is an
untyped string literal and `expected` is a type it can coerce to, choose `expected`. -/
def resolveHintWithExpected (h : TypeHint D) (expected : Option D.Ty) : TypeHint D :=
  match expected with
  | some u =>
    if h.isUnknown && h.ty ≠ u && fe.canCoerceUnknown h.ty u then
      { ty := u, isUnknown := false }
    else h
  | none => h

/-- Unify a list of optional `TypeHint`s via `mergeTypeHint`, skipping `none` (untyped `NULL`).
Throws `castError` if two non-null hints are incompatible. -/
def unifyTypeHints (override : D.Ty → D.Ty → Option D.Ty := fun _ _ => none)
    (hs : List (Option (TypeHint D))) : ElabM (Option (TypeHint D)) :=
  hs.foldlM (init := none) fun acc o =>
    match acc, o with
    | acc, none => pure acc
    | none, some h => pure (some h)
    | some a, some b =>
      match mergeTypeHint fe a b override with
      | some c => pure (some c)
      | none => throw (castError fe b.ty a.ty)

/-- Two operands that must share a type (the branches of `ite` and `coalesce`, the
sides of a comparison). Typed operands are widened to `override` (when provided) or
`commonType` / `coerceLit`; an untyped-`NULL` operand takes the other's type; if both
are untyped `NULL`s, `expected` types them (else `untypedNull` is raised). Preserves
`isUnknownLit` when every typed branch is an untyped string literal and resolves
against `expected` or a concrete sibling by re-elaborating the unknown-literal side
so nested `COALESCE`/`CASE` expressions adopt the target type. `elabA` and `elabB`
are passed as functions so that the caller's recursion stays structural. -/
def sharedPair {Γ : Ctx D} (elabA elabB : Option D.Ty → ElabM (TypedExpr D Γ))
    (expected : Option D.Ty)
    (override : D.Ty → D.Ty → Option D.Ty := fun _ _ => none) :
    ElabM (Σ t, Expr D Γ t × Expr D Γ t × Bool) := do
  match ← typed? (elabA none) with
  | some a =>
    match ← typed? (elabB none) with
    | some b =>
      if h : a.ty = b.ty then
        if a.isUnknownLit && b.isUnknownLit then
          match expected with
          | some u =>
            if a.ty ≠ u && fe.canCoerceUnknown a.ty u then
              let a' ← coerce fe u (← elabA (some u))
              let b' ← coerce fe u (← elabB (some u))
              return ⟨u, a', b', false⟩
            else
              return ⟨a.ty, a.expr, h ▸ b.expr, true⟩
          | none =>
            return ⟨a.ty, a.expr, h ▸ b.expr, true⟩
        else
          return ⟨a.ty, a.expr, h ▸ b.expr, false⟩
      else if !a.isUnknownLit && b.isUnknownLit && fe.canCoerceUnknown b.ty a.ty then
        let b' ← coerce fe a.ty (← elabB (some a.ty))
        return ⟨a.ty, a.expr, b', false⟩
      else if a.isUnknownLit && !b.isUnknownLit && fe.canCoerceUnknown a.ty b.ty then
        let a' ← coerce fe b.ty (← elabA (some b.ty))
        return ⟨b.ty, a', b.expr, false⟩
      else if let some c := override a.ty b.ty then
        return ⟨c, ← coerce fe c a, ← coerce fe c b, false⟩
      else if canCoerceLit fe a.ty b then
        return ⟨a.ty, a.expr, ← coerce fe a.ty b, false⟩
      else if canCoerceLit fe b.ty a then
        return ⟨b.ty, ← coerce fe b.ty a, b.expr, false⟩
      else match commonType fe a.ty b.ty with
      | some c => return ⟨c, ← coerce fe c a, ← coerce fe c b, false⟩
      | none => throw (castError fe b.ty a.ty)
    | none =>
      if a.isUnknownLit then
        match expected with
        | some u =>
          if a.ty ≠ u && fe.canCoerceUnknown a.ty u then
            let a' ← coerce fe u (← elabA (some u))
            let b' ← coerce fe u (← elabB (some u))
            return ⟨u, a', b', false⟩
          else
            let b' ← coerce fe a.ty (← elabB (some a.ty))
            return ⟨a.ty, a.expr, b', true⟩
        | none =>
          let b' ← coerce fe a.ty (← elabB (some a.ty))
          return ⟨a.ty, a.expr, b', true⟩
      else
        let b ← coerce fe a.ty (← elabB (some a.ty))
        pure ⟨a.ty, a.expr, b, false⟩
  | none =>
    match ← typed? (elabB none) with
    | some b =>
      if b.isUnknownLit then
        match expected with
        | some u =>
          if b.ty ≠ u && fe.canCoerceUnknown b.ty u then
            let a' ← coerce fe u (← elabA (some u))
            let b' ← coerce fe u (← elabB (some u))
            return ⟨u, a', b', false⟩
          else
            let a' ← coerce fe b.ty (← elabA (some b.ty))
            return ⟨b.ty, a', b.expr, true⟩
        | none =>
          let a' ← coerce fe b.ty (← elabA (some b.ty))
          return ⟨b.ty, a', b.expr, true⟩
      else
        let a ← coerce fe b.ty (← elabA (some b.ty))
        pure ⟨b.ty, a, b.expr, false⟩
    | none =>
      match expected with
      | some t =>
        let a ← coerce fe t (← elabA (some t))
        let b ← coerce fe t (← elabB (some t))
        pure ⟨t, a, b, false⟩
      | none => throw .untypedNull

/-- The expression a connective builds. -/
def Connective.build {Γ : Ctx D} : Connective → Expr D Γ D.boolTy → Expr D Γ D.boolTy →
    Expr D Γ D.boolTy
  | .and => .and
  | .or => .or

/-- The expression a comparison builds. -/
def Comparison.build {Γ : Ctx D} {t : D.Ty} : Comparison → Expr D Γ t → Expr D Γ t →
    Expr D Γ D.boolTy
  | .eq => .eq
  | .notDistinct => .notDistinct

/-- A comparison of two operands at their comparison common type (`fe.cmpCommon`
when defined, else `commonType` / `coerceLit`); if both are untyped `NULL`s, at
`D.boolTy`, since neither comparison inspects the type of a `NULL`. -/
def cmpPair {Γ : Ctx D} (c : Comparison) (a b : Option D.Ty → ElabM (TypedExpr D Γ)) :
    ElabM (Expr D Γ D.boolTy) := do
  let ⟨_, va, vb, _⟩ ← sharedPair fe a b (some D.boolTy) fe.cmpCommon
  pure (c.build va vb)

/-- An operand at type `u`: widened if it has a type (re-elaborated when it is an
untyped string-literal expression coercible to `u`), else elaborated at `u`. -/
def atType {Γ : Ctx D} (u : D.Ty) (e : Option D.Ty → ElabM (TypedExpr D Γ)) :
    ElabM (Expr D Γ u) := do
  match ← typed? (e none) with
  | some v =>
    if v.isUnknownLit && v.ty ≠ u && fe.canCoerceUnknown v.ty u then
      coerce fe u (← e (some u))
    else
      coerce fe u v
  | none => coerce fe u (← e (some u))

/-- The common type of some operands under `mergeTypeHint` (preserving `isUnknownLit`), or
`none` if two of them have none; `D.boolTy` if every operand is an untyped `NULL`. -/
def commonTypeOf {Γ : Ctx D} (es : List (Option D.Ty → ElabM (TypedExpr D Γ))) :
    ElabM (Option D.Ty) := do
  let hs ← es.filterMapM fun e => return typeHint? (← typed? (e none))
  match hs with
  | [] => pure (some D.boolTy)
  | h :: rest => pure ((rest.foldlM (mergeTypeHint fe) h).map (·.ty))

/-- `x IN (a, b, …)` as Kleene `or` over `x = a`, `x = b`, … (`SPEC.md` §4.2;
PostgreSQL manual §9.25.1, "a shorthand notation for `x = a OR x = b OR …`").
`items` pairs each element's elaborator with whether it reads the current row.

Typing follows PostgreSQL's `transformAExprIn` (`parse_expr.c`): when at least two
items read no column of the current row, those items and `x` are brought to their
common type (`select_common_type`: here `commonType`, which picks the widest type
of `int4 < int < real`) and each is compared with `x` there; the other items are
compared with `x` one by one, each pair at its own common type (`make_op`, here
`cmpPair`). If those items have no common type, every item is compared one by one.
The comparisons are combined left to right, the common-type group first, which by
the commutativity of Kleene `or` (§6.3) does not change the result. An empty list
is a `fail`: SQL's grammar requires at least one item. -/
def inList {Γ : Ctx D} (x : Option D.Ty → ElabM (TypedExpr D Γ))
    (items : List (Bool × (Option D.Ty → ElabM (TypedExpr D Γ)))) :
    ElabM (Expr D Γ D.boolTy) := do
  let consts := items.filterMap fun (reads, e) => if reads then none else some e
  let vars := items.filterMap fun (reads, e) => if reads then some e else none
  let pairwise (es : List (Option D.Ty → ElabM (TypedExpr D Γ))) :=
    es.mapM fun e => cmpPair fe .eq x e
  let grouped : Option D.Ty ← if consts.length > 1 then commonTypeOf fe (x :: consts) else pure none
  let comps ← match grouped with
    | some c => do
      let x' ← atType fe c x
      if items.length > 1 && !x'.deterministic then
        throw (.unsupported "non-deterministic IN operand")
      let cs ← consts.mapM fun e => do pure (Expr.eq x' (← atType fe c e))
      pure (cs ++ (← pairwise vars))
    | none => do
      let cs ← pairwise (items.map (·.2))
      if items.length > 1 then
        if let some (.eq x' _) := cs.head? then
          if !x'.deterministic then
            throw (.unsupported "non-deterministic IN operand")
      pure cs
  match comps with
  | [] => throw (.fail "IN with an empty list")
  | c :: cs => pure (cs.foldl .or c)

/-- Expressions of known types as an `Exprs` with their list of types. -/
def toExprs {Γ : Ctx D} : List (TypedExpr D Γ) → (Σ ts, Exprs D Γ ts)
  | [] => ⟨[], .nil⟩
  | e :: es => let ⟨_, es⟩ := toExprs es; ⟨_, .cons e.expr es⟩

/-- Combine the inferred types of column `i` across `rows` via `mergeTypeHint`,
preserving `isUnknownLit` so untyped string literals coerce to `bpchar`/temporal types. -/
def commonColType {Γ : Ctx D} (rows : List (List (Option (TypedExpr D Γ)))) (i : Nat) :
    ElabM (Option (TypeHint D)) :=
  rows.foldlM (init := none) fun acc r =>
    match acc, typeHint? r[i]?.join with
    | acc, none => pure acc
    | none, some h => pure (some h)
    | some a, some b =>
      match mergeTypeHint fe a b with
      | some c => pure (some c)
      | none => throw (castError fe b.ty a.ty)

/-- The type of each column of `values`: the common supertype of the column's
typed cells (resolving all-unknown columns against `expected[i]` when applicable),
falling back to `expected[i]` when every cell in the column is an untyped `NULL`. -/
def valuesSchema {Γ : Ctx D} (expected : List (Option D.Ty))
    (rows : List (List (Option (TypedExpr D Γ)))) (arity : Nat) : ElabM (Schema D) :=
  (List.range arity).mapM fun i => do
    match ← commonColType fe rows i, expected[i]?.join with
    | some h, exp => pure (resolveHintWithExpected fe h exp).ty
    | none, some t => pure t
    | none, none => throw .untypedNull

/-- The common schema of two set-operation sides, column by column via
`commonType`. -/
def commonSchema (sl sr : Schema D) : ElabM (Schema D) := do
  unless sl.length = sr.length do
    throw (.fail s!"set operation sides have {sl.length} and {sr.length} columns")
  go sl sr
where
  go : (sl sr : Schema D) → ElabM (Schema D)
    | [], [] => pure []
    | t :: sl, u :: sr =>
      match commonType fe t u with
      | some c => return c :: (← go sl sr)
      | none => throw (castError fe u t)
    | sl, sr => throw (.fail s!"set operation sides have {sl.length} and {sr.length} columns")

/-- Merge two per-column optional `TypeHint` lists via `mergeTypeHint`, keeping whichever side
is known when the other is an untyped `NULL`. -/
def mergeExpected (tl tr : List (Option (TypeHint D))) : ElabM (List (Option (TypeHint D))) := do
  unless tl.length = tr.length do
    throw (.fail s!"set operation sides have {tl.length} and {tr.length} columns")
  go tl tr
where
  go : List (Option (TypeHint D)) → List (Option (TypeHint D)) → ElabM (List (Option (TypeHint D)))
    | [], [] => pure []
    | none :: tl, u :: tr => return u :: (← go tl tr)
    | t :: tl, none :: tr => return t :: (← go tl tr)
    | some t :: tl, some u :: tr =>
      match mergeTypeHint fe t u with
      | some c => return some c :: (← go tl tr)
      | none => throw (castError fe u.ty t.ty)
    | tl, tr => throw (.fail s!"set operation sides have {tl.length} and {tr.length} columns")

/-- Projection expressions widening each column of `fromS` to the corresponding
column of `toS`. -/
def widenCols {Γ : Ctx D} {s : Schema D} :
    (fromS toS : Schema D) → (∀ {t}, Col fromS t → Col s t) → ElabM (Exprs D (.row s :: Γ) toS)
  | [], [], _ => pure .nil
  | t :: fs, u :: ts, lift => do
    let e ← coerce fe u { ty := t, expr := .var (.here (lift .here)) }
    let rest ← widenCols fs ts (fun c => lift (.there c))
    pure (.cons e rest)
  | _, _, _ => throw (.fail "schema length mismatch")

/-- Widen a plan of schema `s` to `toS`, wrapping it in `Plan.project` only when
the schemas differ. -/
def widenPlan {Γ : Ctx D} {s : Schema D} (toS : Schema D) (p : Plan D Γ s) :
    ElabM (Plan D Γ toS) :=
  if h : s = toS then pure (h ▸ p)
  else return .project p (← widenCols fe s toS id)

/-- The columns of `s` at the given positions. -/
def colsAt (s : Schema D) : List Nat → ElabM (Σ out, Cols s out)
  | [] => pure ⟨[], .nil⟩
  | i :: is => match colAt s i with
    | some ⟨_, c⟩ => do
      let ⟨_, cs⟩ ← colsAt s is
      pure ⟨_, .cons c cs⟩
    | none => throw (.fail s!"output column {i} is out of range")

/-- Elaborate a single sort key against schema `s`. -/
def elabSortKey (s : Schema D) (k : RawSortKey) : ElabM (SortKey s) :=
  match colAt s k.col with
  | some ⟨ty, col⟩ => pure { ty, col, desc := k.desc, nullsFirst := k.nullsFirst }
  | none => throw (.fail s!"sort column {k.col} is out of range")

/-- Elaborate one aggregate call against input schema `s`. -/
def elabAggCall (s : Schema D) (c : RawAggCall) : ElabM (Σ r, AggCall D s r) := do
  let ⟨args, argCols⟩ ← colsAt s c.args
  let ⟨ret, op⟩ ← fe.resolveAgg c.op args
  let filter : Option (Col s D.boolTy) ← match c.filter with
    | none => pure none
    | some fi => match colAt s fi with
      | some ⟨t, col⟩ =>
        if h : t = D.boolTy then pure (some (h ▸ col))
        else throw (castError fe t D.boolTy)
      | none => throw (.fail s!"filter column {fi} is out of range")
  let order ← c.order.mapM (elabSortKey s)
  pure ⟨ret, { args, op, argCols, distinct := c.distinct, filter, order }⟩

/-- Elaborate a list of aggregate calls against input schema `s`. -/
def elabAggCalls (s : Schema D) : List RawAggCall → ElabM (Σ as, AggCalls D s as)
  | [] => pure ⟨[], .nil⟩
  | c :: cs => do
    let ⟨_, ec⟩ ← elabAggCall fe s c
    let ⟨_, ecs⟩ ← elabAggCalls s cs
    pure ⟨_, .cons ec ecs⟩

/-- Elaborate one window function against input schema `s`. -/
def elabWinFn (s : Schema D) : RawWinFn → ElabM (Σ ret, WinFn D s ret)
  | .rowNumber => pure ⟨D.rankTy, .rowNumber⟩
  | .rank => pure ⟨D.rankTy, .rank⟩
  | .denseRank => pure ⟨D.rankTy, .denseRank⟩
  | .agg opName argIndices fltIdx => do
    let ⟨args, argCols⟩ ← colsAt s argIndices
    let ⟨ret, op⟩ ← fe.resolveAgg opName args
    let flt : Option (Col s D.boolTy) ← match fltIdx with
      | none => pure none
      | some fi => match colAt s fi with
        | some ⟨t, col⟩ =>
          if h : t = D.boolTy then pure (some (h ▸ col))
          else throw (castError fe t D.boolTy)
        | none => throw (.fail s!"filter column {fi} is out of range")
    pure ⟨ret, .agg op argCols flt⟩

/-- Elaborate one window call against input schema `s`. -/
def elabWinCall (s : Schema D) (c : RawWinCall) : ElabM (Σ ret, WinCall D s ret) := do
  let ⟨ret, fn⟩ ← elabWinFn fe s c.fn
  let ⟨partSchema, partitionBy⟩ ← colsAt s c.partitionBy
  let orderBy ← c.orderBy.mapM (elabSortKey s)
  pure ⟨ret, { fn, partSchema, partitionBy, orderBy, frame := c.frame }⟩

/-- Elaborate a list of window calls against input schema `s`. -/
def elabWinCalls (s : Schema D) : List RawWinCall → ElabM (Σ ws, WinCalls D s ws)
  | [] => pure ⟨[], .nil⟩
  | c :: cs => do
    let ⟨_, ec⟩ ← elabWinCall fe s c
    let ⟨_, ecs⟩ ← elabWinCalls s cs
    pure ⟨_, .cons ec ecs⟩

/-- Expected input-column types inferred from an `aggregate` node's filter columns,
group keys, and `COUNT`/`MIN`/`MAX` arguments, used only to type bare `NULL`s in
the pre-aggregation input plan. -/
def aggInputExpected (group : Option (List Nat)) (calls : List RawAggCall)
    (expected : List (Option D.Ty)) : List (Option D.Ty) :=
  let gCols := group.getD []
  let allCols : List Nat := gCols ++ calls.flatMap fun c =>
    c.args ++ c.filter.toList ++ c.order.map (·.col)
  match allCols.foldl max 0, allCols.isEmpty with
  | _, true => []
  | maxCol, false =>
    (List.range (maxCol + 1)).map fun idx =>
      if calls.any fun c => c.filter == some idx then some D.boolTy
      else
        let fromGroup := (gCols.zipIdx.findSome? fun (g, k) =>
          if g == idx then expected[k]?.join else none)
        match fromGroup with
        | some t => some t
        | none =>
          let fromMinMax := (calls.zipIdx.findSome? fun (c, j) =>
            if (c.op == "min" || c.op == "max") && c.args == [idx] then
              expected[gCols.length + j]?.join
            else none)
          match fromMinMax with
          | some t => some t
          | none =>
            if !gCols.contains idx &&
               !(calls.any fun c => (c.op == "min" || c.op == "max") && c.args.contains idx) &&
               calls.any fun c => c.op == "count" && c.args == [idx] then
              some D.boolTy
            else none

variable (tables : String → Option (Schema D))

mutual

/-- Elaborate an expression in context `Γ`, inferring its type, given the tables'
schemas (for its subqueries). `expected` is the type the context requires, if it
is known; it types a bare `NULL` and is passed to the branches of `ite` and
`coalesce` when both are untyped `NULL`s, and to the column of a scalar subquery,
but the result is not checked against it. -/
def elabExpr (Γ : Ctx D) : RawExpr → Option D.Ty → ElabM (TypedExpr D Γ)
  | .col d i, _ => match varAt Γ d i with
    | some ⟨t, v⟩ => pure { ty := t, expr := .var v }
    | none => throw (.fail s!"column {d}.{i} is out of range")
  | .lit ty v, expected => do
    let t ← fe.ty ty
    let val ← fe.lit t v
    let isUnk := ty == "text"
    if isUnk then
      if let some u := expected then
        if t ≠ u then
          if let some res := fe.coerceLit t u val then
            return { ty := u, expr := .lit (some (← res)), isUnknownLit := false }
    return { ty := t, expr := .lit (some val), isUnknownLit := isUnk }
  | .null, some t => pure { ty := t, expr := .lit none }
  | .null, none => throw .untypedNull
  | .op name args, _ => do
    let es ← elabArgs Γ args
    let argTys : List (Option D.Ty) :=
      match name, es with
      | "lt", [some a, some b] | "le", [some a, some b]
      | "gt", [some a, some b] | "ge", [some a, some b]
      | "ne", [some a, some b] =>
        if a.ty ≠ b.ty && ((b.isUnknownLit && fe.canCoerceUnknown b.ty a.ty) || canCoerceLit fe a.ty b) then
          [some a.ty, some a.ty]
        else if a.ty ≠ b.ty && ((a.isUnknownLit && fe.canCoerceUnknown a.ty b.ty) || canCoerceLit fe b.ty a) then
          [some b.ty, some b.ty]
        else es.map typeOf?
      | _, _ => es.map typeOf?
    let ⟨ts, ret, op⟩ ← fe.resolveOp name argTys
    return { ty := ret, expr := .call op (← fitArgs Γ args ts es) }
  | .call fn args, expected => do
    let es ← elabArgs Γ args
    let argTys := es.map typeOf?
    match fe.resolveFn fn argTys with
    | .ok ⟨ts, ret, op⟩ =>
      return { ty := ret, expr := .call op (← fitArgs Γ args ts es) }
    | .error (.unsupported reason) =>
      if fe.allowOpaqueFns then
        match fe.resolveOpaqueFn fn argTys expected with
        | some ⟨ts, ret, op⟩ =>
          return { ty := ret, expr := .opaqueOp op (← fitArgs Γ args ts es) }
        | none => throw (.unsupported reason)
      else throw (.unsupported reason)
    | .error e => throw e
  | .cast inner tyName, _ => do
    let target ← fe.ty tyName
    match ← typed? (elabExpr Γ inner none) with
    | some e =>
      if e.isUnknownLit && e.ty ≠ target && (fe.explicitCast e.ty target).isNone &&
          fe.canCoerceUnknown e.ty target then
        return { ty := target, expr := ← castExpr fe target (← elabExpr Γ inner (some target)) }
      else
        return { ty := target, expr := ← castExpr fe target e }
    | none => return { ty := target, expr := ← castExpr fe target (← elabExpr Γ inner (some target)) }
  | .castNumeric inner p s, _ => do
    let ⟨ts, ret, op⟩ ← fe.castNumeric p s
    match ts, op with
    | [t], op =>
      let e ← atType fe t (elabExpr Γ inner ·)
      return { ty := ret, expr := .call op (.cons e .nil) }
    | ts, _ => throw (.fail s!"expected 1 argument for castNumeric, got {ts.length}")
  | .padBpchar inner len, _ => do
    let ⟨ts, ret, op⟩ ← fe.padBpchar len
    match ts, op with
    | [t], op =>
      let e ← atType fe t (elabExpr Γ inner ·)
      return { ty := ret, expr := .call op (.cons e .nil) }
    | ts, _ => throw (.fail s!"expected 1 argument for padBpchar, got {ts.length}")
  | .conn c a b, _ => do
    let a ← coerce fe D.boolTy (← elabExpr Γ a (some D.boolTy))
    let b ← coerce fe D.boolTy (← elabExpr Γ b (some D.boolTy))
    pure { ty := D.boolTy, expr := c.build a b }
  | .cmp c a b, _ => do
    pure { ty := D.boolTy, expr := ← cmpPair fe c (elabExpr Γ a ·) (elabExpr Γ b ·) }
  | .inList x items, _ => do
    pure { ty := D.boolTy, expr := ← inList fe (elabExpr Γ x ·) (inItems Γ items) }
  | .not a, _ => do
    pure { ty := D.boolTy, expr := .not (← coerce fe D.boolTy (← elabExpr Γ a (some D.boolTy))) }
  | .ite c a b, expected => do
    let c ← coerce fe D.boolTy (← elabExpr Γ c (some D.boolTy))
    let ⟨t, a, b, isUnk⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected
    pure { ty := t, expr := .ite c a b, isUnknownLit := isUnk }
  | .coalesce a b, expected => do
    let ⟨t, a, b, isUnk⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected
    pure { ty := t, expr := .coalesce a b, isUnknownLit := isUnk }
  | .isNull a, _ => do
    let a ← match ← typed? (elabExpr Γ a none) with
      | some v => pure v
      | none => elabExpr Γ a (some D.boolTy)
    pure { ty := D.boolTy, expr := .isNull a.expr }
  | .nullIf a b, expected => do
    -- PostgreSQL `transformAExprNullIf`: if the first argument already has a
    -- concrete (non-`unknown`) type, `NULLIF(a, b)` returns `a`'s type while
    -- comparing `a = b` at their common comparison type. Only when `a` is
    -- untyped `NULL` or an `unknown` string literal does `a` adopt `b`'s type
    -- (so `NULLIF('02', 3)` returns `int4` `2`).
    -- Desugaring `NULLIF(a, b)` to `ite (a = b) NULL a` evaluates `a` twice
    -- when `a ≠ b`, so `a` must be deterministic (for deterministic `a`, `evalE`
    -- is a singleton `{r}`, so any error/divergence already occurs in `a = b`).
    let ea ← typed? (elabExpr Γ a none)
    match ea with
    | some va =>
      if !va.expr.deterministic then
        throw (.unsupported "non-deterministic NULLIF operand")
      if !va.isUnknownLit then
        let eqExpr ← cmpPair fe .eq (elabExpr Γ a ·) (elabExpr Γ b ·)
        pure { ty := va.ty, expr := .ite eqExpr (.lit none) va.expr }
      else
        let ⟨t, va', vb', isUnk⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected fe.cmpCommon
        if !va'.deterministic then
          throw (.unsupported "non-deterministic NULLIF operand")
        pure { ty := t, expr := .ite (.eq va' vb') (.lit none) va', isUnknownLit := isUnk }
    | none =>
      let ⟨t, va', vb', isUnk⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected fe.cmpCommon
      if !va'.deterministic then
        throw (.unsupported "non-deterministic NULLIF operand")
      pure { ty := t, expr := .ite (.eq va' vb') (.lit none) va', isUnknownLit := isUnk }
  | .simpleCase op whens els, expected => do
    let opRes ← typed? (elabExpr Γ op none)
    let whenConds ← elabWhenConds Γ whens
    let cmpHint ← unifyTypeHints fe fe.cmpCommon (typeHint? opRes :: whenConds.map typeHint?)
    let cmpTy := (cmpHint.map (·.ty)).getD D.boolTy
    let op' ← match opRes with
      | some v =>
        if v.isUnknownLit && v.ty ≠ cmpTy && fe.canCoerceUnknown v.ty cmpTy then
          coerce fe cmpTy (← elabExpr Γ op (some cmpTy))
        else
          coerce fe cmpTy v
      | none => coerce fe cmpTy (← elabExpr Γ op (some cmpTy))
    if whens.length > 1 && !op'.deterministic then
      throw (.unsupported "non-deterministic simple CASE operand")
    if whens.isEmpty && (!op'.errorFree || !op'.terminates) then
      throw (.unsupported "fallible or diverging simple CASE operand with no WHEN clauses")
    let ws' ← fitWhenConds Γ cmpTy whens whenConds
    let whenResults ← elabWhenResults Γ whens
    let elsRes ← typed? (elabExpr Γ els none)
    let resHint ← unifyTypeHints fe (fun _ _ => none) (whenResults.map typeHint? ++ [typeHint? elsRes])
    let (resTy, resUnk) ← match resHint with
      | some h =>
        let h' := resolveHintWithExpected fe h expected
        pure (h'.ty, h'.isUnknown)
      | none => match expected with
        | some u => pure (u, false)
        | none => throw .untypedNull
    let ts' ← fitWhenResults Γ resTy whens whenResults
    let els' ← match elsRes with
      | some v =>
        if v.isUnknownLit && v.ty ≠ resTy && fe.canCoerceUnknown v.ty resTy then
          coerce fe resTy (← elabExpr Γ els (some resTy))
        else
          coerce fe resTy v
      | none => coerce fe resTy (← elabExpr Γ els (some resTy))
    let expr := (ws'.zip ts').foldr (fun (w, t) acc => .ite (.eq op' w) t acc) els'
    pure { ty := resTy, expr, isUnknownLit := resUnk }
  | .scalar mode q, expected => do
    let ⟨s, p⟩ ← elabPlan Γ [expected] q
    match s, p with
    | [t], p => pure { ty := t, expr := .scalar mode p }
    | s, _ => throw (.fail s!"a scalar subquery returns {s.length} columns")
  | .quant k q pred, _ => do
    let ⟨s, p⟩ ← elabPlan Γ [] q
    let e ← coerce fe D.boolTy (← elabExpr (.row s :: Γ) pred (some D.boolTy))
    pure { ty := D.boolTy, expr := .quant k p e }

/-- Elaborate the arguments of an operator or a function. An untyped-`NULL`
argument stays `none` until overload resolution gives it a type. -/
def elabArgs (Γ : Ctx D) : List RawExpr → ElabM (List (Option (TypedExpr D Γ)))
  | [] => pure []
  | e :: es => do
    let x ← typed? (elabExpr Γ e none)
    return x :: (← elabArgs Γ es)

/-- Elaborate the `WHEN` condition expressions of a `simpleCase`. -/
def elabWhenConds (Γ : Ctx D) : List (RawExpr × RawExpr) → ElabM (List (Option (TypedExpr D Γ)))
  | [] => pure []
  | (w, _) :: rest => return (← typed? (elabExpr Γ w none)) :: (← elabWhenConds Γ rest)

/-- Elaborate the `THEN` result expressions of a `simpleCase`. -/
def elabWhenResults (Γ : Ctx D) : List (RawExpr × RawExpr) → ElabM (List (Option (TypedExpr D Γ)))
  | [] => pure []
  | (_, t) :: rest => return (← typed? (elabExpr Γ t none)) :: (← elabWhenResults Γ rest)

/-- Fit the `WHEN` condition expressions of a `simpleCase` to the unified comparison type `u`. -/
def fitWhenConds (Γ : Ctx D) (u : D.Ty) : List (RawExpr × RawExpr) →
    List (Option (TypedExpr D Γ)) → ElabM (List (Expr D Γ u))
  | [], [] => pure []
  | (w, _) :: rest, none :: es =>
    return (← coerce fe u (← elabExpr Γ w (some u))) :: (← fitWhenConds Γ u rest es)
  | (w, _) :: rest, some e :: es =>
    if e.isUnknownLit && e.ty ≠ u && fe.canCoerceUnknown e.ty u then
      return (← coerce fe u (← elabExpr Γ w (some u))) :: (← fitWhenConds Γ u rest es)
    else
      return (← coerce fe u e) :: (← fitWhenConds Γ u rest es)
  | _, _ => throw (.fail "simpleCase condition count mismatch")

/-- Fit the `THEN` result expressions of a `simpleCase` to the unified result type `u`. -/
def fitWhenResults (Γ : Ctx D) (u : D.Ty) : List (RawExpr × RawExpr) →
    List (Option (TypedExpr D Γ)) → ElabM (List (Expr D Γ u))
  | [], [] => pure []
  | (_, t) :: rest, none :: es =>
    return (← coerce fe u (← elabExpr Γ t (some u))) :: (← fitWhenResults Γ u rest es)
  | (_, t) :: rest, some e :: es =>
    if e.isUnknownLit && e.ty ≠ u && fe.canCoerceUnknown e.ty u then
      return (← coerce fe u (← elabExpr Γ t (some u))) :: (← fitWhenResults Γ u rest es)
    else
      return (← coerce fe u e) :: (← fitWhenResults Γ u rest es)
  | _, _ => throw (.fail "simpleCase result count mismatch")

/-- The items of `IN (list)` for `inList`: each item's elaborator, and whether it
reads the current row. -/
def inItems (Γ : Ctx D) : List RawExpr → List (Bool × (Option D.Ty → ElabM (TypedExpr D Γ)))
  | [] => []
  | e :: es => (e.readsFrame 0, (elabExpr Γ e ·)) :: inItems Γ es

/-- Fit the arguments of an operator or a function to its resolved parameter
types, elaborating any untyped-`NULL` or coercible unknown-literal argument at its
resolved type. -/
def fitArgs (Γ : Ctx D) : List RawExpr → (ts : List D.Ty) →
    List (Option (TypedExpr D Γ)) → ElabM (Exprs D Γ ts)
  | [], [], [] => pure .nil
  | raw :: raws, t :: ts, none :: es => do
    let e ← coerce fe t (← elabExpr Γ raw (some t))
    return .cons e (← fitArgs Γ raws ts es)
  | raw :: raws, t :: ts, some e :: es =>
    if e.isUnknownLit && e.ty ≠ t && fe.canCoerceUnknown e.ty t then do
      let e' ← coerce fe t (← elabExpr Γ raw (some t))
      return .cons e' (← fitArgs Γ raws ts es)
    else
      return .cons (← coerce fe t e) (← fitArgs Γ raws ts es)
  | _, ts, es => throw (.fail s!"expected {ts.length} expressions, got {es.length}")

/-- Elaborate the arguments of each row of a `values` plan of arity `arity`. -/
def elabRowArgs (Γ : Ctx D) (arity : Nat) :
    List (List RawExpr) → ElabM (List (List (Option (TypedExpr D Γ))))
  | [] => pure []
  | r :: rs => do
    unless r.length = arity do
      throw (.fail s!"a row of {r.length} values in VALUES of arity {arity}")
    let x ← elabArgs Γ r
    return x :: (← elabRowArgs Γ arity rs)

/-- The rows of a `values` plan, each fitted to the schema `s`. -/
def toRows (Γ : Ctx D) (s : Schema D) : List (List RawExpr) →
    List (List (Option (TypedExpr D Γ))) → ElabM (Rows D Γ s)
  | [], [] => pure .nil
  | raw :: raws, r :: rs => return .cons (← fitArgs Γ raw s r) (← toRows Γ s raws rs)
  | _, _ => throw (.fail "row count mismatch in VALUES")

/-- Elaborate projection expressions, the one at position `i` first, with the
expected types of `elabPlan`. -/
def elabProjection (Γ : Ctx D) (expected : List (Option D.Ty)) (i : Nat) :
    List RawExpr → ElabM (List (TypedExpr D Γ))
  | [] => pure []
  | e :: es => do
    let x ← elabExpr Γ e expected[i]?.join
    return x :: (← elabProjection Γ expected (i + 1) es)

/-- Infer each projection expression's `TypeHint`, returning `none` for untyped `NULL`s. -/
def elabProjTypes (Γ : Ctx D) (expected : List (Option D.Ty)) (i : Nat) :
    List RawExpr → ElabM (List (Option (TypeHint D)))
  | [] => pure []
  | e :: es => do
    let x ← typed? (elabExpr Γ e expected[i]?.join)
    return typeHint? x :: (← elabProjTypes Γ expected (i + 1) es)

/-- Convert a wire dependent join kind to Core's `DepKind`. -/
def RawDepKind.toDepKind : RawDepKind → DepKind
  | .inner => .inner
  | .left => .left

/-- Infer known output column `TypeHint`s for a plan that may contain untyped `NULL`s or
untyped string literals in some columns (for example complementary `NULL` columns across
`GROUPING SETS` or `UNION ALL` branches, or `bpchar` paired with string literals). -/
def elabPlanTypes (Γ : Ctx D) (expected : List (Option D.Ty)) :
    RawPlan → ElabM (List (Option (TypeHint D)))
  | .scan name => match tables name with
    | some s => pure (s.map fun t => some { ty := t, isUnknown := false })
    | none => throw (.fail s!"unknown table {name}")
  | .values arity rawRows => do
    let rows ← elabRowArgs Γ arity rawRows
    (List.range arity).mapM fun i => do
      match ← commonColType fe rows i, expected[i]?.join with
      | some h, exp => pure (some (resolveHintWithExpected fe h exp))
      | none, exp => pure (exp.map fun t => { ty := t, isUnknown := false })
  | .filter input _ | .distinct input | .limit input _ _ _ =>
    elabPlanTypes Γ expected input
  | .project input exprs => do
    let ⟨s, _⟩ ← elabPlan Γ [] input
    elabProjTypes (.row s :: Γ) expected 0 exprs
  | .join kind left right _ => do
    let ⟨a, _⟩ ← elabPlan Γ expected left
    let ⟨b, _⟩ ← elabPlan Γ (expected.drop a.length) right
    pure ((kind.out D a b).map fun t => some { ty := t, isUnknown := false })
  | .depJoin kind left right _ => do
    let ⟨a, _⟩ ← elabPlan Γ expected left
    let ⟨b, _⟩ ← elabPlan (.row a :: Γ) (expected.drop a.length) right
    pure ((kind.toDepKind.toJoin.out D a b).map fun t => some { ty := t, isUnknown := false })
  | .setOp _ _ left right => do
    let tl ← elabPlanTypes Γ expected left
    let tr ← elabPlanTypes Γ expected right
    mergeExpected fe tl tr
  | .aggregate input group calls => do
    let inExpected := aggInputExpected (D := D) group calls expected
    let ⟨s, _⟩ ← elabPlan Γ inExpected input
    let ⟨as, _⟩ ← elabAggCalls fe s calls
    match group with
    | none => pure (as.map fun t => some { ty := t, isUnknown := false })
    | some gs =>
      let ⟨ks, _⟩ ← colsAt s gs
      pure ((ks ++ as).map fun t => some { ty := t, isUnknown := false })
  | .window input calls => do
    let ⟨s, _⟩ ← elabPlan Γ expected input
    let ⟨ws, _⟩ ← elabWinCalls fe s calls
    pure ((s ++ ws).map fun t => some { ty := t, isUnknown := false })
  | .letRel bound body => do
    let ⟨a, _⟩ ← elabPlan Γ [] bound
    elabPlanTypes (.rel a :: Γ) expected body
  | .letRec _ base _ body => do
    let ⟨a, _⟩ ← elabPlan Γ [] base
    elabPlanTypes (.rel a :: Γ) expected body
  | .relRef depth => match relVarAt Γ depth with
    | some ⟨s, _⟩ => pure (s.map fun t => some { ty := t, isUnknown := false })
    | none => throw (.fail s!"relation {depth} is out of range")

/-- Elaborate a plan in context `Γ`, given the tables' schemas. `expected` holds an
expected type for some output columns, by position; it types bare `NULL`s in
`values` and `project`, and passes through operators that keep the schema. -/
def elabPlan (Γ : Ctx D) (expected : List (Option D.Ty)) (p : RawPlan)
    (inferSetOp : Bool := true) : ElabM (Σ s, Plan D Γ s) :=
  match p with
  | .scan name => match tables name with
    | some s => pure ⟨s, .scan ⟨name, s⟩⟩
    | none => throw (.fail s!"unknown table {name}")
  | .values arity rawRows => do
    let rows ← elabRowArgs Γ arity rawRows
    let s ← valuesSchema fe expected rows arity
    return ⟨s, .values (← toRows Γ s rawRows rows)⟩
  | .filter input pred => do
    let ⟨s, p⟩ ← elabPlan Γ expected input
    let e ← coerce fe D.boolTy (← elabExpr (.row s :: Γ) pred (some D.boolTy))
    return ⟨s, .filter p e⟩
  | .project input exprs => do
    let ⟨s, p⟩ ← elabPlan Γ [] input
    let ⟨_, es⟩ := toExprs (← elabProjection (.row s :: Γ) expected 0 exprs)
    return ⟨_, .project p es⟩
  | .distinct input => do
    let ⟨s, p⟩ ← elabPlan Γ expected input
    return ⟨s, .distinct p⟩
  | .join kind left right on => do
    let ⟨a, l⟩ ← elabPlan Γ expected left
    let ⟨b, r⟩ ← elabPlan Γ (expected.drop a.length) right
    let c ← coerce fe D.boolTy (← elabExpr (.row (a ++ b) :: Γ) on (some D.boolTy))
    return ⟨_, .join kind l r c⟩
  | .depJoin kind left right on => do
    let ⟨a, l⟩ ← elabPlan Γ expected left
    let ⟨b, r⟩ ← elabPlan (.row a :: Γ) (expected.drop a.length) right
    let c ← coerce fe D.boolTy (← elabExpr (.row (a ++ b) :: Γ) on (some D.boolTy))
    return ⟨_, .depJoin kind.toDepKind l r c⟩
  | .setOp op all left right => do
    -- Infer known column types once at the outermost `setOp` (avoiding exponential
    -- retry recursion on nested `UNION ALL` chains with complementary `NULL` columns,
    -- e.g. `GROUPING SETS`), then elaborate every branch with the merged expected schema.
    let merged ← if inferSetOp then
      let hints ← mergeExpected fe (← elabPlanTypes Γ expected left) (← elabPlanTypes Γ expected right)
      pure (hints.map (Option.map (·.ty)))
    else
      pure expected
    let ⟨sl, l⟩ ← elabPlan Γ merged left false
    let ⟨sr, r⟩ ← elabPlan Γ merged right false
    let c ← commonSchema fe sl sr
    return ⟨c, .setOp op all (← widenPlan fe c l) (← widenPlan fe c r)⟩
  | .limit input order fetch offset => do
    let ⟨s, p⟩ ← elabPlan Γ expected input
    let keys ← order.mapM (elabSortKey s)
    return ⟨s, .limit p keys fetch offset⟩
  | .aggregate input group calls => do
    let inExpected := aggInputExpected (D := D) group calls expected
    let ⟨s, p⟩ ← elabPlan Γ inExpected input
    let ⟨as, aggs⟩ ← elabAggCalls fe s calls
    match group with
    | none => pure ⟨[] ++ as, .aggregate p .scalar aggs⟩
    | some gs =>
      let ⟨ks, cols⟩ ← colsAt s gs
      pure ⟨ks ++ as, .aggregate p (.keys cols) aggs⟩
  | .window input calls => do
    let ⟨s, p⟩ ← elabPlan Γ expected input
    let ⟨ws, wcalls⟩ ← elabWinCalls fe s calls
    pure ⟨s ++ ws, .window p wcalls⟩
  | .letRel bound body => do
    let ⟨a, b⟩ ← elabPlan Γ [] bound
    let ⟨s, p⟩ ← elabPlan (.rel a :: Γ) expected body
    return ⟨s, .letRel b p⟩
  | .letRec all base step body => do
    let ⟨a, base'⟩ ← elabPlan Γ [] base
    let ⟨b, step'⟩ ← elabPlan (.rel a :: Γ) (a.map some) step
    unless a.length = b.length do
      throw (.fail s!"recursive query has {a.length} columns in non-recursive term and {b.length} in recursive term")
    for (bt, at_) in b.zip a do
      unless bt = at_ || (fe.promote bt at_).isSome do
        throw (.fail s!"recursive query column has type {fe.tyName at_} in non-recursive term but {fe.tyName bt} in recursive term")
    let step'' ← widenPlan fe a step'
    let ⟨s, body'⟩ ← elabPlan (.rel a :: Γ) expected body
    return ⟨s, .letRec all base' step'' body'⟩
  | .relRef depth => match relVarAt Γ depth with
    | some ⟨s, v⟩ => pure ⟨s, .relRef v⟩
    | none => throw (.fail s!"relation {depth} is out of range")

end

/-- Elaborate a query. `expected` holds expected types for columns of the plan's
schema, by position, as for `elabPlan`. Statement parameters `q.params` are
elaborated into the outermost row frame `[.row params]`. -/
def elabQuery (expected : List (Option D.Ty)) (q : RawQuery) :
    ElabM (Σ params out, Query D params out) := do
  let params ← q.params.mapM fe.ty
  let ⟨full, plan⟩ ← elabPlan fe tables [.row params] expected q.plan
  let order ← q.order.mapM fun k => match colAt full k.col with
    | some ⟨ty, col⟩ => pure ({ ty, col, desc := k.desc, nullsFirst := k.nullsFirst } : SortKey full)
    | none => throw (.fail s!"sort column {k.col} is out of range")
  let ⟨out, output⟩ ← colsAt full (List.range q.width)
  return ⟨params, out, { full, plan, order, fetch := q.fetch, offset := q.offset, output }⟩

/-- Elaborate a JSON argument list against the query's parameter schema `params`:
`null` becomes `none`, and any non-null JSON value is decoded by `fe.lit`. -/
def elabParamArgs : (params : Schema D) → List Json → ElabM (Row D params)
  | [], [] => pure .nil
  | t :: ts, j :: js => do
    let v ← match j with
      | .null => pure none
      | _ => some <$> fe.lit t j
    return .cons v (← elabParamArgs ts js)
  | _ :: _, [] => throw (.fail "too few parameter arguments")
  | [], _ :: _ => throw (.fail "too many parameter arguments")

/-- Expected types for a query whose output column `i` is stored at position
`columns[i]` of a table of schema `target`: the type of that table column. -/
def insertExpected (target : Schema D) (columns : List Nat) : List (Option D.Ty) :=
  columns.map (target[·]?)

end Sqlemma.Runner
