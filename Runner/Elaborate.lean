import Runner.RawPlan

/-!
# Elaboration: raw plans to the typed IR

Step 4 of the conformance pipeline (`SPEC.md` §9.2). The elaborator infers types,
resolves overloads and builds a `Query D out`. It translates only: the typed plan
has the same operators, in the same order, as the raw plan.

Typing is bidirectional. `elabExpr` infers a type and takes an optional expected
type, which only a bare `NULL` needs, and which `ite` and `coalesce` pass down to
their branches. A caller that needs a particular type then checks the inferred one
with `coerce`. There are no implicit casts (`SPEC.md` §2), so a type that differs
from the one required is `unsupported "implicit cast <from> to <to>"`. Any other
ill-typed or ill-scoped plan is `fail`.

Where an expression's type does not escape and cannot affect the result (`IS NULL`,
`=`, `IS NOT DISTINCT FROM`), an untyped-`NULL` operand is given `D.boolTy`, since
its only non-erroring value is `none` and none of those operators inspects the type
on `none`. Everywhere a type escapes (`SELECT NULL`, `VALUES (NULL)`), an untyped
`NULL` stays `unsupported "untyped NULL"`. "Untyped" is the error `untypedNull`,
which a position that can supply a type recovers from with `typed?`; a dialect's
overload resolution raises it too, for an operator it cannot resolve without a
typed argument (`Postgres`'s arithmetic).

The dialect-specific parts (type names, literals, overload resolution, value
rendering) are a `FrontEnd` record, so this module works for every dialect.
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

/-- The dialect-specific part of the runner.

* `ty` maps a canonical type name to a type, or answers `unsupported` for a type
  the dialect lacks; `tyName` is its inverse, used in responses and reasons.
* `lit t v` decodes the JSON value of a literal of type `t`.
* `resolveOp` resolves an operator by its canonical wire name, and `resolveFn` a
  SQL function by the name written in the query. They are separate so that no
  function name a query can spell reaches an operator.
* `render t v` is the JSON form of a non-null value.
* `env` is the statement environment every query runs in. -/
structure FrontEnd (D : Dialect) where
  ty : String → ElabM D.Ty
  tyName : D.Ty → String
  lit : (t : D.Ty) → Json → ElabM (D.Val t)
  resolveOp : Resolver D
  resolveFn : Resolver D
  render : (t : D.Ty) → D.Val t → Json
  env : D.Env

variable {D : Dialect} (fe : FrontEnd D)

/-- The reason for a value of type `t` where `u` is required. -/
def castError (t u : D.Ty) : ElabError :=
  .unsupported s!"implicit cast {fe.tyName t} to {fe.tyName u}"

/-- Use an expression of some type at type `u`: it must already have type `u`. -/
def coerce {Γ : Ctx D} (u : D.Ty) : (Σ t, Expr D Γ t) → ElabM (Expr D Γ u)
  | ⟨t, e⟩ => if h : t = u then pure (h ▸ e) else throw (castError fe t u)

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

/-- Expressions elaborated one by one, with `none` for a bare `NULL` whose type is
not known yet, fitted to a list of types. -/
def fitExprs {Γ : Ctx D} : (ts : List D.Ty) → List (Option (Σ t, Expr D Γ t)) →
    ElabM (Exprs D Γ ts)
  | [], [] => pure .nil
  | _ :: ts, none :: es => return .cons (.lit none) (← fitExprs ts es)
  | t :: ts, some e :: es => return .cons (← coerce fe t e) (← fitExprs ts es)
  | ts, es => throw (.fail s!"expected {ts.length} expressions, got {es.length}")

/-- The type of an elaborated operand, if it has one. -/
def typeOf? {Γ : Ctx D} : Option (Σ t, Expr D Γ t) → Option D.Ty :=
  Option.map (·.1)

/-- Two operands that must share a type (the branches of `ite` and `coalesce`, the
sides of a comparison). When `expected` is given, both receive it (with `b`
preferring `a`'s inferred type). Otherwise, if `a` is an untyped-`NULL` expression,
`b` is inferred first and its type is passed back to `a`; if both are untyped
`NULL`s, `untypedNull` is raised. `elabA` and `elabB` are passed as functions so
that the caller's recursion stays structural. -/
def sharedPair {Γ : Ctx D} (elabA elabB : Option D.Ty → ElabM (Σ t, Expr D Γ t))
    (expected : Option D.Ty) : ElabM (Σ t, Expr D Γ t × Expr D Γ t) :=
  match expected with
  | some t => do
    let a ← elabA (some t)
    let b ← elabB (some a.1)
    return ⟨a.1, a.2, ← coerce fe a.1 b⟩
  | none => do
    match ← typed? (elabA none) with
    | some ⟨t, a⟩ =>
      let b ← elabB (some t)
      return ⟨t, a, ← coerce fe t b⟩
    | none =>
      let ⟨t, b⟩ ← elabB none
      let a ← coerce fe t (← elabA (some t))
      pure ⟨t, a, b⟩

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

mutual

/-- Elaborate an expression in context `Γ`, inferring its type. `expected` is the
type the context requires, if it is known; it types a bare `NULL` and is passed to
the branches of `ite` and `coalesce`, but the result is not checked against it. -/
def elabExpr (Γ : Ctx D) : RawExpr → Option D.Ty → ElabM (Σ t, Expr D Γ t)
  | .col d i, _ => match varAt Γ d i with
    | some ⟨t, v⟩ => pure ⟨t, .var v⟩
    | none => throw (.fail s!"column {d}.{i} is out of range")
  | .lit ty v, _ => do
    let t ← fe.ty ty
    return ⟨t, .lit (some (← fe.lit t v))⟩
  | .null, some t => pure ⟨t, .lit none⟩
  | .null, none => throw .untypedNull
  | .op name args, _ => do
    let es ← elabArgs Γ args
    let ⟨ts, ret, op⟩ ← fe.resolveOp name (es.map typeOf?)
    return ⟨ret, .call op (← fitArgs Γ args ts es)⟩
  | .call fn args, _ => do
    let es ← elabArgs Γ args
    let ⟨ts, ret, op⟩ ← fe.resolveFn fn (es.map typeOf?)
    return ⟨ret, .call op (← fitArgs Γ args ts es)⟩
  | .conn c a b, _ => do
    let a ← coerce fe D.boolTy (← elabExpr Γ a (some D.boolTy))
    let b ← coerce fe D.boolTy (← elabExpr Γ b (some D.boolTy))
    pure ⟨D.boolTy, c.build a b⟩
  | .cmp c a b, _ => do
    let ⟨_, a, b⟩ ← match ← typed? (sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) none) with
      | some v => pure v
      | none => sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) (some D.boolTy)
    pure ⟨D.boolTy, c.build a b⟩
  | .not a, _ => do
    pure ⟨D.boolTy, .not (← coerce fe D.boolTy (← elabExpr Γ a (some D.boolTy)))⟩
  | .ite c a b, expected => do
    let c ← coerce fe D.boolTy (← elabExpr Γ c (some D.boolTy))
    let ⟨t, a, b⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected
    pure ⟨t, .ite c a b⟩
  | .coalesce a b, expected => do
    let ⟨t, a, b⟩ ← sharedPair fe (elabExpr Γ a ·) (elabExpr Γ b ·) expected
    pure ⟨t, .coalesce a b⟩
  | .isNull a, _ => do
    let ⟨_, a⟩ ← match ← typed? (elabExpr Γ a none) with
      | some v => pure v
      | none => elabExpr Γ a (some D.boolTy)
    pure ⟨D.boolTy, .isNull a⟩

/-- Elaborate the arguments of an operator or a function. An untyped-`NULL`
argument stays `none` until overload resolution gives it a type. -/
def elabArgs (Γ : Ctx D) : List RawExpr → ElabM (List (Option (Σ t, Expr D Γ t)))
  | [] => pure []
  | e :: es => do
    let x ← typed? (elabExpr Γ e none)
    return x :: (← elabArgs Γ es)

/-- Fit the arguments of an operator or a function to its resolved parameter
types, elaborating any untyped-`NULL` argument at its resolved type. -/
def fitArgs (Γ : Ctx D) : List RawExpr → (ts : List D.Ty) →
    List (Option (Σ t, Expr D Γ t)) → ElabM (Exprs D Γ ts)
  | [], [], [] => pure .nil
  | raw :: raws, t :: ts, none :: es => do
    let e ← coerce fe t (← elabExpr Γ raw (some t))
    return .cons e (← fitArgs Γ raws ts es)
  | _ :: raws, t :: ts, some e :: es =>
    return .cons (← coerce fe t e) (← fitArgs Γ raws ts es)
  | _, ts, es => throw (.fail s!"expected {ts.length} expressions, got {es.length}")

end

/-- Elaborate an expression that must have type `t`. -/
def checkExpr (Γ : Ctx D) (e : RawExpr) (t : D.Ty) : ElabM (Expr D Γ t) := do
  coerce fe t (← elabExpr fe Γ e (some t))

/-- Expressions of known types as an `Exprs` with their list of types. -/
def toExprs {Γ : Ctx D} : List (Σ t, Expr D Γ t) → (Σ ts, Exprs D Γ ts)
  | [] => ⟨[], .nil⟩
  | ⟨_, e⟩ :: es => let ⟨_, es⟩ := toExprs es; ⟨_, .cons e es⟩

/-- The rows of a `values` plan, each fitted to the schema `s`. -/
def toRows {Γ : Ctx D} (s : Schema D) : List (List (Option (Σ t, Expr D Γ t))) →
    ElabM (Rows D Γ s)
  | [] => pure .nil
  | r :: rs => return .cons (← fitExprs fe s r) (← toRows s rs)

/-- The type of each column of `values`: the expected type if one is given, else the
type of the column's first elaborated cell. A column of bare `NULL`s with no
expected type has none. -/
def valuesSchema {Γ : Ctx D} (expected : List (Option D.Ty))
    (rows : List (List (Option (Σ t, Expr D Γ t)))) (arity : Nat) : ElabM (Schema D) :=
  (List.range arity).mapM fun i =>
    match expected[i]?.join.or (rows.findSome? fun r => typeOf? r[i]?.join) with
    | some t => pure t
    | none => throw .untypedNull

/-- Two schemas of the same length are equal, or the first column where they differ
needs an implicit cast. -/
def sameSchema : (s s' : Schema D) → ElabM (PLift (s = s'))
  | [], [] => pure ⟨rfl⟩
  | t :: s, u :: s' =>
    if h : t = u then do
      let ⟨h'⟩ ← sameSchema s s'
      pure ⟨h ▸ h' ▸ rfl⟩
    else throw (castError fe t u)
  | s, s' => throw (.fail s!"schemas of {s.length} and {s'.length} columns")

/-- Use the right side of a set operation, of schema `s`, where the left side's
schema `s'` is required. -/
def coerceSide {Γ : Ctx D} {s : Schema D} (s' : Schema D) (p : Plan D Γ s) :
    ElabM (Plan D Γ s') := do
  unless s.length = s'.length do
    throw (.fail s!"set operation sides have {s'.length} and {s.length} columns")
  let ⟨h⟩ ← sameSchema fe s s'
  pure (h ▸ p)

/-- Elaborate a plan in context `Γ`, given the tables' schemas. `expected` holds an
expected type for some output columns, by position; it types bare `NULL`s in
`values` and `project`, and passes through operators that keep the schema. -/
def elabPlan (tables : String → Option (Schema D)) (Γ : Ctx D) (expected : List (Option D.Ty)) :
    RawPlan → ElabM (Σ s, Plan D Γ s)
  | .scan name => match tables name with
    | some s => pure ⟨s, .scan ⟨name, s⟩⟩
    | none => throw (.fail s!"unknown table {name}")
  | .values arity rows => do
    let rows ← rows.mapM fun r => do
      unless r.length = arity do throw (.fail s!"a row of {r.length} values in VALUES of arity {arity}")
      r.zipIdx.mapM fun (e, i) => match e, expected[i]?.join with
        | .null, none => pure none
        | e, t => some <$> elabExpr fe Γ e t
    let s ← valuesSchema expected rows arity
    return ⟨s, .values (← toRows fe s rows)⟩
  | .filter input pred => do
    let ⟨s, p⟩ ← elabPlan tables Γ expected input
    return ⟨s, .filter p (← checkExpr fe (.row s :: Γ) pred D.boolTy)⟩
  | .project input exprs => do
    let ⟨s, p⟩ ← elabPlan tables Γ [] input
    let es ← exprs.zipIdx.mapM fun (e, i) => elabExpr fe (.row s :: Γ) e expected[i]?.join
    let ⟨_, es⟩ := toExprs es
    return ⟨_, .project p es⟩
  | .distinct input => do
    let ⟨s, p⟩ ← elabPlan tables Γ expected input
    return ⟨s, .distinct p⟩
  | .join kind left right on => do
    let ⟨a, l⟩ ← elabPlan tables Γ expected left
    let ⟨b, r⟩ ← elabPlan tables Γ (expected.drop a.length) right
    return ⟨_, .join kind l r (← checkExpr fe (.row (a ++ b) :: Γ) on D.boolTy)⟩
  | .setOp op all left right => do
    let ⟨s, l⟩ ← elabPlan tables Γ expected left
    let ⟨_, r⟩ ← elabPlan tables Γ expected right
    return ⟨s, .setOp op all l (← coerceSide fe s r)⟩

/-- The columns of `s` at the given positions. -/
def colsAt (s : Schema D) : List Nat → ElabM (Σ out, Cols s out)
  | [] => pure ⟨[], .nil⟩
  | i :: is => match colAt s i with
    | some ⟨_, c⟩ => do
      let ⟨_, cs⟩ ← colsAt s is
      pure ⟨_, .cons c cs⟩
    | none => throw (.fail s!"output column {i} is out of range")

/-- Elaborate a query. `expected` holds expected types for columns of the plan's
schema, by position, as for `elabPlan`. -/
def elabQuery (tables : String → Option (Schema D)) (expected : List (Option D.Ty))
    (q : RawQuery) : ElabM (Σ out, Query D out) := do
  let ⟨full, plan⟩ ← elabPlan fe tables [] expected q.plan
  let order ← q.order.mapM fun k => match colAt full k.col with
    | some ⟨ty, col⟩ => pure ({ ty, col, desc := k.desc, nullsFirst := k.nullsFirst } : SortKey full)
    | none => throw (.fail s!"sort column {k.col} is out of range")
  let ⟨out, output⟩ ← colsAt full (List.range q.width)
  return ⟨out, { full, plan, order, fetch := q.fetch, offset := q.offset, output }⟩

/-- Expected types for a query whose output column `i` is stored at position
`columns[i]` of a table of schema `target`: the type of that table column. -/
def insertExpected (target : Schema D) (columns : List Nat) : List (Option D.Ty) :=
  columns.map (target[·]?)

end Sqlemma.Runner
