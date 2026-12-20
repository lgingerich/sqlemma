module

public import Sqlemma.Core.Semantics

/-!
# Semantic properties

Every semantic property that a law takes as a hypothesis or an analysis proves
(`SPEC.md` §7), stated over `eval` and `evalE`. This file is where to audit what
a law's side conditions mean; it holds definitions only, and no proof depends on
how a property is established.

* Error-freedom: `Expr.ErrorFree`, `Exprs.ErrorFree`, `Plan.ErrorFree`
  (the `errorFree` analysis; `Analyses/ErrorFreeSound.lean`).
* Termination: `Expr.Terminates`, `Exprs.Terminates`, `Plan.Terminates`
  (the `terminates` analysis; `Analyses/ErrorFreeSound.lean`).
* Determinism: `Expr.Deterministic`, `Exprs.Deterministic`, `Plan.Deterministic`.
  An expression with a subquery need not be (`scalar .anyRow`), so determinism
  is the `deterministic` analysis on expressions and plans
  (`Analyses/KeysSound.lean`).
* `NULL`: `Expr.NotNull`, `Plan.NotNull`, `Expr.NullRejects` (the `notNull` and
  `nullRejects` analyses; `Analyses/NullSound.lean`).
* Key equality: `Valuation.KeyEq`, `Outcomes.AgreeUpTo`, `Expr.RespectsKeys`,
  `Exprs.RespectsKeys` (the `respectsKeys` analysis; `Analyses/KeysSound.lean`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Error-freedom -/

/-- Semantic error-freedom of a scalar expression under constraints `C`: for
every model `M ⊨ C` and valuation `ρ`, `e` never produces `.err`
(`SPEC.md` §7). -/
def Expr.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .err ∉ evalE M ρ e

/-- Semantic error-freedom of an expression list under constraints `C`. -/
def Exprs.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .err ∉ evalEs M ρ es

/-- Semantic error-freedom of an aggregate call list: for every dialect
environment and every group bag, `aggs` never produces `.err`
(`SPEC.md` §7). -/
def AggCalls.ErrorFree {s as : Schema D} (aggs : AggCalls D s as) : Prop :=
  ∀ (env : D.Env) (grp : Bag D s), .err ∉ evalAggCalls env aggs grp

/-- Semantic error-freedom of a window call list: for every dialect environment
and every indexed row list, `calls` never produces `.err` (`SPEC.md` §7). -/
def WinCalls.ErrorFree {s ws : Schema D} (calls : WinCalls D s ws) : Prop :=
  ∀ (env : D.Env) (indexed : List (Nat × Row D s)), .err ∉ evalWinCalls env indexed calls

/-- Semantic error-freedom of a plan under constraints `C`: for every model
`M ⊨ C` and valuation `ρ`, no evaluation of `p` yields `.err`
(`SPEC.md` §7). -/
def Plan.ErrorFree (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .err ∉ eval M ρ p

/-! ## Termination -/

/-- Semantic termination of a scalar expression under constraints `C`: for every
model `M ⊨ C` and valuation `ρ`, `e` never diverges (`.diverge ∉ evalE M ρ e`).
An expression may still raise a SQL runtime error `.err`. -/
def Expr.Terminates (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .diverge ∉ evalE M ρ e

/-- Semantic termination of an expression list under constraints `C`. -/
def Exprs.Terminates (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .diverge ∉ evalEs M ρ es

/-- Semantic termination of a plan under constraints `C`: for every model
`M ⊨ C` and valuation `ρ`, no evaluation of `p` diverges (`.diverge ∉ eval M ρ p`).
A terminating plan may still raise a SQL runtime error `.err`. -/
def Plan.Terminates (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .diverge ∉ eval M ρ p

/-! ## Determinism -/

/-- Semantic determinism of a scalar expression under constraints `C`: for every
model `M ⊨ C` and valuation `ρ`, `evalE M ρ e` has at most one outcome (hence
exactly one, by `evalE_nonempty`). All Core (M1) expressions are deterministic;
M3 adds `scalar .anyRow`, which is not. -/
def Expr.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (evalE M ρ e).Subsingleton

/-- Semantic determinism of an expression list under constraints `C`. -/
def Exprs.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (evalEs M ρ es).Subsingleton

/-- Semantic determinism of a plan under constraints `C`: for every model `M ⊨ C`
and valuation `ρ`, `eval M ρ p` has at most one outcome (hence exactly one, by
`eval_nonempty`). It mirrors `Expr.Deterministic`; the `deterministic` analysis
of `SPEC.md` §7 (M2) will target it. A Core plan can fail it only through
`distinct` or `UNION` without `ALL` at a type whose `gkey` is not injective. -/
def Plan.Deterministic (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), (eval M ρ p).Subsingleton

/-! ## `NULL` -/

/-- Expression `e` is never `NULL` under constraints `C`: for every model
`M ⊨ C` and valuation `ρ`, no evaluation of `e` returns `NULL`. An evaluation
may still fail. -/
def Expr.NotNull (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty} (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ), .ok none ∉ evalE M ρ e

/-- Column `i` of plan `p` is never `NULL` under constraints `C`: for every
model `M ⊨ C` and valuation `ρ`, every row of every bag `p` can return has a
non-`NULL` value at `i` (`SPEC.md` §7). An evaluation that fails returns no bag
and is not constrained. -/
def Plan.NotNull (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (p : Plan D Γ s) (i : Col s t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
    ∀ r ∈ b, r.get i ≠ none

/-- Predicate `e` over the current row rejects a `NULL` in column `i` under
constraints `C`: for every model `M ⊨ C`, outer valuation `ρ` and row `r` whose
column `i` is `NULL`, no evaluation of `e` on `r` is `TRUE` (`SPEC.md` §7). It
may be `FALSE`, `NULL` or an error, all of which a filter or a join drops or
fails on. -/
def Expr.NullRejects (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D} {t : D.Ty}
    (e : Expr D (.row s :: Γ) D.boolTy) (i : Col s t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (r : Row D s), r.get i = none →
    ∀ (x : Option (D.Val D.boolTy)), .ok x ∈ evalE M (.row r ρ) e → truthOf x ≠ some true

/-! ## Key equality -/

/-- Two valuations of a context are key-equal (`SPEC.md` §5.1): their row
frames hold rows with the same grouping keys, and their relation frames hold the
same rows. -/
inductive Valuation.KeyEq : {Γ : Ctx D} → Valuation D Γ → Valuation D Γ → Prop where
  | nil : KeyEq .nil .nil
  | row {s : Schema D} {Γ : Ctx D} {r r' : Row D s} {ρ ρ' : Valuation D Γ} :
      Row.key r = Row.key r' → KeyEq ρ ρ' → KeyEq (.row r ρ) (.row r' ρ')
  | rel {s : Schema D} {Γ : Ctx D} (b : List (Row D s)) {ρ ρ' : Valuation D Γ} :
      KeyEq ρ ρ' → KeyEq (.rel b ρ) (.rel b ρ')

/-- Every valuation is key-equal to itself. -/
theorem Valuation.KeyEq.refl : {Γ : Ctx D} → (ρ : Valuation D Γ) → ρ.KeyEq ρ
  | _, .nil => .nil
  | _, .row _ ρ => .row rfl (Valuation.KeyEq.refl ρ)
  | _, .rel b ρ => .rel b (Valuation.KeyEq.refl ρ)

/-- Outcome set `o'` matches `o` up to `R`: if `o` can raise a SQL error or
diverge then so can `o'`, and for every value `o` can return, `o'` can return an
`R`-related one. -/
def Outcomes.AgreeUpTo {α : Type} (R : α → α → Prop) (o o' : Outcomes α) : Prop :=
  (.err ∈ o → .err ∈ o') ∧ (.diverge ∈ o → .diverge ∈ o') ∧
    ∀ a, .ok a ∈ o → ∃ a', .ok a' ∈ o' ∧ R a a'

/-- Expression `e` respects key equality under constraints `C` (`SPEC.md` §5.1,
§7): for every model `M ⊨ C` and key-equal valuations `ρ` and `ρ'`, whatever
`e` does on `ρ` it can do on `ρ'` up to grouping equality: fail, or return a
value with the same grouping key (`NULL` for `NULL`). Key equality of
valuations is symmetric, so the same holds from `ρ'` to `ρ`. -/
def Expr.RespectsKeys (C : List (Constraint D)) {Γ : Ctx D} {t : D.Ty}
    (e : Expr D Γ t) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ ρ' : Valuation D Γ), ρ.KeyEq ρ' →
    Outcomes.AgreeUpTo (fun x y => x.map (D.gkey t) = y.map (D.gkey t))
      (evalE M ρ e) (evalE M ρ' e)

/-- Expression list `es` respects key equality under constraints `C`: on
key-equal valuations it fails alike, or returns rows with the same grouping
keys. -/
def Exprs.RespectsKeys (C : List (Constraint D)) {Γ : Ctx D} {ts : Schema D}
    (es : Exprs D Γ ts) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ ρ' : Valuation D Γ), ρ.KeyEq ρ' →
    Outcomes.AgreeUpTo (fun xs ys => Row.key xs = Row.key ys) (evalEs M ρ es) (evalEs M ρ' es)


/-! ## Cardinality, unique keys and functional dependencies -/

/-- Plan `p` returns at most one row under constraints `C`: every bag `p` can
return has cardinality at most `1` (`SPEC.md` §7). -/
def Plan.AtMostOneRow (C : List (Constraint D)) {Γ : Ctx D} {s : Schema D}
    (p : Plan D Γ s) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
    b.card ≤ 1

/-- Column selection `cols` is a unique key of plan `p` under constraints `C`: no
two rows of any bag `p` can return agree on `cols` by grouping-key equality
(`SPEC.md` §7). -/
def Plan.UniqueKeys (C : List (Constraint D)) {Γ : Ctx D} {s ks : Schema D}
    (p : Plan D Γ s) (cols : Cols s ks) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
    (b.map fun r => Row.key (r.select cols)).Nodup

/-- Functional dependency `lhs → rhs` on plan `p` under constraints `C`: any two
rows in a bag `p` can return that agree on `lhs` by grouping-key equality also
agree on `rhs` by grouping-key equality (`SPEC.md` §7). -/
def Plan.FuncDep (C : List (Constraint D)) {Γ : Ctx D} {s ls rs : Schema D}
    (p : Plan D Γ s) (lhs : Cols s ls) (rhs : Cols s rs) : Prop :=
  ∀ (M : Model D), M ⊨ C → ∀ (ρ : Valuation D Γ) (b : Bag D s), .ok b ∈ eval M ρ p →
    ∀ r₁ ∈ b, ∀ r₂ ∈ b,
      Row.key (r₁.select lhs) = Row.key (r₂.select lhs) →
      Row.key (r₁.select rhs) = Row.key (r₂.select rhs)

end Sqlemma
