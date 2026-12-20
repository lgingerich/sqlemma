module

/-!
# Dialects

A dialect is data: its types, values, grouping keys, ordering, equality and
scalar functions (`SPEC.md` §5). Whether a dialect is lawful is a separate
proposition, proved in a proof module.

This module holds the Core (M1) fields only. The aggregate fields of `SPEC.md` §5
arrive with M2.
-/

@[expose] public section

namespace Sqlemma

/-- A heterogeneous list: one element of type `f a` for each `a` in the index list. -/
inductive HList {α : Type} (f : α → Type) : List α → Type where
  | nil : HList f []
  | cons {a : α} {as : List α} : f a → HList f as → HList f (a :: as)

namespace HList

variable {α : Type} {f : α → Type}

/-- Concatenation, whose index is the concatenation of the indices. -/
def append : {as bs : List α} → HList f as → HList f bs → HList f (as ++ bs)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons x xs, ys => .cons x (append xs ys)

instance decEq [∀ a, DecidableEq (f a)] : {as : List α} → DecidableEq (HList f as)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons x xs, .cons y ys =>
    if hx : x = y then
      match decEq xs ys with
      | isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
      | isFalse hxs => isFalse fun h => by cases h; exact hxs rfl
    else isFalse fun h => by cases h; exact hx rfl

end HList

/-- A SQL dialect (`SPEC.md` §5), Core fields.

* `Ty` are the column types and `Val t` the non-null values of type `t`; a column
  value is `Option (Val t)`, with `none` standing for `NULL`.
* `GKey t` is the grouping key of a value: `distinct` and `notDistinct` compare
  values by key, which may identify values that remain distinguishable.
* `cmp t` orders non-null values; `evalEq t` is SQL `=` on non-null values, which
  may fail or be `NULL`.
* `eqIsKeyEq t` and `keyIsId t` are flags: `true` promises that `=` coincides
  with key equality, respectively that `gkey t` is injective, at `t`. A flag may
  always be `false`.
* `Env` is the statement environment; `Op args ret` are the scalar functions, and
  `evalOp` their meaning. `opStrict f` promises that a `NULL` argument gives
  `NULL`; `opErrorFree f` promises that `evalOp` never fails. -/
structure Dialect where
  Ty : Type
  tyDecEq : DecidableEq Ty
  boolTy : Ty
  Val : Ty → Type
  valDecEq : ∀ t, DecidableEq (Val t)
  ofBool : Bool → Val boolTy
  toBool : Val boolTy → Bool
  GKey : Ty → Type
  keyDecEq : ∀ t, DecidableEq (GKey t)
  gkey : (t : Ty) → Val t → GKey t
  cmp : (t : Ty) → Val t → Val t → Ordering
  evalEq : (t : Ty) → Val t → Val t → Except Unit (Option Bool)
  eqIsKeyEq : Ty → Bool
  keyIsId : Ty → Bool
  Env : Type
  Op : List Ty → Ty → Type
  opDecEq : ∀ {args : List Ty} {ret : Ty}, DecidableEq (Op args ret)
  evalOp : {args : List Ty} → {ret : Ty} →
    Env → Op args ret → HList (fun t => Option (Val t)) args → Except Unit (Option (Val ret))
  opStrict : {args : List Ty} → {ret : Ty} → Op args ret → Bool
  opErrorFree : {args : List Ty} → {ret : Ty} → Op args ret → Bool
  opErrorFreeArgs : {args : List Ty} → {ret : Ty} →
    Op args ret → HList (fun t => Option (Option (Val t))) args → Bool :=
    fun _ _ => false
  constFoldOp : {args : List Ty} → {ret : Ty} →
    Op args ret → HList (fun t => Option (Val t)) args → Option (Option (Val ret)) :=
    fun _ _ => none
  isNotEqOp : {t : Ty} → Op [t, t] boolTy → Bool := fun _ => false
  AggOp : List Ty → Ty → Type
  aggOpDecEq : ∀ {args : List Ty} {ret : Ty}, DecidableEq (AggOp args ret)
  evalAgg : {args : List Ty} → {ret : Ty} →
    Env → AggOp args ret → List (HList (fun t => Option (Val t)) args) →
      Except Unit (Option (Val ret))
  aggOnEmpty : {args : List Ty} → {ret : Ty} → AggOp args ret → Option (Val ret)
  aggPermInvariant : {args : List Ty} → {ret : Ty} → AggOp args ret → Bool
  aggDupInsensitive : {args : List Ty} → {ret : Ty} → AggOp args ret → Bool
  aggErrorFree : {args : List Ty} → {ret : Ty} → AggOp args ret → Bool
  rankTy : Ty
  ofRank : Nat → Val rankTy
  /-- Deterministic structural sort key for non-null values (used only by heuristic
  canonicalization and equivalence search; never affects `eval`). -/
  valSortKey : (t : Ty) → Val t → List Nat := fun _ _ => []
  /-- Deterministic structural sort key for scalar operators (used only by heuristic
  canonicalization and equivalence search; never affects `eval`). -/
  opSortKey : {args : List Ty} → {ret : Ty} → Op args ret → List Nat := fun _ => []

/-- Injective encoding of an `Int` as a `List Nat` for canonical structural sort keys. -/
def intSortKey (n : Int) : List Nat :=
  if n < 0 then [0, n.natAbs] else [1, n.natAbs]

/-- Injective encoding of a `String` as a `List Nat` for canonical structural sort keys. -/
def strSortKey (s : String) : List Nat :=
  s.length :: s.toList.map Char.toNat

instance (D : Dialect) : DecidableEq D.Ty := D.tyDecEq
instance (D : Dialect) (t : D.Ty) : DecidableEq (D.Val t) := D.valDecEq t
instance (D : Dialect) (t : D.Ty) : DecidableEq (D.GKey t) := D.keyDecEq t
instance (D : Dialect) {args : List D.Ty} {ret : D.Ty} : DecidableEq (D.Op args ret) := D.opDecEq
instance (D : Dialect) {args : List D.Ty} {ret : D.Ty} : DecidableEq (D.AggOp args ret) :=
  D.aggOpDecEq

/-- A schema is a list of column types; columns are positional (`SPEC.md` §3, decision 2). -/
abbrev Schema (D : Dialect) := List D.Ty

/-- A row of schema `s`: one possibly-`NULL` value per column. -/
abbrev Row (D : Dialect) (s : Schema D) := HList (fun t => Option (D.Val t)) s

/-- The grouping-key tuple of a row of schema `s`: one possibly-`NULL` key per column. -/
abbrev RowKey (D : Dialect) (s : Schema D) := HList (fun t => Option (D.GKey t)) s

/-- `TRUE`, `FALSE` or `NULL` as `Option Bool`. -/
def truthOf {D : Dialect} (v : Option (D.Val D.boolTy)) : Option Bool := v.map D.toBool

/-- A truth value as a dialect value. -/
def ofTruth {D : Dialect} (b : Option Bool) : Option (D.Val D.boolTy) := b.map D.ofBool

/-- Kleene `AND`: `FALSE` if either side is `FALSE`, else `NULL` if either is `NULL`. -/
def kleeneAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Kleene `OR`: `TRUE` if either side is `TRUE`, else `NULL` if either is `NULL`. -/
def kleeneOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-! ## Kleene logic

The algebra of `kleeneAnd` and `kleeneOr` on the three truth values. Each law is
checked on every case, so it needs nothing beyond the definitions above. -/

/-- Kleene `AND` is commutative. -/
theorem kleeneAnd_comm (p q : Option Bool) : kleeneAnd p q = kleeneAnd q p := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` is commutative. -/
theorem kleeneOr_comm (p q : Option Bool) : kleeneOr p q = kleeneOr q p := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `AND` is associative. -/
theorem kleeneAnd_assoc (p q r : Option Bool) :
    kleeneAnd (kleeneAnd p q) r = kleeneAnd p (kleeneAnd q r) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    decide

/-- Kleene `OR` is associative. -/
theorem kleeneOr_assoc (p q r : Option Bool) :
    kleeneOr (kleeneOr p q) r = kleeneOr p (kleeneOr q r) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    decide

/-- Kleene `AND` returns one of its operands. -/
theorem kleeneAnd_eq_or_eq (p q : Option Bool) : kleeneAnd p q = p ∨ kleeneAnd p q = q := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` returns one of its operands. -/
theorem kleeneOr_eq_or_eq (p q : Option Bool) : kleeneOr p q = p ∨ kleeneOr p q = q := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `AND` is idempotent. -/
theorem kleeneAnd_self (p : Option Bool) : kleeneAnd p p = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- Kleene `OR` is idempotent. -/
theorem kleeneOr_self (p : Option Bool) : kleeneOr p p = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `TRUE` is a unit of Kleene `AND`, on the right. -/
theorem kleeneAnd_true (p : Option Bool) : kleeneAnd p (some true) = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `FALSE` is a unit of Kleene `OR`, on the right. -/
theorem kleeneOr_false (p : Option Bool) : kleeneOr p (some false) = p := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `FALSE` is a zero of Kleene `AND`, on the right. -/
theorem kleeneAnd_false (p : Option Bool) : kleeneAnd p (some false) = some false := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- `TRUE` is a zero of Kleene `OR`, on the right. -/
theorem kleeneOr_true (p : Option Bool) : kleeneOr p (some true) = some true := by
  rcases p with _ | ⟨_ | _⟩ <;> decide

/-- De Morgan for Kleene `AND`. -/
theorem not_kleeneAnd (p q : Option Bool) :
    (kleeneAnd p q).map (!·) = kleeneOr (p.map (!·)) (q.map (!·)) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- De Morgan for Kleene `OR`. -/
theorem not_kleeneOr (p q : Option Bool) :
    (kleeneOr p q).map (!·) = kleeneAnd (p.map (!·)) (q.map (!·)) := by
  rcases p with _ | ⟨_ | _⟩ <;> rcases q with _ | ⟨_ | _⟩ <;> decide

/-- `kleeneAnd` yields `some true` if and only if both operands are `some true`. -/
theorem kleeneAnd_eq_some_true_iff (a b : Option Bool) :
    kleeneAnd a b = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => cases b with
    | none => decide
    | some b => cases b <;> decide
  | some a => cases a <;> cases b with
    | none => decide
    | some b => cases b <;> decide

namespace Row

variable {D : Dialect}

/-- The row of the empty schema. -/
abbrev nil : Row D [] := HList.nil

/-- The concatenation of two rows, as produced by a join. -/
abbrev append {a b : Schema D} (x : Row D a) (y : Row D b) : Row D (a ++ b) := HList.append x y

/-- The row of `NULL`s for schema `s` (used for outer-join padding). -/
def nulls : (s : Schema D) → Row D s
  | [] => .nil
  | _ :: s => .cons none (nulls s)

/-- Whether any column of the row is `NULL`. -/
def hasNull : {s : Schema D} → Row D s → Bool
  | [], .nil => false
  | _ :: _, .cons none _ => true
  | _ :: _, .cons (some _) xs => hasNull xs

/-- The grouping-key tuple of a row (`SPEC.md` §5.1): `NULL` stays `none`, and
each non-null value maps through `D.gkey`. -/
def key : {s : Schema D} → Row D s → RowKey D s
  | [], .nil => .nil
  | t :: _, .cons x xs => .cons (x.map (D.gkey t)) (key xs)

/-- Grouping equality of two values (`SPEC.md` §5.1): `NULL` equals `NULL`, two
non-null values are equal when their keys are, and `NULL` differs from any value. -/
def keyEqVal (t : D.Ty) : Option (D.Val t) → Option (D.Val t) → Bool
  | none, none => true
  | some x, some y => decide (D.gkey t x = D.gkey t y)
  | _, _ => false

/-- Grouping equality of rows: `keyEqVal` on every column. -/
def keyEq : {s : Schema D} → Row D s → Row D s → Bool
  | [], .nil, .nil => true
  | t :: _, .cons x xs, .cons y ys => keyEqVal t x y && keyEq xs ys

end Row

end Sqlemma
