module

public import Sqlemma.Core.Plan

/-!
# Integrity constraints

Data representation of database integrity constraints (`SPEC.md` §4.2, §6.1, §7):

* `notNull`: a column of a base table is never `NULL`.
* `unique`: a column selection of a base table is unique, with an explicit
  `nullsNotDistinct` flag (PostgreSQL 15+ / ISO SQL:2023 `NULLS [NOT] DISTINCT`).
* `primaryKey`: a column selection of a base table is both non-`NULL` and unique.
* `foreignKey`: referential integrity (`MATCH SIMPLE`) from `childCols` of `child`
  to `parentCols` of `parent`.

The constraint data type lives in the compute layer so static analyses (`notNullWith`,
`uniqueKeys`, `funcDeps`, `atMostOneRow`) and rewrite rules can inspect constraints
without importing Mathlib. Their semantic interpretation (`Constraint.Holds`, `M ⊨ C`)
lives in the trusted specification (`Core/Semantics.lean`).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether every column of row `r` is non-`NULL`. -/
def Row.allNotNull : {s : Schema D} → Row D s → Bool
  | [], .nil => true
  | _ :: _, .cons x xs => x.isSome && Row.allNotNull xs

/-- Whether every column in `cs₁` appears in `cs₂`. -/
def Cols.subset {s : Schema D} : {ks₁ ks₂ : Schema D} → Cols s ks₁ → Cols s ks₂ → Bool
  | _, _, .nil, _ => true
  | _, _, .cons c cs, ds => ds.contains c && cs.subset ds

/-- Whether every column in `cs` satisfies predicate `nn`. -/
def Cols.allP {s : Schema D} (nn : {t : D.Ty} → Col s t → Bool) :
    {ks : Schema D} → Cols s ks → Bool
  | _, .nil => true
  | _, .cons c cs => nn c && cs.allP nn

/-- The columns of `cols : Cols (a ++ b) ks` that lie in the left half `a`. -/
def Cols.filterLeft {a b : Schema D} : {ks : Schema D} → Cols (a ++ b) ks → Σ la, Cols a la
  | _, .nil => ⟨[], .nil⟩
  | _, .cons c cs =>
    let rest := cs.filterLeft
    match c.split with
    | .inl ca => ⟨_ :: rest.1, .cons ca rest.2⟩
    | .inr _ => rest

/-- The columns of `cols : Cols (a ++ b) ks` that lie in the right half `b`. -/
def Cols.filterRight {a b : Schema D} : {ks : Schema D} → Cols (a ++ b) ks → Σ lb, Cols b lb
  | _, .nil => ⟨[], .nil⟩
  | _, .cons c cs =>
    let rest := cs.filterRight
    match c.split with
    | .inl _ => rest
    | .inr cb => ⟨_ :: rest.1, .cons cb rest.2⟩

/-- A database integrity constraint (`SPEC.md` §4.2, §6.1). -/
inductive Constraint (D : Dialect) where
  | notNull (table : Table D) {t : D.Ty} (col : Col table.schema t)
  | unique (table : Table D) {ks : Schema D} (cols : Cols table.schema ks)
      (nullsNotDistinct : Bool)
  | primaryKey (table : Table D) {ks : Schema D} (cols : Cols table.schema ks)
  | foreignKey (child parent : Table D) {ks : Schema D}
      (childCols : Cols child.schema ks) (parentCols : Cols parent.schema ks)

namespace Constraint

/-- Whether `C` guarantees that column `col` of base table `t` is never `NULL`
(via a `notNull` or `primaryKey` constraint). -/
def tableColNotNull (C : List (Constraint D)) (t : Table D) {ty : D.Ty}
    (col : Col t.schema ty) : Bool :=
  C.any fun
    | .notNull t' c =>
      if h : t' = t then (h ▸ c).sameAs col else false
    | .primaryKey t' cols =>
      if h : t' = t then (h ▸ cols).contains col else false
    | _ => false

/-- Whether `C` guarantees that `cols` is a unique key (superkey) of base table `t`:
either a `primaryKey` whose columns are a subset of `cols`, or a `unique` constraint
whose columns are a subset of `cols` and are either `NULLS NOT DISTINCT` or all
guaranteed `NOT NULL` by `C`. -/
def tableHasUnique (C : List (Constraint D)) (t : Table D) {ks : Schema D}
    (cols : Cols t.schema ks) : Bool :=
  C.any fun
    | .primaryKey t' pkCols =>
      if h : t' = t then (h ▸ pkCols).subset cols else false
    | .unique t' uCols nullsNotDistinct =>
      if h : t' = t then
        let u' := h ▸ uCols
        u'.subset cols && (nullsNotDistinct || u'.allP (tableColNotNull C t))
      else false
    | _ => false

/-- Whether `C` guarantees that base table `t` has at most one row (an empty key
constraint `.primaryKey t .nil` or `.unique t .nil _`). -/
def tableHasEmptyKey (C : List (Constraint D)) (t : Table D) : Bool :=
  tableHasUnique C t .nil

end Constraint

end Sqlemma
