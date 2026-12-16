module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Join elimination rewrite rules

Computable rewrite rules that eliminate a redundant right input of a join when
the outer projection reads only the left input (`SPEC.md` §6.5, §8.1, §12):

* `leftJoinElimUnique C`: `π[es](l ⟕[c] r) → π[es'](l)` when `es` reads only
  left columns and `c` contains equi-join conjuncts equating a unique key of `r`
  (under `C`, at `eqIsKeyEq` types) to left columns. Every left row matches at
  most one right row, so `LEFT JOIN` produces exactly one row per left row.
  Certifies `.equiv` when `r` and `c` are statically error-free, and
  `.refinesRemoveErr` otherwise.
* `innerJoinElimFK C`: `π[es](child ⋈[c] parent) → π[es'](child)` when `C` has
  `.foreignKey child parent childCols parentCols`, `parentCols` is a unique key
  of `parent`, every column of `childCols` is `NOT NULL` under `C`, every key
  type satisfies `D.eqIsKeyEq`, `c` is the exact equi-join on
  `childCols = parentCols`, and `es` reads only `child` columns. Every child row
  matches exactly one parent row, certifying `.equiv`.

Soundness proofs live in `Laws/JoinElim.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Extract the column reference when an expression is `.var (.here c)`. -/
def Expr.asHeadCol? {Γ : Ctx D} {s : Schema D} {t : D.Ty} :
    Expr D (.row s :: Γ) t → Option (Col s t)
  | .var (.here c) => some c
  | _ => none

/-- Extract the variable when an expression is `.var v`. -/
def Expr.asVar? {Γ : Ctx D} {t : D.Ty} : Expr D Γ t → Option (Var Γ t)
  | .var v => some v
  | _ => none

/-- Generic helper for `extractEquiRightCols` with unconstrained context and type
indices (`SPEC.md` §4.3). -/
def extractEquiRightColsAux {Γ : Ctx D} {a b : Schema D}
    (splitVar : {t : D.Ty} → Var Γ t → Option (Sum (Col a t) (Col b t))) :
    {t : D.Ty} → Expr D Γ t → Σ ks, Cols b ks
  | _, .and c₁ c₂ =>
    let r₁ := extractEquiRightColsAux splitVar c₁
    let r₂ := extractEquiRightColsAux splitVar c₂
    ⟨r₁.1 ++ r₂.1, r₁.2.append r₂.2⟩
  | _, .eq (t := t) e₁ e₂ =>
    if D.eqIsKeyEq t then
      match e₁.asVar?, e₂.asVar? with
      | some v₁, some v₂ =>
        match splitVar v₁, splitVar v₂ with
        | some (.inl _), some (.inr cb) => ⟨[t], .cons cb .nil⟩
        | some (.inr cb), some (.inl _) => ⟨[t], .cons cb .nil⟩
        | _, _ => ⟨[], .nil⟩
      | _, _ => ⟨[], .nil⟩
    else ⟨[], .nil⟩
  | _, _ => ⟨[], .nil⟩

/-- Split a variable in `.row (a ++ b) :: Γ` into left/right head columns, or
`none` for outer variables. -/
def splitHeadJoinVar {Γ : Ctx D} {a b : Schema D} {t : D.Ty} :
    Var (.row (a ++ b) :: Γ) t → Option (Sum (Col a t) (Col b t))
  | .here c => some c.split
  | .there _ => none

/-- Collect every right column `cb : Col b t` equated to some left column
`ca : Col a t` via `.eq` (in either operand order) at a type with `D.eqIsKeyEq t = true`
among the top-level `.and` conjuncts of `c`. Returns the collected right columns
as a `Cols b ks` selection. -/
def extractEquiRightCols {Γ : Ctx D} {a b : Schema D}
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) : Σ ks, Cols b ks :=
  extractEquiRightColsAux splitHeadJoinVar c

/-- Check whether `e` is a single equality between `Col.inl ca` and `Col.inr cb`
(in either order) at a type with `D.eqIsKeyEq t = true`. -/
def isEquiPair {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    (ca : Col a t) (cb : Col b t) : Expr D (.row (a ++ b) :: Γ) D.boolTy → Bool
  | .eq (t := t') e₁ e₂ =>
    if h : t' = t then
      match e₁.asHeadCol?, e₂.asHeadCol? with
      | some c₁, some c₂ =>
        D.eqIsKeyEq t &&
        ((c₁.sameAs (Col.inl (b := b) (h ▸ ca)) && c₂.sameAs (Col.inr (a := a) (h ▸ cb))) ||
         (c₁.sameAs (Col.inr (a := a) (h ▸ cb)) && c₂.sameAs (Col.inl (b := b) (h ▸ ca))))
      | _, _ => false
    else false
  | _ => false

/-- Check whether `c` is the exact right-nested conjunction matching each pair
`(ca, cb)` in `(childCols, parentCols)` via `isEquiPair`, with `TRUE` for `.nil`.
Also accepts a single equality directly for a 1-column key. -/
def matchesExactFKCond {Γ : Ctx D} {a b : Schema D} :
    {ks : Schema D} → Cols a ks → Cols b ks → Expr D (.row (a ++ b) :: Γ) D.boolTy → Bool
  | _, .nil, .nil, e => e.boolLit? == some true
  | _, .cons ca cas, .cons cb cbs, e =>
    match cas, cbs with
    | .nil, .nil =>
      isEquiPair ca cb e ||
      match e with
      | .and e₁ e₂ => isEquiPair ca cb e₁ && (e₂.boolLit? == some true)
      | _ => false
    | .cons _ _, .cons _ _ =>
      match e with
      | .and e₁ e₂ => isEquiPair ca cb e₁ && matchesExactFKCond cas cbs e₂
      | _ => false

/-- Eliminate a `LEFT OUTER JOIN` under a projection that reads only left columns,
when the join condition equates a unique key of the right input (under `C`, at
`eqIsKeyEq` types) to left columns: `π[es](l ⟕[c] r) → π[es'](l)`. Certifies
`.equiv` when `r` and `c` are statically error-free, and `.refinesRemoveErr`
otherwise (`leftJoinElimUnique_sound`). -/
def leftJoinElimUnique (C : List (Constraint D)) : Rule D
  | _, _, .project (.join .left (a := a) (b := b) l r c) es =>
    match es.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | none => none
    | some es' =>
      let rCols := extractEquiRightCols c
      if r.uniqueKeys C rCols.2 then
        some (.project l es', if r.errorFree && c.errorFree then .equiv else .refinesRemoveErr)
      else none
  | _, _, _ => none

/-- If `p` produces a subset of the rows of a base table `t` (through zero or
more `filter` or `distinct` wrappers), return `t` together with `t.schema = s`. -/
def Plan.subsetOfScan {Γ : Ctx D} {s : Schema D} :
    Plan D Γ s → Option { t : Table D // t.schema = s }
  | .scan t => some ⟨t, rfl⟩
  | .filter p _ => p.subsetOfScan
  | .distinct p => p.subsetOfScan
  | _ => none

/-- Check whether `C` has a `NOT NULL` foreign key from `child` to `parent`
matching condition `c` (so every row of `child` matches at least one row of
`parent`). -/
def hasMatchingFK {Γ : Ctx D} (C : List (Constraint D)) (child parent : Table D)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy) : Bool :=
  C.any fun
    | .foreignKey ch pa chCols paCols =>
      if hch : ch = child then
        if hpa : pa = parent then
          let chCols' := hch ▸ chCols
          let paCols' := hpa ▸ paCols
          chCols'.allP (Constraint.tableColNotNull C child) &&
            matchesExactFKCond chCols' paCols' c
        else false
      else false
    | _ => false

/-- Check whether `C` has a foreign key from `child` to `parent` that matches
condition `c`, with `parentCols` unique on `parent` and `childCols` non-`NULL`
on `child`. -/
def hasEliminableFK {Γ : Ctx D} (C : List (Constraint D)) (child parent : Table D)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy) : Bool :=
  C.any fun
    | .foreignKey ch pa chCols paCols =>
      if hch : ch = child then
        if hpa : pa = parent then
          let chCols' := hch ▸ chCols
          let paCols' := hpa ▸ paCols
          Constraint.tableHasUnique C parent paCols' &&
            chCols'.allP (Constraint.tableColNotNull C child) &&
            matchesExactFKCond chCols' paCols' c
        else false
      else false
    | _ => false

/-- Eliminate an inner join `l ⋈[c] parent` under a projection reading only
left columns when `l` produces a subset of base table `child` and `C` contains a
matching `NOT NULL` foreign key from `child` to a unique key of `parent`:
`π[es](l ⋈[c] parent) → π[es'](l)`. Certifies `.equiv` (`innerJoinElimFK_sound`). -/
def innerJoinElimFK (C : List (Constraint D)) : Rule D
  | _, _, .project (.join .inner l (.scan parent) c) es =>
    match l.subsetOfScan with
    | none => none
    | some ⟨child, hsch⟩ =>
      match hsch with
      | rfl =>
        match es.renameOpt (PRen.mapHead (Col.dropRight (a := child.schema) (b := parent.schema))) with
        | none => none
        | some es' =>
          if hasEliminableFK C child parent c then
            some (.project l es', .equiv)
          else none
  | _, _, _ => none

/-- Strength-reduce a `LEFT OUTER JOIN` `l ⟕[c] parent` to an `INNER JOIN`
`l ⋈[c] parent` when `l` produces a subset of base table `child` and `C`
contains a matching `NOT NULL` foreign key from `child` to `parent` (so every
row of `l` has at least one match in `parent`). Certifies `.equiv`
(`leftJoinToInnerFK_sound`). -/
def leftJoinToInnerFK (C : List (Constraint D)) : Rule D
  | _, _, .join .left l (.scan parent) c =>
    match l.subsetOfScan with
    | none => none
    | some ⟨child, hsch⟩ =>
      match hsch with
      | rfl =>
        if hasMatchingFK C child parent c then
          some (.join .inner l (.scan parent) c, .equiv)
        else none
  | _, _, _ => none

/-- Convert an inner join under a left-only projection into a semi-join when the
join condition equates a unique key of the right input (under `C`, at
`eqIsKeyEq` types) to left columns: `π[es](l ⋈[c] r) → π[es'](l ⋉[c] r)`.
Unconditionally certifies `.equiv` (`innerJoinUniqueToSemi_sound`). -/
def innerJoinUniqueToSemi (C : List (Constraint D)) : Rule D
  | _, _, .project (.join .inner (a := a) (b := b) l r c) es =>
    match es.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
    | none => none
    | some es' =>
      let rCols := extractEquiRightCols c
      if r.uniqueKeys C rCols.2 then
        some (.project (.join .semi l r c) es', .equiv)
      else none
  | _, _, _ => none

/-- Convert a `LEFT JOIN` filtered by `r_col IS NULL` under a left-only
projection into an `ANTI` join when `r.notNullWith C r_col = true`:
`π[es](σ[r_col IS NULL](l ⟕[c] r)) → π[es'](l ▷[c] r)`.
Unconditionally certifies `.equiv` (`leftJoinNullToAnti_sound`). -/
def leftJoinNullToAnti (C : List (Constraint D)) : Rule D
  | _, _, .project p' es =>
    match p' with
    | .filter p'' e =>
      match p'' with
      | .join k (a := a) (b := b) l r c =>
        match k with
        | .left =>
          match e with
          | .isNull e₀ =>
            match e₀.asHeadCol? with
            | none => none
            | some col =>
              match col.split with
              | .inl _ => none
              | .inr rb =>
                if r.notNullWith C rb then
                  match es.renameOpt (PRen.mapHead (Col.dropRight (a := a) (b := b))) with
                  | none => none
                  | some es' => some (.project (.join .anti l r c) es', .equiv)
                else none
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _, _, _ => none

end Sqlemma
