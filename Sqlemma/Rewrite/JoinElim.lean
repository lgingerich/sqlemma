module

public import Sqlemma.Analyses.Static
public import Sqlemma.Analyses.Unique
public import Sqlemma.Core.Subst
public import Sqlemma.Rewrite.Rule

/-!
# Join elimination and semi/anti-join rewrite rules

Computable rewrite rules that eliminate a redundant right input of a join,
convert FK-backed outer joins, and normalize semi/anti joins (`SPEC.md` §6.5,
§8.1, §12):

* `leftJoinElimUnique C`: `π[es](l ⟕[c] r) → π[es'](l)` when `es` reads only
  left columns and `c` equates a unique key of `r` to left columns.
* `innerJoinElimFK C`: `π[es](l ⋈[c] parent) → π[es'](l)` when `l` is a subset
  of `child` and `C` has a `NOT NULL` FK from `child` to a unique key of `parent`.
* `leftJoinToInnerFK C`: `l ⟕[c] parent → l ⋈[c] parent` under a matching
  `NOT NULL` foreign key from `l` to `parent`.
* `innerJoinUniqueToSemi C` / `aggInnerJoinUniqueToSemi C`: converts an inner
  join with a unique right join key under a left-only projection or aggregate
  into a `.semi` join.
* `leftJoinNullToAnti C`: converts `π[left](σ[rcol IS NULL](l ⟕[c] r))` into
  `π[left](l ▷[c] r)` when `rcol` is `NOT NULL` on `r`.
* `semiAntiDropDistinct`, `semiAntiPullProjectRight`, `semiAntiPullFilterRight`:
  drops `DISTINCT` and pulls error-free deterministic projections/filters out of
  the right input of `.semi` / `.anti` joins.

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

/-- Check whether `e` (at any type `t'`) is a single equality between `Col.inl ca`
and `Col.inr cb` (in either order) at a type with `D.eqIsKeyEq t = true`. -/
def isEquiPairAny {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    (ca : Col a t) (cb : Col b t) : {t' : D.Ty} → Expr D (.row (a ++ b) :: Γ) t' → Bool
  | _, .eq (t := t') e₁ e₂ =>
    if h : t' = t then
      match e₁.asHeadCol?, e₂.asHeadCol? with
      | some c₁, some c₂ =>
        D.eqIsKeyEq t &&
        ((c₁.sameAs (Col.inl (b := b) (h ▸ ca)) && c₂.sameAs (Col.inr (a := a) (h ▸ cb))) ||
         (c₁.sameAs (Col.inr (a := a) (h ▸ cb)) && c₂.sameAs (Col.inl (b := b) (h ▸ ca))))
      | _, _ => false
    else false
  | _, _ => false

/-- Check whether `e` is a single equality between `Col.inl ca` and `Col.inr cb`
(in either order) at a type with `D.eqIsKeyEq t = true`. -/
abbrev isEquiPair {Γ : Ctx D} {a b : Schema D} {t : D.Ty}
    (ca : Col a t) (cb : Col b t) (e : Expr D (.row (a ++ b) :: Γ) D.boolTy) : Bool :=
  isEquiPairAny ca cb e

/-- Whether `e` (at any type `t'`) is a Boolean `TRUE` literal. -/
def Expr.isTrueLitAny {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Bool
  | t, .lit v =>
    if h : t = D.boolTy then
      match h ▸ v with
      | some b => D.toBool b
      | none => false
    else false
  | _, _ => false

/-- Check predicate `p` on every atomic top-level `.and` conjunct of `e` (structural,
allocation-free, unconstrained type index per `SPEC.md` §4.3). -/
def Expr.allConjuncts {Γ : Ctx D} (p : {t : D.Ty} → Expr D Γ t → Bool) :
    {t : D.Ty} → Expr D Γ t → Bool
  | _, .and e₁ e₂ => Expr.allConjuncts p e₁ && Expr.allConjuncts p e₂
  | _, e => p e

/-- Check whether predicate `p` holds on some atomic top-level `.and` conjunct of `e`. -/
def Expr.anyConjunct {Γ : Ctx D} (p : {t : D.Ty} → Expr D Γ t → Bool) :
    {t : D.Ty} → Expr D Γ t → Bool
  | _, .and e₁ e₂ => Expr.anyConjunct p e₁ || Expr.anyConjunct p e₂
  | _, e => p e

/-- Whether `e` is either `TRUE` or an exact equi-pair equality matching some
`(ca, cb)` pair in `(chCols, paCols)`. -/
def isFKPairOrTrue {Γ : Ctx D} {a b : Schema D} :
    {ks : Schema D} → Cols a ks → Cols b ks →
    {t' : D.Ty} → Expr D (.row (a ++ b) :: Γ) t' → Bool
  | _, .nil, .nil, _, e => e.isTrueLitAny
  | _, .cons ca cas, .cons cb cbs, _, e => isEquiPairAny ca cb e || isFKPairOrTrue cas cbs e

/-- Whether every `(ca, cb)` pair in `(chCols, paCols)` is matched by at least
one atomic `.and` conjunct of `c`. -/
def allFKPairsPresent {Γ : Ctx D} {a b : Schema D} :
    {ks : Schema D} → Cols a ks → Cols b ks → Expr D (.row (a ++ b) :: Γ) D.boolTy → Bool
  | _, .nil, .nil, _ => true
  | _, .cons ca cas, .cons cb cbs, c =>
    c.anyConjunct (isEquiPairAny ca cb) && allFKPairsPresent cas cbs c

/-- Check whether `c` is a conjunction (in any order or parenthesization, with
optional redundant `TRUE`s or duplicate conjuncts) whose atomic conjuncts match
exactly the pairs `(ca, cb)` in `(childCols, parentCols)` via `isEquiPair`. -/
def matchesExactFKCond {Γ : Ctx D} {a b : Schema D} {ks : Schema D}
    (chCols : Cols a ks) (paCols : Cols b ks)
    (c : Expr D (.row (a ++ b) :: Γ) D.boolTy) : Bool :=
  c.allConjuncts (isFKPairOrTrue chCols paCols) && allFKPairsPresent chCols paCols c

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
        if r.errorFree && c.errorFree then some (.project l es', .equiv)
        else if r.terminates && c.terminates then some (.project l es', .refinesRemoveErr)
        else none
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
matching condition `c` (and, when `requireUnique = true`, with `parentCols`
unique on `parent`). -/
def hasMatchingFK {Γ : Ctx D} (requireUnique : Bool) (C : List (Constraint D))
    (child parent : Table D)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy) : Bool :=
  C.any fun
    | .foreignKey ch pa chCols paCols =>
      if hch : ch = child then
        if hpa : pa = parent then
          let chCols' := hch ▸ chCols
          let paCols' := hpa ▸ paCols
          (!requireUnique || Constraint.tableHasUnique C parent paCols') &&
            chCols'.allP (Constraint.tableColNotNull C child) &&
            matchesExactFKCond chCols' paCols' c
        else false
      else false
    | _ => false

/-- Check whether `C` has a foreign key from `child` to `parent` that matches
condition `c`, with `parentCols` unique on `parent` and `childCols` non-`NULL`
on `child`. -/
abbrev hasEliminableFK {Γ : Ctx D} (C : List (Constraint D)) (child parent : Table D)
    (c : Expr D (.row (child.schema ++ parent.schema) :: Γ) D.boolTy) : Bool :=
  hasMatchingFK true C child parent c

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
        if hasMatchingFK false C child parent c then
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

/-! ## Semi/anti-join simplification and aggregate-over-unique-inner-join -/

/-- Drop `DISTINCT` from the right input of a `SEMI` or `ANTI` join when the join
condition statically respects keys, is deterministic, and Boolean keys are
injective: `l ⋉[c] δ(r) → l ⋉[c] r` and `l ▷[c] δ(r) → l ▷[c] r`. Certifies
`.equiv` (`semiAntiDropDistinct_sound`). -/
def semiAntiDropDistinct : Rule D
  | _, _, .join k l (.distinct r) c =>
    match k with
    | .semi =>
      if c.respectsKeys && c.deterministic && D.keyIsId D.boolTy then
        some (.join .semi l r c, .equiv)
      else none
    | .anti =>
      if c.respectsKeys && c.deterministic && D.keyIsId D.boolTy then
        some (.join .anti l r c, .equiv)
      else none
    | _ => none
  | _, _, _ => none

/-- Pull a projection out of the right input of a `SEMI` or `ANTI` join by
substituting the projected expressions into the join condition:
`l ⋉[c] π[es](r) → l ⋉[c[es]](r)` and `l ▷[c] π[es](r) → l ▷[c[es]](r)` when
`es` is statically error-free and deterministic. Certifies `.equiv`
(`semiAntiPullProjectRight_sound`). -/
def semiAntiPullProjectRight : Rule D
  | _, _, .join .semi l (.project (s := b₀) r es) c =>
    if es.errorFree && es.deterministic then
      some (.join (b := b₀) .semi l r (c.subst (Sub.ofRightExprs es)), .equiv)
    else none
  | _, _, .join .anti l (.project (s := b₀) r es) c =>
    if es.errorFree && es.deterministic then
      some (.join (b := b₀) .anti l r (c.subst (Sub.ofRightExprs es)), .equiv)
    else none
  | _, _, _ => none

/-- Pull a filter out of the right input of a `SEMI` or `ANTI` join into the
join condition: `l ⋉[c] σ[p](r) → l ⋉[c ∧ p'](r)` and
`l ▷[c] σ[p](r) → l ▷[c ∧ p'](r)` when `c` and `p` are statically error-free and
`p` is deterministic. Certifies `.equiv` (`semiAntiPullFilterRight_sound`). -/
def semiAntiPullFilterRight : Rule D
  | _, _, .join k l (.filter r p) c =>
    match k with
    | .semi =>
      if c.errorFree && p.errorFree && p.deterministic then
        some (.join .semi l r (.and c (p.rename (Ren.mapHead Col.inr))), .equiv)
      else none
    | .anti =>
      if c.errorFree && p.errorFree && p.deterministic then
        some (.join .anti l r (.and c (p.rename (Ren.mapHead Col.inr))), .equiv)
      else none
    | _ => none
  | _, _, _ => none

/-- Map a column list through `Col.dropRight`, returning `none` if any column
reads from the right schema `b`. -/
def Cols.dropRightOpt {a b : Schema D} : {ks : Schema D} → Cols (a ++ b) ks → Option (Cols a ks)
  | [], .nil => some .nil
  | _ :: _, .cons c cs =>
    (Col.dropRight c).bind fun c' => (Cols.dropRightOpt cs).map (.cons c')

/-- Map a `SortKey` through `Col.dropRight`. -/
def SortKey.dropRightOpt {a b : Schema D} (k : SortKey (a ++ b)) : Option (SortKey a) :=
  (Col.dropRight k.col).map fun c' => { k with col := c' }

/-- Map a list of `SortKey`s through `Col.dropRight`. -/
def SortKey.dropRightListOpt {a b : Schema D} : List (SortKey (a ++ b)) → Option (List (SortKey a))
  | [] => some []
  | k :: ks => (SortKey.dropRightOpt k).bind fun k' => (SortKey.dropRightListOpt ks).map (k' :: ·)

/-- Map a `Group` through `Col.dropRight`. -/
def Group.dropRightOpt {a b : Schema D} :
    {ks : Schema D} → Group (a ++ b) ks → Option (Group a ks)
  | [], .scalar => some .scalar
  | _, .keys cs => (Cols.dropRightOpt cs).map .keys

/-- Map an `AggCall` through `Col.dropRight`. -/
def AggCall.dropRightOpt {a b : Schema D} {r : D.Ty} (call : AggCall D (a ++ b) r) :
    Option (AggCall D a r) :=
  (Cols.dropRightOpt call.argCols).bind fun argCols' =>
    let fltOpt : Option (Option (Col a D.boolTy)) :=
      match call.filter with
      | none => some none
      | some f => (Col.dropRight f).map some
    fltOpt.bind fun flt' =>
      (SortKey.dropRightListOpt call.order).map fun ord' =>
        { args := call.args, op := call.op, argCols := argCols',
          distinct := call.distinct, filter := flt', order := ord' }

/-- Map an `AggCalls` list through `Col.dropRight`. -/
def AggCalls.dropRightOpt {a b : Schema D} :
    {rs : Schema D} → AggCalls D (a ++ b) rs → Option (AggCalls D a rs)
  | [], .nil => some .nil
  | _ :: _, .cons call calls =>
    (AggCall.dropRightOpt call).bind fun call' =>
      (AggCalls.dropRightOpt calls).map (.cons call')

/-- Convert an inner join directly beneath an `aggregate` into a semi-join when
every grouping key and aggregate call reads only left columns and the join
condition equates a unique key of the right input (under `C`, at `eqIsKeyEq`
types) to left columns: `γ[grp; aggs](l ⋈[c] r) → γ[grp'; aggs'](l ⋉[c] r)`.
Unconditionally certifies `.equiv` (`aggInnerJoinUniqueToSemi_sound`). -/
def aggInnerJoinUniqueToSemi (C : List (Constraint D)) : Rule D
  | _, _, .aggregate (.join .inner l r c) grp aggs =>
    match Group.dropRightOpt grp, AggCalls.dropRightOpt aggs with
    | some grp', some aggs' =>
      let rCols := extractEquiRightCols c
      if r.uniqueKeys C rCols.2 then
        some (.aggregate (.join .semi l r c) grp' aggs', .equiv)
      else none
    | _, _ => none
  | _, _, _ => none

/-- Lift a column of `a ++ d` into `(a ++ b) ++ d`, sending `a` to the outer-left
`a` and `d` to the right `d`. -/
def Col.liftLeftAssoc {a b d : Schema D} {t : D.Ty} (col : Col (a ++ d) t) :
    Col ((a ++ b) ++ d) t :=
  match col.split with
  | .inl ca => Col.inl (Col.inl ca)
  | .inr cd => Col.inr cd

/-- Pull a `SEMI` or `ANTI` join out of the left input of an inner join:
`(l ⋉[c₁] s) ⋈[c₂] r → (l ⋈[c₂] r) ⋉[c₁'] s` (and similarly for `▷`) when both
conditions are statically error-free and deterministic. Certifies `.equiv`
(`semiAntiPullJoinLeft_sound`). -/
def semiAntiPullJoinLeft : Rule D
  | _, _, .join .inner (.join .semi (a := a) (b := d) l s c₁) (b := b) r c₂ =>
    if c₁.errorFree && c₂.errorFree && c₁.deterministic && c₂.deterministic then
      some (.join .semi (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d)))), .equiv)
    else none
  | _, _, .join .inner (.join .anti (a := a) (b := d) l s c₁) (b := b) r c₂ =>
    if c₁.errorFree && c₂.errorFree && c₁.deterministic && c₂.deterministic then
      some (.join .anti (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.liftLeftAssoc (a := a) (b := b) (d := d)))), .equiv)
    else none
  | _, _, _ => none

/-- Pull a `SEMI` or `ANTI` join out of the right input of an inner join:
`l ⋈[c₂] (r ⋉[c₁] s) → (l ⋈[c₂] r) ⋉[c₁'] s` (and similarly for `▷`) when both
conditions are statically error-free and deterministic. Certifies `.equiv`
(`semiAntiPullJoinRight_sound`). -/
def semiAntiPullJoinRight : Rule D
  | _, _, .join .inner (a := a) l (.join .semi (a := b) (b := d) r s c₁) c₂ =>
    if c₁.errorFree && c₂.errorFree && c₁.deterministic && c₂.deterministic then
      some (.join .semi (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d)))), .equiv)
    else none
  | _, _, .join .inner (a := a) l (.join .anti (a := b) (b := d) r s c₁) c₂ =>
    if c₁.errorFree && c₂.errorFree && c₁.deterministic && c₂.deterministic then
      some (.join .anti (.join .inner l r c₂) s
        (c₁.rename (Ren.mapHead (Col.inrAssoc (a := a) (b := b) (c := d)))), .equiv)
    else none
  | _, _, _ => none

end Sqlemma
