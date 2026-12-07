module

public import Sqlemma.Core.Dialect

/-!
# Contexts, variables and renamings

A context is a list of bindings, innermost first (`SPEC.md` §4.1). A row frame
binds one row: the current input row of an operator, or an outer query's row. A
relation frame binds a relation variable; it is unused before M3.

Variables are typed de Bruijn indices: `Var Γ t` picks a row frame of `Γ` and a
column of type `t` in it. Renamings (`Ren`) map variables to variables;
substitutions, which map variables to expressions, live in `Core/Subst.lean`
because they need the syntax.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- One entry of a context: a frame binding one row of schema `s`, or a relation
variable of schema `s` (bound by `letRel`, from M3). -/
inductive Binding (D : Dialect) where
  | row (s : Schema D)
  | rel (s : Schema D)

/-- A context: the bindings in scope, innermost first. -/
abbrev Ctx (D : Dialect) := List (Binding D)

/-- A typed position in a schema. -/
inductive Col {D : Dialect} : Schema D → D.Ty → Type where
  | here {t : D.Ty} {s : Schema D} : Col (t :: s) t
  | there {t u : D.Ty} {s : Schema D} : Col s t → Col (u :: s) t

/-- A list of columns of `s`, with types `ts`: a selection of columns. -/
inductive Cols {D : Dialect} (s : Schema D) : Schema D → Type where
  | nil : Cols s []
  | cons {t : D.Ty} {ts : Schema D} : Col s t → Cols s ts → Cols s (t :: ts)

/-- The column of `s` at position `i` of a column selection `cs`. -/
def Cols.get {s : Schema D} : {ts : Schema D} → {t : D.Ty} → Cols s ts → Col ts t → Col s t
  | _ :: _, _, .cons c _, .here => c
  | _ :: _, _, .cons _ cs, .there i => cs.get i

/-- A column of some enclosing row frame. -/
inductive Var {D : Dialect} : Ctx D → D.Ty → Type where
  | here {s : Schema D} {t : D.Ty} {Γ : Ctx D} : Col s t → Var (.row s :: Γ) t
  | there {b : Binding D} {t : D.Ty} {Γ : Ctx D} : Var Γ t → Var (b :: Γ) t

/-- A reference to a bound relation variable. -/
inductive RelVar {D : Dialect} : Ctx D → Schema D → Type where
  | here {s : Schema D} {Γ : Ctx D} : RelVar (.rel s :: Γ) s
  | there {b : Binding D} {s : Schema D} {Γ : Ctx D} : RelVar Γ s → RelVar (b :: Γ) s

namespace Col

/-- Embed a column of `a` into `a ++ b`. -/
def inl {a b : Schema D} {t : D.Ty} : Col a t → Col (a ++ b) t
  | .here => .here
  | .there c => .there (inl c)

/-- Embed a column of `b` into `a ++ b`. -/
def inr : {a b : Schema D} → {t : D.Ty} → Col b t → Col (a ++ b) t
  | [], _, _, c => c
  | _ :: _, _, _, c => .there (inr c)

/-- Determine whether a column of `a ++ b` lies in `a` or in `b`. -/
def split : {a b : Schema D} → {t : D.Ty} → Col (a ++ b) t → Sum (Col a t) (Col b t)
  | [], _, _, c => .inr c
  | _ :: _, _, _, .here => .inl .here
  | _ :: _, _, _, .there c =>
    match split c with
    | .inl ca => .inl (.there ca)
    | .inr cb => .inr cb

/-- Whether two columns of a schema are the same position. Their types then
agree, which is why the comparison is stated across types: it needs no equality
between them. -/
def sameAs : {s : Schema D} → {t u : D.Ty} → Col s t → Col s u → Bool
  | _, _, _, .here, .here => true
  | _, _, _, .there c, .there d => sameAs c d
  | _, _, _, _, _ => false

/-- Two columns at the same position have the same type. -/
theorem ty_eq_of_sameAs : {s : Schema D} → {t u : D.Ty} → (c : Col s t) → (d : Col s u) →
    c.sameAs d = true → t = u
  | _, _, _, .here, .here, _ => rfl
  | _, _, _, .there c, .there d, h => Col.ty_eq_of_sameAs c d h
  | _, _, _, .here, .there _, h => by simp only [Col.sameAs, Bool.false_eq_true] at h
  | _, _, _, .there _, .here, h => by simp only [Col.sameAs, Bool.false_eq_true] at h

/-- Two columns of one type at the same position are equal. -/
theorem eq_of_sameAs : {s : Schema D} → {t : D.Ty} → (c d : Col s t) →
    c.sameAs d = true → c = d
  | _, _, .here, .here, _ => rfl
  | _, _, .there c, .there d, h => congrArg Col.there (Col.eq_of_sameAs c d h)
  | _, _, .here, .there _, h => by simp only [Col.sameAs, Bool.false_eq_true] at h
  | _, _, .there _, .here, h => by simp only [Col.sameAs, Bool.false_eq_true] at h

/-- Swap the two halves of a concatenated schema: `a ++ b` to `b ++ a`. -/
def swap {a b : Schema D} {t : D.Ty} (c : Col (a ++ b) t) : Col (b ++ a) t :=
  match c.split with
  | .inl ca => Col.inr ca
  | .inr cb => Col.inl cb

/-- Embed a column of `a ++ b` into `a ++ (b ++ c)`. -/
def inlAssoc {a b c : Schema D} {t : D.Ty} (col : Col (a ++ b) t) : Col (a ++ (b ++ c)) t :=
  match col.split with
  | .inl ca => Col.inl ca
  | .inr cb => Col.inr (Col.inl cb)

/-- Embed a column of `b ++ c` into `(a ++ b) ++ c`. -/
def inrAssoc {a b c : Schema D} {t : D.Ty} (col : Col (b ++ c) t) : Col ((a ++ b) ++ c) t :=
  match col.split with
  | .inl cb => Col.inl (Col.inr cb)
  | .inr cc => Col.inr cc

/-- Partial column map from `(a ++ b) ++ c` to `b ++ c`, dropping columns of `a`. -/
def dropLeftAssoc {a b c : Schema D} {t : D.Ty} (col : Col ((a ++ b) ++ c) t) :
    Option (Col (b ++ c) t) :=
  match col.split with
  | .inl cab =>
    match cab.split with
    | .inl _ => none
    | .inr cb => some (Col.inl cb)
  | .inr cc => some (Col.inr cc)

/-- Partial column map from `a ++ (b ++ c)` to `a ++ b`, dropping columns of `c`. -/
def dropRightAssoc {a b c : Schema D} {t : D.Ty} (col : Col (a ++ (b ++ c)) t) :
    Option (Col (a ++ b) t) :=
  match col.split with
  | .inl ca => some (Col.inl ca)
  | .inr cbc =>
    match cbc.split with
    | .inl cb => some (Col.inr cb)
    | .inr _ => none

/-- Partial column map from `a ++ b` to `a`, dropping columns of `b`. -/
def dropRight {a b : Schema D} {t : D.Ty} (col : Col (a ++ b) t) : Option (Col a t) :=
  match col.split with
  | .inl ca => some ca
  | .inr _ => none

/-- Partial column map from `a ++ b` to `b`, dropping columns of `a`. -/
def dropLeft {a b : Schema D} {t : D.Ty} (col : Col (a ++ b) t) : Option (Col b t) :=
  match col.split with
  | .inl _ => none
  | .inr cb => some cb

/-- Splitting an `inl` column recovers the original column in the left half. -/
theorem split_inl {a b : Schema D} {t : D.Ty} :
    (c : Col a t) → (Col.inl (b := b) c).split = .inl c
  | .here => rfl
  | .there c => by simp only [Col.inl, Col.split, split_inl c]

/-- Splitting an `inr` column recovers the original column in the right half. -/
theorem split_inr : {a b : Schema D} → {t : D.Ty} →
    (c : Col b t) → (Col.inr (a := a) c).split = .inr c
  | [], _, _, _ => rfl
  | _ :: _, _, _, c => by simp only [Col.inr, Col.split, split_inr c]

/-- A column whose `split` lands in the left half is `Col.inl` of that column. -/
theorem eq_inl_of_split : {a b : Schema D} → {t : D.Ty} →
    (c : Col (a ++ b) t) → {ca : Col a t} → c.split = .inl ca → Col.inl ca = c
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, _, .here, _, h => by cases h; rfl
  | _ :: _, _, _, .there c, _, h => by
    simp only [Col.split] at h
    cases hs : c.split with
    | inl ca' =>
      rw [hs] at h
      cases h
      exact congrArg Col.there (eq_inl_of_split c hs)
    | inr cb' =>
      rw [hs] at h
      cases h

/-- A column whose `split` lands in the right half is `Col.inr` of that column. -/
theorem eq_inr_of_split : {a b : Schema D} → {t : D.Ty} →
    (c : Col (a ++ b) t) → {cb : Col b t} → c.split = .inr cb → Col.inr cb = c
  | [], _, _, _, _, h => by cases h; rfl
  | _ :: _, _, _, .here, _, h => by cases h
  | _ :: _, _, _, .there c, _, h => by
    simp only [Col.split] at h
    cases hs : c.split with
    | inl ca' =>
      rw [hs] at h
      cases h
    | inr cb' =>
      rw [hs] at h
      cases h
      exact congrArg Col.there (eq_inr_of_split c hs)

/-- `Col.inl` is a right inverse of `Col.dropRight`. -/
theorem inl_of_dropRight {a b : Schema D} {t : D.Ty} (col : Col (a ++ b) t) {col' : Col a t}
    (h : col.dropRight = some col') : Col.inl col' = col := by
  simp only [dropRight] at h
  cases hs : col.split with
  | inl ca => simp only [hs, Option.some.injEq] at h; subst h; exact eq_inl_of_split col hs
  | inr _ => simp only [hs, reduceCtorEq] at h

/-- `Col.inr` is a right inverse of `Col.dropLeft`. -/
theorem inr_of_dropLeft {a b : Schema D} {t : D.Ty} (col : Col (a ++ b) t) {col' : Col b t}
    (h : col.dropLeft = some col') : Col.inr col' = col := by
  simp only [dropLeft] at h
  cases hs : col.split with
  | inl _ => simp only [hs, reduceCtorEq] at h
  | inr cb => simp only [hs, Option.some.injEq] at h; subst h; exact eq_inr_of_split col hs

/-- `Col.inrAssoc` is a right inverse of `Col.dropLeftAssoc`. -/
theorem inrAssoc_of_dropLeftAssoc {a b c : Schema D} {t : D.Ty}
    (col : Col ((a ++ b) ++ c) t) {col' : Col (b ++ c) t}
    (h : col.dropLeftAssoc = some col') : col'.inrAssoc = col := by
  simp only [dropLeftAssoc] at h
  cases h1 : col.split with
  | inl cab =>
    simp only [h1] at h
    cases h2 : cab.split with
    | inl _ => simp only [h2] at h; cases h
    | inr cb =>
      simp only [h2] at h
      cases h
      simp only [inrAssoc, split_inl, eq_inr_of_split cab h2, eq_inl_of_split col h1]
  | inr cc =>
    simp only [h1] at h
    cases h
    simp only [inrAssoc, split_inr, eq_inr_of_split col h1]

/-- `Col.inlAssoc` is a right inverse of `Col.dropRightAssoc`. -/
theorem inlAssoc_of_dropRightAssoc {a b c : Schema D} {t : D.Ty}
    (col : Col (a ++ (b ++ c)) t) {col' : Col (a ++ b) t}
    (h : col.dropRightAssoc = some col') : col'.inlAssoc = col := by
  simp only [dropRightAssoc] at h
  cases h1 : col.split with
  | inl ca =>
    simp only [h1] at h
    cases h
    simp only [inlAssoc, split_inl, eq_inl_of_split col h1]
  | inr cbc =>
    simp only [h1] at h
    cases h2 : cbc.split with
    | inl cb =>
      simp only [h2] at h
      cases h
      simp only [inlAssoc, split_inr, eq_inl_of_split cbc h2, eq_inr_of_split col h1]
    | inr _ => simp only [h2] at h; cases h

end Col

namespace Cols

/-- Apply a column map to every column in a selection. -/
def map {s s' : Schema D} (f : {t : D.Ty} → Col s t → Col s' t) :
    {ts : Schema D} → Cols s ts → Cols s' ts
  | [], .nil => .nil
  | _ :: _, .cons c cs => .cons (f c) (map f cs)

/-- The identity column selection, selecting every column of `s` in order. -/
def id : (s : Schema D) → Cols s s
  | [] => .nil
  | _ :: s => .cons .here ((id s).map .there)

/-- Concatenate two column selections from the same source schema. -/
def append {s a b : Schema D} : Cols s a → Cols s b → Cols s (a ++ b)
  | .nil, cs₂ => cs₂
  | .cons c cs₁, cs₂ => .cons c (append cs₁ cs₂)

/-- Select `a ++ b` from `b ++ a`, restoring the original column order after
commuting an inner join. -/
def swap (a b : Schema D) : Cols (b ++ a) (a ++ b) :=
  append ((id a).map Col.inr) ((id b).map Col.inl)

/-- Select `(a ++ b) ++ c` from `a ++ (b ++ c)`, restoring the left-associated
column layout after right-associating an inner join. -/
def assocRight (a b c : Schema D) : Cols (a ++ (b ++ c)) ((a ++ b) ++ c) :=
  append
    (append ((id a).map Col.inl) ((id b).map fun col => Col.inr (Col.inl col)))
    ((id c).map fun col => Col.inr (Col.inr col))

/-- Select `a ++ (b ++ c)` from `(a ++ b) ++ c`, restoring the right-associated
column layout after left-associating an inner join. -/
def assocLeft (a b c : Schema D) : Cols ((a ++ b) ++ c) (a ++ (b ++ c)) :=
  append
    ((id a).map fun col => Col.inl (Col.inl col))
    (append ((id b).map fun col => Col.inl (Col.inr col)) ((id c).map Col.inr))

/-- Whether a selection contains a column: some entry is the same position
(`Col.sameAs`), so the comparison needs no equality between types. -/
def contains {s : Schema D} : {ts : Schema D} → Cols s ts → {t : D.Ty} → Col s t → Bool
  | [], .nil, _, _ => false
  | _ :: _, .cons d ds, _, c => d.sameAs c || contains ds c

/-- Whether two selections pick the same positions in the same order. Stated
across types, as `Col.sameAs` is: equal answers then force equal types. -/
def sameAs {s : Schema D} : {ts us : Schema D} → Cols s ts → Cols s us → Bool
  | [], [], .nil, .nil => true
  | _ :: _, _ :: _, .cons c cs, .cons d ds => c.sameAs d && sameAs cs ds
  | _, _, _, _ => false

/-- Two selections of one type that pick the same positions are equal. -/
theorem eq_of_sameAs {s : Schema D} : {ts : Schema D} → (cs ds : Cols s ts) →
    cs.sameAs ds = true → cs = ds
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons c cs, .cons d ds, h => by
    -- `Cols.sameAs` has no equation lemmas (its catch-all overlaps indexed patterns);
    -- the step is definitional.
    have h' : (c.sameAs d && cs.sameAs ds) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Col.eq_of_sameAs c d h'.1, Cols.eq_of_sameAs cs ds h'.2]

end Cols

namespace Row

/-- The value of a row at a column. -/
def get : {s : Schema D} → {t : D.Ty} → Row D s → Col s t → Option (D.Val t)
  | _ :: _, _, .cons x _, .here => x
  | _ :: _, _, .cons _ xs, .there c => get xs c

/-- A row that is `NULL` at a column is `NULL` at every column `Col.sameAs` it. -/
theorem get_eq_none_of_sameAs : {s : Schema D} → {t u : D.Ty} → (r : Row D s) →
    (c : Col s t) → (i : Col s u) → c.sameAs i = true → r.get i = none → r.get c = none
  | _, _, _, .cons _ _, .here, .here, _, h => h
  | _, _, _, .cons _ xs, .there c, .there i, hs, h => get_eq_none_of_sameAs xs c i hs h
  | _, _, _, .cons _ _, .here, .there _, hs, _ => by cases hs
  | _, _, _, .cons _ _, .there _, .here, hs, _ => by cases hs

/-- The values of a row at a list of columns. -/
def select {s : Schema D} : {ts : Schema D} → Row D s → Cols s ts → Row D ts
  | [], _, .nil => .nil
  | _ :: _, r, .cons c cs => .cons (r.get c) (select r cs)

/-- Reading column `i` of `r.select cs` is reading `cs.get i` from `r`. -/
theorem get_select {s : Schema D} (r : Row D s) :
    {ts : Schema D} → {t : D.Ty} → (cs : Cols s ts) → (i : Col ts t) →
    (r.select cs).get i = r.get (cs.get i)
  | _ :: _, _, .cons _ _, .here => rfl
  | _ :: _, _, .cons _ cs, .there i => get_select r cs i

/-- Split a row of schema `a ++ b` into its `a` prefix and `b` suffix. -/
def split : {a b : Schema D} → Row D (a ++ b) → Row D a × Row D b
  | [], _, r => (.nil, r)
  | _ :: _, _, .cons x xs =>
    let p := split xs
    (.cons x p.1, p.2)

/-- Appending the two halves of `Row.split r` recovers `r`. -/
theorem append_split : {a b : Schema D} → (r : Row D (a ++ b)) →
    Row.append (split r).1 (split r).2 = r
  | [], _, _ => rfl
  | _ :: _, _, .cons x xs => by
    simp only [split, Row.append, HList.append, append_split xs]

/-- Splitting an appended row recovers the two original rows. -/
theorem split_append : {a b : Schema D} → (x : Row D a) → (y : Row D b) →
    split (Row.append x y) = (x, y)
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons x xs, y => by
    simp only [Row.append, HList.append, split, split_append xs y]

/-- Looking up an `inl` column in an appended row reads from the left row. -/
theorem get_append_inl {a b : Schema D} {t : D.Ty} :
    (x : Row D a) → (y : Row D b) → (c : Col a t) →
    (Row.append x y).get (Col.inl c) = x.get c
  | .cons _ _, _, .here => rfl
  | .cons _ xs, y, .there c => get_append_inl xs y c

/-- Looking up an `inr` column in an appended row reads from the right row. -/
theorem get_append_inr : {a b : Schema D} → {t : D.Ty} →
    (x : Row D a) → (y : Row D b) → (c : Col b t) →
    (Row.append x y).get (Col.inr c) = y.get c
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, _, .cons _ xs, y, c => get_append_inr xs y c

/-- Every column of `Row.nulls s` is `NULL`. -/
theorem get_nulls : {s : Schema D} → {t : D.Ty} → (c : Col s t) →
    (Row.nulls s).get c = none
  | _ :: _, _, .here => rfl
  | _ :: _, _, .there c => get_nulls c

/-- Looking up a swapped column in `y ++ x` agrees with looking up the original
column in `x ++ y`. -/
theorem get_append_swap {a b : Schema D} {t : D.Ty} (x : Row D a) (y : Row D b)
    (c : Col (a ++ b) t) :
    (Row.append y x).get (Col.swap c) = (Row.append x y).get c := by
  simp only [Col.swap]
  cases h : c.split with
  | inl ca =>
    rw [← Col.eq_inl_of_split c h, get_append_inr, get_append_inl]
  | inr cb =>
    rw [← Col.eq_inr_of_split c h, get_append_inl, get_append_inr]

/-- Looking up `Col.inlAssoc c` in `x ++ (y ++ z)` reads `c` from `x ++ y`. -/
theorem get_append_inlAssoc {a b c : Schema D} {t : D.Ty}
    (x : Row D a) (y : Row D b) (z : Row D c) (col : Col (a ++ b) t) :
    (Row.append x (Row.append y z)).get (Col.inlAssoc col) = (Row.append x y).get col := by
  simp only [Col.inlAssoc]
  cases h : col.split with
  | inl ca =>
    rw [← Col.eq_inl_of_split col h, get_append_inl, get_append_inl]
  | inr cb =>
    rw [← Col.eq_inr_of_split col h, get_append_inr, get_append_inl, get_append_inr]

/-- Looking up `Col.inrAssoc c` in `(x ++ y) ++ z` reads `c` from `y ++ z`. -/
theorem get_append_inrAssoc {a b c : Schema D} {t : D.Ty}
    (x : Row D a) (y : Row D b) (z : Row D c) (col : Col (b ++ c) t) :
    (Row.append (Row.append x y) z).get (Col.inrAssoc col) = (Row.append y z).get col := by
  simp only [Col.inrAssoc]
  cases h : col.split with
  | inl cb =>
    rw [← Col.eq_inl_of_split col h, get_append_inl, get_append_inr, get_append_inl]
  | inr cc =>
    rw [← Col.eq_inr_of_split col h, get_append_inr, get_append_inr]

/-- Selecting mapped columns from `r'` equals selecting the original columns
from `r` whenever `r'` agrees with `r` along the column map `f`. -/
theorem select_map_eq {s s' : Schema D} (r : Row D s) (r' : Row D s')
    (f : {t : D.Ty} → Col s t → Col s' t)
    (h : ∀ {t : D.Ty} (c : Col s t), r'.get (f c) = r.get c) :
    {ts : Schema D} → (cs : Cols s ts) → r'.select (cs.map f) = r.select cs
  | [], .nil => rfl
  | _ :: _, .cons c cs => by
    simp only [Cols.map, select, h c, select_map_eq r r' f h cs]

/-- Selecting the identity column list returns the row unchanged. -/
theorem select_id : {s : Schema D} → (r : Row D s) → r.select (Cols.id s) = r
  | [], .nil => rfl
  | _ :: _, .cons x xs => by
    simp only [Cols.id, select, get]
    rw [select_map_eq xs (.cons x xs) .there (fun _ => rfl), select_id xs]

/-- Selecting the left row's columns of an appended row returns the left row. -/
theorem select_id_inl {a b : Schema D} (x : Row D a) (y : Row D b) :
    (Row.append x y).select ((Cols.id a).map (Col.inl (b := b))) = x := by
  rw [select_map_eq x (Row.append x y) Col.inl (fun c => get_append_inl x y c), select_id]

/-- Selecting a concatenated column list produces the concatenation of the
selected rows. -/
theorem select_append {s a b : Schema D} (r : Row D s) :
    (cs₁ : Cols s a) → (cs₂ : Cols s b) →
    r.select (Cols.append cs₁ cs₂) = Row.append (r.select cs₁) (r.select cs₂)
  | .nil, _ => rfl
  | .cons c cs₁, cs₂ => by
    simp only [Cols.append, select, Row.append, HList.append, select_append r cs₁ cs₂]

/-- Applying `Cols.swap` to `y ++ x` recovers `x ++ y`. -/
theorem select_swap {a b : Schema D} (x : Row D a) (y : Row D b) :
    (Row.append y x).select (Cols.swap a b) = Row.append x y := by
  simp only [Cols.swap, select_append]
  rw [select_map_eq x (Row.append y x) Col.inr (fun c => get_append_inr y x c),
    select_map_eq y (Row.append y x) Col.inl (fun c => get_append_inl y x c),
    select_id, select_id]

/-- Applying `Cols.assocRight` to `x ++ (y ++ z)` recovers `(x ++ y) ++ z`. -/
theorem select_assocRight {a b c : Schema D} (x : Row D a) (y : Row D b) (z : Row D c) :
    (Row.append x (Row.append y z)).select (Cols.assocRight a b c) =
      Row.append (Row.append x y) z := by
  simp only [Cols.assocRight, select_append]
  rw [select_map_eq x _ Col.inl (fun col => get_append_inl x (Row.append y z) col),
    select_map_eq y _ (fun col => Col.inr (Col.inl col))
      (fun col => by rw [get_append_inr, get_append_inl]),
    select_map_eq z _ (fun col => Col.inr (Col.inr col))
      (fun col => by rw [get_append_inr, get_append_inr]),
    select_id, select_id, select_id]

/-- Applying `Cols.assocLeft` to `(x ++ y) ++ z` recovers `x ++ (y ++ z)`. -/
theorem select_assocLeft {a b c : Schema D} (x : Row D a) (y : Row D b) (z : Row D c) :
    (Row.append (Row.append x y) z).select (Cols.assocLeft a b c) =
      Row.append x (Row.append y z) := by
  simp only [Cols.assocLeft, select_append]
  rw [select_map_eq x _ (fun col => Col.inl (Col.inl col))
      (fun col => by rw [get_append_inl, get_append_inl]),
    select_map_eq y _ (fun col => Col.inl (Col.inr col))
      (fun col => by rw [get_append_inl, get_append_inr]),
    select_map_eq z _ Col.inr (fun col => get_append_inr (Row.append x y) z col),
    select_id, select_id, select_id]

end Row

/-- What a context's bindings stand for during evaluation: a row for each row
frame and a list of rows, read as a bag, for each relation variable. -/
inductive Valuation (D : Dialect) : Ctx D → Type where
  | nil : Valuation D []
  | row {s : Schema D} {Γ : Ctx D} : Row D s → Valuation D Γ → Valuation D (.row s :: Γ)
  | rel {s : Schema D} {Γ : Ctx D} : List (Row D s) → Valuation D Γ → Valuation D (.rel s :: Γ)

/-- The value a valuation gives a variable. -/
def Valuation.lookup {t : D.Ty} : {Γ : Ctx D} → Valuation D Γ → Var Γ t → Option (D.Val t)
  | _, .row r _, .here c => r.get c
  | _, .row _ ρ, .there v => lookup ρ v
  | _, .rel _ ρ, .there v => lookup ρ v

/-- The rows a valuation binds to a relation variable. -/
def Valuation.lookupRel {s : Schema D} : {Γ : Ctx D} → Valuation D Γ → RelVar Γ s → List (Row D s)
  | _, .rel xs _, .here => xs
  | _, .row _ ρ, .there v => lookupRel ρ v
  | _, .rel _ ρ, .there v => lookupRel ρ v

/-- A renaming from `Γ` to `Γ'`: variables to variables and relation variables to
relation variables, preserving types. -/
@[ext]
structure Ren (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Var Γ' t
  rel : {s : Schema D} → RelVar Γ s → RelVar Γ' s

namespace Ren

/-- The identity renaming. -/
def id (Γ : Ctx D) : Ren Γ Γ where
  var v := v
  rel r := r

/-- Composition: first `ρ₁`, then `ρ₂`. -/
def comp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ₂ : Ren Γ₂ Γ₃) (ρ₁ : Ren Γ₁ Γ₂) : Ren Γ₁ Γ₃ where
  var v := ρ₂.var (ρ₁.var v)
  rel r := ρ₂.rel (ρ₁.rel r)

/-- Weakening: the renaming that skips a new innermost binding `b`. -/
def weaken (Γ : Ctx D) (b : Binding D) : Ren Γ (b :: Γ) where
  var v := .there v
  rel r := .there r

/-- The variable part of `lift`. -/
def liftVar {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') :
    {b : Binding D} → {t : D.Ty} → Var (b :: Γ) t → Var (b :: Γ') t
  | _, _, .here c => .here c
  | _, _, .there v => .there (ρ.var v)

/-- The relation-variable part of `lift`. -/
def liftRel {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') :
    {b : Binding D} → {s : Schema D} → RelVar (b :: Γ) s → RelVar (b :: Γ') s
  | _, _, .here => .here
  | _, _, .there r => .there (ρ.rel r)

/-- Extend a renaming under a binder: the new innermost binding maps to itself. -/
def lift {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (b : Binding D) : Ren (b :: Γ) (b :: Γ') where
  var v := ρ.liftVar v
  rel r := ρ.liftRel r

/-- Map columns of the innermost row frame while leaving outer bindings unchanged. -/
def mapHead {s s' : Schema D} {Γ : Ctx D} (f : {t : D.Ty} → Col s t → Col s' t) :
    Ren (.row s :: Γ) (.row s' :: Γ) where
  var
    | .here c => .here (f c)
    | .there v => .there v
  rel
    | .there r => .there r

/-- Read two innermost row frames, a row of schema `b` inside a row of schema `a`,
as the one frame of their concatenation `a ++ b`: a column of the inner frame
becomes a right column, a column of the outer one a left column, and outer
bindings are unchanged. This is how a subquery's predicate, over the subquery's
row and the row of the operator that holds it, becomes the condition of a
dependent join over the joined row. -/
def merge {a b : Schema D} {Γ : Ctx D} : Ren (.row b :: .row a :: Γ) (.row (a ++ b) :: Γ) where
  var
    | .here c => .here (Col.inr (a := a) c)
    | .there (.here c) => .here (Col.inl (b := b) c)
    | .there (.there v) => .there v
  rel
    | .there (.there r) => .there r

/-- Lifting the identity gives the identity. -/
theorem lift_id (Γ : Ctx D) (b : Binding D) : (Ren.id Γ).lift b = Ren.id (b :: Γ) := by
  ext t v <;> cases v <;> rfl

/-- Lifting commutes with composition. -/
theorem lift_comp {Γ₁ Γ₂ Γ₃ : Ctx D} (ρ₂ : Ren Γ₂ Γ₃) (ρ₁ : Ren Γ₁ Γ₂) (b : Binding D) :
    (ρ₂.comp ρ₁).lift b = (ρ₂.lift b).comp (ρ₁.lift b) := by
  ext t v <;> cases v <;> rfl

/-- Weakening after a renaming is the lifted renaming after weakening. -/
theorem weaken_comp {Γ Γ' : Ctx D} (ρ : Ren Γ Γ') (b : Binding D) :
    (Ren.weaken Γ' b).comp ρ = (ρ.lift b).comp (Ren.weaken Γ b) := rfl

end Ren

/-- A partial renaming: variables that have no image make the renaming fail.
`strengthen` is the partial renaming that drops the innermost binding. -/
structure PRen (Γ Γ' : Ctx D) where
  var : {t : D.Ty} → Var Γ t → Option (Var Γ' t)
  rel : {s : Schema D} → RelVar Γ s → Option (RelVar Γ' s)

namespace PRen

/-- The partial renaming that drops the innermost binding `b`: it is undefined on
the variables of `b` and strips one `there` from every other variable. -/
def drop (Γ : Ctx D) (b : Binding D) : PRen (b :: Γ) Γ where
  var
    | .here _ => none
    | .there v => some v
  rel
    | .here => none
    | .there r => some r

/-- Extend a partial renaming under a binder: the new innermost binding maps to itself. -/
def lift {Γ Γ' : Ctx D} (ρ : PRen Γ Γ') (b : Binding D) : PRen (b :: Γ) (b :: Γ') where
  var
    | .here c => some (.here c)
    | .there v => (ρ.var v).map .there
  rel
    | .here => some .here
    | .there r => (ρ.rel r).map .there

/-- Partially map columns of the innermost row frame while leaving outer bindings unchanged. -/
def mapHead {s s' : Schema D} {Γ : Ctx D} (f : {t : D.Ty} → Col s t → Option (Col s' t)) :
    PRen (.row s :: Γ) (.row s' :: Γ) where
  var
    | .here c => (f c).map .here
    | .there v => some (.there v)
  rel
    | .there r => some (.there r)

/-- `ρ` undoes the renaming `ι`: it maps every image of `ι` back to its source. -/
structure LeftInv {Γ Γ' : Ctx D} (ρ : PRen Γ' Γ) (ι : Ren Γ Γ') : Prop where
  var : ∀ {t : D.Ty} (v : Var Γ t), ρ.var (ι.var v) = some v
  rel : ∀ {s : Schema D} (r : RelVar Γ s), ρ.rel (ι.rel r) = some r

/-- Whatever `ρ` maps, `ι` maps back: `ι` is a section of `ρ` on `ρ`'s domain. -/
structure RightInv {Γ Γ' : Ctx D} (ρ : PRen Γ' Γ) (ι : Ren Γ Γ') : Prop where
  var : ∀ {t : D.Ty} (v : Var Γ' t) (w : Var Γ t), ρ.var v = some w → ι.var w = v
  rel : ∀ {s : Schema D} (r : RelVar Γ' s) (q : RelVar Γ s), ρ.rel r = some q → ι.rel q = r

theorem drop_leftInv (Γ : Ctx D) (b : Binding D) :
    LeftInv (PRen.drop Γ b) (Ren.weaken Γ b) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem drop_rightInv (Γ : Ctx D) (b : Binding D) :
    RightInv (PRen.drop Γ b) (Ren.weaken Γ b) where
  var v w h := by
    cases v with
    | here => cases h
    | there v => cases h; rfl
  rel r q h := by
    cases r with
    | here => cases h
    | there r => cases h; rfl

/-- `Ren.mapHead g` is a right inverse of `PRen.mapHead f` whenever `g` is a
right inverse of `f` on columns. -/
theorem mapHead_rightInv {s s' : Schema D} {Γ : Ctx D}
    {f : {t : D.Ty} → Col s' t → Option (Col s t)}
    {g : {t : D.Ty} → Col s t → Col s' t}
    (hg : ∀ {t : D.Ty} (c : Col s' t) (c' : Col s t), f c = some c' → g c' = c) :
    RightInv (PRen.mapHead (Γ := Γ) f) (Ren.mapHead (Γ := Γ) g) where
  var v w hv := by
    cases v with
    | here c =>
      simp only [PRen.mapHead, Option.map_eq_some_iff] at hv
      obtain ⟨c', hc', rfl⟩ := hv
      simp only [Ren.mapHead, hg c c' hc']
    | there v =>
      cases hv
      rfl
  rel r q hr := by
    cases r with
    | there r =>
      cases hr
      rfl

theorem LeftInv.lift {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : LeftInv ρ ι)
    (b : Binding D) : LeftInv (ρ.lift b) (ι.lift b) where
  var v := by
    cases v with
    | here => rfl
    | there v => simp only [PRen.lift, Ren.lift, Ren.liftVar, h.var, Option.map_some]
  rel r := by
    cases r with
    | here => rfl
    | there r => simp only [PRen.lift, Ren.lift, Ren.liftRel, h.rel, Option.map_some]

theorem RightInv.lift {Γ Γ' : Ctx D} {ρ : PRen Γ' Γ} {ι : Ren Γ Γ'} (h : RightInv ρ ι)
    (b : Binding D) : RightInv (ρ.lift b) (ι.lift b) where
  var v w hv := by
    cases v with
    | here => cases hv; rfl
    | there v =>
      simp only [PRen.lift, Option.map_eq_some_iff] at hv
      obtain ⟨w', hw', rfl⟩ := hv
      simp only [Ren.lift, Ren.liftVar, h.var v w' hw']
  rel r q hr := by
    cases r with
    | here => cases hr; rfl
    | there r =>
      simp only [PRen.lift, Option.map_eq_some_iff] at hr
      obtain ⟨q', hq', rfl⟩ := hr
      simp only [Ren.lift, Ren.liftRel, h.rel r q' hq']

end PRen

end Sqlemma
