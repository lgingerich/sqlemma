module

public import Sqlemma.Core.Lawful
public import Sqlemma.Dialects.Postgres
import Sqlemma.Analyses.ErrorFreeSound
import Sqlemma.Analyses.KeysSound
import Sqlemma.Laws.FilterPush

/-!
# Lawfulness of the `Postgres` dialect

Proves `LawfulDialect Postgres` (`SPEC.md` §5, §12), and instantiates at `Postgres`
the laws and analyses whose non-vacuity examples need a dialect flag to hold: the
polymorphic modules that state them import no dialect. The imports of
`Analyses/ErrorFreeSound.lean`, `Analyses/KeysSound.lean` and
`Laws/FilterPush.lean` serve only those examples and are not re-exported.
-/

@[expose] public section

namespace Sqlemma

namespace Postgres

private theorem cmpText_swap : ∀ (xs ys : List Char), (cmpText xs ys).swap = cmpText ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, d :: ds => by
    simp only [cmpText, Ordering.swap_then, cmpText_swap cs ds]
    congr 1
    exact (Std.OrientedOrd.eq_swap (a := d.val) (b := c.val)).symm

private theorem cmpText_le_trans : ∀ (xs ys zs : List Char),
    cmpText xs ys ≠ .gt → cmpText ys zs ≠ .gt → cmpText xs zs ≠ .gt
  | [], [], [], _, _ => by intro h; cases h
  | [], [], _ :: _, _, _ => by intro h; cases h
  | [], _ :: _, [], _, hyz => absurd rfl hyz
  | [], _ :: _, _ :: _, _, _ => by intro h; cases h
  | _ :: _, [], _, hxy, _ => absurd rfl hxy
  | _ :: _, _ :: _, [], _, hyz => absurd rfl hyz
  | c :: cs, d :: ds, e :: es, hxy, hyz => by
    simp only [cmpText] at hxy hyz ⊢
    cases hcd : compare c.val d.val <;> cases hde : compare d.val e.val
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_trans (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_of_lt_of_eq (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · rw [hde] at hyz; exact absurd rfl hyz
    · have hce : compare c.val e.val = .lt :=
        Std.TransCmp.lt_of_eq_of_lt (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hce]; intro h; cases h
    · have hce : compare c.val e.val = .eq :=
        Std.TransCmp.eq_trans (cmp := fun x y : UInt32 => compare x y) hcd hde
      rw [hcd] at hxy; rw [hde] at hyz; rw [hce]
      exact cmpText_le_trans cs ds es hxy hyz
    · rw [hde] at hyz; exact absurd rfl hyz
    · rw [hcd] at hxy; exact absurd rfl hxy
    · rw [hcd] at hxy; exact absurd rfl hxy
    · rw [hcd] at hxy; exact absurd rfl hxy

private theorem compareInt_le_trans (a b c : Int)
    (hab : compare a b ≠ .gt) (hbc : compare b c ≠ .gt) : compare a c ≠ .gt := by
  have hab' : (compare a b).isLE := by
    cases h : compare a b
    · rfl
    · rfl
    · exact absurd h hab
  have hbc' : (compare b c).isLE := by
    cases h : compare b c
    · rfl
    · rfl
    · exact absurd h hbc
  have hac' := Std.TransCmp.isLE_trans (cmp := fun x y : Int => compare x y) hab' hbc'
  intro hgt
  rw [hgt] at hac'
  cases hac'

private theorem cmp_swap (t : Ty) (x y : Val t) : (cmp t x y).swap = cmp t y x := by
  cases t with
  | int => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | text => exact cmpText_swap x.toList y.toList
  | bool => cases x <;> cases y <;> rfl
  | int4 => exact (Std.OrientedOrd.eq_swap (a := y.toInt) (b := x.toInt)).symm
  | real => exact (Std.OrientedOrd.eq_swap (a := realOrderKey y) (b := realOrderKey x)).symm

private theorem cmp_le_trans (t : Ty) (x y z : Val t) :
    cmp t x y ≠ .gt → cmp t y z ≠ .gt → cmp t x z ≠ .gt := by
  cases t with
  | int => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | text => exact cmpText_le_trans x.toList y.toList z.toList
  | bool => cases x <;> cases y <;> cases z <;> decide
  | int4 => exact compareInt_le_trans x.toInt y.toInt z.toInt
  | real => exact compareInt_le_trans (realOrderKey x) (realOrderKey y) (realOrderKey z)

private theorem strict1_of_hasNull {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (xs : Args [a]) (h : Row.hasNull (D := Postgres) xs = true) :
    strict1 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => rfl
      | some _ => cases h

private theorem strict1_ne_error {a r : Ty}
    (f : Val a → Except Unit (Option (Val r)))
    (hf : ∀ x, f x ≠ .error ()) (xs : Args [a]) :
    strict1 f xs ≠ .error () := by
  cases xs with
  | cons x xs =>
    cases xs with
    | nil =>
      cases x with
      | none => intro h; cases h
      | some x => exact hf x

private theorem strict2_of_hasNull {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r)))
    (xs : Args [a, b]) (h : Row.hasNull (D := Postgres) xs = true) :
    strict2 f xs = .ok none := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons y xs =>
      cases xs with
      | nil =>
        cases x with
        | none => rfl
        | some x =>
          cases y with
          | none => rfl
          | some y => cases h

private theorem strict2_ne_error {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r)))
    (hf : ∀ x y, f x y ≠ .error ()) (xs : Args [a, b]) :
    strict2 f xs ≠ .error () := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons y xs =>
      cases xs with
      | nil =>
        cases x with
        | none => intro h; cases h
        | some x =>
          cases y with
          | none => intro h; cases h
          | some y => exact hf x y

private theorem opStrict_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (_ : opStrict f = true) (env : Unit) (xs : Args args)
    (h : Row.hasNull (D := Postgres) xs = true) :
    evalOp env f xs = .ok none := by
  cases f with
  | pos | pos4 | posR =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | none => rfl
        | some _ => cases h
  | neg | neg4 | negR | int4ToInt | int4ToReal | intToReal | intToInt4 | realToInt4 | realToInt =>
    exact strict1_of_hasNull _ xs h
  | add | sub | mul | div | mod
  | add4 | sub4 | mul4 | div4 | mod4
  | addR | subR | mulR | divR
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_of_hasNull _ xs h

private theorem opErrorFree_spec {args : List Ty} {ret : Ty} (f : Op args ret)
    (hf : opErrorFree f = true) (env : Unit) (xs : Args args) :
    evalOp env f xs ≠ .error () := by
  cases f with
  | neg | add | sub | mul | div | mod
  | neg4 | add4 | sub4 | mul4 | div4 | mod4
  | addR | subR | mulR | divR
  | intToInt4 | realToInt4 | realToInt => cases hf
  | pos | pos4 | posR =>
    cases xs with
    | cons x xs =>
      cases xs with
      | nil => intro h; cases h
  | negR | int4ToInt | int4ToReal | intToReal =>
    exact strict1_ne_error _ (fun _ h => by cases h) xs
  | lt _ | le _ | gt _ | ge _ | ne _ | concat =>
    exact strict2_ne_error _ (fun _ _ h => by cases h) xs

private theorem keyIsId_spec (t : Ty) (ht : keyIsId t = true) (x y : Val t)
    (h : gkey t x = gkey t y) : x = y := by
  cases t with
  | int | text | bool | int4 => exact h
  | real => cases ht

end Postgres

/-- `Postgres` satisfies every Core `LawfulDialect` obligation. -/
instance : LawfulDialect Postgres where
  toBool_ofBool _ := rfl
  ofBool_toBool _ := rfl
  cmp_swap := Postgres.cmp_swap
  cmp_le_trans := Postgres.cmp_le_trans
  opStrict_spec := Postgres.opStrict_spec
  opErrorFree_spec := Postgres.opErrorFree_spec
  eqIsKeyEq_spec _ _ _ _ := rfl
  keyIsId_spec := Postgres.keyIsId_spec

/-! ## Non-vacuity examples at `Postgres`

Each needs a flag that a polymorphic dialect need not have; at `Postgres` the flag
is computed, so the examples discharge it by `rfl`. -/

/-- A base table `t` with one integer column `a`, for the examples. -/
private abbrev intTable : Table Postgres := ⟨"t", [.int]⟩

/-- The predicate `a = 1` on a row of `intTable`. -/
private abbrev aIsOne : Expr Postgres [.row [.int]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (1 : Int64)))

/-- Concrete example of `Expr.errorFree_sound`: `a = 1` cannot fail, since `=` at
`int` is key equality (`eqIsKeyEq`). -/
example : Expr.ErrorFree [] aIsOne := Expr.errorFree_sound rfl

/-- Concrete example of `filter_push_distinct_equiv`: `σ[a = 1](δ(t))` and `δ(σ[a = 1](t))`
are equivalent, since `a = 1` respects keys (`respectsKeys`, from `eqIsKeyEq`) and
Boolean keys are injective (`keyIsId boolTy`). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan intTable)) aIsOne)
    (.distinct (.filter (.scan intTable) aIsOne)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

/-- A base table `r` with one `real` column `x`, for the example. -/
private abbrev realTable : Table Postgres := ⟨"r", [.real]⟩

/-- The predicate `x = 0.0` on a row of `realTable`. -/
private abbrev xIsZero : Expr Postgres [.row [.real]] Postgres.boolTy :=
  .eq (.var (.here .here)) (.lit (some (0.0 : Float)))

/-- Concrete example at `real`: `x = 0.0` still respects keys (`eqIsKeyEq .real = true`),
even though `keyIsId .real = false` (`-0.0` and `+0.0` share a grouping key). -/
example : Equiv (Γ := []) [] (.filter (.distinct (.scan realTable)) xIsZero)
    (.distinct (.filter (.scan realTable) xIsZero)) :=
  filter_push_distinct_equiv _ _ (Expr.respectsKeys_sound rfl) rfl

end Sqlemma
