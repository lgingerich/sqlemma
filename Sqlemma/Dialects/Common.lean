module

public import Sqlemma.Core.Dialect

/-!
# Shared dialect compute helpers

Pure compute helpers shared across concrete SQL dialects (`Postgres`, `DataFusion`):
exact bit-pattern `DecidableEq` on `Float`/`Float32`, lexicographic `C`-collation text
comparison, ASCII case conversion, strict operator lifters, and single-column aggregate
accumulators (`SPEC.md` §5, §11).
-/

@[expose] public section

namespace Sqlemma

namespace Dialects

/-- Decidable identity on IEEE-754 `Float` via `Float.toBits` (exact bit-pattern
equality, distinguishing `-0.0` from `+0.0`). -/
def floatDecEq (x y : Float) : Decidable (x = y) :=
  if h : x.toBits = y.toBits then
    isTrue (by
      cases x with | ofModel mx =>
      cases y with | ofModel my =>
      cases mx; cases my
      simp only [Float.toBits] at h
      subst h; rfl)
  else
    isFalse (fun heq => h (congrArg Float.toBits heq))

/-- Decidable identity on IEEE-754 `Float32` via `Float32.toBits` (exact bit-pattern
equality, distinguishing `-0.0` from `+0.0`). -/
def float32DecEq (x y : Float32) : Decidable (x = y) :=
  if h : x.toBits = y.toBits then
    isTrue (by
      cases x with | ofModel mx =>
      cases y with | ofModel my =>
      cases mx; cases my
      simp only [Float32.toBits] at h
      subst h; rfl)
  else
    isFalse (fun heq => h (congrArg Float32.toBits heq))

/-- Lexicographic comparison of character lists by Unicode scalar value (`C` collation). -/
def cmpText : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | c :: cs, d :: ds => (compare c.val d.val).then (cmpText cs ds)

/-- Map ASCII lowercase `'a'..'z'` to `'A'..'Z'` (`C` collation). -/
def asciiUpperChar (c : Char) : Char :=
  if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- Map ASCII uppercase `'A'..'Z'` to `'a'..'z'` (`C` collation). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Convert ASCII lowercase letters to uppercase (`'a'..'z' → 'A'..'Z'`). -/
def asciiUpper (s : String) : String :=
  String.ofList (s.toList.map asciiUpperChar)

/-- Convert ASCII uppercase letters to lowercase (`'A'..'Z' → 'a'..'z'`). -/
def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- Apply a strict unary function: `NULL` if the argument is `NULL`. -/
def strict1 {Ty : Type} {Val : Ty → Type} {a r : Ty}
    (f : Val a → Except Unit (Option (Val r))) :
    HList (fun t => Option (Val t)) [a] → Except Unit (Option (Val r))
  | .cons (some x) .nil => f x
  | .cons none .nil => .ok none

/-- Apply a strict binary function: `NULL` if either argument is `NULL`. -/
def strict2 {Ty : Type} {Val : Ty → Type} {a b r : Ty}
    (f : Val a → Val b → Except Unit (Option (Val r))) :
    HList (fun t => Option (Val t)) [a, b] → Except Unit (Option (Val r))
  | .cons (some x) (.cons (some y) .nil) => f x y
  | _ => .ok none

/-- Apply a strict ternary function: `NULL` if any argument is `NULL`. -/
def strict3 {Ty : Type} {Val : Ty → Type} {a b c r : Ty}
    (f : Val a → Val b → Val c → Except Unit (Option (Val r))) :
    HList (fun t => Option (Val t)) [a, b, c] → Except Unit (Option (Val r))
  | .cons (some x) (.cons (some y) (.cons (some z) .nil)) => f x y z
  | _ => .ok none

/-- Count non-`NULL` values in a single-column argument list. -/
def countNonNull {Ty : Type} {Val : Ty → Type} {t : Ty} :
    List (HList (fun t => Option (Val t)) [t]) → Nat
  | [] => 0
  | .cons none .nil :: xs => countNonNull xs
  | .cons (some _) .nil :: xs => countNonNull xs + 1

/-- Exact integer sum and non-`NULL` count of integer-valued single-column arguments. -/
def sumCountInt {Ty : Type} {Val : Ty → Type} {t : Ty} (toInt : Val t → Int) :
    List (HList (fun t => Option (Val t)) [t]) → Int × Nat
  | [] => (0, 0)
  | .cons none .nil :: xs => sumCountInt toInt xs
  | .cons (some x) .nil :: xs =>
    let (s, n) := sumCountInt toInt xs
    (toInt x + s, n + 1)

/-- Fold non-`NULL` values of a single-column argument list with `pick`. -/
def foldNonNull {Ty : Type} {Val : Ty → Type} {t : Ty} (pick : Val t → Val t → Val t) :
    List (HList (fun t => Option (Val t)) [t]) → Option (Val t)
  | [] => none
  | .cons none .nil :: xs => foldNonNull pick xs
  | .cons (some x) .nil :: xs =>
    match foldNonNull pick xs with
    | none => some x
    | some y => some (pick x y)

end Dialects

end Sqlemma
