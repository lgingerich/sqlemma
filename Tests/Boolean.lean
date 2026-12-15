import Sqlemma.Rewrite.Boolean
import Tests.Guards

/-!
# `#guard` tests of the Boolean laws and rules

For each law of `Laws/Boolean.lean`, both sides are evaluated with `exec` on
every combination of `TRUE`, `FALSE`, `NULL` and an erroring operand in each
position; a law that is `Equiv` only under a side condition is shown to differ
exactly when the original fails. Each rule of `Rewrite/Boolean.lean` is shown
to fire on a match, agreeing with `exec` and returning the strongest certified
`Guarantee`, and to return `none` on a near miss.

The non-laws that explain the shape of the list are pinned as counterexamples.
-/

namespace Sqlemma.Tests.Boolean

open Sqlemma.Tests

/-! ## Helpers -/

/-- A closed Boolean expression. -/
abbrev B := Expr P [] .bool
/-- A closed integer expression. -/
abbrev I := Expr P [] .int

/-- `TRUE`, `FALSE`, `NULL` and an expression that fails. -/
def bools : List B := [bool true, bool false, null .bool, boomB]

/-- `1`, `NULL` and an expression that fails. -/
def ints : List I := [int 1, null .int, boom]

/-- The two sides of a unary law agree under `exec` on every operand. -/
def agree1 {t : Postgres.Ty} (xs : List (Expr P [] t)) {u : Postgres.Ty}
    (lhs rhs : Expr P [] t → Expr P [] u) : Bool :=
  xs.all fun x => runE (lhs x) == runE (rhs x)

/-- The two sides of a binary law agree under `exec` on every pair of operands. -/
def agree2 {t : Postgres.Ty} (xs : List (Expr P [] t)) {u : Postgres.Ty}
    (lhs rhs : Expr P [] t → Expr P [] t → Expr P [] u) : Bool :=
  xs.all fun x => xs.all fun y => runE (lhs x y) == runE (rhs x y)

/-- The two sides of a ternary law agree under `exec` on every triple of operands. -/
def agree3 {t : Postgres.Ty} (xs : List (Expr P [] t)) {u : Postgres.Ty}
    (lhs rhs : Expr P [] t → Expr P [] t → Expr P [] t → Expr P [] u) : Bool :=
  xs.all fun x => xs.all fun y => xs.all fun z => runE (lhs x y z) == runE (rhs x y z)

/-- On every operand, the two sides of a unary law differ exactly when the
original fails, and the original does fail on some operand: the law holds at
`RefinesRemoveErr` and not at `Equiv`. -/
def differOnError {t : Postgres.Ty} (xs : List (Expr P [] t)) {u : Postgres.Ty}
    (lhs rhs : Expr P [] t → Expr P [] u) : Bool :=
  (xs.all fun x => (runE (lhs x) != runE (rhs x)) == (runE (lhs x)).isNone) &&
    xs.any fun x => (runE (lhs x)).isNone

/-- What a rule makes of an expression, evaluated, paired with its certified
guarantee; `none` if it does not fire. -/
def fires {t : Postgres.Ty} (r : ExprRule P) (e : Expr P [] t) :
    Option (Option (List (List String)) × Guarantee) :=
  (r e).map fun (e', g) => (runE e', g)

def T : B := bool true
def F : B := bool false
def N : B := null .bool

/-! ## Commutativity, associativity, idempotence -/

#guard agree2 bools (fun a b => .and a b) (fun a b => .and b a)
#guard agree2 bools (fun a b => .or a b) (fun a b => .or b a)
#guard agree3 bools (fun a b c => .and (.and a b) c) (fun a b c => .and a (.and b c))
#guard agree3 bools (fun a b c => .or (.or a b) c) (fun a b c => .or a (.or b c))
#guard agree1 bools (fun a => .and a a) id
#guard agree1 bools (fun a => .or a a) id

-- `andComm`, `orComm`, `andAssoc`, `orAssoc`: fire and agree; near misses.
#guard fires andComm (.and N F) = some (runE (.and N F), .equiv)
#guard fires andComm (.or N F) = none
#guard fires orComm (.or N T) = some (runE (.or N T), .equiv)
#guard fires orComm (.and N T) = none
#guard fires andAssoc (.and (.and T N) F) = some (runE (.and (.and T N) F), .equiv)
#guard fires andAssoc (.and T (.and N F)) = none
#guard fires orAssoc (.or (.or F N) T) = some (runE (.or (.or F N) T), .equiv)
#guard fires orAssoc (.or F (.or N T)) = none
#guard fires orAssoc (.or (.and F N) T) = none

/-! ## Negation -/

#guard agree2 bools (fun a b => .not (.and a b)) (fun a b => .or (.not a) (.not b))
#guard agree2 bools (fun a b => .not (.or a b)) (fun a b => .and (.not a) (.not b))
#guard agree1 bools (fun a => .not (.not a)) id

#guard fires notAnd (.not (.and T N)) = some (runE (.not (.and T N)), .equiv)
#guard fires notAnd (.not (.or T N)) = none
#guard fires notOr (.not (.or F N)) = some (runE (.not (.or F N)), .equiv)
#guard fires notOr (.not (.and F N)) = none
#guard fires notNot (.not (.not N)) = some (some [["NULL"]], .equiv)
#guard fires notNot (.not N) = none
-- The rule fires on an erroring operand too, and keeps the error.
#guard fires notNot (.not (.not boomB)) = some (none, .equiv)

/-! ## Units and zeros -/

#guard agree1 bools (fun a => .and a T) id
#guard agree1 bools (fun a => .and T a) id
#guard agree1 bools (fun a => .or a F) id
#guard agree1 bools (fun a => .or F a) id
-- Zeros: `Equiv` on an operand that cannot fail, and differ exactly on the one that does.
#guard agree1 (bools.take 3) (fun a => .and a F) (fun _ => F)
#guard agree1 (bools.take 3) (fun a => .and F a) (fun _ => F)
#guard agree1 (bools.take 3) (fun a => .or a T) (fun _ => T)
#guard agree1 (bools.take 3) (fun a => .or T a) (fun _ => T)
#guard differOnError bools (fun a => .and a F) (fun _ => F)
#guard differOnError bools (fun a => .and F a) (fun _ => F)
#guard differOnError bools (fun a => .or a T) (fun _ => T)
#guard differOnError bools (fun a => .or T a) (fun _ => T)

-- `andTrue`, `orFalse`: either side; near misses on the other literals.
#guard fires andTrue (.and N T) = some (some [["NULL"]], .equiv)
#guard fires andTrue (.and T boomB) = some (none, .equiv)
#guard fires andTrue (.and N F) = none
#guard fires andTrue (.and N N) = none
#guard fires andTrue (.or N T) = none
#guard fires orFalse (.or N F) = some (some [["NULL"]], .equiv)
#guard fires orFalse (.or F T) = some (some [["true"]], .equiv)
#guard fires orFalse (.or N T) = none
-- `andFalse`, `orTrue`: `.equiv` when the dropped operand cannot fail, `.refinesRemoveErr` when it can.
#guard fires andFalse (.and N F) = some (some [["false"]], .equiv)
#guard fires andFalse (.and F N) = some (some [["false"]], .equiv)
#guard fires andFalse (.and F boomB) = some (some [["false"]], .refinesRemoveErr)
#guard fires andFalse (.and boomB F) = some (some [["false"]], .refinesRemoveErr)
#guard fires andFalse (.and N T) = none
#guard fires orTrue (.or N T) = some (some [["true"]], .equiv)
#guard fires orTrue (.or T N) = some (some [["true"]], .equiv)
#guard fires orTrue (.or boomB T) = some (some [["true"]], .refinesRemoveErr)
#guard fires orTrue (.or T boomB) = some (some [["true"]], .refinesRemoveErr)
#guard fires orTrue (.or N F) = none

/-! ## `CASE` -/

#guard agree2 ints (fun a b => .ite T a b) (fun a _ => a)
#guard agree2 ints (fun a b => .ite F a b) (fun _ b => b)
#guard agree2 ints (fun a b => .ite N a b) (fun _ b => b)
-- `ite_self`: `Equiv` when the condition cannot fail, and differ exactly when it does.
#guard bools.all fun c => agree1 ints (fun a => .ite c a a) id || c.errorFree = false
#guard (ints.take 2).all fun a => differOnError bools (fun c => .ite c a a) (fun _ => a)
-- A failing branch fails on both sides.
#guard agree1 bools (fun c => .ite c boom boom) (fun _ => boom)

#guard fires iteLit (.ite T (int 1) boom) = some (some [["1"]], .equiv)
#guard fires iteLit (.ite F boom (int 2)) = some (some [["2"]], .equiv)
#guard fires iteLit (.ite N boom (int 3)) = some (some [["3"]], .equiv)
#guard fires iteLit (.ite (.not T) (int 1) (int 2)) = none

/-! ## `COALESCE` -/

#guard agree1 ints (fun b => .coalesce (null .int) b) id
#guard agree1 ints (fun a => .coalesce a (null .int)) id
#guard agree1 ints (fun a => .coalesce a a) id
#guard agree3 ints (fun a b c => .coalesce (.coalesce a b) c) (fun a b c => .coalesce a (.coalesce b c))
-- A non-`NULL` first operand: the second is never evaluated, so it may fail.
#guard agree1 [int 1, boom] (fun a => .coalesce a boom) id
#guard agree1 [int 1, boom] (fun a => .coalesce a (null .int)) id

#guard fires coalesceNull (.coalesce (null .int) boom) = some (none, .equiv)
#guard fires coalesceNull (.coalesce (int 1) (null .int)) = some (some [["1"]], .equiv)
#guard fires coalesceNull (.coalesce (int 1) (int 2)) = none
#guard fires coalesceAssoc (.coalesce (.coalesce (null .int) (null .int)) (int 3)) =
  some (some [["3"]], .equiv)
#guard fires coalesceAssoc (.coalesce (null .int) (.coalesce (null .int) (int 3))) = none
#guard fires coalesceNotNull (.coalesce (int 1) boom) = some (some [["1"]], .equiv)
#guard fires coalesceNotNull (.coalesce (.isNull boom) (bool true)) = some (none, .equiv)
#guard fires coalesceNotNull (.coalesce (null .int) (int 1)) = none
-- Ceiling: no column is known to be non-`NULL`, so the rule does not fire on one.
#guard (coalesceNotNull (.coalesce (c0 : Expr P [.row [.int]] .int) (int 1))).isNone

/-! ## `IS NULL` of a non-`NULL` expression -/

/-- Expressions that are never `NULL`: a literal, `IS NULL`, `COALESCE` with a
non-`NULL` default, and two that fail. -/
def nonNullInts : List I := [int 1, .coalesce (null .int) (int 2), .coalesce boom (int 1), boom]

#guard agree1 (nonNullInts.take 2) (fun a => .isNull a) (fun _ => F)
#guard differOnError nonNullInts (fun a => .isNull a) (fun _ => F)

#guard fires isNullNotNull (.isNull (int 1)) = some (some [["false"]], .equiv)
#guard fires isNullNotNull (.isNull (.coalesce (null .int) (int 2))) = some (some [["false"]], .equiv)
#guard fires isNullNotNull (.isNull (.coalesce boom (int 1))) = some (some [["false"]], .refinesRemoveErr)
#guard fires isNullNotNull (.isNull (null .int)) = none
-- Ceiling: `1 / 0` is never `NULL`, but `Expr.notNull` does not see it.
#guard fires isNullNotNull (.isNull boom) = none

/-! ## `andSwap` and `orSwap` -/

#guard fires andSwap (.and T (.and F N)) = some (some [["false"]], .equiv)
#guard fires andSwap (.and (.and T F) N) = none
#guard fires andSwap (.and T F) = none
#guard fires orSwap (.or F (.or T N)) = some (some [["true"]], .equiv)
#guard fires orSwap (.or (.or F T) N) = none
#guard fires orSwap (.or F T) = none

#guard fires eqComm (.eq (int 1) (int 2)) = some (some [["false"]], .equiv)
#guard fires eqComm (.eq (int 1) (null .int)) = some (some [["NULL"]], .equiv)
#guard fires eqComm (.notDistinct (int 1) (int 2)) = none
#guard fires notDistinctComm (.notDistinct (int 1) (null .int)) = some (some [["false"]], .equiv)
#guard fires notDistinctComm (.notDistinct (null .int) (null .int)) = some (some [["true"]], .equiv)
#guard fires notDistinctComm (.eq (int 1) (int 2)) = none

/-! ## Non-laws

Each candidate below is false; the counterexample is pinned so that the list of
laws keeps its shape. -/

-- `a AND FALSE → FALSE` is not `Equiv` when `a` fails: the original fails.
#guard runE (.and boomB F) = none
#guard runE F = some [["false"]]
-- `CASE WHEN NOT c THEN a ELSE b END → CASE WHEN c THEN b ELSE a END` is false when `c`
-- is `NULL`: both take their `ELSE` branch.
#guard runE (.ite (.not N) (int 1) (int 2)) = some [["2"]]
#guard runE (.ite N (int 2) (int 1)) = some [["1"]]
-- `a AND NULL → NULL` is false when `a` is `FALSE`.
#guard runE (.and F N) = some [["false"]]
#guard runE N = some [["NULL"]]
-- `a IS NULL → FALSE` is not `Equiv` for a non-`NULL` `a` that fails, even one the
-- static check accepts.
#guard (Expr.coalesce boom (int 1) : I).notNull (fun _ => false)
#guard runE (.isNull (.coalesce boom (int 1) : I)) = none
#guard runE (.isNull boom) = none

end Sqlemma.Tests.Boolean
