module

public import Sqlemma.Core.Lawful

/-!
# Truth values in a lawful dialect

`truthOf` reads a dialect's Boolean value as `TRUE`, `FALSE` or `NULL`, and
`ofTruth` writes one back (`Core/Dialect.lean`). In a lawful dialect the two are
inverse (`LawfulDialect.toBool_ofBool`, `LawfulDialect.ofBool_toBool`); these are
the forms the laws and the analysis proofs rewrite with. The Kleene connectives on
truth values need no lawfulness, and their algebra sits beside their definitions
in `Core/Dialect.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- `truthOf (ofTruth v) = v` for any lawful dialect. -/
theorem truthOf_ofTruth [LawfulDialect D] (v : Option Bool) :
    truthOf (D := D) (ofTruth v) = v := by
  cases v with
  | none => rfl
  | some b => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.toBool_ofBool]

/-- `ofTruth (truthOf x) = x` for any lawful dialect. -/
theorem ofTruth_truthOf [LawfulDialect D] (x : Option (D.Val D.boolTy)) :
    ofTruth (truthOf x) = x := by
  cases x with
  | none => rfl
  | some v => simp only [truthOf, ofTruth, Option.map_some, LawfulDialect.ofBool_toBool]

/-- The truth value of the literal `D.ofBool b` is `b`. -/
theorem truthOf_ofBool [LawfulDialect D] (b : Bool) : truthOf (some (D.ofBool b)) = some b := by
  simp only [truthOf, Option.map_some, LawfulDialect.toBool_ofBool]

end Sqlemma
