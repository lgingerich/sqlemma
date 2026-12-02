module

public import Sqlemma.Laws.Eval
public import Sqlemma.Rewrite.Union

/-!
# `UNION ALL` laws and rule soundness

Proves the `UNION ALL` laws of `SPEC.md` §12 step 6 and the soundness of the rules
of `Rewrite/Union.lean` (`SPEC.md` §6.5, §8.1): commutation (`union_comm`),
association (`union_assoc`) and the empty identity on either side
(`union_empty_right`, `union_empty_left`), each an unconditional equivalence.
Both inputs of a union are evaluated symmetrically (`Outcomes.both`), so each law
is a law of `Outcomes.both` and of bag addition. No law is stated for `UNION`
without `ALL`, the `DISTINCT` form of M2 (`SPEC.md` §2).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- The meaning of a `UNION ALL`: both inputs, added as bags. -/
private theorem eval_union (M : Model D) {Γ : Ctx D} {s : Schema D} (ρ : Valuation D Γ)
    (l r : Plan D Γ s) :
    eval M ρ (.setOp .union true l r) =
      Outcomes.both (eval M ρ l) (eval M ρ r) fun bl br => Outcomes.pure (bl + br) := by
  simp only [eval, ↓reduceIte]

/-- Commuting a `UNION ALL`, `l ∪ r → r ∪ l`, is unconditionally an equivalence
(`Equiv`): both inputs are evaluated either way, and bag addition commutes
(`SPEC.md` §6.5). -/
theorem union_comm {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (l r : Plan D Γ s) :
    Equiv C (.setOp .union true l r) (.setOp .union true r l) := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval_union, Outcomes.both_comm (eval M ρ r), add_comm]

/-- Reassociating a `UNION ALL`, `(a ∪ b) ∪ c → a ∪ (b ∪ c)`, is unconditionally an
equivalence (`Equiv`): every input is evaluated either way, and bag addition
associates (`SPEC.md` §6.5). -/
theorem union_assoc {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (a b c : Plan D Γ s) :
    Equiv C (.setOp .union true (.setOp .union true a b) c)
      (.setOp .union true a (.setOp .union true b c)) := by
  intro M _ ρ
  simp only [eval_union]
  exact Outcomes.Rel.both_assoc (eval_nonempty M ρ a) (eval_nonempty M ρ b) (eval_nonempty M ρ c)
    (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun x y z => by
      simp only [Outcomes.Rel, Outcomes.bind_pure, add_assoc]

/-- Dropping an empty right input of a `UNION ALL`, `p ∪ ∅ → p`, is
unconditionally an equivalence (`Equiv`): `∅` cannot fail and adds no row
(`SPEC.md` §6.5). -/
theorem union_empty_right {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Equiv C (.setOp .union true p (.values .nil)) p := by
  intro M _ ρ
  simp only [Outcomes.Rel, eval, evalRows, Outcomes.both_pure_right, add_zero]
  exact (Outcomes.bind_pure_self _).symm

/-- Dropping an empty left input of a `UNION ALL`, `∅ ∪ p → p`, is unconditionally
an equivalence (`Equiv`) (`SPEC.md` §6.5). -/
theorem union_empty_left {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D} (p : Plan D Γ s) :
    Equiv C (.setOp .union true (.values .nil) p) p :=
  Rel.trans (union_comm _ p) (union_empty_right p)

/-! ## Rule soundness -/

/-- Soundness of `unionComm` at `Equiv`. -/
theorem unionComm_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : unionComm p = some q) :
    Equiv C p q := by
  cases p with
  | setOp op all l r =>
    cases op with
    | union =>
      cases all with
      | true =>
        simp only [unionComm, Option.some.injEq] at h
        subst h
        exact union_comm l r
      | false => simp only [unionComm, reduceCtorEq] at h
  | _ => simp only [unionComm, reduceCtorEq] at h

/-- Soundness of `unionAssoc` at `Equiv`. -/
theorem unionAssoc_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : unionAssoc p = some q) :
    Equiv C p q := by
  cases p with
  | setOp op all l c =>
    cases op with
    | union =>
      cases all with
      | true =>
        cases l with
        | setOp op' all' a b =>
          cases op' with
          | union =>
            cases all' with
            | true =>
              simp only [unionAssoc, Option.some.injEq] at h
              subst h
              exact union_assoc a b c
            | false => simp only [unionAssoc, reduceCtorEq] at h
        | _ => simp only [unionAssoc, reduceCtorEq] at h
      | false => simp only [unionAssoc, reduceCtorEq] at h
  | _ => simp only [unionAssoc, reduceCtorEq] at h

/-- Soundness of `unionEmpty` at `Equiv`. -/
theorem unionEmpty_sound {C : List (Constraint D)} {Γ : Ctx D} {s : Schema D}
    {p q : Plan D Γ s} (h : unionEmpty p = some q) :
    Equiv C p q := by
  unfold unionEmpty at h
  split at h
  · cases h; exact union_empty_right _
  · cases h; exact union_empty_left _
  · cases h

/-! ## Non-vacuity examples -/

/-- Concrete example: `union_comm` on a base table and a filter of it. -/
example (t : Table D) (e : Expr D [.row t.schema] D.boolTy) :
    Equiv [] (.setOp .union true (.scan t) (.filter (.scan t) e))
      (.setOp .union true (.filter (.scan t) e) (.scan t)) :=
  union_comm (.scan t) (.filter (.scan t) e)

/-- Concrete example: `union_assoc` on any three closed plans of one schema. -/
example {s : Schema D} (t₁ t₂ t₃ : Plan D [] s) :
    Equiv [] (.setOp .union true (.setOp .union true t₁ t₂) t₃)
      (.setOp .union true t₁ (.setOp .union true t₂ t₃)) :=
  union_assoc t₁ t₂ t₃

/-- Concrete example: `union_empty_right` on a base table. -/
example (t : Table D) :
    Equiv (Γ := []) [] (.setOp .union true (.scan t) (.values .nil)) (.scan t) :=
  union_empty_right (.scan t)

/-- Concrete example: `union_empty_left` on a base table. -/
example (t : Table D) :
    Equiv (Γ := []) [] (.setOp .union true (.values .nil) (.scan t)) (.scan t) :=
  union_empty_left (.scan t)

end Sqlemma
