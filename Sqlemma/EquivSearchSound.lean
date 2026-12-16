module

public import Sqlemma.EquivSearch
public import Sqlemma.NormalizeSound

/-!
# Soundness of verified bidirectional equivalence search

Proves `checkEquivWithTrace_sound`: whenever `checkEquivWithTrace C fuel p q`
returns `.equal`, `Equiv C p q` holds. The proof does not depend on the search
heuristic at all — it relies solely on `normalize_sound` (fast path) and
`verifyTrace_sound` (search path).
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Soundness of `checkEquivWithTrace`: whenever it certifies `.equal`, the two
plans are semantically equivalent under `C`. -/
theorem checkEquivWithTrace_sound [LawfulDialect D] {C : List (Constraint D)} {fuel : Nat}
    {Γ : Ctx D} {s : Schema D} {p q : Plan D Γ s}
    (h : (checkEquivWithTrace C fuel p q).result = .equal) :
    Equiv C p q := by
  unfold checkEquivWithTrace at h
  dsimp only at h
  split at h
  · rename_i heq
    have hp : Equiv C p (normalize C .equiv fuel p).1 := normalize_sound p
    have hq : Equiv C q (normalize C .equiv fuel q).1 := normalize_sound q
    have heq' : (normalize C .equiv fuel p).1 = (normalize C .equiv fuel q).1 :=
      beq_iff_eq.mp heq
    rw [heq'] at hp
    exact fun M hM ρ => (hp M hM ρ).trans (hq M hM ρ).symm
  · split at h
    · rename_i heq₁
      split at h
      · rename_i hv
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        have hp : Equiv C p _ := verifyTrace_sound hv.1
        have hq : Equiv C q _ := verifyTrace_sound hv.2
        have heq₁' := beq_iff_eq.mp heq₁
        rw [heq₁'] at hp
        exact fun M hM ρ => (hp M hM ρ).trans (hq M hM ρ).symm
      · cases h
    · split at h
      · rename_i mid traceA traceB _
        split at h
        · rename_i hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          have hp : Equiv C p mid := verifyTrace_sound hv.1
          have hq : Equiv C q mid := verifyTrace_sound hv.2
          exact fun M hM ρ => (hp M hM ρ).trans (hq M hM ρ).symm
        · cases h
      · cases h

end Sqlemma
