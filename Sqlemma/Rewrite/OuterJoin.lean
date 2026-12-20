module

public import Sqlemma.Analyses.Static
public import Sqlemma.Rewrite.Rule

/-!
# Outer join simplification rewrite rules

Computable rewrite rules that narrow an outer join under a null-rejecting filter
(`SPEC.md` §6.5, §8.1, §12):

* `leftJoinToInner`: `σ[e](l ⟕[c] r) → σ[e](l ⋈[c] r)` when `e` rejects `NULL`
  on some right column (`Col.inr cb`). Certifies `.equiv` when `e` is statically
  error-free, and `.refinesRemoveErr` otherwise (unmatched left rows padded with
  right `NULL`s are no longer evaluated by `e`, which can remove an error in `e`).
* `fullJoinToLeft`: `σ[e](l ⟗[c] r) → σ[e](l ⟕[c] r)` when `e` rejects `NULL`
  on some left column (`Col.inl ca`). Certifies `.equiv` when `e` is statically
  error-free, and `.refinesRemoveErr` otherwise.

Soundness proofs live in `Laws/OuterJoin.lean`.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-- Whether predicate `f` holds for some column in selection `cs`. -/
def Cols.anyP {s : Schema D} (f : {t : D.Ty} → Col s t → Bool) :
    {ks : Schema D} → Cols s ks → Bool
  | _, .nil => false
  | _, .cons c cs => f c || cs.anyP f

/-- Narrow `σ[e](l ⟕[c] r)` to `σ[e](l ⋈[c] r)` when `e` rejects a `NULL` in
some right column (`Col.inr cb`). Certifies `.equiv` when `e` is statically
error-free, and `.refinesRemoveErr` otherwise (`leftJoinToInner_sound`): an
unmatched left row padded with right `NULL`s can never satisfy `e`, though an
erroring `e` could fail on the padded row in the `LEFT JOIN`. -/
def leftJoinToInner : Rule D
  | _, _, .filter (.join .left (a := a) (b := b) l r c) e =>
    if (Cols.id b).anyP (fun cb => e.nullRejects (Col.inr (a := a) cb)) then
      if e.errorFree then some (.filter (.join .inner l r c) e, .equiv)
      else if e.terminates then some (.filter (.join .inner l r c) e, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

/-- Narrow `σ[e](l ⟗[c] r)` to `σ[e](l ⟕[c] r)` when `e` rejects a `NULL` in
some left column (`Col.inl ca`). Certifies `.equiv` when `e` is statically
error-free, `.refinesRemoveErr` when `e` is statically terminating, and returns
`none` otherwise (`fullJoinToLeft_sound`). -/
def fullJoinToLeft : Rule D
  | _, _, .filter (.join .full (a := a) (b := b) l r c) e =>
    if (Cols.id a).anyP (fun ca => e.nullRejects (Col.inl (b := b) ca)) then
      if e.errorFree then some (.filter (.join .left l r c) e, .equiv)
      else if e.terminates then some (.filter (.join .left l r c) e, .refinesRemoveErr)
      else none
    else none
  | _, _, _ => none

end Sqlemma
