# `Tests/`

Lean-side unit tests and proof-integrity checks, run via `lake test`.

## Files

- `Guards.lean` — compile-time `#guard` tests pinning `exec` and `execQ` on every Core construct, focusing on `NULL`s, duplicates, empty inputs, and runtime errors (which external SQL suites rarely exercise); each static analysis on an accepted case and a near miss, with what it accepts checked against `exec`; and each rewrite rule.
- `Runner.lean` — compile-time `#guard` tests pinning `Runner/` JSON decoding, type elaboration, error/unsupported responses, and the wire protocol (including `falsify` requests).
- `Falsify.lean` — `#guard` tests showing the falsification checker (`Runner/Falsify.lean`) reports false rules: a row-dropping rule tagged `equiv`, error removal and introduction under each relation, bag comparison (order, multiplicity, `NULL`), the row-limit skip, the general `pairs` form, and the registry.
- `Boolean.lean` — `#guard` tests of the Boolean laws (both sides under `exec` on every combination of `TRUE`, `FALSE`, `NULL` and an erroring operand; the conditional laws differ exactly when the original fails), of each Boolean rule (fires on a match, `none` on a near miss), and the pinned counterexamples to nearby non-laws.
- `Filter.lean` — `#guard` tests of the filter laws (both sides under `exec` on inputs with `NULL`s, duplicates, an empty input and a failing row; the conditional laws differ only where the original fails, and do remove an error), of each filter rule added with them (fires on a match, `none` on a near miss), and the pinned counterexamples to nearby non-laws.
- `FilterPush.lean` — `#guard` tests of the filter pushdown below `distinct` and `project` (both sides under `exec` on `NULL`s, duplicates, an empty input and a failing row; the `project` law differs only where the original fails), of its four rules (fire / near miss), of `Sub.ofExprs`, and the pinned non-laws: a predicate that does not respect keys on the case-insensitive `CI` dialect, and a projected expression that fails on a row the pushed filter rejects.
- `AxiomCheck.lean` — compile-time metaprogram (`#check_sqlemma_axioms`) verifying that every declaration under `Sqlemma` depends only on Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`), rejecting `sorry` and custom axioms.
- `Main.lean` — the `lake test` executable; builds the test modules above and scans `Sqlemma/` and `Runner/` source files to reject forbidden escape hatches (`sorry`, `partial`, `unsafe`, `panic!`, `Mathlib`, etc.).
