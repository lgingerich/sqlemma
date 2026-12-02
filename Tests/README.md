# `Tests/`

Lean-side unit tests and proof-integrity checks, run via `lake test`.

## Files

- `Guards.lean` — compile-time `#guard` tests pinning `exec` and `execQ` on every Core construct, focusing on `NULL`s, duplicates, empty inputs, and runtime errors (which external SQL suites rarely exercise); each static analysis on an accepted case and a near miss, with what it accepts checked against `exec`; and each rewrite rule.
- `Runner.lean` — compile-time `#guard` tests pinning `Runner/` JSON decoding, type elaboration, error/unsupported responses, and the wire protocol (including `falsify` requests).
- `Falsify.lean` — `#guard` tests showing the falsification checker (`Runner/Falsify.lean`) reports false rules: a row-dropping rule tagged `equiv`, error removal and introduction under each relation, bag comparison (order, multiplicity, `NULL`), the row-limit skip, the general `pairs` form, and the registry.
- `AxiomCheck.lean` — compile-time metaprogram (`#check_sqlemma_axioms`) verifying that every declaration under `Sqlemma` depends only on Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`), rejecting `sorry` and custom axioms.
- `Main.lean` — the `lake test` executable; builds the test modules above and scans `Sqlemma/` and `Runner/` source files to reject forbidden escape hatches (`sorry`, `partial`, `unsafe`, `panic!`, `Mathlib`, etc.).
