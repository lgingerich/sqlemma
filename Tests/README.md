# `Tests/`

Lean-side unit tests and proof-integrity checks, run via `lake test` (`SPEC.md` §13).

- Compile-time `#guard` suites pinning `exec` / `execQ` (especially `NULL`s, duplicates, empty inputs, and runtime errors), static analyses, rewrite rules, counterexamples to nearby non-laws, `Runner/` JSON decoding and wire protocol, and the falsification harness.
- `RegistrySound.lean` — machine-checked proof (`registry_probes_sound`) tying every probe in `Runner.Falsify.Registry.probes` to the `_sound` theorems in `Laws/`.
- `AxiomCheck.lean` — compile-time verification (`#check_sqlemma_axioms`) that every declaration in `SqlemmaRuntime` and `SqlemmaProofs` uses only Lean's three standard axioms.
- `Main.lean` — the `sqlemma-test` driver enforcing layer hygiene, umbrella coverage, and escape-hatch scanning; parallel external kernel replay (`leanchecker`) is orchestrated by the `test` script in `lakefile.lean`.
