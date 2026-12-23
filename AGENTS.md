# AGENTS.md

Read `SPEC.md` before non-trivial changes. Priority: soundness, then a small trusted base, then proofs that stay maintainable.

Lean checks proofs, not statements. A green build says nothing about whether a theorem states what it should, or whether the semantics models SQL. Most rules below guard those two things.

## Workflow & Behavior
- **Scope:** Work only on the current milestone's constructs (`SPEC.md` §2, §12). Stay in scope; note unrelated follow-ups instead of making them. Pre-1.0: breaking internal/public API changes are fine.
- **Small increments & doc hygiene:** Work in small chunks and commit per verified increment; delete completed temporary audit/plan `.md` files in the final commit.
- **`SPEC.md` is the plan:** If the work shows the spec is wrong or unworkable, think critically about the optimal fix and update `SPEC.md` in the same change; never diverge silently.
- **Autonomous judgment, high scrutiny:** Do not stop to ask for approval before proceeding — think deeply and critically, weigh trade-offs carefully, and make the optimal design decision. Apply extra scrutiny and document the rationale in `SPEC.md` and your report whenever changing anything already in a trusted file or trusted helper (`Core/Semantics.lean`, the statements in `Core/Lawful.lean`, `Guarantee` in `Core/Guarantee.lean`, `truthOf`/`ofTruth`/`kleeneAnd`/`kleeneOr`/`kleeneNot`/`Row.key` in `Core/Dialect.lean`, `SortKey.cmpVal`/`cmpRows`/`sliceRows` in `Core/Plan.lean`), changing an existing theorem's statement, changing a constructor's shape or an index type, adding a dependency (Lean or Rust), bumping a toolchain, Mathlib or a pinned suite, touching `conformance/exclusions.toml`, or lowering `conformance/baseline.toml`. Never weaken CI, lints or options, and avoid destructive actions.
- **Be direct and honest:** Admit uncertainty instead of guessing or fabricating claims. No filler openers. Start with the answer or action.
- **Report:** End with what changed, key design decisions made, and how it was verified. Quote verbatim every definition added to a trusted file and every theorem statement added or changed, so a human can review the statements without reading the proofs.

## Proof Integrity
- **No escape hatches, ever:** no `sorry`, `admit`, `axiom`, `native_decide`, `decide +native`, `set_option debug.skipKernelTC`, `@[implemented_by]`, `@[extern]`, `unsafe`, `partial`, or `opaque` standing in for a definition. Never comment out, delete, `#exit` past, or skip a failing theorem or test to get a green build.
- **Never bend a statement to fit a proof:** Adding a hypothesis, weakening the relation (`Equiv` to `RefinesRemoveErr`), or narrowing to a fragment is justified only when the stronger statement is genuinely false (confirmed by a concrete counterexample), never to work around a difficult proof. Call out any statement change explicitly in your report.
- **Never bend the semantics to fit a law:** `eval` and the relations are the specification. A change to them is justified by a conformance record or a cited clause of the SQL standard, never by a proof that would not go through.
- **Falsify before proving:** Run a candidate law over the conformance corpus (`SPEC.md` §9.4) and over hand-written cases with `NULL`s, duplicates, empty tables and erroring rows before starting the proof.
- **A false statement is a result:** If a law fails, stop and report a concrete counterexample (database, plan, both outcomes). Add it as a `#guard` regression test.
- **No vacuous laws:** Every law comes with an `example` applying it to a concrete plan that satisfies its hypotheses.
- **Strongest relation:** State each law at the strongest relation that holds (`SPEC.md` §6.5).
- **Stuck protocol (hard stop after 3):** After **3 failed `lake build` approaches** on the same lemma, **STOP immediately**—do not burn 8–12 turns looping. Report the exact goal state, what was tried, and whether falsification suggests the statement is wrong. Unfinished proofs stay in scratch, never in the tree.

## Minimum Proof That Works
Stop at the first rung that holds:
1. Does this lemma need to exist at all?
2. Is it already in this repo? Reuse it.
3. Is it in core, Batteries or Mathlib? Search first (`exact?`, `apply?`, `rw?`, `grep` in `.lake/packages/`).
4. Does one general lemma replace several special cases? State it once, in the file that owns the concept.
5. Otherwise, write the shortest proof that is still readable.

- Deletion over addition: remove lemmas nothing uses.
- Fix root causes: if a definition makes every proof about it painful, raise that instead of piling up workarounds.
- Mark any deliberate simplification with its ceiling and upgrade path (for example, an analysis that is sound but answers `false` more often than it must).

## Lean Rules
- **Encoding:** `SPEC.md` §4.3 is binding: explicit mutual list types, no compound schema index in a function's argument, no casts or `HEq` in statements, structural recursion with explicit `fuel`.
- **Staging:** A stage adds constructors and enumeration members; it never reshapes an existing one.
- **Layering:** Compute modules (`SPEC.md` §11) import no Mathlib and no proof module, and contain no `noncomputable`, `Classical`, `panic!`, `get!` or `unreachable!`. Failure is `Option` or `Except`.
- **Binders:** `autoImplicit` is off. Write every binder, so a typo cannot become a quantified variable.
- **Statements:** Each definition in `Core/Semantics.lean` and each law has a docstring saying in plain prose what it means. Hypotheses are explicit and minimal.
- **Names:** Mathlib conventions. Laws are `<operator>_<what>` (`filter_split`); rule soundness is `<rule>_sound`. Use the spec's vocabulary; no new abbreviations.
- **Tactics:** `simp only [...]` anywhere but the last step (take the list from `simp?`). `omega`, `aesop` and small `decide` are fine as closers. Never raise `maxHeartbeats` or `maxRecDepth`; split the proof instead. Extract a named lemma once a proof passes about 40 lines.
- **`@[simp]`:** Only for lemmas that unfold or normalize in one obvious direction. Never tag a rewrite law.
- **Comments** explain why, in sentences.

## Conformance
The suites under `testdata/` are the evidence that the semantics is SQL (`SPEC.md` §9). They are only worth something if nobody tunes the harness to agree with them.
- **Suites are read-only:** Never edit a suite file or an expected result. Suites are pinned submodules.
- **A failing record is a finding:** Report the record, the expected result and the actual result, then diagnose why. Fix the semantics or the front end when they are wrong; if the record only passed on reference engines via optimizer short-circuiting of a runtime error that `SPEC.md` §6.3 evaluates strictly, add an entry in `conformance/exclusions.toml` with a clear written reason. Never bend a dialect's semantics away from its specification or ISO SQL, or special-case a query, to make a test pass.
- **`unsupported` is for constructs outside the current stage only:** Never return it, catch an error into it, or widen a reason to hide a wrong answer on a construct that is in scope.
- **Exclusions and baseline drops:** A record goes into `exclusions.toml` only with a rigorous written justification (an honest exclusion is always preferred over distorting a dialect's semantics). A baseline never drops accidentally; lower `conformance/baseline.toml` only when genuinely justified (for example, when tightening a dialect or fixing an overly permissive front end) and call it out in the report.
- **The front end stays dumb:** `conformance/` and `Runner/` translate; they never simplify, reorder or optimize a query, since that would hide what `exec` does with the query as written.
- **Document dialect behaviours:** Document every dialect behaviour in the dialect file with the engine specification or ISO SQL clause it follows. Do not guess silently.

## Tests
See [`docs/TESTING_PHILOSOPHY.md`](docs/TESTING_PHILOSOPHY.md) for the full 6-layer testing philosophy and unit-test discipline.
- `#guard` tests pin `exec` for every constructor on `NULL`s, duplicates, empty inputs and erroring rows. Errors need these most: the suites barely exercise them.
- Every rule has `#guard` tests showing it fires on a matching plan and returns `none` on a near miss.
- A new constructor needs the conformance records that exercise it passing before any law about it is merged.
- A bug gets a behaviour-named regression test before its fix.

## Rust Workspace (`conformance/`, `sqlemma-client/`, `sqlemma-datafusion/`)
- The root `Cargo.toml` unifies `conformance`, `sqlemma-client`, and `sqlemma-datafusion`. No Lean proof depends on any Rust crate.
- Lints come from root `Cargo.toml` (`[workspace.lints]`) and `clippy.toml`; do not weaken them. Typed `thiserror` errors in libraries, `anyhow` in binaries; `unsafe_code = "forbid"`; no panics on untrusted SQL, DataFusion plans, or wire JSON.
- `match` on `sqlparser` and DataFusion AST/plan enums exhaustively, with no catch-all arm that returns a result. An unhandled variant returns `unsupported` naming the variant, so an upstream upgrade surfaces every new case.
- Never discard `sqlparser` AST payload modifiers with `_` or `..` in an accepted (`Ok(...)`) arm; destructure every modifier field explicitly and refuse unmodeled modifiers as `unsupported`.
- Keep live-Postgres differential checks (`conformance diff-pg`) opt-in behind `--pg-url` / `DATABASE_URL` so `cargo nextest run --workspace` and default CI stay zero-dependency.

## TigerStyle Qualitative Rules
- **Explicit state machines over boolean soup:** Never encode mutually exclusive states with multiple `bool`s, `Option` tuples, or `&'static str` + `bool` pairs. Use explicit enums or typestates so invalid states are unrepresentable (e.g., `LivePipes`, `OptimizeOutcome`, `CorpusSelection`, `BaselineMode`).
- **No parallel index-coupled vectors:** Group per-entry state into a single `Vec<Entry>` instead of maintaining separate `Vec`s that must stay length-equal.
- **Unit-bearing names and types:** Prefer typed units (`std::time::Duration`) in APIs, and suffix raw numeric quantities with their unit (`timeout_secs`, `delay_ms`, `max_bytes`).
- **Paired internal assertions vs. external input validation:** Use `debug_assert!` for internal invariants (such as balanced push/pop stacks) that cannot be violated by external input; validate all untrusted SQL, wire JSON, and user plans with typed `Result` errors — never panic on untrusted input.
- **Document every lint suppression:** Use `#[expect(clippy::..., reason = "...")]` rather than bare `#[allow(...)]` so every exception explains why and stale suppressions are caught automatically.

## Verification
The Lake package, the test driver and the Rust workspace exist under these names. Run after every change:

```bash
lake exe cache get      # after a clone or a dependency bump
lake build --wfail      # warnings are errors
lake test               # #guard tests, axiom check, registry soundness, escape-hatch scan, leanchecker

cargo fmt --check
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo nextest run --workspace --all-features
cargo run --release -p conformance -- check          # smoke set against baseline.toml; add --full before closing a milestone
cargo run --release -p conformance -- falsify        # every registered rule and law probe over the smoke set; add --stratified before closing a milestone (and use --probes for pre-proof candidate laws)
```

- **Never compile Mathlib from source.** If `lake build` starts building Mathlib files, stop and fetch the cache.
- **Shell (zsh):** Quote globs and regexes. Never pipe an exit-status command into `| head` or `| tail`. Run builds over a minute in the background and wait instead of polling.
- **Scratch** goes in `/tmp/sqlemma-scratch/`, never in the repo.
- **Edits:** Use file-edit tools, not `sed`/`perl`/Python rewrites; check `git diff --stat` after multi-file edits.
- **Commits:** Every commit builds with `--wfail`, passes `lake test`, and passes the conformance smoke set.
