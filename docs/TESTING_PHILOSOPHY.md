# Testing Philosophy

`sqlemma` is a formally verified SQL relational algebra library paired with untrusted Rust adapters (`conformance`, `sqlemma-client`, `sqlemma-datafusion`) and JSON-lines servers (`sqlemma-api`, `sqlemma-run`). Tests serve two distinct roles: **machine-checked proofs** establish soundness of rewrite rules relative to the trusted semantics, while **empirical and differential tests** validate the trusted semantics, dialect models, SQL/AST front ends, wire codecs, and DataFusion translation layer.

## The Six Verification Layers

| Layer | What it proves or catches | Where it lives |
|---|---|---|
| **1. Kernel Proofs & External Replay** | Every rewrite rule, normalizer phase, equivalence check, and falsification probe satisfies its stated `Guarantee` against `Core/Semantics.lean`, using only Lean's 3 standard axioms (`propext`, `Quot.sound`, `Classical.choice`), replayed independently by `leanchecker`. | `SqlemmaProofs.lean`, `Tests/AxiomCheck.lean`, `Tests/RegistrySound.lean`, `lakefile.lean` |
| **2. Semantic & Boundary `#guard` Unit Tests** | Pin `exec` / `execQ` for every IR constructor on `NULL`s, 3VL (`UNKNOWN`), duplicate rows, empty inputs, and runtime errors; pin every rewrite rule on a matching plan and a near-miss; pin counterexamples to nearby non-laws and codec bounds. | `Tests/*.lean` |
| **3. Conformance Corpus & Pre-Proof Falsification** | Validates `Postgres` semantics against 5.3M+ PostgreSQL-applicable `sqllogictest` records (ratcheted by `conformance/baseline.toml`), TPC-H/TPC-DS, and SQL:2016 `sqltest`; falsifies every registered rule and candidate law across every AST node of real queries. | `conformance/src/slt/`, `Runner/Falsify/` |
| **4. Multi-Engine Differential Oracles & Bisection** | 3-way oracle (`DataFusion unoptimized` vs `Lean DataFusion exec` vs `SqlemmaOptimizerRule` at `Equiv`/`RefinesRemoveErr`), translation-validation oracle, optimizer bisection, and full `lower_plan` → `reconstruct_plan` roundtrip oracle (forcing `reconstruct_plan` even when no rewrite fires). | `conformance/src/diff/`, `conformance/tests/datafusion_conformance.rs`, `sqlemma-datafusion/tests/` |
| **5. Adversarial Property Testing (`proptest`)** | Shrinking property tests over generated SQL, `LogicalPlan`/`Expr` trees, 3VL/NULL/float (`-0.0`, `NaN`, `±Inf`)/`Decimal128` boundaries, de Bruijn shift invariants, and wire codecs — catching edge cases no hand-written table anticipates. | `sqlemma-datafusion/tests/`, `conformance/src/frontend/`, `sqlemma-client/` |
| **6. Process / Fault-Injection & Opt-In Live Engine Tests** | Stub-based fault injection for subprocess lifecycle (timeouts, mid-request EOF crashes, protocol/dialect mismatches, malformed JSON, zombie reaping) and opt-in live PostgreSQL differential fuzzing (`conformance diff-pg --pg-url ...`). | `conformance/tests/runner.rs`, `sqlemma-client/src/client.rs`, `conformance/src/diff/postgres.rs` |

*(Memory safety: `[workspace.lints.rust]` enforces `unsafe_code = "forbid"` across all Rust crates. If `unsafe` is ever introduced, Miri becomes mandatory on those modules.)*

## Strict Unit-Test Discipline

1. **Test invariants and boundaries, not happy-path prose.** Every unit test must pin a specific contract: a `NULL`/3VL corner, an error path, an integer/decimal/float boundary, a near-miss where a rule must return `none`, or a wire-protocol failure mode.
2. **Bug-first regression tests.** Every real bug discovered in Lean or Rust gets a minimal, behaviour-named failing regression test (or Lean counterexample) *before* the fix lands.
3. **Prefer properties over brittle constants.** Avoid asserting hardcoded global counts (e.g., total rule counts duplicated across multiple files) when a structural property (`rules.len() == info.rule_count`, unique names, non-empty groups) tests the real invariant without churn.
4. **Exercise the unverified TCB unconditionally.** Any unverified translation layer (such as `reconstruct_plan` in `sqlemma-datafusion`) must have a dedicated roundtrip oracle that runs on 100% of lowerable inputs, not only when an optimizer rule happens to fire.
5. **Keep default tests fast and zero-dependency.** `cargo nextest run --workspace --all-features` must require only the local repo and built Lean binaries; live external databases (`diff-pg`) stay strictly opt-in behind `--pg-url` / `DATABASE_URL`.
6. **Never weaken an oracle or baseline to go green.** A failing conformance record or differential mismatch is a finding: diagnose it, fix the semantics or front end, or document an honest exclusion in `conformance/exclusions.toml` with a rigorous written justification.
