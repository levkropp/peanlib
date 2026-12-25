# Nat and Fin value/guard ports

Every directory is an independently pinned PA task, checked submission, standalone stock Lean replay and arithmetic interpretation. Fin variables are represented by their natural values and a strict bound. Fin equality is recovered using Fin.eq_of_val_eq. Source theorem bodies are never used. The exact theorem uses the elaborated type of the original source declaration via type_of%, references only the PA arithmetic export for the mathematical goal, and prints zero axioms. The fresh import builds a named theorem at the original unmodified type by kernel declaration with the exported theorem as the value; that exact assignment is separately audited.

To reproduce in each directory use Lean 4.33.1, clear LEAN_PATH and LEAN_SRC_PATH, and run lean --root=. -o Replay.olean Replay.lean; set LEAN_PATH to that directory and run lean --root=. -o Arithmetic.olean Arithmetic.lean; append the pinned Mathlib dependency paths to LEAN_PATH and run lean --root=. -o FinExact.olean FinExact.lean followed by lean CheckFinExact.lean. Every named exported theorem must have no axiom dependencies. The entries.json fragment is generated from checked receipts only. Candidates which fail any check receive no coverage.

## Regenerate the candidate batch

The supplied `source-candidates.txt` is an untrusted work queue derived from the pinned source audit: select actual theorem slots in the `finite_data_encoding_review`, `nat_grammar_extension`, and `natural_number_hidden_structure_review` lanes with only Nat/Fin and arithmetic proposition domain heads; exclude Int/Rat namespaces. A candidate is not a port. The Lean scanner accepts only actual theorem constants, no generic universe parameters, explicit Nat/Fin binders and supported arithmetic proof premises/conclusions. Its evaluator uses definitional reduction (not theorem rewriting). The planner filters exact catalog names, removes only vacuous number quantifiers before pinning, and chooses direct reflexivity or checked linear certificate search. The worker performs the PA and standalone Lean checks, then actual Mathlib exact and fresh type audits. Failure anywhere does not enter the ledger.

From the repository root, using the pinned Mathlib LEAN_PATH and clean built PEANIS_ROOT:

1. Create `.work/fin-linear-stage` and copy `survey/fin-linear/source-candidates.txt` to `.work/fin-linear-stage/names.txt`.
2. `lean survey/fin-linear/FinScan.lean` produces `candidates.ndjson` in that staging directory.
3. `node survey/fin-linear/plan.mjs` creates `plans2.json`. Existing exact-covered sources are excluded deliberately; this is an additive discovery pass, not a way to overwrite shipped pins.
4. `node survey/fin-linear/worker.mjs 0 1` verifies all candidate groups. For bounded parallelism run with worker indices 0..N-1 and a common N (e.g. 0 6, 1 6, ...). It reuses a saved receipt only if present, and always replays it and rechecks exact imports. For repeatable clean verification of shipped records use the directory commands above instead of overwriting the published bundle.
5. `node survey/fin-linear/package.mjs` stages only confirmed results under `.work/fin-linear-release/survey/fin-linear` with a ledger fragment. Inspect before integrating; do not trust scanner counts as coverage.

The current grammar intentionally excludes application of arbitrary functions, higher-order and generic types, most non-linear arithmetic, complex logical forms, and non-definitional rewrites. A failed fresh type or axiom audit remains unported. No claims about PA equivalence are inferred from a candidate name or footprint alone.

