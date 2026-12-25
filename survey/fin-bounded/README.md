# Bounded Fin and disjunction scope proofs

This third isolated finite pass adds actual bounded Fin- and Nat-quantifier
translation, explicit PA witness introduction and existential elimination,
disjunction via its negative implication encoding, and constructive Lean
conversion from independently verified PA statements. Quantified Fin codes
are natural values with a strict bound, and Nonempty Fin is encoded by a
bounded natural witness. Only actual pinned Mathlib theorem types with no
unsupported generic binders are proposed. Untrusted search, Lean elaboration
and independently checked PA replay remain separate. Every reported source
passes PA kernel checking, standalone Lean replay, an unconditional arithmetic
interpretation, an exact source theorem and fresh exact type assignment with
no axiom dependencies. The proof search is intentionally incomplete.

This batch has a small verified yield. It does not claim witness equivalences
for source statements that the PA proof search failed to discharge. The
nonempty-Fin result and two order-disjunction laws have verified exact imports.

To reproduce from repository root, with the pinned Mathlib LEAN_PATH and
clean built PEANIS_ROOT, create .work/fin-bounded3, copy source-candidates.txt
as names.txt there, then run lean survey/fin-bounded/FinScan.lean and
node survey/fin-bounded/plan.mjs. Run node survey/fin-bounded/worker.mjs 0 1
(or bounded concurrent indices 0..N-1 with common N). Copy scanner, planner,
worker, packager and this README into the staging folder before
node survey/fin-bounded/package.mjs. The planner excludes already verified
source slots. For a shipped record, run stock Lean on Replay.lean and compile
Replay.olean, then build Arithmetic.olean using the directory in LEAN_PATH;
with pinned Mathlib also in LEAN_PATH, compile FinExact.lean and freshly
run CheckFinExact.lean. All axiom audits must remain empty.
