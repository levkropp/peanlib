# Broad natural/Fin operation graph proofs

This pass scans pinned Mathlib source types across all research lanes with
arithmetical Nat/Fin binder-domain footprints, rather than just a narrow
priority lane. The queue excludes separate signed/rational, PNat and ZMod
efforts; the planner excludes every source name currently registered in the
canonical and supplementary exact ledgers. All remaining accepted types
must actually have supported Nat or Fin outer data domains and arithmetic
propositions after controlled definitional normalization.

The planner hoists only outer-data instances of Nat subtraction, minimum,
maximum, quotient or remainder into independently quantified numeral
outputs with their ordinary PA graph relations. It uses the existing
checked PA graph uniqueness theorems, quotient lower bound, remainder
bound, quotient/remainder reconstruction, and subtraction inequality
theorem; derives further facts by ordinary PA introduction, elimination
and case splits; and uses linear and polynomial arithmetic only as an
untrusted proof generator. No new checker rules or trusted operation
primitives are added. The separate stock GraphSupport module proves
the natural graph hypotheses from recursion and order, and all five
exported graph interpretation axioms are independently audited empty.
The exact source proof applies its PA arithmetic certificate to the actual
computed terms and graph witnesses; no original source theorem proof
is used.

Every shipped source has independently checked PA input/output, a standalone
Lean replay, a stock arithmetic interpretation, an exact theorem at the
original elaborated type, and a separate fresh imported kernel declaration
with zero axiom dependencies. The fresh checker verifies that the saved
exact proof references Replay.arithmetic and not the source theorem. A failed
proof, failed exact import, or nonzero-axiom result does not receive coverage.

To reproduce the discovery batch using the clean built pinned PEANIS_ROOT
and Mathlib LEAN_PATH, create .work/fin-graphs5 and copy the source-candidates
manifest as names.txt and GraphSupport.lean into it, then run:

    lean survey/fin-graphs/FinScan.lean
    node survey/fin-graphs/plan.mjs
    node survey/fin-graphs/worker.mjs 0 1
    node survey/fin-graphs/package.mjs

The worker supports bounded concurrent indices 0..N-1 with common N.
Copy scanner, planner, worker, packager and README to staging before
packaging. The opt-in retained-replay API only accepts the stock replay
and interpretation object bytes freshly compiled and audited by the same
prover call; the handoff validates exact source, task, proof, receipt,
compiler and object hashes. Existing/resumed receipt directories always
take the independent compilation fallback instead. The exact source module
and fresh import are distinct Lean checks in either case. Private compiled
objects are not included in published evidence.

To independently reproduce published records, clear LEAN_PATH/LEAN_SRC_PATH,
compile Replay.lean and GraphSupport.lean to their matching .olean modules,
set LEAN_PATH to the evidence directory and compile Arithmetic.lean, then
append pinned Mathlib dependency paths, compile FinExact.lean and run
CheckFinExact.lean. Every named exported graph, arithmetic and exact
theorem must have zero axiom dependencies. Source coverage comes only
from those actual certificates and exact audits, never the queue or plan
counts.
