# Natural subtraction graph and Fin projection ports

This finite pass recognizes Nat subtraction and predecessor terms, including
terms obtained by reducing the Fin value projection on a constructor. It
hoists only graph operations on the theorem's outer numeral data. Each
distinct subtraction receives a fresh number result with the ordinary PA
graph:
  (y <= x -> y + z = x) and (x <= y -> z = 0).
PA proof search treats that graph as a hypothesis, derives graph consequences
using explicit PA modus ponens/case splits, reuses the certified sub_le
lemma, and applies the existing checked linear proof search. It introduces
no new trusted subtraction primitive.

The host comparison applies the resulting PA arithmetic export to the actual
natural values and subtraction terms, supplying the corresponding graph
hypotheses via the independently audited SubgraphSupport module. Its proof is
the existing recursive subtraction interpretation with no Mathlib import.
The exact source proof then uses constructive Fin value equality and
logical conversion. The original theorem's proof is never used. A separate
fresh kernel declaration assigns the resulting proof at the exact original
source type and repeats the zero-axiom audit.

The scanner and proof search are intentionally incomplete; only evidence
directories with actual successful PA, stock replay, exact Lean and fresh
import verification receive source coverage. The candidate queue is not a
claim of expressibility or provability.

To reproduce from repository root, with pinned Mathlib LEAN_PATH and a clean
built PEANIS_ROOT, create .work/fin-subgraph4 and copy source-candidates.txt
there as names.txt, plus SubgraphSupport.lean. Then run:

    lean survey/fin-subgraph/FinScan.lean
    node survey/fin-subgraph/plan.mjs
    node survey/fin-subgraph/worker.mjs 0 1
    node survey/fin-subgraph/package.mjs

The worker supports bounded concurrency (index 0..N-1 and common N).
Copy scanner, planner, worker, packager and this README into the staging
folder before packaging. Verification records are independent of regeneration;
the planner skips already covered source slots. To reproduce shipped evidence,
clear LEAN_PATH/LEAN_SRC_PATH, compile Replay.lean to Replay.olean and
SubgraphSupport.lean to SubgraphSupport.olean, then set LEAN_PATH to the
evidence directory and build Arithmetic.olean. Append the pinned Mathlib
paths, compile FinExact.lean into FinExact.olean and run CheckFinExact.lean.
All printed theorem axiom audits must show no dependencies.
