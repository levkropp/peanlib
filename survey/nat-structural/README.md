# Structural Nat monotonicity graph ports

The targeted structural source scanner selects previously unported Nat theorem
slots involving powers/log/root, factorial/choose and Fibonacci, then reads
actual elaborated theorem types and reduces first-order function-property
wrappers to their Nat telescopes. The planner reuses existing independently
verified PA graph proofs by exact target formula matching and checked
specialization. A matching candidate is not coverage until its actual
standalone PA replay and exact original-type theorem pass.

The structural arithmetic graph relations can contain general finite
recurrence codes that are not handled by the optional unconditional
Arithmetic sidecar. The independent GraphBridge.lean therefore uses the
repository's canonical negative-export comparison generator: it imports the
stock Replay module, includes the existing verified graph totality support
replays, checks a two-way equivalence from Replay.exportedNegative to the
ordinary arithmetic statement, and applies that exact PA proof. The included
graph-support.json records supporting PA task/replay hashes; the source graph
bridge itself is separately reproducible and axiom-free.

For some recursive operation definitions, adapter transparency prevented an
ordinary elaborated exact term assignment despite actual Lean kernel
definitional equality. The final canonical-exact pass tests the real source
type against the saved graph theorem with Kernel.isDefEq and, if supported,
declares the actual raw source type using Lean addDecl. For every shipped
record a separate fresh import audits the zero-axiom graph-derived proof,
its direct dependency on the PA negative export, excludes original source
proof references, independently collects the complete raw source type axiom
dependencies, and kernel checks the exact original source declaration. No
axiom dependencies are filtered. If an axiom-bearing raw type can be
definitionally normalized, the canonical mode may instead use a saved
zero-axiom normalized theorem, original-type typed-let check, and explicit
two-line raw-dependency report; the current initial verified set uses raw
source-type declarations with explicit empty dependency arrays.

To reproduce each shipped record, clear LEAN_PATH and compile Replay.lean to
Replay.olean, then set LEAN_PATH to the evidence directory and compile
GraphBridge.lean to GraphBridge.olean. Append the pinned Mathlib dependency
paths and compile ExactRaw.lean (or ExactNormalized.lean), then freshly run
CheckRaw.lean or CheckNormalized.lean. All saved exact and graph theorem
axiom audits must remain empty.

For discovery regeneration from repo root, put this scanner and source
candidate manifest in .work/nat-struct7 (manifest as names.txt, scanner as
FinScan.lean) and use pinned Mathlib LEAN_PATH and clean PEANIS_ROOT:

    lean survey/nat-structural/Scan.lean
    node survey/nat-structural/plan.mjs
    node survey/nat-structural/worker.mjs 0 1
    node survey/nat-structural/canonical-exact.mjs 0 1
    node survey/nat-structural/package.mjs

The last canonical exact pass consumes actual independent PA and graph-bridge
records. The packager selects only its successful source proof records.
Before packaging copy the scanner, planner, helpers, worker, canonical
comparison and final exact recheck scripts and this README into the staging
directory. Evidence is independent of any private compiled objects.
