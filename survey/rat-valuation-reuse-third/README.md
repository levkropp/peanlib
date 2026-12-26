# Exact signed and rational p-adic valuation source reuse
Each distinct original Mathlib declaration has the full source type, not a
specialization of a generic class. The underlying first-order natural PA
valuation graph receipt is already independently stock-verified and is reused
without altering any artifact path or byte. Exact signed magnitude/cross
coordinate transport uses the clean I, R and integer/rational rint
definitions and their axiom-free representation proofs. Existing graph
interpretation Peanlib.Structural.original directly depends on the original
Replay.exportedNegative, and each new theorem directly invokes it.
Each reused Replay.lean and its checked GraphBridge.lean is freshly compiled
once per group, followed by independently checked common support, each exact
theorem and separate fresh original-type typed-let check. The source theorem
is not used as proof; the complete raw source type axiom array is recorded,
and the separately saved normalized theorem has zero axioms. No new
certificate receipts are claimed; each new exact source slot is fresh audited.
For reproducibility, prepare .work/rat-valuation/new-lane inside the matching
Peanlib checkout and copy plans.py, alias.py, RatValSupport.lean, package.py
there. The worker expects sibling official Lean 4.33.1 toolchain and pinned
Mathlib with PadicVal.Basic cached, or adapt paths explicitly. No .olean is
part of this packet. Use existing sources/scope-evidence.json anchors to
copy exact original Replay and GraphBridge source to each private group.
