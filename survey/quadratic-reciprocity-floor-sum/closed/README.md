# Full closed quadratic floor-sum PA theorem

This replaces the earlier two-proof exact-source candidate with a single fully
closed first-order PA graph theorem. Quotient and floor trace totality are
proved inside the main certificate; there are no extra mathematical premises.
The pinned PA task, proof and standalone stock Lean Replay are immutable.
QRClosedExact.lean is actual stock-checked zero axioms and depends on the main
Replay.exportedNegative. QRHostLogic.lean is the same prior zero-axiom
representation of finite list sums, ZMod cast and quotient graphs.

To independently check, use the closed receipt Replay.lean as the only Replay
module (do not use the earlier two-receipt Replay). Compile with stock Lean
4.33.1 and the previously pinned KummerVal gateway:
Replay, KummerValReplay, KummerValBridge, KummerValExact, QRHostLogic, QRClosedExact.
Then separately run QRClosedFresh.lean importing the actual pinned Mathlib
GaussEisensteinLemmas module; capture raw stock output as QRClosedFresh.log
with LF and no BOM. The first line is exact raw source type axiom JSON, followed
by saved proof zero axes. It verifies exact original-type kernel conversion,
fresh typed let, opaque source proof exclusion, and actual PA export dependency.
Run node survey/quadratic-reciprocity-floor-sum/closed/finalize-ledger.mjs from
repository root only after that fresh gate succeeds. It binds source and exact
receipt/proof/replay/log hashes and pinned gateway dependencies, calls strict
auditExactMode, then writes one-entry ledger.json. Root's normal full scope
validator still runs independently.
