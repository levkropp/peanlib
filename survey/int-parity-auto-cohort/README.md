# Signed parity and small Euclidean remainder: four exact source ports

Lean 4.33.1; Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on prior
int-tranche-one, int-tranche-two, int-modeq-auto-cohort and
int-divmod-auto-cohort (and pnat-gcd GraphHost).

Four distinct exact source theorem types: Int.two_dvd_mul_add_one,
Int.two_not_dvd_two_mul_add_one, Int.emod_two_eq_zero_or_one,
Int.one_emod_two. Four distinct PA pins, each independently kernel
verified, emitted, standalone checked (six declarations), and exact
fresh imported at the actual raw Mathlib theorem type. The raw-type
dependency closure and the freshly registered raw-source declaration
are empty axioms, no additional premises. Strict stock reportReplay
records actual ordinary-export premises (three explicit EM, one none).
The exact host results reference unconditional exportedNegative only.

The PA helper proofs construct a natural witness that n(n+1) is even
by induction, independently prove an even/odd double cannot agree via
natural-order gaps, then transfer the signed integer versions through
raw signed-coordinate divisibility witnesses. Small remainder results
use direct PA arithmetic bounds and a checked natural quotient split.
Embedded support lemmas are not separate source coverage.

Observed timings: 4 PA reference checks passed in 3.58s after construction
of the explicit certificate recipes; 4 strict verification, emission,
standalone and stock receipt generation in 41.31s with one verifier.
Exact host/fresh pipeline 48.83s, direct raw source declarations 50.73s
overlapping with that verifier. No global ledger modifications or push.

Rebuild the existing dependency modules and add their .build folders
to LEAN_PATH together with the pinned Mathlib lake environment. Compile
every host/ParityReplay_* against the prior common replay prelude, then
host/ParityPort_* modules, then independently run the host/ParityFresh_*
and host/ParityRawFresh_* modules. Independently verify each task/proof
pair and run the standalone replay with LEAN_PATH empty. The exact source
module imports are Mathlib.Algebra.Ring.Int.Parity and
Mathlib.Algebra.Group.Int.Even plus the already imported Int data graph.
Merge the cohort folder and append/deduplicate its four root fragment
entries. The included evidence was checked with stock reportReplay and
auditExactMode prior to packaging.
