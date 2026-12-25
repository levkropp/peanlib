# Signed Euclidean quotient/remainder automation

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on
int-tranche-one, int-tranche-two (replay-block prelude), pnat-gcd GraphHost,
and int-modeq-auto-cohort (IntCongrBridge). No global ledger changes or push.

IntDivGraph independently reconstructs Lean's signed Euclidean quotient
and remainder from the pinned core definitions and the natural quotient
split, including zero divisor, negative modulus, multiplication/addition
cancellation, and uniqueness. For nonzero n, x=r+n*q and 0≤r<|n| uniquely
identify q=x/n and r=x%n. Divisible dividend x has exact decomposition
x=n*(x/n). All 23 named bridge declarations independently audit zero
axioms. Bridge support itself is not source coverage.

The compiled source-type scanner imported additional Int modules,
resolving 595 of 4,533 signed-lane names (unimported names are not ruled
out) and recognizing 33 actual Int.ediv/emod-containing types. Two
automated solvers reify signed quotient/remainder graph witnesses.
The order solver uses exact-divisor graph equations, constructive
positive signed-factor order scaling, and polynomial premise transport.
The polynomial graph solver synthesizes equality, congruence and
divisibility witnesses through exact or total quotient/remainder
decomposition. Source proof bodies were not used. The graph assumptions
are constructively discharged by the independently verified host
interpretation. Exact saved source theorems have no added assumptions.

All included records have a stock strict reportReplay receipt, six
standalone PA proof declarations, and exact comparisons plus independent
fresh declarations at their actual raw Mathlib theorem type. The stronger
raw check verifies the saved proof does not directly reference the source
theorem, does reference unconditional exportedNegative, and checks both
raw-type dependencies and actual raw declarations. Every included record
is direct (not normalized), zero axioms and no additional premises.
Ordinary export premise receipt metadata comes from real reportReplay;
no ordinary EM export premise is supplied.

Timing: 28/33 actual Euclidean source templates yielded candidates, all
passed reference checker (16 order, 12 graph polynomial). Five unsupported
are not rejected as non-PA. Order witness generation <1 s and checker
9.73 s; polynomial graph generation 0.85 s and checker 5.89 s. Initial
two-worker order verification ran 7m09s; two heavier order kernels had
failed in that pass and were retried one-worker using smaller independently
checked single-product-scaling alternative proofs, with actual proof hashes
retained. Graph-polynomial verifier ran overlapping on one worker and
completed 12 strict receipts in 5m31s. Host and direct raw declaration
checks ran in independent overlapping pipelines. Logs preserve observed
per-pin timings. Foundation design and cache/setup work is separate.

Rebuild pinned Lean dependencies IntTrancheReplays, IntMoreReplays,
SignedEncoding, IntSemantic, GraphHost, IntCongrBridge and add their
built module folders to LEAN_PATH; add the pinned Mathlib lake env
printenv LEAN_PATH. Build IntDivGraph.lean first, then host/DivReplay_*
and host/DivPolyReplay_* modules with the prior shared prelude, then
host/DivPort_* and host/DivPolyPort_* to their individual .olean files.
Run every host/DivFresh_*, host/DivPolyFresh_*, host/DivRawFresh_* and
host/DivPolyRawFresh_* independently. The PA checker should verify each
task/proof pair, and pinned Lean with LEAN_PATH emptied should independently
run every standalone replay. The scanner/driver scripts preserve original
cloud path layout. The included artifact was validated by official
stock reportReplay+serialize and auditExactMode. Merge the cohort folder
and deduplicate/append the root supplementary evidence fragment.
