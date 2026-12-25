# Automatically normalized finite arithmetic scope ports

This batch's source scanner records the actual original elaborated telescope
order and binder modes, and the arithmetic interpretation of each source
prop and Fin index bound. The standalone signature.mjs derives a clean
normalized Lean source type mechanically from that metadata. It preserves
Nat and Fin domains, actual source proof-premise order, Fin equality as
Fin equality, and the source negated order/divisibility shape. Numeric Fin
constructor bounds are proved using a conservative constructive support
generator from earlier Fin guards and source hypotheses, not Omega or a
host source theorem. A rejected bound candidate is not a port.

The planner extends ordinary graph proof search with certified
sub/min/max/mod/div/gcd/lcm graph interpretations, Nat divisibility,
reusable verified PA theorem specialization, small quotient/remainder
identities and explicit PA disequality contradiction. The gcd/lcm graph
host support is the repository's recursive choice-free interpretation,
not the axiom-bearing stock gcd/lcm theorem statements. Eight graph and
divisibility support exports are audited zero axioms.

The worker independently verifies each immutable PA task, standalone replay
and arithmetic companion. It reuses compiled replay/interpretation only
from the opt-in freshly audited same-process retained artifact handoff.
It then compiles the normalized exact theorem and checks it in a fresh
Lean process: source theorem proof not referenced, PA arithmetic export
actually referenced, saved theorem zero axioms, complete original source
type axiom dependency collection, Kernel.isDefEq on raw vs normalized
elaborated type, and Kernel.check of a typed let assigning the result at
the actual unmodified source type. The normalized proof's dependencies
and original spelling's type dependencies are reported separately; no
raw type axioms are suppressed. An actual unfiltered import audit log
is included and hash-bound to each source record.

For independent reproduction of a published record, compile Replay.lean
and GraphSupport.lean in stock Lean 4.33.1 with empty LEAN_PATH, compile
Arithmetic.lean with the record directory in LEAN_PATH, append the pinned
Mathlib paths, compile FinExactNormalized.lean (or FinExactRaw.lean if the
fallback was used), then run the matching CheckFinExactNormalized.lean
or CheckFinExactRaw.lean. Inspect the zero-axiom proof report and original
source type dependency array. The import's typed-let and definitional
equality checks are actual kernel operations.

To regenerate discovery, make .work/fin-gcd6, copy source-candidates.txt
as names.txt and GraphSupport.lean into it. With pinned Mathlib LEAN_PATH
and clean built PEANIS_ROOT run:

    lean survey/fin-auto-arithmetic/FinScan.lean
    node survey/fin-auto-arithmetic/plan.mjs
    node survey/fin-auto-arithmetic/worker.mjs 0 1
    node survey/fin-auto-arithmetic/package.mjs

Before packaging copy scanner, signature/specialization helpers, planner,
worker, packager and this README into the staging directory. Bounded workers
can use indices 0..N-1 with common N. The source queue is not coverage:
already exact and other disjoint active source families are excluded,
and only proof receipts with actual fresh exact imports enter the supplement.

The discovery worker's initial exact probe is not final coverage. After all
worker processes finish, run the final source-specific release recheck:

    node survey/fin-auto-arithmetic/recheck.mjs 0 1

This recompiles the actual exact theorem, freshly checks each source type
assignment, prints the complete raw type dependency array and saved proof
axiom report in the strict normalized report format, and converts every
dependency-free raw type into an actual raw exact theorem with a separate
fresh raw declaration. The packet builder consumes only these corrected
release records. Raw records carry explicit empty source type dependency
arrays and no normalized report metadata. Copy recheck.mjs alongside the
other scripts into the staging directory before packaging.
