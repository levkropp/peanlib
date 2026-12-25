# Nat/Fin logical-form ports

This is the second supplementary finite/natural pass. It extends the earlier
finite scan with constructive conversion of Iff, conjunction and negation,
normalization of negated order relations, decomposition of conjunction
premises, and Nat NeZero/Fact guards. Fin equality is converted in both
directions using congrArg Fin.val and Fin.eq_of_val_eq; order relations
reduce definitionally to natural comparisons. Each successful source theorem
uses its own PA arithmetic export, then directional conversion of its exact
elaborated type. The original theorem body is never used. A separate fresh
kernel declaration assigns that exact theorem constant at the original
unmodified elaborated source type and checks its axiom dependencies again.

The candidate scanner selects names using the earlier source audit, examines
only pinned Mathlib theorem types and definitional reductions, and excludes
generic universe variables, unsupported binder types, arbitrary functions,
non-supported operations, and higher order structures. The planner accepts
uniquely named authoritative Mathlib source slots that are not already
covered, eliminates only vacuous numeric binders before pinning, and constructs
ordinary Peanis proofs: conjunction and Iff branch construction, implication
introduction, direct assumptions, equality reflexivity and certified linear
arithmetic. The worker requires actual independent PA kernel verification,
standalone Lean replay, unconditional arithmetic interpretation, a zero-axiom
exact theorem, and a zero-axiom fresh compiled assignment. Failures and
candidates are not counted.

## Reproduce shipped records

In each evidence directory using Lean 4.33.1, clear LEAN_PATH and LEAN_SRC_PATH
and compile Replay.lean as Replay.olean; set LEAN_PATH to that directory and
compile Arithmetic.lean as Arithmetic.olean. Append the pinned Mathlib
dependency paths to LEAN_PATH, then compile FinExact.lean as FinExact.olean and
run CheckFinExact.lean. Inspect all #print axioms outputs. No theorem in the
records depends on any axioms.

## Regenerate discovery batch

From the repository root with the pinned Mathlib LEAN_PATH and clean built
PEANIS_ROOT, create .work/fin-linear2 and copy source-candidates.txt there as
names.txt. Run:

    lean survey/fin-logical/FinScan.lean
    node survey/fin-logical/plan.mjs
    node survey/fin-logical/worker.mjs 0 1
    node survey/fin-logical/package.mjs

Before packaging, copy the four scripts and this README into the staging
directory so the package keeps reproducibility tools. The worker may be run
with worker index and common N for bounded concurrency (0 6, 1 6, etc.).
Untrusted plans are generated in .work/fin-linear2, verified receipts are
saved independently, and packaging produces only successful records under
.work/fin-linear2-release/survey/fin-logical. After an integration run, the
planner deliberately skips shipped records; never overwrite their pins.

The finite code family remains incomplete: arbitrary finite functions, lists,
sets, modulo/subtraction graph relations, and general bounded existential
structures still need additional certified interpretations and proof generators.
