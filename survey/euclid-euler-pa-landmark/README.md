# Euclid–Euler even-perfect characterization, actual closed first-order PA

Independent official stock Lean 4.33.1 verification via Peanis v0.0.3
revision 0635186e36a48abecdb8b6631ecef31db10b353a. The full closed theorem
and all four supporting full graph bundles passed task-pinned verification
and independent standalone Replay, all six zero axiom declarations each.

For every natural n, Even(n) and n≠0 and Σ(n)=2n iff there exist k,p,M
with Pow(2,k,p), Prime(M), M+1=2p, and n=pM. Here Σ(n) is an actual
first-order beta-coded finite sum of positive divisors up to n, with
explicit weighted hit/miss transitions and proved totality/uniqueness.
No host sigma arithmetic, classical prime tests or omitted proof premise.
The odd/even divisor pair induction proves Σ(2m)=2Σ(m)+Σodd(m);
odd divisors are unchanged under doubling. Arbitrary 2-power induction
then proves the required geometric factor. Euler cancellation obtains
M|m and proper-sum(m)=m/M, where the proper-divisor lower bound forces
quotient 1. The converse uses the prime proper-sum graph and the same
arbitrary power induction. Everything is first-order PA.

The pinned Archive module PerfectNumbers.lean is outside the fixed v2
source owner catalog, so this is a non-indexed landmark evidence
candidate (zero global coverage credit). Native Archive source bridge
and actual original declaration fresh import remain distinct verification
work; not claimed at this stage. See landmark-candidate.json for exact
proof bytes, original source names, and arithmetized target formula.

The actual original pinned Archive module was independently built and the
fresh import subsequently passed on all five original declarations, including
both directions and the complete even-perfect iff; all saved theorem axiom
sets are empty and raw type dependencies are reported. This is a verified
unindexed landmark source match, still zero global coverage credit.
