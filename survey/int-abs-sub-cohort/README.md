# Signed normalized difference and toNat order: three exact source types

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on earlier
signed arithmetic / congruence / signed division and magnitude support
(int-tranche-one, int-tranche-two, pnat-gcd, int-modeq-auto-cohort,
int-divmod-auto-cohort and int-magnitude-auto-cohort).

Three distinct exact source theorem types:
Int.natAbs_sub_ne_zero_iff, Int.natAbs_sub_pos_iff and
Int.toNat_lt_of_ne_zero. The first two share one PA proof that any
normalized raw signed-coordinate difference has nonzero magnitude iff
its original two coordinates are different, and corresponding positivity
iff. It explicitly uses the normalization product-zero condition and
cross equality to prove this, rather than making a sign assumption about
the difference of arbitrary magnitudes. The toNat theorem distinguishes
nonnegative/negative input constructor arithmetic with a strict
nonzero natural bound, proving both branch equivalences.

All 2 distinct PA pins passed pinned reference checker, kernel verification,
emission, standalone six-declaration audit, and strict stock
reportReplay+serialize. All 3 actual imported source theorem types
independently exact compared, raw type dependency closure empty, directly
fresh registered at raw.type and audited zero axioms/no extra premises.
Saved proofs directly use unconditional exportedNegative and never the
source theorem. No normalized source spellings in this cohort.

The two strict receipts generated in 13.66s with one worker. Host exact
compilation and raw fresh checks overlapped (16.34s and 18.32s total
respectively). No global ledger changes or push. Rebuild prior
IntMagnitudeBridge and IntMoreReplays modules, then each AbsSubReplay
and AbsSubPort module, then independently run each AbsSubRawFresh file.
Verify task/proof pairs and replay with pinned Lean and empty LEAN_PATH.
Merge folder and append/deduplicate the three root supplementary entries.
