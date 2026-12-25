# Completing the current signed arithmetic grammar: six exact source ports

Pinned Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on the already
published signed arithmetic, natural quotient, modular and signed divmod
cohorts (int-tranche-one, int-tranche-two, pnat-gcd, int-modeq-auto-cohort,
int-divmod-auto-cohort).

Six distinct exact Mathlib source theorem slots, six independent PA
certificate pins, each reference checked, kernel verified, emitted and
independently standalone checked over six declarations. Every source
type was compared independently, then freshly registered at the actual
raw imported source type and audited zero axioms/no extra premises.
All six raw type dependency closures are empty. The fresh files confirm
the saved proof uses unconditional exportedNegative and not the source
theorem. Stock reportReplay produced actual ordinary-export premise
metadata; no ordinary EM export premise is used.

The six sources are Int.eq_zero_of_dvd_of_nonneg_of_lt, Int.le_iff_pos_of_dvd,
Int.le_add_iff_lt_of_dvd_sub, Int.ediv_of_neg_of_pos, Int.dvd_div_of_mul_dvd,
and Int.ext_ediv_modEq_iff. The three order-via-divisibility certificates
use graph reification of exact quotient, signed factor scaling, and
arithmetic discreteness. Product-divisibility/quotient uses a checked
zero-divisor branch and factor cancellation. The negative-input quotient
identity uses the precise independently reduced signed constructor.
Extensionality is not merely a host proof: the PA certificate proves
natural quotient/remainder split uniqueness equivalence with remainder
bounds, transferred under signed balance for either modulus sign and
the zero-divisor case. Nine new IntDivExtSupport bridge declarations and
five DivFinalSupport declarations independently audit zero axioms. They
are support, not source coverage.

Observed timing: 3 order reference checks ~2.83s, kernel/emit/standalone
1m24s, overlapping host/fresh ~1m40. Two quotient reference checks passed,
strict receipts 25.56s, then host import after independently reconstructing
one negative-predecessor reduction (~13s). Extensionality reference
check passed, strict receipt 13s, independent host/fresh ~22s. Development
and interpretation work separate.

## Scope of the broad scan

The entire pinned public catalog has 202,058 individually named theorem
slots (202,056 unique names; six separately indexed unresolved slots).
The whole-catalog scanner tested those unique names against the currently
imported Mathlib integer environment (~689 compiled dependency modules),
resolved 10,286 actual theorem types, and recognized 128 in the conservative
signed arithmetic/div/mod/modEq/Dvd grammar. 191,770 names were not imported
rather than judged outside PA. All 128 recognized names were already in
the prior 4,533 heuristic lane. Comparing the published base supplementary
ledger plus the actual subsequent cloud source fragments, all 128 recognized
names now have exact verified records. This is a saturation statement about
this narrow compiled grammar and imported module environment, not a claim
that the full Mathlib PA-compatible target is 128 or that other types
cannot be arithmetically represented.

Scanner source, exact name list, recognized elaborated ASTs, timing and
source-name reconciliation table are provided for reproduction.

## Reproduce

Use the pinned Peanis checker independently on each task/proof, then run
each standalone replay with LEAN_PATH empty. Set LEAN_PATH to the prior
cohort compiled modules and pinned Mathlib import path. Build the new
DivFinalSupport and IntDivExtSupport modules, then each OrderDvdReplay,
DivFinalReplay, ExtReplay throwaway proof module with the existing common
prelude, and compile each respective Port module. Independently import its
Fresh and RawFresh scripts. The latter explicitly register a theorem at
the original raw Mathlib type and check its complete axiom dependencies,
not only a normalized type. Merge the new cohort and deduplicate/append
its root supplementary scope fragment; no global changes or push included.
