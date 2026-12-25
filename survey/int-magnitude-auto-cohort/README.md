# Signed magnitude/sign normalization: twelve exact source theorem types

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on existing
signed raw-coordinate, modular and Euclidean quotient graph support:
int-tranche-one, int-tranche-two (replay prelude), pnat-gcd,
int-modeq-auto-cohort, int-divmod-auto-cohort.

12 distinct exact source theorem types use 10 deduplicated PA certificates.
All 10 reference checked, kernel verified, emitted and independently
standalone checked with six declaration audits. Stock reportReplay and
serialize generate actual receipts. All 12 exact source comparisons and
independent fresh kernel checks pass. Nine raw source theorem spellings
reference Mathlib's proof-bearing generic absolute-value lattice instance
and carry raw source-type [propext]; these are explicitly normalized
imports, using a definitionally equal saved theorem with the data-only
core Int max absolute value iabs. Each normalized saved theorem audits
zero axioms and the fresh kernel check compares raw.type with saved.type,
then checks an actual typed assignment at the original raw type. Three
other source types have no raw dependency and are direct, independently
registered at raw.type and audited zero axioms. All twelve saved proofs
have no additional premises and directly use unconditional
Replay.exportedNegative, not the original source theorem or the ordinary
export with EM.

The verified IntMagnitudeBridge independently proves 23 named support
facts axiom-free: data-only signed abs magnitude, conversion from
raw-coordinate normalized magnitude to abs/toNat/sign, natural arithmetic
transfer and truncated subtraction, and connective transfer. These are
not source coverage. The separate AbsDefeqProbe is solely a kernel
definitional-equality test for the proof-bearing raw abs spelling;
it is not part of the saved theorem support module.

The expanded source scanner recognized 41 actual elaborated signatures in
the signed magnitude/sign/abs/toNat/fixed-power grammar, resolving 14,001
theorem types out of 202,056 unique named catalog theorem slots in the
current imported closure. 33 recognized names had not been covered in the
previous exact fragments. Automatic finite sign/magnitude partition search
finds 12 exact candidates, with each PA proof containing explicit
coordinate normalization equations together with the arithmetic branch
assertions. The Lean host extracts these exact normalization facts from the
checked PA export and interprets the actual source terms using the
independent bridge. The 25-branch sign-add equality theorem avoids
sign-ambiguous consequent evaluation in branches where the antecedent
sign equality is false, and proves that negated antecedent arithmetically.
The unrecognized/unimported or unsupported remaining slots are not
declared non-PA.

Observed proof generation ~0.5s; all ten reference checks passed in 7.39s;
10/10 strict kernel/emit/replay/stock reportReplay verification in 1m09.1s
with one worker. Final exact host compilation in 39.06s and independent
direct/normalized fresh typed checks in 41.28s overlapped. All host gates
were repeated after correcting the explicit Nat-to-Int coercion rendering
of one truncation expression and removing the unused raw-defeq probe
from shipped support. Final verified artifact is authoritative.

Rebuild existing checked dependency modules as documented in their own
cohorts, including IntSemantic, IntMoreReplays, IntDivGraph and their
dependencies. Add pinned Mathlib import paths and previous .build paths
to LEAN_PATH. Build host/IntMagnitudeBridge.lean, then each
host/MagnitudeReplay_* and host/MagnitudePort_* module to .olean.
Independently run every host/MagnitudeRawFresh_* and
host/MagnitudeNormalFresh_* source. Independently verify all PA task/proof
pairs and run all standalone replays with LEAN_PATH empty.
Source scanner and generation scripts preserve the cloud path layout.
This archive has no global ledger modification or push. Merge its cohort
folder and append its supplementary fragment after deduplication.
