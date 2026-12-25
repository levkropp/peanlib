# Automatic signed congruence: 56 exact Mathlib theorem slots

Pinned Lean 4.33.1; Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. This cohort depends on
Peanlib's already published int-tranche-one and pnat-gcd GraphHost
infrastructure, present in public main 362077116cce0752d5eaaf81d8a114f7af1c2695.

This packet records 56 exact source theorem types, using 55 deduplicated
arithmetic pins. Every underlying PA task was checked, kernel verified,
emitted, independently replayed (six declarations), and documented by the
stock repository reportReplay and serialize implementation. The ordinary
export premise metadata is NOT assumed null: all 55 certificates'
ordinary exports take an explicit decidable-classical-proposition premise.
The unconditional exportedNegative is used instead, and transferred using
a constructive negative-translation adapter for the stable congruence or
divisibility atom. No excluded premise is supplied or assumed by the host
theorems. Each exact source theorem was independently imported with its
actual raw Mathlib type, kernel checked, and audited with no axioms or
additional premises. Raw type dependencies are separately audited: all 56
are empty; these are direct, not normalized, imports. The fresh artifacts
also confirm that the source theorem itself is not used as a proof and
that unconditional exportedNegative is actually used.

## Why the representation matters

Signed integers use a pair of natural-number coordinates x⁺, x⁻, with
interpretation x⁺−x⁻. An arbitrary (not necessarily normalized) witness
pair u,v represents an integer witness. Congruence a ≡ b [ZMOD n] is
the fully first-order arithmetic assertion

    ∃ u v : Nat, a⁺ + (b⁻ + (n⁻u + n⁺v))
                = a⁻ + (b⁺ + (n⁺u + n⁻v)).

Divisibility n ∣ a is the same relation with b=0. This encodes signed
modulus, including zero and negative divisors, without axiom-bearing
integer mod lemmas. IntCongrBridge builds the interpretation independently
by constructive natural Euclidean split and uniqueness, signed remainder
representatives, raw-coordinate congruence transport, and direct
stability. Every one of its 24 named bridge/adapter declarations is
audited zero axioms. Bridge support alone is not counted as a PA theorem
slot. The source coverage consists of the separate exact PA imports.

The elaborated scanner read 434 of 4,533 signed-lane names in the compiled
Mathlib.Data.Int.ModEq import closure; 4,099 were not imported rather
than classified outside PA. It recognized 64 actual source theorem
types in the narrow modular/divisibility grammar. The solver automatically
synthesized 56 valid source candidates in that cohort with 55 distinct task
pins. It represents signed terms as integral polynomials, solves a bounded
polynomial-ideal identity for the target witness and premise coefficients,
splits signed polynomials into nonnegative natural-coordinate terms, and
constructs explicit equality/cancellation proofs. It does not read source
proofs or rely on Mathlib source theorem proofs. All unsupported rows are
listed, not rejected as non-PA. Four nonzero cancellation conditions,
three order cases, and a parity nondivisibility statement are the eight
unsupported rows in the current local grammar.

The entire cloud executor reset partway through bridge development; a
portable support checkpoint preserved progress and exact pinned environment
was reinstalled. Final artifacts were generated in the replacement cloud.

## Reproduce

Rebuild Peanis at the stated pin and build Mathlib.Data.Int.ModEq at the
stated Mathlib pin. In this cohort directory:

```sh
P="$PEANIS_ROOT/.lake/build/bin/peanis"
for f in tasks/*.json; do
 id=$(basename "$f" .json)
 "$P" verify "proofs/$id.json" "$f"
 LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done
mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/../int-tranche-one/.build:$PWD/../pnat-gcd/.build:$PWD/.build"
# The dependency modules are SignedEncoding, IntSemantic, IntTrancheReplays,
# and GraphHost. Build them as documented in their own existing cohort READMEs.
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/IntCongrBridge.olean host/IntCongrBridge.lean
for f in host/ModeqReplay_*.lean; do
 n=$(basename "$f" .lean)
 lean --root=host -o ".build/$n.olean" "$f"
done
for f in host/ModeqPort_*.lean; do
 n=$(basename "$f" .lean)
 lean --root=host -o ".build/$n.olean" "$f"
done
for f in host/ModeqFresh_*.lean host/ModeqRawFresh_*.lean; do
 lean "$f"
done
lean scanner/RawTypeAudit.lean
```

The scanner/driver scripts preserve original cloud workspace layout.
The raw-type and direct raw-declaration dependency logs are separately
included. The proof receipts use the repository's strict exact serialization.
The receipt driver reads tools/records.mjs, not an independently guessed
metadata formula. All proof tasks, checker results, verify results, standalone
audit logs, replay hashes, exact host and raw fresh import paths are
pinned in the root supplementary evidence fragment. Merge the new
survey/int-modeq-auto-cohort folder, append the 56 separate source
entries after deduplication, and rebuild the comparison ledger and site.
No global ledger modification or push is made in this artifact.

## Observed timing (December 25, 2026)

- Narrow compiled import closure: 434 resolved source names, 64 recognized.
  Scanner preparation and compile/run took seconds after Mathlib cache restore.
- Automatic polynomial witness generation: **0.76 s** for 56 source proposals
  and 55 unique PA pins; all 55 reference checks passed in **25.24 s**.
- Verifier + emitter + standalone checker + stock reportReplay: **5m56.42s**
  wall time with two parallel workers (702.62 summed per-pin seconds,
  median 11.9 seconds per pin), all 55 passed.
- Per-pin host and direct raw fresh declarations ran in overlapping
  independent worker pipelines with the standalone verification (~6m total host pipeline). Root
  package logs preserve individual exact and raw audit output.
- Manual development, cloud recovery and reinstallation, and the
  foundational constructive bridge proof are separate from search timings.
