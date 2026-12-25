# Automatic signed sign/unit exact tranche (13 new source types)

Pinned Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on previously
verified survey/int-tranche-one and survey/int-tranche-two host modules.
No cloud changes published, no global coverage ledger modified.

## Verified result

13 distinct source-indexed Int multiplication-sign and unit-product source
theorems, discovered from their actual elaborated types, received
automatically generated PA proof tasks and exact host aliases. Every
independent PA certificate was kernel-verified, emitted and passed the
six-declaration stock Lean standalone Peanlib audit; every generated source
alias was checked definitionally equal to the actual imported theorem type
and independently freshly imported with empty axiom dependency lists.
No manually written source-specific proof or use of the existing Mathlib
theorem proof. All 13 are new exact supplementary matches.

## Scalable recognition and proof generation

1. Parse the published scope explorer's 4,533 signed/rational source
   slots in 479 modules. Actual source theorem identifiers and locations
   are in scanner/signed-scan-lane.json. Download the pinned cache for
   these modules (4,185 cached compilation files total).
2. SignedTypeScanner.lean reads **only theorem types** from the Lean
   environment; it recognizes concrete Nat/Int expressions, casts,
   add/sub/neg/mul and equality/inequality/propositional operators.
   No proof terms inspected. Batch files/logs/recognized ASTs preserve
   the full 4,533-slot scan. The initial strict grammar recognized only
   31 of 4,533 actual types, so the remaining 4,502 are unrecognized,
   not declared impossible. Rat normalization and order proofs in the
   pinned host depend on propext, Classical.choice and Quot.sound; the
   scanner deliberately does not grant Rat credit from these.
3. sign_case_generator.py turns 13 previously unported universally
   quantified two-Int-variable ASTs into finite sign/magnitude partitions
   {0, +1, -1, +(n+2), -(n+2)}. Every source Int value belongs to a
   case, no narrower specialization. It proves each polynomial/inequality
   case uniformly by PA proofs, combines all 25 cases in a single closed
   arithmetic target, and rejects any insufficient case. Candidate pins
   are named by a hash of their immutable arithmetic input.
4. generate_sign_host.py translates the signed codes' interpretation
   recursively using the shared axiom-free IntAutoSemantic helpers. It
   emits a Lean proof tree covering all cases, derives each branch from
   the actual PA certificate's negative translation via local decidable
   arithmetic, and checks exact source type and fresh import. PA and host
   proof evidence are stored independently; only fully audited results
   become ledger records.

## Timing, measured UTC on the cloud computer, 2026-12-25

- Cache retrieval (existing 702 modules + 3,483 downloads) was one-time.
- 24 scan batches, two at once: 16:33:10–16:33:47, about 37 s for 4,533
  exact source types.
- Automatic PA formula/proof tree generation: 16:38:09.813–09.924,
  about 0.11 s for all 13 new candidates. All 13 pinned checker results
  returned in the approximately 5 s output window 16:38:19–23.
- Full kernel verification, emission, standalone Peanlib six-declaration
  replay, and receipt creation: approximately 105–115 s with two workers
  (first verify result 16:39:00, last receipts 16:40:46).
- Independent host replay/actual imported type comparison/fresh-import
  compilation: approximately 55–60 s with two workers (first compile
  output 16:40:58, final completion around 16:41:50).
- **Exact source theorem types: 13/13.** All PA and host output explicitly
  reconciled. Script implementation time is separate from batch runtime.

## Integrate

Copy survey/int-auto-sign-cohort into Peanlib and append only the 13 entries
from scope-evidence-fragment.json. They explicitly reference each independent
PA pin, proof, replay, receipt, generated exact comparison source and fresh
import source. Verify uniqueness against the current canonical and supplementary
ledgers; run existing ledger validation/progress before publication.
Do not count the other scanner slots as verified.

Reproduce with pinned Lean/Peanis/Mathlib. From this cohort directory,
after prior cohorts have been rebuilt per their READMEs:

```sh
P="$PEANIS_ROOT/.lake/build/bin/peanis"
for f in tasks/*.json; do
 id=$(basename "$f" .json)
 "$P" verify "proofs/$id.json" "$f"
 LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done
mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/../int-tranche-one/.build:$PWD/../int-tranche-two/.build:$PWD/.build"
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/IntAutoSemantic.olean host/IntAutoSemantic.lean
for f in host/AutoReplay_*.lean; do
 id=$(basename "$f" .lean)
 suffix=${id#AutoReplay_}
 lean --root=host -o ".build/$id.olean" "$f"
 lean --root=host -o ".build/AutoPort_$suffix.olean" "host/AutoPort_$suffix.lean"
 lean "host/AutoFresh_$suffix.lean"
done
```

Adapt this POSIX script to PowerShell. Each AutoReplay module imports the
previous cohort's shared pinned replay prelude (including block replay
definitions) and contains its individually emitted certificate namespace,
renamed only to avoid collisions. The standalone replays remain original
independent checker emissions with the six-declaration Peanlib audit.

Scanner driver paths point to the independent cloud checkout layout.
The emitted source manifests and code are included; regenerate the batches
from signed-scan-lane.json using the same 20-module grouping if desired.
SQL-like lexical routes or source theorem name guesses do not establish
PA expressibility; the exact proof audits are what count.
