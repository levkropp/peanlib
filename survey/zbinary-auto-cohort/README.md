# Automatic signed binary cohort: 14 new exact source theorem types

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on int-tranche-one,
int-tranche-two, int-auto-sign-cohort and binary-auto-cohort. No global
ledger modifications, no cloud push.

**14 exact source theorem types**, backed by **12 distinct PA task pins**.
Each source alias independently compared by Lean definitional equality to
its actual imported Mathlib theorem type and re-audited after fresh import.
All 14 have zero axioms and no additional premises. Each PA pin passed
the six-declaration Peanlib standalone audit, including PA soundness/consistency receipts. One Iff certificate
(Num.toZNum_inj) has an explicitly conditional ordinary export. Its exact
host proof uses the unconditional negative export and an independently
axiom-free constructive Iff bridge. All twelve receipt fields were
recomputed by the stock reportReplay validator; the affected certificate
and all 14 exact/fresh imports were independently rerun on the pinned
local Lean environment.

ZBinaryNat independently proves the signed binary representation into
the existing normalized pair of natural coordinates. Before this work,
stock Mathlib lemmas used to interpret ZNum bit/succ/pred often depended
on propext, Quot.sound or Classical.choice (Audit.lean documents checks).
The new bridge uses explicit predecessor arithmetic, positivity,
coordinate injectivity, and natural-coordinate equality to avoid those
dependencies. All 14 named foundational bridge lemmas and all 12
adapter lemmas are audited axiom-free. They are support, not source
coverage. The scanner and solver operate on elaborated types only,
without reading source theorem bodies. Universal arbitrary raw
coordinates are stronger than the normalized signed inputs used in
host interpretation; no need to split over signs.

Scanner: 219 theorem names read, 21 recognized, 14 proposed and verified,
7 unsupported (addition/multiplication operations not yet implemented
in the new signed-binary representation). Unsupported is not a statement
about PA definability. Twelve underlying formulas after deduplication.

Verified source names:
Num.zneg_toZNum, Num.zneg_toZNumNeg, Num.toZNum_inj,
Num.toZNum_succ, Num.toZNumNeg_succ, Num.pred_succ;
ZNum.neg_zero, ZNum.zneg_pos, ZNum.zneg_neg, ZNum.zneg_zneg,
ZNum.zneg_bit1, ZNum.zneg_bitm1, ZNum.zneg_succ, ZNum.zneg_pred.

Timing estimates observed in UTC, 2026-12-25: scan preparation and
kernel compile 16:57–16:58 (~8–9s); automatic proof recipe generation
less than 0.1s in two passes; verification/emit/full standalone run
about 30s for 11 pins with four workers, plus ~8s for the final pin.
Aggregate replay and exact host compile/fresh import occurred
approximately 16:59–17:00 (~10s total). Representation design and
manual constructive Lean bridge proof took several minutes separately.

## Integration and reproduction

Merge this folder, then append the 14 root fragment entries to the
current supplementary source-scope ledger after deduplication.
The linked PA receipt slot is not automatically a registered Peanis
library lemma. Rebuild prior cohort modules per their READMEs.

Set PEANIS_ROOT, MATHLIB_ROOT and the pinned Lean executable, then from
the cohort folder:

```sh
P="$PEANIS_ROOT/.lake/build/bin/peanis"
for f in tasks/*.json; do
 id=$(basename "$f" .json)
 "$P" verify "proofs/$id.json" "$f"
 LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done
mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/../int-tranche-one/.build:$PWD/../int-tranche-two/.build:$PWD/../int-auto-sign-cohort/.build:$PWD/../binary-auto-cohort/.build:$PWD/.build"
lean --root=host -o .build/ZBinaryAutoReplays.olean host/ZBinaryAutoReplays.lean
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/ZBinaryNat.olean host/ZBinaryNat.lean
lean --root=host -o .build/ZBinarySemantic.olean host/ZBinarySemantic.lean
lean --root=host -o .build/ZBinaryAutoPorts.olean host/ZBinaryAutoPorts.lean
lean host/ZBinaryAutoFreshImport.lean
```

Scanner and generator scripts preserve the cloud layout paths and
actual manifest/recognition inputs. The verifier appends the existing
Peanlib external standalone checks to the pinned emitter output.
