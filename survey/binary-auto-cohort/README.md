# Automatic exact binary-number cohort: 14 new source theorem types

Pinned Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Depends on the earlier
int-tranche-one, int-tranche-two, and int-auto-sign-cohort host infrastructure.
No global ledger modifications or cloud push.

**14 distinct exact source theorem types**, using **10 deduplicated PA
certificate pins**. Every PA certificate passed the six-declaration
standalone Peanlib audit. Each source alias was individually compared to
its actual imported theorem type by Lean definitional equality, and all
14 freshly imported and re-audited with zero axioms and no extra premises.
Shared receipt paths are explicit for each source alias.

## Binary representation and guardrails

Mathlib's original PosNum/Num successor, addition, multiplication and
injectivity proof implementations have axiom dependencies, so BinaryNat.lean
independently rebuilds the interpretation using structural recursion,
positive binary representations, arithmetic congruence, explicit binary
parity separation, and decode injectivity. Its 18 named interpretation
lemmas all audit with zero axioms. These are foundational HOST
interpretation results: **their source theorem names are deliberately
excluded from this exact-port cohort**. The cohort verifies separate
binary polynomial identities and a concrete strict-order bit comparison,
then transfers their actual arithmetic certificates by BinarySemantic
compositional interpretation.

The compiled source-type scanner recognized 28 of 219 actual source
slots in the binary-number family (including root names from 4 cached
modules), including several interpretation results. The actual automatic
proof pipeline found 14 eligible source candidates after exclusions:
PosNum.one_add, add_one, add_succ, bit0_of_bit0, bit1_of_bit1,
cmp_to_nat_lemma, cast_to_num; Num.add_zero, zero_add, add_one, add_succ,
bit0_of_bit0, bit1_of_bit1, bit1_succ.

The remaining unsupported statements are not declared non-PA. In
particular there is room to develop the comparison, division/mod,
conversion and ZNum signed-binary semantics as separate reusable host
interpretations before certifying exact arithmetic targets.

## Timing (UTC on December 25, 2026)

- Compiled scanner over 219 source types: 16:48:15–16:48:24, about 9.5 s
  including scanner preparation/compile and already cached modules.
- Automatic proof task/recipe generation: 16:50:09.698–09.702, under 0.01 s,
  14 source proposals and 10 unique arithmetic pins. Pinned checker
  passed all ten in about 5 s.
- Kernel verification, emission and six-declaration standalone PA replay:
  first verification output 16:50:35, last receipt 16:50:54,
  approximately 22–25 s total with four parallel workers.
- Combined replay/host exact type checker and independent fresh import:
  outputs 16:51:12, 16:51:15 and 16:51:17, approximately 7–10 s total.
- Exact source matches: **14/14 candidates**. Foundational bridge
  development and scanner/generator implementation time is separate.

## Integration

Merge survey/binary-auto-cohort and append its root scope-evidence-fragment
entries to the existing supplementary source ledger after deduplication.
No canonical scanner or ledger updates required. All task/proof/replay/
receipt and host comparison/fresh import paths are explicit, with exact
hashes. The checked task/support artifact count is not automatically the
reusable registered library count.

## Reproduce

After rebuilding the earlier three cohorts from their respective READMEs,
set the pinned Lean executable, PEANIS_ROOT and MATHLIB_ROOT. From this
cohort's folder:

```sh
P="$PEANIS_ROOT/.lake/build/bin/peanis"
for f in tasks/*.json; do
 id=$(basename "$f" .json)
 "$P" verify "proofs/$id.json" "$f"
 LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done
mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/../int-tranche-one/.build:$PWD/../int-tranche-two/.build:$PWD/../int-auto-sign-cohort/.build:$PWD/.build"
lean --root=host -o .build/BinaryAutoReplays.olean host/BinaryAutoReplays.lean
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/BinaryNat.olean host/BinaryNat.lean
lean --root=host -o .build/BinarySemantic.olean host/BinarySemantic.lean
lean --root=host -o .build/BinaryAutoPorts.olean host/BinaryAutoPorts.lean
lean host/BinaryAutoFreshImport.lean
```

Adapt shell syntax to Windows PowerShell. The previous automatic cohort
README covers compiling IntAutoSemantic. The current aggregate independent
replay bodies are renamed into unique namespaces and import the existing
pinned common replay prelude. The scanner and generator files are included
alongside actual recognition outputs and source manifest; original driver
paths use the cloud worktree layout.
