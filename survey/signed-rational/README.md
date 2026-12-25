# Cloud-verified signed / rational PA development

## Status

- Pinned Lean 4.33.1 Linux (Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- Pinned Peanis `eeb77c79c5cb80abfa709301af9cc02f0c346081`; build and audit passed 1,076 zero-axiom project theorems.
- Published Peanlib integration base `80418860e22a938130307a091a1dd2370eda0d00`.
- Pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- 22 PA→PA certificate tasks: all independently accepted by `peanis verify`, emitted and checked in stock Lean; the Peanlib extended replay audit has **six zero-axiom declarations per task**. No source theorem import, `sorry`, choice, or checker modification.
- 22 separate axiom-free Lean representation and cross-product theorems in SignedEncoding.lean.
- **One exact Mathlib port:** `Int.natAbs_surjective` (`Mathlib/Data/Int/Basic.lean:57`), derived from the actual `signed_natabs_surjective` PA certificate. SignedNatAbsPort.lean removes the negative-translation wrapper constructively using explicit bounded search, not excluded middle. SignedMathlibAlias.lean checks definitional equality to the actual imported Mathlib theorem type, checks zero axioms, and SignedMathlibFreshImport.lean verifies the freshly compiled alias. No use of the original theorem as a proof. This is now recorded as a supplementary exact source match in Peanlib’s evidence ledger. The 22 generator-compatible library tasks were independently regenerated and verified against the pinned local checker.

## Representation

A raw pair `(p,n): Nat×Nat` represents `p-n`. Canonical pairs satisfy `p*n=0`; this includes exactly one zero pair. Equality and order of differences are arithmetic `p+m = n+q` and `p+m ≤ n+q`. Addition forms `(p+q,n+m)`; multiplication forms `(p*q+n*m,n*q+p*m)`; negation swaps coordinates; normalize the raw result. Normalization has verified PA totality, canonical uniqueness and graph functionality. The Lean representation theorems independently identify these graphs with actual Lean Int operations. The Nat absolute value of a canonical pair is `p+n`, and surjectivity has a PA witness task and exact host bridge.

Rational inputs use the existing Peanis `[p,n,d]` convention representing `(p-n)/(d+1)`, with strictly positive denominator. qeq/qle are cross-multiplication relations. PA verifies additive/multiplicative commutativity, associativity, identities, additive inverse and positive denominator/numerator scale invariance. The two associativity proofs were split into small polynomial numerator lemmas, avoiding kernel exhaustion. These are proofs about rational codes, **not** claims of full gcd normalization or exact Mathlib Rat field theorem ports. A choice-free bridge to actual Rat and exact gcd convention are future work.

## Repository integration

The canonical 22 integration pins, proofs, replays and receipts are in the repository’s `tasks/`, `proofs/`, `replays/` and `evidence/` directories. This directory retains the original NatAbs bundle required by the exact host comparison, the original-task generator, and the full package manifest. The complete original cloud archive supplied all independent receipts before canonical regeneration.

## Package contents

- `signed_tasks.py`: reproducible named-variable generator for the original immutable tasks and proof recipes.
- `original/tasks` (22 original task pins), `original/drafts`, `original/verify` (kernel receipts), `original/replays`, and `original/replay-audit`.
- `peanlib-receipts/`: same original pins, with conventional Peanlib evidence and standalone replays containing the additional PA derivability/soundness/consistency audits.
- `host/`: exact semantic interpretation source, PA-derived no-EM bridge, actual Mathlib type-match proof and fresh-import test, and all corresponding audit logs.
- `integration/`: a normal Peanlib generator module, 22 recipe rows, and small merge patch to register 10 named predicates. JavaScript registration was checked against the pinned public Peanlib clone. Actual new integration task pins use **expanded primitive formulas** for nine rational code identities to avoid skipped tuple-first-argument in the existing generic specializer. The original nine qeq task pins and verified replay outputs are preserved; the primitive formula is the exact expanded goal reported by the checker. Their integration pins must be regenerated and verified (do not copy incompatible qeq receipts or silently change a pin), using the commands below.
- `manifest.json`: inventory and SHA-256 of each original pin/proof/replay and the six audited declarations.

## Reproduce the evidence independently

With the pinned built Peanis checkout and Lean 4.33.1 on PATH, for each ID:

```sh
P=/path/to/peanis/.lake/build/bin/peanis
"$P" verify original/drafts/ID.json original/tasks/ID.json
"$P" emit original/drafts/ID.json original/tasks/ID.json > FreshReplay.lean
lean FreshReplay.lean
lean peanlib-receipts/replays/ID.lean
```

To reproduce the exact imported Mathlib type check, make a temporary build folder and use the pinned Peanis and the pinned Mathlib checkout's Lake env:

```sh
mkdir -p .build
cp original/replays/signed_natabs_surjective.lean .build/SignedNatAbsReplay.lean
export LEAN_PATH=/path/to/peanis/.lake/build/lib/lean:$PWD/.build
lean --root=.build -o .build/SignedNatAbsReplay.olean .build/SignedNatAbsReplay.lean
lean --root=host -o .build/SignedEncoding.olean host/SignedEncoding.lean
lean --root=host -o .build/SignedNatAbsPort.olean host/SignedNatAbsPort.lean
ML_PATH=$(cd /path/to/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/SignedMathlibAlias.olean host/SignedMathlibAlias.lean
lean host/SignedMathlibFreshImport.lean
```

My cloud used `lake exe cache get Mathlib/Data/Int/Basic.lean` (133 cached modules), no full Mathlib build.

## Integrate in main Peanlib checkout

1. Copy the two files in integration/tools into the repository tools directory. Merge the two tiny registration edits in integration/register.diff (if your local main has advanced, append import './signed-codes.mjs' to tools/proofs.mjs; import signedPatterns into tools/definitions.mjs and spread it into definitions).
2. With existing Peanis root and Lean pin set, run:
   ```sh
   IDS=$(node --input-type=module -e "import {entries} from './tools/proofs.mjs'; console.log([...entries.keys()].filter(k=>k.startsWith('signed_')||k.startsWith('rational_')).join(' '))")
   node tools/tasks.mjs init $IDS
   node tools/tasks.mjs build $IDS
   node tools/verify.mjs --refresh --jobs 4 $IDS
   node tools/library.mjs build
   node tools/progress.mjs --write
   ```
   Adapt environment and shell syntax for PowerShell. The regenerated tasks/proofs must be independently verified in the repository's normal workflow. The separate original bundles are not a substitute for a fresh generator-compatible receipt. Do not alter preexisting task pins.
3. Add the separately checked `Int.natAbs_surjective` source name and exact type/bridge evidence through the existing supplementary scope mechanism (or broaden Scan/translate only once a fully general signed graph grammar is planned). Rerun the source comparison and fresh import before increasing the exact Mathlib ledger. Do not count the other 21 PA helpers as new exact Mathlib ports.
4. Keep the proof generator, immutable pins, checked proofs and named graph templates separate from the trusted Peanis kernel. Do not add any axioms or publish until the owner has reviewed.

The cloud worker did not push; the coordinating integration subsequently published the verified library changes. All formal results and audits are included; the integration process may regenerate canonical dependency closure and source receipts, which can differ byte-for-byte from the independent original proofs while preserving the checked formula.
