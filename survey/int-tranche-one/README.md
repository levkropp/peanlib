# Independent cloud signed integer exact tranche 1

Pins: Lean 4.33.1, Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and Peanlib public base
744496d0d87ac200a2a875ce690cd960ba0eb7af.

This cohort uses 19 independently pinned first-order PA certificates to prove
20 distinct source-indexed Int source theorem types exactly in Lean. Each
source type is compared by Lean definitional equality against the actual
imported Mathlib theorem TYPE, with no use of the original proof. Every
proof and fresh import is audited for zero axioms. The pred_nat_succ PA pin
is reused for natCast_pred_of_pos (with independent exact host proof), as
explicitly recorded in the supplementary fragment. No extra classical
premises; no new checker rules; no global ledger changes.

Raw integer coordinates (p,n) represent p−n. Universal Int variables are
encoded by their positive/negative Nat coordinates; zero/add/sub/neg/mul
are raw pair expressions. Equalities are cross-sum natural equalities,
strict order is a successor order equation, and the negative existential
translation is recovered by a constructive Nat decidability argument. The
shared IntSemantic bridge explicitly audits all needed lemmas independently.
A predecessor-gap port uses independent recursive Nat subtraction
cancellation to avoid stock Lean's propext dependency.

## Integration

Copy the survey/int-tranche-one directory in this archive into the current
Peanlib checkout and append the entries from scope-evidence-fragment.json
to sources/scope-evidence.json, maintaining source-name deduplication. The
fragment names explicit shared task/proof/replay paths and comparison/fresh
import artifacts; all hashes reconcile with the source files included. Do
not alter existing canonical or supplemental ledgers. Merge only these
new source entries after rechecking the cohort. The aggregate Lean host
module groups the independently emitted checker certificates into uniquely
named namespaces and one identical prelude. No permission to push main
was used.

## Reproduction

From the cohort folder (survey/int-tranche-one), use stock Lean and the pinned
Peanis checkout. Set PEANIS_ROOT and MATHLIB_ROOT to their actual absolute
paths. The local Mathlib cache only needs Data/Int/Lemmas, Data/Int/Bitwise
and Algebra/Group/Int/Defs (plus dependencies). On POSIX:

```sh
P="$PEANIS_ROOT/.lake/build/bin/peanis"
for f in tasks/*.json; do
  id=$(basename "$f" .json)
  "$P" verify "proofs/$id.json" "$f"
  LEAN_PATH='' LEAN_SRC_PATH='' lean "replays/$id.lean"
done

mkdir -p .build
export LEAN_PATH="$PEANIS_ROOT/.lake/build/lib/lean:$PWD/.build"
lean --root=host -o .build/SignedEncoding.olean host/SignedEncoding.lean
lean --root=host -o .build/IntSemantic.olean host/IntSemantic.lean
lean --root=host -o .build/IntTrancheReplays.olean host/IntTrancheReplays.lean
ML_PATH=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$ML_PATH:$LEAN_PATH"
lean --root=host -o .build/IntPorts.olean host/IntPorts.lean
lean host/IntPortsFreshImport.lean
```

Adapt shell syntax to PowerShell on the owner's PC. All 19 individual
standalone replays contain the six-declaration Peanlib audit. The combined
host source and fresh import report 20 exact zero-axiom source names apiece.
The generator int_tranche.py gives the raw signed translation and ordinary
proof recipes. Supplementary source paths are independent of the global
library generator (they are not appended to the reusable library count
without a separate registration and build).
