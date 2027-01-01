#!/usr/bin/env bash
set -euo pipefail
# Run from an isolated public/candidate Peanlib checkout after the exact
# endpoint packet has landed. The endpoint generator is intentionally not rerun
# because that source is already credited in this later release.
repo=$(pwd -P)
packet="$repo/survey/desktop-semantic-gosper-step-exact"
endpoint="$repo/survey/desktop-semantic-gosper-endpoint-exact"
: "${MATHLIB_ROOT:?Set isolated Mathlib checkout path}"
: "${LEAN_BIN:?Set official Lean 4.33.1 executable}"
[[ $(git -C "$MATHLIB_ROOT" rev-parse HEAD) = 0df444a360eaa60ab8c11dca51a86af692955474 ]]
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
work=$(mktemp -d)
mkdir -p "$work/logs" "$work/canonical-add" "$work/canonical-product" "$work/canonical-witness"
echo "independent stock scratch: $work"
mlpath="$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do [[ ! -d "$p" ]] || mlpath="$mlpath:$p"; done
for mod in Data/NNRat/Lemmas Combinatorics/Enumerative/Catalan/Basic; do
  dest="$MATHLIB_ROOT/.lake/build/lib/lean/Mathlib/$mod.olean"
  if [[ ! -f "$dest" ]]; then
    mkdir -p "$(dirname "$dest")"
    LEAN_PATH="$mlpath" "$LEAN_BIN" -j 1 -M 8192 -R "$MATHLIB_ROOT" -o "$dest" "$MATHLIB_ROOT/Mathlib/$mod.lean" > "$work/logs/$(echo "$mod" | tr / _).log" 2>&1
  fi
done
add="$repo/survey/nnrat-complete-v8/evidence/ratfractionadd_29b9a6e6c979dcec"
prod="$repo/survey/rat-product/receipts/rat_product_cross_reduce"
old="$repo/survey/checked-fermat-rat-equiv-exact-cohort/evidence"
primary="$repo/survey/finite-data/gosper-step-semantic"
cp "$primary/Replay.lean" "$work/Replay.lean"
cp "$add/Replay.lean" "$work/canonical-add/Replay.lean"
cp "$prod/Replay.lean" "$work/canonical-product/Replay.lean"
cp "$repo/replays/nat_succ_dvd_central_binom.lean" "$work/canonical-witness/Replay.lean"
cp "$old/RatFLTAddReplay.lean" "$old/RatFLTAddArithmetic.lean" "$work/"
for n in GosperProdReplay GosperProdArithmetic GosperEndPA GosperLiteral GosperEndpoint; do cp "$endpoint/$n.lean" "$work/"; done
for n in GosperChooseCompare GosperWitnessReplay GosperStepPA GosperStepLiteral GosperStepExact Final-Step-Gate; do cp "$packet/$n.lean" "$work/"; done
while read -r n; do [[ -n "$n" ]] || continue; cp "$repo/survey/nnrat-complete-v9/$n.lean" "$work/"; done < "$endpoint/support-build-order.txt"
for x in canonical-add canonical-product canonical-witness; do LEAN_PATH= LEAN_SRC_PATH= "$LEAN_BIN" -j 1 -M 8192 -R "$work/$x" "$work/$x/Replay.lean" > "$work/logs/$x.log" 2>&1; done
for n in Replay RatFLTAddReplay GosperProdReplay GosperWitnessReplay; do LEAN_PATH= LEAN_SRC_PATH= "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done
cmp "$work/logs/canonical-add.log" "$packet/CanonicalAdd.stock.log"
cmp "$work/logs/canonical-product.log" "$packet/CanonicalProduct.stock.log"
cmp "$work/logs/canonical-witness.log" "$packet/CanonicalWitness.stock.log"
for n in Replay RatFLTAddReplay GosperProdReplay GosperWitnessReplay; do cmp "$work/logs/$n.log" "$packet/$n.stock.log"; done
export LEAN_PATH="$work:$mlpath"
while read -r n; do [[ -n "$n" ]] || continue; "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done < "$endpoint/support-build-order.txt"
for n in RatFLTAddArithmetic GosperProdArithmetic GosperEndPA GosperLiteral GosperEndpoint GosperChooseCompare GosperStepLiteral GosperStepPA GosperStepExact; do "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done
cmp "$work/logs/GosperStepPA.log" "$packet/GosperStepPA.stock.log"
"$LEAN_BIN" -j 1 -M 8192 -R "$work" "$work/Final-Step-Gate.lean" > "$work/logs/Final-Step-Gate.log" 2>&1
cmp "$work/logs/Final-Step-Gate.log" "$packet/Final-Step-Gate.stock.log"
node "$packet/generator/package.mjs" "survey/desktop-semantic-gosper-step-exact"
node tools/merge-scope-evidence.mjs survey/desktop-semantic-gosper-step-exact/entries.json
printf 'Four canonical roots, all aliases and full literal original Gosper step stock gate passed. Logs: %s\n' "$work/logs"
