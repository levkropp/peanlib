#!/usr/bin/env bash
set -euo pipefail
# Run from an isolated exact public/candidate Peanlib checkout. MATHLIB_ROOT must
# be an isolated pinned Mathlib checkout, with its exact dependency cache.
repo=$(pwd -P)
packet="$repo/survey/desktop-semantic-gosper-endpoint-exact"
: "${MATHLIB_ROOT:?Set exact pinned isolated Mathlib checkout path}"
: "${LEAN_BIN:?Set official Lean 4.33.1 executable absolute path}"
[[ $(git -C "$MATHLIB_ROOT" rev-parse HEAD) = 0df444a360eaa60ab8c11dca51a86af692955474 ]]
"$LEAN_BIN" --version | grep -F 'version 4.33.1'
work=$(mktemp -d)
mkdir -p "$work/logs" "$work/canonical-add" "$work/canonical-product"
echo "independent stock scratch: $work"
mlpath="$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do [[ ! -d "$p" ]] || mlpath="$mlpath:$p"; done
# The verified desktop pinned cache had all direct imports for these two source
# modules. If not present, compile those exact pinned sources only; no cache
# download or modification of the Peanlib source checkout.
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
primary="$repo/survey/finite-data/gosper-end-semantic"
cp "$primary/Replay.lean" "$work/Replay.lean"
cp "$add/Replay.lean" "$work/canonical-add/Replay.lean"
cp "$prod/Replay.lean" "$work/canonical-product/Replay.lean"
cp "$old/RatFLTAddReplay.lean" "$old/RatFLTAddArithmetic.lean" "$work/"
for n in GosperProdReplay GosperProdArithmetic GosperEndPA GosperLiteral GosperEndpoint Final-Gate; do cp "$packet/$n.lean" "$work/"; done
while read -r n; do [[ -n "$n" ]] || continue; cp "$repo/survey/nnrat-complete-v9/$n.lean" "$work/"; done < "$packet/support-build-order.txt"
for x in canonical-add canonical-product; do LEAN_PATH= LEAN_SRC_PATH= "$LEAN_BIN" -j 1 -M 8192 -R "$work/$x" "$work/$x/Replay.lean" > "$work/logs/$x.log" 2>&1; done
for n in Replay RatFLTAddReplay GosperProdReplay; do LEAN_PATH= LEAN_SRC_PATH= "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done
cmp "$work/logs/canonical-add.log" "$packet/CanonicalAdd.stock.log"
cmp "$work/logs/canonical-product.log" "$packet/CanonicalProduct.stock.log"
for n in Replay RatFLTAddReplay GosperProdReplay; do cmp "$work/logs/$n.log" "$packet/$n.stock.log"; done
export LEAN_PATH="$work:$mlpath"
while read -r n; do [[ -n "$n" ]] || continue; "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done < "$packet/support-build-order.txt"
for n in RatFLTAddArithmetic GosperProdArithmetic GosperEndPA GosperLiteral GosperEndpoint; do "$LEAN_BIN" -j 1 -M 8192 -R "$work" -o "$work/$n.olean" "$work/$n.lean" > "$work/logs/$n.log" 2>&1; done
"$LEAN_BIN" -j 1 -M 8192 -R "$work" "$work/Final-Gate.lean" > "$work/logs/Final-Gate.log" 2>&1
cmp "$work/logs/Final-Gate.log" "$packet/Final-Gate.stock.log"
node "$packet/generator/package.mjs" "survey/desktop-semantic-gosper-endpoint-exact"
node tools/merge-scope-evidence.mjs survey/desktop-semantic-gosper-endpoint-exact/entries.json
printf 'All three PA receipts, clean Rat support, literal native endpoint and fresh gate passed. Scratch logs: %s\n' "$work/logs"
