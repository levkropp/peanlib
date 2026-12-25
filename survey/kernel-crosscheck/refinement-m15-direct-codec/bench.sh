#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 2 ]; then echo "usage: bash bench.sh LABEL EXACT_LEAN_EXECUTABLE" >&2; exit 2; fi
label="$1"; lean="$2"
export SLEAN_CDN=0
export LEAN_SRC_PATH=""
mkdir -p "out/$label"
export LEAN_PATH="$(pwd)/out/$label"
"$lean" --version
sha256sum candidate.stream Replay.lean OldCarryReceipt.lean SharedFreshStandalone.lean
for module in Replay Data Quote Topological VerifierCore BoundStream AuthorizedCarryTarget DirectEmitter SharedEmitter; do
  "$lean" -M 4096 -T 10000000 -o "$LEAN_PATH/$module.olean" "$module.lean" > "$LEAN_PATH/$module.log" 2>&1
done
for n in 1 2 3; do
  /usr/bin/time -f "old-baseline-$n wall=%e rss-kb=%M" "$lean" -M 4096 -T 10000000 -o "$LEAN_PATH/OldCarryReceipt.olean" OldCarryReceipt.lean > "$LEAN_PATH/old-$n.log" 2> "$LEAN_PATH/old-$n.time"
  /usr/bin/time -f "direct-shared-$n wall=%e rss-kb=%M" "$lean" -M 4096 -T 10000000 -o "$LEAN_PATH/SharedFreshStandalone.olean" SharedFreshStandalone.lean > "$LEAN_PATH/new-$n.log" 2> "$LEAN_PATH/new-$n.time"
  cat "$LEAN_PATH/old-$n.time" "$LEAN_PATH/new-$n.time"
  grep 'stock kernel addDecl\|directProof.*does not depend\|exported.*does not depend' "$LEAN_PATH/new-$n.log"
done