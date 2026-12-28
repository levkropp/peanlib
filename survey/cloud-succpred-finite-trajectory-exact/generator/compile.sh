#!/bin/bash
set -euo pipefail
R=$(realpath ../..)
export PATH="$R/toolchains/lean-4.33.1-linux/bin:$PATH" LEAN_PATH="$PWD:$R/mathlib-pinned/.lake/build/lib/lean:$(find "$R/mathlib-pinned/.lake/packages" -path '*/.lake/build/lib/lean' -type d|paste -sd: -)" LEAN_NUM_THREADS=1
for m in Replay GroupedPort CastMapPrimePort ArchDraft; do
 if [ -f "$m.olean" ] && [ "$m.olean" -nt "$m.lean" ]; then continue; fi
 echo "START $m"; lean -M 4096 -T 10000000 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }; echo "PASS $m"
done
