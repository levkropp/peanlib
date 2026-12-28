#!/bin/bash
set -euo pipefail
ROOT=/workspace/scratch/ea06fa646b6d
M=$ROOT/mathlib-pinned
export PATH="$ROOT/toolchains/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' -print | paste -sd:)"
for x in Replay FinTableBase FinFindClean FinPredicateSupport FinCountClean FinCountDownward; do
  test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 8388608
  lean --root=. -o "$x.olean" "$x.lean" > "$x.stock.log" 2>&1
done
H=survey/cloud-tuple-threshold-exact/host
lean --root=. -o TupleThresholdPort.olean "$H/TupleThresholdPort.lean" > "$H/TupleThresholdPort.stock.log" 2>&1
