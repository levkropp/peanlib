#!/bin/bash
set -euo pipefail
ROOT=/workspace/scratch/ea06fa646b6d
M=$ROOT/mathlib-pinned
export PATH="$ROOT/toolchains/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' -print | paste -sd:)"
H=survey/cloud-tuple-threshold-exact/host
lean --root=. "$H/RawTypeAudit.lean" > "$H/RawTypeAudit.log"
lean --root=. "$H/FreshThresholds.lean" > "$H/FreshThresholds.stock.log"
