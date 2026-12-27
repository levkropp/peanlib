#!/bin/bash
set -euo pipefail
base=/workspace/scratch/ea06fa646b6d
w=$base/local-nat-cloud
cd "$w"
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH" PEANIS_ROOT="$base/peanis-pinned" PEANIS_FAST_ROOT_V3="$base/peanis-stock-v3"
[ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 8388608 ] || { echo 'memory guard HOLD';exit 24; }
[ "$(df -B1 "$w"|tail -1|awk '{print $4}')" -ge 3221225472 ] || { echo 'disk guard HOLD';exit 25; }
CHECK_ONLY=1 node .work/quad-classes/quad-small-mul-gen.mjs
VERIFY=1 node .work/quad-classes/quad-small-mul-gen.mjs
