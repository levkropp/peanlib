#!/bin/bash
set -euo pipefail
base=/workspace/scratch/ea06fa646b6d
w=$base/local-nat-cloud/.work/order-residual
root=$base/mathlib-pinned
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH"
cd "$w"
ml="$(find "$root/.lake/packages" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | paste -sd ':' -)"
export LEAN_PATH="$PWD:$PWD/scope_order_residual:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml"
for mod in "$@";do
 while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 15;done
 [ "$(df -B1 "$w"|tail -1|awk '{print $4}')" -ge 2684354560 ] || exit 24
 lean --root=. -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log";exit 1; }
 echo "$mod stock PASS"
done
