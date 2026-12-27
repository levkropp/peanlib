#!/bin/bash
set -euo pipefail
base=/workspace/scratch/ea06fa646b6d
w=$base/local-nat-cloud/.work/elliptic-atom
q=$base/local-nat-cloud/.work/quad-classes
root=$base/mathlib-pinned
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH"
cd "$w"
ml="$(find "$root/.lake/packages" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | paste -sd ':' -)"
for mod in "$@";do
 [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 8388608 ] || { echo 'memory guard HOLD';exit 24; }
 [ "$(df -B1 "$w"|tail -1|awk '{print $4}')" -ge 3221225472 ] || { echo 'disk guard HOLD';exit 25; }
 if [[ "$mod" == HalfReplay || "$mod" == HalfArithmetic || "$mod" == AtomIndexReplay || "$mod" == AtomIndexArithmetic ]];then
  LEAN_PATH="$PWD" lean --root=. -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || { cat "$mod.log";exit 1; }
 else
  LEAN_PATH="$PWD:$q:$q/support:$q/add-receipt:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml" lean --root=. -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || { cat "$mod.log";exit 1; }
 fi
 echo "$mod stock PASS"
done
