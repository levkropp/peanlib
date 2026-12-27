#!/bin/bash
set -euo pipefail
base=/workspace/scratch/ea06fa646b6d
w=$base/local-nat-cloud/.work/zmod-zero-domain
root=$base/mathlib-pinned
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH"
cd "$w"
ml="$(find "$root/.lake/packages" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | paste -sd ':' -)"
guard() { [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 8388608 ] || { echo 'memory guard HOLD';exit 24; }; [ "$(df -B1 "$w"|tail -1|awk '{print $4}')" -ge 3221225472 ] || { echo 'disk guard HOLD';exit 25; }; }
for mod in "$@";do
 guard
 if [ "$mod" = Replay ] || [ "$mod" = Arithmetic ];then
   (cd cloud_int_ring_bundle; LEAN_PATH="$PWD" LEAN_SRC_PATH='' lean --root=. -o "$mod.olean" "$mod.lean") >"cloud_int_ring_bundle/$mod.stock.log" 2>&1 || { cat "cloud_int_ring_bundle/$mod.stock.log";exit 1; }
 elif [ -f "support/$mod.lean" ];then
   (cd support; LEAN_PATH="$PWD:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml" lean --root=. -o "$mod.olean" "$mod.lean") >"support/$mod.log" 2>&1 || { cat "support/$mod.log";exit 1; }
 elif [ "$mod" = Host ];then
   (cd cloud_int_ring_bundle; LEAN_PATH="$PWD:$w/support:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml" lean --root=. -o "$mod.olean" "$mod.lean") >"cloud_int_ring_bundle/$mod.log" 2>&1 || { cat "cloud_int_ring_bundle/$mod.log";exit 1; }
 else
   LEAN_PATH="$PWD:$PWD/support:$PWD/cloud_int_ring_bundle:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml" lean --root=. -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || { cat "$mod.log";exit 1; }
 fi
 echo "$mod stock PASS"
done
