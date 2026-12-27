#!/bin/bash
set -euo pipefail
base=/workspace/scratch/ea06fa646b6d
w=$base/local-nat-cloud/.work/binary-class
root=$base/mathlib-pinned
export PATH="$base/toolchains/lean-4.33.1-linux/bin:$PATH"
cd "$w"
ml="$(find "$root/.lake/packages" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | paste -sd ':' -)"
export LEAN_PATH="$PWD:$PWD/support:$PWD/scope_binary_strict_signed:$root/.lake/build/lib/lean:$base/peanis-pinned/.lake/build/lib/lean:$ml"
guard() {
 while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 8000000 ];do sleep 15;done
 [ "$(df -B1 "$w"|tail -1|awk '{print $4}')" -ge 3221225472 ] || exit 24
}
for mod in "$@";do
 guard
 if [ -f "support/$mod.lean" ]; then
   (cd support; lean --root=. -o "$mod.olean" "$mod.lean") > "support/$mod.log" 2>&1 || { cat "support/$mod.log";exit 1; }
 else
   lean --root=. -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log";exit 1; }
 fi
 echo "$mod stock PASS"
done
