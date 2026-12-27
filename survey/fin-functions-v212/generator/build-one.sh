#!/usr/bin/env bash
set -eu
base=/workspace/scratch/ea06fa646b6d
cd "$base/peanlib-fin-cloud-lane/signed-mod-fold"
export LEAN_PATH="$PWD:$base/peanis-pinned/.lake/build/lib/lean:$base/mathlib-pinned/.lake/build/lib/lean"
for d in "$base"/mathlib-pinned/.lake/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi; done
lean="$base/toolchains/lean-4.33.1-linux/bin/lean"
for name in "$@"; do
  mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  free=$(df -B1 "$PWD" | awk 'NR==2{print $4}')
  if [ "$mem" -lt 5767168 ] || [ "$free" -lt 2684354560 ]; then echo "HOLD resources: mem_kB=$mem disk=$free"; exit 75; fi
  printf 'BUILD %s mem_kB=%s disk=%s\n' "$name" "$mem" "$free"
  "$lean" -M 2048 -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { tail -35 "$name.log"; exit 1; }
  printf 'PASS %s %s bytes\n' "$name" "$(stat -c%s "$name.olean")"
done
