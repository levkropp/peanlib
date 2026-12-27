#!/usr/bin/env bash
set -euo pipefail
own="$(cd "$(dirname "$0")" && pwd)"; base="$(dirname "$own")"; math="$base/mathlib-pinned"
pin=0df444a360eaa60ab8c11dca51a86af692955474
mod=Mathlib/Data/List/SplitBy
test "$(git -C "$math" rev-parse HEAD)" = "$pin"
test "$(git -C "$math" hash-object "$mod.lean")" = "$(git -C "$math" rev-parse "HEAD:$mod.lean")"
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 8388608
test "$(df -B1 "$own" | awk 'NR==2{print $4}')" -ge 2684354560
export LEAN_PATH="$own:$math/.lake/build/lib/lean"
for d in "$math"/.lake/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi; done
mkdir -p "$own/Mathlib/Data/List"
cd "$math"; "$base/toolchains/lean-4.33.1-linux/bin/lean" -M 2048 -o "$own/$mod.olean" "$mod.lean" >"$own/SplitBy.log" 2>&1
