#!/usr/bin/env bash
# Do not execute without parent permission and active memory/disk guard.
set -euo pipefail
own="$(cd "$(dirname "$0")" && pwd)"; base="$(dirname "$own")"
group="$1"; shift; cd "$own/$group"
export LEAN_PATH="$PWD:$base/mathlib-pinned/.lake/build/lib/lean"
for d in "$base"/mathlib-pinned/.lake/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi; done
lean="$base/toolchains/lean-4.33.1-linux/bin/lean"
for name in "$@"; do
 mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -B1 "$PWD" | awk 'NR==2{print $4}')
 if [ "$mem" -lt 8388608 ] || [ "$free" -lt 3221225472 ]; then echo "HOLD resources: mem_kB=$mem disk=$free";exit 75;fi
 "$lean" -M 2048 -o "$name.olean" "$name.lean" >"$name.log" 2>&1
 echo "PASS $name"
done
