#!/usr/bin/env bash
set -euo pipefail
own="$(cd "$(dirname "$0")" && pwd)"; base="$(dirname "$own")"; cd "$base/mathlib-pinned"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
mkdir -p "$own/prefix/Mathlib"
# Populate missing shared cached files as symlinks only. The six original files below must be real isolate outputs.
cp -asn "$PWD/.lake/build/lib/lean/Mathlib/." "$own/prefix/Mathlib/"
export LEAN_PATH="$own/prefix:$PWD/.lake/build/lib/lean"
for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then LEAN_PATH="$LEAN_PATH:$d"; fi; done
for mod in Mathlib/Data/Opposite Mathlib/Combinatorics/Quiver/Basic Mathlib/Combinatorics/Quiver/Prefunctor Mathlib/Logic/Lemmas Mathlib/Combinatorics/Quiver/Path Mathlib/Combinatorics/Quiver/Path/Weight; do
  mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -B1 .|awk 'NR==2{print $4}'); test "$mem" -ge 8388608; test "$free" -ge 3221225472
  blob=$(git rev-parse HEAD:"$mod.lean"); test "$(git hash-object "$mod.lean")" = "$blob"
  f="$own/prefix/$mod.olean"; mkdir -p "$(dirname "$f")"; test ! -L "$f"
  "$base/toolchains/lean-4.33.1-linux/bin/lean" -M 2048 -o "$f" "$mod.lean" >"$f.log" 2>&1
  printf '%s %s %s %s\n' "$mod" "$blob" "$(sha256sum "$mod.lean"|cut -d' ' -f1)" "$(sha256sum "$f"|cut -d' ' -f1)"
done
