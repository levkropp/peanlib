#!/usr/bin/env bash
set -euo pipefail
own="$(cd "$(dirname "$0")" && pwd)"; base="$(dirname "$own")"
cd "$base/mathlib-pinned"
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -B1 "$own" | awk 'NR==2{print $4}')
if [ "$mem" -lt 8388608 ] || [ "$free" -lt 3221225472 ];then echo "HOLD resources: mem_kB=$mem disk=$free";exit 75;fi
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object Mathlib/GroupTheory/Perm/Cycle/Concrete.lean)" = 14a488c67598bfad0c50beb375025262cd823991
test "$(sha256sum Mathlib/GroupTheory/Perm/Cycle/Concrete.lean | cut -d' ' -f1)" = 198f33ff882d42376cb3ec73f603b849b50d6786d4b7cca758ac2dad5d758a65
out="$own/prefix/Mathlib/GroupTheory/Perm/Cycle/Concrete.olean"
test "$(realpath -m "$out")" = "$out"
test ! -e ".lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Concrete.olean"
export LEAN_PATH="$own/prefix:$PWD/.lake/build/lib/lean"
for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean;do if [ -d "$d" ];then LEAN_PATH="$LEAN_PATH:$d";fi;done
"$base/toolchains/lean-4.33.1-linux/bin/lean" -M 2048 -o "$out" Mathlib/GroupTheory/Perm/Cycle/Concrete.lean >"$own/prefix/Concrete.log" 2>&1
test ! -e ".lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Concrete.olean"
sha256sum "$out" | tee "$own/prefix/Concrete-olean.sha256"
echo "PASS pinned Concrete.lean isolated stock"
