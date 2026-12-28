#!/bin/bash
set -e
cd "$(dirname "$0")"
R=$(realpath ../..)
export PATH="$R/toolchains/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$PWD:$R/mathlib-pinned/.lake/build/lib/lean:$(find "$R/mathlib-pinned/.lake/packages" -path '*/.lake/build/lib/lean' -type d|paste -sd: -)"
export LEAN_NUM_THREADS=1
for x in Replay GroupedPort SeqStage2 FreshSeqRaw; do echo "$x"; lean -M 4096 -T 10000000 -o "$x.olean" "$x.lean" >"$x.log" 2>&1 || { cat "$x.log"; exit 1; }; done
