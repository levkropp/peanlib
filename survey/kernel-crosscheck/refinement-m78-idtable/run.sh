#!/usr/bin/env bash
set -eu
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$(dirname "$0")"
export LEAN_PATH="$root/slean-quot-alloc-website-m77:$root/slean-quot-arena-website-m76:$root/slean-quot-primitive-website-m75:$root/slean-quot-major-transport-website-m74:$root/slean-quot-major-beta-website-m73:$PWD:$(printf '%s:' "$root"/slean-full-kernel-refinement-m{72..43})$root/slean-full-kernel-refinement-m59/theory-extra:$root/slean-full-kernel-refinement-m56/lean4lean-source:$root/slean-full-kernel-refinement-m56/batteries-build"
"$root/toolchains/lean-4.33.1-linux/bin/lean" -o IdTable.olean IdTable.lean
