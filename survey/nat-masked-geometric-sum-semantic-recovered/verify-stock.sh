#!/usr/bin/env bash
set -euo pipefail
# Execute in a private copy of this source-only packet. Official stock
# Lean 4.33.1 on PATH, cached pinned Mathlib path in MATHLIB_LEAN_PATH.
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?Set pinned Mathlib and package cache paths}"
lean --version | grep '4.33.1' >/dev/null
cp Replay.lean MaskGeomReplay.lean
LEAN_PATH="$PWD" lean -M 2048 -o MaskGeomReplay.olean MaskGeomReplay.lean > MaskGeomReplay.regenerated.log
cmp MaskGeomReplay.log MaskGeomReplay.regenerated.log
LEAN_PATH="$PWD" lean -M 2048 -o GeomTableBase.olean GeomTableBase.lean
export LEAN_PATH="$PWD:$MATHLIB_LEAN_PATH"
lean -M 2048 -o MaskGeomSemantic.olean MaskGeomSemantic.lean > MaskGeomSemantic.regenerated.log
lean -M 2048 RawTypeAudit.lean > RawTypeAudit.regenerated.log
lean -M 2048 FreshSemantic.lean > FreshSemantic.regenerated.log
cat RawTypeAudit.regenerated.log FreshSemantic.regenerated.log > validation.regenerated.log
cmp validation.log validation.regenerated.log
