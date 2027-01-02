#!/bin/bash
set -Eeuo pipefail
: "${MATHLIB_ROOT:?Set the exact pinned Mathlib checkout path}"
LEAN_BIN="${LEAN_BIN:-lean}"
root=$(git rev-parse --show-toplevel)
cd "$root"
[[ $(git -C "$MATHLIB_ROOT" rev-parse HEAD) == 0df444a360eaa60ab8c11dca51a86af692955474 ]]
[[ -z "$(git -C "$MATHLIB_ROOT" status --porcelain --untracked-files=no)" ]]
[[ "$("$LEAN_BIN" --version)" == *"version 4.33.1"* ]]
p=survey/diophantine-compiler
mkdir -p .work
work=$(mktemp -d "$root/.work/dioph-compiler.XXXXXX")
mlpath=$(cd "$MATHLIB_ROOT" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$mlpath"
unset LEAN_SRC_PATH
modules=()
while read -r hash module source; do
  test "$(sha256sum "$source" | cut -d' ' -f1)" = "$hash"
  cp -- "$source" "$work/$module.lean"
  modules+=("$module")
done < "$p/source-manifest.txt"
for module in "${modules[@]}"; do
  echo "Stock checking $module"
  if [[ "$module" == CompilerAudit ]]; then
    "$LEAN_BIN" "$work/$module.lean" > "$work/$module.log" 2>&1
  else
    "$LEAN_BIN" -o "$work/$module.olean" "$work/$module.lean" > "$work/$module.log" 2>&1
  fi
done
cmp "$work/CompilerAudit.log" "$p/CompilerAudit.log"
cat "$work/CompilerAudit.log"
printf 'Independent checked sources and audit: %s\n' "$work"
