#!/usr/bin/env bash
set -euo pipefail
# First run the M71 verifier with the pinned stock Lean and its pinned dependencies.
# Supply its checked module directory in LEAN_PATH; use the same stock executable.
if [[ $# != 1 ]]; then echo 'usage: verify.sh /path/to/stock-lean' >&2; exit 2; fi
lean=$(realpath "$1")
case "$("$lean" --version)" in *'4.33.1'*) ;; *) echo 'expected stock Lean 4.33.1' >&2; exit 1;; esac
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here/QuotSelectComplete.lean" "$here/QuotAfterNormalize.lean" "$work/"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
cd "$work"
"$lean" -o QuotSelectComplete.olean QuotSelectComplete.lean
"$lean" QuotAfterNormalize.lean
