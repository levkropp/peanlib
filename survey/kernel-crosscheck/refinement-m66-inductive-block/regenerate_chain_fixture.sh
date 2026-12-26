#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" != 2 ];then echo 'usage: regenerate_chain_fixture.sh pinned-lean4export-source official-lean-executable' >&2;exit 1;fi
exporter=$(realpath "$1")
lean=$(realpath "$2")
[[ "$(git -C "$exporter" rev-parse HEAD)" = 15f6055e299ad5b89345e533cc2192f4cc00f659 ]]
[[ -z "$(git -C "$exporter" status --porcelain)" ]]
version=$("$lean" --version)
[[ "$version" == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
export PATH="$(dirname "$lean"):$PATH"
(cd "$exporter" && lake -Kjobs=1 build lean4export)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp fixture2/FixtureChain.lean "$tmp"
(cd "$tmp" && "$lean" --root=. -o FixtureChain.olean FixtureChain.lean >StockAudit.log && LEAN_PATH="$tmp" LEAN_SYSROOT="$(dirname "$(dirname "$lean")")" "$exporter/.lake/build/bin/lean4export" FixtureChain -- TinyChain.second >FixtureChain.ndjson 2>Export.log)
cmp fixture2/FixtureChain.ndjson "$tmp/FixtureChain.ndjson"
cmp fixture2/StockAudit.log "$tmp/StockAudit.log"
sha256sum fixture2/FixtureChain.ndjson
