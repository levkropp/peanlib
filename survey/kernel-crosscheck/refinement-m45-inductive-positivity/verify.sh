#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" != 2 ]; then echo 'usage: verify.sh pinned-source-dir official-lean-exe' >&2; exit 1; fi
python3 source_tie.py "$1"
version=$("$2" --version)
printf '%s\n' "$version"
[[ "$version" == *4.33.1* && "$version" == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
"$2" -M 2048 Positivity.lean > "$tmp" 2>&1
cat "$tmp"
diff -u Positivity.log "$tmp"
python3 - "$tmp" <<'PY'
import re,sys
lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==20,len(lines)
for l in lines:
    dep=re.search(r'\[(.*)\]',l)
    assert 'depends on axioms:' in l and dep and set(dep.group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'},l
print('all 20 stock metatheorems pass standard-metatheory dependency allowlist and 13 stock-decide regression examples')
PY
