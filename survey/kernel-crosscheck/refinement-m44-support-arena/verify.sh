#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" != 2 ]; then echo 'usage: verify.sh pinned-source-dir official-lean-exe' >&2; exit 1; fi
src=$(realpath "$1")
lean=$(realpath "$2")
python3 source_tie.py "$src"
version=$("$lean" --version)
printf '%s\n' "$version"
[[ "$version" == *4.33.1* && "$version" == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp proof/*.lean "$tmp"
for mod in Metadata Support Arena Sparse Cache; do
  (cd "$tmp" && LEAN_PATH=. "$lean" -M 2048 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1)
  cat "$tmp/$mod.log"
  diff -u "proof/$mod.log" "$tmp/$mod.log"
done
python3 - "$tmp" <<'PY'
import re,sys,pathlib
s=''.join(p.read_text() for p in sorted(pathlib.Path(sys.argv[1]).glob('*.log')))
lines=s.splitlines()
assert len(lines)==34, len(lines)
for l in lines:
    assert 'does not depend on any axioms' in l or 'depends on axioms:' in l
    if 'depends on axioms:' in l:
        dep=re.search(r'\[(.*)\]',l)
        assert dep and set(dep.group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'},l
print('all 34 stock metatheorems pass standard-metatheory dependency allowlist')
PY
