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
mkdir "$tmp/KernelLevels"
cp KernelLevels/*.lean "$tmp/KernelLevels/"
cp Positivity.lean Constructor.lean Elimination.lean Abstraction.lean Recursor.lean "$tmp/"
for mod in Model Value Order Size Geq Right; do
  (cd "$tmp" && LEAN_PATH=. "$lean" -M 2048 -o "KernelLevels/$mod.olean" "KernelLevels/$mod.lean" >"$mod.log" 2>&1)
  cat "$tmp/$mod.log"; diff -u "$mod.log" "$tmp/$mod.log"
done
for mod in Positivity Constructor Elimination Abstraction Recursor; do
  (cd "$tmp" && LEAN_PATH=. "$lean" -M 2048 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1)
  cat "$tmp/$mod.log"; diff -u "$mod.log" "$tmp/$mod.log"
done
python3 - "$tmp" <<'PY'
import re,sys,pathlib
s=''.join(p.read_text() for p in sorted(pathlib.Path(sys.argv[1]).glob('*.log')))
lines=s.splitlines()
assert len(lines)==60, len(lines)
for l in lines:
    dep=re.search(r'\[(.*)\]',l)
    assert 'depends on axioms:' in l and dep and set(dep.group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'},l
print('all 60 upstream + local audited theorem dependency lines pass standard-metatheory allowlist')
PY
