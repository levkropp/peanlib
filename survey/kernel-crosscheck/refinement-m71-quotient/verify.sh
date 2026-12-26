#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" != 5 ]; then echo 'usage: verify.sh pinned-source-dir official-lean-exe peanlib-history pinned-lean4lean pinned-batteries' >&2; exit 1; fi
src=$(realpath "$1")
lean=$(realpath "$2")
python3 source_bytes.py "$src"
python3 source_scope.py "$src"
python3 source_const.py "$src"
python3 source_check.py "$src"
python3 source_norm.py "$src"
python3 source_app.py "$src"
python3 source_eval.py "$src"
python3 source_eval_memo.py "$src"
python3 source_memo_map.py "$src"
python3 source_same.py "$src"
python3 source_core.py "$src"
python3 source_ind.py "$src"
python3 source_rec.py "$src"
python3 source_iota.py "$src"
python3 source_delta.py "$src"
python3 source_zeta.py "$src"
python3 source_replace.py "$src"
python3 source_quot.py "$src"
python3 theory_sources.py "$4" "$5"
python3 lexical_sources.py "$3"
python3 source_dependent.py "$3"
python3 fixture6_rows.py
python3 fixture6_raw.py
python3 fixture6_tables.py
sha256sum -c fixture6/InputHashes.sha256
python3 fixture5_bytes.py
(cd fixture5 && sha256sum -c InputHashes.sha256)
python3 fixture4_bytes.py
(cd fixture4 && sha256sum -c InputHashes.sha256)
python3 fixture3_rows.py
python3 fixture3_expected.py
python3 fixture3_tables.py
python3 fixture3_concrete.py
sha256sum -c fixture3/InputHashes.sha256
python3 fixture2_rows.py
sha256sum -c fixture2/InputHashes.sha256
python3 fixture_rows.py
sha256sum -c fixture/InputHashes.sha256
version=$("$lean" --version)
printf '%s\n' "$version"
[[ "$version" == *4.33.1* && "$version" == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp fixture6/StockRules.lean "$tmp/"
(cd "$tmp" && "$lean" --root=. StockRules.lean >StockRules.log 2>&1)
diff -u fixture6/StockRules.log "$tmp/StockRules.log"
rm "$tmp/StockRules.log"
cp -a TheorySources/batteries "$tmp/batteries"
cp -a TheorySources/lean4lean "$tmp/lean4lean"
build_order(){
  python3 - "$1" <<'PYORDER'
import json,sys
print(' '.join(json.load(open('TheoryManifest.json'))[sys.argv[1]]['build_order']))
PYORDER
}
for lib in batteries lean4lean; do
  modules=$(build_order "$lib")
  for m in $modules; do
    (cd "$tmp/$lib" && LEAN_PATH="$tmp/batteries:$tmp/lean4lean" "$lean" -M 2048 -o "$m.olean" "$m.lean")
  done
done
echo '20 exact Batteries modules and 9 exact Lean4Lean independent theory modules built'
for m in Metadata Support Arena Sparse ExactWords ExactClosed WordRust ClosedRust ParsedArena ExactBuild BuildRust ExactOther OtherGrammar OtherParseA OtherParseB OtherSem FullBuilder ExactDispatch Dispatch ExactLevelFlags LevelFlagRust LevelTables Combined Bytes Decimal Tokens Frame Tree Rows ByteGate ModelReplay FixtureBytes FixtureAccept ExactScope Scope Cache Session ExactCachePolicy CachePolicy ExactConst ConstGrammar Use Values Substitution SubIndex ExactCheck CheckGrammar Tags Memo SortRule SortMemo RawReadback Dependent BoundTyped TinySource TinyRead Theorems ChainBytes NameConcrete ChainRead ChainNames ChainFirst ChainSecond ChainReject ChainReplay ChainFinal ExactNorm NormGrammar Normalize OrderBridge Bridge ListsEq OffsetBound Continued InstLevels NameUnique InstExpr ConstRaw NativeConst ConstComplete ConstFixtureBase ConstFixtureCompute ConstFixtureMiss ConstFixtureTyped ConstFixtureHit ExactApp AppGrammar AppSource Unread Application Binders Dirty InstCache AppFixture ClosureSubst ExactEval EvalGrammar EvalSource Trim EnvSegments ClosureLink EvalSpine ClosureFixture ExactEvalMemo EvalMemoGrammar MemoSource EvalSemantics EvalMemo MemoReach MemoFixture ExactMap MapGrammar MapSource Probe MapState Grow Reach EvalMap EvalMapStep ProbeCycle ExactSame SameGrammar SameSource SameModel Resolve Keys DefEqMemo DefEqStep DefEqReach KeyAcceptance SameFixture ExactCore CoreGrammar CoreSource ProofIrrel TypedCongruence IrrelFixture IrrelMemo ConstIrrel BulkBeta ExactInd IndGrammar IndSource Positivity BlockMeta Partition DecodeBlock IndBytes IndExpected IndTablesExpected IndTableProof IndConcrete IndBlockFixture IndFixtureTests ExactRec RecGrammar RecSource SimpleGen RulePreserve GeneratedFixture WSemantics OrderedGen OrderedFixture ShapeLink ExactIota IotaGrammar IotaSource IotaStep IotaBeta IotaFixture BetaCheck BetaFixture IotaTypedSchema TypedTree DeltaTyping ExactDelta DeltaGrammar DeltaSource DeltaFixture DeltaRun DeltaGate ExactZeta ZetaGrammar ZetaSource ZetaTyping ZetaGate ZetaFixture ReplaceView ExactReplace ReplaceGrammar ReplaceSource LetTypedReplace ReplaceMemo QuotBytes QuotTypes QuotRaw QuotRawTables QuotChunkProof QuotTableProof QuotRead ExactQuot QuotGrammar QuotSource QuotReduce QuotFixtureProof QuotPackage EqMeta QuotInit; do cp "$m.lean" "$tmp/"; done
mkdir "$tmp/KernelLevels"
cp KernelLevels/*.lean "$tmp/KernelLevels/"
for mod in Model Value Order Size Geq Right; do
  (cd "$tmp" && LEAN_PATH="$tmp:$tmp/batteries:$tmp/lean4lean" "$lean" -M 2048 -o "KernelLevels/$mod.olean" "KernelLevels/$mod.lean" >"$mod.log" 2>&1) || { cat "$tmp/$mod.log"; echo "compile failed: $mod" >&2; exit 1; }
  cat "$tmp/$mod.log"; diff -u "$mod.log" "$tmp/$mod.log"
done
for mod in Metadata Support Arena Sparse ExactWords ExactClosed WordRust ClosedRust ParsedArena ExactBuild BuildRust ExactOther OtherGrammar OtherParseA OtherParseB OtherSem FullBuilder ExactDispatch Dispatch ExactLevelFlags LevelFlagRust LevelTables Combined Bytes Decimal Tokens Frame Tree Rows ByteGate ModelReplay FixtureBytes FixtureAccept ExactScope Scope Cache Session ExactCachePolicy CachePolicy ExactConst ConstGrammar Use Values Substitution SubIndex ExactCheck CheckGrammar Tags Memo SortRule SortMemo RawReadback Dependent BoundTyped TinySource TinyRead Theorems ChainBytes NameConcrete ChainRead ChainNames ChainFirst ChainSecond ChainReject ChainReplay ChainFinal ExactNorm NormGrammar Normalize OrderBridge Bridge ListsEq OffsetBound Continued InstLevels NameUnique InstExpr ConstRaw NativeConst ConstComplete ConstFixtureBase ConstFixtureCompute ConstFixtureMiss ConstFixtureTyped ConstFixtureHit ExactApp AppGrammar AppSource Unread Application Binders Dirty InstCache AppFixture ClosureSubst ExactEval EvalGrammar EvalSource Trim EnvSegments ClosureLink EvalSpine ClosureFixture ExactEvalMemo EvalMemoGrammar MemoSource EvalSemantics EvalMemo MemoReach MemoFixture ExactMap MapGrammar MapSource Probe MapState Grow Reach EvalMap EvalMapStep ProbeCycle ExactSame SameGrammar SameSource SameModel Resolve Keys DefEqMemo DefEqStep DefEqReach KeyAcceptance SameFixture ExactCore CoreGrammar CoreSource ProofIrrel TypedCongruence IrrelFixture IrrelMemo ConstIrrel BulkBeta ExactInd IndGrammar IndSource Positivity BlockMeta Partition DecodeBlock IndBytes IndExpected IndTablesExpected IndTableProof IndConcrete IndBlockFixture IndFixtureTests ExactRec RecGrammar RecSource SimpleGen RulePreserve GeneratedFixture WSemantics OrderedGen OrderedFixture ShapeLink ExactIota IotaGrammar IotaSource IotaStep IotaBeta IotaFixture BetaCheck BetaFixture IotaTypedSchema TypedTree DeltaTyping ExactDelta DeltaGrammar DeltaSource DeltaFixture DeltaRun DeltaGate ExactZeta ZetaGrammar ZetaSource ZetaTyping ZetaGate ZetaFixture ReplaceView ExactReplace ReplaceGrammar ReplaceSource LetTypedReplace ReplaceMemo QuotBytes QuotTypes QuotRaw QuotRawTables QuotChunkProof QuotTableProof QuotRead ExactQuot QuotGrammar QuotSource QuotReduce QuotFixtureProof QuotPackage EqMeta QuotInit; do
  (cd "$tmp" && LEAN_PATH="$tmp:$tmp/batteries:$tmp/lean4lean" "$lean" -M 2048 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1) || { cat "$tmp/$mod.log"; echo "compile failed: $mod" >&2; exit 1; }
  cat "$tmp/$mod.log"; diff -u "$mod.log" "$tmp/$mod.log"
done
python3 - "$tmp" <<'PY'
import re,sys,pathlib
s=''.join(p.read_text() for p in sorted(pathlib.Path(sys.argv[1]).glob('*.log')))
lines=[l for l in s.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
assert "sorryAx" not in s and "error:" not in s
assert len(lines)==1037, len(lines)
for l in lines:
    if "does not depend on any axioms" in l: continue
    dep=re.search(r'\[(.*)\]',l)
    assert 'depends on axioms:' in l and dep and set(dep.group(1).split(', ')) <= {'propext','Classical.choice','Quot.sound'},l
print('all 1037 stock audited theorem dependency lines pass standard-metatheory allowlist')
PY
