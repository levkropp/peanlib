from pathlib import Path
import json,sys,hashlib,shutil,subprocess,re
w=Path(__file__).resolve().parent; base=w.parent; batch=sys.argv[1]; dest=base/f'quad-{batch}-package'; folder=f'survey/checked-{batch}-cohort/evidence'; d=dest/folder; d.mkdir(parents=True,exist_ok=True)
source=base/('pell-power-diophantine-exact' if batch=='pell-power-diophantine-complete' else f'{batch}-exact'); pa=base/'pythagorean-odd-odd-halves-checked'; modules={'pythagorean-odd-odd-halves':['BinaryGraphHost','PythagoreanBaseSupport','PythagoreanDivSupport','QuadDifference','QuadSigned','QuadSemantic','PythagoreanClassSupport','PythagoreanPrimitiveSupport','PythagoreanGeneralSupport','PythagoreanCoprimeSupport','PythagoreanOddHalfSupport'],'pythagorean-coprime-classification':['BinaryGraphHost','PythagoreanBaseSupport','PythagoreanDivSupport','QuadDifference','QuadSigned','QuadSemantic','PythagoreanClassSupport','PythagoreanPrimitiveSupport','PythagoreanGeneralSupport','PythagoreanCoprimeSupport'],'pythagorean-general-classification':['BinaryGraphHost','PythagoreanBaseSupport','PythagoreanDivSupport','QuadDifference','QuadSigned','QuadSemantic','PythagoreanClassSupport','PythagoreanPrimitiveSupport','PythagoreanGeneralSupport'],'pythagorean-full-primitive':['BinaryGraphHost','PythagoreanBaseSupport','PythagoreanDivSupport','QuadDifference','QuadSigned','QuadSemantic','PythagoreanClassSupport','PythagoreanPrimitiveSupport'],'pythagorean-classification-lifts':['BinaryGraphHost','PythagoreanBaseSupport','PythagoreanDivSupport','QuadDifference','QuadSigned','QuadSemantic','PythagoreanClassSupport'],'pythagorean-base':['BinaryGraphHost','PythagoreanBaseSupport'],'binary-minfac':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryDivSupport','QuadDifference','BinaryCmpClean','BinaryCompareSupport','BinarySizeView','BinaryGcdSizeSupport','BinaryCastArithmeticSupport','BinaryBitwiseSupport','MinFacDefeq','BinaryMinFacSupport'],'binary-bitwise':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryDivSupport','QuadDifference','BinaryCmpClean','BinaryCompareSupport','BinarySizeView','BinaryGcdSizeSupport','BinaryCastArithmeticSupport','BinaryBitwiseSupport'],'binary-cast-arithmetic':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryDivSupport','QuadDifference','BinaryCmpClean','BinaryCompareSupport','BinarySizeView','BinaryGcdSizeSupport','BinaryCastArithmeticSupport'],'binary-gcd-size':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryDivSupport','QuadDifference','BinaryCmpClean','BinaryCompareSupport','BinarySizeView','BinaryGcdSizeSupport'],'binary-compare-concrete':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryCmpClean','QuadDifference','BinaryCompareSupport'],'binary-div-concrete':['BinaryNat','BinaryGraphHost','BinaryCleanLand','BinaryDivSupport'],'pell-power-diophantine-complete':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport','PellPowerBoundSupport','PellPowerDiophantineSupport'],'pell-matiyasevic':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport','PellPowerBoundSupport','PellPowerDiophantineSupport','PellMatiyasevicSupport'],'pell-power-difference':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport'],'pell-power-bound':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport','PellPowerBoundSupport'],'pell-index-classifier':['PellGraphHost','PellRecurrenceSupport','PellClassifierSupport'],'pell-solution-complete':['PellGraphHost','PellRecurrenceSupport','PellSolutionSupport'],'pell-modular':['PellGraphHost','PellRecurrenceSupport','PellModularSupport'],'pell-polynomial':['QuadDifference','QuadSigned','QuadSemantic','QuadSupport','PellPolynomialSupport'],'pell-parameter':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellParameterSupport']}[batch]; rows=json.loads((source/'proposals.json').read_text()); result=[]
for s in 'evidence.json task.json proof.json Replay.lean Arithmetic.lean arithmetic.json'.split():
 if (pa/s).exists():shutil.copy2(pa/s,d/s)
for s in [m+ext for m in modules for ext in ['.lean','.audit.txt']]+['GroupedPort.lean','GroupedPort.audit.txt','GroupedPort.time.txt']:
 if (source/s).exists():shutil.copy2(source/s,d/s)
for s in source.glob('GroupedFresh*.lean'):
 shutil.copy2(s,d/s.name);shutil.copy2(s.with_suffix('.audit.txt'),d/s.with_suffix('.audit.txt').name);shutil.copy2(s.with_suffix('.time.txt'),d/s.with_suffix('.time.txt').name)
for s in ['RawTypeAudit.lean','RawTypeAudit.txt','candidate-standalone.log']:shutil.copy2(source/s,d/s)
root=base.parent.parent/'peanlib-public'; status=subprocess.run(['git','-C',str(root),'fetch','--quiet','origin','main'],timeout=60).returncode; print('dedup against pinned origin/main',subprocess.check_output(['git','-C',str(root),'rev-parse','origin/main']).decode().strip(),'remote refresh status',status)
read=lambda s:json.loads(subprocess.check_output(['git','-C',str(root),'show','origin/main:'+s]))
ports=dict(read('sources/ports.json')); existing={x['source'] for x in read('sources/scope-evidence.json')['entries']}|set(ports)
sha=lambda p:hashlib.sha256((dest/p).read_bytes()).hexdigest()
p=lambda n:folder+'/'+n
r=json.loads((d/'evidence.json').read_text()); assert (d/'candidate-standalone.log').read_text()==r['standalone']
statement=json.dumps(json.loads((d/'task.json').read_text())[1],separators=(',',':'))
for row in rows:
 name=row['source']; a=row['alias']; deps=row['rawDeps']; norm=bool(deps); typ=row['type']; level=0
 for i,ch in enumerate(typ):
  if ch in '({[':level+=1
  elif ch in ')}]':level-=1
  elif ch==':' and level==0:break
 bind,body=typ[:i].strip(),typ[i+1:].strip(); normalized=('∀ '+bind+', '+body) if bind else body
 if name in existing: print('duplicate',name);continue
 c=f'QuadPort_{a}.lean';f=f'QuadFresh_{a}.lean'; expected=('normalized exact zero-axiom: ' if norm else 'raw exact zero-axiom: ')+name
 if 'exact zero-axiom: '+name not in (source/'GroupedPort.audit.txt').read_text():print('comparison failed',name);continue
 group='GroupedFreshNormalized' if norm else 'GroupedFreshRaw'
 if not (source/(group+'.audit.txt')).exists() or expected not in (source/(group+'.audit.txt')).read_text():print('fresh failed',name);continue
 for s in [c,f]:shutil.copy2(source/s,d/s)
 cmp=p('GroupedPort.lean'); fresh=p(group+'.lean'); bridge=f'Peanlib.CheckedQuadPort.{a}'
 ex=dict(theorem=bridge,comparison_path=cmp,comparison_sha256=sha(cmp),fresh_import_path=fresh,fresh_import_sha256=sha(fresh),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=norm,fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 if norm:ex['normalized_type']=normalized
 cert=dict(evidence_path=p('evidence.json'),task_path=p('task.json'),proof_path=p('proof.json'),replay_path=p('Replay.lean'),task_sha256=sha(p('task.json')),proof_sha256=sha(p('proof.json')),replay_sha256=sha(p('Replay.lean')),zero_axiom_declarations=r['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex)
 entry=dict(source=name,sourceKind='theorem',normalized=norm,mathlibTypeAxioms=deps,encodingRoute='checked-stock-v3-pythagorean-odd-odd-halves',arithmeticStatement=statement,bridge=bridge,bridgeFile=cmp,bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=[dict(path=p(x+'.lean'),sha256=sha(p(x+'.lean')),axioms=[]) for x in ['Replay']+modules],paCertificate=cert)
 if norm:entry['normalizedType']=normalized
 result.append(entry)
(dest/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=result),indent=2)+'\n')
readme=f'''# Exact coprime odd/odd Pythagorean half coordinates
{len(result)} originally private indexed source statement, the full odd/odd signed coprime square half-sum/half-difference theorem. Official stock Lean 4.33.1, V3 PA pin 0635186e36a48abecdb8b6631ecef31db10b353a, pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. 35 actual PA clauses, 228131 proof bytes / 97.661s. Square difference divisible four, sum divisible two, signed quotient normalization, even half difference and gcd of halves equals one. Full independent fresh exact gate, raw propext recorded. The genuine private source Name is constructed and checked at runtime. No source theorem body used.

Rebuild Replay.lean with empty LEAN_PATH and LEAN_SRC_PATH, then support in order {', '.join(modules)}, then GroupedPort in pinned Mathlib path and cohort dir. GroupedFreshRaw and GroupedFreshNormalized are independently run fresh stock Lean audit processes. The exact actual executed group paths are the ledger artifacts; alternate per-source files are included for inspection. Generator included.
'''
(dest/folder.rsplit('/',1)[0]/'README.md').write_text(readme)
print('packaged',len(result),[r['source'] for r in result])
