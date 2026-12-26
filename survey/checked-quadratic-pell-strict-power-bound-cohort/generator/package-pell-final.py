from pathlib import Path
import json,sys,hashlib,shutil,subprocess,re
w=Path(__file__).resolve().parent; base=w.parent; batch=sys.argv[1]; dest=base/f'quad-{batch}-package'; folder=f'survey/checked-quadratic-{("pell-strict-power-bound" if batch=="pell-power-bound" else batch)}-cohort/evidence'; d=dest/folder; d.mkdir(parents=True,exist_ok=True)
source=base/f'{batch}-exact'; pa=base/f'{batch}-checked'; modules={'pell-power-difference':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport'],'pell-power-bound':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellSolutionSupport','PellPowerDifferenceSupport','PellPowerBoundSupport'],'pell-index-classifier':['PellGraphHost','PellRecurrenceSupport','PellClassifierSupport'],'pell-solution-complete':['PellGraphHost','PellRecurrenceSupport','PellSolutionSupport'],'pell-modular':['PellGraphHost','PellRecurrenceSupport','PellModularSupport'],'pell-polynomial':['QuadDifference','QuadSigned','QuadSemantic','QuadSupport','PellPolynomialSupport'],'pell-parameter':['PellGraphHost','PellRecurrenceSupport','QuadDifference','PellParameterSupport']}[batch]; rows=json.loads((source/'proposals.json').read_text()); result=[]
for s in 'evidence.json task.json proof.json Replay.lean Arithmetic.lean arithmetic.json'.split():
 if (pa/s).exists():shutil.copy2(pa/s,d/s)
for s in [m+ext for m in modules for ext in ['.lean','.audit.txt']]+['GroupedPort.lean','GroupedPort.audit.txt','GroupedPort.time.txt']:
 if (source/s).exists():shutil.copy2(source/s,d/s)
for s in source.glob('GroupedFresh*.lean'):
 shutil.copy2(s,d/s.name);shutil.copy2(s.with_suffix('.audit.txt'),d/s.with_suffix('.audit.txt').name);shutil.copy2(s.with_suffix('.time.txt'),d/s.with_suffix('.time.txt').name)
for s in ['RawTypeAudit.lean','RawTypeAudit.txt','candidate-standalone.log']:shutil.copy2(source/s,d/s)
root=base.parent.parent/'peanlib-public'; assert subprocess.run(['git','-C',str(root),'fetch','--quiet','origin','main']).returncode==0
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
 entry=dict(source=name,sourceKind='theorem',normalized=norm,mathlibTypeAxioms=deps,encodingRoute=('legacy-stock-pell-' if batch=='pell-solution-complete' else 'checked-stock-v3-pell-')+batch.split('-')[1],arithmeticStatement=statement,bridge=bridge,bridgeFile=cmp,bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=[dict(path=p(x+'.lean'),sha256=sha(p(x+'.lean')),axioms=[]) for x in ['Replay']+modules],paCertificate=cert)
 if norm:entry['normalizedType']=normalized
 result.append(entry)
(dest/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=result),indent=2)+'\n')
readme=f'''# Checked full natural Pell {batch} cohort\n\n{len(result)} unique full Mathlib theorem types, independently exact stock Lean 4.33.1; normalized types only where raw type carries actual dependency metadata.\n\nStandalone checked PA pin `0635186e36a48abecdb8b6631ecef31db10b353a`, six zero-axiom declarations, negative export used directly. Two primitive recursive natural-state sequences are represented as two finite beta tables. PA certifies start, zero, step, totality, uniqueness and exact at-successor. Clean native negative-translation graph interpretation reads both traces by induction; total PA theorem provides the reverse graph-to-function equivalence, without extracting any arbitrary classically chosen witness. The pinned `Pell.pell`, `Pell.xn`, `Pell.yn` actual definition values are kernel-defeq to clean native pair recursion and projections. No Mathlib theorem reused as proof; exact host and fresh logs included.\n\nRebuild Replay.lean standalone with empty LEAN_PATH and LEAN_SRC_PATH, then the listed clean support modules in dependency order {', '.join(modules)}, then GroupedPort with pinned Mathlib path plus cohort directory only, and GroupedFreshRaw and GroupedFreshNormalized in separate fresh Lean processes. Individual original Port and Fresh artifacts are also included for inspection or independent runs. GroupedPort contains all saved theorem declarations and their individual exact comparison blocks; GroupedFreshRaw runs the independent fresh raw original theorem addDecl and collectAxioms check for each source as distinct names. Do not mix legacy or other Replay module names.\n\nNew official Peanis v0.0.3 checked stock combined producer `verify-emit-checked`. This cohort contains actual PA modular recurrence induction, full signed coordinate polynomial identity, or the parameter/subtraction-one graph theorems as recorded in the included generator and receipt. Each saved full original source is checked and freshly imported independently of the proof producer; grouping logs record exact source names. The actual executed grouped proof and audit sources are the ledger paths; no individual execution of the alternative per-source files is claimed. Machine-readable proof generator included.\n'''
if batch=='pell-solution-complete':
 readme=readme.replace('Standalone checked PA pin `0635186e36a48abecdb8b6631ecef31db10b353a`','Standalone official legacy stock PA pin `'+str(r['peanis'])+'`').replace('New official Peanis v0.0.3 checked stock combined producer `verify-emit-checked`. This cohort contains actual PA modular recurrence induction, full signed coordinate polynomial identity, or the parameter/subtraction-one graph theorems as recorded in the included generator and receipt.','Official legacy PA verification/emission, after the V3 checked-only producer returned an explicit legacy fallback. The certified proof is full strong induction on the natural y coordinate, using sign-free inverse witnesses and decreasing y, not a specialization or source-theorem reuse. Negative existence is converted constructively to the full source existential by finite search bounded by the first natural coordinate; pairBound and boundedDec are zero-axiom host proofs.')
(dest/folder.rsplit('/',1)[0]/'README.md').write_text(readme)
print('packaged',len(result),[r['source'] for r in result])
