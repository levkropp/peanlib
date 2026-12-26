from pathlib import Path
import json,hashlib,shutil,re,subprocess
b=Path('.work');src=b/'sum-two-squares-prime-exact';pa=b/'sum-two-squares-prime-linked-checked';dest=b/'sum-two-squares-prime-package';folder='survey/checked-sum-two-squares-prime-cohort/evidence';d=dest/folder;d.mkdir(parents=True,exist_ok=True)
roots=[dest,b/'sum-two-squares-grid-package',b/'quadratic-neg-package',b/'quadratic-split-package'];path=lambda n:folder+'/'+n;locate=lambda n:next(p/n for p in roots if (p/n).is_file());read=lambda n:json.loads(locate(n).read_text());sha=lambda n:hashlib.sha256(locate(n).read_bytes()).hexdigest()
mods=['SumTwoSquaresGridLinked','SumTwoSquaresPrimeLinked','SumTwoSquaresPrimeFormal','SumTwoSquaresPrimeExact','Fresh']
for m in mods:
 for suf in ['.lean','.audit.txt']: shutil.copy2(src/(m+suf),d/(m+suf))
shutil.copy2(src/'full-target.json',d/'full-target.json')
for n in ['task.json','proof.json','Replay.lean','evidence.json']:shutil.copy2(pa/n,d/n)
qneg='survey/checked-quadratic-negone-ratio-cohort/evidence';qcrit='survey/checked-quadratic-criterion-cohort/evidence';grid='survey/checked-sum-two-squares-grid-cohort/evidence'
idx=read(qneg+'/negone/component-index.json');idx['negone']=idx.pop('terminal')
anchor=locate(idx['criterion']['replay_path']).read_text().split('namespace Replay',1)[0];prelude=hashlib.sha256(anchor.encode()).hexdigest()
for key,canonical,module,deps in [('grid',grid,'SumTwoSquaresGridLinked',[]),('terminal',folder,'SumTwoSquaresPrimeLinked',['negone','grid'])]:
 links=path(module+'.lean');r=read(canonical+'/evidence.json');goal=read(canonical+'/task.json')[1];full=goal
 for dep in deps:assert full[0]=='imp' and full[1]==idx[dep]['dischargedFormula'];full=full[2]
 prefix,body=locate(canonical+'/Replay.lean').read_text().split('namespace Replay',1);assert prefix==anchor
 assert locate(links).read_text()=='import Replay\n\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body)
 audit=(d/(module+'.audit.txt')).read_text();assert all(f"'{module}.{x}' does not depend on any axioms" in audit for x in ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 idx[key]=dict(receiptSchema=r['receiptSchema'],checkerRevision=r['peanis'],producerCommand=r['verification']['producerCommand'],evidence_path=canonical+'/evidence.json',task_path=canonical+'/task.json',proof_path=canonical+'/proof.json',replay_path=canonical+'/Replay.lean',task_sha256=sha(canonical+'/task.json'),proof_sha256=sha(canonical+'/proof.json'),replay_sha256=sha(canonical+'/Replay.lean'),linked_path=links,linked_sha256=sha(links),sharedPreludeSha256=prelude,zero_axiom_declarations=r['zeroAxiomDeclarations'],dependencyKeys=deps,leadingUniversalsBeforePremises=0,conditionalFormula=goal,dischargedFormula=full,originalFullTargetFormula=full)
assert idx['terminal']['dischargedFormula']==read(path('full-target.json'))
(d/'component-index.json').write_text(json.dumps(idx,indent=2)+'\n');idxpath=path('component-index.json')
r=read(path('evidence.json'));row=idx['terminal'];source='Nat.Prime.sq_add_sq';thm='Peanlib.SumTwoSquaresPrimeExact.exact';cmp=path('SumTwoSquaresPrimeExact.lean');fresh=path('Fresh.lean');formal=path('SumTwoSquaresPrimeFormal.lean');formalReport=path('SumTwoSquaresPrimeFormal.audit.txt');formalName='Peanlib.SumTwoSquaresPrimeFormal.fullDerivation';raw=['propext']
assert "'"+formalName+"' does not depend on any axioms" in locate(formalReport).read_text()
assert "'Peanlib.SumTwoSquaresPrimeFormal.fullTargetExact' does not depend on any axioms" in locate(formalReport).read_text()
assert f'normalized exact zero-axiom: {source}; raw source type dependencies: [propext]; opaque-inclusive source absent; PA export reached; visited 811' in (d/'Fresh.audit.txt').read_text()
assert "'"+thm+"' does not depend on any axioms" in (d/'SumTwoSquaresPrimeExact.audit.txt').read_text()
s=locate(cmp).read_text();match=re.search(r'^theorem exact (.+?) := by$',s,re.M|re.S);sig=match.group(1);depth=0
for i,ch in enumerate(sig):
 if ch in '({[':depth+=1
 elif ch in ')}]':depth-=1
 elif ch==':' and depth==0:break
bind,body=sig[:i].strip(),sig[i+1:].strip();norm='∀ '+bind+', '+body
support=[qcrit+'/QuadraticFormalLinks.lean',qneg+'/QuadraticNegOneFormal.lean']
exact=dict(theorem=thm,comparison_path=cmp,comparison_sha256=sha(cmp),fresh_import_path=fresh,fresh_import_sha256=sha(fresh),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=True,fresh_check_kind='kernel_defeq_typed_let',source_type_axioms=raw,normalized_type=norm)
cert=dict(evidence_path=row['evidence_path'],task_path=row['task_path'],proof_path=row['proof_path'],replay_path=row['replay_path'],task_sha256=row['task_sha256'],proof_sha256=row['proof_sha256'],replay_sha256=row['replay_sha256'],zero_axiom_declarations=r['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=exact,component_index_path=idxpath,component_index_sha256=sha(idxpath),composedArithmeticStatement=json.dumps(row['dischargedFormula'],separators=(',',':')),formal_derivation_file=formal,formal_derivation_sha256=sha(formal),formal_derivation=formalName,formal_negative_export='Peanlib.SumTwoSquaresPrimeFormal.exportedNegative',formal_derivation_report_path=formalReport,formal_derivation_report_sha256=sha(formalReport),formal_support_files=[dict(path=n,sha256=sha(n)) for n in support])
pri=json.loads((roots[2]/'scope-evidence-fragment.json').read_text())['entries'][0]['bridgeDependencies']
for a in pri:assert sha(a['path'])==a['sha256']
deps=pri+[dict(path=path(m+'.lean'),sha256=sha(path(m+'.lean')),axioms=[]) for m in mods[:3]]
e=dict(source=source,sourceKind='theorem',normalized=True,mathlibTypeAxioms=raw,normalizedType=norm,encodingRoute='checked-stock-v3-composed-fermat-prime-two-squares-grid',arithmeticStatement=json.dumps(row['conditionalFormula'],separators=(',',':')),bridge=thm,bridgeFile=cmp,bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps,paCertificate=cert)
repo=Path('../peanlib-public');pub=json.loads(subprocess.check_output(['git','-C',str(repo),'show','origin/main:sources/scope-evidence.json']));assert source not in {e['source'] for e in pub['entries']}
(dest/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[e]),indent=2)+'\n')
(d/'candidate-standalone.log').write_text(r['standalone'])
gen=d.parent/'generator';gen.mkdir(exist_ok=True)
for n in ['sum-two-squares-prime-linked-v3.mjs','sum-two-squares-prime-package.py','validate-sum-two-squares-prime.mjs','render-sum-two-squares-prime.py']:
 shutil.copy2(b/n,gen/n)
(d.parent/'README.md').write_text('''# Fermat theorem on sums of two squares (full prime source)\n\nFull pure PA theorem for every natural prime p, p not congruent 3 mod 4 implies p=x²+y². The canonical V3 conditional receipt uses exact prior negative-one criterion antecedent (itself independently formally composed) and complete separate arbitrary-modulus grid PA theorem antecedent. Actual formal proof obtains the unconditional closed first-order derivation by two Peanis.Derives.app applications to the respective checked component Derives objects. Exact complete syntax rendered independently from actual conditional task's discharged formula, structural theorem fullTargetExact : fullTarget = expectedFullTarget := rfl, all formal declarations zero native axioms. Eleven distinct component receipts including the nine prior criterion/negative-one and direct arbitrary-modulus grid; canonical bytes unchanged, identical shared prelude. Stock checked new conditional 27.846s, standalone and linked modules all audited. Original full Mathlib Nat.Prime.sq_add_sq incl prime 2, original raw dependency [propext] due notation, saved clean explicit natural power and prime computational graph; actual raw type kernel-defeq typed assignment, opaque-inclusive original source proof absent and all eleven actual PA proofs and full formal derivation reached (811 distinct declarations).\n\nBuild published criterion anchor and formal dependencies plus negative-one prior module; compile new GridLinked, PrimeLinked and PrimeFormal (canonical exact import+namespace block). Then compile native exact using existing published scalar host support and pinned Mathlib source; run independent Fresh.lean. No previous source theorem used or recredited.\n''')
print('packaged',source,'components',len(idx))
