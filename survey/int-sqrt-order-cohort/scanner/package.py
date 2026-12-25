import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();w=P/'int-sqrt-next';pkg=w/'package';root=pkg/'survey/int-sqrt-order-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','standalone-audit']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
rows=json.loads((w/'proposals.json').read_text())
ids={r['id'] for r in rows}|{i for r in rows for i in r['secondary']}
hostfiles=[w/'host/IntSqrtSupport.lean']+[w/'host'/('IntSqrtReplay_'+i+'.lean') for i in ids]
for f in hostfiles:
 shutil.copy2(f,root/'host'/f.name)
 log=w/(f.stem+'.log')
 if log.exists():shutil.copy2(log,root/'host'/f.with_suffix('.audit.txt').name)
for f in ['proposals.py','proposals.json','fresh.py','package.py','RawTypeAudit.lean','RawTypeAudit.txt','Probe.lean','ProbeAbs.lean','validate.mjs']:
 shutil.copy2(w/f,root/'scanner'/f)
shutil.copy2(w/'README.md',root/'README.md')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.IntSqrtPort.'+r['alias'];deps=r['rawDeps'];norm=bool(deps)
 c=w/'host'/f'IntSqrtPort_{r["alias"]}.lean';f=w/'host'/f'IntSqrtFresh_{r["alias"]}.lean'
 audit=' '.join(f.with_suffix('.audit.txt').read_text().split())
 if norm:assert deps and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: ['+', '.join(deps)+']' in audit
 else:assert 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 ep='evidence/'+i+'.json';tp='tasks/'+i+'.json';pp='proofs/'+i+'.json';rp='replays/'+i+'.lean';e=json.load(open(up/ep));s=e['sha256']
 for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(up/p)==s[k]
 statement=json.load(open(up/tp))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)

 deps2=[dict(path=path(root/'host'/name),sha256=sha(root/'host'/name),axioms=[]) for name in ['IntSqrtSupport.lean']+['IntSqrtReplay_'+s+'.lean' for s in r['secondary'] ]]
 if True:
  q=root/'host'/('IntSqrtReplay_'+i+'.lean');deps2.append(dict(path=path(q),sha256=sha(q),axioms=[]))
 deps2.append(dict(path='survey/enat-full-power-cohort/host/ENatPowGraphRealize.lean',sha256=sha(P/'enat-pow-next/host/ENatPowGraphRealize.lean'),axioms=[]))
 for p2 in ['survey/int-abs-dvd-cohort/host/AbsDvdSupport.lean','survey/int-divmod-auto-cohort/host/IntDivGraph.lean','survey/int-modeq-auto-cohort/host/IntCongrBridge.lean','survey/int-tranche-one/host/SignedEncoding.lean','survey/int-tranche-one/host/IntSemantic.lean','survey/pnat-gcd/GraphHost.lean']:deps2.append(dict(path=p2,sha256=sha(up/p2),axioms=[]))
 for j in sorted((set(r['secondary']))-{i}):
  q='replays/'+j+'.lean';deps2.append(dict(path=q,sha256=sha(up/q),axioms=[]))
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='signed-int-floor-square-root-and-absolute-order-graph',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps2,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:
  head=r['theorem'].split(' :=',1)[0].split(' ',2)[2]
  depth=0
  for ix,ch in enumerate(head):
   if ch in '({[': depth+=1
   elif ch in ')}]': depth-=1
   elif ch==':' and depth==0:break
  nt=('∀ '+head[:ix].strip()+', ' if head[:ix].strip() else '')+head[ix+1:].strip()
  ent['normalizedType']=nt;ex['normalized_type']=nt
 out['entries'].append(ent)

for i in ids:
 f=w/'standalone-audit'/f'{i}.txt'
 e=json.load(open(up/'evidence'/f'{i}.json'));assert f.read_text()==e['standalone'],i
 shutil.copy2(f,root/'standalone-audit'/f.name)
assert len(out['entries'])==7 and len(ids)==3
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('7 exact signed square-root source types (5 raw, 2 normalized); 3 reused foundational PA pins')
