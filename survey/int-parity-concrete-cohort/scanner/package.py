import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();w=P/'int-parity-next';pkg=w/'package';root=pkg/'survey/int-parity-concrete-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','standalone-audit']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
def prefixFor(i):return 'survey/int-parity-auto-cohort/' if i.startswith('parity_auto') else 'survey/int-modeq-auto-cohort/' if i.startswith('modeq_auto') else 'survey/int-signed-completion-cohort/' if i.startswith('divext') else ''
rows=json.loads((w/'proposals.json').read_text())
ids={r['id'] for r in rows}|{i for r in rows for i in r['secondary']}
hostfiles=[w/'host/IntParitySupport.lean',w/'host/IntParityFourSupport.lean']
for f in hostfiles:
 shutil.copy2(f,root/'host'/f.name)
 log=w/(f.stem+'.log')
 if log.exists():shutil.copy2(log,root/'host'/f.with_suffix('.audit.txt').name)
for f in ['proposals.py','proposals.json','fresh.py','package.py','RawTypeAudit.lean','RawTypeAudit.txt','validate.mjs']:
 shutil.copy2(w/f,root/'scanner'/f)
shutil.copy2(w/'README.md',root/'README.md')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.IntParityPort.'+r['alias'];deps=r['rawDeps'];norm=bool(deps)
 c=w/'host'/f'IntParityPort_{r["alias"]}.lean';f=w/'host'/f'IntParityFresh_{r["alias"]}.lean'
 audit=' '.join(f.with_suffix('.audit.txt').read_text().split())
 if norm:assert deps and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: ['+', '.join(deps)+']' in audit
 else:assert 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 prefix=prefixFor(i)
 ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean';e=json.load(open(up/ep));s=e['sha256']
 for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(up/p)==s[k]
 statement=json.load(open(up/tp))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)

 deps2=[dict(path=path(root/'host/IntParitySupport.lean'),sha256=sha(root/'host/IntParitySupport.lean'),axioms=[])]
 if r['alias']=='four_dvd_add_or_sub_of_odd':
  q=root/'host/IntParityFourSupport.lean';deps2.append(dict(path=path(q),sha256=sha(q),axioms=[]))
 for name,supportFile in [('survey/int-fib-signed-base-cohort/host/IntFibSupport.lean',P/'int-fib-next/host/IntFibSupport.lean'),('survey/int-fib-signed-recurrence-cohort/host/IntFibRecSupport.lean',P/'int-fib-recurrence/host/IntFibRecSupport.lean'),('survey/int-xgcd-signed-bezout-cohort/host/IntXgcdSupport.lean',P/'int-xgcd-next/host/IntXgcdSupport.lean'),('survey/int-units-concrete-cohort/host/IntUnitSupport.lean',P/'int-units-next/host/IntUnitSupport.lean'),('survey/int-sqrt-order-cohort/host/IntSqrtSupport.lean',P/'int-sqrt-next/host/IntSqrtSupport.lean'),('survey/enat-full-power-cohort/host/ENatPowSupport.lean',P/'enat-pow-next/host/ENatPowSupport.lean'),('survey/enat-full-power-cohort/host/ENatPowGraphRealize.lean',P/'enat-pow-next/host/ENatPowGraphRealize.lean')]:
  deps2.append(dict(path=name,sha256=sha(supportFile),axioms=[]))
 for q in ['survey/int-parity-auto-cohort/host/ParityReplay_b08834f2b77d044a.lean','survey/int-signed-bodd-cohort/host/IntBoddSupport.lean','survey/int-signed-bodd-cohort/host/SignedBoddPort_89db5769f79d04b3.lean','survey/int-signed-bodd-cohort/host/SignedBoddPort_de20b5d64ca96707.lean','survey/int-signed-bodd-cohort/host/SignedBoddPort_cf5130c66e05c95b.lean','survey/int-signed-bit-cohort/host/IntBitSupport.lean','survey/zmod-unit-gateway-cohort/host/ZModUnitSupport.lean','survey/int-signed-completion-cohort/host/ExtReplay_8023228f2c6e6f69.lean','survey/int-abs-dvd-cohort/host/AbsDvdSupport.lean','survey/fin-signed-arith-cohort/host/FinSignedSupport.lean','survey/pnat-gcd/GraphHost.lean']:
  deps2.append(dict(path=q,sha256=sha(up/q),axioms=[]))
 if i=='nat_sqrt_eq':
  q='survey/int-sqrt-order-cohort/host/IntSqrtReplay_nat_sqrt_eq.lean';deps2.append(dict(path=q,sha256=sha(P/'int-sqrt-next/host/IntSqrtReplay_nat_sqrt_eq.lean'),axioms=[]))
 if i=='power_pos':
  q='survey/enat-full-power-cohort/host/ENatPowReplay_power_pos.lean';deps2.append(dict(path=q,sha256=sha(P/'enat-pow-next/host/ENatPowReplay_power_pos.lean'),axioms=[]))
 for j in r['secondary']:
  q=prefixFor(j)+'replays/'+j+'.lean';deps2.append(dict(path=q,sha256=sha(up/q),axioms=[]))
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='signed-int-complete-concrete-parity-residue-graph',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps2,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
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
 e=json.load(open(up/(prefixFor(i)+'evidence/'+i+'.json')));assert f.read_text()==e['standalone'],i
 shutil.copy2(f,root/'standalone-audit'/f.name)
assert len(out['entries'])==54 and len(ids)==7
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('54 exact signed parity source types; 7 reused foundational PA pins')
