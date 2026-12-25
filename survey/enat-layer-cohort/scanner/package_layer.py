import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();w=P/'enat-layer-next';pkg=w/'package';root=pkg/'survey/enat-layer-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['ENatLayerSupport.lean','ENatLayerSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['generate_layer.py','RawTypeAudit.lean','complete_proposals.py','host_layer.py','fresh_layer.py','package_layer.py','validate_layer.mjs','check_layer.py','verify_layer.py','receipt.mjs','check.log','verify.log','host.log','fresh.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
shutil.copy2(w/'RawTypeAudit.txt',root/'scanner/RawTypeAudit.txt')
for x in ['check-summary.json','verify-summary.json','pins.json']:shutil.copy2(w/'auto'/x,root/'scanner'/x)
shutil.copy2(w/'auto/proposals.json',root/'scanner/proposals.json')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for line in (w/'RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in json.load(open(w/'auto/proposals.json')):
 i=r['id'];source=r['source'];alias='Peanlib.ENatLayer.'+r['alias'];suf=i.split('_')[-1];deps=r['rawDeps'];norm=r['normalizedType']
 c=w/'host'/f'ENatLayerPort_{suf}.lean';f=w/'host'/(('ENatLayerNormalFresh_' if norm else 'ENatLayerRawFresh_')+r['alias']+'.lean')
 audit=' '.join(f.with_suffix('.audit.txt').read_text().split())
 if norm:assert deps and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: ['+', '.join(deps)+']' in audit
 else:assert deps==[] and 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]+([w/'host'/f'ENatLayerReplay_{suf}.lean',w/'host'/f'ENatLayerReplay_{suf}.audit.txt'] if i.startswith('enatl') else []):shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 if i.startswith('enatl'):
  for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
   src=w/'auto'/d/(i+ext);shutil.copy2(src,root/d/src.name)
  t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json')
  e=json.load(open(ev));s=e['sha256'];tp=path(t);pp=path(p);rp=path(rep);ep=path(ev)
  assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay']
  statement=json.load(open(t))[1]
 else:
  prefix='survey/enat-concrete-arith-cohort/'
  ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean'
  base=P/'enat-concrete-next/package'
  e=json.load(open(base/ep));s=e['sha256']
  for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(base/p)==s[k]
  statement=json.load(open(base/tp))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 deps2=[dict(path=path(root/'host/ENatLayerSupport.lean'),sha256=sha(root/'host/ENatLayerSupport.lean'),axioms=[])]
 deps2.append(dict(path='survey/enat-concrete-arith-cohort/host/ENatConcreteSupport.lean',sha256=sha(P/'enat-concrete-next/host/ENatConcreteSupport.lean'),axioms=[]))
 for p2 in ['survey/enat/SentinelBridge.lean','survey/enat/SentinelExtendedBridge.lean','survey/enat-power/PowerBridge.lean','survey/pnat-gcd/GraphHost.lean']:
  deps2.append(dict(path=p2,sha256=sha(up/p2),axioms=[]))

 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='enat-full-domain-finite-lift-and-concrete-nested-sentinel-layers',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps2,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
assert len(out['entries'])==36 and sum(r['normalized'] for r in out['entries'])==30
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('36 exact source types, 30 normalized, 3 new and 2 shared PA pins')
