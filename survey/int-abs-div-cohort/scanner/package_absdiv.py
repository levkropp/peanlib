import json,pathlib,hashlib,zipfile,shutil
P=pathlib.Path.cwd();w=P/'abs-div-next';a=w/'auto';pkg=w/'package';root=pkg/'survey/int-abs-div-cohort'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['AbsDivUniqueSupport.lean','AbsDivUniqueSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['div_mag_solver.py','rem_bound_solver.py','check_absdiv.py','verify_absdiv.py','host_absdiv.py','fresh_absdiv.py','package_absdiv.py','validate_absdiv.mjs','verify.log','host.log','fresh.log','verify-rem.log','host-rem.log','fresh-rem.log','host-shared-final.log','fresh-shared-final.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
for x in ['proposals.json','check-summary.json','verify-summary.json']:shutil.copy2(a/x,root/'scanner'/x)
shutil.copy2(P/'abs-next/RawTypeAudit.txt',root/'scanner/RawTypeAudit.txt')
rows=json.load(open(a/'proposals.json'));out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
up=zipfile.ZipFile(P/'peanlib-int-signed-completion-6exact-20261225.zip')
rawdeps={}
for line in (P/'abs-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.SignedMagnitude.'+r['alias'];suf=i.split('_')[-1];norm=r['normalizedType'];deps=rawdeps[source];shared=r.get('shared',False)
 c=w/'host'/f'AbsDivPort_{suf}.lean';f=w/'host'/('AbsDivNormalFresh_'+r['alias']+'.lean')
 audit=f.with_suffix('.audit.txt').read_text()
 assert deps==['propext'] and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext]' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]+([] if shared else [w/'host'/f'AbsDivReplay_{suf}.lean',w/'host'/f'AbsDivReplay_{suf}.audit.txt']):shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 if shared:
  prefix='survey/int-signed-completion-cohort/'
  ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean'
  e=json.loads(up.read(ep));s=e['sha256']
  for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert hashlib.sha256(up.read(p)).hexdigest()==s[k]
  statement=json.loads(up.read(tp))[1]
 else:
  for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
   src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
  t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json')
  e=json.load(open(ev));s=e['sha256'];tp=path(t);pp=path(p);rp=path(rep);ep=path(ev)
  assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay']
  statement=json.load(open(t))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=True,fresh_check_kind='kernel_defeq_typed_let',source_type_axioms=deps,normalized_type=norm)
 dependencies=[]
 if 'import AbsDivUniqueSupport' in c.read_text():dependencies.append(dict(path=path(root/'host/AbsDivUniqueSupport.lean'),sha256=sha(root/'host/AbsDivUniqueSupport.lean'),axioms=[]))
 else:dependencies.append(dict(path='survey/int-abs-dvd-cohort/host/AbsDvdSupport.lean',sha256=sha(P/'abs-dvd-next/host/AbsDvdSupport.lean'),axioms=[]))
 ent=dict(source=source,sourceKind='theorem',normalized=True,mathlibTypeAxioms=deps,normalizedType=norm,encodingRoute='signed-euclidean-division-magnitude-and-unique-representative-graph',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=dependencies,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 out['entries'].append(ent)
assert len(out['entries'])==7 and len({r['source'] for r in out['entries']})==7
assert len(list((root/'evidence').glob('*.json')))==2
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('7 normalized exact types, 2 new PA pins, 1 shared upstream pin')
