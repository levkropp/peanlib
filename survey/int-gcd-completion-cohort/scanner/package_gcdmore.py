import json,pathlib,hashlib,zipfile,shutil
P=pathlib.Path.cwd();w=P/'gcd-int-completion';a=w/'auto';pkg=w/'package';root=pkg/'survey/int-gcd-completion-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['IntGcdMoreSupport.lean','IntGcdMoreSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['generate_more.mjs','generate_cancel.mjs','check_gcdmore.py','verify_gcdmore.py','host_gcdmore.py','fresh_gcdmore.py','package_gcdmore.py','validate_gcdmore.mjs','check.log','check-final.log','verify.log','verify-cancel.log','host.log','fresh.log','host-cancel.log','fresh-cancel.log','host-alias.log','fresh-alias.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
for x in ['proposals.json','check-summary.json','verify-summary.json']:shutil.copy2(a/x,root/'scanner'/x)
shutil.copy2(P/'gcd-int-next/RawTypeAudit.txt',root/'scanner/RawTypeAudit.txt')
rows=json.load(open(a/'proposals.json'));out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for line in (P/'gcd-int-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.SignedMagnitude.'+r['alias'];suf=r.get('upstream') or i.split('_')[-1];deps=rawdeps[source];shared=r.get('upstream')
 c=w/'host'/f'GcdMorePort_{suf}.lean';f=w/'host'/('GcdMoreRawFresh_'+r['alias']+'.lean')
 audit=f.with_suffix('.audit.txt').read_text()
 assert deps==[] and 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt'),w/'host'/f'GcdMoreReplay_{suf}.lean',w/'host'/f'GcdMoreReplay_{suf}.audit.txt']:shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 if shared:
  prefix='survey/pnat-gcd/receipts/'+shared+'/'
  ep=prefix+'evidence.json';tp=prefix+'task.json';pp=prefix+'proof.json';rp=prefix+'Replay.lean'
  e=json.load(open(up/ep));s=e['sha256']
  for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(up/p)==s[k]
  statement=json.load(open(up/tp))[1]
 else:
  for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
   src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
  t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json')
  e=json.load(open(ev));s=e['sha256'];tp=path(t);pp=path(p);rp=path(rep);ep=path(ev)
  assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay']
  statement=json.load(open(t))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,fresh_check_kind='raw_source_declaration',source_type_axioms=deps)
 dependencies=[dict(path=path(root/'host/IntGcdMoreSupport.lean'),sha256=sha(root/'host/IntGcdMoreSupport.lean'),axioms=[])]
 ent=dict(source=source,sourceKind='theorem',normalized=False,mathlibTypeAxioms=deps,encodingRoute='signed-gcd-lcm-magnitude-graph-and-reduced-factor-cancellation',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=dependencies,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 out['entries'].append(ent)
assert len(out['entries'])==9 and len({r['source'] for r in out['entries']})==9
assert len(list((root/'evidence').glob('*.json')))==3
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('9 raw exact types, 3 new PA pins, 2 shared upstream natural pins')
