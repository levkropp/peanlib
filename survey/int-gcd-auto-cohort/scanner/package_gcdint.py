import json,pathlib,hashlib,zipfile,shutil
P=pathlib.Path.cwd();w=P/'gcd-int-next';a=w/'auto';pkg=w/'package';root=pkg/'survey/int-gcd-auto-cohort'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['IntGcdSupport.lean','IntGcdSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['generate_gcd.mjs','GcdIntScanner.lean','ScanGcdInt.lean','recognized.ndjson','RawTypeAudit.lean','RawTypeAudit.txt','check_gcdint.py','verify_gcdint.py','host_gcdint.py','fresh_gcdint.py','package_gcdint.py','validate_gcdint.mjs','scan.log','check.log','verify.log','host.log','fresh.log','host-final.log','fresh-final.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
for x in ['proposals.json','check-summary.json','verify-summary.json']:shutil.copy2(a/x,root/'scanner'/x)
rows=json.load(open(a/'proposals.json'));out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for line in (w/'RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.SignedMagnitude.'+r['alias'];suf=i.split('_')[-1];norm=r['normalizedType'];deps=rawdeps[source]
 c=w/'host'/f'GcdIntPort_{suf}.lean';f=w/'host'/(('GcdIntNormalFresh_' if norm else 'GcdIntRawFresh_')+r['alias']+'.lean')
 if not f.with_suffix('.audit.txt').exists():continue
 audit=f.with_suffix('.audit.txt').read_text()
 if norm:
  assert deps==['propext']
  assert 'normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext]' in audit
 else:
  assert deps==[]
  assert 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [w/'host'/f'GcdIntReplay_{suf}.lean',w/'host'/f'GcdIntReplay_{suf}.audit.txt',c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
  src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
 c=root/'host'/c.name;f=root/'host'/f.name;t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json');e=json.load(open(ev));s=e['sha256']
 assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='signed-gcd-lcm-and-balanced-congruence-graph',arithmeticStatement=json.dumps(json.load(open(t))[1],separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=[dict(path=path(root/'host/IntGcdSupport.lean'),sha256=sha(root/'host/IntGcdSupport.lean'),axioms=[])],paCertificate=dict(evidence_path=path(ev),task_path=path(t),proof_path=path(p),replay_path=path(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
assert len(out['entries'])==6 and len({r['source'] for r in out['entries']})==6
assert len(list((root/'evidence').glob('*.json')))==4
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('6 exact types',sum(x['normalized'] for x in out['entries']),'normalized',len(list((root/'evidence').glob('*.json'))),'shared pins')
