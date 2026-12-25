import json,pathlib,hashlib,zipfile,shutil
P=pathlib.Path.cwd();w=P/'abs-next';a=w/'auto';pkg=w/'package';root=pkg/'survey/int-magnitude-auto-cohort'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['IntMagnitudeBridge.lean','IntMagnitudeBridge.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['AbsTypeScanner.lean','ScanAbs.lean','recognized.ndjson','RawTypeAudit.lean','RawTypeAudit.txt','AbsDefeqProbe.lean','magnitude_solver.py','check_abs.py','verify_abs.py','host_magnitude.py','fresh_magnitude.py','package_magnitude.py','validate_magnitude.mjs','verify.log','host-final.log','fresh-final.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
for x in ['proposals.json','failed.json','check-summary.json','verify-summary.json']:shutil.copy2(a/x,root/'scanner'/x)
rows=json.load(open(a/'proposals.json'));out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for line in (w/'RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.SignedMagnitude.'+r['alias'];suf=i.split('_')[-1];norm=r['normalizedType'];deps=rawdeps[source]
 c=w/'host'/f'MagnitudePort_{suf}.lean';f=w/'host'/(('MagnitudeNormalFresh_' if norm else 'MagnitudeRawFresh_')+r['alias']+'.lean')
 if not f.with_suffix('.audit.txt').exists():continue
 audit=f.with_suffix('.audit.txt').read_text()
 if norm:
  assert deps==['propext']
  assert 'normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext]' in audit
 else:
  assert deps==[]
  assert 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [w/'host'/f'MagnitudeReplay_{suf}.lean',w/'host'/f'MagnitudeReplay_{suf}.audit.txt',c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
  src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
 c=root/'host'/c.name;f=root/'host'/f.name;t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json');e=json.load(open(ev));s=e['sha256']
 assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='automatic-signed-magnitude-normalization-partition',arithmeticStatement=json.dumps(json.load(open(t))[1],separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=[dict(path=path(root/'host/IntMagnitudeBridge.lean'),sha256=sha(root/'host/IntMagnitudeBridge.lean'),axioms=[])],paCertificate=dict(evidence_path=path(ev),task_path=path(t),proof_path=path(p),replay_path=path(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
assert len(out['entries'])==12 and len({r['source'] for r in out['entries']})==12
assert len(list((root/'evidence').glob('*.json')))==10
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('12 exact types',sum(x['normalized'] for x in out['entries']),'normalized',len(list((root/'evidence').glob('*.json'))),'shared pins')
