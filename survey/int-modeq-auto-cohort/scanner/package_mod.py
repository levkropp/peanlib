import json,hashlib,pathlib,shutil,zipfile,collections,sys
P=pathlib.Path.cwd();w=P/'modeq-next';a=w/'auto';pkg=w/'package';root=pkg/'survey/int-modeq-auto-cohort'
if pkg.exists():shutil.rmtree(pkg)
rows=json.loads((a/'proposals.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(exist_ok=True,parents=True)
for n in ['IntCongrBridge.lean','IntCongrBridge.audit.txt']:shutil.copy2(w/'host'/n,root/'host'/n)
shutil.copy2(w/'README.md',root/'README.md')
for n in ['ModEqTypeScanner.lean','ScanModEq.lean','names.txt','lane.json','recognized.ndjson','mod_solver.py','check_batch.py','verify_mod.py','receipt.mjs','host_batch.py','raw_fresh_batch.py','package_mod.py','validate_fragment.mjs','RawTypeAudit.lean','RawTypeAudit.txt','CongrAudit.lean']:
 shutil.copy2(w/n,root/'scanner'/n)
for n in ['proposals.json','failed.json','check-summary.json','verify-summary.json']:
 shutil.copy2(a/n,root/'scanner'/n)
out={'schemaVersion':1,'mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','entries':[]}
prior=json.loads((P/'peanlib-public/sources/scope-evidence.json').read_text())
out['schemaVersion']=prior['schemaVersion']
previous={x['source'] for x in prior['entries']}
ra=(w/'RawTypeAudit.txt').read_text().splitlines()
assert len(ra)==56 and all('RAW_TYPE ' in x and x.endswith(': []') for x in ra)
rawsrc={x[len('RAW_TYPE '):-len(': []')] for x in ra}
assert set(x['source'] for x in rows)==rawsrc
for r in rows:
 i=r['id'];source=r['source'];alias='Peanlib.SignedCongr.'+r['alias'];suffix=i.split('_')[-1]
 c=root/'host'/f'ModeqPort_{suffix}.lean';f=root/'host'/f'ModeqRawFresh_{suffix}.lean'
 ep=a/'evidence'/f'{i}.json'
 if not ep.exists():continue
 for stem in ['ModeqReplay','ModeqPort','ModeqFresh','ModeqRawFresh']:
  for ext in ['.lean','.audit.txt']:
   n=stem+'_'+suffix+ext;src=w/'host'/n
   if src.exists():shutil.copy2(src,root/'host'/n)
 if not f.exists():continue
 assert source not in previous, (source,'already integrated')
 assert ('exact zero-axiom: '+source) in c.with_suffix('.audit.txt').read_text()
 assert ('raw exact zero-axiom: '+source+'; source type dependencies: []') in f.with_suffix('.audit.txt').read_text()
 for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
  src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
 task=root/'tasks'/f'{i}.json';proof=root/'proofs'/f'{i}.json';rep=root/'replays'/f'{i}.lean';ev=root/'evidence'/f'{i}.json'
 e=json.loads(ev.read_text());s=e['sha256'];assert sha(task)==s['task'] and sha(proof)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 paths=lambda p: str(p.relative_to(pkg))
 out['entries'].append(dict(source=source,sourceKind='theorem',encodingRoute='automated-signed-congruence-polynomial-ideal-witness',arithmeticStatement=json.dumps(json.loads(task.read_text())[1],separators=(',',':')),bridge=alias,bridgeFile=paths(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],normalized=False,mathlibTypeAxioms=[],bridgeDependencies=[dict(path=paths(root/'host/IntCongrBridge.lean'),sha256=sha(root/'host/IntCongrBridge.lean'),axioms=[])],paCertificate=dict(evidence_path=paths(ev),task_path=paths(task),proof_path=paths(proof),replay_path=paths(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=dict(theorem=alias,comparison_path=paths(c),comparison_sha256=sha(c),fresh_import_path=paths(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,fresh_check_kind='raw_source_declaration',source_type_axioms=[]))))
assert len(out['entries'])==56 and len({r['source'] for r in out['entries']})==56 and len(list((root/'evidence').glob('*.json')))==55
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('fragment',len(out['entries']),'verified exact source entries',len(list((root/'evidence').glob('*.json'))),'pins')
