import json,hashlib,pathlib,shutil,zipfile
P=pathlib.Path.cwd();w=P/'znum-next';a=w/'auto';pkg=w/'package';root=pkg/'survey/zbinary-auto-cohort';rows=json.loads((a/'proposals.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit']:(root/d).mkdir(exist_ok=True,parents=True)
for d in ['tasks','proofs','replays','evidence','verify','standalone-audit']:
 for f in (a/d).iterdir():shutil.copy2(f,root/d/f.name)
for f in (w/'host').iterdir():shutil.copy2(f,root/'host'/f.name)
for n in ['ZBinaryTypeScanner.lean','ScanZBinary.lean','names.txt','slots.json','recognized.ndjson','zbinary_generator.py','zbinary_host.py','verify_zbinary.py','package_zbinary.py','Audit.lean']:
 shutil.copy2(w/n,root/'scanner'/n)
for n in ['proposals.json','failed.json']:shutil.copy2(a/n,root/'scanner'/n)
prior=json.loads((P/'binary-next/package/scope-evidence-fragment.json').read_text());out={k:v for k,v in prior.items() if k!='entries'};out['entries']=[]
prefix='survey/zbinary-auto-cohort/';cmp=root/'host/ZBinaryAutoPorts.lean';fresh=root/'host/ZBinaryAutoFreshImport.lean'
assert len(rows)==14 and len({r['source'] for r in rows})==14 and len({r['id'] for r in rows})==12
assert len(list((root/'evidence').glob('*.json')))==12
sources={x[0] for x in json.loads((w/'slots.json').read_text())} if False else set((w/'names.txt').read_text().splitlines())
prev={x['source'] for x in prior['entries']}
for r in rows:
 i=r['id'];source=r['source'];name='Peanlib.BinaryNat.'+r['alias'];task=root/'tasks'/f'{i}.json';proof=root/'proofs'/f'{i}.json';rep=root/'replays'/f'{i}.lean';ev=root/'evidence'/f'{i}.json'
 assert source in sources and source not in prev and ('exact zero-axiom: '+source) in (root/'host/ZBinaryAutoPorts.audit.txt').read_text()
 assert ('exact zero-axiom: '+source) in (root/'host/ZBinaryAutoFreshImport.audit.txt').read_text()
 e=json.loads(ev.read_text());s=e['sha256'];assert sha(task)==s['task'] and sha(proof)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 paths=lambda p: str(p.relative_to(pkg))
 out['entries'].append(dict(source=source,sourceKind='theorem',encodingRoute='automated-signed-binary-raw-coordinate-representation',arithmeticStatement=json.dumps(json.loads(task.read_text())[1],separators=(',',':')),bridge=name,bridgeFile=paths(cmp),bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],paCertificate=dict(evidence_path=paths(ev),task_path=paths(task),proof_path=paths(proof),replay_path=paths(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=dict(theorem=name,comparison_path=paths(cmp),comparison_sha256=sha(cmp),fresh_import_path=paths(fresh),fresh_import_sha256=sha(fresh),kernel=True,fresh_import=True,axioms=[],additional_premises=[]))))
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('fragment',len(out['entries']),'verified source entries')
