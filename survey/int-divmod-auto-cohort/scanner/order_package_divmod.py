import json,hashlib,pathlib,shutil,zipfile,re,sys
P=pathlib.Path.cwd();pkg=P/'div-next/package';root=pkg/'survey/int-divmod-auto-cohort'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(exist_ok=True,parents=True)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def paths(p):return str(p.relative_to(pkg))
for f in [P/'div-next/host/IntDivGraph.lean',P/'div-next/host/IntDivGraph.audit.txt']:shutil.copy2(f,root/'host'/f.name)
shutil.copy2(P/'div-next/README.md',root/'README.md')
for name in ['DivTypeScanner.lean','ScanDiv.lean','recognized.ndjson','scale_lemmas.py','product_pos_lemma.py','div_order_solver.py','div_order_single_scale.py','div_order_optimized.py','check_div.py','verify_div.py','host_div.py','raw_div.py','verify.log','retry.log','host.log','raw.log','package_divmod.py','validate_divmod.mjs']:
 f=P/'div-next'/name
 if f.exists():shutil.copy2(f,root/'scanner'/('order_'+name))
for name in ['div_poly_solver.py','check_divpoly.py','verify_divpoly.py','host_divpoly.py','raw_divpoly.py','verify.log','host.log','raw.log']:
 f=P/'div-poly-next'/name
 if f.exists():shutil.copy2(f,root/'scanner'/('poly_'+name))
for f in list((P/'div-next').glob('signed_*.task.json'))+list((P/'div-next').glob('signed_*.proof.json')):shutil.copy2(f,root/'scanner'/f.name)
for f in [P/'modeq-next/names.txt',P/'modeq-next/lane.json',P/'modeq-next/ScanModEqWide.lean',P/'modeq-next/recognized-wide.ndjson']:shutil.copy2(f,root/'scanner'/f.name)
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
counts={}
for folder,prefix,route,label in [('div-next','Div','automatic-signed-exact-quotient-graph-order','order'),('div-poly-next','DivPoly','automatic-signed-euclidean-graph-polynomial-witness','poly')]:
 w=P/folder;a=w/'auto';rows=json.loads((a/'proposals.json').read_text());counts[label]=0
 for n in ['proposals.json','failed.json','check-summary.json','verify-summary.json','retry-summary.json']:
  f=a/n
  if f.exists():shutil.copy2(f,root/'scanner'/(label+'_'+n))
 for r in rows:
  i=r['id'];source=r['source'];alias='Peanlib.SignedDiv.'+r['alias'];suffix=i.split('_')[-1]
  comp=w/'host'/f'{prefix}Port_{suffix}.lean';fresh=w/'host'/f'{prefix}RawFresh_{suffix}.lean'
  ev=a/'evidence'/f'{i}.json'
  if not ev.exists() or not fresh.with_suffix('.audit.txt').exists() or 'raw exact zero-axiom: '+source+'; source type dependencies: []' not in fresh.with_suffix('.audit.txt').read_text():continue
  for stem in [prefix+'Replay',prefix+'Port',prefix+'Fresh',prefix+'RawFresh']:
   for ext in ['.lean','.audit.txt']:
    x=w/'host'/(stem+'_'+suffix+ext);shutil.copy2(x,root/'host'/x.name)
  for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
   src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
  c=root/'host'/comp.name;f=root/'host'/fresh.name;task=root/'tasks'/f'{i}.json';proof=root/'proofs'/f'{i}.json';rep=root/'replays'/f'{i}.lean';e=json.loads(ev.read_text());s=e['sha256']
  assert sha(task)==s['task'] and sha(proof)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
  assert ('exact zero-axiom: '+source) in c.with_suffix('.audit.txt').read_text()
  counts[label]+=1
  out['entries'].append(dict(source=source,sourceKind='theorem',encodingRoute=route,arithmeticStatement=json.dumps(json.loads(task.read_text())[1],separators=(',',':')),bridge=alias,bridgeFile=paths(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],normalized=False,mathlibTypeAxioms=[],bridgeDependencies=[dict(path=paths(root/'host/IntDivGraph.lean'),sha256=sha(root/'host/IntDivGraph.lean'),axioms=[])],paCertificate=dict(evidence_path=paths(root/'evidence'/ev.name),task_path=paths(task),proof_path=paths(proof),replay_path=paths(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=dict(theorem=alias,comparison_path=paths(c),comparison_sha256=sha(c),fresh_import_path=paths(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,fresh_check_kind='raw_source_declaration',source_type_axioms=[]))))
assert len(set(e['source'] for e in out['entries']))==len(out['entries'])
assert len(list((root/'evidence').glob('*.json')))==len(out['entries'])
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print(counts,'total',len(out['entries']))
