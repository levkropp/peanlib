import json,hashlib,pathlib,shutil,zipfile
P=pathlib.Path.cwd();pkg=P/'signed-wide/final-package';root=pkg/'survey/int-signed-completion-cohort'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(exist_ok=True,parents=True)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def paths(p):return str(p.relative_to(pkg))
for ff in ['div-final-next/host/DivFinalSupport.lean','div-final-next/host/DivFinalSupport.audit.txt','ext-next/host/IntDivExtSupport.lean','ext-next/host/IntDivExtSupport.audit.txt']:
 f=P/ff;shutil.copy2(f,root/'host'/f.name)
for nf in ['SignedWideScanner.lean','ScanSignedWide.lean','all.names','recognized.ndjson','scan.log','package_remaining.py']:
 f=P/'signed-wide'/nf;shutil.copy2(f,root/'scanner'/f.name)
shutil.copy2(P/'signed-wide/FINALREADME.md',root/'README.md')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
for folder,prefix,route in [('order-dvd-next','OrderDvd','signed-divisibility-order-graph-discreteness'),('div-final-next','DivFinal','signed-exact-quotient-zero-and-negative-graph'),('ext-next','Ext','signed-natural-split-uniqueness-graph-equivalence')]:
 w=P/folder;a=w/'auto';rows=json.loads((a/'proposals.json').read_text())
 for f in w.glob('*.py'):shutil.copy2(f,root/'scanner'/(prefix+'_'+f.name))
 for f in w.glob('*.log'):shutil.copy2(f,root/'scanner'/(prefix+'_'+f.name))
 for n in ['proposals.json','check-summary.json','verify-summary.json']:
  f=a/n
  if f.exists():shutil.copy2(f,root/'scanner'/(prefix+'_'+n))
 for r in rows:
  i=r['id'];source=r['source'];alias='Peanlib.SignedDiv.'+r['alias'];suffix=i.split('_')[-1]
  comp=w/'host'/f'{prefix}Port_{suffix}.lean';fresh=w/'host'/f'{prefix}RawFresh_{suffix}.lean'
  ev=a/'evidence'/f'{i}.json'
  assert ev.exists() and fresh.with_suffix('.audit.txt').exists() and 'raw exact zero-axiom: '+source+'; source type dependencies: []' in fresh.with_suffix('.audit.txt').read_text()
  for stem in [prefix+'Replay',prefix+'Port',prefix+'Fresh',prefix+'RawFresh']:
   for ext in ['.lean','.audit.txt']:
    x=w/'host'/(stem+'_'+suffix+ext);shutil.copy2(x,root/'host'/x.name)
  for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
   src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
  c=root/'host'/comp.name;f=root/'host'/fresh.name;task=root/'tasks'/f'{i}.json';proof=root/'proofs'/f'{i}.json';rep=root/'replays'/f'{i}.lean';e=json.loads(ev.read_text());s=e['sha256']
  assert sha(task)==s['task'] and sha(proof)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
  assert ('exact zero-axiom: '+source) in c.with_suffix('.audit.txt').read_text()
  out['entries'].append(dict(source=source,sourceKind='theorem',encodingRoute=route,arithmeticStatement=json.dumps(json.loads(task.read_text())[1],separators=(',',':')),bridge=alias,bridgeFile=paths(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],normalized=False,mathlibTypeAxioms=[],paCertificate=dict(evidence_path=paths(root/'evidence'/ev.name),task_path=paths(task),proof_path=paths(proof),replay_path=paths(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=dict(theorem=alias,comparison_path=paths(c),comparison_sha256=sha(c),fresh_import_path=paths(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,fresh_check_kind='raw_source_declaration',source_type_axioms=[]))))
assert len({e['source'] for e in out['entries']})==6
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
ledger=json.load(open(P/'peanlib-public/sources/scope-evidence.json'));coverage={r['source']:'public-base-3620771' for r in ledger['entries']}
for f in P.glob('*/package/scope-evidence-fragment.json'):
 for r in json.load(open(f))['entries']:coverage[r['source']]=str(f.parent.parent.name)
for e in out['entries']:coverage[e['source']]='signed-completion'
recognized=[json.loads(x)[0] for x in open(P/'signed-wide/recognized.ndjson')]
missing=[x for x in recognized if x not in coverage]
assert len(recognized)==128 and not missing,missing
(root/'scanner/coverage-reconciliation.json').write_text(json.dumps(dict(catalogUniqueNames=202056,sourceNamedTheoremSlots=202058,actualResolved=10286,absentOrUnimported=191770,recognized=128,sourceRows=[{'source':n,'evidenceCohort':coverage[n]} for n in recognized]),indent=2)+'\n')
print('6 exact source rows; all 128 recognized accounted for with known exact source fragments')
