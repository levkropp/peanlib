import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();w=P/'zmod-int-next';pkg=w/'package';root=pkg/'survey/zmod-int-cast-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['ZModIntSupport.lean','ZModIntSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['generate_zmod.py','host_zmod.py','fresh_zmod.py','package_zmod.py','validate_zmod.mjs','RawTypeAudit.lean','RawTypeAudit.txt','host-final.log','fresh.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
shutil.copy2(w/'auto/proposals.json',root/'scanner/proposals.json')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for r in json.load(open(w/'auto/proposals.json')):
 i=r['id'];source=r['source'];alias='Peanlib.ZModInt.'+r['alias'];suf=i.split('_')[-1];deps=r['rawDeps'];norm=r['normalizedType']
 c=w/'host'/f'ZModIntPort_{suf}.lean';f=w/'host'/(('ZModIntNormalFresh_' if norm else 'ZModIntRawFresh_')+r['alias']+'.lean')
 audit=f.with_suffix('.audit.txt').read_text()
 if norm:assert deps and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: ['+', '.join(deps)+']' in audit
 else:assert deps==[] and 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 prefix='survey/'+('int-modeq-auto-cohort' if i.startswith('modeq_auto') else 'int-signed-completion-cohort')+'/'
 ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean'
 e=json.load(open(up/ep));s=e['sha256']
 for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(up/p)==s[k]
 statement=json.load(open(up/tp))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 deps2=[dict(path=path(root/'host/ZModIntSupport.lean'),sha256=sha(root/'host/ZModIntSupport.lean'),axioms=[]),dict(path='survey/bitvec-exact-cohort/host/BitVecSupport.lean',sha256=sha(P/'bitvec-next/host/BitVecSupport.lean'),axioms=[]),dict(path='survey/int-signed-bit-cohort/host/IntBitSupport.lean',sha256=sha(P/'signed-bit-next/host/IntBitSupport.lean'),axioms=[])]
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='full-signed-zmod-cast-integer-residue-graph',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps2,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
assert len(out['entries'])==13 and sum(r['normalized'] for r in out['entries'])==13
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('13 exact normalized full-modulus source types, 2 explicit prior PA pins')
