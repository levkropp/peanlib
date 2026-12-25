import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();pkg=P/'abs-mix-next/package';root=pkg/'survey/int-abs-mix-cohort';w=P/'absmod-next';a=w/'auto'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner','tasks','proofs','replays','evidence','verify','standalone-audit','check']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for file in (P/'abs-square-next/host').iterdir():shutil.copy2(file,root/'host'/file.name)
for x in ['absmod_solver.py','check_absmod.py','verify_absmod.py','host_absmod.py','fresh_absmod.py','verify.log','host.log','fresh.log']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
for x in ['proposals.json','check-summary.json','verify-summary.json']:shutil.copy2(a/x,root/'scanner'/x)
shutil.copy2(P/'abs-mix-next/README.md',root/'README.md')
shutil.copy2(P/'abs-mix-next/package_mix.py',root/'scanner/package_mix.py')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
for r in json.load(open(a/'proposals.json')):
 i=r['id'];source=r['source'];alias='Peanlib.SignedMagnitude.'+r['alias'];suf=i.split('_')[-1];norm=r['normalizedType'];deps=['propext'] if norm else []
 c=w/'host'/f'AbsModPort_{suf}.lean';f=w/'host'/(('AbsModNormalFresh_' if norm else 'AbsModRawFresh_')+r['alias']+'.lean')
 audit=f.with_suffix('.audit.txt').read_text()
 assert ('normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext]' if norm else 'raw exact zero-axiom: '+source+'; source type dependencies: []') in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [w/'host'/f'AbsModReplay_{suf}.lean',w/'host'/f'AbsModReplay_{suf}.audit.txt',c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 for d,ext in [('tasks','.json'),('proofs','.json'),('replays','.lean'),('evidence','.json'),('verify','.json'),('standalone-audit','.txt'),('check','.json')]:
  src=a/d/(i+ext);shutil.copy2(src,root/d/src.name)
 c=root/'host'/c.name;f=root/'host'/f.name;t=root/'tasks'/(i+'.json');p=root/'proofs'/(i+'.json');rep=root/'replays'/(i+'.lean');ev=root/'evidence'/(i+'.json');e=json.load(open(ev));s=e['sha256']
 assert sha(t)==s['task'] and sha(p)==s['proof'] and sha(rep)==s['replay'] and e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='signed-magnitude-congruence-normalization',arithmeticStatement=json.dumps(json.load(open(t))[1],separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=[dict(path='survey/int-magnitude-auto-cohort/host/IntMagnitudeBridge.lean',sha256=sha(P/'abs-next/host/IntMagnitudeBridge.lean'),axioms=[])],paCertificate=dict(evidence_path=path(ev),task_path=path(t),proof_path=path(p),replay_path=path(rep),task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
# Explicit shared prior PA certificate references. New source proof/compare/fresh paths only.
prior={x['source']:x for x in json.load(open(P/'peanlib-public/sources/scope-evidence.json'))['entries']}
c=root/'host/MulSelfExact.lean';f=root/'host/MulSelfFresh.lean'
for op in ['eq','le','lt']:
 src='Int.natAbs_'+op+'_iff_mul_self_'+op;old='Int.natAbs_'+op+'_iff_sq_'+op
 assert 'exact zero-axiom: '+src in c.with_suffix('.audit.txt').read_text() and 'raw exact zero-axiom: '+src+'; source type dependencies: []' in f.with_suffix('.audit.txt').read_text()
 e=prior[old];cert=e['paCertificate'].copy();alias='Peanlib.SignedMagnitude.magnitude_mul_self_'+op
 cert['exact_import']=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,fresh_check_kind='raw_source_declaration',source_type_axioms=[])
 out['entries'].append(dict(source=src,sourceKind='theorem',normalized=False,mathlibTypeAxioms=[],encodingRoute='shared-checked-square-PA-polynomial-magnitude',arithmeticStatement=e['arithmeticStatement'],bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],paCertificate=cert))
assert len(out['entries'])==6 and len({r['source'] for r in out['entries']})==6 and len(list((root/'evidence').glob('*.json')))==2
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('6 exact, 2 new strict PA receipt pins + 3 prior shared pins')
