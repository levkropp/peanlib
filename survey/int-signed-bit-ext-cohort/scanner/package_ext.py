import json,pathlib,hashlib,shutil
P=pathlib.Path.cwd();w=P/'signed-bit-ext-next';pkg=w/'package';root=pkg/'survey/int-signed-bit-ext-cohort';up=P/'peanlib-public'
if pkg.exists():shutil.rmtree(pkg)
for d in ['host','scanner']:(root/d).mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def path(p):return str(p.relative_to(pkg))
for x in ['IntBitExtSupport.lean','IntBitExtSupport.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'README.md',root/'README.md')
for x in ['generate_ext.py','generate_review.py','host_ext.py','fresh_ext.py','package_ext.py','validate_ext.mjs','host.log','host-final.log','fresh.log','fresh-final.log','ProbeFunctionEq.lean','ProbeFunctionEq.txt']:
 f=w/x
 if f.exists():shutil.copy2(f,root/'scanner'/x)
shutil.copy2(P/'signed-pointwise-next/RawTypeAudit.txt',root/'scanner/RawTypeAudit.txt')
for x in ['IntBitFunctionReview.lean','IntBitFunctionReview.audit.txt']:shutil.copy2(w/'host'/x,root/'host'/x)
shutil.copy2(w/'auto/review.json',root/'scanner/review.json')
shutil.copy2(w/'auto/proposals.json',root/'scanner/proposals.json')
out=dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[])
rawdeps={}
for line in (P/'signed-pointwise-next/RawTypeAudit.txt').read_text().splitlines():
 if line.startswith('RAW_TYPE '):
  name,ds=line[len('RAW_TYPE '):].rsplit(': ',1);rawdeps[name]=[] if ds=='[]' else ['propext'] if ds=='[propext]' else ['UNKNOWN']
for r in json.load(open(w/'auto/proposals.json')):
 i=r['id'];source=r['source'];alias='Peanlib.SignedBits.'+r['alias'];suf=i.split('_')[-1];deps=rawdeps[source];norm=r['normalizedType']
 c=w/'host'/f'SignedBitExtPort_{suf}.lean';f=w/'host'/(('SignedBitExtNormalFresh_' if norm else 'SignedBitExtRawFresh_')+r['alias']+'.lean')
 audit=f.with_suffix('.audit.txt').read_text()
 if norm:assert deps==['propext'] and 'normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext]' in audit
 else:assert deps==[] and 'raw exact zero-axiom: '+source+'; source type dependencies: []' in audit
 assert 'exact zero-axiom: '+source in c.with_suffix('.audit.txt').read_text()
 for x in [c,c.with_suffix('.audit.txt'),f,f.with_suffix('.audit.txt')]:shutil.copy2(x,root/'host'/x.name)
 c=root/'host'/c.name;f=root/'host'/f.name
 prefix='survey/'+('int-parity-auto-cohort' if i.startswith('parity') else 'int-signed-completion-cohort')+'/'
 ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean'
 e=json.load(open(up/ep));s=e['sha256']
 for k,p in [('task',tp),('proof',pp),('replay',rp)]:assert sha(up/p)==s[k]
 statement=json.load(open(up/tp))[1]
 assert e['verification']['kernel'] and len(e['zeroAxiomDeclarations'])==6
 ex=dict(theorem=alias,comparison_path=path(c),comparison_sha256=sha(c),fresh_import_path=path(f),fresh_import_sha256=sha(f),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=bool(norm),fresh_check_kind='kernel_defeq_typed_let' if norm else 'raw_source_declaration',source_type_axioms=deps)
 deps2=[dict(path=path(root/'host/IntBitExtSupport.lean'),sha256=sha(root/'host/IntBitExtSupport.lean'),axioms=[]),dict(path='survey/int-signed-bit-pointwise-cohort/host/IntBitPointSupport.lean',sha256=sha(P/'signed-pointwise-next/host/IntBitPointSupport.lean'),axioms=[]),dict(path='survey/int-signed-bit-cohort/host/IntBitSupport.lean',sha256=sha(P/'signed-bit-next/host/IntBitSupport.lean'),axioms=[]),dict(path='survey/int-parity-auto-cohort/host/ParityReplay_b08834f2b77d044a.lean',sha256=sha(up/'survey/int-parity-auto-cohort/host/ParityReplay_b08834f2b77d044a.lean'),axioms=[])]
 ent=dict(source=source,sourceKind='theorem',normalized=bool(norm),mathlibTypeAxioms=deps,encodingRoute='signed-bit-extensionality-and-constructive-bitwise-recurrence',arithmeticStatement=json.dumps(statement,separators=(',',':')),bridge=alias,bridgeFile=path(c),bridgeSHA256=sha(c),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps2,paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=ex))
 if norm:ent['normalizedType']=norm;ex['normalized_type']=norm
 out['entries'].append(ent)
assert len(out['entries'])==7 and sum(r['normalized'] for r in out['entries'])==6
(pkg/'scope-evidence-fragment.json').write_text(json.dumps(out,indent=2)+'\n')
print('7 exact source types, 6 normalized, 2 explicit shared PA pins')

review=dict(schemaVersion=1,mathlibRevision=out['mathlibRevision'],leanVersion=out['leanVersion'],entries=[])
rev=root/'host/IntBitFunctionReview.lean'
audit=rev.with_suffix('.audit.txt').read_text()
prefix='survey/int-signed-completion-cohort/';i='divext_auto_8023228f2c6e6f69'
ep=prefix+'evidence/'+i+'.json';tp=prefix+'tasks/'+i+'.json';pp=prefix+'proofs/'+i+'.json';rp=prefix+'replays/'+i+'.lean';e=json.load(open(up/ep));s=e['sha256']
for r in json.load(open(w/'auto/review.json')):
 name=r['source'];point=r['pointwise'];bridge=r['bridge']
 assert f"'{point}' does not depend on any axioms" in audit
 assert f"'{bridge}' depends on axioms: [propext, Quot.sound]" in audit
 assert 'reviewed PA pointwise zero-axiom with kernel exact source equivalence [propext, Quot.sound]: '+name in audit
 review['entries'].append(dict(source=name,sourceKind='theorem',encodingRoute='reviewed-signed-bitwise-pointwise-function-equality',arithmeticStatement=json.dumps(json.load(open(up/tp))[1],separators=(',',':')),mathlibTypeAxioms=['propext'],bridge=bridge,bridgeFile=path(rev),bridgeSHA256=sha(rev),bridgeKernelChecked=True,bridgeAxioms=['propext','Quot.sound'],pointwiseProof=point,pointwiseType=r['pointwiseType'],pointwiseProofFile=path(rev),pointwiseProofSHA256=sha(rev),pointwiseProofAxioms=[],note='Full pointwise clean signed integer equality verified without axioms; exact original function-equality type is kernel-equivalent via separately audited [propext, Quot.sound] host theorem. Exact original import pending; no exact coverage credit. Primary bounded split uniqueness PA receipt and secondary parity-range support are already verified.',paCertificate=dict(evidence_path=ep,task_path=tp,proof_path=pp,replay_path=rp,task_sha256=s['task'],proof_sha256=s['proof'],replay_sha256=s['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='needs_function_equality_import')))
assert len(review['entries'])==4
(pkg/'scope-evidence-reviewed-pending-fragment.json').write_text(json.dumps(review,indent=2)+'\n')
print('4 reviewed PA-only function-equality candidates, no exact imports')
