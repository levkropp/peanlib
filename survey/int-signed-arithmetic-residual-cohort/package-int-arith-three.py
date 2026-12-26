import json,hashlib,shutil
from pathlib import Path
root=Path('release-int-arith-three');root.mkdir(exist_ok=False);cohort='survey/int-signed-arithmetic-residual-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
floor=next(x for x in json.load(open('rat-latest-ledger.json'))['entries'] if x['source']=='Rat.floor_intCast_div_natCast')
allDep=floor['bridgeDependencies']
rows=[]
for dn,mod,src,thm,checked,prefix,id,wanted in [
 ('int-div-iff','DivIff','Int.dvd_div_iff_mul_dvd','Peanlib.IntDvdDivIff.dvd_div_iff_mul_dvd','Peanlib.IntDvdDivIff.checked','survey/int-signed-completion-cohort','divfinal_auto_edf5f93c0ab7ddf8',{'GraphSupport.lean','NNRatIntegerSupport.lean','NNRatCoreSupport.lean','NNRatOrderSupport.lean','NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean','NNRatProductSupport.lean','RatSignedEncoding.lean','RatIntSemantic.lean','RatIntCongrBridge.lean','RatIntDivGraph.lean'}),
 ('int-square-abs','SquareAbs','Int.natAbs_sq','Peanlib.IntSquareAbs.natAbs_sq','Peanlib.IntSquareAbs.checked','survey/int-tranche-two','int_two_square_eq_iff',set()),
 ('int-product-zero','ProductZero','Int.eq_zero_or_eq_zero_of_mul_eq_zero','Peanlib.IntProductZero.zero_or_zero','Peanlib.IntProductZero.checked','','product_nonzero',{'GraphSupport.lean','NNRatIntegerSupport.lean','NNRatCoreSupport.lean','NNRatOrderSupport.lean','NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean'})]:
 d=Path(dn);e=json.load(open(d/'evidence.json'));assert (d/'Replay.audit.txt').read_text()==e['standalone']
 for k,n in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(d/n)==e['sha256'][k]
 dep=[x for x in allDep if Path(x['path']).name in wanted]
 assert {Path(x['path']).name for x in dep}==wanted
 for x in dep:assert sha(d/Path(x['path']).name)==x['sha256']
 dest=out/dn;dest.mkdir()
 for n in [mod+'.lean',mod+'.audit.txt','FreshExact.lean','FreshExact.audit.txt','Replay.audit.txt','build.py']:shutil.copy2(d/n,dest/n)
 assert (d/'FreshExact.audit.txt').read_text()==f"'{thm}' does not depend on any axioms\n'{checked}' does not depend on any axioms\n"
 assert f"'{thm}' does not depend on any axioms" in (d/(mod+'.audit.txt')).read_text()
 br=cohort+'/'+dn+'/'+mod+'.lean';fr=cohort+'/'+dn+'/FreshExact.lean'
 x=dict(theorem=thm,comparison_path=br,comparison_sha256=sha(dest/(mod+'.lean')),fresh_import_path=fr,fresh_import_sha256=sha(dest/'FreshExact.lean'),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,source_type_axioms=[],fresh_check_kind='raw_source_declaration')
 def old(sub,ext):return '/'.join(a for a in [prefix,sub,id+'.'+ext] if a)
 cert=dict(evidence_path=old('evidence','json'),task_path=old('tasks','json'),proof_path=old('proofs','json'),replay_path=old('replays','lean'),task_sha256=e['sha256']['task'],proof_sha256=e['sha256']['proof'],replay_sha256=e['sha256']['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=x)
 rows.append(dict(source=src,sourceKind='theorem',normalized=False,mathlibTypeAxioms=[],encodingRoute='signed-integer-arithmetic-coordinate-graph',arithmeticStatement=json.dumps(json.load(open(d/'task.json'))[1],separators=(',',':')),bridge=thm,bridgeFile=br,bridgeSHA256=sha(dest/(mod+'.lean')),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=dep,paCertificate=cert))
 # Current-validator independent full receipt reconstruction on exact published bytes, not a fabricated catalogue.
 for oldkey,local in [('evidence_path','evidence.json'),('task_path','task.json'),('proof_path','proof.json'),('replay_path','Replay.lean')]:
  q=Path('current-validator')/cert[oldkey];q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():assert sha(q)==sha(d/local)
  else:shutil.copyfile(d/local,q)
shutil.copy2('package-int-arith-three.py',out/'package-int-arith-three.py')
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=rows),indent=2)+'\n')
(out/'README.md').write_text('''# Three concrete signed arithmetic residuals

- Int.dvd_div_iff_mul_dvd: complete signed exact divisor quotient equivalence including zero divisor; actual PA standalone divfinal_auto_edf5f93c0ab7ddf8 gives the reverse, clean signed exact quotient witness and explicit multiplication associativity give the other direction.
- Int.natAbs_sq: actual PA square-equality witness int_two_square_eq_iff supplies the general same-magnitude-square equality after sign branch interpretation; specialize to the absolute magnitude cast.
- Int.eq_zero_or_eq_zero_of_mul_eq_zero: actual standalone PA product_nonzero witness on positive magnitudes contradicts zero signed product when both signed factors are nonzero.

All original raw source types and saved proofs zero-axiom, exact independent stock 4.33.1 declaration insertion with opaque-inclusive original source exclusion and actual PA exportedNegative proof dependence. All three distinct original receipts independently rerun standalone with exact six zero-axiom declaration reports. Reproduction: each subdirectory is an independent module root; copy its previously published receipt Replay.lean and bridgeDependencies files from the SHA-pinned ledger paths, the subdirectory's source files and build.py. Use official stock Lean 4.33.1 and pinned Mathlib LEAN_PATH. Build the named host module with build.py then independently run FreshExact.lean; standalone Replay must compile in empty LEAN_PATH. No modified compiler, no additional mathematical premises.
''')
