from pathlib import Path
import json,hashlib,shutil,copy
root=Path('release-parity-unit-cut');root.mkdir(exist_ok=False);cohort='survey/int-parity-unit-rat-cut-residual-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
D=json.load(open('rat-ledger-6ae4dd23.json'))['entries']
floor=next(x for x in D if x['source']=='Rat.floor_intCast_div_natCast')
ratcut=next(x for x in D if x['source']=='Rat.toNNRat_eq_zero')
parityWanted={'GraphSupport.lean','NNRatIntegerSupport.lean','RatSignedEncoding.lean','RatIntSemantic.lean','RatIntCongrBridge.lean','RatIntDivGraph.lean'}
unitWanted={'GraphSupport.lean','NNRatIntegerSupport.lean','NNRatCoreSupport.lean','NNRatOrderSupport.lean','NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean','NNRatProductSupport.lean'}
ratDeps=copy.deepcopy(ratcut['bridgeDependencies'])
ratDeps.append(dict(path=ratcut['bridgeFile'],sha256=ratcut['bridgeSHA256'],axioms=[]))
ratRef=Path(ratcut['paCertificate']['evidence_path']).parent.as_posix()
ratDeps.append(dict(path=ratRef+'/Arithmetic.lean',sha256=sha('rat-nncut-alias/Arithmetic.lean'),axioms=[]))
rows=[]
plans=[
 ('parity-complements','ParityComplements','Int.emod_two_ne_one','Peanlib.IntParityComplements.emod_two_ne_one','FreshModNotOne',False,'survey/int-parity-auto-cohort','parity_auto_b08834f2b77d044a',[x for x in floor['bridgeDependencies'] if Path(x['path']).name in parityWanted]),
 ('parity-complements','ParityComplements','Int.emod_two_ne_zero','Peanlib.IntParityComplements.emod_two_ne_zero','FreshModNotZero',False,'survey/int-parity-auto-cohort','parity_auto_b08834f2b77d044a',[x for x in floor['bridgeDependencies'] if Path(x['path']).name in parityWanted]),
 ('parity-complements','ParityComplements','Int.two_dvd_ne_zero','Peanlib.IntParityComplements.two_dvd_ne_zero','FreshDvdNotZero',False,'survey/int-parity-auto-cohort','parity_auto_b08834f2b77d044a',[x for x in floor['bridgeDependencies'] if Path(x['path']).name in parityWanted]),
 ('unit-mag-alias','UnitMagAlias','Int.IsUnit.natAbs_eq','Peanlib.IntUnitMagAlias.natAbs_eq','FreshUnitMag',True,'','dvd_one',[x for x in floor['bridgeDependencies'] if Path(x['path']).name in unitWanted]),
 ('rat-nncut-alias','RatCutAlias','Rat.toNNRat_of_nonpos','Peanlib.RatCutAlias.toNNRat_of_nonpos','FreshRatCut',True,'','',ratDeps)]
for dn,mod,src,thm,fresh,normalized,prefix,id,deps in plans:
 d=Path(dn);e=json.load(open(d/'evidence.json'));assert (d/'Replay.audit.txt').read_text()==e['standalone']
 for k,n in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(d/n)==e['sha256'][k]
 for dep in deps:
  assert sha(d/Path(dep['path']).name)==dep['sha256']
  p=Path('validator-6ae4dd23')/dep['path'];p.parent.mkdir(parents=True,exist_ok=True)
  if p.exists():assert sha(p)==dep['sha256']
  else:shutil.copyfile(d/Path(dep['path']).name,p)
 dest=out/dn;dest.mkdir(exist_ok=True)
 for n in [mod+'.lean',mod+'.audit.txt',fresh+'.lean',fresh+'.audit.txt','Replay.audit.txt','build.py']:shutil.copy2(d/n,dest/n)
 assert f"'{thm}' does not depend on any axioms" in (d/(mod+'.audit.txt')).read_text()
 rep=(d/(fresh+'.audit.txt')).read_text()
 if normalized:
  rawDeps=json.loads(rep.splitlines()[0])
  assert rep==json.dumps(rawDeps,separators=(',',':'))+'\n'+f"'{thm}' does not depend on any axioms\n"
 else:
  rawDeps=[];assert rep==f"'{thm}' does not depend on any axioms\n'{thm}_checked' does not depend on any axioms\n"
 br=cohort+'/'+dn+'/'+mod+'.lean';fr=cohort+'/'+dn+'/'+fresh+'.lean'
 x=dict(theorem=thm,comparison_path=br,comparison_sha256=sha(dest/(mod+'.lean')),fresh_import_path=fr,fresh_import_sha256=sha(dest/(fresh+'.lean')),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=normalized,source_type_axioms=rawDeps,fresh_check_kind='kernel_defeq_typed_let' if normalized else 'raw_source_declaration')
 if normalized:
  x.update(normalized_type='pending actual extractor',fresh_import_report_path=cohort+'/'+dn+'/'+fresh+'.audit.txt',fresh_import_report_sha256=sha(dest/(fresh+'.audit.txt')))
 def old(sub,ext):return '/'.join(a for a in [prefix,sub,id+'.'+ext] if a)
 if dn=='rat-nncut-alias':
  paths={k:ratRef+'/'+f for k,f in [('evidence_path','evidence.json'),('task_path','task.json'),('proof_path','proof.json'),('replay_path','Replay.lean')]}
 else:
  paths=dict(evidence_path=old('evidence','json'),task_path=old('tasks','json'),proof_path=old('proofs','json'),replay_path=old('replays','lean'))
 cert=dict(**paths,task_sha256=e['sha256']['task'],proof_sha256=e['sha256']['proof'],replay_sha256=e['sha256']['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=x)
 r=dict(source=src,sourceKind='theorem',normalized=normalized,mathlibTypeAxioms=rawDeps,encodingRoute='signed-integer-parity-unit-rational-order-coordinate-graph',arithmeticStatement=json.dumps(json.load(open(d/'task.json'))[1],separators=(',',':')),bridge=thm,bridgeFile=br,bridgeSHA256=sha(dest/(mod+'.lean')),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps,paCertificate=cert)
 if normalized:r['normalizedType']='pending actual extractor'
 rows.append(r)
 for oldkey,local in [('evidence_path','evidence.json'),('task_path','task.json'),('proof_path','proof.json'),('replay_path','Replay.lean')]:
  q=Path('validator-6ae4dd23')/cert[oldkey];q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():assert sha(q)==sha(d/local)
  else:shutil.copyfile(d/local,q)
shutil.copyfile('package-parity-unit-cut.py',out/'package-parity-unit-cut.py')
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=rows),indent=2)+'\n')
(out/'README.md').write_text('''# Five residual signed parity, unit magnitude, rational order cut theorems

Three concrete Int remainder complement lemmas directly use genuine published PA residue dichotomy certificate parity_auto_b08834f2b77d044a on the signed Euclidean remainder representative. The divisibility complement additionally proves the exact quotient decomposition. Int.IsUnit.natAbs_eq uses actual published PA dvd_one on the signed inverse witness magnitudes after reconstructing the exact concrete integer Monoid with choice-free power rules and proof-irrelevant class fields. Rat.toNNRat_of_nonpos is the reverse direction of the previously PA-proved concrete normalized Rat/NNRat cut-order equivalence.

All three genuine primary PA receipts independently rebuilt with pinned official stock Lean 4.33.1, no additional mathematical premises. Raw parity source types and saved proofs zero axioms; unit and rational cut saved normalized proofs zero axioms, actual raw source type dependencies respectively [propext] and [propext, Quot.sound, Classical.choice]. Fresh kernel exact type assignments and opaque-inclusive transitive source exclusion passed independently for all five. Reproduction: each separate subdirectory is its own isolated build. Copy actual primary receipt Replay.lean, Arithmetic.lean if listed, all ledger bridgeDependencies exact source files, then the new host and Fresh*.lean wrappers and build.py. Use pinned official stock Lean and Mathlib LEAN_PATH; build the host module and run each independent fresh wrapper, compare actual recorded audits. Standalone Replay rebuild in empty LEAN_PATH verifies six declaration audit. No modified compiler.
''')
