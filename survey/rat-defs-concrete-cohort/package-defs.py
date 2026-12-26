from pathlib import Path
import json,hashlib,shutil,copy
root=Path('release-defs');root.mkdir(exist_ok=False)
cohort='survey/rat-defs-concrete-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ledger=json.load(open('rat-latest-ledger.json'))['entries']
floor=next(x for x in ledger if x['source']=='Rat.floor_intCast_div_natCast')
cast=next(x for x in ledger if x['source']=='Rat.intCast_injective')
entries=[]
for template,source,proof,mod,check,origin,child in [
 (floor,"Rat.mkRat_num_den'",'Peanlib.RatDefsExtra.mkRat_self','DefsMkRat','FreshMkRat',Path('.'),'mkRat'),
 (cast,'Rat.coe_int_inj','Peanlib.RatDefsExtra.intCast_inj','DefsIntInj','FreshCastInj',Path('defs-extra-cast'),'cast')]:
 r=copy.deepcopy(template)
 dep=copy.deepcopy(r['bridgeDependencies'])
 ref=str(Path(r['paCertificate']['evidence_path']).parent.as_posix())
 # DefsMkRat's full exact transitive source closure is a subset of the existing product/floor support receipt.
 if child=='mkRat':
  wanted={'GraphSupport.lean','NNRatCoreSupport.lean','NNRatIntegerSupport.lean','NNRatOrderSupport.lean','NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean','NNRatProductSupport.lean'}
  dep=[x for x in dep if Path(x['path']).name in wanted]
  dep.append(dict(path='survey/nnrat-complete-v10/RatSquareSupport.lean',sha256=sha('RatSquareSupport.lean'),axioms=[]))
 else:
  # Prior independent exact injection theorem is a proof bridge, not any original Mathlib theorem.
  dep.append(dict(path=template['bridgeFile'],sha256=template['bridgeSHA256'],axioms=[]))
 dep.append(dict(path=ref+'/Arithmetic.lean',sha256=sha(origin/'Arithmetic.lean'),axioms=[]))
 receipt=json.load(open(origin/'evidence.json'))
 assert Path(origin/'Replay.audit.txt').read_text()==receipt['standalone']
 for k,p in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:
  assert sha(origin/p)==receipt['sha256'][k]==r['paCertificate'][k+'_sha256']
 for x in dep:
  assert sha(origin/Path(x['path']).name)==x['sha256'],x
 dest=out/child;dest.mkdir()
 for n in [mod+'.lean',mod+'.audit.txt',check+'.lean',check+'.audit.txt','Replay.audit.txt','build.py']:
  shutil.copy2(origin/n,dest/n)
 assert f"'{proof}' does not depend on any axioms" in Path(origin/(mod+'.audit.txt')).read_text()
 ds=json.loads(Path(origin/(check+'.audit.txt')).read_text().splitlines()[0])
 prefix=cohort+'/'+child
 r.update(source=source,bridge=proof,bridgeFile=prefix+'/'+mod+'.lean',bridgeSHA256=sha(dest/(mod+'.lean')),bridgeDependencies=dep,mathlibTypeAxioms=ds,encodingRoute='signed-rational-reduced-embedding-coordinate-graph')
 c=r['paCertificate'];c.update(task_path=ref+'/task.json',proof_path=ref+'/proof.json',replay_path=ref+'/Replay.lean')
 c['exact_import'].update(theorem=proof,comparison_path=r['bridgeFile'],comparison_sha256=r['bridgeSHA256'],source_type_axioms=ds)
 entries.append(r)
shutil.copy2('package-defs.py',out/'package-defs.py')
shutil.copy2('fix-reports.mjs',out/'fix-reports.mjs')
(out/'README.md').write_text('''# Remaining concrete rational normalization and integer injection

Two exact concrete source declarations from Mathlib.Data.Rat.Defs. Rat.mkRat_num_den' is obtained by actual PA-certified rational cross normalization on a reduced fraction multiplied by 1. The PA gcd/product reduction certificate proves the two resulting canonical coordinates are unaltered; the normalized rational is the original. Rat.coe_int_inj uses the prior genuine signed-coordinate equality PA witness via Peanlib.NNRatStructural.exact_c1ed4cc9a2c9, with the reverse implication by ordinary congruence of the concrete integer embedding.

Both saved normalized proofs have zero axioms and complete raw source type assignments checked independently in pinned official stock Lean 4.33.1, Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, opaque-inclusive original source exclusion. Raw source type dependency arrays are the actual fresh check outputs, and exact normalized header text/report bytes are gate-checked using unmodified current 7217a644 auditExactMode. Each uses a distinct original published PA receipt with separately rerun standalone Replay all six axiom-free declarations.

Reproduction: copy referenced original Replay.lean, Arithmetic.lean and listed bridgeDependencies files into two fresh independent directories (mkRat, cast), then copy the corresponding new .lean files and build.py. Set official stock Lean PATH and the pinned Mathlib LEAN_PATH; run python build.py with cwd, LEAN_PATH and the fresh exact check module name. These proof sources do not depend on the original Mathlib theorem proof.
''')
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=entries),indent=2)+'\n')
