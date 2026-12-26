from pathlib import Path
import json,hashlib,shutil,copy
d=Path.cwd();root=Path('release-bounds')
root.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
lower='survey/rat-natsqrt-lower-cohort'; upper='survey/rat-natsqrt-upper-cohort'
shutil.copytree(Path('release-lower')/lower, root/lower)
for n in ('FreshLowerExact.lean','FreshLowerExact.audit.txt'):shutil.copy2(n,root/lower/n)
out=root/upper;out.mkdir(parents=True)
for n in ['SqrtUpper.lean','SqrtUpper.audit.txt','SqrtBounds.lean','SqrtBounds.audit.txt','FreshUpperExact.lean','FreshUpperExact.audit.txt','Replay.audit.txt','RatSqrtGraph.audit.txt','build.py']:
 shutil.copy2(Path('upper')/n,out/n)
shutil.copy2('package-bounds.py',out/'package-bounds.py')
shutil.copy2('fix-reports.mjs',out/'fix-reports.mjs')
# Keep per-source independent fresh reports; exact normalized headers then set by actual current validator.
lowerEntry=json.load(open('release-lower/scope-evidence-fragment.json'))['entries'][0]
oldEntries=json.load(open('exact-source/survey/nnrat-complete-v10/entries.json'))
template=next(x for x in oldEntries if x['source']=='Rat.den_intFract')
r=copy.deepcopy(template)
p='survey/nnrat-complete-v10/evidence/ratfract_d76ecde423188c17'
receipt=json.load(open('upper/evidence.json'))
assert Path('upper/Replay.audit.txt').read_text()==receipt['standalone']
for k,n in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:
 assert sha(Path('upper')/n)==receipt['sha256'][k]
# Same independently compiled bridge support source files, whose exact original hashes were previously checked.
deps=copy.deepcopy(lowerEntry['bridgeDependencies'])
for dep in deps:
 if dep['path'].endswith('/Arithmetic.lean'):
  dep['path']=p+'/Arithmetic.lean';dep['sha256']=sha('upper/Arithmetic.lean')
 assert sha(Path('exact-source')/dep['path'])==dep['sha256']
 assert sha(Path('upper')/Path(dep['path']).name)==dep['sha256']
deps.append(dict(path=upper+'/SqrtBounds.lean',sha256=sha(out/'SqrtBounds.lean'),axioms=[]))
assert "'Peanlib.RatSqrtBounds.square' does not depend on any axioms" in Path('upper/SqrtBounds.audit.txt').read_text()
assert "'Peanlib.RatSqrtUpper.lt_sq' does not depend on any axioms" in Path('upper/SqrtUpper.audit.txt').read_text()
r.update(source='Nat.lt_ratSqrt_add_inv_prec_sq',encodingRoute='signed-rational-square-root-addition-coordinate-graph',bridge='Peanlib.RatSqrtUpper.lt_sq',bridgeFile=upper+'/SqrtUpper.lean',bridgeSHA256=sha(out/'SqrtUpper.lean'),bridgeDependencies=deps)
c=r['paCertificate'];c.update(task_path=p+'/task.json',proof_path=p+'/proof.json',replay_path=p+'/Replay.lean')
for k in ['task','proof','replay']: assert c[k+'_sha256']==receipt['sha256'][k]
c['exact_import'].update(theorem=r['bridge'],comparison_path=r['bridgeFile'],comparison_sha256=r['bridgeSHA256'])
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[lowerEntry,r]),indent=2)+'\n')
(out/'README.md').write_text('''# Rational square root strict upper square bound

The exact concrete Mathlib theorem Nat.lt_ratSqrt_add_inv_prec_sq is represented with a transparent Rat.pow-compatible square and the actual concrete rational addition, with the full positive precision premise. The canonical reduced fraction addition bridge, derived from the existing PA AddCert and ProductCert, transports the exact numerator/denominator ratio of (sqrt(x*p^2)+1)/p. The actual PA strict scaling witness and the stock Nat square root graph then prove the strict upper bound. No new mathematical premises; exact original source proof excluded transitively including opaque definitions. Independent raw-type Kernel typed-let and saved zero axiom proof (raw dependencies propext, Quot.sound, Classical.choice).

Reproduction: compile this cohort independently from the lower cohort, because both use distinct standalone Replay modules (upper uses ratfract_d76ecde423188c17, lower uses ratfloor_a762bd4a81626b0f). Copy referenced primary receipt Replay.lean/Arithmetic.lean and bridgeDependencies actual files (from their exact published paths) into an isolated directory; copy this cohort's SqrtBounds.lean generic helper, SqrtUpper.lean, FreshUpperExact.lean and build.py. Set official stock Lean 4.33.1 and pinned Mathlib LEAN_PATH, including the actual source-built Mathlib.Data.Rat.NatSqrt.Defs module. Run python build.py with current directory, LEAN_PATH and FreshUpperExact. Compare independent Replay.audit.txt to original receipt standalone text. No modified compiler.
''')
