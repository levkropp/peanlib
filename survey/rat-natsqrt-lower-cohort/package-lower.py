from pathlib import Path
import json,hashlib,shutil,copy,zipfile
d=Path.cwd(); root=d/'release-lower'; cohort='survey/rat-natsqrt-lower-cohort'; out=root/cohort
out.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ref='survey/nnrat-complete-v10/evidence/ratfloor_a762bd4a81626b0f'
r=copy.deepcopy(json.load(open('release-three/scope-evidence-fragment.json'))['entries'][2])
for n in ['SqrtBounds.lean','SqrtBounds.audit.txt','FreshSqrtBounds.lean','FreshSqrtBounds.audit.txt','RatSqrtGraph.audit.txt','Replay.audit.txt','build.py','package-lower.py']:shutil.copy2(n,out/n)
deps=r['bridgeDependencies']
# This lower bound no longer imports signed cross order support.
deps=[dep for dep in deps if not dep['path'].endswith('NNRatSignedCrossSupport.lean')]
deps.append(dict(path='survey/nnrat-complete-v10/RatSqrtGraph.lean',sha256=sha('RatSqrtGraph.lean'),axioms=[]))
for dep in deps: assert sha(Path('exact-source')/dep['path'])==dep['sha256']
assert Path('Replay.audit.txt').read_text()==json.load(open('evidence.json'))['standalone']
source,actual=json.loads(Path('FreshSqrtBounds.audit.txt').read_text())
assert source=='Nat.ratSqrt_sq_le'
assert actual==['propext','Classical.choice','Quot.sound']
thm='Peanlib.RatSqrtBounds.sq_le'
assert f"'{thm}' does not depend on any axioms" in Path('SqrtBounds.audit.txt').read_text()
ty='∀ (x : Nat) {p : Nat}, 0 < p → Peanlib.RatCoreBridge.rle (Peanlib.RatSqrtBounds.square Replay.arithmetic.1 (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rnat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (Peanlib.RatCoreBridge.rnat p))) (Peanlib.RatCoreBridge.rnat x)'
br=cohort+'/SqrtBounds.lean';fresh=cohort+'/FreshSqrtBounds.lean';report=cohort+'/FreshSqrtBounds.audit.txt'
r.update(source=source,mathlibTypeAxioms=actual,normalizedType=ty,bridge=thm,bridgeFile=br,bridgeSHA256=sha(out/'SqrtBounds.lean'),bridgeDependencies=deps,encodingRoute='signed-rational-square-root-coordinate-graph')
r['paCertificate']['exact_import'].update(theorem=thm,comparison_path=br,comparison_sha256=r['bridgeSHA256'],fresh_import_path=fresh,fresh_import_sha256=sha(out/'FreshSqrtBounds.lean'),fresh_import_report_path=report,fresh_import_report_sha256=sha(out/'FreshSqrtBounds.audit.txt'),source_type_axioms=actual,normalized_type=ty)
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[r]),indent=2)+'\n')
(out/'README.md').write_text('''# Rational square root lower square bound

The exact concrete Mathlib theorem `Nat.ratSqrt_sq_le` is represented by a transparent rational square constructor whose coordinates match actual Rat.pow at exponent 2. The positive precision is preserved. The independently stock-checked square root graph (existing RatSqrtGraph) gives the integer bound; normalization-scale witnesses transport it across fraction gcd reduction; the actual published PA strict-scaling and rational product certificate discharges ordering and reduced square obligations. No added mathematical premises, no source theorem proof. Fresh standalone stock Lean 4.33.1, pinned Mathlib source 0df444a360eaa60ab8c11dca51a86af692955474, raw dependencies [propext, Classical.choice, Quot.sound], zero-axiom normalized saved result with exact typed-let Kernel assignment + opaque-inclusive proof closure exclusion.

Reproduction: copy referenced existing receipt Replay.lean, Arithmetic.lean and bridgeDependencies files into a fresh isolated directory, then this cohort's SqrtBounds.lean, FreshSqrtBounds.lean and build.py. Set official stock Lean and pinned Mathlib LEAN_PATH, including the actual source-built Mathlib.Data.Rat.NatSqrt.Defs module. Run `python build.py "$PWD" "$LEAN_PATH" FreshSqrtBounds`. Compare independent Replay.audit.txt to original standalone evidence.
''')
ps=sorted(p for p in root.rglob('*') if p.is_file())
(root/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(root)}\n' for p in ps))
with zipfile.ZipFile('peanlib-rat-natsqrt-lower.zip','w',zipfile.ZIP_DEFLATED) as z:
 for p in sorted(root.rglob('*')):
  if p.is_file():z.write(p,p.relative_to(root))
print('manifest',sha(root/'SHA256SUMS'),'archive',sha('peanlib-rat-natsqrt-lower.zip'))
