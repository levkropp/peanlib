from pathlib import Path
import json,hashlib,shutil,copy
d=Path.cwd(); root=d/'release-three'; cohort='survey/rat-floor-natsqrt-concrete-cohort'; out=root/cohort
out.mkdir(parents=True,exist_ok=False)
old=Path('exact-source/survey/nnrat-complete-v10')
ref='survey/nnrat-complete-v10/evidence/ratfloor_a762bd4a81626b0f'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
oldentries=json.load(open(old/'entries.json'))
template=next(x for x in oldentries if x['source']=='Rat.floor_intCast_div_natCast')
e=json.load(open('evidence.json'))
assert Path('Replay.audit.txt').read_text()==e['standalone']
rows=[
('Int.mod_nat_eq_sub_mul_floor_rat_div','Peanlib.RatFloorExtra.mod_floor','FloorExtra','∀ {n : Int} {d : Nat}, Int.emod n (Int.ofNat d) = Int.sub n (Int.mul (Int.ofNat d) (Rat.floor (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rint n) (Peanlib.RatCoreBridge.rnat d))))'),
('Nat.coprime_sub_mul_floor_rat_div_of_coprime','Peanlib.RatFloorExtra.coprime_floor','FloorExtra','∀ {n d : Nat}, Nat.Coprime n d → Nat.Coprime (Int.sub (Int.ofNat n) (Int.mul (Int.ofNat d) (Rat.floor (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rnat n) (Peanlib.RatCoreBridge.rnat d))))).natAbs d'),
('Nat.ratSqrt_nonneg','Peanlib.RatSqrtApprox.nonneg','SqrtApprox','∀ (x p : Nat), Peanlib.RatCoreBridge.rle Peanlib.RatCoreBridge.rzero (Peanlib.RatDivisionBridge.rdiv Replay.arithmetic.1 (Peanlib.RatCoreBridge.rnat (Nat.sqrt (Nat.mul x (Nat.pow p 2)))) (Peanlib.RatCoreBridge.rnat p))')]
actual=dict(map(json.loads,Path('FreshFloorSqrt.audit.txt').read_text().splitlines()))
assert set(actual)=={x[0] for x in rows}
baseDeps=copy.deepcopy(template['bridgeDependencies'])
baseDeps.append(dict(path=ref+'/Arithmetic.lean',sha256=sha('Arithmetic.lean'),axioms=[]))
extraDeps=[dict(path='survey/nnrat-complete-v10/'+n+'.lean',sha256=sha(n+'.lean'),axioms=[]) for n in ['NNRatDivisionExtras','NNRatSignedCrossSupport','RatSquareSupport']]
for r in baseDeps+extraDeps:
 assert sha(Path('exact-source')/r['path'])==r['sha256'],r
files=['FloorExtra.lean','FloorExtra.audit.txt','SqrtApprox.lean','SqrtApprox.audit.txt','FreshFloorSqrt.lean','FreshFloorSqrt.audit.txt','build.py','Replay.audit.txt','package.py']
for n in files:shutil.copy2(n,out/n)
[out.joinpath(n).write_text(Path(n).read_text()) for n in ('FloorExtra.lean','SqrtApprox.lean','FreshFloorSqrt.lean')]
# Actual pinned source build overlay (when Mathlib.NatSqrt.Defs missing) produces no changes to shared library.
(out/'README.md').write_text('''# Rational floor remainder and Nat.ratSqrt nonnegativity

Three exact concrete theorem declarations reused the published rational product/floor PA conjunction. New host proofs explicitly derive signed subtraction by coordinate addition, use gcd graph witnesses (no Mathlib source proof, no generic axiomatic gcd identities), and cover precision zero as well as positive precisions. Official stock Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib pinned 0df444a360eaa60ab8c11dca51a86af692955474; all three fresh source types carry [propext, Quot.sound, Classical.choice] but saved normalized proofs are zero-axiom. The same original theorem was excluded from the transitive type+proof closure including opaque values. Independently replayed the genuine previous PA proof (Replay.audit.txt, exact six lines).

Reproduction: copy the original published receipt's Replay.lean, Arithmetic.lean and all 17 support files referred to by bridgeDependencies into a fresh isolated directory, copy NNRatDivisionExtras.lean, NNRatSignedCrossSupport.lean, RatSquareSupport.lean from survey/nnrat-complete-v10, then copy this packet's three Lean files and build.py. Set official stock Lean 4.33.1 on PATH and the pinned Mathlib LEAN_PATH (build Mathlib.Data.Rat.NatSqrt.Defs from exact pinned source if missing); run `python build.py "$PWD" "$LEAN_PATH" FreshFloorSqrt`. All support files and actual original receipt are immutable and referenced by SHA256 in the ledger fragment. build.py compiles Replay in an empty LEAN_PATH; compare Replay.audit.txt to original evidence standalone text. No new axioms or additional premises.
''')
entries=[]
for source,thm,mod,ty in rows:
 assert f"'{thm}' does not depend on any axioms" in Path(mod+'.audit.txt').read_text()
 a=actual[source];assert a==['propext','Quot.sound','Classical.choice']
 br=cohort+'/'+mod+'.lean'; fresh=cohort+'/FreshFloorSqrt.lean'; report=cohort+'/FreshFloorSqrt.audit.txt'
 r=copy.deepcopy(template)
 r.update(source=source,normalizedType=ty,bridge=thm,bridgeFile=br,bridgeSHA256=sha(out/(mod+'.lean')),bridgeDependencies=baseDeps+(extraDeps if mod=='SqrtApprox' else []))
 p=r['paCertificate']; p.update(task_path=ref+'/task.json',proof_path=ref+'/proof.json',replay_path=ref+'/Replay.lean')
 p['exact_import'].update(theorem=thm,comparison_path=br,comparison_sha256=r['bridgeSHA256'],fresh_import_path=fresh,fresh_import_sha256=sha(out/'FreshFloorSqrt.lean'),fresh_import_report_path=report,fresh_import_report_sha256=sha(out/'FreshFloorSqrt.audit.txt'),source_type_axioms=a,normalized_type=ty)
 entries.append(r)
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=entries),indent=2)+'\n')
# Source-only packet, plus log verified prior support audit outputs for actual compile.
for p in d.glob('*.audit.txt'):
 if p.stem not in ['FloorExtra.audit','SqrtApprox.audit','FreshFloorSqrt.audit','Replay.audit'] and p.name not in ['Probe.audit.txt']:
  (out/'support-audits').mkdir(exist_ok=True);shutil.copy2(p,out/'support-audits'/p.name)
ps=sorted(p for p in root.rglob('*') if p.is_file())
(root/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(root)}\n' for p in ps))
print('3 exact new entries; packet',root,len(ps),'files; manifest SHA',sha(root/'SHA256SUMS'))
