from pathlib import Path
import json,hashlib,shutil
base=Path('.work/nat-carmichael-two143');src=base/'small-totient-native';root=base/'release';rel='survey/carmichael-small-two-power-totient-semantic';out=root/rel;out.mkdir(parents=True,exist_ok=True)
sha=lambda s:hashlib.sha256(s).hexdigest()
rawsha=lambda p:sha(p.read_bytes())
def jwrite(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def copy(p):shutil.copyfile(p,out/p.name)
for f in ['task.json','proof.json','Replay.lean','evidence.json']:copy(base/'small-totient'/f)
for f in ['CarmSmallTotient.lean','CarmSmallTotient.log','Replay.log','GraphHost.lean','FactorView.lean','PowerView.lean','EulerHost.lean','FreshSemantic.lean','FreshSemantic.log','RawTypeAudit.lean','RawTypeAudit.log']:copy(src/f)
for f in ['small.mjs','small-totient.mjs','package-small-totient.py']:copy(base/f)
r=json.loads((out/'evidence.json').read_text(encoding='utf8'));ft=json.loads((out/'task.json').read_text(encoding='utf8'))[1]
(out/'README.md').write_text('''# Carmichael function at two powers with exponent at most two

Full original theorem `ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient`: for every natural n≤2, lambda(2^n)=phi(2^n), including n=0. The actual arithmetic content is proved standalone in first-order PA using the finite power graph and the least positive universal period graph. Modulo one every balanced residue is equal. Modulo two each coprime base is odd. Modulo four every odd square is congruent to one, directly witnessed by multiplication; the possible period one is ruled out by the coprime base 3, since 3 is not congruent to 1 modulo four. The exact lambda and totient values are 1,1,2, with separate finite coprime-counting proofs of all three values and explicit power output. The independent PA receipt also includes beta append witness law needed for native graph totality.

Use standalone stock Lean Replay, then the clean arithmetic helpers and native CarmSmallTotient under the pinned Mathlib. Both actual raw source directions are independently checked; the original proof is absent transitively including opaque constants. Native semantics uses the disclosed three host axioms, the PA coded target requires none. The coded target uses actual checked Replay.exportedNegative and Replay.verified. This is semantic equivalence only and counts zero exact Mathlib source slots.
''',encoding='utf8')
validation=(out/'RawTypeAudit.log').read_text(encoding='utf8')+(out/'FreshSemantic.log').read_text(encoding='utf8');(out/'validation.log').write_text(validation,encoding='utf8')
deps=['propext','Classical.choice','Quot.sound']
bridgeFiles=[dict(path=rel+'/'+f,sha256=rawsha(out/f)) for f in ['CarmSmallTotient.lean','Replay.lean','GraphHost.lean','FactorView.lean','PowerView.lean','EulerHost.lean']]
m=dict(tier='semantic_equivalence_only',countsTowardExactCoverage=False,source='ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient',sourceModule='Mathlib.NumberTheory.ArithmeticFunction.Carmichael',mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',paTaskId=r['id'],paSha256=r['sha256'],paZeroAxiomDeclarations=r['zeroAxiomDeclarations'],paWholeFormula=ft,semanticBridgeFiles=bridgeFiles,rawTypeExactKernelChecked=True,freshTypedAssignmentAccepted=True,sourceProofOccursTransitively=False,codedTargetAxioms=[],rawTypeAxioms=deps,semanticEquivalenceAxioms=deps,semanticEquivalence='Peanlib.CarmSmallTotient.semantic',codedTargetProjection='Peanlib.CarmSmallTotient.codedTarget',rawToCoded='Peanlib.CarmSmallTotient.rawToCoded',codedToRaw='Peanlib.CarmSmallTotient.codedToRaw',validationLogPath='validation.log',validationLogSha256=rawsha(out/'validation.log'),file_sha256={p.name:rawsha(p) for p in out.iterdir() if p.is_file() and p.name!='semantic-evidence.json'})
jwrite(out/'semantic-evidence.json',m)
print(out,rawsha(out/'semantic-evidence.json'))
