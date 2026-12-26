from pathlib import Path
import json,hashlib,shutil
base=Path('.work/nat-carmichael-two143');src=base/'composed';root=base/'release';rel='survey/carmichael-two-prime-power-semantic';out=root/rel;out.mkdir(parents=True,exist_ok=True)
old='survey/carmichael-dvd-totient-semantic'
sha=lambda s:hashlib.sha256(s).hexdigest()
txtsha=lambda p:sha(p.read_text(encoding='utf8').encode())
rawsha=lambda p:sha(p.read_bytes())
def jwrite(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def copy(p,dest=out):dest.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest/p.name)
for f in ['task.json','proof.json','Replay.lean','evidence.json']:copy(base/'complete'/f)
for sub in ['order-core','project']:
 for f in ['task.json','proof.json','Replay.lean','evidence.json']:copy(base/sub/f,out/'components'/sub)
for f in ['CarmTwoOrder.lean','CarmTwoOrder.log','CarmTwoProject.lean','CarmTwoProject.log','CarmTwoComplete.lean','CarmTwoComplete.log','CarmTwoFormal.lean','CarmTwoFormal.log','CarmTwoSemantic.lean','CarmTwoSemantic.log','FreshSemantic.lean','FreshSemantic.log','RawTypeAudit.lean','RawTypeAudit.log','full-target.json']:copy(src/f)
for f in ['order.mjs','core.mjs','large.mjs','complete.mjs','project.mjs','compose.py','package.py']:copy(base/f)
def location(p):return root/p if (root/p).exists() else Path(p)
def rec(canonical,linked,deps,discharged):
 p=location(canonical);r=json.loads((p/'evidence.json').read_text(encoding='utf8'));g=json.loads((p/'task.json').read_text(encoding='utf8'))[1]
 return dict(receiptSchema=r['receiptSchema'],checkerRevision=r['peanis'],producerCommand=r['verification']['producerCommand'],evidence_path=canonical+'/evidence.json',task_path=canonical+'/task.json',proof_path=canonical+'/proof.json',replay_path=canonical+'/Replay.lean',task_sha256=r['sha256']['task'],proof_sha256=r['sha256']['proof'],replay_sha256=r['sha256']['replay'],linked_path=linked,linked_sha256=txtsha(location(linked)),sharedPreludeSha256=sha((p/'Replay.lean').read_text(encoding='utf8').split('namespace Replay',1)[0].encode()),zero_axiom_declarations=r['zeroAxiomDeclarations'],dependencyKeys=deps,leadingUniversalsBeforePremises=0,conditionalFormula=g,dischargedFormula=discharged)
idx=json.loads((Path(old)/'component-index.json').read_text(encoding='utf8'));idx['basecarm']=idx.pop('terminal')
r=json.loads((out/'evidence.json').read_text(encoding='utf8'));ft=json.loads((out/'task.json').read_text(encoding='utf8'))[1];target=json.loads((out/'full-target.json').read_text(encoding='utf8'))
ordF=json.loads((out/'components/order-core/task.json').read_text(encoding='utf8'))[1]
projF=json.loads((out/'components/project/task.json').read_text(encoding='utf8'))[1]
assert ft==['imp',ordF,['imp',projF[2],target]] and projF[1]==idx['basecarm']['dischargedFormula']
idx['ordercore']=rec(rel+'/components/order-core',rel+'/CarmTwoOrder.lean',[],ordF)
idx['leastproject']=rec(rel+'/components/project',rel+'/CarmTwoProject.lean',['basecarm'],projF[2])
idx['terminal']=rec(rel,rel+'/CarmTwoComplete.lean',['ordercore','leastproject'],target)
jwrite(out/'component-index.json',idx)
c=dict(evidence_path=rel+'/evidence.json',task_path=rel+'/task.json',proof_path=rel+'/proof.json',replay_path=rel+'/Replay.lean',task_sha256=r['sha256']['task'],proof_sha256=r['sha256']['proof'],replay_sha256=r['sha256']['replay'],zero_axiom_declarations=r['zeroAxiomDeclarations'],kernel=True,standalone=True,component_index_path=rel+'/component-index.json',component_index_sha256=txtsha(out/'component-index.json'),composedArithmeticStatement=target,formal_derivation_file=rel+'/CarmTwoFormal.lean',formal_derivation_sha256=txtsha(out/'CarmTwoFormal.lean'),formal_derivation='Peanlib.CarmTwoFormal.fullDerivation',formal_negative_export='Peanlib.CarmTwoFormal.exportedNegative',formal_derivation_report_path=rel+'/CarmTwoFormal.log',formal_derivation_report_sha256=txtsha(out/'CarmTwoFormal.log'),formal_support_files=[dict(path=old+'/CarmichaelFormal.lean',sha256=txtsha(Path(old)/'CarmichaelFormal.lean'))])
(out/'README.md').write_text('''# Carmichael function of two powers: full semantic PA equivalence

The actual original `ArithmeticFunction.carmichael_two_pow_of_ne_two` says for every natural n≠2, lambda(2^n)=2^(n−2), including the truncated boundary exponents 0 and 1. The finite prime power graph, explicit truncated subtraction, and least positive universal period graph are complete first-order PA formulas. Native Carmichael values and the least-period graph are related by full graph totality and uniqueness. Both source directions are checked against the actual pinned source, with its proof absent even through opaque transitively reachable definitions.

New verified PA arithmetic proves by induction that odd bases to exponent 2^(k+1) are congruent to 1 modulo 2^(k+3). It separately proves 5^(2^k)=1+4*2^k*(2q+1) for a natural q, the exact 2-adic valuation and a strict lower period obstruction. Every positive divisor of a power of two is shown to be a power of two. The least positive universal period divides every period by previous actual PA Euclidean reduction; a smaller possible power of two contradicts the exact 5 valuation. The resulting full formula treats exponents 0, 1 and all ≥3 separately, and the subtraction graph is explicit. Exact source type comparison uses native arithmetic graph witnesses, not specialization.

The canonical terminal proof has two premises, both discharged with actual stock-checked formal PA subproofs via Derives.app. The component index includes the complete immutable prior Euler/Carmichael proof chain, the newly verified order core, the precise verified least-period divisibility projection, and the terminal. All PA receipts, closed formal derivation and native coded theorem are zero-axiom stock Lean; native semantic equivalence dependencies are disclosed. This is semantic-only, not exact source coverage.

Reproduce all prior pinned linked modules and the original prior anchor (not the duplicate canonical terminal source as module Replay), then CarmTwoOrder, CarmTwoProject, CarmTwoComplete, CarmTwoFormal. Build prior native clean arithmetic helpers and CarmichaelSemantic, then CarmTwoSemantic and the two fresh original source gates against pinned Mathlib.
''',encoding='utf8')
validation=(out/'RawTypeAudit.log').read_text(encoding='utf8')+(out/'FreshSemantic.log').read_text(encoding='utf8');(out/'validation.log').write_text(validation,encoding='utf8')
deps=['propext','Classical.choice','Quot.sound']
bridgeFiles=[dict(path=rel+'/'+f,sha256=rawsha(out/f)) for f in ['CarmTwoSemantic.lean','CarmTwoFormal.lean','CarmTwoOrder.lean','CarmTwoProject.lean','CarmTwoComplete.lean']]+[dict(path=old+'/'+f,sha256=rawsha(Path(old)/f)) for f in ['CarmichaelSemantic.lean','CarmichaelFormal.lean','CarmEulerLinked.lean','CarmEulerProjectLinked.lean','Replay.lean','GraphHost.lean','FactorView.lean','PowerView.lean','EulerHost.lean']]
m=dict(tier='semantic_equivalence_only',countsTowardExactCoverage=False,source='ArithmeticFunction.carmichael_two_pow_of_ne_two',sourceModule='Mathlib.NumberTheory.ArithmeticFunction.Carmichael',mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',paTaskId=r['id'],paSha256=r['sha256'],paZeroAxiomDeclarations=r['zeroAxiomDeclarations'],paWholeFormula=ft,composedArithmeticStatement=target,formalCompositionEvidencePath=c['formal_derivation_file'],formalCompositionEvidenceSha256=c['formal_derivation_sha256'],formalPA=c['formal_derivation'],componentIndexPath=c['component_index_path'],componentIndexSha256=c['component_index_sha256'],composedCertificate=c,semanticBridgeFiles=bridgeFiles,rawTypeExactKernelChecked=True,freshTypedAssignmentAccepted=True,sourceProofOccursTransitively=False,codedTargetAxioms=[],rawTypeAxioms=deps,semanticEquivalenceAxioms=deps,semanticEquivalence='Peanlib.CarmTwoSemantic.semantic',codedTargetProjection='Peanlib.CarmTwoSemantic.codedTarget',rawToCoded='Peanlib.CarmTwoSemantic.rawToCoded',codedToRaw='Peanlib.CarmTwoSemantic.codedToRaw',validationLogPath='validation.log',validationLogSha256=rawsha(out/'validation.log'),file_sha256={p.name:rawsha(p) for p in out.iterdir() if p.is_file() and p.name!='semantic-evidence.json'})
jwrite(out/'semantic-evidence.json',m)
print(out,rawsha(out/'semantic-evidence.json'))
