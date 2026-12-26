import json,hashlib,shutil
from pathlib import Path
d=Path('gcd-div');root=Path('release-gcd-div');root.mkdir(exist_ok=False);cohort='survey/int-gcd-quotient-graph-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.load(open(d/'evidence.json'));assert (d/'Replay.audit.txt').read_text()==e['standalone']
for k,n in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(d/n)==e['sha256'][k]
wanted={'GraphSupport.lean','NNRatIntegerSupport.lean','NNRatCoreSupport.lean','NNRatOrderSupport.lean','NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean','NNRatProductSupport.lean','RatSignedEncoding.lean','RatIntSemantic.lean','RatIntCongrBridge.lean','RatIntDivGraph.lean'}
floor=next(x for x in json.load(open('rat-latest-ledger.json'))['entries'] if x['source']=='Rat.floor_intCast_div_natCast')
dep=[x for x in floor['bridgeDependencies'] if Path(x['path']).name in wanted]
assert {Path(x['path']).name for x in dep}==wanted
for x in dep:assert sha(d/Path(x['path']).name)==x['sha256']
dep.append(dict(path=cohort+'/Arithmetic.lean',sha256=sha(d/'Arithmetic.lean'),axioms=[]))
for n in ['Replay.lean','Replay.audit.txt','task.json','proof.json','evidence.json','Arithmetic.lean','Arithmetic.audit.txt','arithmetic.json','GcdDivAliases.lean','GcdDivAliases.audit.txt','FreshGcdDiv.lean','FreshGcdDiv.audit.txt','FreshGcdDivGcd.lean','FreshGcdDivGcd.audit.txt','build.py']:shutil.copy2(d/n,out/n)
shutil.copy2('package-gcd-div.py',out/'package-gcd-div.py')
shutil.copy2('current-validator/plan-gcd.mjs',out/'plan-gcd.mjs')
shutil.copy2('current-validator/.work/gcd-scale/producer-second.log',out/'producer.log')
rows=[]
for source,proof,fresh,checked in [('Int.gcd_div','Peanlib.IntGcdDivAliases.gcd_div','FreshGcdDiv','Peanlib.IntGcdDivAliases.gcd_div_checked'),('Int.gcd_div_gcd_div_gcd','Peanlib.IntGcdDivAliases.gcd_div_gcd_div_gcd','FreshGcdDivGcd','Peanlib.IntGcdDivAliases.gcd_div_gcd_div_gcd_checked')]:
 assert (d/(fresh+'.audit.txt')).read_text()==f"'{proof}' does not depend on any axioms\n'{checked}' does not depend on any axioms\n"
 assert f"'{proof}' does not depend on any axioms" in (d/'GcdDivAliases.audit.txt').read_text()
 br=cohort+'/GcdDivAliases.lean';fr=cohort+'/'+fresh+'.lean'
 x=dict(theorem=proof,comparison_path=br,comparison_sha256=sha(out/'GcdDivAliases.lean'),fresh_import_path=fr,fresh_import_sha256=sha(out/(fresh+'.lean')),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,source_type_axioms=[],fresh_check_kind='raw_source_declaration')
 cert=dict(evidence_path=cohort+'/evidence.json',task_path=cohort+'/task.json',proof_path=cohort+'/proof.json',replay_path=cohort+'/Replay.lean',task_sha256=e['sha256']['task'],proof_sha256=e['sha256']['proof'],replay_sha256=e['sha256']['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=x)
 rows.append(dict(source=source,sourceKind='theorem',normalized=False,mathlibTypeAxioms=[],encodingRoute='signed-integer-gcd-quotient-magnitude-graph',arithmeticStatement=json.dumps(json.load(open(d/'task.json'))[1],separators=(',',':')),bridge=proof,bridgeFile=br,bridgeSHA256=sha(out/'GcdDivAliases.lean'),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=dep,paCertificate=cert))
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=rows),indent=2)+'\n')
(out/'README.md').write_text('''# Integer gcd under exact divisor division, including common gcd division

Two exact raw source declarations: Int.gcd_div (allows zero divisor whenever both divisibilities hold) and Int.gcd_div_gcd_div_gcd (exact original positive gcd guard). The new genuine Peanis PA task is the universal natural greatest-common-divisor scaling graph theorem gcd_scale, including factors zero; generated using the existing PA proof library rule, independently verified with pinned official stock Peanis eeb77c7 + Lean 4.33.1 and standalone Replay all six zero-axiom declarations. The actual arithmetic interpretation Replay.arithmetic is used to derive natural gcd scaling; signed exact division magnitude equality and cancellation yield gcd_div, and positive gcd exact division yields gcd_div_gcd_div_gcd. No additional mathematical premises, all proof logic and both original raw source types are zero-axiom. A fresh official stock declaration insertion checks each exact original type, actual raw type dependencies, opaque-inclusive exact source exclusion, and transitive PA arithmetic proof dependency.

Reproduction: new task/proof/Replay/Arithmetic files and actual receipt are included. plan-gcd.mjs can be placed in a separate copy of public Peanlib root with pinned stock Peanis and official Lean; its fresh output under .work must not pre-exist. For host gates, copy all exact referenced bridgeDependencies support modules into fresh separate directory, then this cohort's Replay, Arithmetic, GcdDivAliases, Fresh*.lean and build.py. Set official stock Lean PATH and pinned Mathlib LEAN_PATH, run python build.py with cwd, LEAN_PATH, GcdDivAliases; run each Fresh*.lean independently under LEAN_PATH including that build directory. Independently rerun Replay.lean in empty LEAN_PATH. Actual original raw source proof is not used.
''')
