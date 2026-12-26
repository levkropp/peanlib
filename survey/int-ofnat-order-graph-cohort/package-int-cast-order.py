from pathlib import Path
import json,hashlib,shutil
d=Path('int-cast-order');root=Path('release-int-cast-order');root.mkdir(exist_ok=False);cohort='survey/int-ofnat-order-graph-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.load(open(d/'evidence.json'));assert (d/'Replay.audit.txt').read_text()==e['standalone']
for k,n in [('task','task.json'),('proof','proof.json'),('replay','Replay.lean')]:assert sha(d/n)==e['sha256'][k]
floor=next(x for x in json.load(open('rat-latest-ledger.json'))['entries'] if x['source']=='Rat.floor_intCast_div_natCast')
wanted={'GraphSupport.lean','NNRatCoreSupport.lean','NNRatIntegerSupport.lean','NNRatOrderSupport.lean'}
deps=[x for x in floor['bridgeDependencies'] if Path(x['path']).name in wanted];assert {Path(x['path']).name for x in deps}==wanted
for x in deps:assert sha(d/Path(x['path']).name)==x['sha256']
deps.append(dict(path=cohort+'/Arithmetic.lean',sha256=sha(d/'Arithmetic.lean'),axioms=[]))
for n in ['Replay.lean','Replay.audit.txt','task.json','proof.json','evidence.json','Arithmetic.lean','Arithmetic.audit.txt','arithmetic.json','IntCastOrder.lean','IntCastOrder.audit.txt','build.py']:
 shutil.copy2(d/n,out/n)
shutil.copy2('package-int-cast-order.py',out/'package-int-cast-order.py')
shutil.copy2('current-validator/plan-int-cast-order.mjs',out/'plan-int-cast-order.mjs')
shutil.copy2('current-validator/.work/int-cast-order-producer.log',out/'producer.log')
rows=[]
for source,proof,fresh in [('Int.ofNat_le_ofNat_of_le','cast_le_of_le','FreshCastLeOfLe'),('Int.le_of_ofNat_le_ofNat','le_of_cast_le','FreshLeOfCastLe'),('Int.ofNat_lt_ofNat_of_lt','cast_lt_of_lt','FreshCastLtOfLt'),('Int.lt_of_ofNat_lt_ofNat','lt_of_cast_lt','FreshLtOfCastLt'),('CovBy.intCast','cast_covBy','FreshCovByCast')]:
 thm='Peanlib.IntCastOrder.'+proof;checked=thm+'_checked'
 assert (d/(fresh+'.audit.txt')).read_text()==f"'{thm}' does not depend on any axioms\n'{checked}' does not depend on any axioms\n"
 assert f"'{thm}' does not depend on any axioms" in (d/'IntCastOrder.audit.txt').read_text()
 for n in [fresh+'.lean',fresh+'.audit.txt']:shutil.copy2(d/n,out/n)
 br=cohort+'/IntCastOrder.lean';fr=cohort+'/'+fresh+'.lean'
 x=dict(theorem=thm,comparison_path=br,comparison_sha256=sha(out/'IntCastOrder.lean'),fresh_import_path=fr,fresh_import_sha256=sha(out/(fresh+'.lean')),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=False,source_type_axioms=[],fresh_check_kind='raw_source_declaration')
 cert=dict(evidence_path=cohort+'/evidence.json',task_path=cohort+'/task.json',proof_path=cohort+'/proof.json',replay_path=cohort+'/Replay.lean',task_sha256=e['sha256']['task'],proof_sha256=e['sha256']['proof'],replay_sha256=e['sha256']['replay'],zero_axiom_declarations=e['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=x)
 rows.append(dict(source=source,sourceKind='theorem',normalized=False,mathlibTypeAxioms=[],encodingRoute='signed-integer-ofnat-order-coordinate-graph',arithmeticStatement=json.dumps(json.load(open(d/'task.json'))[1],separators=(',',':')),bridge=thm,bridgeFile=br,bridgeSHA256=sha(out/'IntCastOrder.lean'),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps,paCertificate=cert))
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=rows),indent=2)+'\n')
(out/'README.md').write_text('''# Signed integer order embedding directional paths and covering relation

Five exact concrete raw declarations: Int.ofNat_le_ofNat_of_le, Int.le_of_ofNat_le_ofNat, Int.ofNat_lt_ofNat_of_lt, Int.lt_of_ofNat_lt_ofNat and CovBy.intCast. New genuine PA conjunction proves four implications converting natural ≤/< order to and from zero-padded signed coordinate comparisons. The official stock Peanis checker independently validates the proof and standalone Lean Replay all six declarations, followed by axiom-free arithmetic interpretation. Existing signed coordinate bridge recovers the exact concrete Int order arrows. Covering relation proof uses both actual strict order directions: cast any intermediate nonnegative integer to a natural witness; a negative integer cannot lie above a natural lower bound. Complete original source types retained, no extra mathematical premises, independently inserted raw source declarations all zero-axiom. Exact source theorem excluded transitively including opaque definitions, genuine PA arithmetic proof dependency.

Reproduction: plan-int-cast-order.mjs runs in an isolated copy of public Peanlib root with official pinned stock Peanis and Lean 4.33.1 (fresh .work destination must not preexist). New task/proof/receipt/Replay/Arithmetic sources included. For host/fresh stock checks copy exact listed published legacy support sources into a fresh independent directory plus this cohort's source files and build.py; use official stock Lean 4.33.1 and pinned Mathlib LEAN_PATH; build IntCastOrder and independently run each Fresh*.lean, matching zero-axiom reports. Empty LEAN_PATH standalone Replay is separately checked.
''')
