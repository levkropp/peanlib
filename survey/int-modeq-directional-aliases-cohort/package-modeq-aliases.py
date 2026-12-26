import json,hashlib,shutil,copy
from pathlib import Path
d=Path('modeq-aliases');root=Path('release-modeq-aliases');root.mkdir(exist_ok=False);cohort='survey/int-modeq-directional-aliases-cohort';out=root/cohort;out.mkdir(parents=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.load(open(d/'evidence.json'));assert (d/'Replay.audit.txt').read_text()==e['standalone']
for k,n in [('task','tasks.json'),('proof','proofs.json'),('replay','Replay.lean')]:assert sha(d/n)==e['sha256'][k]
template=next(x for x in json.load(open('rat-latest-ledger.json'))['entries'] if x['source']=='Int.modEq_iff_dvd')
floor=next(x for x in json.load(open('rat-latest-ledger.json'))['entries'] if x['source']=='Rat.floor_intCast_div_natCast')
wanted={'GraphSupport.lean','NNRatIntegerSupport.lean','RatSignedEncoding.lean','RatIntSemantic.lean','RatIntCongrBridge.lean'}
deps=[x for x in floor['bridgeDependencies'] if Path(x['path']).name in wanted]
assert {Path(x['path']).name for x in deps}==wanted
for x in deps:assert sha(d/Path(x['path']).name)==x['sha256']
for n in ('ModEqAliases.lean','ModEqAliases.audit.txt','FreshModEqDvd.lean','FreshModEqDvd.audit.txt','FreshModEqOfDvd.lean','FreshModEqOfDvd.audit.txt','Replay.audit.txt','build.py'):shutil.copy2(d/n,out/n)
shutil.copy2('package-modeq-aliases.py',out/'package-modeq-aliases.py')
rows=[]
for src,proof,fresh,chek in [('Int.ModEq.dvd','Peanlib.IntModEqAliases.dvd','FreshModEqDvd','Peanlib.IntModEqAliases.dvd_checked'),('Int.modEq_of_dvd','Peanlib.IntModEqAliases.of_dvd','FreshModEqOfDvd','Peanlib.IntModEqAliases.of_dvd_checked')]:
 assert (d/(fresh+'.audit.txt')).read_text()==f"'{proof}' does not depend on any axioms\n'{chek}' does not depend on any axioms\n"
 assert f"'{proof}' does not depend on any axioms" in (d/'ModEqAliases.audit.txt').read_text()
 r=copy.deepcopy(template);r.update(source=src,bridge=proof,bridgeFile=cohort+'/ModEqAliases.lean',bridgeSHA256=sha(out/'ModEqAliases.lean'),bridgeDependencies=deps)
 r['paCertificate']['exact_import'].update(theorem=proof,comparison_path=r['bridgeFile'],comparison_sha256=r['bridgeSHA256'],fresh_import_path=cohort+'/'+fresh+'.lean',fresh_import_sha256=sha(out/(fresh+'.lean')))
 rows.append(r)
(root/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=rows),indent=2)+'\n')
(out/'README.md').write_text('''# Signed modular congruence two directional aliases

The exact Mathlib source theorems Int.ModEq.dvd and Int.modEq_of_dvd are the forward and reverse arithmetic implications of the previously verified signed modular equivalence and divisibility PA certificate (modeq_auto_0c884883ada34103). The original public standalone receipt Replay was independently compiled with stock Lean 4.33.1, no third-party compiler. The clean host bridge directly applies the actual exported negative PA statement on signed coordinate pairs and recovers ordinary signed congruence and divisibility with existing axiom-free semantic bridge. No extra premises; both actual raw source types and both saved proofs have zero axioms. Fresh source declaration insertion checks Kernel.isDefEq, exact source reference, full opaque-inclusive transitive exclusion and genuine PA proof dependency. Reproduction: in isolated directory copy primary receipt Replay.lean, listed exact bridgeDependencies source modules, ModEqAliases.lean, two Fresh*.lean files and build.py; use pinned stock Lean and Mathlib LEAN_PATH, run build.py for ModEqAliases then independently lean FreshModEqDvd.lean and FreshModEqOfDvd.lean. Standalone Replay checks all six expected zero-axiom declarations.
''')
