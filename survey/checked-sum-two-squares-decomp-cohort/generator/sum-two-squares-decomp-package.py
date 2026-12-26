from pathlib import Path
import json,hashlib,shutil,re,subprocess
b=Path('.work');src=b/'sum-two-squares-decomp-exact';pa=b/'sum-two-squares-decomp-linked-checked';dest=b/'sum-two-squares-decomp-package';folder='survey/checked-sum-two-squares-decomp-cohort/evidence';d=dest/folder;d.mkdir(parents=True,exist_ok=True)
roots=[dest,b/'sum-two-squares-coprime-package',b/'sum-two-squares-grid-package',b/'sum-two-squares-squarefree-package',b/'quadratic-split-package'];path=lambda n:folder+'/'+n;locate=lambda n:next(p/n for p in roots if (p/n).is_file());read=lambda n:json.loads(locate(n).read_text());sha=lambda n:hashlib.sha256(locate(n).read_bytes()).hexdigest()
mods=['SumTwoSquaresGridLinked','SumTwoSquaresDecompLinked','SumTwoSquaresDecompFormal','SumTwoSquaresDecompExact','Fresh']
for m in mods:
 for suf in ['.lean','.audit.txt']:shutil.copy2(src/(m+suf),d/(m+suf))
shutil.copy2(src/'SumTwoSquaresDecompFormal-full-target.json',d/'full-target.json')
for n in ['task.json','proof.json','Replay.lean','evidence.json']:shutil.copy2(pa/n,d/n)
cop='survey/checked-sum-two-squares-coprime-cohort/evidence';grid='survey/checked-sum-two-squares-grid-cohort/evidence';anchor=locate(cop+'/Replay.lean').read_text().split('namespace Replay',1)[0];prelude=hashlib.sha256(anchor.encode()).hexdigest();idx={}
for key,canonical,module,deps in [('coprime',cop,None,[]),('grid',grid,'SumTwoSquaresGridLinked',[]),('terminal',folder,'SumTwoSquaresDecompLinked',['coprime','grid'])]:
 links=path(module+'.lean') if module else canonical+'/Replay.lean';r=read(canonical+'/evidence.json');goal=read(canonical+'/task.json')[1];full=goal
 for dep in deps: assert full[0]=='imp' and full[1]==idx[dep]['dischargedFormula'];full=full[2]
 prefix,body=locate(canonical+'/Replay.lean').read_text().split('namespace Replay',1);assert prefix==anchor
 if module:
  assert locate(links).read_text()=='import Replay\n\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body)
  assert all(f"'{module}.{x}' does not depend on any axioms" in (d/(module+'.audit.txt')).read_text() for x in ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 idx[key]=dict(receiptSchema=r['receiptSchema'],checkerRevision=r['peanis'],producerCommand=r['verification']['producerCommand'],evidence_path=canonical+'/evidence.json',task_path=canonical+'/task.json',proof_path=canonical+'/proof.json',replay_path=canonical+'/Replay.lean',task_sha256=sha(canonical+'/task.json'),proof_sha256=sha(canonical+'/proof.json'),replay_sha256=sha(canonical+'/Replay.lean'),linked_path=links,linked_sha256=sha(links),sharedPreludeSha256=prelude,zero_axiom_declarations=r['zeroAxiomDeclarations'],dependencyKeys=deps,leadingUniversalsBeforePremises=0,conditionalFormula=goal,dischargedFormula=full,originalFullTargetFormula=full)
assert idx['terminal']['dischargedFormula']==read(path('full-target.json'))
(d/'component-index.json').write_text(json.dumps(idx,indent=2)+'\n')
idxpath=path('component-index.json');r=read(path('evidence.json'));row=idx['terminal'];source='Nat.eq_sq_add_sq_iff_eq_sq_mul';thm='Peanlib.SumTwoSquaresDecompExact.exact';cmp=path('SumTwoSquaresDecompExact.lean');fresh=path('Fresh.lean');formal=path('SumTwoSquaresDecompFormal.lean');formalReport=path('SumTwoSquaresDecompFormal.audit.txt');formalName='Peanlib.SumTwoSquaresDecompFormal.fullDerivation';raw=['propext','Quot.sound']
assert f"'{formalName}' does not depend on any axioms" in locate(formalReport).read_text();assert "'Peanlib.SumTwoSquaresDecompFormal.fullTargetExact' does not depend on any axioms" in locate(formalReport).read_text()
assert 'normalized exact zero-axiom: '+source+'; raw source type dependencies: [propext,\n Quot.sound]; opaque-inclusive source absent; PA export reached; visited 798' in (d/'Fresh.audit.txt').read_text()
assert "'"+thm+"' does not depend on any axioms" in (d/'SumTwoSquaresDecompExact.audit.txt').read_text()
sig=re.search(r'^theorem exact (.+?) := by$',locate(cmp).read_text(),re.M|re.S).group(1);depth=0
for i,ch in enumerate(sig):
 if ch in '({[':depth+=1
 elif ch in ')}]':depth-=1
 elif ch==':' and depth==0:break
norm='∀ '+sig[:i].strip()+', '+sig[i+1:].strip()
exact=dict(theorem=thm,comparison_path=cmp,comparison_sha256=sha(cmp),fresh_import_path=fresh,fresh_import_sha256=sha(fresh),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=True,fresh_check_kind='kernel_defeq_typed_let',source_type_axioms=raw,normalized_type=norm)
cert=dict(evidence_path=row['evidence_path'],task_path=row['task_path'],proof_path=row['proof_path'],replay_path=row['replay_path'],task_sha256=row['task_sha256'],proof_sha256=row['proof_sha256'],replay_sha256=row['replay_sha256'],zero_axiom_declarations=r['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=exact,component_index_path=idxpath,component_index_sha256=sha(idxpath),composedArithmeticStatement=json.dumps(row['dischargedFormula'],separators=(',',':')),formal_derivation_file=formal,formal_derivation_sha256=sha(formal),formal_derivation=formalName,formal_negative_export='Peanlib.SumTwoSquaresDecompFormal.exportedNegative',formal_derivation_report_path=formalReport,formal_derivation_report_sha256=sha(formalReport),formal_support_files=[])
pri=json.loads((roots[1]/'scope-evidence-fragment.json').read_text())['entries'][0]['bridgeDependencies']
for a in pri:assert sha(a['path'])==a['sha256']
deps=pri+[dict(path=path(m+'.lean'),sha256=sha(path(m+'.lean')),axioms=[]) for m in mods[:3]]
e=dict(source=source,sourceKind='theorem',normalized=True,mathlibTypeAxioms=raw,normalizedType=norm,encodingRoute='checked-stock-v3-composed-full-two-squares-decomposition-iff',arithmeticStatement=json.dumps(row['conditionalFormula'],separators=(',',':')),bridge=thm,bridgeFile=cmp,bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps,paCertificate=cert)
repo=Path('../peanlib-public');pub=json.loads(subprocess.check_output(['git','-C',str(repo),'show','origin/main:sources/scope-evidence.json']));assert source not in {e['source'] for e in pub['entries']}
(dest/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=[e]),indent=2)+'\n')
(d/'candidate-standalone.log').write_text(r['standalone']);gen=d.parent/'generator';gen.mkdir(exist_ok=True)
for n in ['sum-two-squares-decomp-linked-v3.mjs','sum-two-squares-decomp-render.py','sum-two-squares-decomp-package.py','validate-sum-two-squares-prime.mjs']:shutil.copy2(b/n,gen/n)
(d.parent/'README.md').write_text('''# Full natural sum-of-two-squares scaled modulus equivalence\n\nActual PA theorem both directions for every natural n: n=x²+y² iff there are a,b with n=a²*b and b admits a square root of negative one. Actual prior direct coprime gcd decomposition and arbitrary-modulus pigeonhole grid proofs are exact PA antecedents; new terminal implication checked V3 14.505s, independent three-receipt genuine full PA Derives by two formal modus ponens, independently rendered target exact rfl, all formal declarations zero axioms. Full native source transport extracts genuine bounded witnesses incl n=0 by constructive search, clean root type with raw modulus 0/1 branch and explicit Nat.pow. Fresh pinned actual original raw type kernel-defeq typed-let, raw [propext,Quot.sound], saved zero, original source absent transitively and all three exact PA proofs reached (798). Component index names prior direct coprime canonical Replay as formal anchor, existing grid as separate linked source, terminal current conditional. All canonical bytes unchanged. Prior root view source and graph support used only for exact source representation.\n''')
print('packaged',source,'components',len(idx))
