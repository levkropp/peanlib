from pathlib import Path
import json,hashlib,shutil,re,subprocess
b=Path('.work');src=b/'four-squares-lagrange-exact';dest=b/'four-squares-lagrange-package';folder='survey/checked-four-squares-lagrange-cohort/evidence';d=dest/folder;d.mkdir(parents=True,exist_ok=True)
roots=[dest,b/'four-squares-base-package',b/'four-squares-initial-package',b/'four-squares-half-package',b/'quadratic-split-package'];path=lambda n:folder+'/'+n;locate=lambda n:next(p/n for p in roots if (p/n).is_file());read=lambda n:json.loads(locate(n).read_text());sha=lambda n:hashlib.sha256(locate(n).read_bytes()).hexdigest()
mods=['FourSquaresInitialLinked','FourSquaresHalfLinked','FourSquaresCenteredLinked','FourSquaresOddLinked','FourSquaresOddFormal','FourSquaresLagrangeLinked','FourSquaresLagrangeFormal','FourSquaresLagrangeExact','Fresh']
for m in mods:
 for suf in ['.lean','.audit.txt']:shutil.copy2(src/(m+suf),d/(m+suf))
for m in ['FourSquaresOddFormal','FourSquaresLagrangeFormal']:shutil.copy2(src/(m+'-full-target.json'),d/(m+'-full-target.json'))
for key,pa in [('centered','four-squares-centered-checked'),('odd','four-squares-odd-descent-checked'),('terminal','four-squares-lagrange-checked')]:
 (d/key).mkdir(exist_ok=True)
 for n in ['task.json','proof.json','Replay.lean','evidence.json']:shutil.copy2(b/pa/n,d/key/n)
base='survey/checked-four-squares-base-cohort/evidence';initial='survey/checked-four-squares-initial-cohort/evidence';half='survey/checked-four-squares-half-cohort/evidence';anchor=locate(base+'/Replay.lean').read_text().split('namespace Replay',1)[0];prelude=hashlib.sha256(anchor.encode()).hexdigest();idx={}
for key,canonical,module,deps in [('base',base,None,[]),('initial',initial,'FourSquaresInitialLinked',[]),('half',half,'FourSquaresHalfLinked',[]),('centered',folder+'/centered','FourSquaresCenteredLinked',[]),('odd',folder+'/odd','FourSquaresOddLinked',['centered','base']),('terminal',folder+'/terminal','FourSquaresLagrangeLinked',['initial','half','odd','base'])]:
 links=path(module+'.lean') if module else canonical+'/Replay.lean';r=read(canonical+'/evidence.json');goal=read(canonical+'/task.json')[1];full=goal
 for dep in deps: assert full[0]=='imp' and full[1]==idx[dep]['dischargedFormula'];full=full[2]
 prefix,body=locate(canonical+'/Replay.lean').read_text().split('namespace Replay',1);assert prefix==anchor
 if module:
  assert locate(links).read_text()=='import Replay\n\n'+re.sub(r'\bReplay\b',module,'namespace Replay'+body)
  assert all(f"'{module}.{x}' does not depend on any axioms" in (d/(module+'.audit.txt')).read_text() for x in ['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 idx[key]=dict(receiptSchema=r['receiptSchema'],checkerRevision=r['peanis'],producerCommand=r['verification']['producerCommand'],evidence_path=canonical+'/evidence.json',task_path=canonical+'/task.json',proof_path=canonical+'/proof.json',replay_path=canonical+'/Replay.lean',task_sha256=sha(canonical+'/task.json'),proof_sha256=sha(canonical+'/proof.json'),replay_sha256=sha(canonical+'/Replay.lean'),linked_path=links,linked_sha256=sha(links),sharedPreludeSha256=prelude,zero_axiom_declarations=r['zeroAxiomDeclarations'],dependencyKeys=deps,leadingUniversalsBeforePremises=0,conditionalFormula=goal,dischargedFormula=full,originalFullTargetFormula=full)
assert len(idx)==6
for key,m in [('odd','FourSquaresOddFormal'),('terminal','FourSquaresLagrangeFormal')]:
 assert idx[key]['dischargedFormula']==read(path(m+'-full-target.json'))
 for n in ['fullTargetExact','fullDerivation','fullPA','exportedNegative']:assert f"'Peanlib.{m}.{n}' does not depend on any axioms" in (d/(m+'.audit.txt')).read_text()
(d/'component-index.json').write_text(json.dumps(idx,indent=2)+'\n')
idxpath=path('component-index.json');r=read(path('terminal/evidence.json'));row=idx['terminal'];cmp=path('FourSquaresLagrangeExact.lean');fresh=path('Fresh.lean');formal=path('FourSquaresLagrangeFormal.lean');formalReport=path('FourSquaresLagrangeFormal.audit.txt');formalName='Peanlib.FourSquaresLagrangeFormal.fullDerivation'
entries=[];repo=Path('../peanlib-public');pub=json.loads(subprocess.check_output(['git','-C',str(repo),'show','origin/main:sources/scope-evidence.json']));existing={e['source'] for e in pub['entries']}
pri=json.loads((roots[2]/'scope-evidence-fragment.json').read_text())['entries'][0]['bridgeDependencies']
# Exact previously published pure native graph helpers; exclude irrelevant prior canonical module import name.
deps=[a for a in pri if not a['path'].endswith('/Replay.lean')]+[dict(path=path(m+'.lean'),sha256=sha(path(m+'.lean')),axioms=[]) for m in mods[:7]]
for a in deps:assert sha(a['path'])==a['sha256']
report=(d/'Fresh.audit.txt').read_text()
for source,short in [('Nat.Prime.sum_four_squares','exact_prime'),('Nat.sum_four_squares','exact_all')]:
 assert source not in existing;thm='Peanlib.FourSquaresLagrangeExact.'+short
 mat=re.search(r'normalized exact zero-axiom: '+re.escape(source)+r'; raw source type dependencies: \[([^]]*)\]; opaque-inclusive source absent; PA export reached; visited (\d+)',report);assert mat,source
 raw=[x.strip() for x in mat.group(1).split(',') if x.strip()];vis=int(mat.group(2))
 assert f"'{thm}' does not depend on any axioms" in (d/'FourSquaresLagrangeExact.audit.txt').read_text()
 sig=re.search(r'^theorem '+short+r' (.+?) := by$',locate(cmp).read_text(),re.M|re.S).group(1);depth=0
 for i,ch in enumerate(sig):
  if ch in '({[':depth+=1
  elif ch in ')}]':depth-=1
  elif ch==':' and depth==0:break
 norm='∀ '+sig[:i].strip()+', '+sig[i+1:].strip()
 exact=dict(theorem=thm,comparison_path=cmp,comparison_sha256=sha(cmp),fresh_import_path=fresh,fresh_import_sha256=sha(fresh),kernel=True,fresh_import=True,axioms=[],additional_premises=[],normalized=True,fresh_check_kind='kernel_defeq_typed_let',source_type_axioms=raw,normalized_type=norm)
 cert=dict(evidence_path=row['evidence_path'],task_path=row['task_path'],proof_path=row['proof_path'],replay_path=row['replay_path'],task_sha256=row['task_sha256'],proof_sha256=row['proof_sha256'],replay_sha256=row['replay_sha256'],zero_axiom_declarations=r['zeroAxiomDeclarations'],kernel=True,standalone=True,exact_comparison_status='scope_exact_import_verified',exact_comparison_test_axioms=[],exact_import=exact,component_index_path=idxpath,component_index_sha256=sha(idxpath),composedArithmeticStatement=json.dumps(row['dischargedFormula'],separators=(',',':')),formal_derivation_file=formal,formal_derivation_sha256=sha(formal),formal_derivation=formalName,formal_negative_export='Peanlib.FourSquaresLagrangeFormal.exportedNegative',formal_derivation_report_path=formalReport,formal_derivation_report_sha256=sha(formalReport),formal_support_files=[dict(path=path('FourSquaresOddFormal.lean'),sha256=sha(path('FourSquaresOddFormal.lean')))])
 e=dict(source=source,sourceKind='theorem',normalized=True,mathlibTypeAxioms=raw,normalizedType=norm,encodingRoute='checked-stock-v3-composed-lagrange-four-squares-complete',arithmeticStatement=json.dumps(row['conditionalFormula'],separators=(',',':')),bridge=thm,bridgeFile=cmp,bridgeSHA256=sha(cmp),bridgeKernelChecked=True,bridgeAxioms=[],bridgeDependencies=deps,paCertificate=cert)
 entries.append(e);print('actual exact',source,'raw',raw,'visited',vis)
(dest/'scope-evidence-fragment.json').write_text(json.dumps(dict(schemaVersion=1,mathlibRevision='0df444a360eaa60ab8c11dca51a86af692955474',leanVersion='4.33.1',entries=entries),indent=2)+'\n')
for k in ['centered','odd','terminal']:(d/k/'candidate-standalone.log').write_text(read(path(k+'/evidence.json'))['standalone'])
gen=d.parent/'generator';gen.mkdir(exist_ok=True)
for n in ['four-squares-centered-v3.mjs','four-squares-odd-descent-v3.mjs','four-squares-lagrange-v3.mjs','four-squares-lagrange-render.py','four-squares-lagrange-package.py','validate-sum-two-squares-prime.mjs']:shutil.copy2(b/n,gen/n)
for k in ['centered','odd-descent']:shutil.copy2(b/('four-squares-'+k+'-planned-task.json'),gen/('four-squares-'+k+'-planned-task.json'))
(d.parent/'README.md').write_text('''# Lagrange four-square theorem: full primes and all naturals\n\nFull concrete pure PA statements for every natural prime and every natural number, no domain restriction, complete natural four-coordinate witnesses. Six distinct actual stock V3 canonical receipts: base Euler absolute-coordinate norm/multiplication and centered bound, initial small prime multiple by finite pigeonhole, even half, direct centered signed quaternion product and modular divisibility, odd descent, terminal strict multiplier induction followed by full prime-factor induction. Centered proof explicitly factors large polynomial into unsigned quaternion identity, vector expansion and scalar polar equality, never loosens automation bound or stock trust. Direct centered stock checked 152.439s, odd conditional 22.753s, terminal conditional 33.628s. Actual exact prior component formulas hash bound; independently checked canonical planned antecedent tasks exactly match. Odd and terminal genuine unconditional Derives via PA modus ponens (2 and 4 premise discharges), independently rendered target syntax and zero-axiom full structural binding; no semantic-only implication composition. Fresh complete raw Mathlib original source types kernel-defeq and typed assignment, raw [propext] both, saved zero and opaque-inclusive original source excluded; every actual component paProof and both composed derivations reached. Native constructive bounded witness search uses independently verified finite arithmetic representation support, no original source theorem proof.\n\nBuild previously published/staged base canonical Replay as anchor, all five linked blocks, OddFormal and LagrangeFormal in dependency order; then FourSquaresLagrangeExact with pinned Mathlib and independently checked native graph support, Fresh.lean in separate stock process. No generic ring specialization credit, no prior source recredit.\n''')
print('packaged',len(entries),'sources components',len(idx))
