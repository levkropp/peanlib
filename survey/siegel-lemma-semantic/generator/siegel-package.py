from pathlib import Path
import hashlib,json,shutil
root=Path('.work/siegel-semantic-release')
base=Path('survey/siegel-lemma-semantic')
orig=Path('.work/siegel-compose')
host=Path('.work/siegel-native')
sourcegen=Path(__file__).parent
root.mkdir(exist_ok=True)
if (root/'semantic-fragment.json').exists():raise RuntimeError('Immutable package already exists')
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def cp(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
def dump(p,j):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
def lf(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(src.read_text(encoding='utf-8-sig'),encoding='utf8',newline='\n')
comp=root/base/'composed';comp.mkdir(parents=True,exist_ok=True)
index=json.loads((orig/'component-index.json').read_bytes())
for k,v in index.items():
 for fn in ('task.json','proof.json','Replay.lean','evidence.json'):
  cp(orig/k/fn,comp/k/fn)
 if v['linked_path']!=v['replay_path']:
  n=Path(v['linked_path']).name;cp(orig/n,comp/n);assert h(comp/n)==v['linked_sha256'];lf(orig/n.replace('.lean','.log'),comp/n.replace('.lean','.log'))
cp(orig/'component-index.json',comp/'component-index.json')
cp(orig/'SiegelFormal.lean',comp/'SiegelFormal.lean');lf(orig/'SiegelFormal.log',comp/'SiegelFormal.log')
lf(host/'Replay.log',comp/'append'/'Replay.log')
prelude=None
if (orig/'composition-prelude.json').exists():
 cp(orig/'composition-prelude.json',comp/'composition-prelude.json');prelude=json.loads((comp/'composition-prelude.json').read_bytes())
 for fn in ['LegacyBlockPinned.lean.txt','LegacyBlockSupport.lean']:
  cp(orig/fn,comp/fn)
 lf(orig/'LegacyBlockSupport.log',comp/'LegacyBlockSupport.log')
 assert h(comp/'LegacyBlockSupport.log')==prelude['legacyBlock']['audit_report_sha256']
# Native source bridge files are shared between both full original statements.
hostfiles=[]
for fn in ['SiegelNative.lean','SiegelGraph.lean','SiegelEquiv.lean','SiegelAlias.lean','SiegelSemantic.lean']:
 dst=root/base/'host'/fn;cp(host/fn,dst);hostfiles.append({'path':str(base/'host'/fn).replace('\\','/'),'sha256':h(dst)})
for fn in ['SiegelSemantic.log','RawTypeAudit.log','FreshSemantic.log']:
 lf(host/fn,root/base/'host'/fn)
# Source generators: preserve the stable V2 exact input recipe, with portable
# local tool imports; no unrelated compiled objects, plans or stale scratch.
for fn in ['siegel-radix-helpers.mjs','siegel-row-helpers.mjs','siegel-root-helpers.mjs','siegel-collision-helpers-v2.mjs','siegel-split-stage-v2.mjs','siegel-split-verify.mjs','siegel-split-verify-legacy.mjs','siegel-full-plan.mjs','siegel-split-render.py','siegel-compile-links.ps1','siegel-check-stock.ps1','siegel-package.py']:
 dst=root/base/'generator'/fn;dst.parent.mkdir(parents=True,exist_ok=True)
 text=(sourcegen/fn).read_text(encoding='utf-8-sig').replace('../../../tools/','../../../tools/')
 # The reproduction script creates a distinct scratch dir; use its byte-identical
 # V2 inputs for verification after running it, preserving all receipt provenance.
 if fn in ('siegel-split-verify.mjs','siegel-split-verify-legacy.mjs'):text=text.replace(".work/siegel-split-inputs-v2",".work/siegel-split-reproduce-v2")
 dst.write_text(text,encoding='utf8',newline='\n')
split=json.loads(Path('.work/siegel-split-inputs-v2/manifest.json').read_bytes())
compact={'external':split['external'],'components':{k:{f:v[f] for f in ('name','cuts','taskSHA256','proofSHA256')} for k,v in split['components'].items() if k in index}}
dump(root/base/'generator'/'split-manifest.json',compact)
# Each semantic source record has the same terminal conditional receipt and
# the exact unconditional formal object-logic derivation and target.
term=comp/'terminal';ev=json.loads((term/'evidence.json').read_bytes());task=json.loads((term/'task.json').read_bytes());t=index['terminal']
formal=comp/'SiegelFormal.lean';formal_log=comp/'SiegelFormal.log';formal_path=str(base/'composed'/'SiegelFormal.lean').replace('\\','/');log_path=str(base/'composed'/'SiegelFormal.log').replace('\\','/');idx_path=str(base/'composed'/'component-index.json').replace('\\','/')
assert t['dischargedFormula']==json.loads(Path('.work/siegel-full-plan/plan.json').read_bytes())[1]
certificate={**{k:t[k] for k in ['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations']},'kernel':True,'standalone':True,'component_index_path':idx_path,'component_index_sha256':h(comp/'component-index.json'),'composedArithmeticStatement':t['dischargedFormula'],'formal_derivation_file':formal_path,'formal_derivation_sha256':h(formal),'formal_derivation':'SiegelFormal.fullDerivation','formal_negative_export':'SiegelFormal.exportedNegative','formal_derivation_report_path':log_path,'formal_derivation_report_sha256':h(formal_log),'formal_support_files':[]}
if prelude is not None:certificate['compositionPrelude']=prelude
names=[('Int.Matrix.exists_ne_zero_int_vec_norm_le',term,'fullEquivalence','rawToCoded','codedToRaw'),("Int.Matrix.exists_ne_zero_int_vec_norm_le'",root/base/'nonzero','primeEquivalence','rawPrimeToCoded','codedToRawPrime')]
fragments=[]
for name,d,eq,forward,reverse in names:
 d.mkdir(parents=True,exist_ok=True)
 if d!=term:
  for fn in ['task.json','proof.json','Replay.lean','evidence.json']:cp(term/fn,d/fn)
 for fn in ['RawTypeAudit.lean','FreshSemantic.lean']:cp(host/fn,d/fn)
 log=(host/'RawTypeAudit.log').read_text(encoding='utf-8-sig')+(host/'FreshSemantic.log').read_text(encoding='utf-8-sig')
 (d/'validation.log').write_text(log,encoding='utf8',newline='\n')
 (d/'README.md').write_text(f'''# {name}\n\nSemantic-equivalence entry only; does not count toward exact source-port coverage. The complete first-order PA theorem quantifies *all* positive row counts m, all column counts n>m, and every positive common integer entry bound H, every pair of beta codes describing the signed integer matrix. Signed coordinates are represented as natural positive and negative parts whose sum is at most H and whose product is zero.\n\nThe PA derivation constructs B with B^(n−m) ≤ (nH)^m < (B+1)^(n−m), encodes every bounded vector at radix B+1, computes nonnegative shifted signed row sums by finite traces, encodes the outputs, and proves their codomain cardinality strictly smaller than the domain. The certified finite pigeonhole argument yields two vectors with an explicit differing digit and every row sum identical. Their signed coordinate difference is a nonzero kernel vector of the original matrix, with all absolute coordinates at most B. The final PA formula is the unconditional `SiegelFormal.fullTarget`, not the terminal conditional receipt in isolation. The complete derivation is composed by checked PA `Derives.app` over exactly matching antecedents and checked to be the independently rendered target.\n\nThe separately stock-checked host bridge handles arbitrary original finite carriers and both universes (using finite equivalences and ULift), every actual original matrix, supremum norms, exact real rational-exponent inequality versus integer power comparison, and reverse representation by positive and negative vector coordinates. The nonzero-matrix variant uses an independently proved integer norm≥1 and explicitly accounts for zero matrices in the reverse direction. The host equivalence uses only the disclosed Lean axioms propext, Classical.choice and Quot.sound; the actual negative PA target and complete formal derivation have no axioms. The original source proofs are absent transitively, including opaque values and types. Both equivalence directions are independent of the closed PA target proof.\n\nNo claim is made that the real-number or arbitrary carrier host types are themselves literal PA syntax, nor that this is new mathematical research.\n''',encoding='utf8',newline='\n')
 fields=['task.json','proof.json','Replay.lean','evidence.json','README.md','FreshSemantic.lean','RawTypeAudit.lean','validation.log']
 dep=['propext','Classical.choice','Quot.sound'];prefix='Peanlib.SiegelSemantic.'
 rec={'tier':'semantic_equivalence_only','countsTowardExactCoverage':False,'source':name,'sourceModule':'Mathlib.NumberTheory.SiegelsLemma','mathlibRevision':'0df444a360eaa60ab8c11dca51a86af692955474','leanVersion':'4.33.1','paTaskId':ev['id'],'paSha256':ev['sha256'],'paZeroAxiomDeclarations':ev['zeroAxiomDeclarations'],'paWholeFormula':task[1],'composedArithmeticStatement':t['dischargedFormula'],'formalCompositionEvidencePath':formal_path,'formalCompositionEvidenceSha256':h(formal),'formalPA':'SiegelFormal.fullDerivation','formalNegativeExport':'SiegelFormal.exportedNegative','formalCompositionAuditPath':log_path,'formalCompositionAuditSha256':h(formal_log),'formalSupportFiles':[],'componentIndexPath':idx_path,'componentIndexSha256':h(comp/'component-index.json'),'rawTypeExactKernelChecked':True,'freshTypedAssignmentAccepted':True,'sourceProofOccursTransitively':False,'codedTargetAxioms':[],'rawTypeAxioms':dep,'semanticEquivalenceAxioms':dep,'semanticEquivalence':prefix+eq,'codedTargetProjection':prefix+'codedWhole','rawToCoded':prefix+forward,'codedToRaw':prefix+reverse,'validationLogPath':'validation.log','validationLogSha256':h(d/'validation.log'),'file_sha256':{fn:h(d/fn) for fn in fields},'opaqueInclusiveSourceProofTraversal':True,'transitiveTraversalIncludesTypes':True,'completeObjectLanguageGraphProof':True,'codedProofUsedInEquivalence':False,'composedCertificate':certificate,'semanticBridgeFiles':hostfiles}
 dump(d/'semantic-evidence.json',rec);fragments.append({'path':str((d/'semantic-evidence.json').relative_to(root)).replace('\\','/'),'sha256':h(d/'semantic-evidence.json')})
dump(root/'semantic-fragment.json',fragments)
print(root,'records',len(fragments),'fragmentSHA256',h(root/'semantic-fragment.json'))
