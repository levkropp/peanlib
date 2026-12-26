from pathlib import Path
import json,hashlib,copy,shutil,os
root=Path(__file__).resolve().parents[3];base=Path(__file__).resolve().parent
ledger=json.load(open(root/'sources/scope-evidence.json'));known={e['source']:e for e in ledger['entries']}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
prefix=Path(os.environ.get('RAT_PREFIX','survey/rat-valuation-reuse'));out=root/'.work/rat-valuation'/os.environ.get('RAT_RELEASE','release');folder=out/prefix
exclude=set(os.environ.get('RAT_EXCLUDE','').split(','))
folder.mkdir(parents=True,exist_ok=True)
results={}
for file in base.glob('results-*.json'):
 for r in json.load(open(file)):results[r['source']]=r
entries=[]
for source,r in results.items():
 if source in exclude:continue
 assert source not in known
 old=known[r['anchor']];e=copy.deepcopy(old);cert=e['paCertificate'];g=r['group'];di=base/g;dst=folder/'evidence'/g;dst.mkdir(parents=True,exist_ok=True)
 supp='RatValSupport.lean';exact=r['module']+'.lean';fresh=r['fresh']+'.lean';freshLog=fresh+'.log'
 for f in [supp,supp+'.log',exact,exact+'.log',fresh,freshLog]:
  assert (di/f).is_file(),(di,f);shutil.copyfile(di/f,dst/f)
 exactPath=str(prefix/'evidence'/g/exact);freshPath=str(prefix/'evidence'/g/fresh);reportPath=str(prefix/'evidence'/g/freshLog);suppPath=str(prefix/'evidence'/g/supp)
 theorem=r['theorem']; typ=r['typ'];deps=r['deps']
 e.update(source=source,encodingRoute='signed-rational-valuation-magnitude-lift-checked-pa-graph',normalized=True,mathlibTypeAxioms=deps,normalizedType=typ,bridge=theorem,bridgeFile=exactPath,bridgeSHA256=sha(dst/exact),bridgeKernelChecked=True,bridgeAxioms=[])
 depsOld=e.get('bridgeDependencies',[])
 e['bridgeDependencies']=depsOld+[{'path':suppPath,'sha256':sha(dst/supp),'axioms':[]}]
 e['reusedPAAnchor']=r['anchor']
 cert['exact_import']={'theorem':theorem,'comparison_path':exactPath,'comparison_sha256':sha(dst/exact),'fresh_import_path':freshPath,'fresh_import_sha256':sha(dst/fresh),'fresh_import_report_path':reportPath,'fresh_import_report_sha256':sha(dst/freshLog),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'normalized':True,'source_type_axioms':deps,'normalized_type':typ,'fresh_check_kind':'kernel_defeq_typed_let'}
 entries.append(e)
fragment={'schemaVersion':1,'mathlibRevision':ledger['mathlibRevision'],'leanVersion':'4.33.1','entries':entries}
(folder/'ledger.json').write_text(json.dumps(fragment,ensure_ascii=False,indent=2)+'\n')
for f in ('plans.py','alias.py','RatValSupport.lean','package.py'):
 shutil.copyfile(base/f,folder/f)
(folder/'README.md').write_text('''# Exact signed and rational p-adic valuation source reuse
Each distinct original Mathlib declaration has the full source type, not a
specialization of a generic class. The underlying first-order natural PA
valuation graph receipt is already independently stock-verified and is reused
without altering any artifact path or byte. Exact signed magnitude/cross
coordinate transport uses the clean I, R and integer/rational rint
definitions and their axiom-free representation proofs. Existing graph
interpretation Peanlib.Structural.original directly depends on the original
Replay.exportedNegative, and each new theorem directly invokes it.
Each reused Replay.lean and its checked GraphBridge.lean is freshly compiled
once per group, followed by independently checked common support, each exact
theorem and separate fresh original-type typed-let check. The source theorem
is not used as proof; the complete raw source type axiom array is recorded,
and the separately saved normalized theorem has zero axioms. No new
certificate receipts are claimed; each new exact source slot is fresh audited.
For reproducibility, prepare .work/rat-valuation/new-lane inside the matching
Peanlib checkout and copy plans.py, alias.py, RatValSupport.lean, package.py
there. The worker expects sibling official Lean 4.33.1 toolchain and pinned
Mathlib with PadicVal.Basic cached, or adapt paths explicitly. No .olean is
part of this packet. Use existing sources/scope-evidence.json anchors to
copy exact original Replay and GraphBridge source to each private group.
''')
print('fragment exact sources:',len(entries),[e['source'] for e in entries])
