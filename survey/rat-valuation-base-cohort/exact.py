from pathlib import Path
import json,hashlib,copy,os,shutil,subprocess
base=Path(__file__).resolve().parent;root=base.parents[2];lane=base.parent/'new-lane'
helper=(lane/'alias.py').read_text(); start=helper.index('stockbin='); stop=helper.index('ledger=json')
exec(helper[start:stop],globals()); exec(helper[helper.index('def run('):helper.index('results=[]')],globals())
ledger=json.load(open(root/'sources/scope-evidence.json'));template=next(e for e in ledger['entries'] if e['source']=='padicValNat.one')
plans={p['id']:p for p in json.load(open(base/'plans.json'))}
S={
 'rat_zero':('padicValRat.zero','∀ {p : Nat}, R p (rint 0) = 0','by\n  intro p\n  have h := Peanlib.Structural.original p\n  have h0 : V p 0 = 0 := h.1\n  have h1 : V p 1 = 0 := h.2\n  change Int.ofNat (V p 0) - Int.ofNat (V p 1) = 0\n  rw [h0,h1]\n  rfl'),
 'rat_self':('padicValRat.self','∀ {p : Nat}, 1 < p → R p (rnat p) = 1','by\n  intro p hp\n  have h := Peanlib.Structural.original p hp\n  have h0 : V p p = 1 := h.1\n  have h1 : V p 1 = 0 := h.2\n  change Int.ofNat (V p p) - Int.ofNat (V p 1) = 1\n  rw [h0,h1]\n  rfl')}
prefix=Path('survey/rat-valuation-base-cohort');out=base.parent/'release-new'/prefix;out.mkdir(parents=True,exist_ok=True);entries=[]
for id,(source,typ,prooftext) in S.items():
 dir=base/'evidence'/id
 if not (dir/'GraphBridge.log').is_file():continue
 (dir/'RatValSupport.lean').write_text((lane/'RatValSupport.lean').read_text())
 log=run(dir,'RatValSupport.lean','RatValSupport.olean',host=True);assert 'depends on axioms:' not in log,log
 short=clean(source);name='Peanlib.RatValuation.'+short;module='Exact_'+short;fresh='Fresh_'+short
 proof=prooftext
 exec(helper[helper.index('   exact='):helper.index('   try:',helper.index('   exact='))].replace('\n   ','\n').strip(),globals())
 audit(run(dir,module+'.lean',module+'.olean',host=True),[name])
 block=helper[helper.index('    check='):helper.index('    results.append(')];exec('\n'.join(x[4:] if i==0 or x.startswith(('    (dir/','    log=','    deps=')) else x for i,x in enumerate(block.splitlines())),globals())
 dst=out/'evidence'/id;dst.mkdir(parents=True,exist_ok=True)
 for f in ['task.json','proof.json','Replay.lean','evidence.json','GraphBridge.lean','GraphBridge.log','graph-support.json','RatValSupport.lean','RatValSupport.lean.log',module+'.lean',module+'.lean.log',fresh+'.lean',fresh+'.lean.log']:shutil.copyfile(dir/f,dst/f)
 pth=lambda f:str(prefix/'evidence'/id/f)
 exactPath=pth(module+'.lean');freshPath=pth(fresh+'.lean');reportPath=pth(fresh+'.lean.log')
 rec=json.load(open(dir/'evidence.json'));e=copy.deepcopy(template);e.update(source=source,encodingRoute='signed-rational-valuation-magnitude-lift-checked-pa-graph',normalizedType=typ,mathlibTypeAxioms=deps,arithmeticStatement=json.dumps(plans[id]['ast'],separators=(',',':')),bridge=name,bridgeFile=exactPath,bridgeSHA256=sha(dst/(module+'.lean')),bridgeDependencies=[{'path':pth(f),'sha256':sha(dst/f),'axioms':[]} for f in ['GraphBridge.lean','RatValSupport.lean']],graphSupport=json.load(open(dir/'graph-support.json')))
 c=e['paCertificate'];c.update(evidence_path=pth('evidence.json'),task_sha256=rec['sha256']['task'],proof_sha256=rec['sha256']['proof'],replay_sha256=rec['sha256']['replay'],zero_axiom_declarations=rec['zeroAxiomDeclarations']);c['exact_import']={'theorem':name,'comparison_path':exactPath,'comparison_sha256':sha(dst/(module+'.lean')),'fresh_import_path':freshPath,'fresh_import_sha256':sha(dst/(fresh+'.lean')),'fresh_import_report_path':reportPath,'fresh_import_report_sha256':sha(dst/(fresh+'.lean.log')),'kernel':True,'fresh_import':True,'axioms':[],'additional_premises':[],'normalized':True,'source_type_axioms':deps,'normalized_type':typ,'fresh_check_kind':'kernel_defeq_typed_let'}
 entries.append(e); print('EXACT',source,deps,flush=True)
 (out/'ledger.json').write_text(json.dumps({'schemaVersion':1,'mathlibRevision':ledger['mathlibRevision'],'leanVersion':'4.33.1','entries':entries},ensure_ascii=False,indent=2)+'\n')
