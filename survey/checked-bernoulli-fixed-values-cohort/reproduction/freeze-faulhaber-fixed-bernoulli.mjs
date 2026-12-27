import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists,readdirSync as ls} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const mode='fixed_bernoulli',positive=false,terminal='faulhaber_complete_fixed_bernoulli_both',ns='FaulhaberFixedBernoulliExact',sources=[["bernoulli'_zero", "exactP0"], ["bernoulli'_one", "exactP1"], ["bernoulli'_two", "exactP2"], ["bernoulli'_three", "exactP3"], ["bernoulli'_four", "exactP4"], ["bernoulli_zero", "exactS0"], ["bernoulli_one", "exactS1"], ["bernoulli_two", "exactS2"]]
const src=resolve('.work/faulhaber-formal'),native=resolve('.work/bernoulli-native'),out=resolve('.work/faulhaber-fixed-bernoulli-release'),prefix='survey/checked-bernoulli-fixed-values-cohort',dest=resolve(out,prefix)
const bernRoot=resolve('.work/bernoulli-release'),bernPrefix='survey/checked-bernoulli-graph-convolution-cohort'
const ratRoot=resolve('.work/rat-cf-five-release'),ratPrefix='survey/checked-rat-cf-termination-cohort'
const shared=[{root:resolve('.work/faulhaber-positive-release'),prefix:'survey/checked-faulhaber-positive-cohort'},{root:resolve('.work/faulhaber-signed-release'),prefix:'survey/checked-faulhaber-signed-cohort'},{root:resolve('.work/faulhaber-signed_sum-release'),prefix:'survey/checked-faulhaber-signed-sum-cohort'},{root:resolve('.work/faulhaber-spec-positive-release'),prefix:'survey/checked-bernoulli-spec-positive-cohort'},{root:resolve('.work/faulhaber-spec-signed-release'),prefix:'survey/checked-bernoulli-spec-signed-cohort'},{root:resolve('.work/faulhaber-odd-convention-release'),prefix:'survey/checked-bernoulli-odd-convention-cohort'},{root:resolve('.work/faulhaber-double-sign-release'),prefix:'survey/checked-bernoulli-double-sign-cohort'}]
for(const q of shared)q.index=JSON.parse(read(join(q.root,q.prefix,'component-index.json'),'utf8'))
const sharedByTask=new Map(shared.flatMap(q=>Object.entries(q.index).filter(([k])=>k!=='terminal'&&!k.startsWith('bern_')).map(([k,v])=>[v.task_sha256,{q,k,v}])))
const sharedDeps=[]
const old=JSON.parse(read(join(bernRoot,'scope-evidence-fragment.json'),'utf8')).entries[0]
const oldIdx=JSON.parse(read(join(bernRoot,bernPrefix,'component-index.json'),'utf8'))
const plan=JSON.parse(read(join(src,'faulhaber-dag-plan.json'),'utf8'));assert.ok(plan[terminal]);assert.equal(Object.keys(plan).at(-1),terminal)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
const readPath=p=>p.startsWith(prefix+'/')?resolve(out,p):p.startsWith(bernPrefix+'/')?resolve(bernRoot,p):p.startsWith(ratPrefix+'/')?resolve(ratRoot,p):shared.find(q=>p.startsWith(q.prefix+'/'))?resolve(shared.find(q=>p.startsWith(q.prefix+'/')).root,p):resolve(p)
const readCombined=p=>read(readPath(p),'utf8')
mkdir(dest,{recursive:true});for(const f of ['components','native','native/power-prior','reproduction'])mkdir(join(dest,f),{recursive:true})
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing '+d);return s}
const index={},linkedList=[],formalSupport=[], key=k=>k===terminal?'terminal':k
for(const [k,v] of Object.entries(plan)){
 const deps=v.deps.map(key)
 if(k.startsWith('bern_')){
   const prev=oldIdx[k.slice(5)];assert.ok(prev,k);assert.deepEqual(prev.dependencyKeys.map(x=>'bern_'+x),deps)
   index[key(k)]={...prev,dependencyKeys:deps}
   if(v.formal){const path=bernPrefix+'/'+v.formal+'.lean';formalSupport.push({path,sha256:h(read(readPath(path)))})}
   continue
 }
 const linked=v.module+'.lean';assert.ok(exists(join(src,v.module+'.olean')),v.module)
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 if(v.formal){assert.ok(exists(join(src,v.formal+'.olean')),v.formal);checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])}
 const p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'));assert.equal(rec.zeroAxiomDeclarations.length,6)
 assert.ok((rec.peanis==='eeb77c79c5cb80abfa709301af9cc02f0c346081'&&!rec.receiptSchema)||(rec.peanis==='0635186e36a48abecdb8b6631ecef31db10b353a'&&rec.receiptSchema==='peanis/checked-pa/v1'))
 const cached=sharedByTask.get(rec.sha256.task)
 if(cached&&cached.v.proof_sha256===rec.sha256.proof){
   const prev=cached.v,q=cached.q
   assert.equal(prev.replay_sha256,rec.sha256.replay);assert.equal(prev.checkerRevision,rec.peanis);assert.deepEqual(prev.dependencyKeys,deps,k+' prior dependency key mismatch')
   assert.equal(prev.linked_sha256,h(read(join(src,linked))),k+' reused exact linked bytes')
   for(const [path,digest] of [[prev.task_path,prev.task_sha256],[prev.proof_path,prev.proof_sha256],[prev.replay_path,prev.replay_sha256],[prev.linked_path,prev.linked_sha256]])assert.equal(h(read(readPath(path))),digest)
   assert.equal(h(read(readPath(prev.evidence_path))),h(read(join(p,'evidence.json'))))
   index[key(k)]={...prev,dependencyKeys:deps};sharedDeps.push({path:prev.linked_path,sha256:prev.linked_sha256,axioms:[]})
   if(v.formal){const actual=h(read(join(src,v.formal+'.lean'))),owner=shared.find(s=>exists(join(s.root,s.prefix,v.formal+'.lean'))&&h(read(join(s.root,s.prefix,v.formal+'.lean')))===actual);assert.ok(owner,v.formal+' missing exact prior formal support');const path=owner.prefix+'/'+v.formal+'.lean';formalSupport.push({path,sha256:actual});sharedDeps.push({path,sha256:actual,axioms:[]})}
   continue
 }
 const dir='components/'+key(k);mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const [task_path,proof_path,replay_path,evidence_path]=['task.json','proof.json','Replay.lean','evidence.json'].map(f=>loc(dir+'/'+f))
 copy(join(src,linked),join(dest,linked));copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(readCombined(task_path))[1],g=f
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' antecedent mismatch '+d);g=g[2]}
 const replay=readCombined(replay_path),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[key(k)]={task_path,task_sha256:rec.sha256.task,proof_path,proof_sha256:rec.sha256.proof,replay_path,replay_sha256:rec.sha256.replay,evidence_path,receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand??null,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'));if(k!==terminal)formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})}
}
const priorComposition=old.paCertificate.compositionPrelude,compositionPrelude={...priorComposition,legacyBlock:{...priorComposition.legacyBlock,sourceKey:'bern_'+priorComposition.legacyBlock.sourceKey}}
assert.ok(index[compositionPrelude.legacyBlock.sourceKey])
const target=index.terminal.dischargedFormula,compact=JSON.stringify(index)+'\n';assert.deepEqual(JSON.parse(compact),index);assert.ok(Buffer.byteLength(compact)<90*1024*1024);write(join(dest,'component-index.json'),compact)
const ti=index.terminal,fm=plan[terminal].formal,formal=fm+'.lean',audit=fm+'.audit.txt',fns='Peanlib.'+fm
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:fns+'.fullDerivation',formal_negative_export:fns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
const modules=['RatPowerGraph','RatPowerSupport','RatPowerCrossSupport','BernPowPriorReplay','FaulhaberGraph','FaulhaberNativeSupport','FaulhaberNativeExactSupport','FaulhaberPositiveNative','FaulhaberSignedSumSupport','FaulhaberBernSpecSupport','FaulhaberOddSupport','FaulhaberOddConventionSupport','FaulhaberDoubleSignSupport','FaulhaberFixedBernoulliSupport','FaulhaberFixedSignedBernoulliSupport',ns,ns+'Fresh']
const nativeNew=[]
for(const m of modules){
 const f='native/'+m+'.lean',old=shared.find(q=>exists(join(q.root,q.prefix,f))&&h(read(join(q.root,q.prefix,f)))===h(read(join(native,m+'.lean'))))
 if(old){sharedDeps.push({path:old.prefix+'/'+f,sha256:h(read(join(old.root,old.prefix,f))),axioms:[]});continue}
 nativeNew.push(m);copy(join(native,m+'.lean'),join(dest,f));if(exists(join(native,m+'.audit.txt')))copy(join(native,m+'.audit.txt'),join(dest,'native',m+'.audit.txt'))
}
const q=shared[0];const priorReplay=read(join(q.root,q.prefix,'native/power-prior/Replay.lean'),'utf8'),renamed=read(join(native,'BernPowPriorReplay.lean'),'utf8')
assert.equal(priorReplay.replace(/\bPeanisMeta\b/g,'BernPowPriorPeanisMeta').replace(/\bPeanis\b/g,'BernPowPriorPeanis').replace(/\bReplay\b/g,'BernPowPriorReplay'),renamed)
checkLog(join(native,ns+'.audit.txt'),'Peanlib.'+ns,['checked',...sources.map(x=>x[1])]);checkLog(join(native,ns+'Fresh.audit.txt'),'Peanlib.'+ns,sources.map(x=>x[1]))
const cmp='native/'+ns+'.lean',fresh='native/'+ns+'Fresh.lean',fAudit=raw('native/'+ns+'Fresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/'+ns+'.audit.txt').toString('utf8')
const depOld=old.bridgeDependencies;for(const v of depOld)assert.equal(h(read(readPath(v.path))),v.sha256)
const depNew=[...linkedList,formal,...formalSupport.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),...nativeNew.filter(x=>![ns,ns+'Fresh'].includes(x)).map(x=>'native/'+x+'.lean')]
const dp=new Map([...depOld,...sharedDeps,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))].map(v=>[v.path,v]))
const entries=[]
for(const [source,name] of sources){
const theorem='Peanlib.'+ns+'.'+name;
const line=fAudit.replace(/\n\s+(?=[A-Za-z])/g,' ').split('\n').find(s=>s.includes('BERNRAW '+source+' [')&&s.includes('components '+Object.keys(plan).length));assert.ok(line,source)
const m=line.match(/\[([^\]]*)\]; actual fresh source absent transitively; full PA reached; visited (\d+); components /);assert.ok(m,source)
const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized-'+name+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-bernoulli-five-finite-convolution-rows-rational-values',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...dp.values()],paCertificate}
auditExactMode(entry,cText,fText,raw(rp).toString('utf8'))
entries.push(entry);console.log('strict full',source,'components',checked.ordered.length,'target',h(JSON.stringify(target)),'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries})+'\n')
for(const f of ls('.work').filter(f=>f.startsWith('faulhaber-')&&f.endsWith('.mjs')))copy(resolve('.work',f),join(dest,'reproduction',f))
for(const f of ['render-faulhaber-dag.py','render-faulhaber-fixed-bernoulli-fresh.py','freeze-faulhaber-fixed-bernoulli.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'faulhaber-dag-plan.json'),join(dest,'reproduction/faulhaber-dag-plan.json'))
write(join(dest,'README.md'),'# Exact early Bernoulli values (both conventions)\n\nFull unconditional PA coordinate certificate evaluates five uniform binomial convolution rows on common factorial denominator F. The resulting relations p0=q0+F, 2p1=2q1+F, 6p2=6q2+F, p3=q3, 30p4+F=30q4 are actual ring/cancellation derivations with exact graph fold witnesses. Explicit PA parity-swap graph gives u0=w0+F, 2u1+F=2w1, and 6u2=6w2+F; these actual signed coordinate consequences and rational cross-product normalization yield each of the eight original full pinned Mathlib theorem types, with independent raw and opaque-inclusive fresh audit. No source proof reuse.\n')
console.log('manifest',h(read(join(out,'scope-evidence-fragment.json'))))
