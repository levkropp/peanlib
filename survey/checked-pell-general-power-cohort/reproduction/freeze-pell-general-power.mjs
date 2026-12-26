import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join,basename} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-general-power-formal'),native=resolve('.work/pell-general-power-native'),out=resolve('.work/pell-general-power-release'),prefix='survey/checked-pell-general-power-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'power-dag-plan.json'),'utf8'));assert.ok(plan.final,'Need rendered exact final DAG')
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true})
const index={},formalSupport=[],linkedList=[]
const ren=k=>k==='final'?'terminal':k
const checkLog=(path,ns,decls)=>{const s=read(path,'utf8');assert.ok(!/depends on axioms:/.test(s),path);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),path+' missing actual '+d);return s}
for(const [key,v] of Object.entries(plan)){
 const k=ren(key),dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 if(key==='traceextend'){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
 mkdir(join(dest,dir),{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 let linked=key==='product'?dir+'/Replay.lean':v.module+'.lean'
 if(key!=='product')copy(join(src,v.module+'.lean'),join(dest,linked))
 assert.ok(exists(join(src,v.module+'.olean')),'missing actual linked compiled object '+v.module)
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'))
 linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f
 const deps=v.deps.map(ren)
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' exact antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
  assert.ok(exists(join(src,v.formal+'.olean')),'missing actual formal compilation '+v.formal)
  checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
  copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
  if(key!=='final')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}

for(const f of ['LegacyBlockSupport.lean','LegacyBlockSupport.audit.txt','OfficialPinnedReplayBlock.lean'])copy(join(src,f),join(dest,f))
checkLog(join(src,'LegacyBlockSupport.audit.txt'),'Peanis.ReplayBlock',['exactness','link','finish'])
const mixed={kind:'stock-core-v1',coreSha256:'b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e',legacyBlock:{sourceKey:'traceextend',path:loc('LegacyBlockSupport.lean'),sha256:sha('LegacyBlockSupport.lean'),audit_report_path:loc('LegacyBlockSupport.audit.txt'),audit_report_sha256:sha('LegacyBlockSupport.audit.txt'),pinned_source_path:loc('OfficialPinnedReplayBlock.lean'),pinned_source_sha256:sha('OfficialPinnedReplayBlock.lean')}}
const target=index.terminal.dischargedFormula
assert.equal(h(JSON.stringify(target)),'ff97a03c963055293ebc9db3ae5f5350b88bac9bd23ceaab77bf9d592c46c296')
write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellPowerFormal.lean',audit='PellPowerFormal.audit.txt',ns='Peanlib.PellPowerFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude:mixed}
const checked=validateComposedCertificate(cert,{readText:p=>read(resolve(out,p),'utf8')});assert.deepEqual(checked.target,target)
const assoc=resolve('.work/pell-power-assoc-checked'),adir='assoc';mkdir(join(dest,adir),{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(assoc,f),join(dest,adir,f))
const ar=JSON.parse(raw(adir+'/evidence.json'));for(const [k,f] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(adir+'/'+f),ar.sha256[k])
const areplay=raw(adir+'/Replay.lean').toString('utf8'),i=areplay.indexOf('namespace Replay'),anchor=raw('components/product/Replay.lean').toString('utf8');assert.equal(areplay.slice(0,i),anchor.slice(0,anchor.indexOf('namespace Replay')))
assert.equal(read(join(src,'PellPowerAssocLinked.lean'),'utf8'),'import Replay\n\n'+areplay.slice(i).replace(/\bReplay\b/g,'PellPowerAssocLinked'))
for(const f of ['PellPowerAssocLinked.lean','PellPowerAssocLinked.audit.txt'])copy(join(src,f),join(dest,f))
checkLog(join(src,'PellPowerAssocLinked.audit.txt'),'PellPowerAssocLinked',['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
for(const m of ['PellPowerNativeGraph','PellPowerExact','PellPowerFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellPowerNativeGraph.audit.txt'),'Peanlib.PellPowerNativeGraph',['checked','mulAssocCF','realize','powXPos','powYPos'])
for(const m of ['PellPowerExact','PellPowerFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellPowerExact',['exactX','exactY'])
const prior=JSON.parse(read(resolve('.work/pell-general-seven-release/scope-evidence-fragment.json'),'utf8')).entries[0].bridgeDependencies.filter(x=>x.path.includes('/host/')&&!x.path.includes('PellGeneralSupport'))
for(const p of prior)assert.equal(h(read(resolve('.work/pell-general-seven-release',p.path))),p.sha256)
const localDeps=[...linkedList,formal,...formalSupport.map(f=>f.path.slice(prefix.length+1)),'PellPowerAssocLinked.lean','LegacyBlockSupport.lean','native/PellPowerNativeGraph.lean']
const entries=[],cmp='native/PellPowerExact.lean',fresh='native/PellPowerFresh.lean',fAudit=raw('native/PellPowerFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellPowerExact.audit.txt').toString('utf8')
for(const [s,n] of [['x_pow_pos','exactX'],['y_pow_succ_pos','exactY']]){
 const source='Pell.Solution₁.'+s,theorem='Peanlib.PellPowerExact.'+n
 const m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem)
 const rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const p={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-v3-composed-signed-pell-finite-power-trace',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...prior,...localDeps.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate:p}
 auditExactMode(e,cText,fText,raw(rp).toString('utf8'));entries.push(e);console.log('actual exact source',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# General Pell solution natural-power positivity\n\nOfficial stock legacy trace-only extension retains its genuine eeb77c79 pin and exact pinned ReplayBlock helper; all other components use official stock V3. Mixed compatibility is the existing narrow exact stock-core-v1 validator. Full signed d and arbitrary actual Pell solution with positive x (or positive x and y). PA-coded natural beta table stores both signed coordinate pairs. Zero, peel, append, totality, uniqueness, successor step, norm invariance and real/imaginary positivity were independently proved as PA formulas and formally discharged by Derives.app to yield a single unconditional natural-power graph theorem. Actual stock original types kernel-defeq and fresh typed assignments, opaque-inclusive proof dependency traversal excluding both original sources. Native signed multiplication association auxiliary is itself directly PA-certified, and the prior exact Pell norm bridge is imported with immutable published bytes. All saved declarations zero axioms. This packet does not establish signed exponent theorems or nonsquare existence.\n\nCompile canonical product anchor from components/product/Replay.lean as Replay.lean, then LegacyBlockSupport.lean, then every *Linked.lean, and formal modules in component-index topological order. Build prior invariant native modules from their public paths, then native/PellPowerNativeGraph.lean, PellPowerExact.lean, PellPowerFresh.lean. Use official stock Lean 4.33.1 and exact pinned Mathlib.\n')
const recipes=join(dest,'reproduction');mkdir(recipes,{recursive:true})
const queue=['pell-general-powers-parts-v3.mjs','pell-general-powers-graph-split.mjs','pell-general-powers-base-split.mjs','pell-general-powers-extend-split.mjs','pell-general-powers-trace-split.mjs','pell-general-powers-entry-split.mjs','pell-general-powers.mjs','render-pell-power-dag.py','freeze-pell-general-power.mjs']
const seen=new Set();while(queue.length){const f=queue.pop();if(seen.has(f))continue;seen.add(f);const p=resolve('.work',f);assert.ok(exists(p),'missing recipe '+f);const t=read(p,'utf8');copy(p,join(recipes,f));for(const m of t.matchAll(/['"]\.\/([A-Za-z0-9_.-]+\.mjs)['"]/g))if(exists(resolve('.work',m[1])))queue.push(m[1])}
console.log('strict composed',checked.ordered,'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
