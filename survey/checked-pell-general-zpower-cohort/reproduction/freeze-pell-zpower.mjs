import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-general-power-formal'),native=resolve('.work/pell-general-power-native'),out=resolve('.work/pell-general-zpower-release'),prefix='survey/checked-pell-general-zpower-cohort',dest=resolve(out,prefix),priorOut=resolve('.work/pell-general-power-release')
const plan=JSON.parse(read(join(src,'zpower-dag-plan.json'),'utf8'));assert.ok(plan.zfinal)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true})
const prior=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'),'utf8')).entries[0],old=prior.paCertificate
assert.equal(h(read(resolve(priorOut,old.component_index_path))),old.component_index_sha256)
const index=JSON.parse(read(resolve(priorOut,old.component_index_path),'utf8'));delete index.terminal
const oldKeys=Object.keys(index),formalSupport=[...old.formal_support_files],linkedList=[]
const ren=k=>k==='zfinal'?'terminal':k
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
for(const [key,v] of Object.entries(plan)){
 if(oldKeys.includes(key))continue
 const k=ren(key),dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')
 mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const linked=v.module+'.lean';copy(join(src,linked),join(dest,linked));assert.ok(exists(join(src,v.module+'.olean')))
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported']);copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f;const deps=v.deps.map(ren)
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 assert.ok(exists(join(src,v.formal+'.olean')))
 checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
 copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
 if(key!=='zfinal')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
}
assert.equal(Object.keys(index).length,20)
const target=index.terminal.dischargedFormula;write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellZPowerFormal.lean',audit='PellZPowerFormal.audit.txt',ns='Peanlib.PellZPowerFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude:old.compositionPrelude}
const readCombined=p=>read(resolve(p.startsWith(prefix+'/')?out:priorOut,p),'utf8')
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
for(const m of ['PellZPowerSupport','PellZPowerNative','PellZPowerExact','PellZPowerFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellZPowerSupport.audit.txt'),'Peanlib.PellZPowerSupport',['sxzpow','syzpow','valNPow'])
assert.ok(read(join(native,'PellZPowerSupport.audit.txt'),'utf8').includes('Peanlib.PellZPowerSupport.rawZX true'));assert.ok(read(join(native,'PellZPowerSupport.audit.txt'),'utf8').includes('Peanlib.PellZPowerSupport.rawZY true'))
checkLog(join(native,'PellZPowerNative.audit.txt'),'Peanlib.PellZPowerNative',['zrealize','zxPos','zyPos','zsign','checkedZ'])
for(const m of ['PellZPowerExact','PellZPowerFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellZPowerExact',['exactX','exactY','exactSign'])
const cmp='native/PellZPowerExact.lean',fresh='native/PellZPowerFresh.lean',fAudit=raw('native/PellZPowerFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellZPowerExact.audit.txt').toString('utf8')
const depsOld=[...prior.bridgeDependencies]
for(const p of depsOld)assert.equal(h(read(resolve(p.path.startsWith('survey/checked-pell-general-invariants-cohort/')?'.work/pell-general-seven-release':priorOut,p.path))),p.sha256)
const depNew=[...linkedList,formal,...formalSupport.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),'native/PellZPowerSupport.lean','native/PellZPowerNative.lean']
const entries=[]
for(const [s,n] of [['x_zpow_pos','exactX'],['y_zpow_pos','exactY'],['sign_y_zpow_eq_sign_of_x_pos_of_y_pos','exactSign']]){
 const source='Pell.Solution₁.'+s,theorem='Peanlib.PellZPowerExact.'+n
 const m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem)
 const rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const p={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const e={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-signed-pell-exponent-sign-graph',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsOld,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate:p}
 auditExactMode(e,cText,fText,raw(rp).toString('utf8'));entries.push(e);console.log('actual exact source',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# General Pell solution signed exponent positivity and sign\n\nFull signed integer d, solution coordinates, exponent. Explicit PA signed exponent graph branches on canonical pairs; nonnegative exponent uses the actual natural beta-table power; negative exponent uses inverse (imaginary-coordinate sign flip) of the actual absolute exponent power. Four full PA arithmetic laws for real positivity, positive/negative imaginary sign and zero imaginary sign formally composed into closed unconditional output through five new independent V3 stock receipts and fifteen reused immutable prior PA DAG nodes. The prior natural power cohort includes one genuine legacy official stock trace receipt with pinned exact supported common core. No alternate trust. Native clean subtype zpowRec and signed clean coordinate projections independently whole-kernel-defeq to actual original Mathlib power operations. All three source proof types exact and fresh typed assignments, raw type dependencies disclosed; saved proofs zero. Fresh opaque-inclusive traversal excludes all three original sources and verifies all PA proof lineage.\n\nBuild previous checked-pell-general-power-cohort complete modules and its native dependencies (including previous natural terminal), then each new *Linked and *Formal module (per component-index), then native/PellZPowerSupport, PellZPowerNative, PellZPowerExact, and PellZPowerFresh. Prior evidence is referenced by actual public paths and hashes, not duplicated.\n')
const recipes=join(dest,'reproduction');mkdir(recipes,{recursive:true})
for(const f of ['pell-general-zpowers.mjs','pell-general-zpower-parts-v3.mjs','pell-general-zpower-v3.mjs','render-pell-zpower-dag.py','freeze-pell-zpower.mjs'])copy(resolve('.work',f),join(recipes,f))
console.log('strict composed',checked.ordered,'formula SHA',h(JSON.stringify(target)),'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
