import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-general-power-formal'),native=resolve('.work/pell-general-power-native'),out=resolve('.work/pell-fundamental-monotonic-release'),prefix='survey/checked-pell-fundamental-monotonic-cohort',dest=resolve(out,prefix)
const priorOut=resolve('.work/pell-general-power-release'),signedOut=resolve('.work/pell-general-zpower-release'),variantOut=resolve('.work/pell-positive-variant-release')
const plan=JSON.parse(read(join(src,'fund-monotonic-dag-plan.json'),'utf8'));assert.ok(plan.mcomplete)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true})
const prior=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'),'utf8')).entries[0],old=prior.paCertificate
assert.equal(h(read(resolve(priorOut,old.component_index_path))),old.component_index_sha256)
const index=JSON.parse(read(resolve(priorOut,old.component_index_path),'utf8'));index.natfinal=index.terminal;delete index.terminal
const zprior=JSON.parse(read(join(signedOut,'scope-evidence-fragment.json'),'utf8')).entries[0],zcert=zprior.paCertificate
assert.equal(h(read(resolve(signedOut,zcert.component_index_path))),zcert.component_index_sha256)
const zi=JSON.parse(read(resolve(signedOut,zcert.component_index_path),'utf8'))
for(const k of ['zx','zyp','zyn'])index[k]=zi[k]
const oldKeys=Object.keys(index),formalSupport=[...old.formal_support_files,{path:old.formal_derivation_file,sha256:old.formal_derivation_sha256},...zcert.formal_support_files.filter(x=>/PellZPower(?:X|YP|YN)Formal\.lean$/.test(x.path))],linkedList=[]
const ren=k=>k==='mcomplete'?'terminal':k==='final'?'natfinal':k
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
const roots={'survey/checked-pell-general-invariants-cohort/':resolve('.work/pell-general-seven-release'),'survey/checked-pell-general-power-cohort/':resolve('.work/pell-general-power-release'),'survey/checked-pell-general-zpower-cohort/':resolve('.work/pell-general-zpower-release'),'survey/checked-pell-fundamental-order-cohort/':resolve('.work/pell-fundamental-release'),'survey/checked-pell-fundamental-inverse-cohort/':resolve('.work/pell-fundamental-inverse-release'),'survey/checked-pell-fundamental-generation-cohort/':resolve('.work/pell-fundamental-generation-release'),'survey/checked-pell-positive-variant-cohort/':variantOut,[prefix+'/']:out}
const pathIn=p=>{const k=Object.keys(roots).find(x=>p.startsWith(x));assert.ok(k,p);return resolve(roots[k],p)}
const readCombined=p=>read(pathIn(p),'utf8')
const ve=JSON.parse(read(join(variantOut,'scope-evidence-fragment.json'),'utf8')).entries[0],link=JSON.parse(read(join(variantOut,'survey/checked-pell-positive-variant-cohort/linked-projection.json'),'utf8'))
for(const [key,v] of Object.entries(plan)){
 const k=ren(key)
 if(oldKeys.includes(k))continue
 const dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 if(k==='mrevEq'){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
 mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const linked=v.module+'.lean';copy(join(src,linked),join(dest,linked));assert.ok(exists(join(src,v.module+'.olean')))
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported']);copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f;const deps=v.deps.map(ren)
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
 assert.ok(exists(join(src,v.formal+'.olean')),v.formal)
 checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
 copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
 if(key!=='mcomplete')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}
assert.ok(Object.keys(index).length>=33)
const target=index.terminal.dischargedFormula;assert.equal(h(JSON.stringify(target)),'e8904afe026b2791fd3bdb3722a10863018a96b59badda72e2eef64f4dc79738');write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellFundMonotonicCompleteFormal.lean',audit='PellFundMonotonicCompleteFormal.audit.txt',ns='Peanlib.PellFundMonotonicCompleteFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude:old.compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
for(const m of ['PellFundMonotonicNative','PellFundMonotonicExact','PellFundMonotonicFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellFundMonotonicNative.audit.txt'),'Peanlib.PellFundMonotonicNative',['mono','monoIff','isOne','notNeg'])
for(const m of ['PellFundMonotonicExact','PellFundMonotonicFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellFundMonotonicExact',['exactMono','exactIff','exactOne','exactNotNeg'])
const cmp='native/PellFundMonotonicExact.lean',fresh='native/PellFundMonotonicFresh.lean',fAudit=raw('native/PellFundMonotonicFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellFundMonotonicExact.audit.txt').toString('utf8')
const depsOld=[...new Map([...prior.bridgeDependencies,...zprior.bridgeDependencies,...ve.bridgeDependencies].map(x=>[x.path,x])).values()]
for(const p of depsOld)assert.equal(h(read(pathIn(p.path))),p.sha256)
const depNew=[...linkedList,formal,...formalSupport.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),'native/PellFundMonotonicNative.lean']
const entries=[]
for(const [s,n] of [['y_strictMono','exactMono'],['zpow_y_lt_iff_lt','exactIff'],['zpow_eq_one_iff','exactOne'],['zpow_ne_neg_zpow','exactNotNeg']]){
 const source='Pell.IsFundamental.'+s,theorem='Peanlib.PellFundMonotonicExact.'+n
 const m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem)
 const rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const p={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-fundamental-pell-full-signed-power-order',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsOld,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate:p}
 auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));entries.push(entry);console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# Fundamental Pell signed power order and uniqueness\n\nOrdinary PA proves imaginary coordinate nonnegativity and strict natural successor increase using exact norm and power trace formulas, then arbitrary natural exponent monotonicity by induction. Signed exponent four sign branches transfer exact coordinate strict order, signed graph functionality establishes reverse implication, sign laws establish the trivial exponent criterion and incompatibility of opposite powers. All are full original quantified fundamental solution source propositions. Actual closed PA derivation includes natural graph correctness and all four arithmetic statements, with prior public signed exponent proofs reused at exact immutable hashes. Actual stock native and independent fresh typed original assignments have zero saved axioms and opaque-inclusive original source exclusion. No Slean artifact participates in the release.\n')
const recipes=join(dest,'reproduction');mkdir(recipes,{recursive:true})
for(const f of ['pell-fundamental-monotonic.mjs','pell-fundamental-monotonic-parts-v3.mjs','pell-fundamental-signed-monotonic.mjs','pell-fundamental-signed-monotonic-split.mjs','pell-fundamental-signed-monotonic-parts-v3.mjs','pell-fundamental-signed-monotonic-finalsplit.mjs','pell-fundamental-signed-monotonic-finalsplit-v3.mjs','pell-fundamental-monotonic-bundle-v3.mjs','render-pell-fund-monotonic-dag.py','freeze-pell-fund-monotonic.mjs'])copy(resolve('.work',f),join(recipes,f))
console.log('strict composed',checked.ordered,'formula SHA',h(JSON.stringify(target)),'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
