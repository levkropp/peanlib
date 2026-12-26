import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-approx-formal'),native=resolve('.work/pell-nonsquare-iff-native'),out=resolve('.work/pell-nonsquare-iff-release'),prefix='survey/checked-pell-nonsquare-existence-iff-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'pell-nonsquare-iff-dag-plan.json'),'utf8'));assert.equal(Object.keys(plan).length,59)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true});mkdir(join(dest,'reproduction'),{recursive:true})
const priorOut=resolve('.work/pell-nonsquare-existence-release'),old=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'),'utf8')).entries[0],prev=old.paCertificate
const index=JSON.parse(read(resolve(priorOut,prev.component_index_path),'utf8'));index.basebundle=index.terminal;delete index.terminal
const oldKeys=Object.keys(index),formalSupport=[...prev.formal_support_files,{path:prev.formal_derivation_file,sha256:prev.formal_derivation_sha256}],linkedList=[]
const readPath=p=>p.startsWith('survey/checked-pell-general-nonsquare-existence-cohort/')?resolve(priorOut,p):resolve(out,p)

const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
for(const [k,v] of Object.entries(plan)){
 if(oldKeys.includes(k))continue
 const dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 if(k==='ctable'){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
 mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const linked=v.module+'.lean';copy(join(src,linked),join(dest,linked));assert.ok(exists(join(src,v.module+'.olean')))
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported']);copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f;const deps=v.deps
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:k==='dduplicate'?loc(dir+'/Replay.lean'):loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
 assert.ok(exists(join(src,v.formal+'.olean')),v.formal)
 checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
 copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
 if(k!=='terminal')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}
const target=index.terminal.dischargedFormula;assert.equal(h(JSON.stringify(target)),'30a9a74e1c1cc30e072079f5384fbbc8810d79d147301273bf7399d777409fe2');write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellNonsquareIffFormal.lean',audit='PellNonsquareIffFormal.audit.txt',ns='Peanlib.PellNonsquareIffFormal'
const compositionPrelude=prev.compositionPrelude
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:p=>read(readPath(p),'utf8')});assert.deepEqual(checked.target,target)
for(const m of ['PellNonsquareIffSupport','PellNonsquareIffExact','PellNonsquareIffFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellNonsquareIffSupport.audit.txt'),'Peanlib.PellNonsquareIff',['intPow2','intMulSelf','natSubOne','reverse','exactIff'])
for(const m of ['PellNonsquareIffExact','PellNonsquareIffFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellNonsquareIffExact',['exactPellIff'])
const cmp='native/PellNonsquareIffExact.lean',fresh='native/PellNonsquareIffFresh.lean',fAudit=raw('native/PellNonsquareIffFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellNonsquareIffExact.audit.txt').toString('utf8')
const source='Pell.exists_iff_not_isSquare',theorem='Peanlib.PellNonsquareIffExact.exactPellIff'
const m=fAudit.match(/PELLRAW Pell\.exists_iff_not_isSquare \[([^\]]*)\]; actual fresh source absent transitively; full PA reached; visited (\d+); components 59/)
assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized_exactPellIff.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
const depsOld=old.bridgeDependencies
for(const p of depsOld)assert.equal(h(read(readPath(p.path))),p.sha256)
const depNew=[...linkedList,formal,'native/PellNonsquareIffSupport.lean']
const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-closed-pa-general-pell-nonsquare-iff-consecutive-square-obstruction',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsOld,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate}
auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[entry]},null,2)+'\n')
write(join(dest,'README.md'),'# Complete positive-parameter Pell existence iff nonsquare\n\nThe prior complete closed PA existence proof for arbitrary positive nonsquare parameter is combined with a genuine PA proof of the reverse implication: if the parameter is a positive square, a nonzero imaginary coordinate forces consecutive squares to differ by more than one, contradicting the norm-one equality. The native bridge gives the full original signed integer statement, using only constructor square magnitudes and exact integer subtraction, no source theorem reuse. All 59 actual PA components are reachable from the closed formal derivation, with the original full source type independently kernel-checked and saved theorem zero axioms.\n')
for(const f of ['pell-nonsquare-iff.mjs','pell-nonsquare-iff-v3.mjs','render-pell-nonsquare-iff-dag.py','freeze-pell-nonsquare-iff.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'compile-nonsquare-iff-stock.py'),join(dest,'reproduction','compile-nonsquare-iff-stock.py'))
copy(join(src,'pell-nonsquare-iff-dag-plan.json'),join(dest,'reproduction','pell-nonsquare-iff-dag-plan.json'))
console.log('strict composed',checked.ordered.length,'formula SHA',h(JSON.stringify(target)),'exact',1,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
