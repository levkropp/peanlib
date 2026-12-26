import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-general-power-formal'),native=resolve('.work/pell-general-power-native'),out=resolve('.work/pell-fundamental-generation-release'),prefix='survey/checked-pell-fundamental-generation-cohort',dest=resolve(out,prefix)
const priorOut=resolve('.work/pell-general-power-release'),inverseOut=resolve('.work/pell-fundamental-inverse-release')
const plan=JSON.parse(read(join(src,'fund-generation-dag-plan.json'),'utf8'));assert.ok(plan.complete)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true})
const prior=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'),'utf8')).entries[0],old=prior.paCertificate
assert.equal(h(read(resolve(priorOut,old.component_index_path))),old.component_index_sha256)
const index=JSON.parse(read(resolve(priorOut,old.component_index_path),'utf8'));index.natfinal=index.terminal;delete index.terminal
const oldKeys=Object.keys(index),formalSupport=[...old.formal_support_files,{path:old.formal_derivation_file,sha256:old.formal_derivation_sha256}],linkedList=[]
const ren=k=>k==='complete'?'terminal':k==='final'?'natfinal':k
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
const readCombined=p=>read(resolve(p.startsWith(prefix+'/')?out:p.startsWith('survey/checked-pell-general-power-cohort/')?priorOut:inverseOut,p),'utf8')
const invRows=JSON.parse(read(join(inverseOut,'scope-evidence-fragment.json'),'utf8')).entries,invLinks=JSON.parse(read(join(inverseOut,'survey/checked-pell-fundamental-inverse-cohort/linked-projections.json'),'utf8'))
for(const [key,v] of Object.entries(plan)){
 const k=ren(key)
 if(oldKeys.includes(k))continue
 if(k==='ibasic'||k==='iorder'){
  const e=invRows[k==='ibasic'?0:2],c=e.paCertificate,rec=JSON.parse(readCombined(c.evidence_path)),link=invLinks.find(r=>r.canonical===c.replay_path)
  assert.ok(link);assert.equal(h(readCombined(c.task_path)),c.task_sha256);assert.equal(h(readCombined(c.proof_path)),c.proof_sha256);assert.equal(h(readCombined(c.replay_path)),c.replay_sha256)
  assert.equal(h(readCombined(link.linked)),link.linkedSha256)
  const f=JSON.parse(readCombined(c.task_path))[1],r=readCombined(c.replay_path),pre=r.slice(0,r.indexOf('namespace Replay'))
  index[k]={task_path:c.task_path,task_sha256:c.task_sha256,proof_path:c.proof_path,proof_sha256:c.proof_sha256,replay_path:c.replay_path,replay_sha256:c.replay_sha256,evidence_path:c.evidence_path,receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:link.linked,linked_sha256:link.linkedSha256,sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:[],leadingUniversalsBeforePremises:0,dischargedFormula:f};continue
 }
 const dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 if(k==='gbase'){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
 mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const linked=v.module+'.lean';copy(join(src,linked),join(dest,linked));assert.ok(exists(join(src,v.module+'.olean')))
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported']);copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f;const deps=v.deps.map(ren)
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
  assert.ok(exists(join(src,v.formal+'.olean')))
  checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
  copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
  if(key!=='complete')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}
const target=index.terminal.dischargedFormula;write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellFundGenerationCompleteFormal.lean',audit='PellFundGenerationCompleteFormal.audit.txt',ns='Peanlib.PellFundGenerationCompleteFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude:old.compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
for(const m of ['PellFundGenerationNative','PellFundGenerationPowProbe','PellFundGenerationExact','PellFundGenerationFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellFundGenerationNative.audit.txt'),'Peanlib.PellFundGenerationNative',['boundedDecide','generate'])
checkLog(join(native,'PellFundGenerationPowProbe.audit.txt'),'Peanlib.PellFundGenerationPowProbe',['underlyingPow','cleanPowEq']);assert.ok(read(join(native,'PellFundGenerationPowProbe.audit.txt'),'utf8').includes('Peanlib.PellFundGenerationPowProbe.underlyingPow true'))
for(const m of ['PellFundGenerationExact','PellFundGenerationFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellFundGenerationExact',['exact'])
const cmp='native/PellFundGenerationExact.lean',fresh='native/PellFundGenerationFresh.lean',fAudit=raw('native/PellFundGenerationFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellFundGenerationExact.audit.txt').toString('utf8')
const depsOld=[...invRows[0].bridgeDependencies]
const roots={'survey/checked-pell-general-invariants-cohort/':'.work/pell-general-seven-release','survey/checked-pell-general-power-cohort/':priorOut,'survey/checked-pell-general-zpower-cohort/':'.work/pell-general-zpower-release','survey/checked-pell-fundamental-order-cohort/':'.work/pell-fundamental-release','survey/checked-pell-fundamental-inverse-cohort/':inverseOut}
for(const p of depsOld){const r=Object.keys(roots).find(x=>p.path.startsWith(x));assert.ok(r,p.path);assert.equal(h(read(resolve(roots[r],p.path))),p.sha256)}
const depNew=[...linkedList,formal,...formalSupport.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),'native/PellFundGenerationNative.lean','native/PellFundGenerationPowProbe.lean']
const source='Pell.IsFundamental.eq_pow_of_nonneg',theorem='Peanlib.PellFundGenerationExact.exact'
const m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+)'))
assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
const norm=normalizedTypeForDeclaration(cText,theorem)
const rp='native/ExactImportNormalized_exact.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const p={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-fundamental-pell-bounded-inverse-generation',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsOld,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate:p}
auditExactMode(entry,cText,fText,raw(rp).toString('utf8'))
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[entry]},null,2)+'\n')
write(join(dest,'README.md'),'# Complete fundamental Pell nonnegative generator theorem\n\nThe full general signed d, fundamental solution and arbitrary positive-real/nonnegative-imaginary solution are represented by canonical arithmetic coordinates. PA normalized inverse multiplication preserves Pell norm, strictly decreases the positive real coordinate and reconstructs the original by forward multiplication. Ordinary PA strong induction yields an explicit natural power exponent bounded by the real-coordinate magnitude. The complete closed PA certificate includes exact natural beta power graph correctness as genuinely required by native witness realization and uniqueness. Native finite decidable search over the verified bound constructively recovers the actual subtype equality, with no unbounded double-negation elimination, Markov principle or choice. The actual whole original Mathlib theorem is checked exact and fresh, excluding its proof transitively. Prior official mixed stock core is reused verbatim; earlier legacy trace and new genuine legacy base receipts share the exact official pinned helper and retain actual eeb77c79 provenance.\n\nBuild prior checked-pell-general-power and fundamental inverse host/linked modules (and their support), then new linked and formal modules in component-index order, followed by native/PellFundGenerationNative, PellFundGenerationPowProbe, PellFundGenerationExact, PellFundGenerationFresh. Prior canonical bytes referenced by actual immutable paths and hashes, no duplicate publication.\n')
const recipes=join(dest,'reproduction');mkdir(recipes,{recursive:true})
for(const f of ['pell-fundamental-descent-bounded.mjs','pell-fundamental-descent-split-v3.mjs','pell-fundamental-descent.mjs','pell-fundamental-generation-split.mjs','pell-fundamental-generation-parts-v3.mjs','pell-fundamental-generation-bundle-direct-v3.mjs','render-pell-fund-generation-dag.py','freeze-pell-fund-generation.mjs'])copy(resolve('.work',f),join(recipes,f))
console.log('strict composed',checked.ordered,'formula SHA',h(JSON.stringify(target)),'exact',source,'raw',rawAxioms,'visited',m[2],'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
