import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/bernoulli-formal'),native=resolve('.work/bernoulli-native'),out=resolve('.work/bernoulli-release'),prefix='survey/checked-bernoulli-graph-convolution-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'bernoulli-dag-plan.json'),'utf8'));assert.ok(plan.terminal)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});for(const f of ['components','native','native/prior-canonical','reproduction'])mkdir(join(dest,f),{recursive:true})
const priorRoot=resolve('.work/rat-cf-five-release');const priorPrefix='survey/checked-rat-cf-termination-cohort/'
const readPath=p=>p.startsWith(prefix+'/')?resolve(out,p):p.startsWith(priorPrefix)?resolve(priorRoot,p):resolve(p)
const readCombined=p=>read(readPath(p),'utf8')
const index={},linkedList=[],formalSupport=[]
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
for(const [k,v] of Object.entries(plan)){
 const linked=v.module+'.lean';assert.ok(exists(join(src,v.module+'.olean')),v.module)
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 if(v.formal){assert.ok(exists(join(src,v.formal+'.olean')),v.formal);checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])}
 const p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 if(['coeffTotal','trace','ready'].includes(k)){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
 const dir='components/'+k;mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 const [task_path,proof_path,replay_path,evidence_path]=['task.json','proof.json','Replay.lean','evidence.json'].map(f=>loc(dir+'/'+f))
 copy(join(src,linked),join(dest,linked));copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(readCombined(task_path))[1],g=f;const deps=v.deps
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=readCombined(replay_path),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path,task_sha256:rec.sha256.task,proof_path,proof_sha256:rec.sha256.proof,replay_path,replay_sha256:rec.sha256.replay,evidence_path,receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:k==='coeffUnique'?replay_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'));if(k!=='terminal')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})}
}
for(const f of ['LegacyBlockSupport.lean','LegacyBlockSupport.audit.txt','OfficialPinnedReplayBlock.lean'])copy(join(src,f),join(dest,f))
const compositionPrelude={kind:'stock-core-v1',coreSha256:'b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e',legacyBlock:{sourceKey:'coeffTotal',path:loc('LegacyBlockSupport.lean'),sha256:sha('LegacyBlockSupport.lean'),audit_report_path:loc('LegacyBlockSupport.audit.txt'),audit_report_sha256:sha('LegacyBlockSupport.audit.txt'),pinned_source_path:loc('OfficialPinnedReplayBlock.lean'),pinned_source_sha256:sha('OfficialPinnedReplayBlock.lean')}}
const target=index.terminal.dischargedFormula;write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='BernCombinedFormal.lean',audit='BernCombinedFormal.audit.txt',ns='Peanlib.BernCombinedFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
const modules=['BernRatPriorReplay','BernRatPriorArithmetic','RatSignedFractionSupport','RatSignedFractionAddSupport','BernoulliMirror','BernoulliRecursion','BernGraph','BernRational','BernInterpret','BernRecExactSupport','BernConvSupport','BernNativeExact','BernNativeFresh']
for(const m of modules)for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean'])copy(resolve('.work/bernoulli-rat-prior',f),join(dest,'native/prior-canonical',f))
copy(join(native,'prior-isolation.json'),join(dest,'native','prior-isolation.json'))
for(const m of ['BernNativeExact','BernNativeFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.BernNativeExact',['finRec','rangeRec','convolutionExact'])
const cmp='native/BernNativeExact.lean',fresh='native/BernNativeFresh.lean',fAudit=raw('native/BernNativeFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/BernNativeExact.audit.txt').toString('utf8')
const priorNames=['GraphSupport','NNRatCoreSupport','NNRatIntegerSupport','NNRatOrderSupport','NNRatInverseSupport','NNRatNormalizeSupport','NNRatSignedNormalizeSupport','NNRatProductSupport','NNRatAdditionSupport','NNRatDivisionSupport','RatSignedEncoding','RatIntSemantic','RatIntCongrBridge','RatIntDivGraph','RatIntQuotSupport','RatCFPriorReplay','RatCFPriorArithmetic']; const old=JSON.parse(read(join(priorRoot,'scope-evidence-fragment.json'),'utf8')).entries[0];const depsPrior=old.bridgeDependencies.filter(x=>priorNames.includes(x.path.split('/').at(-1).replace('.lean','')));assert.equal(depsPrior.length,priorNames.length)
for(const p of depsPrior)assert.equal(h(read(readPath(p.path))),p.sha256)
const depNew=[...linkedList,formal,...formalSupport.map(f=>f.path.slice(prefix.length+1)),'LegacyBlockSupport.lean',...modules.filter(x=>!['BernNativeExact','BernNativeFresh'].includes(x)).map(x=>'native/'+x+'.lean')]
const entries=[]
for(const [source,n] of [["bernoulli'_def'",'finRec'],["bernoulli'_def",'rangeRec'],["sum_bernoulli'",'convolutionExact']]){
 const theorem='Peanlib.BernNativeExact.'+n,m=fAudit.match(new RegExp('BERNRAW '+source+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+); components '+Object.keys(plan).length))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-bernoulli-factorial-scaled-signed-trace-convolution',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsPrior,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate}
 auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));entries.push(entry);console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# Bernoulli rational recursion and binomial convolution\n\nOrdinary PA proves totality and uniqueness of a two-column beta-coded signed integer recurrence b_n=(n+1)! B\u2032_n. Its exact weights C(n+1,i)*n!/(i+1)! have natural graph witnesses, verified factorial divisibility and binomial coefficient identities. Finite weighted sum and signed row traces are first-order natural formulas. A separate checked PA convolution gives (n+1)*(sumPos+bPos)=(n+1)*(sumNeg+bNeg)+(n+1)*(n+1)!; the stock native bridge relates each weighted term to the full pinned Bernoulli rational function, preserves all indices incl zero, and checks exact Mathlib `bernoulli\u2032_def\u2032`, `bernoulli\u2032_def`, `sum_bernoulli\u2032` original types, without original proof reuse. The host rational modules from the earlier public checked-rat-cf-termination-cohort are immutable exact prior inputs; additionally native/prior-canonical records the separately previously verified signed fraction addition receipt, namespace-isolated exactly into BernRatPriorReplay/Arithmetic. No Faulhaber/odd-parity/other theorem claimed.\n')
for(const f of ['bernoulli-coeff.mjs','bernoulli-coeff-v3.mjs','bernoulli-fold.mjs','bernoulli-fold-v3.mjs','bernoulli-trace.mjs','bernoulli-trace-v3.mjs','bernoulli-convolution.mjs','bernoulli-convolution-v3.mjs','bernoulli-convolution-bundle-v3.mjs','render-bernoulli-dag.py','freeze-bernoulli.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'bernoulli-dag-plan.json'),join(dest,'reproduction','bernoulli-dag-plan.json'))
console.log('strict composed',checked.ordered.length,'formula SHA',h(JSON.stringify(target)),'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
