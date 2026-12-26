import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-approx-formal'),native=resolve('.work/pell-minimum-native'),out=resolve('.work/pell-minimum-existence-release'),prefix='survey/checked-pell-fundamental-existence-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'pell-minimum-dag-plan.json'),'utf8'));assert.equal(Object.keys(plan).length,64)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true});mkdir(join(dest,'reproduction'),{recursive:true})
const priorOut=resolve('.work/pell-nonsquare-existence-release'),old=JSON.parse(read(join(priorOut,'scope-evidence-fragment.json'),'utf8')).entries[0],prev=old.paCertificate
const index=JSON.parse(read(resolve(priorOut,prev.component_index_path),'utf8'));delete index.terminal
const oldKeys=Object.keys(index),formalSupport=[...prev.formal_support_files],linkedList=[]
const oldHostOut=resolve('.work/pell-general-seven-release'),oldHost=JSON.parse(read(join(oldHostOut,'scope-evidence-fragment.json'),'utf8')).entries[0]
const readPath=p=>p.startsWith('survey/checked-pell-general-nonsquare-existence-cohort/')?resolve(priorOut,p):p.startsWith('survey/checked-pell-general-invariants-cohort/')?resolve(oldHostOut,p):resolve(out,p)
const readCombined=p=>read(readPath(p),'utf8')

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
const target=index.terminal.dischargedFormula;assert.equal(h(JSON.stringify(target)),'58111d71fb4a7f7da29dbd65eef874ffa20e69e650a17da4f44e4fcecc3ce91d');write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellMinimumFormal.lean',audit='PellMinimumFormal.audit.txt',ns='Peanlib.PellMinimumFormal'
const compositionPrelude=prev.compositionPrelude
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
for(const m of ['PellMinimumSupport','PellMinimumExact','PellMinimumFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellMinimumSupport.audit.txt'),'Peanlib.PellMinimum',['minimum','make','decodeSol','fundamental','positive','nontrivial'])
for(const m of ['PellMinimumExact','PellMinimumFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellMinimumExact',['exactFund','exactPos','exactNontrivial'])
const cmp='native/PellMinimumExact.lean',fresh='native/PellMinimumFresh.lean',fAudit=raw('native/PellMinimumFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellMinimumExact.audit.txt').toString('utf8')
const depOld=[...old.bridgeDependencies.filter(x=>!x.path.endsWith('PellNonsquareFormal.lean')),...oldHost.bridgeDependencies.filter(x=>/(?:PellSupport|QuadSupport|QuadSemantic|QuadSigned|QuadDifference)\.lean$/.test(x.path))]
for(const p of depOld)assert.equal(h(read(readPath(p.path))),p.sha256)
const depNew=[...linkedList,formal,...formalSupport.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),'native/PellMinimumSupport.lean']
const entries=[]
for(const [source,n] of [['Pell.IsFundamental.exists_of_not_isSquare','exactFund'],['Pell.Solution₁.exists_pos_of_not_isSquare','exactPos'],['Pell.Solution₁.exists_nontrivial_of_not_isSquare','exactNontrivial']]){
 const theorem='Peanlib.PellMinimumExact.'+n,m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+); components 64'))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-closed-pa-fundamental-pell-minimum-and-positive-existence',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depOld,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate}
 auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));entries.push(entry);console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# Complete fundamental, positive, and nontrivial Pell existence\n\nThe prior complete arbitrary-positive-nonsquare bounded natural Pell existence PA proof is extended by genuine PA least-number induction to select a minimum positive solution coordinate over every natural solution; explicit y and x bounds preserve finite native realization. New signed coordinate PA formulas prove unitary construction from the natural Pell equality, recover the magnitude norm from every signed unitary solution, and show nonzero y for x>1. The certified minimum therefore compares against the full signed original Solution subtype, not merely positive y. Independent stock native and original-type fresh checks verify each of the three complete original sources, including the full original fundamental minimum. All 64 canonical PA components are reachable from one closed formal derivation; prior general existence components use immutable public paths. Zero saved axioms, no source proof reuse.\n')
for(const f of ['pell-minimum.mjs','pell-minimum-v3.mjs','render-pell-minimum-dag.py','freeze-pell-minimum.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'compile-minimum-stock.py'),join(dest,'reproduction','compile-minimum-stock.py'))
copy(join(src,'pell-minimum-dag-plan.json'),join(dest,'reproduction','pell-minimum-dag-plan.json'))
console.log('strict composed',checked.ordered.length,'formula SHA',h(JSON.stringify(target)),'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
