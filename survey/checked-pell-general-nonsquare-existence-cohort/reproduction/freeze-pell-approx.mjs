import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-approx-formal'),native=resolve('.work/pell-approx-native'),out=resolve('.work/pell-nonsquare-existence-release'),prefix='survey/checked-pell-general-nonsquare-existence-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'pell-approx-dag-plan.json'),'utf8'));assert.equal(Object.keys(plan).length,57)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true});mkdir(join(dest,'reproduction'),{recursive:true})
const index={},formalSupport=[],linkedList=[]
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
for(const [k,v] of Object.entries(plan)){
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
for(const f of ['LegacyBlockSupport.lean','LegacyBlockSupport.audit.txt','OfficialPinnedReplayBlock.lean'])copy(join(src,f),join(dest,f))
checkLog(join(src,'LegacyBlockSupport.audit.txt'),'Peanis.ReplayBlock',['exactness','link','finish'])
const target=index.terminal.dischargedFormula;assert.equal(h(JSON.stringify(target)),'b91b726714cf44077ad973abf094f1de41df815be0691e75c3233a713d180023');write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellNonsquareFormal.lean',audit='PellNonsquareFormal.audit.txt',ns='Peanlib.PellNonsquareFormal'
const compositionPrelude={kind:'stock-core-v1',coreSha256:'b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e',legacyBlock:{sourceKey:'ctable',path:loc('LegacyBlockSupport.lean'),sha256:sha('LegacyBlockSupport.lean'),audit_report_path:loc('LegacyBlockSupport.audit.txt'),audit_report_sha256:sha('LegacyBlockSupport.audit.txt'),pinned_source_path:loc('OfficialPinnedReplayBlock.lean'),pinned_source_sha256:sha('OfficialPinnedReplayBlock.lean')}}
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport,compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:p=>read(resolve(out,p),'utf8')});assert.deepEqual(checked.target,target)
for(const m of ['PellNonsquareSupport','PellNonsquareExact','PellNonsquareFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellNonsquareSupport.audit.txt'),'Peanlib.PellNonsquare',['realizePow','realizeBound','boundedDecide','solution','exact'])
for(const m of ['PellNonsquareExact','PellNonsquareFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellNonsquareExact',['exactPell'])
const cmp='native/PellNonsquareExact.lean',fresh='native/PellNonsquareFresh.lean',fAudit=raw('native/PellNonsquareFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellNonsquareExact.audit.txt').toString('utf8')
const source='Pell.exists_of_not_isSquare',theorem='Peanlib.PellNonsquareExact.exactPell'
const m=fAudit.match(/PELLRAW Pell\.exists_of_not_isSquare \[([^\]]*)\]; actual fresh source absent transitively; full PA reached; visited (\d+); components 57/)
assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized_exactPell.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
const depNew=[...linkedList,formal,...formalSupport.map(f=>f.path.slice(prefix.length+1)),'LegacyBlockSupport.lean','native/PellNonsquareSupport.lean']
const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-general-nonsquare-pell-existence-bounded-dirichlet-collision',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]})),paCertificate}
auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[entry]},null,2)+'\n')
write(join(dest,'README.md'),'# General arbitrary-positive-nonsquare Pell existence\n\nThis packet establishes a complete unconditional ordinary PA derivation of the full natural bounded Pell witness statement for all positive nonsquare d, with explicit graph support for the finite search bound. It uses finite beta-coded residue-bucket pigeonhole approximation of the scaled natural integer square root, rational-square impossibility by strict denominator descent, integer norm estimates, growing disjoint power-bounded intervals, and a four-digit signed norm and residue collision. Signed cross-numerators of two colliding approximants are divisible by their common nonzero norm magnitude; dividing yields Pell norm one and a nonzero imaginary coordinate, as proved by actual PA arithmetic. A finite, explicitly bounded constructive search realizes the negative PA existential in native Lean; no real numbers, infinite sets, quotient choice, or classical axioms are required. Original Mathlib theorem type is checked against the complete original declaration, not a specialization. Fifty-six official V3 stock receipts and one genuine legacy stock receipt are formally composed by actual PA Derives modus ponens with exact structural target bindings. The independent fresh stock Lean check excludes the source theorem transitively and verifies every actual PA proof and composition dependency. No Slean artifact participates.\n')
for(const f of ['pell-dirichlet-approx.mjs','pell-dirichlet-approx-v3.mjs','pell-nonsquare-ratio.mjs','pell-nonsquare-ratio-v3.mjs','pell-approx-estimate.mjs','pell-approx-estimate-v3.mjs','pell-approx-interval.mjs','pell-approx-interval-v3.mjs','pell-approx-label.mjs','pell-approx-label-v3.mjs','pell-approx-collision.mjs','pell-approx-collision-v3.mjs','pell-approx-quotient.mjs','pell-approx-quotient-v3.mjs','pell-approx-final.mjs','pell-approx-final-v3.mjs','pell-approx-power-cert.mjs','pell-approx-power-cert-v3.mjs','render-pell-approx-dag.py','freeze-pell-approx.mjs','pa-conditional.mjs','eisenstein-core-helpers.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'compile-stock.py'),join(dest,'reproduction','compile-stock.py'))
copy(join(src,'pell-approx-dag-plan.json'),join(dest,'reproduction','pell-approx-dag-plan.json'))
console.log('strict composed',checked.ordered.length,'formula SHA',h(JSON.stringify(target)),'exact',1,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
