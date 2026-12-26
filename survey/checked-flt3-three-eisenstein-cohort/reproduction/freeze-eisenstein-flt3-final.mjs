import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join,basename} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/eisenstein-gcd-formal'),native=resolve('.work/eisenstein-final-native-probe'),out=resolve('.work/eisenstein-final-release'),prefix='survey/checked-flt3-three-eisenstein-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'final-dag-plan.json'),'utf8'));assert.ok(plan.final,'Need rendered exact final DAG')
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true})
const index={},formalSupport=[],linkedList=[]
const ren=k=>k==='final'?'terminal':k
const checkLog=(path,ns,decls)=>{const s=read(path,'utf8');assert.ok(!/depends on axioms:/.test(s),path);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),path+' missing actual '+d);return s}
for(const [key,v] of Object.entries(plan)){
 const k=ren(key),dir='components/'+k,p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')
 mkdir(join(dest,dir),{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
 for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
 let linked=key==='euclid'?dir+'/Replay.lean':v.module+'.lean'
 if(key!=='euclid')copy(join(src,v.module+'.lean'),join(dest,linked))
 assert.ok(exists(join(src,v.module+'.olean')),'missing actual linked compiled object '+v.module)
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'))
 linkedList.push(linked)
 let f=JSON.parse(raw(dir+'/task.json'))[1],g=f
 const deps=v.deps.map(ren)
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' exact antecedent mismatch '+d);g=g[2]}
 const replay=raw(dir+'/Replay.lean').toString('utf8'),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path:loc(dir+'/task.json'),task_sha256:sha(dir+'/task.json'),proof_path:loc(dir+'/proof.json'),proof_sha256:sha(dir+'/proof.json'),replay_path:loc(dir+'/Replay.lean'),replay_sha256:sha(dir+'/Replay.lean'),evidence_path:loc(dir+'/evidence.json'),receiptSchema:rec.receiptSchema,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
  assert.ok(exists(join(src,v.formal+'.olean')),'missing actual formal compilation '+v.formal)
  checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])
  copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
  if(key!=='final')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}
const target=index.terminal.dischargedFormula
assert.deepEqual(target,['all',['all',['all',['imp',['not',['=', ['v',2],0]],['imp',['not',['=', ['v',1],0]],['imp',['not',['=', ['v',0],0]],['not',['=',['+',['*',['*',['v',2],['v',2]],['v',2]],['*',['*',['v',1],['v',1]],['v',1]]],['*',['*',['v',0],['v',0]],['v',0]]]]]]]]]])
write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='EisensteinFLTThreeFormal.lean',audit='EisensteinFLTThreeFormal.audit.txt',ns='Peanlib.EisensteinFLTThreeFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:formalSupport}
const checked=validateComposedCertificate(cert,{readText:p=>read(resolve(out,p),'utf8')})
assert.deepEqual(checked.target,target)
for(const f of ['FLT3FinalExact.lean','FLT3FinalFresh.lean','FLT3FinalExact.audit.txt','FLT3FinalFresh.audit.txt'])copy(join(native,f),join(dest,'native',f))
checkLog(join(native,'FLT3FinalExact.audit.txt'),'Peanlib.FLT3FinalExact',['exact'])
checkLog(join(native,'FLT3FinalFresh.audit.txt'),'Peanlib.FLT3FinalExact',['exact'])
const fAudit=read(join(native,'FLT3FinalFresh.audit.txt'),'utf8');assert.ok(fAudit.includes('opaque-inclusive transitive dependency audit: source absent; PA export reached'));assert.ok(fAudit.includes('raw source type dependencies: [propext]'));assert.ok(fAudit.includes('fresh raw typed assignment accepted; source theorem absent transitively'))
const rawAxioms=['propext'],normalizedType=normalizedTypeForDeclaration(raw('native/FLT3FinalExact.lean').toString('utf8'),'Peanlib.FLT3FinalExact.exact')
cert.exact_comparison_status='scope_exact_import_verified';cert.exact_comparison_test_axioms=[]
cert.exact_import={theorem:'Peanlib.FLT3FinalExact.exact',comparison_path:loc('native/FLT3FinalExact.lean'),comparison_sha256:sha('native/FLT3FinalExact.lean'),fresh_import_path:loc('native/FLT3FinalFresh.lean'),fresh_import_sha256:sha('native/FLT3FinalFresh.lean'),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,normalized_type:normalizedType,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:rawAxioms}
const entry={source:'fermatLastTheoremThree',sourceKind:'theorem',normalized:true,normalizedType,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-v3-closed-pa-eisenstein-generalized-infinite-descent-fermat-exponent-three',bridge:'Peanlib.FLT3FinalExact.exact',bridgeFile:loc('native/FLT3FinalExact.lean'),bridgeSHA256:sha('native/FLT3FinalExact.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...linkedList,formal,...formalSupport.map(f=>f.path.slice(prefix.length+1))].map(p=>({path:loc(p),sha256:sha(p),axioms:[]})),paCertificate:cert}
auditExactMode(entry,raw('native/FLT3FinalExact.lean').toString('utf8'),raw('native/FLT3FinalFresh.lean').toString('utf8'),undefined)
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[entry]},null,2)+'\n')
write(join(dest,'README.md'),'# Complete Fermat exponent three, closed PA arithmetization\n\nThe actual original pinned Mathlib theorem fermatLastTheoremThree has a complete unconditional stock-kernel-checked Peano Arithmetic proof through explicit signed-coordinate Eisenstein arithmetic, Euclidean norm/GCD/Bézout, λ residue divisibility, coprime cube factorization, rotation and reduced factor equation, unit-sign reduction, strictly decreasing natural norm and ordinary PA strong induction. All linked canonical checked receipts and prior formal PA derivation modules retain exact bytes. The final theorem is not a conditional or assumed algebraic result. Independent native full original type kernel-defeq and fresh raw typed let assignment check the entire original source proposition. Raw nominal FermatLastTheoremFor has propext in its type dependency closure, but the definitionally equal saved Nat-power theorem has zero axioms. Opaque-inclusive dependency traversal excludes the original source proof and requires every actual PA component and formal derivation in the complete DAG. No claim for other Fermat exponents.\n')
// Preserve the source-only generation recipes, transitive local imports, and exact renderer.
const recipes=join(dest,'reproduction');mkdir(recipes,{recursive:true})
const queue=['eisenstein-descent-singles-v3.mjs','eisenstein-descent-split-v3.mjs','eisenstein-descent-bundles-v3.mjs','eisenstein-flt3-final-projection-v3.mjs','eisenstein-flt3-bridge-v3.mjs','eisenstein-cubeg-all-v3.mjs','render-eisenstein-final-dag.py','render-eisenstein-gcd.py','freeze-eisenstein-flt3-final.mjs']
const visited=new Set()
while(queue.length){const f=queue.pop();if(visited.has(f))continue;visited.add(f);const p=resolve('.work',f);assert.ok(exists(p),'missing recipe '+f);const text=read(p,'utf8');copy(p,join(recipes,f));for(const m of text.matchAll(/['"]\.\/([A-Za-z0-9_.-]+\.mjs)['"]/g))if(exists(resolve('.work',m[1])))queue.push(m[1])}
write(join(recipes,'README.md'),'Source-only proof engineering recipes. To regenerate tasks copy these scripts into an isolated Peanlib .work directory, preserving relative paths and matching pinned stock toolchain and checker. They use the public tools/calculus.mjs and tools/prover.mjs. Canonical task/proof/Replay/evidence receipts are independently reproducible directly via the official checker. The renderer expects actual checked component directories; consult its explicit path map and copy immutable components accordingly.\n')
console.log('verified strict full composed',checked.ordered,'exact native normalized',entry.source,'component',Object.keys(index).length,'formula SHA',h(JSON.stringify(target)))
