import {readFileSync as read,writeFileSync as write,copyFileSync as copy,mkdirSync as mkdir,existsSync as exists} from 'node:fs'
import {createHash} from 'node:crypto'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
import {validateComposedCertificate,classifyStockPrelude} from '../tools/composed-certificate.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs'
const src=resolve('.work/pell-generator-formal'),native=resolve('.work/pell-generator-native'),out=resolve('.work/pell-generator-release'),prefix='survey/checked-pell-generator-characterization-cohort',dest=resolve(out,prefix)
const plan=JSON.parse(read(join(src,'pell-generator-dag-plan.json'),'utf8'));assert.ok(plan.terminal)
const h=x=>createHash('sha256').update(x).digest('hex'),raw=p=>read(resolve(dest,p)),sha=p=>h(raw(p)),loc=p=>prefix+'/'+p
mkdir(dest,{recursive:true});mkdir(join(dest,'components'),{recursive:true});mkdir(join(dest,'native'),{recursive:true});mkdir(join(dest,'reproduction'),{recursive:true})
const roots={}
for(const [p,r] of [
 ['checked-pell-general-invariants-cohort','pell-general-seven-release'],
 ['checked-pell-general-power-cohort','pell-general-power-release'],
 ['checked-pell-general-zpower-cohort','pell-general-zpower-release'],
 ['checked-pell-fundamental-order-cohort','pell-fundamental-release'],
 ['checked-pell-fundamental-inverse-cohort','pell-fundamental-inverse-release'],
 ['checked-pell-fundamental-generation-cohort','pell-fundamental-generation-release'],
 ['checked-pell-positive-variant-cohort','pell-positive-variant-release'],
 ['checked-pell-full-signed-generation-cohort','pell-full-signed-generation-release'],
 ['checked-pell-fundamental-monotonic-cohort','pell-fundamental-monotonic-release'],
 ['checked-pell-general-nonsquare-existence-cohort','pell-nonsquare-existence-release'],
 ['checked-pell-fundamental-existence-cohort','pell-minimum-existence-release']
])roots['survey/'+p+'/']=resolve('.work',r)
roots[prefix+'/']=out
const readPath=p=>{const k=Object.keys(roots).find(x=>p.startsWith(x));assert.ok(k,p);return resolve(roots[k],p)}
const readCombined=p=>read(readPath(p),'utf8')
const entry=r=>JSON.parse(read(resolve('.work',r,'scope-evidence-fragment.json'),'utf8')).entries[0]
const sig=entry('pell-full-signed-generation-release'),min=entry('pell-minimum-existence-release'),mono=entry('pell-fundamental-monotonic-release'),zp=entry('pell-general-zpower-release')
const sCert=sig.paCertificate,mCert=min.paCertificate,mnCert=mono.paCertificate
for(const c of [sCert,mCert,mnCert])assert.equal(h(read(readPath(c.component_index_path))),c.component_index_sha256)
const oldS=JSON.parse(readCombined(sCert.component_index_path)),oldM=JSON.parse(readCombined(mCert.component_index_path)),oldMono=JSON.parse(readCombined(mnCert.component_index_path))
const renameS=k=>k==='natfinal'?'final':k==='terminal'?'scomplete':k
const prior={}
for(const [k,v] of Object.entries(oldS))prior[renameS(k)]={...v,dependencyKeys:v.dependencyKeys.map(renameS)}
for(const [k,v] of Object.entries(oldM))prior['a'+k]={...v,dependencyKeys:v.dependencyKeys.map(x=>'a'+x)}
for(const k of ['mnonneg','zx'])prior[k]={...oldMono[k],dependencyKeys:oldMono[k].dependencyKeys.map(renameS)}
const formalSupport=[...sCert.formal_support_files,{path:sCert.formal_derivation_file,sha256:sCert.formal_derivation_sha256},
 ...mnCert.formal_support_files.filter(x=>/PellFundMonotonicNatNonnegFormal\.lean$|PellZPowerXFormal\.lean$/.test(x.path)),
 ...mCert.formal_support_files.filter(x=>!x.path.endsWith('PellApproxCcollisionFormal.lean')),{path:mCert.formal_derivation_file,sha256:mCert.formal_derivation_sha256}]
for(const f of formalSupport)assert.equal(h(read(readPath(f.path))),f.sha256)
const index={},linkedList=[]
const checkLog=(p,ns,decls)=>{const s=read(p,'utf8');assert.ok(!/depends on axioms:/.test(s),p);for(const d of decls)assert.ok(s.includes("'"+ns+'.'+d+"' does not depend on any axioms"),p+' missing actual '+d);return s}
for(const [k,v] of Object.entries(plan)){
 const linked=v.module+'.lean';assert.ok(exists(join(src,v.module+'.olean')),v.module)
 checkLog(join(src,v.module+'.audit.txt'),v.module,['verified','paProof','paSound','paConsistent','exportedNegative','exported'])
 if(v.formal){assert.ok(exists(join(src,v.formal+'.olean')),v.formal);checkLog(join(src,v.formal+'.audit.txt'),'Peanlib.'+v.formal,['fullDerivation','fullPA','fullTargetExact','exportedNegative'])}
 if(prior[k]){
   index[k]=prior[k];assert.deepEqual(index[k].dependencyKeys,v.deps)
   if(k==='adduplicate'){
     copy(join(src,linked),join(dest,linked));copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'))
     index[k].linked_path=loc(linked);index[k].linked_sha256=sha(linked);linkedList.push(linked)
   }else assert.equal(h(read(join(src,linked))),index[k].linked_sha256,k+' prior linked bytes changed')
   if(k==='accollision'){
      copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
      formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
   }
   continue
 }
 const p=resolve(v.path),rec=JSON.parse(read(join(p,'evidence.json'),'utf8'))
 let task_path,proof_path,replay_path,evidence_path
 if(k==='fundorder'){
   const f=JSON.parse(read(resolve('.work/pell-fundamental-release','scope-evidence-fragment.json'),'utf8')).entries.find(x=>x.source==='Pell.IsFundamental.subsingleton').paCertificate
   ;({task_path,proof_path,replay_path,evidence_path}=f)
   for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(h(read(readPath(f[a+'_path']))),rec.sha256[a])
 }else{
   if(k==='gnegz'){assert.equal(rec.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(rec.receiptSchema,undefined)}else{assert.equal(rec.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')}
   const dir='components/'+k;mkdir(join(dest,dir),{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])copy(join(p,f),join(dest,dir,f))
   for(const [a,b] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(dir+'/'+b),rec.sha256[a])
   ;[task_path,proof_path,replay_path,evidence_path]=['task.json','proof.json','Replay.lean','evidence.json'].map(f=>loc(dir+'/'+f))
 }
 copy(join(src,linked),join(dest,linked));copy(join(src,v.module+'.audit.txt'),join(dest,v.module+'.audit.txt'));linkedList.push(linked)
 let f=JSON.parse(readCombined(task_path))[1],g=f;const deps=v.deps
 for(const d of deps){assert.equal(g[0],'imp');assert.deepEqual(g[1],index[d].dischargedFormula,k+' actual antecedent mismatch '+d);g=g[2]}
 const replay=readCombined(replay_path),pre=replay.slice(0,replay.indexOf('namespace Replay'))
 index[k]={task_path,task_sha256:rec.sha256.task,proof_path,proof_sha256:rec.sha256.proof,replay_path,replay_sha256:rec.sha256.replay,evidence_path,receiptSchema:rec.receiptSchema??null,checkerRevision:rec.peanis,producerCommand:rec.verification.producerCommand,zero_axiom_declarations:rec.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(linked),sharedPreludeSha256:h(pre),receiptPreludeSha256:h(pre),sharedCoreSha256:h(classifyStockPrelude(pre).core),conditionalFormula:f,dependencyKeys:deps,leadingUniversalsBeforePremises:0,dischargedFormula:g}
 if(v.formal){
  copy(join(src,v.formal+'.lean'),join(dest,v.formal+'.lean'));copy(join(src,v.formal+'.audit.txt'),join(dest,v.formal+'.audit.txt'))
  if(k!=='terminal')formalSupport.push({path:loc(v.formal+'.lean'),sha256:sha(v.formal+'.lean')})
 }
}
const distinct=[...new Map(formalSupport.map(x=>[x.path,x])).values()]
const target=index.terminal.dischargedFormula;write(join(dest,'component-index.json'),JSON.stringify(index,null,2)+'\n')
const ti=index.terminal,formal='PellGeneratorFormal.lean',audit='PellGeneratorFormal.audit.txt',ns='Peanlib.PellGeneratorFormal'
const cert={evidence_path:ti.evidence_path,task_path:ti.task_path,proof_path:ti.proof_path,replay_path:ti.replay_path,task_sha256:ti.task_sha256,proof_sha256:ti.proof_sha256,replay_sha256:ti.replay_sha256,zero_axiom_declarations:ti.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha('component-index.json'),composedArithmeticStatement:target,formal_derivation_file:loc(formal),formal_derivation_sha256:sha(formal),formal_derivation:ns+'.fullDerivation',formal_negative_export:ns+'.exportedNegative',formal_derivation_report_path:loc(audit),formal_derivation_report_sha256:sha(audit),formal_support_files:distinct,compositionPrelude:sCert.compositionPrelude}
const checked=validateComposedCertificate(cert,{readText:readCombined});assert.deepEqual(checked.target,target)
for(const m of ['PellGeneratorSupport','PellGeneratorExact','PellGeneratorFresh'])for(const ext of ['.lean','.audit.txt'])copy(join(native,m+ext),join(dest,'native',m+ext))
checkLog(join(native,'PellGeneratorSupport.audit.txt'),'Peanlib.PellGenerator',['genFromNative','fromGen','toGen','genIff','unique','existsUnique'])
for(const m of ['PellGeneratorExact','PellGeneratorFresh'])checkLog(join(native,m+'.audit.txt'),'Peanlib.PellGeneratorExact',['exactIff','exactUnique'])
const cmp='native/PellGeneratorExact.lean',fresh='native/PellGeneratorFresh.lean',fAudit=raw('native/PellGeneratorFresh.audit.txt').toString('utf8'),cText=raw(cmp).toString('utf8'),fText=raw(fresh).toString('utf8'),nativeLog=raw('native/PellGeneratorExact.audit.txt').toString('utf8')
const depsPrior=[...new Map([...sig.bridgeDependencies,...min.bridgeDependencies.filter(x=>!x.path.endsWith('/PellApproxCcollisionFormal.lean')&&!x.path.endsWith('/checked-pell-general-nonsquare-existence-cohort/Replay.lean')&&!x.path.endsWith('/PellNonsquareFormal.lean')),...zp.bridgeDependencies,...mono.bridgeDependencies.filter(x=>x.path.endsWith('/PellFundMonotonicNatNonnegFormal.lean')||x.path.endsWith('/PellZPowerXFormal.lean')||x.path.endsWith('/PellZPowerXLinked.lean')||x.path.endsWith('/PellFundMonotonicNatNonnegLinked.lean'))].map(x=>[x.path,x])).values()]
for(const p of depsPrior)assert.equal(h(read(readPath(p.path))),p.sha256)
const depNew=[...linkedList,formal,...distinct.filter(f=>f.path.startsWith(prefix+'/')).map(f=>f.path.slice(prefix.length+1)),'native/PellGeneratorSupport.lean']
const entries=[]
for(const [source,n] of [['Pell.pos_generator_iff_fundamental','exactIff'],['Pell.existsUnique_pos_generator','exactUnique']]){
 const theorem='Peanlib.PellGeneratorExact.'+n,m=fAudit.match(new RegExp('PELLRAW '+source.replace(/\./g,'\\.')+' \\[([^\\]]*)\\]; actual fresh source absent transitively; full PA reached; visited (\\d+); components '+Object.keys(plan).length))
 assert.ok(m,source);const rawAxioms=m[1].split(',').map(x=>x.trim()).filter(Boolean);assert.ok(nativeLog.includes('exact original type: '+source))
 const norm=normalizedTypeForDeclaration(cText,theorem),rp='native/ExactImportNormalized_'+n+'.log';write(join(dest,rp),JSON.stringify(rawAxioms)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
 const paCertificate={...cert,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:loc(cmp),comparison_sha256:sha(cmp),fresh_import_path:loc(fresh),fresh_import_sha256:sha(fresh),fresh_import_report_path:loc(rp),fresh_import_report_sha256:sha(rp),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:rawAxioms,normalized_type:norm,fresh_check_kind:'kernel_defeq_typed_let'}}
 const entry={source,sourceKind:'theorem',normalized:true,normalizedType:norm,mathlibTypeAxioms:rawAxioms,arithmeticStatement:JSON.stringify(target),encodingRoute:'checked-stock-mixed-closed-pa-general-pell-unique-positive-generator-characterization',bridge:theorem,bridgeFile:loc(cmp),bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...depsPrior,...depNew.map(x=>({path:loc(x),sha256:sha(x),axioms:[]}))],paCertificate}
 auditExactMode(entry,cText,fText,raw(rp).toString('utf8'));entries.push(entry);console.log('actual exact',source,'raw',rawAxioms,'visited',m[2])
}
write(join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
write(join(dest,'README.md'),'# Complete positive Pell generator characterizations\n\nOrdinary PA proves that every positive signed generator of all Pell solutions is fundamental: a nonzero signed exponent producing any competitor with real coordinate greater than one must have real-coordinate magnitude at least that of the generator, by explicit checked power recurrence and sign branches. Conversely the already-certified full bounded signed generation property of a fundamental solution yields actual signed exponent graph witnesses with either sign. Two positive generators coincide by the PA minimum-coordinate uniqueness. The prior general nonsquare bounded existence and PA least-number proof give complete bounded unique positive generator existence. This is a single formal closed PA derivation over the canonical previously pinned shared stock Replay core. The old general existence anchor is an exact deterministic linked namespace copy; all source theorem propositions retain their complete original Mathlib signed exponent and uniqueness content. All native proof exports and independent fresh source typed assignments are zero axioms; actual original proof dependencies are excluded transitively.\n')
for(const f of ['pell-generator.mjs','pell-generator-v3.mjs','render-pell-generator-dag.py','freeze-pell-generator.mjs'])copy(resolve('.work',f),join(dest,'reproduction',f))
copy(join(src,'compile-stock.py'),join(dest,'reproduction','compile-stock.py'))
copy(join(src,'pell-generator-dag-plan.json'),join(dest,'reproduction','pell-generator-dag-plan.json'))
console.log('strict composed',checked.ordered.length,'formula SHA',h(JSON.stringify(target)),'exact',entries.length,'manifest',h(read(join(out,'scope-evidence-fragment.json'))))
