import fs from 'node:fs'
import crypto from 'node:crypto'
import {normalizedTypeForDeclaration,auditExactMode} from '../../../peanlib-release-cloud/tools/scope-coverage.mjs'
const pick=process.argv[2];if(!pick)throw Error('usage original.source')
const work='.work/fin-insert-interval',src='survey/cloud-fin-insert-interval-plan',base='survey/cloud-fin-insert-interval-exact-'+pick.replaceAll('.','_').toLowerCase(),ev=base+'/evidence',gen=base+'/generator'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
fs.mkdirSync(ev,{recursive:true});fs.mkdirSync(gen,{recursive:true})
const recfiles=['task.json','proof.json','Replay.lean','evidence.json','FinTableBase.lean','FinTableBase.log','FinTupleIndex.lean','FinTupleIndex.log','FinTupleInsert.lean','FinTupleInsert.log','FinTupleCons.lean','FinTupleCons.log','FinTuplePartitions.lean','FinTuplePartitions.log','FinTupleInjective.lean','FinTupleInjective.log','FinTupleOrder.lean','FinTupleOrder.log','InsertIntervalPort.lean','InsertIntervalPort.log','RawTypeAudit.lean','RawTypeAudit.log','GroupedFreshRaw.lean','GroupedFreshRaw.log','GroupedFreshNormalized.lean','GroupedFreshNormalized.log','Replay.stock.log','Arithmetic.lean','Arithmetic.stock.log','arithmetic.json','StockPA.log']
for(const f of recfiles)if(fs.existsSync(work+'/'+f))fs.copyFileSync(work+'/'+f,ev+'/'+f)
for(const f of ['InsertIntervalPort.lean','cases.json','prepare-audit.py','package.mjs','pinned-reuse.json'])fs.copyFileSync(src+'/'+f,gen+'/'+f)
const rec=JSON.parse(read(ev+'/evidence.json')),task=JSON.parse(read(ev+'/task.json')),rows=JSON.parse(read(src+'/cases.json')).filter(r=>r.source===pick)
if(rows.length!==1)throw Error('unknown source')
const deps=new Map(read(ev+'/RawTypeAudit.log').trim().split('\n').filter(s=>s.startsWith('["')).map(JSON.parse))
const entries=[]
for(const {source,theorem} of rows){
 const ds=deps.get(source);if(!ds)throw Error('missing raw dependencies '+source)
 const mode=ds.length?'Normalized':'Raw',fresh=ev+'/GroupedFresh'+mode+'.lean',log=ev+'/GroupedFresh'+mode+'.log'
 if(!fs.existsSync(log))throw Error('fresh log missing')
 const lines=read(log).trim().split('\n'),ax="'"+theorem+"' does not depend on any axioms",i=lines.indexOf(ax)
 if(i<1||JSON.stringify(JSON.parse(lines[i-1]))!==JSON.stringify(ds))throw Error('fresh proof logs missing '+source)
 const normalizedType=ds.length?normalizedTypeForDeclaration(read(ev+'/InsertIntervalPort.lean'),theorem):null
 const report=ev+'/ExactImport-'+source.replaceAll('.','_')+'.log';fs.writeFileSync(report,lines[i-1]+'\n'+lines[i]+'\n')
 const x={theorem,comparison_path:ev+'/InsertIntervalPort.lean',comparison_sha256:sha(ev+'/InsertIntervalPort.lean'),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:ds,fresh_check_kind:ds.length?'kernel_defeq_typed_let':'raw_source_declaration'}
 if(ds.length){x.normalized=true;x.normalized_type=normalizedType;x.fresh_import_report_path=report;x.fresh_import_report_sha256=sha(report)}
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:ds,encodingRoute:'finite-hole-interval-order-transport-pa',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:ev+'/InsertIntervalPort.lean',bridgeSHA256:sha(ev+'/InsertIntervalPort.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:['Replay.lean','FinTableBase.lean','FinTupleIndex.lean','FinTupleInsert.lean','FinTupleCons.lean','FinTuplePartitions.lean','FinTupleInjective.lean','FinTupleOrder.lean'].filter(f=>fs.existsSync(ev+'/'+f)).map(f=>({path:ev+'/'+f,sha256:sha(ev+'/'+f),axioms:[]})),paCertificate:{evidence_path:ev+'/evidence.json',task_path:ev+'/task.json',proof_path:ev+'/proof.json',replay_path:ev+'/Replay.lean',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:x}}
 if(ds.length){entry.normalized=true;entry.normalizedType=normalizedType}
 auditExactMode(entry,read(ev+'/InsertIntervalPort.lean'),read(fresh),read(report));entries.push(entry)
}
if(entries.length!==1)throw Error('No single complete actual gate')
fs.writeFileSync(base+'/README.md','# Finite vector-cons order relation — exact PA port\n\nThe public immutable PA predecessor-bound receipt supplies verified zero/successor partition and strict comparison transport for every index of the actual finite tuple. A choice-free copy of the dependent Fin.cons computation is used in the normalized source proposition, with full arbitrary carrier, transitive relation and preorder inputs preserved. The original source proposition is independently kernel matched; normalized raw dependencies disclosed, clean saved proof zero axioms, actual PA interpretation/verified roots reached and original source-proof exclusion traverses opaque declarations.\n')
fs.writeFileSync(base+'/scope-evidence-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
console.log('SOURCE PORT',pick,'SHA',sha(base+'/scope-evidence-fragment.json'))
