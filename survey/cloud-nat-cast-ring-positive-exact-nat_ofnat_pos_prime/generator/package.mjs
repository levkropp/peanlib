import fs from 'node:fs'
import crypto from 'node:crypto'
import {normalizedTypeForDeclaration,auditExactMode} from '../../../peanlib-release-cloud/tools/scope-coverage.mjs'
const pick=process.argv[2];if(!pick)throw Error('usage original.source')
const work='.work/nat-cast-ring-positive',src='survey/cloud-nat-cast-ring-positive-plan',base='survey/cloud-nat-cast-ring-positive-exact-'+pick.replaceAll('.','_').replaceAll("'",'_prime').toLowerCase(),ev=base+'/evidence',gen=base+'/generator'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
fs.mkdirSync(ev,{recursive:true});fs.mkdirSync(gen,{recursive:true})
const recfiles=['task.json','proof.json','Replay.lean','evidence.json','GroupedPort.lean','GroupedPort.log','NatCastOrderPort.lean','NatCastOrderPort.log','CastRingPositivePort.lean','CastRingPositivePort.log','RawTypeAudit.lean','RawTypeAudit.log','GroupedFreshRaw.lean','GroupedFreshRaw.log','GroupedFreshNormalized.lean','GroupedFreshNormalized.log','Replay.stock.log','Arithmetic.lean','Arithmetic.stock.log','arithmetic.json','StockPA.log']
for(const f of recfiles)if(fs.existsSync(work+'/'+f))fs.copyFileSync(work+'/'+f,ev+'/'+f)
for(const f of ['CastRingPositivePort.lean','NatCastOrderPort.lean','cases.json','prepare-audit.py','package.mjs','pinned-reuse.json'])fs.copyFileSync(src+'/'+f,gen+'/'+f)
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
 const normalizedType=ds.length?normalizedTypeForDeclaration(read(ev+'/CastRingPositivePort.lean'),theorem):null
 const report=ev+'/ExactImport-'+source.replaceAll('.','_').replaceAll("'",'_prime')+'.log';fs.writeFileSync(report,lines[i-1]+'\n'+lines[i]+'\n')
 const x={theorem,comparison_path:ev+'/CastRingPositivePort.lean',comparison_sha256:sha(ev+'/CastRingPositivePort.lean'),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:ds,fresh_check_kind:ds.length?'kernel_defeq_typed_let':'raw_source_declaration'}
 if(ds.length){x.normalized=true;x.normalized_type=normalizedType;x.fresh_import_report_path=report;x.fresh_import_report_sha256=sha(report)}
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:ds,encodingRoute:'nat-cast-ordered-ring-positivity-pa',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:ev+'/CastRingPositivePort.lean',bridgeSHA256:sha(ev+'/CastRingPositivePort.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:['Replay.lean','GroupedPort.lean','NatCastOrderPort.lean'].filter(f=>fs.existsSync(ev+'/'+f)).map(f=>({path:ev+'/'+f,sha256:sha(ev+'/'+f),axioms:[]})),paCertificate:{evidence_path:ev+'/evidence.json',task_path:ev+'/task.json',proof_path:ev+'/proof.json',replay_path:ev+'/Replay.lean',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:x}}
 if(ds.length){entry.normalized=true;entry.normalizedType=normalizedType}
 auditExactMode(entry,read(ev+'/CastRingPositivePort.lean'),read(fresh),read(report));entries.push(entry)
}
if(entries.length!==1)throw Error('No single complete actual gate')
fs.writeFileSync(base+'/README.md',"# Natural-cast positivity in ordered rings \u2014 exact PA port\n\nComplete original supplied semiring, partial order, positivity and numeral assumptions are preserved. The prior actual checked PA finite-prefix monotonicity and cast positivity proof are used, with the original ordered-ring class projections. Each source is independently raw audited and kernel checked at its full original type; actual PA roots and zero saved axioms required, original proof excluded transitively.\n")
fs.writeFileSync(base+'/scope-evidence-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
console.log('SOURCE PORT',pick,'SHA',sha(base+'/scope-evidence-fragment.json'))
