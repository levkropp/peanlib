import fs from 'node:fs'
import crypto from 'node:crypto'
import {normalizedTypeForDeclaration,auditExactMode} from '../../../peanlib-release-cloud/tools/scope-coverage.mjs'
const pick=process.argv[2];if(!pick)throw Error('usage original.source')
const work='.work/pow-cast',src='survey/cloud-power-cast-plan',base='survey/cloud-power-cast-exact-'+pick.replaceAll('.','_').replaceAll("'",'_prime').toLowerCase(),ev=base+'/evidence',gen=base+'/generator'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex'),logicalSha=p=>crypto.createHash('sha256').update(read(p).replaceAll('\r\n','\n')).digest('hex')
fs.mkdirSync(ev,{recursive:true});fs.mkdirSync(gen,{recursive:true})
const recfiles=['task.json','proof.json','Replay.lean','evidence.json','GroupedPort.lean','GroupedPort.log','CastMapPrimePort.lean','CastMapPrimePort.log','IntCastArithmeticPort.lean','IntCastArithmeticPort.log','PowerCastPort.lean','PowerCastPort.log','RawTypeAudit.lean','RawTypeAudit.log','GroupedFreshRaw.lean','GroupedFreshRaw.log','GroupedFreshNormalized.lean','GroupedFreshNormalized.log','Replay.stock.log','Arithmetic.lean','Arithmetic.stock.log','arithmetic.json','StockPA.log']
for(const f of recfiles)if(fs.existsSync(work+'/'+f))fs.copyFileSync(work+'/'+f,ev+'/'+f)
for(const f of ['PowerCastPort.lean','CastMapPrimePort.lean','IntCastArithmeticPort.lean','cases.json','prepare-audit.py','package.mjs','pinned-reuse.json'])fs.copyFileSync(src+'/'+f,gen+'/'+f)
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
 const normalizedType=ds.length?normalizedTypeForDeclaration(read(ev+'/PowerCastPort.lean'),theorem):null
 const report=ev+'/ExactImport-'+source.replaceAll('.','_').replaceAll("'",'_prime')+'.log';fs.writeFileSync(report,lines[i-1]+'\n'+lines[i]+'\n')
 const x={theorem,comparison_path:ev+'/PowerCastPort.lean',comparison_sha256:sha(ev+'/PowerCastPort.lean'),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:ds,fresh_check_kind:ds.length?'kernel_defeq_typed_let':'raw_source_declaration'}
 if(ds.length){x.normalized=true;x.normalized_type=normalizedType;x.fresh_import_report_path=report;x.fresh_import_report_sha256=sha(report)}
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:ds,encodingRoute:'finite-power-association-cast-pa-invariant',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:ev+'/PowerCastPort.lean',bridgeSHA256:sha(ev+'/PowerCastPort.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:['Replay.lean','GroupedPort.lean','CastMapPrimePort.lean','IntCastArithmeticPort.lean'].filter(f=>fs.existsSync(ev+'/'+f)).map(f=>({path:ev+'/'+f,sha256:logicalSha(ev+'/'+f),axioms:[]})),paCertificate:{evidence_path:ev+'/evidence.json',task_path:ev+'/task.json',proof_path:ev+'/proof.json',replay_path:ev+'/Replay.lean',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:x}}
 if(ds.length){entry.normalized=true;entry.normalizedType=normalizedType}
 auditExactMode(entry,read(ev+'/PowerCastPort.lean'),read(fresh),read(report));entries.push(entry)
}
if(entries.length!==1)throw Error('No single complete actual gate')
fs.writeFileSync(base+'/README.md',"# Finite power association and casts via PA finite-prefix arithmetic \u2014 exact port\n\nComplete original arbitrary multiplicative, independent power-association and ring carrier hypotheses are preserved. Checked PA finite predecessor/invariant transport proves exponent arithmetic and power recurrence, then generic supplied class laws transport those finite scalar computations. No specialization or arbitrary carrier PA encoding is claimed. Exact original source types are independently audited, with actual PA verified roots, opaque source-proof exclusion, and zero saved theorem axioms.\n")
fs.writeFileSync(base+'/scope-evidence-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
console.log('SOURCE PORT',pick,'SHA',sha(base+'/scope-evidence-fragment.json'))
