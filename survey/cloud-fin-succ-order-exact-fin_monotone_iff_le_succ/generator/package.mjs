import fs from 'node:fs'
import crypto from 'node:crypto'
import {normalizedTypeForDeclaration,auditExactMode} from '../../../peanlib-release-cloud/tools/scope-coverage.mjs'
const pick=process.argv[2]; if(!pick)throw Error('Supply exactly one source name')
const work='.work/fin-succ-partition',src='survey/cloud-fin-succ-partition-plan',base='survey/cloud-fin-succ-order-exact-'+pick.replaceAll('.','_').toLowerCase(),ev=base+'/evidence',gen=base+'/generator'
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
fs.mkdirSync(ev,{recursive:true});fs.mkdirSync(gen,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','GroupedPort.lean','GroupedPort.log','RawTypeAudit.lean','RawTypeAudit.log','GroupedFreshNormalized.lean','GroupedFreshNormalized.log','Replay.stock.log'])if(fs.existsSync(work+'/'+f))fs.copyFileSync(work+'/'+f,ev+'/'+f)
for(const f of ['plan.mjs','GroupedPort.lean','cases.json','prepare-audit.py','package.mjs'])fs.copyFileSync(src+'/'+f,gen+'/'+f)
fs.copyFileSync('.work/StockPA.log',ev+'/StockPA.log')
const rec=JSON.parse(read(ev+'/evidence.json')),task=JSON.parse(read(ev+'/task.json')),rows=JSON.parse(read(src+'/cases.json')).filter(r=>r.source===pick); if(rows.length!==1)throw Error('Unrecognized source '+pick)
const deps=new Map(read(ev+'/RawTypeAudit.log').trim().split('\n').filter(s=>s.startsWith('["')).map(JSON.parse))
const entries=[]
for(const {source,theorem} of rows){
 const ds=deps.get(source);if(!ds)throw Error('missing raw dependencies '+source)
 const mode=ds.length?'Normalized':'Raw',fresh=ev+'/GroupedFresh'+mode+'.lean',log=ev+'/GroupedFresh'+mode+'.log'
 if(!fs.existsSync(log))continue
 const lines=read(log).trim().split('\n'),ax="'"+theorem+"' does not depend on any axioms",i=lines.indexOf(ax)
 if(i<1||JSON.stringify(JSON.parse(lines[i-1]))!==JSON.stringify(ds))throw Error('fresh proof logs missing '+source)
 const normalizedType=ds.length?normalizedTypeForDeclaration(read(ev+'/GroupedPort.lean'),theorem):null
 const report=ev+'/ExactImport-'+source.replaceAll('.','_')+'.log';fs.writeFileSync(report,lines[i-1]+'\n'+lines[i]+'\n')
 const x={theorem,comparison_path:ev+'/GroupedPort.lean',comparison_sha256:sha(ev+'/GroupedPort.lean'),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:ds,fresh_check_kind:ds.length?'kernel_defeq_typed_let':'raw_source_declaration',fresh_import_report_path:report,fresh_import_report_sha256:sha(report)}
 if(ds.length){x.normalized=true;x.normalized_type=normalizedType}
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:ds,encodingRoute:'finite-successor-predecessor-and-adjacent-relation-pa',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:ev+'/GroupedPort.lean',bridgeSHA256:sha(ev+'/GroupedPort.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:ev+'/Replay.lean',sha256:sha(ev+'/Replay.lean'),axioms:[]}],paCertificate:{evidence_path:ev+'/evidence.json',task_path:ev+'/task.json',proof_path:ev+'/proof.json',replay_path:ev+'/Replay.lean',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:x}}
 if(ds.length){entry.normalized=true;entry.normalizedType=normalizedType}
 auditExactMode(entry,read(ev+'/GroupedPort.lean'),read(fresh),read(report));entries.push(entry)
}
if(entries.length!==1)throw Error('Missing one complete actual source gate')
fs.writeFileSync(base+'/README.md','# Finite successor and adjacent order — exact PA ports\n\nThe independently certified PA predecessor bound states that a successor below the successor of a bound has its predecessor below that bound. This is applied to zero/successor partition and to every adjacent edge of a finite index chain; arbitrary transitive relation and arbitrary supplied preorder are preserved exactly, with no specialization. All whole original source types are independently fresh kernel compared (raw declaration or explicit normalized typed let), and saved zero axioms, actual Replay.exportedNegative and Replay.verified reach and opaque source-proof exclusion are enforced.\n')
fs.writeFileSync(base+'/scope-evidence-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
console.log('SOURCE PORTS',entries.map(e=>e.source),'SHA',sha(base+'/scope-evidence-fragment.json'))
