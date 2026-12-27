import fs from 'node:fs';import crypto from 'node:crypto';
import {normalizedTypeForDeclaration,auditExactMode} from '../../../peanlib-release-cloud/tools/scope-coverage.mjs';
const src='survey/recovery-sign-power',work='.work/sign-power',base='survey/cloud-sign-power-recovered-exact',ev=base+'/evidence',gen=base+'/generator';
const read=p=>fs.readFileSync(p,'utf8'),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
fs.mkdirSync(ev,{recursive:true});fs.mkdirSync(gen,{recursive:true});
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','FinTableBase.lean','FinTableBase.log','GroupedPort.lean','GroupedPort.log','RawTypeAudit.lean','RawTypeAudit.log','GroupedFreshNormalized.lean','GroupedFreshNormalized.log'])fs.copyFileSync(work+'/'+f,ev+'/'+f)
for(const f of ['plan.mjs','GroupedPort.lean','prepare-audit.py','package.mjs','cases.json','FinTableBase.lean'])fs.copyFileSync(src+'/'+f,gen+'/'+f)
const rec=JSON.parse(read(ev+'/evidence.json')),task=JSON.parse(read(ev+'/task.json')),cases=JSON.parse(read(src+'/cases.json')),deps=Object.fromEntries(read(ev+'/RawTypeAudit.log').split('\n').filter(s=>s.startsWith('["')).map(JSON.parse))
const entries=[]
for(const {source,theorem} of cases){
 const normalized=deps[source].length>0,mode=normalized?'Normalized':'Raw',fresh=ev+'/GroupedFresh'+mode+'.lean',freshlog=ev+'/GroupedFresh'+mode+'.log';
 const logs=read(freshlog).split('\n'),i=logs.indexOf("'"+theorem+"' does not depend on any axioms");if(i<1)throw Error('missing fresh theorem '+source)
 if(JSON.stringify(JSON.parse(logs[i-1]))!==JSON.stringify(deps[source]))throw Error('raw audit mismatch '+source)
 const entry={source,sourceKind:'theorem',mathlibTypeAxioms:deps[source],encodingRoute:'finite-beta-trace-sign-power-parity',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:ev+'/GroupedPort.lean',bridgeSHA256:sha(ev+'/GroupedPort.lean'),bridgeKernelChecked:true,bridgeAxioms:[],
 bridgeDependencies:['Replay.lean','FinTableBase.lean'].map(f=>({path:ev+'/'+f,sha256:sha(ev+'/'+f),axioms:[]})),
 paCertificate:{evidence_path:ev+'/evidence.json',task_path:ev+'/task.json',proof_path:ev+'/proof.json',replay_path:ev+'/Replay.lean',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:ev+'/GroupedPort.lean',comparison_sha256:sha(ev+'/GroupedPort.lean'),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',source_type_axioms:deps[source]}}};
 let report=null;
 if(normalized){const normalizedType=normalizedTypeForDeclaration(read(ev+'/GroupedPort.lean'),theorem);entry.normalized=true;entry.normalizedType=normalizedType;const reportPath=ev+'/ExactImport-'+source.replaceAll('.','_')+'.log';fs.writeFileSync(reportPath,logs[i-1]+'\n'+logs[i]+'\n');report=read(reportPath);Object.assign(entry.paCertificate.exact_import,{normalized:true,normalized_type:normalizedType,fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(reportPath)})}
 auditExactMode(entry,read(ev+'/GroupedPort.lean'),read(fresh),report);entries.push(entry);
}
fs.writeFileSync(base+'/README.md','# SignType powers — stock-verified recovery\n\nActual full PA beta-trace induction proves even and odd natural exponent graph outcomes for all bounded sign codes and every exponent, with the zero base excluded only in the even theorem. The trace uses independent PA beta append and finite state multiplication rules. Native clean power and signed power realize exact graph; signed exponent parity uses natural absolute-value witness including negative odd exponents. Every original pinned source type was separately checked by stock Lean, actual source raw dependencies disclosed, saved theorem zero axioms, fresh kernel conversion typed assignment, opaque-inclusive source exclusion and actual PA negative export/verified reach. New verified recovery, not byte-identical copy of old receipt.\n');
fs.writeFileSync(base+'/scope-evidence-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n')
console.log('SOURCE PORTS',entries.length,'NORMALIZED',entries.filter(e=>e.normalized).length,'SHA',sha(base+'/scope-evidence-fragment.json'))
