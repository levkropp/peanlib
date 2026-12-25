import {json,read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync,existsSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/nnrat-complete'),version=process.argv[2]??'v1',cohort='nnrat-complete-'+version,dst=here('.work/nnrat-complete-release-'+version,'survey',cohort)
if(existsSync(dst))throw Error('use fresh packet version');mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^corrected-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/nnrat-complete/'+f)))
const excluded=new Set(process.argv.slice(3).flatMap(v=>json('.work/nnrat-complete-release-'+v+'/ledger.json').entries.map(e=>e.source))),seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(excluded.has(r.source))continue;if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/'+cohort+'/evidence/'+r.id,br='survey/'+cohort+'/evidence/'+r.bridgePath,fr='survey/'+cohort+'/evidence/'+r.freshPath,report='survey/'+cohort+'/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','GraphSupport.lean',...(r.ratCoreSupport?['NNRatCoreSupport.lean']:[]),...(r.ratOrderSupport?['NNRatIntegerSupport.lean','NNRatOrderSupport.lean']:[]),...(r.ratInvSupport?['NNRatInverseSupport.lean']:[]),...(r.ratLiftSupport?['NNRatLiftSupport.lean']:[]),...(r.ratNormSupport?['NNRatNormalizeSupport.lean','NNRatSignedNormalizeSupport.lean']:[]),...(r.ratProductSupport?['NNRatProductSupport.lean']:[]),...(r.ratAddSupport?['NNRatAdditionSupport.lean']:[]),...(r.ratDivisionSupport?['NNRatDivisionSupport.lean']:[]),...(r.ratDivisionExtra?['NNRatDivisionExtras.lean']:[]),...(r.ratSubSupport?['NNRatSubSupport.lean']:[]),...(r.ratCeilSupport?['NNRatCeilSupport.lean']:[]),r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=json('.work/nnrat-complete/evidence/'+r.id+'/evidence.json'),hash=p=>sha(read('.work/nnrat-complete/evidence/'+p)),bridgeSHA256=hash(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:r.source.startsWith('Rat.')?'signed-rational-coordinate-graph':'nonnegative-rational-coordinate-graph',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphSupport.lean',sha256:hash(r.id+'/GraphSupport.lean'),axioms:[]},...['NNRatCoreSupport','NNRatIntegerSupport','NNRatOrderSupport','NNRatInverseSupport','NNRatLiftSupport','NNRatNormalizeSupport','NNRatSignedNormalizeSupport','NNRatProductSupport','NNRatAdditionSupport','NNRatDivisionSupport','NNRatDivisionExtras','NNRatSubSupport','NNRatCeilSupport'].filter((_,i)=>[r.ratCoreSupport,r.ratOrderSupport,r.ratOrderSupport,r.ratInvSupport,r.ratLiftSupport,r.ratNormSupport,r.ratNormSupport,r.ratProductSupport,r.ratAddSupport,r.ratDivisionSupport,r.ratDivisionExtra,r.ratSubSupport,r.ratCeilSupport][i]).map(n=>({path:src+'/'+n+'.lean',sha256:hash(r.id+'/'+n+'.lean'),axioms:[]}))],paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:hash(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:hash(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+String.fromCharCode(10))
for(const f of readdirSync(here('survey/nnrat-complete')).filter(f=>/\.mjs$|\.lean$|README.md$/.test(f)))copyFileSync(here('survey/nnrat-complete/'+f),join(dst,f))
console.log(entries.length,'verified source slots;',new Set(entries.map(e=>e.paCertificate.task_sha256)).size,'distinct PA tasks')





