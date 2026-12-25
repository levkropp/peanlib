import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync,existsSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/fin-gcd6'),version=process.argv[2]??'v1',cohort=process.argv[3]??'fin-structural',dst=here('.work/fin-structural-release-'+version,'survey',cohort)
if(existsSync(dst))throw Error('use fresh packet version')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^corrected-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/fin-gcd6/'+f)))
const exclude=new Set(process.argv.slice(4).flatMap(v=>JSON.parse(read('.work/fin-structural-release-'+v+'/ledger.json')).entries.map(e=>e.source)));const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(cohort==='fin-pred-hole'&&!r.predSupport)continue; if(exclude.has(r.source))continue; if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/'+cohort+'/evidence/'+r.id,br='survey/'+cohort+'/evidence/'+r.bridgePath,fr='survey/'+cohort+'/evidence/'+r.freshPath,report='survey/'+cohort+'/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','GraphSupport.lean',...(r.aboveSupport?['AboveSupport.lean']:[]),...(r.predSupport?['PredAboveSupport.lean']:[]),...(r.castSubSupport?['CastSubSupport.lean']:[]),...(r.subCastBound?['SubCastBound.lean']:[]),r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/fin-gcd6/evidence/'+r.id+'/evidence.json')),hash=p=>sha(read('.work/fin-gcd6/evidence/'+p)),bridgeSHA256=hash(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'finite-natural-structural-normalized-arithmetic',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphSupport.lean',sha256:hash(r.id+'/GraphSupport.lean'),axioms:[]},...(r.aboveSupport?[{path:src+'/AboveSupport.lean',sha256:hash(r.id+'/AboveSupport.lean'),axioms:[]}]:[]),...(r.predSupport?[{path:src+'/PredAboveSupport.lean',sha256:hash(r.id+'/PredAboveSupport.lean'),axioms:[]}]:[]),...(r.castSubSupport?[{path:src+'/CastSubSupport.lean',sha256:hash(r.id+'/CastSubSupport.lean'),axioms:[]}]:[]),...(r.subCastBound?[{path:src+'/SubCastBound.lean',sha256:hash(r.id+'/SubCastBound.lean'),axioms:[]}]:[])],
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:hash(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:hash(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const f of ['FinScan.lean','AboveSupport.lean','PredAboveSupport.lean','plan-above.mjs','plan-pred.mjs','plan-pred-extra.mjs','plan-modular.mjs','plan-composition.mjs','plan-parity.mjs','plan-surjective.mjs','plan-endpoints.mjs','plan-endpoint-aliases.mjs','plan-pred-zero.mjs','plan-order-above.mjs','plan-pred-left.mjs','plan-top.mjs','plan-modrev.mjs','plan-addite.mjs','plan-numeral.mjs','plan-numeral-order.mjs','plan-subcast.mjs','plan-sub-aliases.mjs','plan-holes-composed.mjs','plan-rev-pred.mjs','plan-revmod.mjs','plan-hole-left.mjs','plan-subpred-ge.mjs','plan-num-cast.mjs','plan-succnum.mjs','plan-covby.mjs','plan-tail-simple.mjs','plan-subone-ite.mjs','plan-pred-ite.mjs','plan-substep.mjs','plan-succ-castadd.mjs','SubCastBound.lean','plan-holeexists.mjs','plan-cast-simple.mjs','plan-cast-sub.mjs','CastSubSupport.lean','signature.mjs','specialize.mjs','plan-first.mjs','plan.mjs','worker.mjs','package.mjs','GraphSupport.lean','README.md'])copyFileSync(here('survey/fin-structural/'+f),join(dst,f))
copyFileSync(join(base,'names.txt'),join(dst,'source-candidates.txt'))
console.log(entries.length,'verified source slots;',new Set(entries.map(e=>e.paCertificate.task_sha256)).size,'distinct PA tasks',dst)









