
import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/fin-gcd6'),pkg=here('.work/fin-gcd6-corrected-release'),dst=join(pkg,'survey','fin-auto-arithmetic')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^corrected-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/fin-gcd6/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/fin-auto-arithmetic/evidence/'+r.id,br='survey/fin-auto-arithmetic/evidence/'+r.bridgePath,fr='survey/fin-auto-arithmetic/evidence/'+r.freshPath,report='survey/fin-auto-arithmetic/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','GraphSupport.lean',r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/fin-gcd6/evidence/'+r.id+'/evidence.json')),hash=p=>sha(read('.work/fin-gcd6/evidence/'+p)),bridgeSHA256=hash(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'finite-natural-automatic-normalized-arithmetic',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphSupport.lean',sha256:hash(r.id+'/GraphSupport.lean'),axioms:[]}],
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:hash(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:hash(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const [x,y]of [['FinScan.lean','FinScan.lean'],['names.txt','source-candidates.txt'],['signature.mjs','signature.mjs'],['specialize.mjs','specialize.mjs'],['plan.mjs','plan.mjs'],['worker.mjs','worker.mjs'],['recheck.mjs','recheck.mjs'],['package.mjs','package.mjs'],['GraphSupport.lean','GraphSupport.lean'],['README.md','README.md']])copyFileSync(join(base,x),join(dst,y))
console.log(entries.length,'verified source slots;',new Set(entries.map(e=>e.paCertificate.task_sha256)).size,'distinct PA tasks')

