
import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/nat-struct7'),pkg=here('.work/nat-structural-more-release'),dst=join(pkg,'survey','nat-structural-more')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^more-canonical-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/nat-struct7/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/nat-structural-more/evidence/'+r.id,br='survey/nat-structural-more/evidence/'+r.bridgePath,fr='survey/nat-structural-more/evidence/'+r.freshPath,report='survey/nat-structural-more/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','GraphBridge.lean','graph-support.json',r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/nat-struct7/evidence/'+r.id+'/evidence.json')),h=p=>sha(read('.work/nat-struct7/evidence/'+p)),bridgeSHA256=h(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'natural-structural-canonical-graph',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphBridge.lean',sha256:h(r.id+'/GraphBridge.lean'),axioms:[]}],graphSupport:JSON.parse(read('.work/nat-struct7/evidence/'+r.id+'/graph-support.json')),
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:h(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:h(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const [x,y]of [['FinScan.lean','Scan.lean'],['names.txt','source-candidates.txt'],['signature.mjs','signature.mjs'],['specialize.mjs','specialize.mjs'],['plan.mjs','plan.mjs'],['worker.mjs','worker.mjs'],['canonical-bridge.mjs','canonical-bridge.mjs'],['canonical-exact.mjs','canonical-exact.mjs'],['package-more.mjs','package.mjs'],['helpers-more.mjs','helpers-more.mjs'],['specialize-more.mjs','specialize-more.mjs'],['plan-more.mjs','plan-more.mjs'],['worker-more.mjs','worker-more.mjs'],['canonical-more-exact.mjs','canonical-more-exact.mjs'],['plans-more.json','plans-more.json'],['helpers.mjs','helpers.mjs'],['plan-extra.mjs','plan-extra.mjs'],['plan-binomial.mjs','plan-binomial.mjs'],['worker-extra.mjs','worker-extra.mjs'],['worker-binomial.mjs','worker-binomial.mjs'],['canonical-extra-exact.mjs','canonical-extra-exact.mjs'],['canonical-binomial-exact.mjs','canonical-binomial-exact.mjs'],['plans-extra.json','plans-extra.json'],['plans-binomial.json','plans-binomial.json'],['README-more.md','README.md']])copyFileSync(join(base,x),join(dst,y))
console.log(entries.length,'verified structural source slots')

