
import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/nat-prime9'),pkg=here('.work/nat-power-difference-release'),dst=join(pkg,'survey','nat-power-difference')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^div-power-canonical-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/nat-prime9/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/nat-power-difference/evidence/'+r.id,br='survey/nat-power-difference/evidence/'+r.bridgePath,fr='survey/nat-power-difference/evidence/'+r.freshPath,report='survey/nat-power-difference/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','GraphBridge.lean','graph-support.json',r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/nat-prime9/evidence/'+r.id+'/evidence.json')),h=p=>sha(read('.work/nat-prime9/evidence/'+p)),bridgeSHA256=h(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'natural-structural-canonical-graph',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphBridge.lean',sha256:h(r.id+'/GraphBridge.lean'),axioms:[]}],graphSupport:JSON.parse(read('.work/nat-prime9/evidence/'+r.id+'/graph-support.json')),
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:h(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:h(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const [x,y]of [['Scan.lean','Scan.lean'],['names.txt','source-candidates.txt'],['signature.mjs','signature.mjs'],['specialize-div-power.mjs','specialize-div-power.mjs'],['helpers-div-power.mjs','helpers-div-power.mjs'],['sample.mjs','sample.mjs'],['candidates.ndjson','candidates.ndjson'],['plans-div-power.json','plans-div-power.json'],['plan-div-power.mjs','plan-div-power.mjs'],['worker-div-power.mjs','worker-div-power.mjs'],['../nat-struct7/canonical-bridge.mjs','canonical-bridge.mjs'],['exact-div-power.mjs','exact-div-power.mjs'],['package-div-power.mjs','package.mjs'],['README-div-power.md','README.md']])copyFileSync(join(base,x),join(dst,y))
console.log(entries.length,'verified structural source slots')

