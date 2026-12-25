
import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/nat-minfac12'),pkg=here('.work/nat-minfac-third-release'),dst=join(pkg,'survey','nat-minfac-third')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^third-canonical-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/nat-minfac12/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/nat-minfac-third/evidence/'+r.id,br='survey/nat-minfac-third/evidence/'+r.bridgePath,fr='survey/nat-minfac-third/evidence/'+r.freshPath,report='survey/nat-minfac-third/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','GraphBridge.lean','graph-support.json',r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/nat-minfac12/evidence/'+r.id+'/evidence.json')),h=p=>sha(read('.work/nat-minfac12/evidence/'+p)),bridgeSHA256=h(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'natural-minimum-factor-canonical-graph',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphBridge.lean',sha256:h(r.id+'/GraphBridge.lean'),axioms:[]}],graphSupport:JSON.parse(read('.work/nat-minfac12/evidence/'+r.id+'/graph-support.json')),
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:h(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:h(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const [x,y]of [['Scan.lean','Scan.lean'],['names.txt','source-candidates.txt'],['signature.mjs','signature.mjs'],['specialize.mjs','specialize.mjs'],['../nat-factorization11/factorization-helpers.mjs','factorization-helpers.mjs'],['minfac-helpers.mjs','minfac-helpers.mjs'],['minfac-mixed.mjs','minfac-mixed.mjs'],['all-helpers.mjs','all-helpers.mjs'],['MinFacSupport.lean.inc','MinFacSupport.lean.inc'],['MinFacRelation.lean.inc','MinFacRelation.lean.inc'],['sample.mjs','sample.mjs'],['candidates.ndjson','candidates.ndjson'],['plans-third.json','plans-third.json'],['plan-third.mjs','plan-third.mjs'],['worker-third.mjs','worker-third.mjs'],['canonical-bridge.mjs','canonical-bridge.mjs'],['translate.mjs','translate.mjs'],['../nat-valuation10/CleanView.lean','CleanView.lean'],['../nat-valuation10/Spec.lean','Spec.lean'],['../nat-valuation10/ValueComparison.lean','ValueComparison.lean'],['../nat-valuation10/PrimeDecision.lean','PrimeDecision.lean'],['../nat-valuation10/FactorView.lean','FactorView.lean'],['../nat-factorization11/FactorComparison.lean','FactorComparison.lean'],['exact-third.mjs','exact-third.mjs'],['package-third.mjs','package.mjs'],['README.md','README.md']])copyFileSync(join(base,x),join(dst,y))
console.log(entries.length,'verified structural source slots')




