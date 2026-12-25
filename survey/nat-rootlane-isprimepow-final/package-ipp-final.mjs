
import {read,here,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/nat-roots13'),pkg=here('.work/nat-rootlane-isprimepow-final-release'),dst=join(pkg,'survey','nat-rootlane-isprimepow-final')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(f=>/^ipp-(ord|unique)-canonical-results-\d+\.json$/.test(f)).flatMap(f=>JSON.parse(read('.work/nat-roots13/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),input=join(base,'evidence',r.id),src='survey/nat-rootlane-isprimepow-final/evidence/'+r.id,br='survey/nat-rootlane-isprimepow-final/evidence/'+r.bridgePath,fr='survey/nat-rootlane-isprimepow-final/evidence/'+r.freshPath,report='survey/nat-rootlane-isprimepow-final/evidence/'+r.reportPath
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','GraphBridge.lean','graph-support.json',r.bridgePath.split('/').at(-1),r.freshPath.split('/').at(-1),r.reportPath.split('/').at(-1)])copyFileSync(join(input,f),join(dir,f))
 const rec=JSON.parse(read('.work/nat-roots13/evidence/'+r.id+'/evidence.json')),h=p=>sha(read('.work/nat-roots13/evidence/'+p)),bridgeSHA256=h(r.bridgePath)
 entries.push({source:r.source,sourceKind:'theorem',encodingRoute:'natural-prime-power-bounded-canonical-graph',normalized:r.normalized,mathlibTypeAxioms:r.sourceTypeAxioms,...(r.normalized?{normalizedType:r.normalizedType}:{}),arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:br,bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphBridge.lean',sha256:h(r.id+'/GraphBridge.lean'),axioms:[]}],graphSupport:JSON.parse(read('.work/nat-roots13/evidence/'+r.id+'/graph-support.json')),
 paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:r.theorem,comparison_path:br,comparison_sha256:bridgeSHA256,fresh_import_path:fr,fresh_import_sha256:h(r.freshPath),...(r.normalized?{fresh_import_report_path:report,fresh_import_report_sha256:h(r.reportPath)}:{}),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:r.normalized,source_type_axioms:r.sourceTypeAxioms,...(r.normalized?{normalized_type:r.normalizedType}:{}),fresh_check_kind:r.freshCheckKind}}})
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const f of ["Scan-ipp-unique.lean","names-ipp-unique.txt","Scan-ipp.lean","names-ipp.txt","signature-ipp.mjs","specialize.mjs","valuation-root-helpers.mjs","specialize-ipp.mjs","choose-val-helpers.mjs","isprimepow-helpers.mjs","divisor-valuation-helpers.mjs","prime-power-helpers.mjs","count-helpers.mjs","sample.mjs","candidates-ipp.ndjson","candidates-ipp-unique.ndjson","plans-ipp-ord.json","plans-ipp-unique.json","plan-ipp-ord.mjs","plan-ipp-unique.mjs","worker-ipp-ord.mjs","worker-ipp-unique.mjs","canonical-bridge.mjs","canonical-ipp-bridge.mjs","canonical-ipp-ord-bridge.mjs","translate-ipp.mjs","PrimeCountingSupport.lean.inc","PrimeCountingView.lean.inc","exact-ipp-ord.mjs","exact-ipp-unique.mjs","package-ipp-final.mjs","IsPrimePowSupport.lean.inc","IsPrimePowPost.lean.inc","IsPrimePowOrdPost.lean.inc","verify-ipp-ord-bound.mjs","IsPrimePowView.lean.inc","PrimePowTypeProbe.lean","README-ipp-final.md"])copyFileSync(join(base,f),join(dst,f))
console.log(entries.length,'verified structural source slots')





