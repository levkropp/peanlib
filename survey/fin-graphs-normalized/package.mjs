import {read,here,json,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync,existsSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/fin-graphs5'),pkg=here('.work/fin-graphs5-normalized-release'),dst=join(pkg,'survey','fin-graphs-normalized')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(s=>/^normalized-(?:retry-|retry2-)?results-\d+\.json$/.test(s)).flatMap(f=>JSON.parse(read('.work/fin-graphs5/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('Duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),int=join(base,'evidence',r.id),src='survey/fin-graphs-normalized/evidence/'+r.id
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','FinExact.lean','CheckFinExact.lean','GraphSupport.lean','ExactImport.log'])copyFileSync(join(int,f),join(dir,f))
 const rec=JSON.parse(read('.work/fin-graphs5/evidence/'+r.id+'/evidence.json'))
 const bridgeSHA256=sha(read('.work/fin-graphs5/evidence/'+r.id+'/FinExact.lean'))
 const freshSHA=sha(read('.work/fin-graphs5/evidence/'+r.id+'/CheckFinExact.lean'))
 entries.push({
  source:r.source,sourceKind:'theorem',...(r.normalized?{normalized:true,mathlibTypeAxioms:r.sourceTypeAxioms,normalizedType:r.normalizedType}:{}),encodingRoute:'finite-natural-operation-graphs',
  arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:src+'/FinExact.lean',bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[{path:src+'/GraphSupport.lean',sha256:sha(read('.work/fin-graphs5/evidence/'+r.id+'/GraphSupport.lean')),axioms:[]}],
  paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{
   theorem:r.theorem,comparison_path:src+'/FinExact.lean',comparison_sha256:bridgeSHA256,fresh_import_path:src+'/CheckFinExact.lean',fresh_import_sha256:freshSHA,kernel:true,fresh_import:true,axioms:[],additional_premises:[],...(r.normalized?{normalized:true,source_type_axioms:r.sourceTypeAxioms,normalized_type:r.normalizedType,fresh_check_kind:r.freshCheckKind,fresh_import_report_path:src+'/ExactImport.log',fresh_import_report_sha256:sha(read('.work/fin-graphs5/evidence/'+r.id+'/ExactImport.log'))}:{fresh_check_kind:"raw_source_declaration"})
  }}
 })
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
for(const [a,b] of [['normalize.mjs','normalize.mjs'],['package-normalized.mjs','package.mjs'],['README-normalized.md','README.md']])copyFileSync(join(base,a),join(dst,b))
console.log(entries.length,'verified exact scope additions in',dst,'distinct proof receipts:',new Set(results.map(x=>x.id)).size)






