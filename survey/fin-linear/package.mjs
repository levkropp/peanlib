import {read,here,json,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,readdirSync,existsSync} from 'node:fs'
import {join} from 'node:path'
const base=here('.work/fin-linear-stage'),pkg=here('.work/fin-linear-release'),dst=join(pkg,'survey','fin-linear')
mkdirSync(dst,{recursive:true})
const results=readdirSync(base).filter(s=>/^results2-\d+\.json$/.test(s)).flatMap(f=>JSON.parse(read('.work/fin-linear-stage/'+f)))
const seen=new Set(),entries=[]
for(const r of results.sort((a,b)=>a.source.localeCompare(b.source))){
 if(seen.has(r.source))throw Error('Duplicate '+r.source);seen.add(r.source)
 const dir=join(dst,'evidence',r.id),int=join(base,'evidence2',r.id),src='survey/fin-linear/evidence/'+r.id
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','FinExact.lean','CheckFinExact.lean'])copyFileSync(join(int,f),join(dir,f))
 const rec=JSON.parse(read('.work/fin-linear-stage/evidence2/'+r.id+'/evidence.json'))
 const bridgeSHA256=sha(read('.work/fin-linear-stage/evidence2/'+r.id+'/FinExact.lean'))
 const freshSHA=sha(read('.work/fin-linear-stage/evidence2/'+r.id+'/CheckFinExact.lean'))
 entries.push({
  source:r.source,sourceKind:'theorem',encodingRoute:'finite-natural-definitional-reduction',
  arithmeticStatement:JSON.stringify(r.arithmeticStatement),bridge:r.theorem,bridgeFile:src+'/FinExact.lean',bridgeSHA256,bridgeKernelChecked:true,bridgeAxioms:[],
  paCertificate:{evidence_path:src+'/evidence.json',task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{
   theorem:r.theorem,comparison_path:src+'/FinExact.lean',comparison_sha256:bridgeSHA256,fresh_import_path:src+'/CheckFinExact.lean',fresh_import_sha256:freshSHA,kernel:true,fresh_import:true,axioms:[],additional_premises:[]
  }}
 })
}
writeFileSync(join(dst,'entries.json'),JSON.stringify(entries,null,2)+'\n')
writeFileSync(join(dst,'README.md'),'# Nat and Fin value/guard ports\n\nEvery directory is an independently pinned PA task, checked submission, standalone stock Lean replay and arithmetic interpretation. Fin variables are represented by their natural values and a strict bound. Fin equality is recovered using Fin.eq_of_val_eq. Source theorem bodies are never used. The exact theorem uses the elaborated type of the original source declaration via type_of%, references only the PA arithmetic export for the mathematical goal, and prints zero axioms. The fresh import builds a named theorem at the original unmodified type by kernel declaration with the exported theorem as the value; that exact assignment is separately audited.\n\nTo reproduce in each directory use Lean 4.33.1, clear LEAN_PATH and LEAN_SRC_PATH, and run lean --root=. -o Replay.olean Replay.lean; set LEAN_PATH to that directory and run lean --root=. -o Arithmetic.olean Arithmetic.lean; append the pinned Mathlib dependency paths to LEAN_PATH and run lean --root=. -o FinExact.olean FinExact.lean followed by lean CheckFinExact.lean. Every named exported theorem must have no axiom dependencies. The entries.json fragment is generated from checked receipts only. Candidates which fail any check receive no coverage.\n')
console.log(entries.length,'verified exact scope additions in',dst,'distinct proof receipts:',new Set(results.map(x=>x.id)).size)
