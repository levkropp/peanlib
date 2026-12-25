import {read,here,run,sha} from '../../tools/environment.mjs'
import {mkdirSync,copyFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/fin-subgraph4'),out=join(base,'evidence'),mathlib=process.env.LEAN_PATH
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
const templates={
 'subgraph_82cac44da36319aa':'∀ {n : Nat} {j : Fin n} {i : Fin (n+1)} (_hi : i ≠ ⟨0,Nat.succ_pos n⟩), j.val < i.val-1 ↔ j.val+1 < i.val',
 'subgraph_267470fb7962a034':'∀ {n : Nat} {j : Fin n} {i : Fin (n+1)} (_hi : i ≠ ⟨0,Nat.succ_pos n⟩), i.val-1 ≤ j.val ↔ i.val ≤ j.val+1',
 'subgraph_09b8a0dfe8677d5d':'∀ {n : Nat} {a : Fin (n+1)} (_ha : a ≠ ⟨0,Nat.succ_pos n⟩), (⟨a.val-1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩ : Fin (n+1)) = ⟨a.val-1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩',
 'subgraph_5c09ef80d8b93c60':'∀ n : Nat, Fin.last n = Fin.last n',
 'subgraph_beeead4365f30919':'∀ n : Nat, (Fin.last n).rev = ⟨0,Nat.succ_pos n⟩'
}
const plans=JSON.parse(read('.work/fin-subgraph4/plans.json')),log=[]
for(const p of plans.filter(r=>templates[r.id])){
 const id='normalized_'+p.id.slice(9),src=join(out,p.id),dir=join(out,id)
 mkdirSync(dir,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','Arithmetic.lean','SubgraphSupport.lean','arithmetic.json','evidence.json','Replay.olean','Arithmetic.olean','SubgraphSupport.olean'])copyFileSync(join(src,f),join(dir,f))
 const theorem='Peanlib.FinSubgraph.exact_0'
 const bridge=read('.work/fin-subgraph4/evidence/'+p.id+'/FinExact.lean').replace('type_of% @'+p.name,templates[p.id])
 writeFileSync(join(dir,'FinExact.lean'),bridge)
 const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
 try{
  const exact=run('lean',['--root=.','-o','FinExact.olean','FinExact.lean'],{cwd:dir,env})
  if(exact!=="'"+theorem+"' does not depend on any axioms\n")throw Error(exact)
  const fresh='import FinExact\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let source := `'+p.name+'\n  let proof := `'+theorem+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"\n  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "normalized theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"\n  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+theorem+'\n'
  writeFileSync(join(dir,'CheckFinExact.lean'),fresh)
  const audit=run('lean',['CheckFinExact.lean'],{cwd:dir,env})
  const lines=audit.trim().split('\n'),sourceTypeAxioms=JSON.parse(lines[0])
  if(lines[1]!=="'"+theorem+"' does not depend on any axioms"||lines.length!==2)throw Error(audit)
  const rec=JSON.parse(read('.work/fin-subgraph4/evidence/'+id+'/evidence.json'))
  log.push({source:p.name,id,theorem,checked:theorem,task:p.task,arithmeticStatement:p.ast,bridgePath:id+'/FinExact.lean',freshPath:id+'/CheckFinExact.lean',evidence:rec.sha256,normalized:true,sourceTypeAxioms,normalizedType:templates[p.id],freshCheckKind:'kernel_defeq_typed_let'})
  writeFileSync(join(base,'results-normalized-0.json'),JSON.stringify(log,null,2)+'\n')
  console.log('NORMALIZED VERIFIED',p.name,sourceTypeAxioms)
 }catch(e){console.log('NORMALIZED MISS',p.name,e.message.slice(-1200))}
}

