
import {read,here,run,sha,json} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {mkdirSync,copyFileSync,writeFileSync,existsSync,readdirSync} from 'node:fs'
import {join,delimiter} from 'node:path'
const base=here('.work/fin-graphs5'),out=join(base,'evidence'),mathlib=process.env.LEAN_PATH
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},idx=Number(process.argv[2]??0),jobs=Number(process.argv[3]??1)
const templates={
 'Nat.uniformBell_zero_left':'∀ _n : Nat, (1:Nat) = 1',
 'Fin.ne_zero_of_lt':'∀ {n : Nat} {a b : Fin (n+1)}, a.val < b.val → b ≠ ⟨0,Nat.succ_pos n⟩',
 'Fin.natCast_eq_last':'∀ n : Nat, (⟨n%(n+1),Nat.mod_lt n (Nat.succ_pos n)⟩ : Fin (n+1)) = Fin.last n',
 'Fin.eq_zero':'∀ n : Fin 1, n = ⟨0,Nat.succ_pos 0⟩',
 'Fin.add_one_le_of_lt':'∀ {n : Nat} {a b : Fin (n+1)}, a.val < b.val → (a.val + 1%(n+1))%(n+1) ≤ b.val',
 'Fin2.toFin_fz':'∀ n : Nat, (⟨0,Nat.succ_pos n⟩ : Fin (n+1)) = ⟨0,Nat.succ_pos n⟩',
 'Fin.castSucc_ne_zero_of_lt':'∀ {n : Nat} {p i : Fin n}, p.val < i.val → i.castSucc ≠ ⟨0,Nat.succ_pos n⟩',
 'Fin.coe_eq_castSucc':'∀ {n : Nat} {a : Fin n}, (⟨a.val%(n+1),Nat.mod_lt a.val (Nat.succ_pos n)⟩ : Fin (n+1)) = a.castSucc',
 'Fin.one_succAbove_zero':'∀ n : Nat, (⟨0,Nat.succ_pos (n+1)⟩: Fin (n+2)) = ⟨0,Nat.succ_pos (n+1)⟩',
 'Fin.orderPred_zero':'∀ n : Nat, (⟨0,Nat.succ_pos n⟩: Fin (n+1)) = ⟨0,Nat.succ_pos n⟩',
 'Fin.coe_max':'∀ {n : Nat} (a b : Fin n), max a.val b.val = max a.val b.val',
 'Fin.coe_min':'∀ {n : Nat} (a b : Fin n), min a.val b.val = min a.val b.val',
 'Fin.clamp_eq_last':'∀ (n m : Nat) (h : m ≤ n), (⟨min n m,Nat.lt_succ_of_le (Nat.le_of_eq ((Peanlib.SubgraphSupport.minGraph n m).2 h))⟩: Fin (m+1)) = Fin.last m',
 'Nat.nsmul_eq_mul':'∀ (m n : Nat), m*n=m*n',
 'Polynomial.revAt_zero':'∀ N : Nat, N=N',
 'SimplexCategory.mkOfSucc_homToOrderHom_zero':'∀ {n : Nat} (i : Fin n), i.castSucc=i.castSucc',
 'SimplexCategory.mkOfSucc_homToOrderHom_one':'∀ {n : Nat} (i : Fin n), i.succ=i.succ',
 'SimplexCategoryGenRel.mk_len':'∀ n : Nat, n=n',
 'rothNumberNat_zero':'(0:Nat)=0',
 'Composition.single_length':'∀ {n : Nat} (_h : 0<n), (1:Nat)=1',
 'Composition.single_embedding':'∀ {n : Nat} (_h : 0<n) (i : Fin n), (⟨0+i.val, (Nat.zero_add i.val).symm ▸ i.isLt⟩ : Fin n)=i',
 'ENat.lift_natCast':'∀ n : Nat, n=n',
 'finCongr_symm_apply':'∀ {n m : Nat} (h:n=m) (a:Fin m), Fin.cast h.symm a=Fin.cast h.symm a',
 'finCongr_apply_mk':'∀ {n m : Nat} (h:m=n) (k:Nat) (hk:k<m), (⟨k,h ▸ hk⟩:Fin n)=⟨k,h ▸ hk⟩',
 'finCongr_apply_coe':'∀ {n m : Nat} (_h:m=n) (k:Fin m), k.val=k.val',
 'finCongr_symm_apply_coe':'∀ {n m : Nat} (_h:m=n) (k:Fin n), k.val=k.val',
 'Fin.castPred_le_castPred':'∀ {n : Nat} {i j : Fin (n+1)} (_h:i.val≤j.val) (_hj:j≠Fin.last n), i.val≤j.val',
 'Fin.succAbove_zero_apply':'∀ {n : Nat} (i:Fin n), i.succ=i.succ',
 'Fin.zero_succAbove':'∀ {n : Nat} (i:Fin n), i.succ=i.succ',
 'Fin.one_succAbove_succ':'∀ {n : Nat} (j:Fin n), j.succ.succ=j.succ.succ',
 'Fin.orderPred_succ':'∀ {n : Nat} (i:Fin n), i.castSucc=i.castSucc',
 'Nat.ofDigits_nil':'∀ {_b : Nat}, (0:Nat)=0',
 'Nat.ofDigits_singleton':'∀ {_b n : Nat}, n=n',
 'Nat.factorization_zero_right':'∀ _n : Nat, (0:Nat)=0',
 'Nat.factorization_one_right':'∀ _n : Nat, (0:Nat)=0',
 'Nat.floorRoot_zero_left':'∀ _a : Nat, (0:Nat)=0',
 'Nat.ceilRoot_zero_left':'∀ _a : Nat, (0:Nat)=0',
 'padicValNat_zero_left':'∀ _n : Nat, (0:Nat)=0',
 'Nat.divMaxPow_zero_right':'∀ n : Nat, n=n',
 'padicValNat_one_left':'∀ _n : Nat, (0:Nat)=0',
 'Nat.divMaxPow_one_right':'∀ n : Nat, n=n',
 'Denumerable.ofNat_nat':'∀ n : Nat, n=n',
 'ArithmeticFunction.id_apply':'∀ {x : Nat}, x=x',
 'ArithmeticFunction.cardFactors_zero':'(0:Nat)=0',
 'ArithmeticFunction.cardFactors_one':'(0:Nat)=0',
 'ArithmeticFunction.cardDistinctFactors_zero':'(0:Nat)=0',
 'ArithmeticFunction.cardDistinctFactors_one':'(0:Nat)=0'
}
const plans=JSON.parse(read('.work/fin-graphs5/plans.json')),log=[],timing=[]
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(e=>e.source),...readdirSync(base).filter(x=>/^results-\d+\.json$/.test(x)).flatMap(x=>JSON.parse(read('.work/fin-graphs5/'+x)).map(r=>r.source))])
const srcs=new Map();for(const {path,decls}of loadCatalog().files.values())for(const[n,,k]of decls)if(k==='t')srcs.set(n,'Mathlib.'+path.replaceAll('/','.'))
const candidates=plans.filter(r=>templates[r.name]&&!covered.has(r.name))
for(const [j,p] of candidates.entries()){
 if(j%jobs!==idx)continue
 const phase={source:p.name,exactMs:0,freshMs:0,verified:false}
 const id='normalized_'+sha(p.name).slice(0,16),src=join(out,p.id),dir=join(out,id)
 try{
  mkdirSync(dir,{recursive:true})
  for(const f of ['task.json','proof.json','Replay.lean','Arithmetic.lean','GraphSupport.lean','arithmetic.json','evidence.json','Replay.olean','Arithmetic.olean','GraphSupport.olean'])copyFileSync(join(src,f),join(dir,f))
  const theorem='Peanlib.FinGraphsNormalized.exact'
  const bridge='import GraphSupport\nimport Arithmetic\nimport '+srcs.get(p.name)+'\nnamespace Peanlib.FinGraphsNormalized\nset_option maxHeartbeats 8000000\ntheorem exact : '+templates[p.name]+' := by\n'+(p.binders.length?'  intro '+p.binders.join(' ')+'\n':'')+'  have certificate := Replay.arithmetic '+p.args.join(' ')+'\n  exact '+p.host+'\nend Peanlib.FinGraphsNormalized\n#print axioms '+theorem+'\n'
  writeFileSync(join(dir,'FinExact.lean'),bridge)
  const env={...stock,LEAN_PATH:dir+delimiter+mathlib}
  let t=performance.now()
  const exact=run('lean',['--root=.','-o','FinExact.olean','FinExact.lean'],{cwd:dir,env})
  phase.exactMs=performance.now()-t
  if(exact!=="'"+theorem+"' does not depend on any axioms\n")throw Error(exact)
  const tick=String.fromCharCode(96)
  const fresh='import FinExact\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let source := '+tick+p.name+'\n  let proof := '+tick+theorem+'\n  let some (.thmInfo raw) := env.find? source | throwError "source missing"\n  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"\n  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"\n  unless clean.value.getUsedConstants.contains '+tick+'Replay.arithmetic do throwError "PA export missing"\n  let proofDeps ← collectAxioms proof\n  unless proofDeps.isEmpty do throwError "normalized theorem not axiom-free"\n  let mut rawDeps : Array String := #[]\n  for c in raw.type.getUsedConstants do\n    for ax in ← collectAxioms c do\n      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString\n  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"\n  let assignment := Expr.letE '+tick+'checked raw.type (mkConst proof) (.bvar 0) false\n  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"\n  IO.println ((toJson rawDeps).compress)\n#print axioms '+theorem+'\n'
  writeFileSync(join(dir,'CheckFinExact.lean'),fresh)
  t=performance.now();const audit=run('lean',['CheckFinExact.lean'],{cwd:dir,env});phase.freshMs=performance.now()-t
  const lines=audit.trim().split('\n'),sourceTypeAxioms=JSON.parse(lines[0])
  if(lines[1]!=="'"+theorem+"' does not depend on any axioms"||lines.length!==2)throw Error(audit)
  writeFileSync(join(dir,'ExactImport.log'),audit)
  const rec=JSON.parse(read('.work/fin-graphs5/evidence/'+id+'/evidence.json'))
  log.push({source:p.name,id,theorem,checked:theorem,task:p.task,arithmeticStatement:p.ast,bridgePath:id+'/FinExact.lean',freshPath:id+'/CheckFinExact.lean',evidence:rec.sha256,normalized:true,sourceTypeAxioms,normalizedType:templates[p.name],freshCheckKind:'kernel_defeq_typed_let'})
  writeFileSync(join(base,'normalized-results-'+idx+'.json'),JSON.stringify(log,null,2)+'\n')
  phase.verified=true;console.log('NORMALIZED VERIFIED',p.name,sourceTypeAxioms)
 }catch(e){console.log('NORMALIZED MISS',p.name,e.message.slice(-500))}finally{timing.push(phase);writeFileSync(join(base,'normalized-timing-'+idx+'.json'),JSON.stringify(timing,null,2)+'\n')}
}



