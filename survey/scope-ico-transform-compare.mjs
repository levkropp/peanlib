// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','transforms')
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Mathlib.Data.List.Range\nimport Arithmetic') + '\n' + read('survey/ScopeIcoTransforms.lean.inc')
const cases = [
['append','List.Ico.append_consecutive','∀ {n m l : Nat}, n ≤ m → m ≤ l → List.Ico n m ++ List.Ico m l = List.Ico n l',`
theorem exact_append {n m l : Nat} (h : n ≤ m) (k : m ≤ l) : List.Ico n m ++ List.Ico m l = List.Ico n l := by
  have p := Replay.arithmetic n m l (m-n) (l-m) (l-n) (subGraph n m) (subGraph m l) (subGraph n l) h k
  have b : n + (m-n) = m := (subGraph n m).1 h
  change List.range' n (m-n) ++ List.range' m (l-m) = List.range' n (l-n)
  calc
    _ = List.range' n (m-n) ++ List.range' (n+(m-n)) (l-m) := congrArg (fun x => List.range' n (m-n) ++ List.range' x (l-m)) b.symm
    _ = List.range' n ((m-n)+(l-m)) := rangeAppend n (m-n) (l-m)
    _ = _ := congrArg (List.range' n ·) p.1`],
['succ_top','List.Ico.succ_top','∀ {n m : Nat}, n ≤ m → List.Ico n (m+1) = List.Ico n m ++ [m]',`
theorem exact_succ_top {n m : Nat} (h : n ≤ m) : List.Ico n (m+1) = List.Ico n m ++ [m] := by
  have p := Replay.arithmetic n m (m-n) (m+1-n) (subGraph n m) (subGraph n (m+1)) h
  change List.range' n (m+1-n) = List.range' n (m-n) ++ [m]
  calc
    _ = List.range' n ((m-n)+1) := congrArg (List.range' n ·) p.1.symm
    _ = List.range' n (m-n) ++ List.range' (n+(m-n)) 1 := (rangeAppend n (m-n) 1).symm
    _ = _ := congrArg (fun x => List.range' n (m-n) ++ [x]) p.2`],
['eq_cons','List.Ico.eq_cons','∀ {n m : Nat}, n < m → List.Ico n m = n :: List.Ico (n+1) m',`
theorem exact_eq_cons {n m : Nat} (h : n < m) : List.Ico n m = n :: List.Ico (n+1) m := by
  have p := Replay.arithmetic n m (m-n) (m-(n+1)) (subGraph n m) (subGraph (n+1) m) h
  change List.range' n (m-n) = n :: List.range' (n+1) (m-(n+1))
  exact congrArg (List.range' n ·) p.1`],
['pred_singleton','List.Ico.pred_singleton','∀ {m : Nat}, 0 < m → List.Ico (m-1) m = [m-1]',`
theorem exact_pred_singleton {m : Nat} (h : 0 < m) : List.Ico (m-1) m = [m-1] := by
  have p := Replay.arithmetic m (m-1) (m-(m-1)) (subGraph 1 m) (subGraph (m-1) m) h
  change List.range' (m-1) (m-(m-1)) = [m-1]
  exact congrArg (List.range' (m-1) ·) p`],
['map_add','List.Ico.map_add','(n m k : Nat) → (List.Ico n m).map (k + ·) = List.Ico (n+k) (m+k)',`
theorem exact_map_add (n m k : Nat) : (List.Ico n m).map (k + ·) = List.Ico (n+k) (m+k) := by
  let f := fun x : Nat => k+x
  have p := Replay.arithmetic n m k (m-n) ((m+k)-(n+k)) (subGraph n m) (subGraph (n+k) (m+k))
  apply listExt
  · exact (mapLen f (List.Ico n m)).trans ((icoLength n m).trans (p.1.trans (icoLength (n+k) (m+k)).symm))
  · intro i hi hj
    have hi' : i < (List.Ico n m).length := (mapLen f (List.Ico n m)) ▸ hi
    rw [mapIndex f (List.Ico n m) i hi hi', icoIndex n m i hi', icoIndex (n+k) (m+k) i hj]
    exact p.2 i ((icoLength n m) ▸ hi')`],
['map_sub','List.Ico.map_sub','(n m k : Nat) → k ≤ n → ((List.Ico n m).map fun x => x-k) = List.Ico (n-k) (m-k)',`
theorem exact_map_sub (n m k : Nat) (h : k ≤ n) : ((List.Ico n m).map fun x => x-k) = List.Ico (n-k) (m-k) := by
  let f := fun x : Nat => x-k
  have p := Replay.arithmetic n m k (m-n) ((m-k)-(n-k)) (n-k) (m-k) (subGraph n m) (subGraph k n) (subGraph k m) (subGraph (n-k) (m-k)) h
  apply listExt
  · exact (mapLen f (List.Ico n m)).trans ((icoLength n m).trans (p.1.trans (icoLength (n-k) (m-k)).symm))
  · intro i hi hj
    have hi' : i < (List.Ico n m).length := (mapLen f (List.Ico n m)) ▸ hi
    rw [mapIndex f (List.Ico n m) i hi hi', icoIndex n m i hi', icoIndex (n-k) (m-k) i hj]
    exact p.2 i ((icoLength n m) ▸ hi') ((n+i)-k) (subGraph k (n+i))`],
['zero_bot','List.Ico.zero_bot','(n : Nat) → List.Ico 0 n = List.range n',`
theorem exact_zero_bot (n : Nat) : List.Ico 0 n = List.range n := by
  have p := Replay.arithmetic n (n-0) (subGraph 0 n)
  change List.range' 0 (n-0) = List.range n
  exact (congrArg (List.range' 0 ·) p).trans List.range_eq_range'.symm`],
['range_zero_step',"List.range'_0","(a b : Nat) → List.range' a b 0 = List.replicate b a",`
theorem exact_range_zero_step (a b : Nat) : List.range' a b 0 = List.replicate b a := by
  apply listExt
  · exact List.length_range'.trans (replicateLen a b).symm
  · intro i hi hj
    rw [rangeStrideIndex a b 0 i hi, replicateIndex a b i hj]
    exact Replay.arithmetic a b i ((List.length_range' : (List.range' a b 0).length = b) ▸ hi)`],
['range_one_step',"List.getElem_range'_1","∀ {n m : Nat} (i) (H : i < (List.range' n m).length), (List.range' n m)[i] = n+i",`
theorem exact_range_one_step {n m : Nat} (i : Nat) (H : i < (List.range' n m).length) : (List.range' n m)[i] = n+i :=
  (rangeStrideIndex n m 1 i H).trans (Replay.arithmetic n m i ((List.length_range' : (List.range' n m).length = m) ▸ H))`],
['range_left_le',"List.left_le_of_mem_range'","∀ {a b s x : Nat}, x ∈ List.range' a b s → a ≤ x",`
theorem exact_range_left_le {a b s x : Nat} (h : x ∈ List.range' a b s) : a ≤ x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have p := Replay.arithmetic a b s i ((List.length_range' : (List.range' a b s).length = b) ▸ hi)
  exact ((rangeStrideIndex a b s i hi).symm.trans he) ▸ p`],
['chain_succ','List.Ico.isChain_succ','(n m : Nat) → List.IsChain (fun a b => b = Nat.succ a) (List.Ico n m)',`
theorem exact_chain_succ (n m : Nat) : List.IsChain (fun a b => b = Nat.succ a) (List.Ico n m) := by
  apply chainFromIndex
  intro i hi hj
  rw [icoIndex n m i hi, icoIndex n m (i+1) hj]
  exact Replay.arithmetic n (m-n) i ((icoLength n m) ▸ hj)`]
]
// Use a literal type as well as direct source type reflection in fresh import.
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}, mathlib=environment(checkout(),false)
const catalogue=loadCatalog(),entries=[]
for(const [key,source,type,proof] of selected){
  const id=(key.startsWith('range_')?'scope_':'scope_ico_')+key,dir=join(stage,id),name='Peanlib.ScopeIco.exact_'+key,sourceName=source
  const comparison=host+'\nnamespace Peanlib.ScopeIco\n'+proof+'\nend Peanlib.ScopeIco\n#print axioms '+name+'\n'
  const fresh='import FiniteExact\nexample : '+type+' := '+name+'\n'+
  'open Lean in\nrun_cmd do\n  let env ← getEnv\n  let some orig := env.find? `'+sourceName+' | throwError "Missing pinned source"\n  let some port := env.find? `'+name+' | throwError "Missing saved exact proof"\n  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"\n#print axioms '+name+'\n'
  writeFileSync(join(dir,'FiniteExact.lean'),comparison);writeFileSync(join(dir,'CheckFiniteExact.lean'),fresh)
  function lean(args,env){return run('lean',args,{cwd:dir,env})}
  const env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
  const log=lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
  const arithmetic=lean(['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],{...stock,LEAN_PATH:dir})
  const cmp=lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env)
  const exact=lean(['CheckFiniteExact.lean'],env)
  assert.equal(cmp.trim(),`'${name}' does not depend on any axioms`)
  assert.equal(exact.trim(),cmp.trim())
  const dest=join(out,id);mkdirSync(dest,{recursive:true})
  for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json','FiniteExact.lean','CheckFiniteExact.lean'])copyFileSync(join(dir,f),join(dest,f))
  const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
  const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
  const arithmeticStatement=JSON.parse(readFileSync(join(dir,'arithmetic.json'),'utf8')).statement
  entries.push({source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-interval-index-graph',arithmeticStatement,bridge:name,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:name,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}}})
  writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entries.at(-1)))
  console.log(sourceName+' exact fresh import without axioms')
}



