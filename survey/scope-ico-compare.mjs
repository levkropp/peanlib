// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','intervals')
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Arithmetic')
const cases = [
['pairwise','pairwise_lt','(n m : Nat) → List.Pairwise (· < ·) (List.Ico n m)',`
theorem exact_pairwise (n m : Nat) : List.Pairwise (· < ·) (List.Ico n m) := by
  apply pairwiseFromIndex
  intro i j hi hj hij
  rw [icoIndex n m i hi, icoIndex n m j hj]
  exact Replay.arithmetic n (m-n) i j ((icoLength n m) ▸ hi) ((icoLength n m) ▸ hj) hij`],
['nodup','nodup','(n m : Nat) → List.Nodup (List.Ico n m)',`
theorem exact_nodup (n m : Nat) : List.Nodup (List.Ico n m) := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply pairwiseFromIndex
  intro i j hi hj hij
  rw [icoIndex n m i hi, icoIndex n m j hj]
  intro he
  have e := Replay.arithmetic n (m-n) i j ((icoLength n m) ▸ hi) ((icoLength n m) ▸ hj) he
  exact Nat.lt_irrefl i (e.symm ▸ hij)`],
['mem','mem','∀ {n m l : Nat}, l ∈ List.Ico n m ↔ n ≤ l ∧ l < m',`
theorem exact_mem {n m l : Nat} : l ∈ List.Ico n m ↔ n ≤ l ∧ l < m := by
  have p := Replay.arithmetic n m (m-n) l (subGraph n m)
  exact (icoMemIndex n m l).trans ⟨p.1,p.2⟩`],
['notmem_top','notMem_top','∀ {n m : Nat}, m ∉ List.Ico n m',`
theorem exact_notmem_top {n m : Nat} : m ∉ List.Ico n m := fun h =>
  Replay.arithmetic n m (m-n) (subGraph n m) ((icoMemIndex n m m).mp h)`],
['empty_of_le','eq_nil_of_le','∀ {n m : Nat}, m ≤ n → List.Ico n m = []',`
theorem exact_empty_of_le {n m : Nat} (h : m ≤ n) : List.Ico n m = [] :=
  List.eq_nil_iff_length_eq_zero.mpr ((icoLength n m).trans (Replay.arithmetic n m (m-n) (subGraph n m) h))`],
['self_empty','self_empty','∀ {n : Nat}, List.Ico n n = []',`
theorem exact_self_empty {n : Nat} : List.Ico n n = [] :=
  List.eq_nil_iff_length_eq_zero.mpr ((icoLength n n).trans (Replay.arithmetic n (n-n) (subGraph n n)))`],
['succ_singleton','succ_singleton','∀ {n : Nat}, List.Ico n (n+1) = [n]',`
theorem exact_succ_singleton {n : Nat} : List.Ico n (n+1) = [n] := by
  have h := Replay.arithmetic n (n+1-n) (subGraph n (n+1))
  change List.range' n (n+1-n) = [n]
  rw [h]
  rfl`],
['empty_iff','eq_empty_iff','∀ {n m : Nat}, List.Ico n m = [] ↔ m ≤ n',`
theorem exact_empty_iff {n m : Nat} : List.Ico n m = [] ↔ m ≤ n := by
  have p := Replay.arithmetic n m (m-n) (subGraph n m)
  constructor
  · intro h
    exact p.1 ((icoLength n m) ▸ (List.eq_nil_iff_length_eq_zero.mp h))
  · intro h
    exact List.eq_nil_iff_length_eq_zero.mpr ((icoLength n m).trans (p.2 h))`]
]
// Use a literal type as well as direct source type reflection in fresh import.
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}, mathlib=environment(checkout(),false)
const catalogue=loadCatalog(),entries=[]
for(const [key,source,type,proof] of selected){
  const id='scope_ico_'+key,dir=join(stage,id),name='Peanlib.ScopeIco.exact_'+key,sourceName='List.Ico.'+source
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


