// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','filter-ext')
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Arithmetic') + '\n' + read('survey/ScopeIcoFilters.lean.inc') + '\n' + read('survey/ScopeIcoFilterExt.lean.inc')
const cases = [
['filter_lt_of_ge','filter_lt_of_ge','∀ {n m l : Nat}, l ≤ m → ((List.Ico n m).filter fun x => x < l) = List.Ico n l',`
theorem exact_filter_lt_of_ge {n m l : Nat} (h : l ≤ m) : ((List.Ico n m).filter fun x => x < l) = List.Ico n l := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact icoOrder n l
  · intro x
    have p := Replay.arithmetic n m l (m-n) (l-n) x (subGraph n m) (subGraph n l) h
    exact (filterLTGraph n m l x).trans (Iff.trans ⟨p.1,p.2⟩ (icoMemIndex n l x).symm)`],
['filter_le_of_le','filter_le_of_le','∀ {n m l : Nat}, n ≤ l → ((List.Ico n m).filter fun x => l ≤ x) = List.Ico l m',`
theorem exact_filter_le_of_le {n m l : Nat} (h : n ≤ l) : ((List.Ico n m).filter fun x => l ≤ x) = List.Ico l m := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact icoOrder l m
  · intro x
    have p := Replay.arithmetic n m l (m-n) (m-l) x (subGraph n m) (subGraph l m) h
    exact (filterLEGraph n m l x).trans (Iff.trans ⟨p.1,p.2⟩ (icoMemIndex l m x).symm)`],
['filter_lt_min','filter_lt','(n m l : Nat) → ((List.Ico n m).filter fun x => x < l) = List.Ico n (min m l)',`
theorem exact_filter_lt_min (n m l : Nat) : ((List.Ico n m).filter fun x => x < l) = List.Ico n (min m l) := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact icoOrder n (min m l)
  · intro x
    have p := Replay.arithmetic n m l (m-n) (min m l-n) (min m l) x (subGraph n m) (minGraph m l) (subGraph n (min m l))
    exact (filterLTGraph n m l x).trans (Iff.trans ⟨p.1,p.2⟩ (icoMemIndex n (min m l) x).symm)`],
['filter_le_max','filter_le','(n m l : Nat) → ((List.Ico n m).filter fun x => l ≤ x) = List.Ico (max n l) m',`
theorem exact_filter_le_max (n m l : Nat) : ((List.Ico n m).filter fun x => l ≤ x) = List.Ico (max n l) m := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact icoOrder (max n l) m
  · intro x
    have p := Replay.arithmetic n m l (m-n) (m-max n l) (max n l) x (subGraph n m) (maxGraph n l) (subGraph (max n l) m)
    exact (filterLEGraph n m l x).trans (Iff.trans ⟨p.1,p.2⟩ (icoMemIndex (max n l) m x).symm)`],
['filter_lt_single','filter_lt_of_succ_bot','∀ {n m : Nat}, n < m → ((List.Ico n m).filter fun x => x < n+1) = [n]',`
theorem exact_filter_lt_single {n m : Nat} (h : n < m) : ((List.Ico n m).filter fun x => x < n+1) = [n] := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact .cons (fun x hx => nomatch hx) .nil
  · intro x
    have p := Replay.arithmetic n m (m-n) x (subGraph n m) h
    exact (filterLTGraph n m (n+1) x).trans (Iff.trans ⟨p.1,p.2⟩ (singletonMem x n).symm)`],
['filter_le_single','filter_le_of_bot','∀ {n m : Nat}, n < m → ((List.Ico n m).filter fun x => x ≤ n) = [n]',`
theorem exact_filter_le_single {n m : Nat} (h : n < m) : ((List.Ico n m).filter fun x => x ≤ n) = [n] := by
  apply sortedEq
  · exact filterPairwise _ _ (icoOrder n m)
  · exact .cons (fun x hx => nomatch hx) .nil
  · intro x
    have p := Replay.arithmetic n m (m-n) x (subGraph n m) h
    exact (filterLEBelowGraph n m n x).trans (Iff.trans ⟨p.1,p.2⟩ (singletonMem x n).symm)`]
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



