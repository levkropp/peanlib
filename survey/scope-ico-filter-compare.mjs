// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','filters')
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Arithmetic') + '\n' + read('survey/ScopeIcoFilters.lean.inc')
const cases = [
['filter_lt_top','filter_lt_of_top_le','∀ {n m l : Nat}, m ≤ l → ((List.Ico n m).filter fun x => x < l) = List.Ico n m',`
theorem exact_filter_lt_top {n m l : Nat} (h : m ≤ l) : ((List.Ico n m).filter fun x => x < l) = List.Ico n m := by
  apply filterTrue
  intro x hx
  exact decide_eq_true (Replay.arithmetic n m (m-n) l x (subGraph n m) ((icoMemIndex n m x).mp hx) h)`],
['filter_lt_bot','filter_lt_of_le_bot','∀ {n m l : Nat}, l ≤ n → ((List.Ico n m).filter fun x => x < l) = []',`
theorem exact_filter_lt_bot {n m l : Nat} (h : l ≤ n) : ((List.Ico n m).filter fun x => x < l) = [] := by
  apply filterFalse
  intro x hx
  exact decide_eq_false (Replay.arithmetic n m (m-n) l x (subGraph n m) ((icoMemIndex n m x).mp hx) h)`],
['filter_le_bot','filter_le_of_le_bot','∀ {n m l : Nat}, l ≤ n → ((List.Ico n m).filter fun x => l ≤ x) = List.Ico n m',`
theorem exact_filter_le_bot {n m l : Nat} (h : l ≤ n) : ((List.Ico n m).filter fun x => l ≤ x) = List.Ico n m := by
  apply filterTrue
  intro x hx
  exact decide_eq_true (Replay.arithmetic n m (m-n) l x (subGraph n m) ((icoMemIndex n m x).mp hx) h)`],
['filter_le_top','filter_le_of_top_le','∀ {n m l : Nat}, m ≤ l → ((List.Ico n m).filter fun x => l ≤ x) = []',`
theorem exact_filter_le_top {n m l : Nat} (h : m ≤ l) : ((List.Ico n m).filter fun x => l ≤ x) = [] := by
  apply filterFalse
  intro x hx
  exact decide_eq_false (Replay.arithmetic n m (m-n) l x (subGraph n m) ((icoMemIndex n m x).mp hx) h)`],
['inter_separate','inter_consecutive','(n m l : Nat) → List.Ico n m ∩ List.Ico m l = []',`
theorem exact_inter_separate (n m l : Nat) : List.Ico n m ∩ List.Ico m l = [] := by
  change (List.Ico n m).filter (fun x => List.elem x (List.Ico m l)) = []
  apply filterFalse
  intro x hx
  apply elemFalse
  intro hy
  exact Replay.arithmetic n m l (m-n) (l-m) x (subGraph n m) (subGraph m l) ((icoMemIndex n m x).mp hx) ((icoMemIndex m l x).mp hy)`],
['trichotomy','trichotomy','(n a b : Nat) → n < a ∨ b ≤ n ∨ n ∈ List.Ico a b',`
theorem exact_trichotomy (n a b : Nat) : n < a ∨ b ≤ n ∨ n ∈ List.Ico a b := by
  by_cases h : n < a
  · exact Or.inl h
  · by_cases hb : b ≤ n
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ((icoMemIndex a b n).mpr (Replay.arithmetic a b (b-a) n (subGraph a b) h hb)))`]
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



