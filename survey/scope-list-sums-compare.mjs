// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','list-sums')
const host='import Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')
const cases = [
['sum_const','sum_const_nat','(m n : Nat) → (List.replicate m n).sum = m*n',`
theorem exact_sum_const : ∀ (m n : Nat), Peanlib.ScopeListSum.sumNat (List.replicate m n) = m*n := by
  intro m n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  have append : AppendLaw := app
  apply tableExists append (constScan n) (m+1)
  intro a na
  apply na
  intro b cells
  have first : Cell a b 0 0 := cells 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ m))
  have last : Cell a b m (constScan n m) := cells m ((nLtIff _ _).mpr (Nat.lt_succ_self m))
  have step : ∀ i x, NLt i m → Cell a b i x → Cell a b (i+1) (x+n) := by
    intro i x hi hx
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (cells i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self m))))
    cases e
    exact cells (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have result := claim a b m n (constScan n m) first last step
  exact bad ((constScanEnd n m).symm.trans result)`],
['length_sum','length_le_sum_of_one_le','(L : List Nat) → (∀ i ∈ L, 1 ≤ i) → L.length ≤ L.sum',`
theorem exact_length_sum : ∀ (l : List Nat), (∀ i ∈ l, 1 ≤ i) → l.length ≤ Peanlib.ScopeListSum.sumNat l := by
  intro l h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  have append : AppendLaw := app
  apply tableExists append (scan l 0) (l.length+1)
  intro a na
  apply na
  intro b sums
  apply tableExists append (readNat l) l.length
  intro c nc
  apply nc
  intro d vals
  have first : Cell a b 0 0 := sums 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ l.length))
  have last : Cell a b l.length (scan l 0 l.length) := sums l.length ((nLtIff _ _).mpr (Nat.lt_succ_self l.length))
  have step : ∀ i x y, NLt i l.length → Cell a b i x → Cell c d i y → Cell a b (i+1) (x+y) := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (sums i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self l.length))))
    have f := cellUnique hy (vals i hi)
    cases e
    cases f
    exact sums (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))
  have pos : ∀ i y, NLt i l.length → Cell c d i y → NLe 1 y := by
    intro i y hi hy
    have e := cellUnique hy (vals i hi)
    exact (nLeIff _ _).mpr (e.symm ▸ h _ (readNatMem l i ((nLtIff _ _).mp hi)))
  have res := (nLeIff _ _).mp (claim a b c d l.length (scan l 0 l.length) first last step pos)
  have he := (scanEnd l 0).trans (Nat.zero_add (sumNat l))
  exact bad (he ▸ res)`]
]
// Use a literal type as well as direct source type reflection in fresh import.
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}, mathlib=environment(checkout(),false)
const catalogue=loadCatalog(),entries=[]
for(const [key,source,type,proof] of selected){
  const id='scope_list_'+key,dir=join(stage,id),name='Peanlib.ScopeListSum.exact_'+key,sourceName='List.'+source
  const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+proof+'\nend Peanlib.ScopeListSum\n#print axioms '+name+'\n'
  const fresh='import FiniteExact\nexample : '+type+' := '+name+'\n'+
  'open Lean in\nrun_cmd do\n  let env ← getEnv\n  let some orig := env.find? `'+sourceName+' | throwError "Missing pinned source"\n  let some port := env.find? `'+name+' | throwError "Missing saved exact proof"\n  let .ok true := Kernel.isDefEq env {} orig.type port.type | throwError "Source type does not match"\n#print axioms '+name+'\n'
  writeFileSync(join(dir,'FiniteExact.lean'),comparison);writeFileSync(join(dir,'CheckFiniteExact.lean'),fresh)
  function lean(args,env){return run('lean',args,{cwd:dir,env})}
  const env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
  const log=lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
  const cmp=lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env)
  const exact=lean(['CheckFiniteExact.lean'],env)
  assert.equal(cmp.trim(),`'${name}' does not depend on any axioms`)
  assert.equal(exact.trim(),cmp.trim())
  const dest=join(out,id);mkdirSync(dest,{recursive:true})
  for(const f of ['task.json','proof.json','Replay.lean','evidence.json','FiniteExact.lean','CheckFiniteExact.lean'])copyFileSync(join(dir,f),join(dest,f))
  const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
  const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
  const arithmeticStatement=key==='sum_const'?'For every finite β trace starting at 0 and advancing by a fixed n, its state at m equals m*n; bundled PA beta_append totality.':'For arbitrary input and accumulator β tables, if the accumulator starts at 0, advances by each corresponding input, and all live inputs are at least 1, the final sum is at least the length; bundled PA beta_append totality.'
  entries.push({source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-beta-sum-trace',arithmeticStatement,bridge:name,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:name,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}}})
  writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entries.at(-1)))
  console.log(sourceName+' exact fresh import without axioms')
}




