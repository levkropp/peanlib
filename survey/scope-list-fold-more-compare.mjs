// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','list-fold-more')
const host='import Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')
const cases = [
['head_tail_sum','headI_add_tail_sum','(L : List Nat) → L.headI + L.tail.sum = L.sum',`
theorem exact_head_tail_sum : ∀ (l : List Nat), Peanlib.ScopeListSum.headNat l + Peanlib.ScopeListSum.sumNat l.tail = Peanlib.ScopeListSum.sumNat l := by
  intro l
  cases l with
  | nil => rfl
  | cons x l =>
    change x+sumNat l=sumNat (x::l)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app claim
    apply withOffsetTables app l x
    intro a b c d first first' last last' step
    have p := claim a b c d l.length x (scan l x l.length) (scan l 0 l.length) first first' last last' step
    have es : scan l x l.length = sumNat (x::l) := scanEnd l x
    have et := (scanEnd l 0).trans (Nat.zero_add (sumNat l))
    exact bad ((congrArg (fun v => x+v) et.symm).trans (p.symm.trans es))`],
['head_le_sum','headI_le_sum','(L : List Nat) → L.headI ≤ L.sum',`
theorem exact_head_le_sum : ∀ (l : List Nat), Peanlib.ScopeListSum.headNat l ≤ Peanlib.ScopeListSum.sumNat l := by
  intro l
  cases l with
  | nil => exact Nat.le_refl 0
  | cons x l =>
    change x ≤ sumNat (x::l)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app claim
    apply withOffsetTables app l x
    intro a b c d first first' last last' step
    have p := (nLeIff _ _).mp (claim a b c d l.length x (scan l x l.length) (scan l 0 l.length) first first' last last' step)
    have es : scan l x l.length = sumNat (x::l) := scanEnd l x
    exact bad (es ▸ p)`],
['tail_sum','tail_sum','(L : List Nat) → L.tail.sum = L.sum-L.headI',`
theorem exact_tail_sum : ∀ (l : List Nat), Peanlib.ScopeListSum.sumNat l.tail = Peanlib.ScopeListSum.sumNat l - Peanlib.ScopeListSum.headNat l := by
  intro l
  cases l with
  | nil => rfl
  | cons x l =>
    change sumNat l = sumNat (x::l)-x
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app claim
    apply withOffsetTables app l x
    intro a b c d first first' last last' step
    have p := subRead (scan l x l.length) x (scan l 0 l.length) (claim a b c d l.length x (scan l x l.length) (scan l 0 l.length) first first' last last' step)
    have es : scan l x l.length = sumNat (x::l) := scanEnd l x
    have et := (scanEnd l 0).trans (Nat.zero_add (sumNat l))
    exact bad (et.symm.trans (p.trans (congrArg (fun v => v-x) es)))`],
['sum_mod','sum_nat_mod','(l : List Nat) → (n : Nat) → l.sum % n = (l.map (· % n)).sum % n',`
theorem exact_sum_mod : ∀ (l : List Nat) (m : Nat), Peanlib.ScopeListSum.sumNat l % m = Peanlib.ScopeListSum.sumNat (l.map (· % m)) % m := by
  intro l m
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  apply withModTablesPA app Nat.add l 0 m
  intro a b c d first first' last last' step
  let r := l.map (·%m)
  let left := foldScan Nat.add l 0 l.length
  let right := foldScan Nat.add r 0 l.length
  have eqL : left=sumNat l := (foldEndAdd l 0).trans (Nat.zero_add _)
  have eqR : right=sumNat r := (congrArg (foldScan Nat.add r 0) (mapLen (·%m) l).symm).trans ((foldEndAdd r 0).trans (Nat.zero_add _))
  have p := claim a b c d l.length m left right (left%m) (right%m) first first' last last' step (remGraphPA left m) (remGraphPA right m)
  exact bad ((congrArg (·%m) eqL).symm.trans (p.trans (congrArg (·%m) eqR)))`],
['prod_mod','prod_nat_mod','(l : List Nat) → (n : Nat) → l.prod % n = (l.map (· % n)).prod % n',`
theorem exact_prod_mod (l : List Nat) (m : Nat) : prodNat l % m = prodNat (l.map (·%m)) % m := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  apply withModTablesPA app Nat.mul l 1 m
  intro a b c d first first' last last' step
  let r := l.map (·%m)
  let left := foldScan Nat.mul l 1 l.length
  let right := foldScan Nat.mul r 1 l.length
  have eqL : left=prodNat l := (foldEndMul l 1).trans (Nat.one_mul _)
  have eqR : right=prodNat r := (congrArg (foldScan Nat.mul r 1) (mapLen (·%m) l).symm).trans ((foldEndMul r 1).trans (Nat.one_mul _))
  have p := claim a b c d l.length m left right (left%m) (right%m) first first' last last' step (remGraphPA left m) (remGraphPA right m)
  exact bad ((congrArg (·%m) eqL).symm.trans (p.trans (congrArg (·%m) eqR)))`]
]
// Use a literal type as well as direct source type reflection in fresh import.
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}, mathlib=environment(checkout(),false)
const catalogue=loadCatalog(),entries=[]
for(const [key,source,type,proof] of selected){
  const id='scope_list_'+key,dir=join(stage,id),name='Peanlib.ScopeListSum.exact_'+key,sourceName='List.'+source
  const comparison=host+(key.endsWith('_mod')?'\n'+read('survey/ScopeListModPA.lean.inc'):'')+'\nnamespace Peanlib.ScopeListSum\n'+proof+'\nend Peanlib.ScopeListSum\n#print axioms '+name+'\n'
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
  const arithmeticStatement=key.endsWith('_mod')?'Two finite arithmetic accumulator β traces beginning at the same identity element and advancing by congruent input pairs have equal remainders at each final state; bundled PA beta_append totality.':'For two finite sum accumulator β traces starting at h and 0 and advancing by the same entries, the final states satisfy the encoded head/tail offset law; bundled PA beta_append totality.'
  entries.push({source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-beta-fold-trace',arithmeticStatement,bridge:name,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:name,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}}})
  writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entries.at(-1)))
  console.log(sourceName+' exact fresh import without axioms')
}






