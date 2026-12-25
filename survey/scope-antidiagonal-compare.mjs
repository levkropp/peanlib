// The comparison file embeds the small shared choice-free interpretation and
// invokes the independently replayed PA theorem for the exact Mathlib result.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','antidiagonal')
const host=read('survey/ScopeIco.lean').split('\n#print axioms')[0].replace('import Mathlib.Data.List.Intervals','import Mathlib.Data.List.Intervals\nimport Mathlib.Data.List.NatAntidiagonal\nimport Arithmetic') + '\n' + read('survey/ScopeIcoTransforms.lean.inc') + '\n' + read('survey/ScopeAntidiagonal.lean.inc')
const cases = [
['mem','mem_antidiagonal','∀ {n : Nat} {x : Nat × Nat}, x ∈ List.Nat.antidiagonal n ↔ x.1+x.2=n',`
theorem anti_exact_mem {n : Nat} {x : Nat × Nat} : x ∈ List.Nat.antidiagonal n ↔ x.1+x.2=n := by
  cases x with
  | mk a b =>
    have p := Replay.arithmetic n a b
    constructor
    · intro h
      have t := (antiMemIndex n a b).mp h
      exact p.1 ⟨t.1,(subGraphIff n a b).mpr t.2⟩
    · intro h
      have t := p.2 h
      exact (antiMemIndex n a b).mpr ⟨t.1,(subGraphIff n a b).mp t.2⟩`],
['zero','antidiagonal_zero','List.Nat.antidiagonal 0 = [(0,0)]',`
theorem anti_exact_zero : List.Nat.antidiagonal 0 = [(0,0)] := by
  apply listExt
  · exact antiLen 0
  · intro i hi hj
    have p := Replay.arithmetic i (0-i) (antiLive 0 i hi) (subGraph i 0)
    rw [antiIndex 0 i hi]
    have e : (([(0,0)] : List (Nat × Nat))[i]) = (0,0) := by cases p.1; rfl
    exact (Prod.ext p.1 p.2).trans e.symm`],
['nodup','nodup_antidiagonal','(n : Nat) → List.Nodup (List.Nat.antidiagonal n)',`
theorem anti_exact_nodup (n : Nat) : List.Nodup (List.Nat.antidiagonal n) := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply pairwiseFromIndex
  intro i j hi hj hij
  rw [antiIndex n i hi, antiIndex n j hj]
  intro he
  have p := Replay.arithmetic n i j (n-i) (n-j) (antiLive n i hi) (antiLive n j hj) (subGraph i n) (subGraph j n) (congrArg (fun p : Nat × Nat => Peanlib.Arithmetic.pairNat p.1 p.2) he)
  exact Nat.lt_irrefl i (p.symm ▸ hij)`],
['succ','antidiagonal_succ','∀ {n : Nat}, List.Nat.antidiagonal (n+1) = (0,n+1) :: (List.Nat.antidiagonal n).map (Prod.map Nat.succ id)',`
theorem anti_exact_succ {n : Nat} : List.Nat.antidiagonal (n+1) = (0,n+1) :: (List.Nat.antidiagonal n).map (Prod.map Nat.succ id) := by
  let f := Prod.map Nat.succ (id : Nat → Nat)
  apply listExt
  · exact (antiLen (n+1)).trans (congrArg Nat.succ ((mapLen f (List.Nat.antidiagonal n)).trans (antiLen n))).symm
  · intro i hi hj
    cases i with
    | zero =>
      rw [antiIndex (n+1) 0 hi]
      exact congrArg (Prod.mk 0) ((Replay.arithmetic n 0 0 0).1 (n+1-0) (subGraph 0 (n+1)))
    | succ i =>
      have hm : i < ((List.Nat.antidiagonal n).map f).length := Nat.lt_of_succ_lt_succ hj
      have ho : i < (List.Nat.antidiagonal n).length := (mapLen f (List.Nat.antidiagonal n)) ▸ hm
      change (List.Nat.antidiagonal (n+1))[i+1] = ((List.Nat.antidiagonal n).map f)[i]
      rw [antiIndex (n+1) (i+1) hi, mapIndex f (List.Nat.antidiagonal n) i hm ho, antiIndex n i ho]
      exact congrArg (Prod.mk (i+1)) ((Replay.arithmetic n i (n-i) ((n+1)-(i+1))).2 (antiLive n i ho) (subGraph i n) (subGraph (i+1) (n+1)))`],
['succ_right',"antidiagonal_succ'",'∀ {n : Nat}, List.Nat.antidiagonal (n+1) = (List.Nat.antidiagonal n).map (Prod.map id Nat.succ) ++ [(n+1,0)]',`
theorem anti_exact_succ_right {n : Nat} : List.Nat.antidiagonal (n+1) = (List.Nat.antidiagonal n).map (Prod.map id Nat.succ) ++ [(n+1,0)] := by
  let f := Prod.map (id : Nat → Nat) Nat.succ
  let l := (List.Nat.antidiagonal n).map f
  have len : l.length = n+1 := (mapLen f (List.Nat.antidiagonal n)).trans (antiLen n)
  have appLen : (l++[(n+1,0)]).length = (n+1)+1 := (appendLen l [(n+1,0)]).trans (congrArg Nat.succ len)
  apply listExt
  · exact (antiLen (n+1)).trans appLen.symm
  · intro i hi hj
    by_cases h : i < l.length
    · have ho : i < (List.Nat.antidiagonal n).length := (mapLen f (List.Nat.antidiagonal n)) ▸ h
      change (List.Nat.antidiagonal (n+1))[i] = (l++[(n+1,0)])[i]
      rw [List.getElem_append_left h, antiIndex (n+1) i hi]
      change (i,n+1-i) = ((List.Nat.antidiagonal n).map f)[i]
      rw [mapIndex f (List.Nat.antidiagonal n) i h ho, antiIndex n i ho]
      exact congrArg (Prod.mk i) ((Replay.arithmetic n i (n-i) (n+1-i)).2 (antiLive n i ho) (subGraph i n) (subGraph i (n+1)))
    · have hle : l.length ≤ i := Nat.le_of_not_gt h
      have hb : i < l.length + ([(n+1,0)] : List (Nat × Nat)).length := (appendLen l [(n+1,0)]) ▸ hj
      have hil : i ≤ l.length := Nat.le_of_lt_succ hb
      have e : i = l.length := Nat.le_antisymm hil hle
      rw [appendSingletonIndex l (n+1,0) i hj e, antiIndex (n+1) i hi]
      have e' : i = n+1 := e.trans len
      cases e'
      exact congrArg (Prod.mk (n+1)) ((Replay.arithmetic n 0 0 0).1 (n+1-(n+1)) (subGraph (n+1) (n+1)))`],
['succ_both',"antidiagonal_succ_succ'",'∀ {n : Nat}, List.Nat.antidiagonal (n+2) = (0,n+2) :: (List.Nat.antidiagonal n).map (Prod.map Nat.succ Nat.succ) ++ [(n+2,0)]',`
theorem anti_exact_succ_both {n : Nat} : List.Nat.antidiagonal (n+2) = (0,n+2) :: (List.Nat.antidiagonal n).map (Prod.map Nat.succ Nat.succ) ++ [(n+2,0)] := by
  let f := Prod.map Nat.succ Nat.succ
  let l := (List.Nat.antidiagonal n).map f
  have len : l.length = n+1 := (mapLen f (List.Nat.antidiagonal n)).trans (antiLen n)
  have appLen : (l++[(n+2,0)]).length = (n+1)+1 := (appendLen l [(n+2,0)]).trans (congrArg Nat.succ len)
  apply listExt
  · exact (antiLen (n+2)).trans (congrArg Nat.succ appLen).symm
  · intro i hi hj
    cases i with
    | zero =>
      rw [antiIndex (n+2) 0 hi]
      exact congrArg (Prod.mk 0) ((Replay.arithmetic n 0 0 0).1 (n+2-0) (subGraph 0 (n+2)))
    | succ i =>
      have hj' : i < (l++[(n+2,0)]).length := Nat.lt_of_succ_lt_succ hj
      change (List.Nat.antidiagonal (n+2))[i+1] = (l++[(n+2,0)])[i]
      by_cases h : i < l.length
      · have ho : i < (List.Nat.antidiagonal n).length := (mapLen f (List.Nat.antidiagonal n)) ▸ h
        rw [List.getElem_append_left h, antiIndex (n+2) (i+1) hi]
        change (i+1,n+2-(i+1)) = ((List.Nat.antidiagonal n).map f)[i]
        rw [mapIndex f (List.Nat.antidiagonal n) i h ho, antiIndex n i ho]
        exact congrArg (Prod.mk (i+1)) ((Replay.arithmetic n i (n-i) (n+2-(i+1))).2.2 (antiLive n i ho) (subGraph i n) (subGraph (i+1) (n+2)))
      · have hle : l.length ≤ i := Nat.le_of_not_gt h
        have hb : i < l.length + ([(n+2,0)] : List (Nat × Nat)).length := (appendLen l [(n+2,0)]) ▸ hj'
        have hil : i ≤ l.length := Nat.le_of_lt_succ hb
        have e : i = l.length := Nat.le_antisymm hil hle
        rw [appendSingletonIndex l (n+2,0) i hj' e, antiIndex (n+2) (i+1) hi]
        have e' : i = n+1 := e.trans len
        cases e'
        exact congrArg (Prod.mk (n+2)) ((Replay.arithmetic n 0 0 0).2.1 (n+2-(n+2)) (subGraph (n+2) (n+2)))`],
['swap','map_swap_antidiagonal','∀ {n : Nat}, (List.Nat.antidiagonal n).map Prod.swap = (List.Nat.antidiagonal n).reverse',`
theorem anti_exact_swap {n : Nat} : (List.Nat.antidiagonal n).map Prod.swap = (List.Nat.antidiagonal n).reverse := by
  let f := @Prod.swap Nat Nat
  apply listExt
  · exact (mapLen f (List.Nat.antidiagonal n)).trans (reverseLen (List.Nat.antidiagonal n)).symm
  · intro i hi hj
    have ho : i < (List.Nat.antidiagonal n).length := (mapLen f (List.Nat.antidiagonal n)) ▸ hi
    let j := n-i
    have h0 : i ≤ n := Nat.le_of_lt_succ (antiLive n i ho)
    have hs : i+j=n := (subGraph i n).1 h0
    have hjn : j≤n := Nat.le.intro ((Nat.add_comm j i).trans hs)
    have hj' : j<n+1 := Nat.lt_succ_of_le hjn
    have hjo : j < (List.Nat.antidiagonal n).length := (antiLen n).symm ▸ hj'
    have hsum : i+j+1=(List.Nat.antidiagonal n).length := (congrArg Nat.succ hs).trans (antiLen n).symm
    rw [mapIndex f (List.Nat.antidiagonal n) i hi ho, antiIndex n i ho, reverseIndexSum (List.Nat.antidiagonal n) i j hj hjo hsum, antiIndex n j hjo]
    exact congrArg (Prod.mk j) ((Replay.arithmetic n i j (n-j) (antiLive n i ho) (subGraph i n) (subGraph j n)).symm)`],
['length','length_antidiagonal','(n : Nat) → (List.Nat.antidiagonal n).length = n+1',`
theorem anti_exact_length (n : Nat) : (List.Nat.antidiagonal n).length = n+1 := by
  let f := fun i : Nat => (i,n-i)
  apply Replay.arithmetic n (List.Nat.antidiagonal n).length
  intro i
  constructor
  · intro h
    have r : i < (List.range (n+1)).length := (mapLen f (List.range (n+1))) ▸ h
    have h' : i<n+1 := (rangeNatLen (n+1)) ▸ r
    exact Nat.le_of_lt_succ h'
  · intro h
    have h' : i<n+1 := Nat.lt_succ_of_le h
    have r : i<(List.range (n+1)).length := (rangeNatLen (n+1)).symm ▸ h'
    exact (mapLen f (List.range (n+1))).symm ▸ r`]
]
// Use a literal type as well as direct source type reflection in fresh import.
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}, mathlib=environment(checkout(),false)
const catalogue=loadCatalog(),entries=[]
for(const [key,source,type,proof] of selected){
  const id='scope_anti_'+key,dir=join(stage,id),name='Peanlib.ScopeIco.anti_exact_'+key,sourceName='List.Nat.'+source
  const comparison=host+(key==='swap'?'\n'+read('survey/ScopeAntidiagonalReverse.lean.inc'):'')+'\nnamespace Peanlib.ScopeIco\n'+proof+'\nend Peanlib.ScopeIco\n#print axioms '+name+'\n'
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







