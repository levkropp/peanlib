import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListProdSigma']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.ProdSigma\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['prodsigma_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.nil_product','∀ {α:Type u} {β:Type v} (r:List β),List.product ([]:List α) r=[]','α β r','exact prodSigmaNilPA shift zero r'),
c('List.product_cons','∀ {α:Type u} {β:Type v} (a:α) (l:List α) (r:List β),List.product (a::l) r=r.map (fun b=>(a,b))++List.product l r','α β a l r','exact prodSigmaConsPA shift zero a l r'),
c('List.product_nil','∀ {α:Type u} {β:Type v} (l:List α),List.product l ([]:List β)=[]','α β l','exact prodSigmaRightNilPA unshift l'),
c('List.mem_product','∀ {α:Type u} {β:Type v} {l:List α} {r:List β} {a:α} {b:β},(a,b)∈List.product l r↔a∈l ∧ b∈r','α β l r a b','exact prodSigmaMemPA shift unshift zero outside l r a b'),
c('List.nil_sigma','∀ {α:Type u} {σ:α→Type v} (f:∀ a,List (σ a)),([]:List α).sigma f=[]','α σ f','exact sigmaProdNilPA shift zero f'),
c('List.sigma_cons','∀ {α:Type u} {σ:α→Type v} (a:α) (l:List α) (f:∀ a,List (σ a)),(a::l).sigma f=(f a).map (Sigma.mk a)++l.sigma f','α σ a l f','exact sigmaProdConsPA shift zero a l f'),
c('List.sigma_nil','∀ {α:Type u} {σ:α→Type v} (l:List α),l.sigma (fun a=> ([]:List (σ a)))=[]','α σ l','exact sigmaProdRightNilPA unshift l'),
c('List.mem_sigma','∀ {α:Type u} {σ:α→Type v} {l:List α} {f:∀ a,List (σ a)} {a:α} {b:σ a},Sigma.mk a b∈l.sigma f↔a∈l ∧ b∈f a','α σ l f a b','exact sigmaProdMemPA shift unshift zero outside l f a b'),
c('List.mem_map_swap','∀ {α:Type u} {β:Type v} (a:α) (b:β) (l:List (α×β)),(b,a)∈l.map Prod.swap↔(a,b)∈l','α β a b l','exact prodSigmaSwapPA shift unshift zero a b l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-prodsigma',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native rectangular product and dependent Sigma finite enumeration, PA finite indexed membership decomposition across append and map, empty rows and pair-swapped membership.'})
