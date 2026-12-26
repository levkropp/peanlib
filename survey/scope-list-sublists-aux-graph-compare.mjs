import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListSublistsAuxGraph']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.Sublists\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['sublists_aux_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]



const cases=[
c('List.sublistsLenAux_append','∀ {α:Type u} {β:Type v} {γ:Type w} (n:Nat) (l:List α) (f:List α→β) (g:β→γ) (r:List β) (s:List γ),List.sublistsLenAux n l (g∘f) (r.map g++s)=(List.sublistsLenAux n l f r).map g++s','α β γ n l f g r s','exact subChoiceAuxAppendPA shift unshift zero n l f g r s'),
c('List.sublistsLenAux_eq','∀ {α:Type u} {β:Type v} (l:List α) (n:Nat) (f:List α→β) (r:List β),List.sublistsLenAux n l f r=(List.sublistsLen n l).map f++r','α β l n f r','exact subChoiceAuxEqPA shift unshift zero l n f r'),
c('List.sublistsLenAux_zero','∀ {α:Type u} {β:Type v} (l:List α) (f:List α→β) (r:List β),List.sublistsLenAux 0 l f r=f []::r','α β l f r','exact subChoiceZeroPA shift unshift zero l f r'),
c('List.sublistsLen_zero','∀ {α:Type u} (l:List α),List.sublistsLen 0 l=[[]]','α l','exact subChoiceLenZeroPA shift unshift zero l'),
c('List.sublistsLen_succ_cons','∀ {α:Type u} (n:Nat) (a:α) (l:List α),List.sublistsLen (n+1) (a::l)=List.sublistsLen (n+1) l++(List.sublistsLen n l).map (List.cons a)','α n a l','exact subChoiceLenConsPA shift unshift zero n a l'),
c("List.sublists'Aux_eq_map","∀ {α:Type u} (a:α) (r₁ r₂:List (List α)),List.sublists'Aux a r₁ r₂=r₂++r₁.map (List.cons a)",'α a r₁ r₂','exact subPrimeAuxMapPA shift zero a r₁ r₂'),
c("List.sublists'Aux_eq_array_foldl","∀ {α:Type u} (a:α) (r₁ r₂:List (List α)),List.sublists'Aux a r₁ r₂=(r₁.toArray.foldl (fun r l=>r.push (a::l)) r₂.toArray).toList",'α a r₁ r₂','exact subPrimeAuxArrayPA shift unshift zero a r₁ r₂'),
c("List.sublists'_eq_sublists'Aux","∀ {α:Type u} (l:List α),l.sublists'=l.foldr (fun a r=>List.sublists'Aux a r r) [[]]",'α l','exact subPrimeFoldPA shift unshift zero l'),
c("List.sublists'_nil","∀ {α:Type u},([]:List α).sublists'=[[]]",'α','exact subPrimeNilPA shift zero'),
c("List.sublists'_singleton","∀ {α:Type u} (a:α),[a].sublists'=[[],[a]]",'α a','exact subPrimeSingletonPA shift unshift zero a')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-sublists-aux-graph',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native finite choose enumeration transformation using explicit accumulator-free recursive graph, PA indexed map composition and append associativity, exact native Array loop invariant with bounded reads and pushed outputs.'})
