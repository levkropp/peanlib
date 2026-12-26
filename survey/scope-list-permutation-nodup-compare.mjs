import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermutationMap','ScopeListPermutationPrime','ScopeListPermutationEquivalent','ScopeListPermutationNodup']
const host='import Mathlib.Data.List.Permutation\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr=p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['basic_final_'+source.replaceAll("'",'Prime').replace(/[^a-zA-Z0-9]/g,'_'),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c("List.nodup_permutations'Aux_of_notMem","∀ {α:Type u} (s:List α) (x:α),x∉s→(List.permutations'Aux x s).Nodup",'α s x h','exact permAuxPrimeNodupPA shift unshift zero s x h'),
c('List.nodup_permutations','∀ {α:Type u} (s:List α),s.Nodup→(Peanlib.ListPermRecClean.permCF s).Nodup','α s hs','exact permEffNodupPA shift unshift zero outside s hs'),
c('List.nodup_permutations_iff','∀ {α:Type u} {s:List α},(Peanlib.ListPermRecClean.permCF s).Nodup↔s.Nodup','α s','exact permEffNodupIffPA shift unshift zero outside s'),
c('List.permutations_take_two','∀ {α:Type u} (x y:α) (s:List α),(Peanlib.ListPermRecClean.permCF (x::y::s)).take 2=[x::y::s,y::x::s]','α x y s','exact permTakeTwoPA shift unshift zero x y s'),
c('List.length_foldr_permutationsAux2','∀ {α:Type u} (t:α) (ts:List α) (r L:List (List α)),(L.foldr (fun y r=>(List.permutationsAux2 t ts r y id).2) r).length=(L.map List.length).foldr Nat.add 0+r.length','α t ts r L','exact permAuxFoldLengthPA shift unshift zero t ts r L')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-permutation-nodup',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native permutation enumeration no-duplicate iff via independent finite insertion-block disjointness, output block and input uniqueness; first outputs and variable length-fold sums.'})
