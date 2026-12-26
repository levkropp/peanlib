import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicReverse','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFold','ScopeListBasicFinal','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermutationMap','ScopeListPermutationPrime','ScopeListPermutationEquivalent','ScopeListPermBasicRel','ScopeListPermBasicOperations','ScopeListFoldDuality','ScopeListReduceOptionGraph']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.Fold\nimport Mathlib.Data.List.ReduceOption\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have strict : SortStrict := by\n    intro n m h ne bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(7)+'    intro law _\n    exact law n m h ne bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['list_reduce_option_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('List.reduceOption_cons_of_some','α a l','exact reduceConsSomePA shift unshift zero l a'),
c0('List.reduceOption_cons_of_none','α l','exact reduceConsNonePA shift unshift zero l'),
c0('List.reduceOption_map','α β l f','exact reduceMapPA shift unshift zero f l'),
c0('List.reduceOption_append','α l r','exact reduceAppendPA shift unshift zero l r'),
c0('List.reduceOption_length_eq','α l','exact reduceLenPA shift unshift zero l'),
c0('List.reduceOption_singleton','α a','exact reduceSinglePA shift unshift zero a'),
c0('List.reduceOption_concat','α l a','exact reduceConcatPA shift unshift zero l a'),
c0('List.reduceOption_concat_of_some','α l a','exact (reduceConcatPA shift unshift zero l (some a)).trans (basicConcatCF l.reduceOption a).symm')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-reduce-option-graph',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native finite sequence Option reduction via PA list index arithmetic and extensionality, stable append/map, present-value shape and exact filtered tally length; head/singleton/concat are consequences of the finite append and flatMap graph.'})
