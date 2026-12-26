import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListBasicSublist','ScopeListSplitBy','ScopeListSplitByEnds','ScopeListFlatten','ScopeListPermutationAux','ScopeListPermutationMem','ScopeListPermutationRec','ScopeListPermutationComplete','ScopeListPermBasicRel','ScopeListSubperm','ScopeListOfFn','ScopeListFinRangeFinal','ScopeListBasicElem','ScopeListInfixInsertFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Mathlib.Data.List.Perm.Subperm\nimport Mathlib.Data.List.FinRange\nimport Mathlib.Data.List.Infix\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['infix_insert_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]



const cases=[
c('List.insert_eq_ite','∀ {α:Type u} [DecidableEq α] (a:α) (l:List α),l.insert a=@ite (List α) (a∈l) (insertDecMemCF a l) l (a::l)','α dec a l','exact insertItePA shift unshift zero a l'),
c('List.suffix_insert','∀ {α:Type u} [DecidableEq α] (a:α) (l:List α),l.IsSuffix (l.insert a)','α dec a l','exact insertSuffixPA shift unshift zero a l'),
c('List.infix_insert','∀ {α:Type u} [DecidableEq α] (a:α) (l:List α),l.IsInfix (l.insert a)','α dec a l','exact insertInfixPA shift unshift zero a l'),
c('List.sublist_insert','∀ {α:Type u} [DecidableEq α] (a:α) (l:List α),l.Sublist (l.insert a)','α dec a l','exact insertSublistPA shift unshift zero a l'),
c('List.subset_insert','∀ {α:Type u} [DecidableEq α] (a:α) (l:List α),l⊆l.insert a','α dec a l','exact insertSubsetPA shift unshift zero a l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-infix-insert',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual finite native list insertion under decidable equality, PA bounded membership index reconstruction implies no-op/on-front conditional, suffix/infix/sublist/subset retention.'})
