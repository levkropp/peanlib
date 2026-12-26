import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListSplitBy']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.SplitBy\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['splitby_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('List.splitBy_nil','∀ {α:Type u} (r:α→α→Bool),([]:List α).splitBy r=[]','α r','exact basicExtGetPA shift zero [] [] rfl (fun _ _ _=>rfl)'),
c('_private.Mathlib.Data.List.SplitBy.0.List.splitByLoop_eq_append','∀ {α:Type u} {r:α→α→Bool} {l:List α} {a:α} {g:List α} (gs:List (List α)),List.splitBy.loop r l a g gs=gs.reverse++List.splitBy.loop r l a g []','α r l a g gs','exact splitLoopAccPA shift zero r l a g gs'),
c('_private.Mathlib.Data.List.SplitBy.0.List.flatten_splitByLoop','∀ {α:Type u} {r:α→α→Bool} {l:List α} {a:α} {g:List α},(List.splitBy.loop r l a g []).flatten=g.reverse++a::l','α r l a g','exact splitLoopFlattenPA shift zero r l a g'),
c('List.flatten_splitBy','∀ {α:Type u} (r:α→α→Bool) (l:List α),(l.splitBy r).flatten=l','α r l','exact splitFlattenPA shift zero r l'),
c('List.splitBy_eq_nil','∀ {α:Type u} {r:α→α→Bool} {l:List α},l.splitBy r=[]↔l=[]','α r l','exact splitEqNilPA shift zero r l'),
c('List.splitBy_ne_nil','∀ {α:Type u} {r:α→α→Bool} {l:List α},l.splitBy r≠[]↔l≠[]','α r l','exact splitNeNilPA shift zero r l'),
c('_private.Mathlib.Data.List.SplitBy.0.List.nil_notMem_splitByLoop','∀ {α:Type u} {r:α→α→Bool} {l:List α} {a:α} {g:List α},[]∉List.splitBy.loop r l a g []','α r l a g','exact splitLoopNoEmptyPA shift unshift zero r l a g'),
c('List.nil_notMem_splitBy','∀ {α:Type u} (r:α→α→Bool) (l:List α),[]∉l.splitBy r','α r l','exact splitNoEmptyPA shift unshift zero r l'),
c('List.ne_nil_of_mem_splitBy','∀ {α:Type u} {m:List α} {r:α→α→Bool} {l:List α},m∈l.splitBy r→m≠[]','α m r l h','exact splitChunkNonemptyPA shift unshift zero r l m h')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-splitby-base',sharedReceipt:'list-sort-insert-core',host,cases,description:'Native greedy run partition with verified accumulator invariant, flatten roundtrip and each group nonempty using PA finite read/append and membership.'})
