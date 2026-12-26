import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPeriodicity','ScopeListTakeDropFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.PeriodicityLemma\nimport Mathlib.Data.List.TakeDrop\nimport Mathlib.Data.List.Iterate\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['takedrop_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.tail_iterate','∀ {α:Type u} (l:List α) (n:Nat),List.tail^[n] l=l.drop n','α l n','exact tdTailIterPA shift zero l n'),
c('List.tail_take_eq_take_tail','∀ {α:Type u} (l:List α) (n:Nat),(l.take n).tail=l.tail.take (n-1)','α l n','exact tdTailTakePA shift zero l n'),
c('List.dropLast_take_eq_take_dropLast','∀ {α:Type u} (l:List α) (n:Nat),(l.take n).dropLast=l.dropLast.take (n-1)','α l n','exact tdDropLastTakePA unshift l n'),
c('List.tail_drop_eq_drop_tail','∀ {α:Type u} (l:List α) (n:Nat),(l.drop n).tail=l.tail.drop n','α l n','exact tdTailDropPA unshift l n'),
c('List.dropLast_drop_eq_drop_dropLast','∀ {α:Type u} (l:List α) (n:Nat),(l.drop n).dropLast=l.dropLast.drop n','α l n','exact tdDropLastDropPA unshift l n'),
c('_private.Mathlib.Data.List.TakeDrop.0.List.span.loop_eq_take_drop','∀ {α:Type u} (p:α→Bool) (l acc:List α),List.span.loop p l acc=(acc.reverse++l.takeWhile p,l.dropWhile p)','α p l acc','exact tdSpanLoopPA unshift p l acc'),
c('List.span_eq_takeWhile_dropWhile','∀ {α:Type u} (p:α→Bool) (l:List α),List.span p l=(l.takeWhile p,l.dropWhile p)','α p l','exact tdSpanPA unshift p l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-takedrop-final',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual tail iteration, final-element deletion and finite prefix/suffix commutation, plus native span loop prefix/suffix decomposition, using PA-certified finite index read and structural decreasing bounds; exact private native source and public span source checked.'})
