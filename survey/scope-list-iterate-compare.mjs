import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListPeriodicity','ScopeListIterate']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.PeriodicityLemma\nimport Mathlib.Data.List.Iterate\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['iterate_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]


const cases=[
c('List.iterate_eq_nil','∀ {α:Type u} {f:α→α} {a:α} {n:Nat},List.iterate f a n=[]↔n=0','α f a n','exact iterNilPA unshift zero f a n'),
c('List.getElem?_iterate','∀ {α:Type u} (f:α→α) (a:α) (n i:Nat),i<n→(List.iterate f a n).rotGetOpt i=some (f^[i] a)','α f a n i hi','exact iterReadPA unshift f a n i hi'),
c('List.getElem_iterate','∀ {α:Type u} (f:α→α) (a:α) (n i:Nat) (h:i<(List.iterate f a n).length),(List.iterate f a n).get ⟨i,h⟩=f^[i] a','α f a n i h','exact iterGetPA unshift f a n ⟨i,h⟩'),
c('List.mem_iterate','∀ {α:Type u} {f:α→α} {a:α} {n:Nat} {b:α},b∈List.iterate f a n↔∃ i:Nat,i<n ∧ b=f^[i] a','α f a n b','exact iterMemPA shift unshift zero f a b n'),
c('List.range_map_iterate','∀ {α:Type u} (n:Nat) (f:α→α) (a:α),(List.range n).map (fun i=>f^[i] a)=List.iterate f a n','α n f a','exact iterRangeMapPA shift unshift zero n f a'),
c('List.iterate_add','∀ {α:Type u} (f:α→α) (a:α) (m n:Nat),List.iterate f a (m+n)=List.iterate f a m++List.iterate f (f^[m] a) n','α f a m n','exact iterAppendPA shift unshift zero f a m n'),
c('List.take_iterate','∀ {α:Type u} (f:α→α) (a:α) (m n:Nat),(List.iterate f a n).take m=List.iterate f a (min m n)','α f a m n','exact iterTakePA shift unshift zero f a m n')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-iterate',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native finite orbit under arbitrary unary map; PA bounded iterative index and membership witnesses, exact native range enumeration, concatenation read partition and finite prefix truncation.'})
