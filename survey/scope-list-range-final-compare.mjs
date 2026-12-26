import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicEndRead','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeListBasicMap','ScopeListBasicFinal','ScopeListPeriodicity','ScopeListRangeFinal']
const host='import Mathlib.Data.List.Permutation\nimport Mathlib.Data.List.PeriodicityLemma\nimport Mathlib.Data.List.Range\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n').replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')+'\nuniverse u v w z\n'
const p=(name,k)=>'  have '+name+' : '+(['VecShift','VecUnshift','VecZero'][k-2])+' := by\n    intro '+(k===4?'n bad':'n i h bad')+'\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(k)+'    intro law _\n    exact law '+(k===4?'n bad':'n i h bad')+'\n'
const pr='  have leShift : BasicLEShift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(5)+'    intro law _\n    exact law n m h bad\n'+'  have comp : VecComplement := by\n    intro n i j h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(9)+'    intro law _\n    exact law n i j h bad\n'+'  have leUnshift : BasicLEUnshift := by\n    intro n m h bad\n    apply Replay.exportedNegative\n'+('    intro _ rest\n    apply rest\n').repeat(6)+'    intro law _\n    exact law n m h bad\n'+p('shift',2)+p('unshift',3)+p('zero',4)+'  have outside : BasicOutside := by\n    intro n i h bad\n    apply Replay.exportedNegative\n    intro _ rest\n    apply rest\n    intro law _\n    exact law n i h bad\n'
const c=(source,type,intro,proof)=>['range_final_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n'+pr+'  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('List.isChain_range','∀ (r:Nat→Nat→Prop) (n:Nat),(List.range n).IsChain r↔∀ i:Nat,i<n-1→r i (i+1)','r n','exact rangeChainPA shift unshift zero r n'),
c('List.isChain_range_succ','∀ (r:Nat→Nat→Prop) (n:Nat),(List.range (n+1)).IsChain r↔∀ i:Nat,i<n→r i (i+1)','r n','exact rangeChainSuccPA shift unshift zero r n'),
c('List.isChain_cons_range_succ','∀ (r:Nat→Nat→Prop) (n a:Nat),(a::List.range (n+1)).IsChain r↔r a 0 ∧ ∀ i:Nat,i<n→r i (i+1)','r n a','exact rangeChainConsPA shift unshift zero r n a'),
c('List.ranges_length','∀ l:List Nat,l.ranges.map List.length=l','l','exact rangesLengthPA shift unshift zero l')
]
await groupedCohort({stage:process.argv[2],taskId:'scope_list_sort_indexes',cohort:'list-range-final',sharedReceipt:'list-sort-insert-core',host,cases,description:'Actual native natural range consecutive-index chain equivalence and lengths of the native cumulative ranges decomposition, with PA finite-index successor, predecessor and read alignment.'})
